import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H4.R1.H3`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 1 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3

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
    ClosedState 111 238 ((Nat.shiftLeft 1 110), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 130)) (Nat.shiftLeft 1 106)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 100)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 113))) :=
(br 111
(br 133
(br 88
(br 148
(br 114
(k 0 0 0x0)
(br 139
(k 9 29 0xad23e43c26483a3e6995b28623e439332be504ab85c90208b2e4d915f19c6284599e0d32850f0c5405451690bb204ab14526c2b41a62e2999724fcafa0e56cb093d18a43c5f87516a968d2819b1dd8b0da5acab88f28641cbb19b57cb8a8a6546290112d504558751594545aada0ee4988086291506996ea295f15722d2b27e50c1dc8f0774f4bb86995f41c5f8b4a3e27a11e83a5a14d58c4cd410c622c4c86d18a57c8aada0e622c58c8089d41c5f92615a32260cd499d2b6574b0a564cc8092519152c9ea6a2d204d2b46289715f4048f9436442b4809362fc56c96a9620e6c8abaf643d5903ba5624ca193517e47c3193f27a43cb530c15626c5d8d324a408c516a658af92b14316b1635649a89b41cb918a2ac4984e99634c5b93e17632c32d5d1b224ca90d309a93d2849296d33ab485155f29413326ca143c5a4b70a116ec783989a9866c8568d3202ac88089b2ac26c3590127a1bcaba821694fc3c89f32c0fa202409962ac9312b1634d4928a51268f88785c5875154b3342ae6185331e2a44f8bb2be65cc58732a64cc6c96715332d27)
(br 144
(k 9 30 0x1862da8f89b030c672058114f23e5c88fb0a1ec538a31562fc204cb32a9597712620e9a82e41acc319a26c6585394318628cc5081504caa564cd3b25a26aac816d25c5b4a13521c4538550fa2a45281d54b574c526627632d5f03cb0ebe9020f22a46d0c51969689f92d23c55830d3b4d4caa021521fc558a126a454aba4e4f425629e839025b45f83b97232c3a883a3e4f49397620e50c958b72fe16c3a95d17265455cb589d94a30c668958a72dc3350729a5fc5f9435a430d415b4919772b252c34c9585394a50491aba11f4ed3d13b49cc518f2fa5ac5ac9da8648c8383aac25745fa2a12b4ed8d0204c50a130c5b8b90c56143487523e2fc83a565f4bb9595c4276629260a54ec8f95a20224683a6a0451b434d0714348c4794125618649d1517e5d8ac86d23e9691610120e202619812ae3143386296e2a4334ab0618c528621ca987b16e2ad2b25c539021a63343e9262fc335590c323c968af9232962acac9011a62fcbb033b0e938ae9365e43353d2d44ac838a311e29c57c5299627e9389fa4618a32d3d08b33c32c50b3219d48c67065a4e3c8bb0af99a32d510afa5628232c3a8959121bc918b715a4f45293510129ccd0812ac225792b26982944d96b15aa78c78734ec5593514632ca8879066a765a8bb10133d430cd24c5849e9074b49f)
(br 149
(br 69
(k 9 27 0x1531a627a5c4c515243c918ab85c95653c2ba25ccd1572865c87d29c5186f14f2ae58d230aba461bc6b15b29e4f4ae96d1021815c4bd855ace838368c2544c4a8a25c1b54f0808eeb693d0faab986336a08368c343c1a631466a9e5449ea6218628c4f92318a2342e86f1564c85f5150816b49e92511548c50d0714a1316055d30aaf94209918a204398b928250c198838333061744495326221c4c8b91463783492e63c25ccd284538b726c14e1b4a1136204558b60cd3142fa142558a794e66a861dc4c8a88ab1cc3354109918c204a317d4fc0c64f8a31bc0debe81bc0953507a0de33901284cf93d0fa6fd070d21364c9a716e3062654f06f314c303498687829d5727e1742e4b70be4f48790118a204d30cd13132254492afa5743e8a90beace3487527aaf82848087d12e2dca98a30ee50cc521e57c61883a7a18a548a8a6a52a7615f2845449d9571128389f18521c2e5b10fa50c988b706f26cc79831525d8bf03998a4c4448670fa2a44e9071c929c518ae95663c644b71072ec5f8538bf1462a53f09f98a5c8aeb0a3225c4808568669722ec1b4b898603f41cbf1145c45505c9024d458cc30bab38538539726283e8bf18a5b8c48c51712e454b0617e30d3d0628cd1b45483698698a8a13519130c4d4b9092225451423222a96b54431453c3154536e6195b2a6544a693d43c1864d44b8bf0924045489d21c0786700634c5585d16e1bcc79320ab2fc35662a0e29c75107030d9127a83b0a4c45495d26a43ca547c54c838b4a6a60c47d5d10750ca889a93220e48c5b8ab23e6694d2da4fc3225c5072ce4c4b591512e2dc9a9830aaa2892a8214f5ac9dabe1021f45685f17243c4b89b2ba4d4c18b7294d9)
(k 8 27 0xa1a76021a66b38530826584faa648c32c918ab55c26c7315727414a659b21325c8408cb26624632d450cb1f42949d0a12d45c87341c2ac9713524641c4ba762344c8918e61fc658ab3341dc7913a0cd0fa4d499ace5284b96a17c4d8a114e5185a81dca12be2248a9970ce0ee5ac5158b2beb39252462944cc3a88929ccd156274d30d328a2ac209b73162645c8af8919963169d8a91454d44d81536e1362e499334870ab1968f82663bace14c9a97d28648c2f91f30e6dc838999072c65148f9965d829e9a8d92d621c2d8690ee29c26a3988134c29d233344e8bb09f28c8f8da0a30ad14e69923266668a117613e26c26ccd0f2274d923e5b826c4083310e29ca90b6264398369a608127c4d8892d42ce6992e19a5b8a31632e426c7923e628978ae94a5f8c3))
(k 9 28 0xce58ccb18c438ad0d613e5189315625c26d350da2dc5d8d304d8cb2a46987d29c4fc6c97e1363148b15726aad829c9b1cc1364f9872d64d49995f12e3645f8931a613e9187341c1b29d8cb09f4fd4314f0a31bc28d7d15615931a2ad0750c538b70a74c4918998a720e9a97204f4cb57c698c51364cc1f4c399916a23c4986f18a8382b54518aa18a927c314b933e11e2fc5c8a125c27cd90af85a53f4049199634c5049aa761d4458ad3022ed31029cbf93e1d45a88b1a64ec9a8bf2b69faba43ca50d90b90d926cd7897126a78d319643c4595b17e10427d07262928265351462ac9897109e29d1f0a18ab95649c9d8a1b1a2b43d8892025749988085334c3b8a894627a4984ec9aa7ea98a91b21566593e0e62acb398b2be34c3a8a313b41c6c82a53f32cad90158c2acd93024ec53a8627e998a312656c9e84f9962fa3a87706f22c5a45b04fac6ae92512e14224c99a9629680845a8209f41c5694f22a4f44b935296a993604d94e4943593e29e698cb2fe87855a3e668998b092d4d42ad1505550c2e46687558c5a84d8733142764f8d912e1d4558a72fe33c8b13f19c27d2304face50ca784fb0e57c4b94a13f2c64f92349c5c5530cb2ec6989310713b584478b519e13528a26a2794a334a913f20eac88389f156938529615043d83153b2ae57d4f16e27e5383154f5745d8a18299430e64f8a726a24c5b8bb22c69a022c287826d3309f41c53866a1e32c20a4a27e26a518d92ae50c3389316e48c5392556c53c838930ce52c9187b14e5c487a3e1010a929e658d32865845691f26a4545ca7e43c5da62408c3)))))
(br 128
(br 85
(k 8 27 0x2a613b1352fca926c398a1a06284988b50234ac9091704a5e4ac8ad08e41c5088d26c2064d93a1350f629c3f8891424d8fa1d4519961a28f89391f08f4ec4694d0da2743a88928a27c515031164885488b9632e64d9432fa22c8f82be9089f28a4f4aa9352442d8cb16aac8a32066784ad2717e40c4991f26433cbb1a6145264ac8b088fa8a8b9212ea28412e3492713a2fc1c93511e2444592a55423cb530c2449389526234433c20e658cf1a29a8712a4228489351862489d1271863e89314209530d690cb3725a49daaa2623a89396a1a851432d271a21f424d2129a54893ab234c458a723e284cd)
(br 57
(k 9 30 0x1321a24ac8793324e4f4344cf22e40c9d8cb242206344264691969a8bb1a6a98cc93122634c5ba8a1224e8179124c08b50ea1044796d12262d993721e425517264c492130c55c9392d206b0832accaa660490945224504cd0335215349a895294089514c09712da27452b321a4188792766246894d27a57c909616a44d49992718a5d44a93b25e4ac4e945282be88992720449c34c6187516e45cab94d09232d2b025d674ac8f8a522e818528c533440c8f2aa13f2ea554698c318aa6a422565a829453426d315c466aa63c8678c50fa0a298a3499a18a9386b07926c4793e2564b4659032ae43c5b89fa2e5f493ac213632a4a88f34430c8b895274714b0a7ab482749f06593a57c238870cb23c5d8408de27c6bccd13525c44cd32d28b850c938cd45c69a1e0954d43c8c529e2244f8b99431a48b11762c5cc2dd5511e5a45853b48433290866a8a818898c514e97812a699ab3324845b8b529e5d49f8cb0f29a92f14a2e64e9270a543c628cd3165a51f13b1a623e81afa11f5bc9f84d92140d31047ac22de4e97d344592aa55c3a96115a23c5549b08b44c4f8950d22ae4ed1714a64453d732fa4cc4cd4117349c574be91f2666888baea6144841bcd12064c49d8d34d45d4999030cd25c5cd272c634cc291226a4c48f93219a34d451174f44d50f54d59)
(br 71
(k 8 20 0x9b13e28224e2945054d314a90909524089faae14526d3514225414a5184f916818628f612a27c930a189314240c4b87923e564c545c584a712d2ec274899455053f0f224e96893b3615298896a3e56c154ad9552ea675211595f43f855d2114e51c8bae243c1435151725a4c4909134d443c989712825f4b094f23e8199613241ca7826cac98a2949698f2ea41d2114f5f419689abe27e2449d95951456496a7a09dab2909172fab0896a820c64b48fa4e2ea29625c9091726c1a8bb2ae14a8191f1969a99e1452644a90309947c9397d0774849e84d557196196998b515b5bca784cd750795552119944cc5881afa21e988b1a762624d51f564254515351029688189aa3e1e4658a112644c9693a22e484ac85dade41c5a8a093ab49861074ecab8990694cc4994320647cb788b2fa254d1)
(br 188
(k 0 0 0x0)
(br 78
(k 8 27 0x1264b49e86589310e5484393e28c4c4791691f45a4b716a35268844cbf2644881762fc4b8754ac5b91726647c9e93516a3451334c282a29753024b42695516a2449e99912640c3c8cb26a6184a8658931424ed311762d45b91f1860c35a5711a6282898d1122be8658a518634481ac21221229a89529a50c4389716e26c4589325e47c164bf03530c4c88fa06136c096926a3b8bf2061f4cc98d30a4fc32d272ea5b42358b0595545a9690d354ca694325e26c8fa2e0d220644caa99924e9a8591434bd3d0a52aa26c5f9751135bc6194323e40c97893aa662cbe8f233254c2de8f8952829a95f2665a4c59272fa988ce96723e26a47d272ea62c4a92f2065f4b494134559)
(k 9 31 0x56c26a8389daaaa08a72da53ca1834cb594329e58d3311621cc296d19e28c93a26266a690f13511207d6a4669521d4276b9a42152aa83493b50c2a4ac9262e6cc8698c30d43325498a3456113b1734d4515412aa112cc9892de43c564d312124c2c94d226ab8908c540c504b994f20650d2f0c52762dc5d86b16a624819570c54842ca561968f8a10c51352dac4a5a2ea23ea692d08a57c3155d4c42aa4ecae8c55849592f040d415143a8b088e2c22a8b5145125a910366432d3514226a8f833ade16468afa28a4d4a18a123e5549886d3124b4136a2b3204da8a1f4a90b20a8a30870d42a8951861d45aae20ea12214e1a9a90aa40d353165b4668a194a1b9564c52564b4791411a10a9504498a103d4b49da9a4c46792f70429d2711347c4c444c959520f446ae229a24a8a145504350668890922a4518c3286a2afa12b714a688d1126d4ab91f5744ac951732c24c4be94119a8188fb4a6146952117155419a458b22423c8958c32e21f46696f0f2694c291f2aa49d1714124e3a854b122e6ac8d116ab486293119615f1964396716e51c3c82caae05316e1dcc51961d4699755c52b169254878969a240c32d1704fd2d5344b51347c9980ee629b50921643c8691a6b487512a36ac496d1220f25297d2665d52101e53128eaa9332ae4ecc29031a25d4a2866a82ac8504c519a2423345097d29a6255530a5d434d451a28382569da8238a4c461d4132c515570cb47c31454a5a18abe85497628268a4e15932c8189711624c5d94112a514c48658fa2ea2c8a113b4c4d394d1591a45a8b7107344998d34d553))))))
(br 108
(br 152
(br 129
(k 8 24 0x6452b23d4753cc308f21c21c6f12b1acbd87b12617410e8f9612864940f9690974acab0872b49184394711e184548a3854ace5dc9291f2ac28e55ad265811d2b28c13aa393e06d51c51cbb93b25e2fc459251d4ac94d12a24cd109b12e24651c5c51f1a21228a90ea9817e4393a196bb8a327e4549989b25e2644b89f256344618ee15a1dc2ac5699627c8799e04da86a39510ba1545184393e4fcbb92523e0da488931166684948f13532ca51711352b426d2b0cb43cb49410c325c6892313e3981b4568910872fd352a662c4d44509d664a296702fd1521c2294711eac84ed354ac5c5331a2294b9)
(k 9 28 0x9b18622a55826c9187d14aba89f8da2b448c53082264870c325c1962ec6192a3b88fb1610e26a47aa60bf0a323e334ab1529a89914a57cc59592660a5a6a5592d29ea98c3246a3891953152a683349f0b409726c8f8bf116558c3176248a989a84f98b2a647c51ac64cc618bb25a2b4ab49c08e44c4fa6a22a1754d51f2ac4d52713525c1329a8ee11eaaa8a2dc1d45694713e53487854a3e12e6188f92354cb689fa822a29284f84a88f8a91b44789f14a53d3524628caf94d26630ca2a4e2dc9d1350a18da1bc3b8b714a534229ad26cb90911862744b92a9a830c951b4b994b0955742a52f0ee57c5188fa1e29e4f93328612a9192d054a7e898b719a2e4a9ae223e25c47d712d212aaa9230cb43c244ad0ab4bc49cbb14a3345c82086d26c1b5130cd2645b8e61224cc9183a98628c0722f69a986116b1953266322378b1a3e0be918530d61ec19ccb1464e85fa261225d8618ab3161744c8bb49c5284b9271961bc918a31cc2ec618ee13628e4d44d9964bc458992461ac4b93e28a26a54ca28611321cc8f8710ba25c2f9230d65599a14d28a6198b26649cb795d22a2ec5286199a5b8a68bf2e25bc4887d2d228a3185d0a29169193f25a26a3b84b49fae2aa845a8e08a9995f02d29427d1515649cb90cb17e124518bb0ee2dc5284bcab29e4d9529585549d0959532ce4ecb884929643d4705052727e24ca68bb54cb892f2562586f13e2649b0871a428e3aaea0439961fc9b34e5d4b897b0ba48cab0a0a4a0557d0498ab2664fc3c84514621c51d7d26cb585d45454c438e6051a2a21c509232b247c939251165599a15313262d5925e5d48a89529a5bcb88499361bc9185d0735f47706f2dc2b44e97d25e5c4ae9b534a0ec2493f2564551308fab22ac5f48f0d22741284535a1749388729a07b59d252e41265f45192526c3990f24647c8984e8ee1325b82651523c5f42b04a89d0556109949c28cb94d4d1))
(br 160
(k 9 29 0x12a40cab95926a48c4b95111621c2561969aa4e1aca592312e2dc494c32741962dc8b88b1272ed2b15233caaa8a5e42be9391e09b12b12a618d1274c59790b21ec498bb2fc09d14a25c2492517e958b889523d2d0da48c2ed271272a4be895aa65546889141c3449a97528a1869d93f13241d4f08ba0e13668a2a2764d44ed2550c45c45cbb2fe2dc28c2742949f12e254771161611d49b0459424d45498112ea98a2ada1369d89d85da2e5b8518a39362dcb68a90d41d44a8d69584d99e22e478494c350c284a197129a4ec6789511e4fd4f1034544ec51cafab25b4d108d045a566198114633cac84793e49c494b793634449d5311721c62c9128628ab894f22a1961d48aa7e24aaa85d9528390213a16e398ca8678a79962fc5d88f1329a8acada4a82ec4b89b1864a94a0e622e9a91626a68868b1a17d2a25e4ac945136a9a4a1352753f08b8594d41075149aa2e53c919732a226c6897640823c5da6a5484eca110727e49c979862344b49b2be0fe5b8658b720e2344c89112e26c16e9695d2da1accd89759c731462c2494918a50ee54c518b7274548b09353445fa560939872f62eca789312e22c4792a24e9f8992ba5445ba6a11e5498128aaa8a98952b2514c8955455131150b0a564097528e2b434432c229552041cd431529289aa7e668688b099a04d8a92742f97f2f233419d8b49c549592e65e4358872fa62d2729640c8bac615aba8439555144ad5b494a893f12b4b4b6840c870674ac9f89722e4553b1252fc45827c9b33c4d4951760cb17e95892a060f44ac9b22a2ecbc98623cab)
(br 131
(k 7 21 0x332a28a59471170932944d8c315a9684faaa2e68a854a4e48d5908bab22fd5303e89d2da5e4508bf30a5d49388f172969252c2b485154d16424a8b943152368a585d95a2952b34a1b4aa8a90ea48c2a4bf2ea494da8cf4b48a82aab8a8a5844887511ed3892aa64585cafa27c9687d2a247ca58672865345f9475640472e4a6943564bb0bb45c9f9232264ac4997134451430c8f15119e3989f28e19e9d8a92fe2744d86127e454a79272a65f495)
(k 9 32 0x4cc30d8b2762648992f4ac6694f2ea5748184c82e5a92f210545052a3ea98a793a2ea4088f9a226c47d1311f21e54c345692964b4bcace1862e4669132845d49f0b3a569982e51f23c186b7aaa28e4cca79752b65e447ac222653c4396f0b9256baa4a2565d44c9330cd5853b4d444c44d3b57c1a24ca7e28a32c2545e5451525b4bf875336899752460cb1455c57311f2ec245872865a4a58b0a463365854f08faa653ca19692965d493afe0470d632c8f92a2a49d0ad17e5585694b2e429eba89926656c3a94313a5844d9a29a88b935534c6806d13a24c47a264a93325e22ca18cd1a22e53555413291a0626a40c5bcc319662c93a1e186a389f1611164bc55d431272263342864d95a19c5d97b14329e19cbdb0615a5194f226a986723e1dc558cd0ba5ec3591624c8b85c91e6882951727c1f4ba86d12e43c4f8a50e451c6889e0ab25a54489ace998569750ea43c33893081334898a189399623ca89750cb1ac9f22e9a80da4593b54c60c672a2186baaba13e116668bb10e5bc8987d05d294a909f2c21dc13643c9f28644c8f8bf4d42aca924453c28caa9230da25c2289b2e4658a395521e6683b9862468989162c11eb392714345cb7abe2bea28368878bf50c4786714a30c2ad752be60cb08aba8a316d48a1a7659c30c970bf29e5152f13b16f43ca19531a23a848a661724eca78f681a4a15a2da2ad1f15f2e4a888128613c554912062f25496129a51c4fa7eac8b393b0f64bcaa868a6652ca397514326640ca38970ee43d5311357402aaea688cb26c3b93e27648935087a4a4ecc319a21e47ca515223e4a93f28a49ca69715f42ac4ed032de23cbe9b12ea6a4b8855b22664b688bac2254aa8a3a8a4fd15))))
(br 144
(br 92
(br 184
(k 9 30 0x3b84f4a394f6657309613f22656afa122ba840c9148c55d331032624f8bea760d2b48aca5a22665ca10cf2261285d4959430fa30e8b840b6e5bc50a3e62caf93313608d5d4a897e3340ee534b788f2964d44d9432662a8cf08b284a3887156ab822c5515a114388911461e4c597527c1744fa5aaa85589b11e1f4518912625d4b789f2a2284968bf2ec1e4a795abd88147ccd8cf30a1f44d90727a57cb08b995534e4f45f87d1dca19162f68b86913114f564b093b11e26cba93327a8183c8d317440cd393327a53c2b55f0b61a4aa81bcad45c408e65a453caba5612e22c6693e09f5642bec793517e34c45a9ea8851c9da565089589f4b42842845589b08628c6d12269c2e848aa24b44f9769281dc2054d244ca83d10e2dc3784b08a14f40cab94757cb4847d4f2262629589b55425c4885b1363989590348c50cba86f14616ca68af94d2969d91320e5cc9f08b1b12261854d25e47c3ca5a04f89b22e1fad6136a38791a648c5b8c314622e3d8872841852861ec5b89f12d2b13654cac96f22e0541893f0fa0f44785919a28c5d31425a5194d0a144ce5)
(k 9 28 0x4ac1f4ccaaa4948b81504a1147284f825a6262862a260f54d32a1fc2e8174e5344978679561ca928959a62fc61a5a12246825616eb093114cad82dd613942f99d25e62827d595d414d3d15611e29c314e50fa1dc97a4a2353b022ca73146c49f20e1f49383d11e1fc4d81549f0f621ccd15610e618b711a09622c838ee45ca1077095942aa9071ca1345fafa1360aa0f22844b8631020ee164c30be4bc3f83d0c326c284d34ad4d1ca45c678bf2940ee4c49f24657c8b8bf20e555151070ee4b41e8488da394285430a54ac5f8ab2aa4542697609f14e53ca388f31a9d8e52da5e4969430c31a6528bf13341c1659d09a554ad07d0d32b64bcc517e41c3f89794a2ac5d8d10a303f8a9a4aaa8ab22ccf9510ad134b78aa8bb45c8385db1614f2765eca891662d470551a6314cc97d20416ca55651f1251ca1364f87d09f4c44945588f1ca5d8ad8e530ab6868a860e52ec478ab1a2a685d9862769e85293b4ac2951f0618bb0ad34ca50ad34427c250ad1b424a47d594b472aea13e8a85297e33426ca11a45f49894740c1224394d20e33c5a42b57530633ca6856aaa41ca185d29e102b785fa2e8f88b9421172849f0a112233c9f8ac95a5451315914299834d1314a2ed2d0b79615cc54d6909f5f53b0ad95919e988bf24a2965d54f40d35))
(br 85
(k 8 20 0x1229892712e1fc48c08a3e9965484d8a933c24c93aaa1222fc24e6595213e838cf4d420665a2a2842b241c8f92b142938bf22424e5f8ea17317d2565496932c448752066644f92d2a25a84383a89f49ca0865a7628c3992b34469898883ad24ac47ccf27a196819860224950cf34c8b9150ea3484d93e07c46ab225c5188b2b441c30d1f0e650c508d31262fc41c912a204e449760ce4ac938a32a655c918931222be5a85aa7e41c8f8a388f89f2d241d2527a24a9583896a2b2488d20ceaa854a6602a3a951334494e5)
(br 71
(k 9 32 0x915c5551646592526a26cbc8bf12a1c4a084909154c32d27564968d114240c4d43aac22de5853b31224c2e23c93e0bf56c3f95712632c6894d13e4484594a09b07530c9e8590e22848f8931962fc32c8394317e47ca594131240c3d893136b7ae24b43e9271a2294b48d20cb564bc9272a62fc68850a0e1468fa8e0915c4aa83c91f1261a44d89d88f98640c2fccb1260ee4dae22c2938d15641d4c51710fa5546287529c0b2818a11265f49688a84a9226591f2a61ec1d44597e16932c9f11534453a8e988458459032a626c498874c433a5189b28e60c4994124650caba7e41c2444593526641c3b89313f19d130910ce146a3a4e0ce28c44ccb10c2064f8f22264c49e9071075844a97714e968b090325a44cbf09b344a902d8c30f2408a717e20e4589f12a26a818a107f24c27c9b09522e4543a8a125a1023f9531122b29a8bf12640c5389f1a41222fe9d88b565411a25684d92d23e25445857d6f17e6649a933092224c591528210e1f4acaa65f51312208b2ae4b55930c22420eac8bf1863444dade585512ec176584aba262944b89124a284e5)
(k 9 28 0x21d3119a50c8b9070671169385499e4f8668ea44c1b4269220d4b68ad0a92dc7283e97624e35a89b322264b4538c51ca51c9d9a629a49c8a9572061752442a4a532c51cb39a62b250d0706786a5d86796e0fa564cd15907a448d21470238aa314188752446c4cf0cb27c294ad16e0294c4d30cb28e315070cf395591423c82fe8393e0d4a38a50ea53cc595f18a2242a55531a3956904b4529526154d2fa2ec699571426249d9bb2da664898694ac2dc6249d93e5d45c4989612fa8991515d5fc4ad550a951c4ac751ca2b44c4bb0cb0ee26cab8ad33c15266a4a2629389597112651c56a3e17d15a9f94714a838668a117f1434ec5494f224a388ba4e19adc8e52aaa0844c628e52da29569282cc85c52b34c152aa8e526251d3508b2442b5871124c424571276659233021d4969732ae40c32c930cb1362d51712e0cea26629552062ce44c3c9512aa928839962aa3b88399a63431499a62376938b527c1a48996e19e32d1f0baa5a5ccc694f24e5544597613b47c1223ba626989f866ae234c32d0751c72ab224e16e112958225132565d869926226b89070891a2519031dc11f334d311f33ca190703d28c5f1070f24f827c5da265c46682447734ca183ba56348344a30d227c5d83799e29a918898bb1dc27c5d8d1256a1893a0e40c530c491231a41c44c8f87f0de49ab22be988aaad22269592732c1163497526a1f4aa9330cb41c9385b87724e25aaa98a3349b0aca5a1a44f9271762dc499733947317ea9819c5c4ad2064b55914a316a38ac8ea6746287d14228eaa89a9592ec1963c8d322a4d4aa97b2461d444cbb0e6575310c54acc3))))
(br 152
(br 129
(br 92
(k 8 26 0x870459a65683695623c4d9430b1a8a5449e97d2c251d2b12b27c22ccf1452449da6a1225148106d2567044789b37254c9d9612fa634b68ad09447ca289b21e1dc5531637a5bc50cadad24fc4c9990229a654c9189d14e4592f0f62844f89b18614e6989d1b41226986988a50d77099102cc8698912d22044592e13229d470b4a569fa8a08b2443cb4ab880ca5a2940a72565f85527627c3329599a9a89d9352945584d50f33c1545146d10e54434d790a72763c88114a094a192d2b44caea0772444e88f0c633c12d8b161122438a51020cd29c5593e2ea4b826a5f9435c49d897102294a59672a25bc9695a928918a3a562e2aca661532fa4f4c89c92c256c9f94f3325653531609f565ad0ad33c15acc95b10f5ccac89aad226ad6aea4cd15091040a3e4949f92d21e29e0fa2590f2469584599eb88b889f1445a49914a62829c8722a33c5589928e2b4d1)
(k 9 33 0x22a32c8108723ccb86192e23e678bf0cb34c28211e25491ac2675591325142c647c4992f246339524888791561c9990e8a97719e6842289529a6b4688998b26345a819ed2ac6c593525a186ba951132ac843d7725a4fc8f92f16161d9910f0cb14f2fc9793b1463b8d119e0912fc5c4cb07714cb99891a21d45910f6340ee8f9670e61ecb994f28623c658d1136b184cafeb79450cb1224ecbf89b2fa23ca5061afa33c9707b2a49d025d452644e9672b426417148c2fc871dc4784aace0f2569222a4b4aa61150aa2d4678d311e32c21d8b2fe4fc56897266489692ac3144b8619022fc32c4c89105d2a4ab0c3274274a524628a294be93353434c4b85aad2334658734d432c668b51a24d45f98716432cb48b097e3ca5619a2b43587721e34c4a8a50912749789596a29e678992665143988f18a4f8585150a6aea22a27c7928a21c8f0cb1644d5791232a45a88a9a212e56c9919a34c122658c314625cc395127e22c6999719a2b4a292d1525fcab25e0ba152658a3116132668791a64d45a8c514a30c4ba5610208e478d119aa98ac8bb956196478d106714c52a3e21e13e59c5188728a294a68a9a5a4d4cb0cb2d430c8f14f25c2ad430b547c698ad16f264958d12754709102e2279513128a99a0fe5699529a21cbc8cb18a254408971462fc48a8a56418aacac21a24584c8b2122156689511a60ac668c55f44784f89117e4acca94d26a2b43e97919a3c84d952294a7))
(br 104
(k 9 34 0x3d84ca2643cbd95d27e51ca7943564b6893332454c38bf153624a583cae62d2c093f2564bc4549d04f95957c339432962dc9fa260f21c8a98b20d223c615c41d42d289aa650c968551692543e8b514e584a10920ce5642648a89d51cab0aca26a6827d135e405f4acab16e24c9d8490ee29c479520b554d1f1333162a4132a9a5a6048f9750992ac898ac96a4945091549c0b5a5a34ca59431264ecb893f28e23cafad255412a2645bb2a2e68a94d15a1d4c095566553169132b78939135e42d24788158424c5549b2a45a41a41a47f1322045689d26c499232ad411591152ac8992516a47c1dc5b8ac90247c93aa61561c849075504bc8a93340f225a36a4a0f22e8153326743497501551f43c174251254ec22896ac62b224a9689d4cc4ccad2d252d7127e0b62665ba5623e3e94d22a264269720152e4478cb0ea2542a45c9361f4da8a79322a649810ac213250891af2724d49590cd12b2a456d6912b2e49183ba3e159334b496e2762e4b491f21c26d7913b15650c47cd30ad6f12b27e898b089d49d35)
(br 149
(k 9 25 0x2ac5b8e62fc284a793f24e4bc9191f28226a22c229563145f84d48b2de1fc5a92a4c850c62a8aa682acc314a314810f20698e64f8691160e64d8ab0a350c22d1f0be2ec5faa609d902348cd17e61c5589aa8eb082be5d8ba96a1e4a987f1a4cb0bf21c8b30c9e92f24657c5c4810c32ec8984d49528412a49ccb12e2dc99a820cb2beb4892142c089a94a186968911a41711a49a87313665c4b8b714247c51ad23b84c8952be44ca08a11464cda9061ae2454969c114a5844c89f34e62ca9a761e430d4d04ca3e142254658812466b49aa265345289134c9d05c56931227453902514d489523e2dc5f8b50c50b648c0fc9b17e28ca385a94e28a2499614a24e6584d0b60b63b8b716a5d832d330d3a6a534b895f28a4ec97ac62ec9191f13b21c4b95654829cd315628cc891324e2dc618cd07a6b45d89f08a19b11443d3b25a18a2c687845a8a2a8bb0c53349984089f2841f44f87f1360d46189913a25c4ec451562b45d8d212248cbf5c41543354d25a2042e96935a2c847cba8d3ac609919a54d1f544cb8a2b9259c5d43bad22eaa38b18228995145589f1a469d270be8cd47c252864585f55139259cd39532de58d3b4d425a2844f8ad0b24585f23e4ccb48bf0ee5285094717e4bc9394f454b9)
(k 9 30 0x19616708f49ccb2a49791515a0cb2a45905faa68f85c4cb24ea285b96109f49c9791f5a427c4548f1e4454aaac25145299722a51d5f15a56ca79430661bc4b8b516e26c618bf23e34c9d059d5944c7316f26414e4f8cb24c32ca115115324419617eb49732745391f18618440849c2747529a13a8fab24ec3089391f29665c52afa10ea2aea3482c2ba9962d45b94d19a33ca2b9a2de4ec8f89368432c368f227647c6984ead2334539451240d24a89323e5c46797d28abc8514770d24c84cbaa0cb5d4918aca7644c6789925e5144d0696042c64892329614a4993f21e26c93865a2654c2485299a264a904e92a1863349928447c2d2ba81b49d5645388f2a21244c89b19e4a81a9021e454c8993e18627ca122c33c1b4910ea1642fc2fc8799634c2a59d30255456891274564b48cd29a33d531691863983493213a268a1105351690b3826d271225491510e28eaa8ad1a6544cb1274fc97848854cbf2a51f4d42a58b2be4cc50c990a924c27ca11751162645d9865589a89a9472a64cc9197314a5086916e2744b8a311e33c4d47717649ca69592e427c1364f8cb0d3554458b518a2a63aa2651c558b914e50c6195b17e47d2d))))
(k 9 33 0x15b44cc592d54ca19751ca2545f8a7564b6895932135275152aa08727499a7a2a64d892866a6ada8898cd69c44cb6a9a1324d5c911f09d5641698b27a13a4c92b25e07954d1507926caab123122482ed13224d4889af212b3343353d25a4944395623c5d4999070d313e26c5588f9763358b36a5bcc494725627619d2762c692ade51c87a3e44cbc92d4d424a2e88b394b689eaaa27a334558bf2664ad0319d454b913f1132564cc4aa7a16aa68569ca23caab3212b44c66847c5193b4d41e95536a51c818e52e44492f2664f4af843c4f8bb1369292f1ca2543a89920e5acaf94727e4acae95514232c4993b22a1f58b53c15292845c125253344e93f25a13351d2704dab24cc5d84b256454b58b759c3b8bf13323d8b09b16949ccc89d2049a94f20e44c2e653c498bf2b241cad9431252ad693225449e857cc497359c1a4928ad0aa50a262b2494b496d1ca4548110727aaa8575432a4454ac975152394408ab2aa6759901dc69284448ad28666883892936478939135e55350416f2e5350b4aa622634a4a04d4d4bc8690da224550b92ac9982e5071122a4ac99a57cb6afa09193329ecc89283a99a2ea44d3527a3956911e32aac8669132765496d5040649d12522650cb916d4b44d47d0bca6a29a8997529e40cb695f1e561))))))
(br 103
(br 148
(br 114
(k 2 1 0x4d927)
(br 128
(k 9 29 0x55c17d6d294c70c34341163b98a53d1f02dd5b15628c8686395a4c98b0c64d84c94e1864d456a0e26230d431954846593b0a521a29c50cc72622ac9a8c50ad30c9f0c720e32c5394f2624343e92f2421745196a14a0aa4599a1323682ecad19a46818c6924242431c2b8972864ec5590727a5193516a14123c27863863ab64d9610fa06325c339170be58c349431941164ba3e22458c770cb55c8394a196468378a53345f44bc4494a14ab289098a2d44f4870971f41dc4699a4d4530849465b95211730c669a617617658ca9862ab224ea58b726c5b426d4527e2acac88b06a2dca30652241e48d09b18a4c8568ab28654c518e60ba2a89d9270a61cc2a95911a3e82989794b21e5196a09f2d4629062a60b092132d674b4a79870ce242458b390a146ac88f8f218a2643e9362764d496a0e29c4fc458b3a5aa18428a799626c87a620ca54ca1a9621e1566594b22eb18659630f23b826c792623149694507952c595431a42142d93b07947c2f8774bca50730bb54c51847d2f45c2ce52a42848908569062b5571e4b692f02a26c3687d14d1544d5b50cb6146646b15728622c8487d146b28ab90e29e2646389f2961962d8b6a0e50c9896a04529e50cad27632d4503c94a1884f87713632c4f11750445c97856a3e328658b1a5a868a289a09b29e41c6594a1369094511623c3588721a1546901dc6589b294790da0c43e93128a58c2686928223c3588721a27cc530c2b45d88f96a434989071122dc5388534c26c1dd5718a2a422c5b8be96a18634c5192e23428ca908d2ac87a3e16d4853b33481)
(br 108
(k 7 32 0xcd106568839461643698522a4d49286388d2e48694f0792048b88b0a530c338668a925e5c48694f0e21361544d57131659cb096d08e6687b0ee30c8111e20e388838f20a63593114a17450d4b1634bcb913212330c479460a6558145312822828395a4f831cad47c11a5696e0812628f961054a92a7830ca326622c91a0e1528683ba5e10e3488322e5d826cc72ca4549a89f22e4cc6192f106878568ab14a2ec8785695245ccb)
(k 9 26 0x9788727e584a593d0e204347f26c772964f40e683a7607741ca5897246908ab0d610222c9194e24258c38a8627610756441d630b61748118149c3594525e52c9ea5a4f84bc7727e3349e94b2a2ad830d512e28f8276b892714330c998a4ac648cb093d27d310a4a3e4842d53d09f24626c668972969a8ab94a4c429446a4a2a21c89a89d12e4c48f93f19427cab0792628a83092129c4849f8cd20c6982351f2425849292719a8b95a3091f24250c4394f0ad2d42b4590ad4542b5250794c45b89d12e18e5387b1212ac69897a1a22c2e8a893242843821d510664cc209872c634c2e8908691a652945276839311071a69e84fa96171484369310761ec3485d21a8f92f10d1024bc4785d26222c830a50ba58ca293527627c4784f2624bcab06927445c50d4b12d2a24d49d9274849e82385b20e4c5870de4d97614e56c918531632764b49b26634c4191743c26ca184d92317610e8f8b722c13558c870d64eca9a961760fc2d8a71965193315908728a294a0a0e47c26c6b2964f42c8974b411e5d93a1354c42d89726648c9390d4fc2c64fc9b23e2ad2f0b193632c790529410ee2dc62b564b46ad3b0f24fd210449761f4670ab2641250f24082326c9086b09b28c21c8d06b1dc1024d94e12321d1f196264ad08b09b2b4cd0a51364944ec638cb0a35253117224aa98cd22e8783d827c5153150c9b0afa8658c9aa0e1763b95b14e2868f8590ce0a79364089f2b42ec9291a276658989074cc2045ca1e13622ccd056a664c84b49b1164fc9e89f11a47c2b53128c2ec668c724253ca093114632d235c4a90a927a2da409512c226c2a4cb2420a527a9089e97226ca096128a5d8638bb27698853856a3e928c50909961529893e1124ecb092f2964f44292d2ae20c4f8cb43d09))))
(br 154
(br 108
(br 58
(k 8 27 0x8998e1ac418ab2b4479252ae43ca785687932c295031221060ab31c950f61b4a787711e32d1f10245c5588f2b4879170b227c3b87b2ae5843693b1022342788310e47ca78914044584a88f94a27cd486b0f221ca58a31962624d84ea9e25a4c4359550da4cd610a51569285199a2ea48cb888711a1b4418aaac23344c91744cc30cd2ae604a889d0a332c8f94f10e44c3ba1a0f253c265272261ec3387312222cd1089861136568c308f4cc31ca51022ac3451f0da434bb0791612044184f0b218e6887b11615a5290f0ad2ec5591f10d1763b88999a45cb7)
(k 9 30 0x5191330c3f88729e19c65861a8a5283f9764a8590d61c486852956554288b7087a62286a28350da1acb392521a554434ab1490e65d8cb26c30ccd0ab27c2dc458a320632c3687112a14a559611764180ca5d92f24a1066190f294818a28ee28a8986d19a2a4aa8710d627c4d9221964e88189f21e262b097223e6888982ec31c734c49b2060f25188999612292898aaa0da32cab0b22063582624a90116e0f263917294cca3e0c25c89d2b406192a488972a627c4589b1562745494a344389712aa14458ca305d13644cc70a521c358791762e48f0ad1151593065d8cb44c565690b217621c548ce30693868a822a26188f94a0a92ec9d95518649ca091515945c910418bb1a28991f2d22a69d8c350c2446110d0915549f85c90655c505170ad455610b915245c4a92f1164f853c529272d28f8ac9a2a489388f8955148b92f15626caa854a1a156a585691e11e26cc340423eac96724e584a592f1968786199a46820c869365148f9011961723451312a1525189913a2a222cb08791462a44b84113611cc09a911e5288f847cbb2945c9561031545589122a668294bb50413e5c866956454b085ca262a4a09011322757105ca1a226928cb23e5048088991a28c4a853d1f2464bc899250b22a2504b194924ab788b13e604208b90f2528809270da4cca49152a248c9f88b24a12ab186b10e5548197121ab08868a313e4e88f8a3334c30470ee0f625c458a30968f88991f176479550ce1766889f0c31ac6698e13614a47c83172334b7063a02164a98d10d61dc6584d972334938b743c81))
(br 128
(k 9 26 0x13e2ec9111a196568b725aa98c308f2b4a523d590fa344da9a72fa4bc32d270c34b4538b720647c52449c4a9032424b4ab96a2dc5647d09126c6988b54c196a9b1214a2544f97618644da92045f42063c82ca925a9410811c44d92d11a254c09992f2868ac931206292938972266543e97931c559450c722643ca98a716e2260fa4d8b60fc698a303f2d430c9f08998618e8f91e22e22e8f95608998e514c31340a3294c094f2b222c368a716a8fa0628a44c4d8a711643c9391f2a6488618479311031dcb514e26cab9450fa1b50d09122628c569a24c82044794f099434839862ae69889aa649c244ab08f18e4c4a188308347c818970831a64b42085524e25cb508b9864f4819562924688f90724e4b57924204c98e40cc30e654c4d9210a2234872b468826cd111615a6996e21a2d4a702551f204a585b2a24bcbb0b514e434a2897156658710299a52ae49c5d92d1964f46896a21c468a7164490a50969762b82948f32c3587b0cb2ac29e6586b0ce50c938ad10421d6312a1964686d14e11e294204a330e32c5589511a55ca9a0e0671566592212244c99091196515030a51e429c479160d49769692122e43c3c8ad1224c42089513210f4b4c727e22c9b09b13b41c4687714e25ca793101f4a528d1f16743cb989527a25a9789da0614a26c9922e50c22c91524a9)
(k 9 26 0x5685291e29e24a9d8aa93140c26d6313150c50d0f0a24348990709e95155487a3e14340c5153b12147c558630da2a4ad1511165d8a893b5841dc8a92752414e0770c4831364ec89863a3e2c6699214c4208610c724240cad0396a4565571312eca52e41e41f44d95930a5ccb390d0b9a9e25c5589094e48d153525c44ec4bd316844bcbb14f55c4bc9da1e41c24254486889a2e3094929e242ac90f36a8f972274812ca1d447c47c9918926c2652705da3eb488f95220e0b954d1f13669ca1a9211353d6f21a22e5a487ac2087aa62d88f2861ac5389b3865bc86840a62ac8b992328658c93aae20c2042049b0f221e29c5d16a09e2c8a90912642ecb70a70e64589889920c7709da6244c7508d08d2b2568e5484d10d1262a08276838d12c2554a9a26408e521e58c869890a2a894928250c2e44d2f216e4ec5c93214a549031865143aa5a0898f226c5a8492fa29cb090214e3a9790a35a4548970939a247843a1a1743e80c38b2aca2610e868830e643cbe9612422542489b344a497615255945186294cb)))
(br 82
(br 114
(k 0 0 0x0)
(br 172
(k 9 25 0xab95207220454854aba11216a32c5d909204aeafe90834d0920e55ca28952a22e51f0714f4336638ea1760872ed0920c42479032c5d88f18e28d7f20e6a4a285127a254892b426c2a48397620c868670ea32c4115122e4f420454ac2b18204a914e8781364f8899761dca489ea3e56ca78d309e906538408392b42a44085d43cb9196988575513025144189521a2a49903113a21c8692129c3f89722e55c58cd314f2424f48b1862ac209726042e4890ce1d465a0608ba7a2c68f8a70bb4845690f4244a9222262fe226b193f0515244094f242848a720e242ba8ad0a926492903262a08978928cd851a4a6398d41ca795b0bb32c2055103c895524bd95d30a54cb095143c58d230a9976574a4a3e21e818929062064888f92519a2dc5c98131a43d1708b90f47d090a095126212a1528f94329ea9863aba5d85d92232d130c8a62694b2863a8a50cab89891e2624f863a4a2e4c28912125688f893a629f9b20b7334be9122146288f13f164bca4251455c81a826044849112132c4854904088f18a909512065944855328a58d3b0a491224461d730aa55c32d7512a6044fd210891229d89fa3e58d2708911e9e8908c727a524204b517322426cad0c730c790a327607c819270f247cc093224e1964fd673645250f1672426542b53f27632c4d86393e0ee8193d29e24222c4f9223325f55312118e1048989b2de62862a1a9884fc204ab2a626c53a4231c3e8c513b594ba99928a2ce5249f8a713656c4f94f4bc23c65a7a08144d4142501)
(br 178
(k 9 29 0x8f08f5241028b949424879332464bc24a838a75446281965da8241ca288350c22e898e225a25ea8a3e2829e89e8928cd29a314a293d23e8b922286524ad1512c65053f21a033a8a868a791f2c6a488b302624568d919623c0a490253465ad2868ad2969f8a2ac229218e478ab2b610a4d87714e22686897ae624eb188b10d33483a821135049790711653c4bd1f0f261893aa61454bd4314120e47c5588b2de54c5388b8e650cc4a761832968f957322334b3913614514618832c232d0f04718625e8b9131961dca9a7a1492829790d5442ec9b2052f4342ea5dace20ca585a50d28c2059f0995e49e86392e34659c691691e444c290a922c2a49f0a942429a4f4a9332c4844cc724e52ca889f2be41c418c56142a28996a0f2658b69792c652c4797f23e59c2dca327a50caf8a194e23e558559961024189f1532d53f0612b427cb390721e6c84c90927a618b3a7696a022a227e605092264f427a1e438b22495172d213f44d4121aae828cc716a45ca789127a1e49992512f30c364cd17248d03)
(k 9 27 0x614b45588f08131408126c91a4209e4c44c469a265d889ac610e5d51f2e42045d8ce0a9484790a943c4c415d1f15b25ea489b1314f4ab93f11f45c1dc4d93e29c34c8f10f29265a122422628488688b8a3204bc94327a22cbb12a43c819060c22546289d28a54c9f90321a544b18821023a8262a4a3e26c5250710653c5cd0327e6c8484cb23e50c479452062a440cab20e29c628b51634fc9104d98e4f45484111e254a791327e40c4885b9b241c869322a623973185174cb94915b1cc6583c91262c31dd72ae28a0ee63a5e112a18639694fc1dc4490a27ea78a2a0e8f826d2f5bc47ca990727e5b4488cb44c40c9fa7621eb08b193f43452455d0d45c5253d13b14621ca592f2ae1dc5248498647c2c90729e11e8985daa61764489fa1a29c11c79109334112898cd0aa30c4a89b31c44c4193d2de26cb090d2dc32c489432621dc6a4a19a130a28d3b12a4bc53d0318662a4280862897892a0e12a1dc478c51865fc1650744c2555d2b629cc7028a2623c838c527a8b8548e21b24186c8c715228620c6589d29e5d93116a314810bfa2e488b18d928a56cba9572922ac5a92f16e29c8ba7e0a324a32c558398ab224438cd2125144c55d0ee18e3088ba7e6c93d1221c44095a10924e1644395a4c90d0cb0b6a964fca8a8a50ca9a5a5f42050d10d5cc1363652d2862d4618bb2e69889f9964ecb0a2612d44d5f22e53c4b5571175249e85496d05486393636426cbb1868988b1069693d2ae2ea41d4927629c2a4cb1311965584a89b45d274042ed331432624f48686393f4b5230cb202818868334811672268496d5fcbc88f48541))))
(br 160
(k 9 32 0x9d844a4a48ca1868a2612a8a94508942427c54cd14041a247880a124bc558d92a429c6399a434818379864cc3345a85a98e1ac558d908ba0221c72933246838d108989630c9b1011a20b61cc5598e22ca494f1ca2a4b71272125386184598a2b25a9232663448f0c316e2ad151432124056f0c706726254caf97328645ca7959404458ab2925545a8c3206334aba1a4c8869252d229c54868923152514be96b27e3952720265823c449a21ac558b714e24aa192f18e1122445a91710a1a49d12541c9f94513eac87118e2b4da84916e2344d85d9121acb09652aa23c0b2929225151307540c226489b209b42444ccb16e50c5a9521b26189892a13b27e2b4938d92a222c4e9a28a8245253347285d833851a1265865a5a2dc2dc9b18e30c32d730c74bc6697f2b61960ad4b4c711a2446c8cd096a625495505a9968b89527608e1acd144c49ca495311331c8b85912730d0712d50d0108995225e8b8730ee20cac89518632c538b53141a2898a311e1ac539312862aca4868a0e2442dcc50ab2d428680a2e33413e28a56a2653d090808c721221952394819322264544492520655ca788d156254a48c514e13654889a8a152524aca6233499a1a4085482345d952929091ca4544f48992a13d2264692525a2447516a4346288499a30d21)
(k 9 37 0x4eca9898a4e4cc91868a3e2ca31d2d12205d4c4c58d32e4618989532d42b45c91e1494f5170470418baaa8c32a65e44797227ca188b2a25d5311023341688911a594638a30ea4050309511f404ab1952026285a8851862ac8b87527454462a122624f4a9063a2653ca48d120255c81ade09e98a225092e650c38951206254638ad25a2e5451ca09f4b468861a92234a29550ea39454a1a27640d1520e16e44ca89231464cc8f8d120645c3388b0833344e88712a50c2acc320e1069686193e43c4888f12d2b4848a93641229e955054a128f903196274425131276543458520e50ca8889a464cc2865c9014341225c951276654449012ba425211095d42aa55c9e9722a8848ea18e2ec9512127a48c868cb2061d45189530c47c9d89097240c5499a394226848a890d47d4510109b4345487512a334d9054c832dca892328a2744384593108a25c4091710e47ca29722624f86c99a20e2e4c313118430c590ce1368785595213e0ca988a910f262a2863aa24f5090a911650c4f88f21e45ca495927a29c5593121209b31cd910730d0109f91729e8094921a224838cd27a30cc51ca1b222e848a91ca488b52654d)))))
(br 97
(br 108
(br 82
(br 99
(k 9 26 0x135069c5f18b58d1f13e49c1249a9ae34e4d826d355f49509689535ca183ba3e6155907d0aa1645593b11a2044d4615142b24aa120ee9284d9252764ad650a59ae9482993113649c4f84da6a1bc399235044ad4d5052b27e27c28a5a114c293b2fa25647d350691f42c8a0a1210a298b92ca10947d5924a2e8938918bb0861ae4b83b8a64ec1f49f15645d2b027a5618c8b89d0821944f87d1561fd0112b25425d4306b85ca86235492561943487508a13e4a8988c221e6ec4725a2629a84955113a1fc811591274d46b92d20664501027a56a09361354acbe92909e054d39231561051f4bc51c494949ae514a195d27e48ca095f0d74c45352b5844048794323c29a5d48f840ab2544a291730a9695d2fa594918a8a524950707741c954ac992fa12ab084a8a6594ac99930a49494895936114ae850c959360ea4a88fa6a08ea09020852ec47d0124a28893897a563c84ac80a0e47c9a89625e47c4ad23296424a097d0ca2c84288b2b226cb9129045a5a3e93e13648cada8e12727c8091e51826d471170472623a92924a4d41e46714212e259234ac2c84049b43c1595f0afa528384d85322e4fcbc94325e52c8794729a4248094126a4c49f33425a9d85105950428295a12282988b28d74d41045d1414fc50484a2e25612b0ce969350baa097b27e26aae89aafa27e9888b8b20ee14c4da12508b293524e4bc282c89ab2ae959311436545045049769c545850751645d46f2968089d880ace4bc23d4b136164ae93f18c1469587d48d13)
(br 129
(k 6 18 0x18aab8930fe1f4988a28cb136274970cd19c5cd1709f2e44051f1469a9232ca5049986731a5fc59d2b13657c26d250ea3b85cd1f29e504c289b2764cc9294b23c4c48089b23e4acd7)
(br 139
(k 9 30 0x10123c15641d4106124e4b465135202b089127e4244d44ad0127e4b43e97d6e423cdca26122ac92a11e3392510712a6689a93a12aa58b90f219a9483c8cd27c334ac96f1226145c9011562082f81fc4892a1f45094b2262154509130a47925172274948790ce2988982554129680895927424838a2a5a2b2a4847a4a20266850a521043c8899723b80ee4b95f26a35c87a5624c3f94323e5cc4e8ab1722e64aa5e09e4ec62a266acb19472e657cb696f1ae50ca4a562829393f26625644c9d95b23e4fc23d630830844c8b712e2f63388b4d420c6444f26a4fd650155354048389727e644a0a9a1f40fe44d614b411a4195927418a44c8095d2121fc52d2513550c6bac247c7914532e9786588091e558ac895a265c8424c2a925b4cc98310a22c839130770824d54112d64458d2505d89e1e4808ab594a1050d5912b284794a4c0850c470cb2124b894a824d4c29730b652ca395915b4044a8b721e0c25587f33481)
(k 9 38 0x9884a91e18ca695b1ae4b49786513b44c25412a9691e808aba3e28e4589903b93b47ca68aba9e5844d92305a49c94a8a06549cab8972ac4e8518632e41969494322647d3f0809562083e9670a12c69694312e244a3a0e41d574bc4b8612022444a4a12661226284106613c7707606c318752c24ec8f9831ae4d46585f13625ea08af8922645d457123194418262418c50ce4f98524e106a282852941c51501035142b786308b2be1d497897a523b8948be1163149893630a2046503ba528f99a0ee03a0bc9383987f0c210c3a86308e3b91f12941c2845f09f26c49d0f3341984104f98b204a31a51463284f8ba25e204b959c25a40896a824942c93126a8981fc2f99a5581d46b92728e4c45595d11665c4885925ea0858d272629a9850fa26a03bace968c52761645088b50406655a6228a4ca020ab4c53f0d70809414b4188d732a235450992ac4d4591420e64584914124498aa21014d479147175534839272be1aec194121ea48c189904a156a199525a314584750e657c93a124a84d83ea2617c4f891a524d4a498b0f25bc978ab2752b))))
(br 148
(k 9 29 0x504b726a284a195f24616e5190722a83941262214264c524632c4189b12b0994c4cd0d20cd4acac91523448c8708710228cb912b1729a84b9561464d49195949449c9f9424f83344687111e544a493e5650f15935c4d4ab8a7b06a5821e989492be5044ba561722565b8ee16e4d8a8a4a2563883c89584a5082149b0ec35cab0b719c9686ba865f4499594bc27c518c52ec15651a3e30a16e25c3ba5e0a12dc9a9253025c8408b752c2dd4112616eac8a5ac22c25d82e42ec390ea5044c8d721d0704f90266a2e1022ec9286f12e4d43b8d08a4a5e212af8bb26a958690b91e49185da96176988671072464d44d94b0da564750a2ad648d5b0c38a34ac2b9592dc2ec97a3e13e4384689f16e6685187725e5644790710e52c990b2a5e47c8aa1e2964543c85c9425143b8930bb2348387513226cd708525e5f4a586b8aba565649686727e49c9893628c9195663828248c5c8c528641c58cb496511a25c3c8b959c0ec6f21e1c4af8a08a32460eac8ad60de9a851b3e14666a5623c8b1565f8b584b1722be2ac5c9711324c428cc51421369793e1674acd988f164498a88a112f3157d10748c60c5c49b52c13259462a564d44997d24e56427d4f0d252ccd0810ab49ca788b20e1dc4b9060b94c45197e2b23342ac9929e314978ce097b0e334c88bf3064ccc08514acb71872a252cac85197220c1948711641c91897a5a5d813a5f8872da19455a6213a4ac1dc4f2da4088d14b1c413a98a5e454308bb35d0d)
(br 154
(br 76
(k 8 24 0xa899a5243482552b4c413e48d2b20c5146512252c255012b21ae19c8089732e17ca192d24647d2f0d712240c939232fcab2261dc26c3288197e1cc25a8097b1362029592a27ca30cd18e07745c4191f2de1e4368ca0a4208a1043d6526c752dc40c4193a0952fc8f055a622624ad452fe1044c54930a2fe27d7910223d1505f895514408a110635c4acb72e64ec879552b22754f2449f22c328970fe4b43486d1021c40868089f23e45c4b89102c27d3f06b17e49c8b8690ee4686713a5dc398d711e20c262368b890628c669550e61551ac818ea31c4f822c612624a8bb86512a47830b0a06d4ac478e213a2089893614626c9590248cab03f2aa02c408409ae2d29589f0831cc1a5ab09d234b704a9310ce959420ce58ca491729e4fc919594550d)
(br 52
(k 6 16 0x2049f1c495234a089388d4041c56910619a13a4a9022023288f172559130c21014343b89528222c3c94f13e20c8993620218ea09790b245c8f8bf0c21dc4f88319a5b8958bf15631c478954c427cbb)
(k 9 36 0x4ea1a16ca39412fcc286f12e1fc6d25621a27c1f92d24a25c4384109e4d85f06d20c4595613e518488ae1063983884891a2e84e89211a5b8388c213e478bb05046d1ae0d4266978ea20c478872ac8985911628c5b9420d6045ca68972455929e8686a164508ac93e094b49612565444397204c4ab244998570e620c508410aa2dc5d8a3116124478ea44c5c9172565251510d1010ae23c5d8b722c209313120b4308390ba3284344e9512348088a17227c27c9d1e45441bcab30a5844b8490f221c228bf02ac8d2264949d0f2244712620870ae1149d28c208610ab11a6685f8720e613e5c8ba2a25d8c613128a47cd094912f4ac3c942072388b90b9114284cd0a123cc702e8aa27ca48cd0c24c4208831161fc4885711e5644b84794621c318bf08a1e445450972194770551560e623c4f89b20c518790939012ac8f913171434638bb1063a8db8ab4c42823a84994328c9682ca022623c8988c2154a287717617575018e4e89728d7114219a1c8868ba18c8085528a45c2086d09120c438422965454905da025a4a886d0e2256a48b1b0e58489975066a56458931361943cb4213ac489888a0432ac4585193a0ec8088f292154a285d2fc244334a326644c5050110131c1e8d73425248788307527c2fc8f0459561c46d09d124274450aa5145d85d5649503c9364bc2e49f29e40c5185c8a4a869587704d9466585bd8123c4acbb12f2342ac9590f40440c5cc9547c2a25ca260b94acb704890e2e44685d23e4bc1b5130ee2dc14c9512e2ec9584a92b122518ac8a34048a86543414520249c4892a1fc6595625c4bc9f30225e5b88f04eab259c3888f21ca58958ee44c328bb45c0e29592730612aac94f10e5349d91717144c8f83b8824942c8b73340ea10ea5820946282899452bac092f0a33348a879021d4151495019404524b928481)))
(br 92
(k 5 12 0x13647ca78bf21e48c2451708b4ac8388690e1e4b0957)
(br 76
(k 9 25 0x101107504a789193e21a4898509126c3286b84fd2d21e4c49b10d614515492de1cc4351f13f53c0a2988412143296e06512a5ac3f88528c2dcc724620d2b0b289b11a524a18471ae17c83945147254c72841dc3c87d27e2849690923e8b8328389464e88f04da561c49f895a8e19a4188f262262918a323e434ab127146062968988912ac1d5410e2256848988ab1461c53f05b9163284591e2624ac6d0a30ce5943187921226c4789d0da2ad6f2fc31c8688f23e1565fa0614921e4d85ba3e45ca32626144b4b9a8a314aa9011234bd7518e314b98d710643caa96e18ac08988f25a420491893a8e4a898a9295847c968eeb78409031161e4639491564e82621452b2aa47d0d29260c14695a0245c4893f2de05d2ad2d2065f89185585c4c52dc5fa56a082dcc722e848244bf23c09551c66a56314b59232b224c4782ad0d21245ca089d12612cbc97e5bd4315910d4ac87955302644818aaa025a4a096f0f227413a5b93e23c9f94953c5645089117e49cc09490a34044794119a45d075342fc938872ae1043b94f20e21a5190f16e20e2acc73022845054527621a898a0a6648cb29170f24ad15)
(k 9 34 0x8113325648ca151493884a9203ba2e05510646a5640c5584a8c2a28652ba1b4a49650ea18e524b081423aa262aca489f5544ac25113154594870c252c5550119104aa28651270a34aca69170724aa1205504ab224688b29e40c9f93b2b648c93979382215451742ec2e2a2a56195072eaa08a2860d2b22667416942194a4a5a18e898cb1061dc4385d24652c9799d2928483aa2e1543289520653ca69072025d44109b167116292a5b0253c4f88712b40c2852f2c292845cc8a8a254254ce9552c2959432ba5242098a212314a79450ca28a2a844d2d2021543288510444d5506b5d45848b90e25e4acba96129e52c9f08488528a509330ca5185d92b25425507206b68518950ea3e8206a09024944044690310e434a30ab2842acbb0553142e9220644a4a4a245410489466591f08720c6287d11e2024a94f22613e5b8792745d8715640b22ea468950f21c48993a3482ed130ea6545594f0d25d4ac89f45416e5248ba1a114c28652ca246424419495149392f2660c43c8712065f82ca2341064089592a8086f25e5649192504f94220c4893f0ce4cc9b12b2fcab29e24a0b290212aa2a02494404754ac9f946081405130bf2dc8a8c55048391f21a66931))))))
(br 128
(br 76
(br 134
(k 8 21 0x274564b50bf244244672565c44e86730628ca094b26651ca4a6aa8847c91534574489514c4274b98b996a898564911429389a8a28afa62544aa96d6652d091091545650b711e3145289507a5c4509162b29484084b8ee0b4a285d0d21f43989513631c3f8629162924b49f07212a5088d12224822ca31b419c8f89aa061475e42d5352861b52d0bf082284b8aca0a36248b02fd2d5e4c51171635945097511628cb894329e535490bf2ac4b45249698b2944d4a094225aa890326c1565f8a529a4e8978bf35a948af8a0a9e5948b91f25e25a899751224cc939454ac61)
(br 99
(k 9 23 0x474b53121e52cbc9432b226a8f83ba5e524508a094b5944b4ab07516e2e83a89e2742b4870c889f36a9a89d2be40c9687d2aa2842e8451e42544d8450ca14255a9a25e52c4b95f29a504a498528a2ac43a5212a1f42383ba8a194ac9461464981cc3f90211f44c6119924c0e84d461114184252064f45144253d302c2827ab22822c8238611041749a96f524077665351994acaf84513d35c938aca1226a988a492d2b24d49ea9a2b2a58f228c4d4af9412e645c878ab1422f25247314640c5cca6a3e0f296823c9791711c7f07324c1e59917b03d645592540f426cab9312ce1cc8f92d12e2869e89321e116958f2164bd90714623d2908f274a509b10f5cc9590715955c55d132be2dea584d51f5744f51704d47747c6b8a12ca41c3092b5c44ac9791f11e41c6ba9225619cb694b22611ea8a8229255c24c9794a0e2c083bab241c52d1f4a426c3ba4e12f28e2592b08f94a5243c92b1dc4a52710e124c0852a7a1342b93112a96856907274b5)
(k 9 24 0x2120f47f09a1b4b289712212a2ce20484a5645a8a14a508750a125e52c968968772b45fa522522ae9596a0bf22ca089531415a4f827cb71a4aa8c512d2fc528a316a4e828d351162745a84594a1164095613b1a656879332284898911292d45b01465083b8fe4a89d5142fd2916a14ab29552968f8948c5292064a88790ba5e44a4a528e23c0929493e2ac48844c9f5bc84a9a29e1571dc83a5229297846a3eac84b92d1412dc8391329a28c4a8508be2fc8f8a562c226e08a324c0a4a8a47d352b25698127a1e42e90905d08b244174208c26043c94a05285d5147718a1e44e91f6642bea491f09234c2b89d2fc3149e94213a3a8194478a5ace4249595a50c408970932742565b93e15a5085fb0247c1022c6a491f26a3c85917e43c4e94a9489a852ca48f258ca090f4a46989d2d42d42051f0ba2849e956109156a297b077116398328ba0ee4789f0bf1b4d597f24e4f43c8b52544bc3485b942294514810fe16e4e89492647d8b45c23c2954511a12c2b44796b25626a4e97e2042ce958b7a3e5585f8731569688b92b13547dab2b229e45d7f14114122c515312660ae9585f92e27c47cb505288b16a8fa5a1e47704ba3e51c4d8870f2518595454f503)))
(br 64
(br 148
(k 9 23 0x849962ec9f0cd1dc32c9d0cd23459cb50cb16c20c56a3e2ceac83ba960ee9785a47513a508a592614652c65a5a0ab9674d42754b1a657ca092d27c208930c20f297a922625643a89a89d52c1d4a1212286b68cd057c772b54512b4bc3354114b61428c5515709e1644e8518fa35c478cd0cd284a512f1312b46b87d2be33457ca4a5641cb531c27c284b536252465879136294c501a559356a48b519a59cb08b296d28a6ccd09334ac26c9314541c1dcc524e4ccb48bb10650862ace2d4a585a88350c1dd6111e5641dc93066942504c194941d570b1a4e4ccc896933a504a28a107952c5252f20e194359ae15615a4684194a12f52c790cd16e628ac93a2565a8ac96d14a55cb1a922d2524a590928a6448747c286a48a12ce5fc5a8329ae34c8396125647ccc90f4d414a4e90909d51415aac96a504c885699a65a2e0ca2961ad4917d4d4b28979275a450ccd15d32c26d2d43416e20c50b0e21c358931762ac518628690a561c5189322c19c8f8ea32c668ad1a61594ec21a16a921a6b48c28326d4978672862b2184a50ad33435c2951f2865a54b0fa49cb514b1ab564c29612ba5bcb391733241c6b8a324e47c65a6a29a584aba121365849790d26647ca49074b521)
(br 132
(k 7 23 0x44c2a89523e49cc496126270413e1cc755d4a4845122194ac9a5141274c28a494d11e2ca8f89114d1dc5347911652c47d5908f92a2844783093649c5052b45c4e84f996057534a32945148b8932e64ec2c85529259446ae212632c8f9b534a6142846594a6684691f2ca49d5d1852ea34e8f8410a526c1d4ad09a24c658a12565c5210bea8231d55)
(k 9 28 0xd2514c29071428b90f2065744bd1f17658447c86a5a554a88a32620732943c9312aa638a08a5164294baa4228a248b514108fa060f2909611962eca0945294ae834c459312b43f8ab2a212a0f22293a47c6384ea0614a45d9907924c12a4e84e8f243a6a26a1e5650478d22a9550568a54d489961242554c597d12631c7504e94a868a099a16e1a4ae91726620c53c4106593a838a30a540c0a8c70b626a2688f0911dc908cd1641e424e34999262a092129a124c50590c710616460d0d4d44354105945c568ab2d55909516313625c4591332243ca50528d2468a093a55ca885c54d4b4504528b234a5d5211452420c24a8752a216439141124274a316a9584bd4d2565843150d22e21e4ac8bafa4ec3144e88b92710731c4786b1967142e8d2a08254a52b2244ab0c525632c168a32624bc968ab5d469a82434d28790e42fabaae2098afa34c9682d0caa095a28441ca790f23e57c9d9a52624ac868871565a897aaa22e28449141234c289590d14ab28aca8a2de284554509272fa18c5186594f53447893a7628659d611e42b4be8a116128c3187211f1e4b084ea564bc938c73324a88786351445c4aa1a24ea08ad8a79ae18d4b0a109d28c284b51222fa5683ca961f4870634b4558be90d13e5844349d2b232c47d0321e31c958c284d98917d2b49111f664185451591142752f07f1543e8a145c2854d1241221fc558c24b46388b08214a4e84919606a3064ec95839a2e5644992a286a588b9274bc5152d2b44bc4a89e06b8c62ac8b88f13e4a9762fa4b44a96e174274488610ad1e4871750a52450d079284694d41fc458931561163092d2aa5445686d18a2d46984948549)))
(k 9 30 0x17e28c398ab0724842750906709f44c27ca315f2fc434cd12a2bea882c9160ee168515494ec45c5249d42424d211032aca5089a6a0725d89225e40c5f92b089a8a48431829176254a487f0bf274848659565284e9032624ad410ab3354d0558d24244f90d0fa334ae8c50dab28ac96a2060d24a88b98a5945f48ba1250443462a2617e44c7f23c1a4479651961dc8189d13ec485241cc419590621fc950b64844f90d19624ca50c60642c86d1361245a8ba0d21dccc95d0da26c468730fa254628a3034a4243c2584d2825948f8cb2ba45c8186d21a2743786b0ba21c5f89b1464784916a3a827d3511e5f4568950ee22cb295d256484bc852a923c831c27a6a1dc0ab5f49e98b1a4aa8b518a1acb78870ab4341c8479a611a168176d492a484491464bc4d4a6a5a545490392c6144a09b509261c699710a523459187294149a12e234ca0a9a574a893125a594069534b292d2a2528d336a2dc5da1a0c41e84930a3145186d2aa2d4594795a41162565294918a49c98ad228c488311a64b42a860d172fa4c49692b24e4bd350a25449ea8a13d4d4b8b3200ee638a25eca18cb1225289f27a574a0a9a12f23e4ec5b8770775154d45c5152b0731ac31c22c8d1765581e42f8cb12626c4894a2b431c2b1062ac3695d1d423c4bcc735a6645192715622cc286d3124b565141554484c542423441c8b2740d256821c908d213e698970da434551764bc558cd1462d431cbe9310c74acb1858cb545c1650d0ada4252c418958fa9a83585b8aa4d4d31351a44b88393a262558639460694d46d0c70da848ea10d1762a9160d22b45189d0f231c3690d069144b69092cac285b8d319a1e45d88b05928cc50970afa425242423b83ca7a4241589b24cc709f0e64189097623c468ab0672c68684b4a4909176909160f2628498c519623456879334a54a4a1)))
(br 129
(k 8 31 0x49429435a6a134b395517e5b44d93b22a524c689298a1152640c5952e24849296d1225f465453cd72e2294a48d721e24256a3e5fc35d4f2e626c53c8f13eb785292e132a386b98e5f44853b4d4d38ab4c4274a896318e51c09d21c3bb0e31ccba5e4545593b4ac54452821d9525e5c49fb2214a2e84c8d2132ba8dc9021328a8a3956a2829e2b29793f2b62c6959231594542fd332ea2ad9918a4ec9686d36a484d39454c53d05dd472fa58cd38acae223c629674c44acd723e8682ad3158447c9593b22a469720f23a83c92613d294315491165445194f2c243446a9a14a2d4a486b26aa0965)
(br 132
(br 76
(k 8 27 0x564ad0b78ea21ca29854a4b712928caa97325a63c4a49d0c5174568ab0b72544b450a8e129284ba8b948c12a629290fe2143a94a9589e8a081a49b14295897a26276a889eaae06d505711d42284da521344a54513b2525c48796d28e5cc919570fe4fcc28c21941472dca121e554c29712b228c5c86509e8ea52aca15a254d712d274c7143146498215652fc31c156294cd8b397e2052b12661c568958bf43c9694b4a4c585152935a314a394b2ea4f4cc92d2e448cb2ade55448c3a8d721eac8a892a2451f0910a518aa0895a3e4c4439712962fc4a95952426c9e89f2522744190f12230a4f441891082a184f97235c5fa9a06394a3146688710a254aa86b156508a6a26274b88ad171564564bf02ac7512a20430942274568bf24e23c4ac6388529655c5f89d50c514c5050a563146ba522b649d55504284948bf25e63c5287f2e2644628610e25c8504a50852ac4f8b924517)
(k 9 30 0x930950e62821fc8112b524a688309517445d7311323ca513624e9e89597e095294ab1310774ac8b08b14a4684a8811165449189309a274ad05354325652a420a3a42a6a3e0a30ab4f4959453422424589589227462cad89524695836a264bcd08d70615154112b0da50d5731c2551f0c1a7a514ae97d09a2746913d282684a8a52468348752aa6249597d694c282aa9f93b12745c4842549d13b1d4e28cb3423352b19d4bc96a824a4485850484854a51f0b0b0ad290224222e8f890a5212f2ed2b09b31c2ed1314715a58c9588997626c2ac8325220541113334a5028a8b9136652b0752264f91f14652c6689f85592928a8b86b23e1024994d116ae84b88523e44ca289119a28caa88b1b40258b090257c34a5648c755044ad5112336e948aea9a0ea8f9a128a638528936156508f18e2ac669452ba28a4f41284d50435889aaa2743689da5298823c3b894a8a25eb29132943689496e28c4e98a0c72b69e92b13a1045195512b5bcb08871651ac45d6729610a4f851c8fa9a9088f92a14a9882ea8a2ca62a925084f8a54a46384119622c752921dcc29750d622e629550c72544a4a319a1943f85293a23c204ad0ba2fc468f20a1614a28a32965344a48d25a524aa8c505197631c6285193d09ea928f88f5945245d05da7a2049fa9a2fc4e94a1512ec205211ae2b42c9892562746286d44c0652ec128bf2949e83909a2b43699508a1ac9f99913a5546285d4c4b915708113b09d684a132214aa19452a243d2b11e35c8f8932462fc6594b12f2a21570a150d2b4a4628a8aba30a9e95508151ca5aca1741649e94528e2746902de9d9434ac4393d126334918bf296948792344ad490a124498921494145286102429652d648ca5a525c875226554989212924b4498cb09310aa083b8d22542e8cd18ab889393d25e47c2ad211364945f89093d2b559))
(br 92
(br 148
(br 64
(k 8 27 0x5193e4341989911649c8b8c390e5644d84715648ca585b1c720c4eca4a1e21a4ac979870da13e639ae12f4ac2647d09935c479430855649194b55c1dc59d5714935cd313f30e674a698129634cab9432d648cac93548429634c9195a5a44950f1252344aca10961326b8518ca142418569568f88fa5a0ee0791dc1e51f58c519210b60ad31d5111734c34c6ba1a22e2b485042a2e8785692b0ca0e23491618e50cc296114627c979214b47f20e08727c529211ae10427c5b08f1e45b84f8da26c4bc990b508ba563c86d25c1e50f0be90e48485314154558ad13e16c21d2d10a11e0a66391f25621a4d8afa5e5188688fa5ea583b84f90e8b830a35cb512b4ec9a88d5444ec411596946291548423c298d713653c9293125610c308d20ab11a2788734c4842848522cbb)
(k 9 33 0x27c908bf11e20c2b47f08a26c388ab12e2a221a0ae16c699ae9094a1941dc4d8908fe4d48b87312123425a90906194478871a62ac4f97610a1ac3c8468d31fc1fd2d03e8fe1c83f8ae3185091f1a62ac4b8630b22b43889a08245c9a91f22a1945f8a525a1149d07f04844124e26c3e91721a5144e8d616e1dc8317e242a48568fe27c558d7234838188ae2429684397645828c4fa420b21e47131428c0c49f0771fc69863082274428629160fe638bf2642642425292f1462dc3788720e26c218429762b47727a1e46996127e0bf10a41c90aa223e3c93d2c21f4b88210e24583f8990d621c2690d28a8b831c8509a21c378bb22e0b41083927422ca106b0ee176529210f2228c221a4544bc1dcd34ac8784dab22ac4785090616e9181f8f235c6b10e2fc8d0de1321c89db620f2b08450872ec22d2109a0d62b88f8fe16e3092d15a0f4628da2560c21acd71360de5f82287a4fc22c4b0b50a12745907106f47c7f06b20c184ad12b15a3182346b1dc27a3097609b31cab92525a594508bf4bc0fa508a50621424e8451e44b49589a94225c3c94f20e2ec3f93e13547c47d570872ec5650708b21410ad5a564fc4f4958851ac50c3fa2a11669a422e2284d889938a6042c8ad0f214221456a4227c6d083a5a13e508a5a3e1ae3088317e8684793d11621c918b72b2628d207922c5181951f2741acb503b96a2347f1761bc4ac5d8a1294584928da08d2462952b15a41c52d610872ec308a331c5c452a2e0c22846918a2884e84c89d0fe1b46b0c22da8f8a317e16a3c89e9165141e45f90d0d45c43154921413e6287216a928868c71365845693d3024d45f94a135294a189710e2fc4286d13232897a2a17e0d2869a60d6276524c89ad1329590d4fc31c27a9a86d17e9596d1a61e4868e201893e348a493b2642d8852460c28683591f31c450b5159294525451494343293d24a454a69ad14531))
(k 9 32 0x29aa4823c5f8d220c9d15a0b43899511327c2d8c51564f44b41954508a43431d5512d27c47cacb2a6b42749789b2a24f4da94532a5291511f226434ac98a4c86389690d18e27c2d8ad264be9152042e26289d079204489422565c435a760c229aa889d1166541295f0ba4f4bb1151b45445444c98e1a4265150e21026983b92222a869b508aa92bc83094a0d21aca10994f42642fc3e88f47c8a93b0f221c868912742e84e88aa761e45192b1421165d93d14a24e8993e9a83488a9492c651c8fa764ac86a7e22e23e1dcb789a26ca794309116cbb11f1fc1a8c72b216acc9250610e446831d1f1021dc5513b5842eca109f094276b883f8729ea6a1852ec2446b214da85548563409a42a9216a9689e93b142134969492fa6d41a84531a2d4ac8d223e27c939595e4184176968550f24fc6994729a22c9583f90217e348ad11f4d45453b18c5340e57945c60ca68a69ae4aca485a0bb2042ec612ac11f5647f21a4ac9d86109413e2b495825176348bf25a0853d2942ac35d3b45445c6842d13e1cc27c630812ec1c98a90965))
(k 9 31 0xa531c4fc9e941072544c6816aab8c522ab88aba564cc2053f15f23c9789b16d50448d3d29614ac6a9e0cd1514557d0fa14f4ac668ad2946dcc715150c3149b12652c9aa7625665829e95a82584ae94b1264cc459072ee2ec9793f2a28685d93d18a2a2b689ea9e8f847cbb49c9689a8771e44196d27653c8f98525625c4f54b18557c26b221541444088e116be86d0a51a40da2092b2b42ecab0e632c0d22785d9025a834c7721c50515081177256d983bada49cca8b50da21cc50998ee5b8e294b2be5f44993e6ba5212b2941d42ec3098e1352ec4b88b0f2479250a50e6498b71021474d5150d62264acb51a45bc1e48395f2566394d2a253d710a388131c5905a8a0a5a2ec1848b16134c5b8791a461c592a26b822a408a52de61c3c93f25a348920d31431d4418850829591725a18e9e86d2ee1814adb30772da5a99d4ac5189b082214da88d30a5dc3695f66c22c7d0b50812ecbb86122e31cb706f2fa358af94f4542d4be9155c40825dad614a47c9313d4d417624c3c9ae5ecaf95b27e6344292b11a22ab5a0e13b4accd13d49d2914f0b74a44ad132ee5449692728e4c50d0334204a532a1dc9e8b25c43685b52b14a27c868ea14a45a524c4c794711e174c50815556903085da525dcbc985294868c528228216e5ad292f228c9293d22a6995505294118a554bb49c1c82d6949a63c86394117414a9494124a454aab321023585ad294fc4ec93891055a9a4a4bb27e134aaafa14d184a086d0d62442a88aa7e18e51c4892611642893afa18e92845aaa46852aa216d4a52d1ab4c549))))))
(br 85
(br 148
(br 108
(k 8 25 0x31c2624394919a568a90a920c478b90a52ec5f835ccd26422cafae2142264548da1320e2658bb1725249f0bf17431c4c46b8cb4d4ab8175312cea18a50bf27e978454c7504668b0a2e3485f8d71964fc51949176294358b911e20c328a2a2e24a1d4a10a2ae2c2a3e15218e3892319a4680e656c5c90e42427c3aa8647d2515932c938a582a9366685d1462c25d863a5e4fcb890217e1169884d49924a25c978cd15329a55c468c72a4264408c21c4659ae454204a110a1ae26c6392f13223c9f163152214b90b92ed0d08116916e638a30b9294a988326655c54a7e4bcab9530e64ec849511ae25e35c5286b0be15c5193f23e6388b22e27c4944185710a4c4b93341ac2943595129a594cd14663d5f0b91ae38819c8b90235c4b89d0ca20c4d99615d3344595a19620c5c8de13f2ae5b8732be27c6599f0cb31c1ba4623e35cbb0989332dc2dcd724631cbf08699a45c5f866a8a4c4c189b4d52b)
(br 128
(k 9 34 0x1d49d1162640d749c8492b0be41c47ca71962b4a50ea1ac4b4b494d27a5049794b2864ac9886b28cc72760cb2946b825a4088b26a528d70d63084d21a0942485d11a908658a30fe2ec959090922744c8ca1ae3684c93565414a424631064cc9086511a21c6b86d2fc11250cc987327a4bc4bd4908128ca68251322dc5343517d4d4c089384094a08a8484099696844926174c751415921ccb07d08b2244788315a2dc99963294368569261744c85697e1d41964087d27a5649f88b4d42758145c08a4084094a2fc9d8e228c8693d32c328a710623c3586312642421240a4228a9884389223441c8b0ba2643e9950849024d84d96e2c65d93b03894a4244397e1b4850184c7204b48291164345d86927a26431cb709760428c310c70c72944595a14a5f86d2124ed651090b2a1235ccb1764cc2e89b27c274d313d21a52c5d9211352a6654ae9852ca4b44f440a8a10e93852a4214a8498e0d71261f41a88d10e4093b27a14a9883f15a978424c71ac4d4d310928ca106593b2044ec6b9870ea54c56a421ae4b44285d31c9593d14626c4ecb71264c4204d32d42be2ca2089fa0e2ca28ca52664ec2d49f1a620c2b48b21216a1f5210ad28481010ac7902102be9592125a56527635c5387d3024844685d34a2fc6d0a1434ca99a09f11e2764d46b0694fc448a32424b44e99618e484518832ec5146390e10e508408cd2662742e92d27621c848a118e5b86589aac210e838b4a560ca5b8fa13f2c60944486725a2741753d32c9b06689b1ae2ec498a1302525452964f4afa6223e28a1064d89a9ae3484da5a42426c631465f83284e8b718e9a93224e1264d90a2ee484b188717e6642b98713d4b44c43385749c1850903a2c64fd3b0971966b84b96e2141ec4393a22c2245f9061064cc4b8fe1024b44297611666865926528204cb0cb16e3e92b13126c204cd2d4a9)
(br 132
(k 8 24 0x17f484b19432a648c1d4cb294458a30a11162b4cd15f2ec358b73162e462cd317e958329ae1ae498668bf15a11722c8308b34c50cbb2142149e95929628c5f8cb106504478d751432c36e264a50752041d46d31ca588b9060cb20ca912b34c5c8429762a2294bf12b185284d70bb10a1325f8cb0bf2e4614ad2421d57147c19695850852a3e4ec33481126639271ae18e3a8b92969882d29793d19a2e52b2965649093127c1a14bcab8b710648ca98a31a632c284a899a60d2b15b5648f8b492b4f42fd31296928e5)
(k 9 41 0x56a6a14e49ca50ea1350e66392b13e6b89593b26a24ca48d745414a9e91f102968204cb34c4d46d0c72dc1a493a1a0cd29c519350da214478831a64586983a9ae0d28a97613a142246638cb19c167524c897b1164fcb88cd2ca45cbf0e2184c28668d620451447c2fc834c52b2c21362946399655c33441942b1835a7610296858c8399a434929432924c41ad2b25a2743883f8839331a49b10a20c4c86696a23c9f08724c1491065048510224cb294a23c969572762848388b2ec49ce50469262c21746911e1942563596e14a2829697e27a4ac1a4bf47c52447cbf09b4ed31087081494a10a121a4ac5f86b4844f89699609f1ac4d86714266847c2d8d632c968a52d432c41852a662825a959126729ae548204c70528cb0f4d70299421743887b35c478850fe18c398052949992724620c358652b221c9693f13632c4f89fa2a9088d06b95222ca891510a2342109f1962349d0109ae5a83988713a26c928b514e5b86b9230da27c359152b435c938ea1ae698529462567289297e2648904855109a26c58c6d0a722c378a907a5086110a1525f88f9120c2c494905d4c411a549210b645c8697613e4c89709f20420422c851122645d95a0990d64f82f0a10f42b86120e54c8fa762c62b52d08b2764c45385c5590d63349e98d256908aca1a264179a62c64ac2042995722e49ca18832eca51ca14a23c224224691762fc8b025c8911634a1a2424f8a99ca06d1ca9089f2e21452d05d91623c9686d0ae27c268bf0c2388448e52a457c86a62097394538812c24c45d8cd15216c204d30fc12b23e2da421028689f1ca2fc66aa223e1523492d1ca3582d8691162a48d06906b1128f93207325a538909020945b89914a2a4a135cb9))))
(br 154
(br 108
(br 82
(k 8 24 0x408d72544d8574aba5645c929270a2658a10911314ac9996115149451d4111f4fc4c52712545ccd04cc734ac5d12523e5149da862c219695a921962ce35cc723e4386691f60c15a6688f92a26d590659732765651f09b35c9988340445c5485198e5b89384d9aea587f10e40c498530532544689707310e5693f25a6389d12247c998a316e48c54a5e11f14132c47d3125e52c32cd7254418568d721c5b8ca0319ae4a9430e652c519332461ae508518ab91f11719c9388725468c8b1424197608728c8f15911635cb9)
(br 58
(k 9 26 0x6b82753145c8f95709312b54c710c66b95d0fe0c74c4730692344c5415d42484390229693821c2553112622c691591ac4788d1b432c4a84e90e2b86b8bf1841fc2824d93a48c3988f23e22c999a212a2fc3088b11a1a4830d70e248cb79030aca022562fc9f9274c4c08a1a3e2629d88107313c2e92331c6886b264154658952665084c97711a4ec638ad0c72846896e21a09d2fcd725648c2652711e286999030e62043189f09393a574274732464fc3088b1234c49509d15c4cca11534ec9104f92220ca315306d4ac2452307115c288ad1a22868b891a4e0954342bb6e2a2aa8c48710821444b89895a4ac565552d28f8491060734c45c57721a6dc610434bf564b486108249c4193b1a418e4a902151282aa8a0ac246895a6618e3440ce4fc81917116bb893a3e2341297e22a26c6895a246a0898820a1aa1835cbf09b31c869471164eca991526655c8b9274ac9933411a21c3d91711e4cc4189121a22c409ae344bb)
(k 9 31 0x48c3897e0bf2e55122c5650316e32c5449f18e2545484194212b35c55ca8a3e255490a118452c439a21454ad610419490d12e45b861434479471ae0d1564b0952144638950e227c434a110d1945684ea56938584a912a50c5c8939a252c4e8d228e14693a8211f1aea884cd515545556113f50ccd1552b25245257526652d3b05c52f0da2552b06d564418b710e4fc499361592e25850d454136688938871164ec1a24393a19c8a88699a255590cb2844949186725e56d5109f11521c21c8328e0bc33a862ce32c8686712a3285648713e9386511a4cc968a924645ca39832ea514a189532c4942299a5c5610cd146194a18a93521e84d8cd31c5b8a192f2ec335410999412965652515210645c9d2e62444684d86a4bc245430ba2543291f176454d70cd06b88248ca988d1064cc96aa252425aa0a4e15549ca31470e626c6b9431764ec8b969152524c189d12249d814ac8126212b1fc4c48313a1b43d866aa224c46863b3a126aa8c2a865241ec6381b8988c2668a313e1ac951312821acb71020be50846845819c9531cd70d620c5b93b24e4b45182513a398174bf0bf35d0d15728221a47d3122e4b4a58ca23c11a1fd710da49c9f92d151204a086f12619a5b8a126c4c44ac419472765042fd311162b4cd0ca688136b8a620c235c6d08245c9d8cd0e247cab92315911a23c4591f0ca688251a435c919492a24884888b1590b4a6254d63145504ba8a13342624d87313e5649d94924e6393f2468a93211723e4fc9787f2fc2fc4591a0ca43813a5f89b2666bab227c2a626cd731c6881525f9ae47cad85f9061fc4fa4e04a98e4b5271063984da8624e958a31170950a621c28a4e544459552b24c49114204e8da254a187313e104969ae4c4688c70d449cad09b4ec08a9385d2662a41524897e5cc9d8ad0d2544c197525a2849593113665849c8b9552864ecac8ad0864ac8d2ed01)))
(br 128
(k 9 30 0x1ae4cc274294d71962c65089f49c49d450bb18e458a592f4c48681632046131d2b0cb6048f863a5a2fc58c8d49cbb1024bc58c3913e4342844f0836bccc85288d47c10e4098e1025a9ae0ce9588f02351f35cca94514616cbf2061ae6581ac5297e40c9d8810ae284498409762545a92219629443a7e23e1ae938cb2424f45dcbf0bf4fc459554c42fc40d0d13e2d4508931964d89387d17635c9089f276284294cb4b4a908112aac8a58ad34c13611a488d21526592d1261144e8b534412b4c44f90d2a425a16cbf12e28c40898a06309590bf6041a5170bf24c8f89e8d754435c499591b40f45491614a5084686b90628cb70528811ae308a31cc18e548fa0c25688f89e9164886b96a1269d8939a234c990cb2625743989713e40c568c716e12607a8f895a062844f9990c71b435d0d0a898e4d84e8fa244568d12642653b16a34c4c4871d44c41524a89913d284a89991494bcbc86535c50d2b0d724431cad0d72d42652d0d747c9088f84e8d2505590d71d425aa492f1326884bd3140c0cc88a4093d0ea2d49090e174688a132c49)
(k 9 31 0x4554727e54c4b9592aa4f492a061a46b8409162a4a59271152964fd3b1422ec5288a97e0458d3204aa87d11a5bc4fb4240c4ed6111f27a58435c9320632c9688313e4fca90e203fb0eb488b0a2154aa9712826246995315250849ca56640612a422cb927e9392d20624ca1af21522045e46b972268408cd27a2fc638cb0ce2544f89313d2853113d020a7a548710aa2544ec98820d69102509276a45e4d33367144f8ad2e255496b6a20e27a5ca2a3944f4268bf17611634cda94314e4fc4d9a92c25c999142065a8e938cd22a41c498ad2aa3945d8d32349105c91aaca4224e4bca5925524b2815a494999a920659cb089b2aa4095913f01c93281866a4229450a6223e4688fa7a1ae8386ba924b4b908b2fc868951ca24c638cb282a884585c8958911755a4b78a9a965f46993122aa48d24fc4ad510910b54bc519221442e825062122309690814fc3492717e05d97eac8875e4b90812545453d47c1941e932022cb91a44ed1f13226d492a409114e58d5147cbc93310d16f1ac99106668544cd0c21545d94213b5452d05491a6584189e96909a4344d8a72b2668b522a0f44c9311491635952b0992b45d89e9652922044a8b5244a892d5042dc28c26d53264564b518e32c5248d1522ec839260914f4838ad2b25442e45d97d47d2108f8bb32260c978cb2c2504b4854d0723e4c527204bc93d0990d66683f9522625c921124d1026cc713e20c21ccb2ea4bd4927a28c5f8bb0e6564468931524e84553120e4cc4c42fea882f88b20e1acb7a3e2345453b0921a4cd1172449909532c434872fa15ab08b4a4219648ca09332ae4849da4e0e54849d9310621b4699630fe21c2a8ad14632ca88912844e82b94a66475066a065bc9f89b28621ca58bf1764342e92715235c508a513e1a545)))
(br 82
(br 114
(k 3 4 0xa690d27a504d7)
(br 178
(k 9 27 0x35c4e8890c619c5d8ad494418a48ba28c18821c419ae5486691623ca293f04386751c5d19a1c42296112e204c70c625e448959a6364548830508a91125252b32c5185d86591f25a958d9136174668831d445c9111e11247c6592d27e2c21f4a92f21964888f05245cbf4248390d1892ce23e49c3994310e54c424a331c5685f4a92dc50d3d0672a26b89396a13d31c930d723e4588492221a6686690213f45c6392b14650c5250919a23d4113d16e9d82a4a395135c544615471732c61cd0d28663863a7e2b42a49710223e8493b4b410e35c9e9072ce639270871cc418ad12218e669421061534ac9b14624e5488f36405718d2712219c398830ea5446c893a12284498a3a8611e9d8a190e13d425170a30a328a84a3e25a24d0d10d10d31c5a9512864f55911728e20c498ad2fccb40443425e8696d2ae5e4a5886a862a28f88699a45c434831015654512b4f45688b30a574a48b526648c9286ca7634d031432564fc4d90314e41c8f93d21a2fcb9)
(br 172
(k 9 30 0x569610fa544215475b4d72ea544ca8951362fcb098524a31c30a2fd1f2c223c4d85d9a68489295132c890ce1ae48a422a2b183068486150922435cb927e2b466a4258ca694509364467c8b08b0ad31d515e41212a5796342a46393a0c74949693f10645c6689b1d454499034972988bc9252c62b43a95128a265410208ad4c44092529220c5b9851460ad31ccd1312e415a92a860a6848204a8a4a11cb094112a176848d722445c8f06b9022e49b15130a26d3f36432ca489510947c919411ae9e81524593f1a61549889119a524658674842e4a08d319a32d2513a1d4a28994341366ca060bb282408a327e22e848ad1264f45f85f86b8d21cc3188519624c910950bb4844b88722c504b50bf26447c4b9512422b4a983d044a3e6242389715a28cbc9610e284884a8608547c812824f451c9eb021ae4f44399624e47cb531c10e8b91f27e4ecd914540c1d46c9450811142e86cb0a6443890327a2d48699a21a4849d8cb19a2d49e8d94c501)
(br 134
(k 7 28 0x4bc51912184c716a25c98979404338950d1a3e4b44595d2c235c4995232a3a8810819524888f9411025d9571a60932a4cb051d2d30256cb091f404a89572ba614a2b1228245d7d0cb23e2042a88316e2ec69891284624cd246494938a6a9229a20649d872c2574c68752da154bc9992a21165c94925a23e698a124a33521)
(br 160
(k 9 41 0x14e2d214e5b8bb2d2584a697d25a56c918ad284b79572a64fc69a1249c4ad670c74c48bb2a5e4a48630e22a4418508538ce2a49889d0ea6584191e0c712d048d7528e4a8a14c44e8851126594911a9594b050d753169594618e9789897621c284658cd49c5b88b11e6c81125a4bcaa69084292620cb18bca8652cb095b1754c4365491214bc31c8717526224c4287136a4f4ad1212dc698cd35c28628c9893d0fe22c5d88d2465489091e18e334a11129282b53b17524a4bc4488f22e6c88b40c35c4a865a1224a9794b0fe1ae5b826c45a4a20c3a99a34c5d88f26229c225210a12b48102a5090874c4b3921126274cb1092ec4589092b35c2a5250849962145693120415a98a06212478a494e256212909a6488224952921fc4e8448bb22e2dc338a386a49ca909524c669792ce40c6b9252fc4f45f89713a4b442893146095936638a72ae5245092a0b6408b70954fc54849906244458959ae40c4784252b45c4f45f8a91062dcab9032f259c478a11aeda8d32640cd2a44c4951169594704a2623991710213664454a4a12a4788d2122ea5389597ea286b96a08949d07045d2725628c498a120e29c9e9762564c46b94b10928459d270c6334498a3167364c710926623c9892d2a2262a38a320e08e23c29d4922e22e438a149ccb0c71ae50c32d2b19a5444996a2a24ec9986c8bb45c5094525a28c41a5e256112a489110a204518871264ec6c88315219a8b88f22c2544095b12b31c538a49525b8364a4a562626591708f2a53f0a90c71492a4690c732c4297e2d20cb58d431421325389ea5a5b4a48a497e2249d88f40d01)
(k 9 38 0x22ca702a8b617489089214b916e31c4b8952660e4d717e40c4989b11e32c5249595136a508508d76342a45da4e1fc23e939060612e454a629097913a12a07f4acae9272a652cdc88720659d3136429c25e6ca6220c6b95124e5e4a58544979b2968a49a627431cb716a21c5f8ce044a42638a32ea2d4658bf0c645c8188b2f212a26c5b88719628d311d45245c895a4e4fca8a0e17e1d45099a09da921764eca90bb49c3353106918e5a44d97527e2fc5a9121730aa4c44b8b51426b8d33725c875484525032c69e8284a18a74acae9030ca2044e859cd925e5e466aa24fc8b8bf20e5a5450a927a34c989450d9334818b517e5e491012a51caf89d365310ce524698a74ac328b520e2fc4893d2642ee1471c54fca929254c45a76909791b22544394b11f30252cbc95f14e4fca492131c3068fac62ce35ca396e2664fcbc97e25a9786392b1968183643088147c9912117e17e21ca90cb1492be6387310e9585196e2426b95328a2566c82fca912b524bb041a5651c5396f2f64cc9794b17ecb829c612421cc9b2f29889d93329231c8396325e4fc818994f42762d22fd8748517121163262548d928a5e4a899a8085f860cc72ae194988d314e2fc488a39d31a6335211720c7224b99020a39126393212a4185f9a72a51f1171722fc9b11f12a1d4a989b10229c6991e13d17628c4596128a52c969852ba54c9f99911e20c489121525fa8617e20290af627e2e45d95d48c31c50d212e62fcb088319a55c3a93d12a49c9193132d09))))))
(br 92
(k 6 28 0x1852a2a289b266a691a134308712c24ec5093d15241c9584fa421a44f49098528a5448392b1123641026c8a128a33469a1a2b48525a2d48a9250da40c194869031361165f8ad4c4688e5)
(br 160
(br 76
(k 9 31 0xaab165f8639ae12a35891a862562e84536a1a49688f15965423c910ca26d3122e594334c711625c488650be2a44e88514e23c51a7624eab82aa9592a2fcac88516e28c49c830d6194479b213d25e6388336a2b4a112603992a9584a97e28c1d5174b42fc35c2dca131c204d912b0e26693f11eb285d46912b334498a112255c9388f05f2aa6cc42a8691a12050a564bcb734c28e2dd31126204ac8910d717e2a450893276564a589599a2444c49f1a62b4ad86caaa27645c418d314255c428932b252c7512b1b234ca592f1425952d42447ade12731c12b48c7501f24e28c229b20e64995316350c5099a23c26d171232441b52d0ca688b514918e27ca58989090d731cbf1551cc2fc5b89326c31c989422b49f8a72b650c8185d4690a12624d9671462ca48a5616e20c5188f1265a849a760d72d4d313b3450104c4692fc9d81524cc3597e08522ccd4ac4889b13e31c424812f25641ac96a466c85f92322e33448aaa24c4785fa0609b18e2044696714695854922564478d72aa40c9d85f95a24c4ad5b404424d351413635d0122e33415548cd125e234308a312a40c968a12563a86b96a868e50cd1b231c9f9592a625cab84d96e1a24f5331315242dd0d09b23c344a10cd45c4f523091514345271a62d51512712d31d07)
(br 90
(k 6 15 0xc58d2939a2a492b1ca484404a90cd2dc8686698e2ec6985cca92a21d49889d14e4549292b15a6b8658d708e50c8189321a34c89)
(br 64
(k 9 29 0x4041d449ccb2244e93649c3986725624e8084d858d5928e93917206658650ba23c519b21b24046912523413a8092a19614234a624549184d8939332a619c4592d22a4fc9593a48c4a8a309b1ae988831ca29cb71a62e6364439760655248a92512522a594ba8312a2cc9450895645195a1b219424a65824a6268880a8a3943451513648824a489592464ac9f88090a34c229961c45b89392a12a4d84a892202aa810a26cd94043f8831263442a942454569313342ca979750518d74bc3197528654c658658ea0ea4a8baa622eaaa88317534c48a56176a5865ab224e35a5d52b1172b4499571754bc306aaa7e6689588324e55c4988f1b232d231ca84863895a1219a49c194cb06b21c9993f29622c96a0228c9182094219c4246586a0ce488338d720c5544cd2b29256c9193125a494b70832ec7288f2a433415549c519331060e4368cb2843084d10a40cb4869276334d092d36a9597508f1ae284a922a394aca420b28bb404a912a274508894341a212a80a4e12aa2923146153344458e522a45c8689328635c9092321c28c4395234d07)
(k 8 31 0x35c1753d04e5bccf9452a652cbaa1234c9f9572c6565471755f40a327a638cc9a29586c9ae56cb702e85b9b28489128a6681acd9142244539792b255c47a4624635c9312b2468180d23652b2ca2fc11e5490a848d11265654912324e55c8b89b1a6274a489132c1b23443a9430b74ed2b2f25644a88f2925544489d15a0b196eb39592aa51c478b2a922144f8a10a317d58c3995332c4584f94e9382dd651b2848d30b70ba5d88492610a254aa93b2b224c659510ea5144f9ae80824e548750aa34c6893b334b2880aaa202cc89314e27a6b880a9250c51449cd92ea2a559246998be89b1ae83803aa5663942848bb1362b44197512659c8188f17e32c654d12f20ca548aaa922444248517541caca4239448515054a8e2dc8195912634c19a5a46703916e21c8313e2743a8c71124ec4d8bb15a544d10a148c51c48b6a25ca28d749422d0d))))
(k 9 28 0x10a24c4684054513a5f9812a21d49d85fa5a24e4d84a91724e569031524cc153434d913e1cc9d93320650c5391f4c42fc7d15148c224a31314541d50d254b89332fc849b2594ab93b10d56c6b91f1022a44294514e45cc099a22e5c45493110135d3d20e212698668918555993168f95313e1144d89d286435313447289b22e47c4a95336445d0906ca2e498a9aa2564b486c95349c4248112b4f41d46b8852845184d93d08116e25cd70d641c730d72122fc7d10d2123281125f90135c2a4b710241c2fd2b1461f49d09898e404d11a60954ac18e544af94317e988250d227c229a234c5088127e564b49170814248399a04a98e2048189d0fa284328a723e988d31a22aa9e8a9a5a27c4790721a918e5040a9226640cae8d327e4ad011335449184d9231266044095910a13e548bb20234d21090a8631c5f84f44a9522851f09227a4e8508aa152428809b223e6989f13d3025844f95135c91a122aa584b889f2b21a413684a7a6146b9010951261d4bf0955e46a484aca24224855102214ba951132364cd1ca21a1a64fc4d9331968095125641c66a8a46a9a16e31cb50908329960a92ecd70a4a9a3450d2342ecd31363944a8cd24a4549881d48fa62167364a94349795122e4f49f847ca92fa5450919624c4e8848753444c4cd534262a48d74ac4f49890140c4c49394928a42454842a1a369210aa49449d1512a5f8ad16a22491))))))
(br 148
(br 128
(k 8 31 0xb51d4434b398b19a6bc1546b9062fca50ad2341536bd492621649598325e53c5954112b28c4f90932209b5055709f4ec5391f25a26254c5fa1a4c86b92b2ec45c968a313e9984f86ba2e52445ccd242434d313d0e658c2566993527c9888ba42242a78484d729c45c6b0fa2944244990e1ae4e8b1ab625c4aca998731c26ca30771068f8a993314e34c499411124ac5da1a5089093d11a8f8d721a60c4489d0f259c988991814d45d849a5e4cc3e89a9452fc9094913d4b4650f628ac289d94617e438b507713d35ca521223e638852a44ecc594f0a799a6285713252426ca314920c508574a698a9092d0a508b0419520ccce84714a2d44286f4fc879ab33414cc547c256b18a309b52458d3b25a47d2f096906b38334a513284862862a5616cbb0cd4cc2d43288526a242508ad34c21c2390929c54c5053322e4c4a283c9531a534d491214d424c998d33065744595319a4d50f35c81)
(br 108
(k 9 26 0x21a13121a4fa9654cb492d28256c4344d93352c509061524993b326102a98731635a44d5272824b4d70b8a1a978418295313353f0d70d752ca889747c152a593f17e5043992d23e1844695a1ae2fcc99832b21e45089b2661cca892f09f3350f0b08931322b45096d24e6b8cd25e24a5f9672e24cc24d0d45c17229450a6a4fc5689f48c11f2e4830c22343a8a12825845f94625e29e6b89b2122b458456a2e5444f9762a615a8f82624d9912f652cb2ab660c918bb43cc709187d2a65a48b17245c12e4d86286112e19c03c5490d23e1cc4d84f8852623e9164185f22e2824c4568992fccd0cd1063d820c3989d172204a485358c4b83709617c3d98b276358a109b03e8a90c247c830e61dc53c528590d61dc119164ec4d90d33426c2c98e17e4e8a10c3ace60c4fcc72926280ca1e48aa9e59ca496314a1dc8126217c9d89b0962fc48c592e4a30639631720964d9462fcd99a335e9783992f2a660d0f0434a361c338ad15222c879232ec1ccd71414cd2b)
(br 132
(k 8 23 0x10a5146298b31a5fc4f89b45ca082b57f48447d3118e4940ee63a1e09d314a0839aca5c4a894f1524c44092535c27a4bcb7a8a5c4568cd14a4bd1734c27ca327e1160fa284a331c43ca91af1ae276b38cd54c4ec97a621460639428786d2e259c9f9571163998a14654d210cd25e2ca6b86f13a2944d8c72422a41cdaf1173149f8b2946a08242a998e214548d314a4b83c83ca5e3345c99d10e1ac2148b27e1f4284c51462a45d921262418a097e19a55c50a460da0855145291635c5d8751420409a62fd4518e8b845917314294a909d94a90a3e958e5)
(k 9 27 0x1765193112e528cd0bf22c2184595a284a90a52643349194e1cc4ac2f9a626c4acc50348409765484708b43c5f85b0f606d47cd3055d8748445a5656c3598b18a26c4c9ae0bf2a496a660d714254835d31081334908ad17614a919170a7264a8a3e2c60d2459412564fc4c9511ca2b54910a1169685a93625e698c520c06f136d78e64f43086b0b64bc43c4f52b21a59cc704d88558ccd13147c1849717f2aea581452b12b31d2314b12e2564da4212b48c22d0f29c43d331210813143087f12e2c6668548ee1ae4846693158452424ed5aae43c2e88727e61c72aa618a9189090a24235d2d042a56435511314cc8301f8469494ac8a84390a23e48d0f086132568d722c5450d22e2a69087b0a61329685d14a4ccbf04c9653161544ba565842e949102077274409610a626c2146b31c31d2d11f4343349f171314908e528c28c31c5191707747cc513e274909510c21fc548a71ae234a10a4853c81434205172424ed2b07a52c121204a51172843684593a2423b89935c45c9095a21a48523099242968508cd43c284295214f40a28f90d1491a4ce8a1276988e534cb913511f13124a26a5256335c485850194cd20d651a14ec25a6b8b62425d8cd4d435c7925a2844e8a325e2ec8ba1e0d29189885048135d4510d181204871312d427a6b8a0a2e4fca49850b648c2f88715a29c9910a5485692e34c3989b1ca1f46389d98a2fc93))))
(br 154
(br 108
(k 9 30 0x869531268084e90145c505330994c42d845906204d70771026688095a4ec2024c8c217e3c8334ad1029586692e49c204b901451720247c98a265282e52b102262498da1ae08120c6b8ad3349f08b90f14547c96855d4540422e49afa5bc2356125617e44d5335c4bd4d27649c234b908121c2e5250b9102334a52a42e45288109d1312e4d70549729185f26620c4f86b1ec106668ad2564cc4351313e5bc939a212347c1b9830ca4bccf96727623e4c49185d25e43423955256899270be63853d130b627c4b89d21e14f1324ec4986b44c808c72ee274988d70b90ee48ccc9692aa20c6b9492b214ac188147c20d5713e29e48c2651f14a4549293b05ca9e898970bf96717295a6224c55d5922e6686ba1e458275734bc35c7b1cc4bca590d18e508344830a897247c4591324e04a344a49270c24c8590529723ca561025485c8ca2569d84c8ea19a4685c98e2742346394915251ca10cd1a24384c8d14045f94611708d294a1106584a793121a564328509520e63494b0a522c20cd10408a52768994608994a3b9550d24c43a86d18e4344990e27c45c54c4190e1b45095a5d89d897a262a6a78690a151444d2d0735e48a8a7a622569388989956444c358931945949393a25a565491311424eca789d40411a639762564c45697220225c25e50a5651c4e89788e2e45d88329e4cca512f43c20c409330d2674968a1126524a292f2b24049f12b0412ca5244998e2844f8cd15b1941cc691722042858307521d250a28ca2565c97e19a6b89392b0abab28094909593298818e3aaea4e81cc751b42e45c49593e408989760d2266408208e620cd70958a3126639333021b4418bb10235c65131081544aa8930411d4928352c2154cd4349b)
(br 128
(k 9 36 0x1324c41684d0ae4b4da90d31c264750d620ca78930ca8a52a65742a981262bc95544c44c493325f4b796128a25c4e8a70991a22543493310653c4991324229c8111a13247c6895a1269d826c6922621e2043e8a713e14c4d96122c9e92135c2624d9810fa28c9d8d12d422e4e8a52561549889f12e204908a70fa2544344a9261ec5a8a30d25bc3c8b2049a8a4c4a496f2564c85314e4cc4a87b1065e44b8ad0992d42b8a314a069344be9611e4bf113093041926a289790211324c9d1134b444ca507e1269093d04e9325f84990e4ec4f45fa1e0ca2fc438b66b83f94611a6887b07d31ca905cc9944c26451a622624995710f146939212ce1245484c94935ca791f0d61ec418a72844ac2048b953116434d705921c9d8979a21429e8a30810d745c4189511a09313a3b90e1269d86ba1e29c458ad1a21461f9525d85a84f4438bf2264b4d72743a8ad2423443c93b2f269868868a3e5149882824090f0ea22e4cc989a61ec4f93a0fa458c08d25849e9ae29266454c990a64f46892a1a25688f94e1324d8a894a1ae90847cd12c23c84e8a09166046897e0d11dc2749b31d59)
(k 9 25 0x1690b62948b08b2625384d1211a4234cd21e2624f84c489a764d89d8c721a20c9909927434c989425945452d09b524b915212b2648694907731ca793d4c42e88f8fe29c508832e4548a52ca4b4a30791d406228c4b85d0fa1a4528a72464c8a90f620c4d846a425f89b14e2c24691725a1f45248f9465c95914909f1365c8bf5bc5a44916a146508a90b8aa24c9490d2409650921e45394d16a5e48b87312a2a44c8ca2ae908750509361fc8f8878751dc1fd4908d2fd5305095723ea892b2aa1acb088d0d22a50d09b05c4519134ac8a87b26d3b2ae4b45489921a0ea508adaa62263b8518b947c3f92331cd10a90e29af5cca888730255c969a245c5549192d2642b66890f4ec3345392127625c878831428f8a98b223e69851ccd2fca489d28a4982a64d898a2629c1856111f154524492a22a6ac8ac88d0b256834ade688d31521528689d28a294bb0a110d0698bf2929589f264b78a90ba2944ed211424ccb925a26c4989511a45c3a9ae1a60a88bb4345697d2a6898a715953cb78b194f55c54d27153524234a4ac22265488687515254466a566886697e22e528d713a51541)))
(br 82
(br 166
(k 9 33 0x314519510c726c508d300a29c256638b22fc5250d08fa1a54c5c9311161766392718728e4cc9892325a0725c98a13eac8cd17e224d30d253c2d91f2621e4c38a710e20c4298d25a2548688b2ea6846293d0ea194b789b35c1168682b98e63448c6117e548e54841068f850a8a226638638ee5244c94717243c4d84a97e23e538e542428a5d94f0d3434c58772c6334a4886a562ce9e97926256c628629362fc4c8e51aea0854c9088fa1a4f4d70812149f967063a5e4cc9e93110d47c9f897136898899461ae87844ca98ee35c3d9610c726c28d0f26620d2d08111226c7312121aa7844ca909b2643c91f2920ea47c8996928c44c894ac09b5248498e25c9994224253818ea489f29e9891726629c86850a2635ca28971761464e84daf26280ee44946145224832f262cb085f1ae314998a71361523c99a21a3125486922e5fa021512f28f9490a905198e958412a652cb9a6228447c8126658447d2712727c9d814695a624d8a28c73344ac9da7e09b106574a32665cc204cd1162a49194b10ea0851427d314ac878872b2a785da120ee22d1708335cd9)
(br 178
(k 9 24 0x14213d31c6b81e463a1a12d31d0927a4d8cd17e0ea2fca310d2ed010851ae334204a117e34c5193324665486ac20a9a7a515170ea3345f8a324622d5d14529252c9193314e53c5d8bf19a27c6baa208118528e968832b252422d1f27a1168b8bb4042ba4349b2848719549431c524bb0ea5845192d28e53c4088514226c5194732a2268b95931ca784299a4f4335274044348314e102698bf1171426ba821492843a94f19a1328092503a88519a9587b29e22d5d10947c998a31a629c44ca7881028cc743c22d130161bc2fa5627ca58a708134c891ae9d82246110a4e85244b13e5c818e5d94f28e1ec6691706f22c8794927a25d012464cc2645d90619a42486ac22745f8b92a40a6638204c516110f314ae99d0ad902b389d8826393326c18a969532a248c848b92662b53f04087d264ca9331dc2264ecad98ec284241dd2f0a663a9218a418a4af225e25a1cd1310e48ca10c51132025fcbc96f1135842398524a174bb13a2e46385f2928b86395929248c4e95209b494a390f2ae574a892d28a4bc998b935c276958a30ee2a463845a2e4f8204c53165e49992713a35c978b930a5245088093b27c43a9e6c8e5)
(k 9 29 0xa88314519722ec0ee8998e1124d863a1290831d092f235c5f94f14e15c919331523482ed211cc225451492740bb276b089b2049f8ad055d812051f29e27cd91210b09b24fc4da5a2a2979472663346b89d14e2fcad94f1ca3a81cd171470814ed211754fc4fd3321e80847d0922e2a45c93209d40463a7a27e21cbe94b362684c896124a6049192d22e5445ca1a09f3642ec8729235c2e52117e40444c6293d29e2fc6b88312a4049919543448ca74c427444d0103b8a107f61c08b59c89142808ad262898ae90d24214c439492b64d84d92e18aa584c8b663889a4613a31c7b0a14cc1842642250931ca310d24227c1cca153c1dc831ca2024ac8699a1765244293b2a41762a50d09d45c569250a94c44695d2564ecd70a49760b2628cd062a261644a9332464c8264c72b251c5d98310e604a788529226ca30bb20c285211ca4944050d1520a2a028b9311321a44d9ae4086685d89794b26c334ae95b0ba28c7532a27e9892515a1991d4518b218a4c48728e6389f90653c14c3348327c4ec9395929659c5d94f10622d4902148108113cb796115a21c4f9763346385f2928b8639520a910689a8a52cb99592c21ec66a2e11345c812662668096f28e2344f95729e4c426d491134bcae9ae6c82ed011323348494e1521d48b9212fd41081256544a986523e4fc2a63492b17e47c9e9310f21944385b484868951ca274d3)))
(br 76
(br 166
(k 9 27 0xd11a2809692aa20296a2635c315490d15640328997e62c54ca112b4c45a8a590d3641366c93124643c3652b0c528c2286551472835d0d17e4f4a913f2261368090f15247cc70d915231c9d0d10d14c4c583a98e35ca290f1ca2749ea4e1aeb784ccd734c12a6389f1ae13a428a712f34c1dca796f1d472a1226653cbca02202a0863a62898a7a3e29c364bf10d61c4ac808fe0a9a624d8a723e53caca8a202434959ae18e344951ca2d4404a904b4c521a43d012825245a8ca16d434ac88998e1f4309810a3514b493b1ca4085fade20244c44d0d274344868c749c31cbc8d718a1a298a7a13d404d30930d7504a89311422546c84998e28c5386393625e698e5425d90688e642405c4f48f8ea27c4c50f24663863a8a18e4985050945c2d4a9063a62b78689a66684b498983131664a591f2b233643d2721244c4ac93b16212b798e1aca78bf14e4cc918831ae2964243449b106524ae8d913d35ca094f26648c6688f8954c45a8e513b26248c9e8cd3145faa62a22029f9332924c46ca1a202142849a6bf8316256969065548508108110a968cd88a5fc3e93b19152468a6228447d0906527a9f84481dc9d4ac6887f31c49ce5131434b9)
(k 9 32 0x185292364b79450a4a4e4f49993b4040c721480aaa9888095a18e1a2988ea10e4e898a9e25a5384d886a265f849c9b2d427a63955292094b795327648ca78a710628c9392d13e2543aa122021b244d3117e21a8f90924624c9998110945c9693d314404d311728a11f4c49198e2a28699a0e64c48798b2de09345d2f2c6604a8898a5a60c9d9331534f42044ea1229c699ae394514c08bf149344a913121a8a822d3125a524a78aca624ac75434999364b4329a252c2564da7a18e4a85908d1ac4acbf09317ea3819c398430b62d43289526c3594f27c0bf3451349c594a703350d26c959235bc4ac3987528c10a44c9f83d0928688b15355ca48399b245c45d3d25a19493823aea2d44a90608315a8a93d10a2fc9585092a2d45390e394334a389f2461ac418870e653c5f91722a6286895227444cd70639954c43588910653c08e4597e31444cd70a918e49cb68ba25a8b88111aa28628a2a262b43f8b50c54345f8cc8732744355111728a4988b92f3643646b95127c35c44c930d745c958ad14e4ec5a9520ee0854b44fc6725651c8b889a4e4d81f0b61bc438972ce638629532ea2346c94f03e2fd6f1310c744c4f8a90a949c968a717e274a305949b24e8998b12629c5f96329e54c9996f2ea4ecd14044b4142a2a565d4469650ea2d49e92f26648cb78cd22a524729a627e27ea285f1262b45094905688a1645089591606f44c3487f2e625c7511348c0454907724cc707319a69810a69a564fc6b04f8ee4e86992f2b21644194b1264b4a39952aa524ba8c52024c4ab889a4e6b83342d85931c518519a614624c570a3314950c50c528a5946b8d34ad4f09f29c4c4aa89318a5f81cd2b29e2566982a666a5648c8112b1ac34c95292564a589d17e0c74ad015bc2545f96f18e20ca91ca84a822ca394345492ea45c8f95518e2b44f8d70a22d26289da2a514b9))
(br 152
(k 6 15 0x3453b524d12eab489d0a24244ecbb18e334334a910135c4eca48c521a35c4992522a44c9f9275f440468a9a27e3a959)
(br 70
(k 9 28 0x34d0126648c4592b1132a4638539a2284302aca4e2aa49cba9654f44053b09d1d434465054a1a4a82a51314e20ca79010e6154544b909534c554808932fc3287548423e90880ab22a4ba9651b2514cd068a7a27a508a910a26cbe8a71ae2fc6c89e9725bc2046397552447d0113d5845549e93a10147d4514548d091ca1362a6508d92b22b4728a492a1242c892952102418a717e274a28d71465d441142aa8874ac2054512629c228592465c45d4ad1161024a86b9521b231c9d17e0c72aa5843a8b293d45ca98b2a4e21c9f9421024e9710c73342eca917e0a112620d1709d4bcd744c2a43346b93e5144389524e5354f04eaca5d5491ca8493313f06ba761166c9732ae1ae9392f0a21b24d9090b213a438ad0871ae5081068b9b23349f8ad1a639a8a24e2fc9f9a12665e5550aaab2a48409a2808aaa2a0931a22a86d2b61243288522a1a2668e50a1494334830729a2a78d315229c5fa421a2484514411266642a95929212644c9d43541)
(k 9 30 0x35d2b18e142050a265d44992f4244193335c9695b18e8b81246b847404cd1ca112688a292d2920d3284aa93f0da49c4597542431d5b0473344054f0890d74055908948c7290e04bc2a897882959452844995b1a252c424ad31ca78809ae5d411ccd1ca4d844d5931431c5088b1062026985d0a2afa4a8b498a21220234d131a25d4999274ec2b4cd043a02a78428c535c5a8e51a4585150a149424c9193300de209ae20d1718731c31d3f2468984d85f12620c8b92e1364f86b8971a40834951730653c9fa960d61dc4f94f22651858425d1744ca790e22645c4052b1ae66824ab19492de53d81344d9026c66a022756902a9423344f86d36441810eb492d514951015d41acad2462d48a8e50d9344405551134cc364998b515a55c4594f35c26c6ba922d292ae2112334214d9035d2512e8b9092662145a94f1ca4fc969232764986b942126638a32a431c629612a62249d92f44cc4897ae6809811b218a34c41aea2566695b0a12a49982e6978d92568b95b35c4255512f48c31cad95327e2a49d8831a635c6295526648c6caae2266a46b94518a9384046ca8aa78b51ca2aa688959755254d0ad1132a43122a513284928e522a13b2246b98a34d2112518a3942b49b1ae484a705d8209a218a808cd2aa18ab2959152898a729235d0d)))))))))))
(br 103
(br 139
(br 88
(br 137
(br 128
(k 8 23 0xb2ad28f95b2de26ca08a1a324f41dd2f06d4844bd8724e232a58a2b1e604b981cc529352bcc38ae89da6a2b29094b04e2323148114b15a8f84096e6988f89b2969c88f87914a5985d8af0fe5cca589b58c2dd3f4dc2ec4d91e28a47c698af30c23e9093d2822ed5313b08134c23d4b14a26a9f8af23e4bc1ed5340c15227c8118a2da5787b0d315c3f89d92e136c784d91e0e68f89d94a0f2145464a595514a36e548670b226a464568751e44c83c98a26e505ab4ecb309b12e23c578d204da429d9811323149396b2e65949b94527a5055313530c4849f89aade30c3f92f12e54d0316c1123148f15a2342049b0e61bc1dc4489f1365483b8ae2a6b987b1762bccb)
(br 140
(k 8 26 0x565650d21545052517152c658cd0b29030f6274d324632c578cd0814949f0972ca3355b16553452cb0b0a091ade1a692ae22b49b8d90592bc5c56b24411e1e4669030fe4b43dade25c618d315e504c516a08f27c5482511a50c4e98f332574339032463646184f996a2834c4b8d65b827d0316e4b4a289b0d3186568af29a5c84e8a08d30fa28a928912d2534b892125e9d89b9212ba49dab1452c259493b1e6645641658f33a20e4cd671332dc5857109b23c204c34b44ec4887d48c594d909d31e564af0a5a4a5946c9725d8cca8208c3d8c312234c57aca4845349525e1969b8a2ac24b45bc4c98320630c9693319a5a84a9451a2484c892725e60cb48d92665858512328a9e89b92d2ca2e8b7a4a16723cc50a0ada9f8a2a862ce50cc192f2ee364b096b1a95955d1a129a484b09722d6574a59412da334254b75c539)
(k 9 26 0x48cbb1524fc4fc910794dc28248cbb0562456306f0f23d8488b89631a21bc9f92d2ccb90732344c8b73643443e95e1725850312e2062ccc307327c729551a613b18625ca292316e58c579b24dc2bc25423c3aa6e046d496d364cc89b8f64944dc911372245b89f2ec4ed031375ac6988184b8590d324630c914d41dc990bb23c18c3518a24a2465793e0911dc9e8d911e4b46284b47727cb3057976138488971bc2ec2bc7b3442ccb70d3294b94e44e43983982ec3ba6e30c9f87b1224a83991e26a3c848afe6c8ad13927caa9960de0ad0bb2cc9383d2860d46283887f27c6897216cb69414e44b4578c52aa254b719623c5293605c9764fcd90489410e62549988d25a2dcd958c58ca513e2245689b12e30c3c8e52aa5346990230e14d2ec5bd5326e26ebf81195a6252d12250c2b44893917256d3f0ad8a916a31496ab21964f8ac97625a9987b4ec9e85c85ca6e26caf1332c22bcd306193912a2a4254b308f2ed5927a344a9a3e11e7284f9592b6818655871874944fd1f0b934cad9990b9136578e50b915347d5513b15e998395610b22e45696d15234d2d5c42449d90313e2ec61ca927e2066985d93b1a69b8659034e42e4548812e23449c82b91e8f85d89b0e650c3a8a515227c688952bc26ce54d42ce9b93f0bb4b5414840f659a824787b32c4ecb73643f9631ca27c48cbb1020d94e46f11f2b22dc56aaa166a68379070fe2bc398ad26e58c409551ca27c5dad21393657312e17630cb98ad34c3649d8b340c33e0f69a8750b35044d4b94e42ccd91ca2b44c8810fe40c4b9a21b21ed5b023c7720e6c83d9a24f4aa87f13930c7285c93e25c6985c976a586c825cd32aa1b25985da8241d3b0bb2825780ac8f32c3655b4942bc3487528232c3e8b71524d86583787d1ec698364cb2bcad8972061a223cbb09530c1d49b4b49d)))
(br 157
(br 128
(k 8 25 0x9252c9b8b09070f634caf1371dc7289f12eac98f19628a479270e40729b88f2c6314b598f2fe0fa4dade18641d8b0bb1a6a98ae81dc9e96127e48a6a50c8f95312a2ec458d326e26cb301c98634d4710726a818a29711591b45499a12134c488af0d656c2f87720e15e8188191e32c9b8de23251412ac59551195151f27a5c430d2f1191bc26d6b0b99369a86993516a224549871562443c9474dc1226988f1762b8464c349c56c8ca060ae4fccb17426c8391f08b0b2598cd069093a32a2890aa622a3c96f2c26188f8690b269825c3b8b30f2484b391f0fa5545a9a6165371370da9a84d88f0fa4484d8cb2a42b69a8cd25e819021364bc9a9210f24e44a8a924e2bc4c8b32dc5b423d612ca2b6b7893a8a0ae9a9390e61768f90315e41c2b53705352125ec387324e41c9a9614f4a5)
(br 140
(k 9 25 0x2b651ca08b395e11e2ed431af0f660c9999b47c48d390af048902618b71a2b292718727e6684885b12e1dc2e9390c32ec37936286878b2862ab663cd996b15748c23d4716e4fd7114328e594d32de26c6f0ba68c3984d845976a289cae62acda82d9451322acd30c52e43150304098a1c8409594944e46996e17156d2305bade514d912a15b16c968cd27a2e52712315a4f42e90f2e66184e50350c30d1f2cc2aeba97717643c9c97f27e63cb594d25a26618a8794d296a284cc9117627c4e87221e2e93d16151c50c6f19147c2ac3995e13323d6f32c28657865a8e65469855afe40c668d897f1655ad45147564564ad21e2b25d82bc8fa462ccad95915a43c5d9471363157109195e32c4588f1364e82bd2324ea0851c55a462cc1e8b28b518a9c89195a26c1d45d0971dc254a3a8a13a878ac976164c30b31522b2156a384895a514c313327c5d44e85b2ec4858712e28e1665da4e1865c456a4627e8185149d43c1769991f21e51cd320426c5d96e24a20ebf9710b360c27d3d26656c41d4709f26c12262a3e0d348cad13d43c514879ab2ec1a65996e5cb161855142c87515a56cb084da5a2a4688baa4219aa094b0ad08f2864d869a9a2dca08b52ec2ecaf0af32d37)
(k 9 32 0x2ae45441daf20e23cd12ecc1868a6625c568998f61722f9731bd58441cc325a16c2ec62c61a3e3b8a5936246a084592d0d68185592332ca98b74e4ad847cb90bb10740c6193f62c345150b954c30c9b173584728b719611e51491a821365493549411e65ade0af32d3d1634dc05d91f494b92e64ccb092d156134a096d2aa16c56a721e4659372865986586595a40c5b89715e1ec458c3125123504bb08f66c5cc5053d2c2a1892b520d150d470bb28e2b507036ade2e4b69652a6b184b491a7a594a3896ade2ac668b90ea4bcc2ae224a54d1f1072824f4b297125a2cc9784508d2b45fcb6a2a27aa1a8a18b4f461d6f2a6a682cc9d43c18647c4096120e5d8ad16e28aa384ea1e24a81ad22c650c5bd7121e614a291f4d42bcb08919a213a2ed070ab54c20e5d91e33413a838c5916584c308f5bc4944589f11e2444c9330822b4b309197281a721761ac478578ad16623ca39962ac2bc5653d24450d0722a9b9b21252aa4d4a1a3e51c819a60b91769b8d318666c1a6368b326c578a0a2a4cc4dd4709f31426ea395b20666cb08aca2aa18ad83ca6e50d351ca17627a27cb3125282585435c454c9b9333362a45654b1a22969e93547c156a191f2464d4b08b69729c82444fa7a4dc48d4726615a8f89192d31625a9b89195e5d8ac9862de9c99613959c919412d250cb092d53521)))
(br 147
(k 8 27 0x1ab2b65985f2ce2bca39b258c1564f4d94cc26cbb07e22c21e918b627a3495324a484aa9012ed236dca290f2e62bc399152ce10f564d91a22322d4a6a7216528e8c90f22a344399212cec58918af4a4485550a28729287d031a864d8555b7174161564b298927e23c918bb28e68519059aca534999864a4b39551a2484810aa8bb48c104815045cca38619025ac3e82e966b484a4790e22543e8751021cc999732942b4514548a527a5992104708f19d432726ac43c23b3228a30cab16536e51c62a7e143564b98a51e46ad290ab2bd010a1a4214c4a94528e14b40457a824a4a693324656c6caa61554cd3532c59cb9925232394b19392aa2e52d)
(br 162
(k 9 27 0x22c3ea460d6339830f654c15c5589511a19c3985589f274cb119244b592232c3882d0761246889d25254c3987b17c4cc4e8ee1290892ad2358c115410465392ad031472825949486d13e698e511f11f40c9793526e2dd0114314359c2323ea664d8a0aaa0ae2529198a15e1dc4e42fa460be218b705f23c3f8970cb22c32c530cf84f48c9c8e512e43c7312958c41c52d1f12d4dcad87f16e25c87a6620e69856c7340c32c9b90312948c69a8219622c4a54b4042866590726ca50a51b24b447c92a062dc2cc534a5855ae223e59a7256c9b83b98a1665292522a2e2c192d01ad39322b294b1a22b49290f40d231390b2a0e919b925a654c494d5842ec811715a460cb588b4d43642440e6459150be43c9b94b16e9c9191634942ecaf2342062cc9f92d1b46c89912e2e84ea9a59441ca50b331458c9f88b18a17c810ab0bb4e5355640d65d8b316e4948a96912e52c87a5213d40c2dc5994b1022724895528e1292cc569768f9351394dc40c5da0e13252d2d0912bcd309e96652c9a93710726e25cae8d12e22449c9554cca19365c81b241c5991947d392e251caa94115a2963b87b13e1b299848d07232818919032bc8788186982f9568f8af11256d0110715e50c9b3341dc176495192043f89715e0c4368c50812445649514b40c47c488950d62bcb0a8e25a40ca9a8227a47cb313326c2b4578409222541c86d32c4e4244770952ec4080b2821768c88ca8e24629832c5d84748c1ea0e6c9551190cb4cc96894a7225c5d92343c272489432b64642454713911440c6d15a14b15d4643992217c3b88cab625c3d96914a8f856a5255422c3b97626c22c0e6409769690f2e447c6589121e52cb094111f1dc41cb94d44e4879552d22968c95b27a13550d2909aa861fc2d8672ea24481902296a992f404c3)
(br 102
(k 8 26 0x5592922c548af0b64bc34d3d0f64ccb889f1071dc2e43b9660a94f503094a3e485371292ea5c5191035042948a9b20be156479165bcc326e2ccd581b2558c348c818a620eba883ad6246ad861a7e2ea40caa90f2d64fcb792926ebb88f92546430c8195e1b24643324a4b311e9e8b623240d4b13f0d948cad13f1355d5331121332cc770b30af4cc7b08b10115a558970f62465989f2d6316404a9a062e641d6f15e1162cc39a6e69ab20d92cc808619162020918ce559b25bcadae6246a086195e1163b856a6615e448998f626a504448af22a81ac616652c5288124a15e8384d1862a6b183d95650c9b)
(k 9 28 0x24a9e89ca2a1ecad94b2a61643b9331022b51f13d17329627aad8a5a722a96504a0ee8f89c8a65985986a48452c17c51caf266454ab1b283827c569612ca6c90722a2bcb498b21e59c2bd432425d891855a4a47cd108f95b4953713d15a2048796d296454928d10ee5c43f98b2b615e485335544e49185d8773645b88f0731668189729423e0e24598b2ec5990f2ce56c9e96d0f64dc8aa520694dc9b0b30b30b21ed392525ecad86b08b19c1f86928e25c5798a18a2bd1904b848cb34e44e51f1dc3163996340c4f4ab09912e1ac690b316b40d430a58ee4dcb99470be4b41dc6941c41c9b894976578c587328e8c85990f2aa4dc358358ad4b4a193669848447d190c599694a962e4bf97325e4d4b390727a2bc6c865a425593d232494cc89d1253645c92f07518b22c5995520232d1f0488d92ac3a90117661d5308b22a9484049c84132c8fa9627a3f8808a589e4d822d1f25c47c0fc8b34c87a8623e54d2d0d92522e4a991f1dc2e6658d95bc2528f8459961fc558752b652c23cbb1072042982ec6919614c4087f2b61d4772820ea4a81cd3d23e56ca089ca0e2ec9109491e204ad08b12529655c912521fc578bb464aa84f4cb43c41c578ab25a23c3fa429189a96725e47c47c22d232b69e92d12d2c222a9e95b29664cb914727e8c847cbf8af0ea9c9411b24d4969192de59c3392f2b6928a588112e54c9692f43d031291232969c8ad94b08e8f89c9762ac2cc5302f94b4e4d321e07f4a4ad125504aa8819354041b240452d2947c87a8626d6309b0ba95d18a294a69075c49693522a50446547107282cc890a72242a984094b2e626c59aaa25ab79631b225a1766ca7a16687ab22c64644b90f15e32d294ccc3))))))
(br 148
(br 145
(k 8 21 0xada7a2c230c464991712e45c4695845c8a926e2ac598bb1a65949392522a408204791b2144938af0ba4f4d6b42ac8bc88c8816145296124a49c9ea9624a186364849021ccb197f1965b44e8af14a41c2e53d26ec08358548d90fa47cb18ad3a2624cd8c30712da55c628770fa32c838af1ac92ae256c9390951443cb88d32f2112849612c65fc9290d20e32c9b9152da308658c3212a085c8d923e2325999a21215e51c568774dcc792d33e23c668c327a49d21)
(k 9 27 0x3265da8617c5696128215a9089098a2745a96d05696129251462a0228e9ea4e24e3e85495e0d250c6b069153286548f214c112728e60ba1e44187316a2051901e54316a809410d62bc399a92fe5c48787756c4249e86b15e1cc8c9452cc52c584793640f252813a9793f116a293512e0b955c1e51f2ca2c29f8931962744bd991613648aab2145202389354f41025c8b560422d4110715a4d48f98518a4f48a941484294af50c4850930c59c1665cae25fca18af12d0f29b82d49b9351ca45452ab22b683859976435612825153311907906b17d4fc52c8b13a16622c4f8d910a66c7915e25d4321e619372124c88c841d4323e364c333433423ea1880a96282c085699a43c3b9862a4b095326e224838418ab2665242ed1f0de2a4a992d21e4dca587b56484ac626e224628b50ab1a49e852d1f11f15a40826aaca9247d372e428a569262422429b9610ba528b49210c22749ea5a1728385c88119a5049b9320de484288ab25a2dca395e2022b452d7111f4349e921282584b589b16708f94a90835966968a59372e24349089f166584a096b136c58b088920226c72aae2ca83890844a8257a1212e22c5c85327a12625c578ee172559412c24948697b13627cc30991728c826c52466d712a625c833022965d93d17151c9c85b51f48426ccd2e47289f09a24ca083d21a54c348973344489f2da59ca39591161742a8bb2424f47293518a264334b54044342ccb92bd430a499a166908bb13752c20c8525a514978b89325043350d4ccd3))
(br 82
(br 128
(k 9 26 0x2ea8a60c579732c254c8693929a47c0ba558488690aa4a85913e204478cd2de11e6387713612a83897a3e43409949c97a86a99864249b80ce5d8812542f82d0979362785d0761665589b8ca12a30d0718a1b24784d92f1b26684d4c32a64bc84a3e0ba2cc298932fa5844494127254c4091f0e665a760c730c4b88515e24c419350ee1434d41869a9664090715347c869371e428a4e56d16d2e69d89da6e10225e9d95b244225830ca66429a4c8a920ebc89dac21026c8365374f43652713b0b33644f49ca8a4c87713e2bc9f92727a194ad9912f2c2834ac26644e45110d204ac8911cab289b82ed2f594a998f1265cc18a9ba761366694313b4fc4349f8c5276ad93d05912a93842a96a08b38a1a82132868a0a765bcb093d296b88b990d102102a093d29a6589d8931962a45793713631c5b84dd4b11f56c5853b12a26cb30a90b25d89d96126e52c2b46527a2866385913947c6582e91e5ccd94d5130af28625463883a7644c52d5b10722c23c254ab504658a293914b30d3d14b1e44e55313d27666a060695f4b489b1121969f92f26e161424578e523e23c2bca4b0a55c6284096715e47c628b30f22c2a98ad15329623c8f8c54255926e9d84493b40c2249b8a6a962a5391532ee30d3d177091564938794d521)
(br 108
(k 8 24 0x8f8a38f2ac90f12d27c32889aca50c5647929a9692715327e52c56a26664bc88f28613e32c61a6a55d61135094204898c31049281dd654e447d8111f22627c3e88f0b250c9b8890ca514928a24bc2e93d17126e17127e27ea489d30ca593709185f5e4d488912351c20a8a49d3d0b8a8a89843d3705f2ce0f2598348e62b249d0f11e59442a7a12a3289b9351048394b24ab08ac8564954f4b28b8a260e628a57a6e0892ac411134d44dd2f1132753913b24e5849b8c89611668992311e849221072b21863b8d08ca1e49a89195a4888912615a2086126e4248999a09e9371044189c8411754dc590bb58c104ad09d2142ccc71374ed1329223c2669b9071874f49389e8890825143a9374ec514838612f29689a9024a865a1226a11e1943b9472261052521214711648a7a11e4499a2264d41cc8990328e4f56719a27241c8f13e1964192f09541)
(k 9 30 0x27a1563382ed590bb23e9d83483c8bb13622652c97a76484c099910334c714e42ec44c6127a968a390a5c828e2b4bb1a65dc27d0318a5c869a5e23d210b243c7293d564c890d22419cb689f1762b217651cbe97110a5c89e3943a9021594ec910bb0cb22627a820ab4ecaf09d93d15e272aba429389c8ab2762244d89f33455cb293b11e22c9699130222563041cc727a12d224b90b92ac44c910b954c2e496b2e10ac2889ac22da55c3098615e2e52712d6645742e4c55643aa425e49b90d5344dc9e92d13930a2ec9e88124a5c854a5e244a5851c41504878cd2c65c4b293552416120eb893d0d340cab96330238a8a26e4bc15a8f891a8e186899610c541d2112f2c2394879473223c8b0a722263149d93918eb882bd7923e4bcc88e51d45e4568c54b41852928f8c71361f44f28a244478b3186408b894526e25ca38e5161524ab9071864e89191343426e49c914f42c24bc83ace51ca489d844b0a8f89c9661123a84891f5e4478b0a1a292c08615211744bd370c69474853d5345642b4b388f18a909711562cc58490a4630c47cd3172128898891725645589b28e0e22e88b16623e584792b61125cc458ab16626ca924e21e5853d1ca0915149ea9a23e4bc478b952444d2d03aa3e1126751320411289a1a60565044a426681528989e41c9089da6e31c558d31132044854924622624c3285f13622c699572725bca394918641c65a1a1362ac618d32465249b94767447856c8933459a828488f8caa7a2724b95925e65c8389b15951c51d2707e4a819a15aa0a125b4bca262769e866b025241dc911ca22c20c7295611326cd32662768182e966191244a68d30fa49c4d92325a3c8950c5166548409332469b9430e52724cd0d1134d499)))
(br 154
(br 70
(k 9 34 0x4e94521a2bcbc8910aab8972122c8a720b223e13a9d9720f2134913444e5b909d5844852715a2541725cc9d9b50825a513091514568c30fa1c8488ea4542e6b08d316e1a95b0aa0e51319647c5853b18e6641541a8af25e4e89ca4e122274c4a8a0d1594ad1133944a8898ea2066184da2a1a286ab20b8a7652cab9726246895524e6653d048890a2a58cc09472ca62487972668639591a24ec2a90d11e514399b52ca1f44d80d42eaca094b905c8cd2429c93d1c4245150ad1d41e49d14417247cd120622c8a92719634c5789519aa484e8939223082264893d32c44d211a626c61903292a088195913a4083445990d29225483a722a4668af22a4f49b8d30c25049906b1331412bc2e47313e2ac308810af24444d4b2ec4f5491134bc4588992a1e41e42bcad32c11e569261724f5030ab13a0e257855932618898ad28e34487a4e11e122b899a6c86586c80ca9b95e54a2626e688790bb0e6598579320af264d30af40c44c5984895a524810af2ac28a0924095a6186191e16632c5d9852b23442a88b15634c61a1a20e32c4586d1062545b8a488b0da20c772862bc4990d26d01)
(br 58
(k 8 22 0x48c9980e68093e23c4a89d07f2445d95b0659a21949b8d330252c5709d29649cad88f1ec23d2144c0c706b2d49f09d11e5545d8f6184cc9691028988996120e4dca58ae3e88994b2b25545991f13748434456513404478c70d1204405274ec40c19d44c809a25749f92d2ae40d3929634c909374bc2444c832c4095b2d28984e50d564ab88f2de2ac639373446992d20615e90a821592440eeac8912645787d21a164bc9862b21395649b95e584408504b326e0f69d9222ee2a88b1272ac5850318e1325b85597622650428223d1312aca95a03b92a5793e28656c808bb2062ad2f44c5594728222c2a93b09d2bc8f85d0d61e49789f1764948087730c344b98bb16e31c5693724ea59b211e2724e8bb0ca4346389c95634c344811864b49b08113944ccd)
(k 9 30 0x13b0b2364494b90daac83909a454a28ad0c21f40b525481ab22963e89312e22c1e4d10c34542c8978d1365490b560420618647a0215aa2856a86186369231761865592523e4dc2c86897224e979811495c4910618d316a584b95a42cc8f87d25e26c9d1010591b25f4c092728a49486986a0841c574ad1caac859091274a08568da14c1057105d5144059911e25c2b43b8b318e4b4658d92aa14cb886128a4a85a9760d1365810d96245b868ad21f44d8b944c17215a9d871082d096112a1642de61ab26642485693e0e48a92725e504c4a420ab0ab2e4d915a594a099a2423640ca4899909150426c5f16a5a4928a19b24b45ba2628a47d2f3020d65c81b4d95642b4404bb2b24cc918d9172278791273946689d2a430c838973022a49691f13b2d45b830d012bc9b92305756b12f5ad37276104af2de5f49395b18e52d010c715e9c8a2a060d11cc830b523c0ca5687b1365ccc317f2e23941ec4094115e24cb5245130a1a0286823cc317340c30d4323e4349b92d15ea488f85995e5649d1160d124e26d0109ea765148691f1162749696641c9b9232ac09524caf0b988a282328952965988f93d21a27c9193926e344ab0c30d12bd590b315e2824895a12622c4196e09144c9e8c349cd908088325e5dc4f8a918e49c2dc9b3442261949b9593444a9665242ad031863e84342d436a266453927a5c86c84aa2630cc89071366682b28091f2c64ec49101664b48310ba4bc728790c22449e98109f0ab2bc4192f28230c8396a1f44e8cd34c99)))
(br 160
(br 64
(k 9 24 0x20261824d19113404ab8d325a5a82b4d132c4056911952411e6592d49c4586989d14932c9b0cb05b1966181434650132c4aa4e558809030c358c698cb2664b4928d126e0824644ed0144c34435b0227646480937196a286585f1ac9fa0222c4e95322a4ccb19250cb44c96a4e5985aa028992324a52c6592d24e23c458d328a27c628ab2241228984a8c358c41c9f14313c405270c351cd902d5011b25d49292d2961ec4689518a274699192aa2b5132dc156688b70ab59c4590321a22a5a8d3186314690349030ad44c2ccd909b225012aa2024790d18a26e454619712ae52cd49272d4999230b34944c99a0591225d4a18cb1594ccaa88f0b35951312d13620c698ab1ac59c4b51349c2445a8ad1a42d4c31b25d86594518a41c24e32d012b256c5b8931b24ec92a262ec46537019c6b28e8c95517691848c6b20645889a6627449ce50cb4349695224613a4bc152428429325544f8208ea1ac1a4c70b330c47aca4dd1315b25e52c1d42a48997d214839555942a56f0b223d3b0852461d49b91929251cad14534c32c4caea13244c9388d1662a4235013341d421456a0234ca38c31b25d435080a9625a4ec9193713e25d130a94bc334b39121664c8831861d4514ad089364a38ca14544c668aa3950912d21226e4251312551c495271ca1d44a87318645521)
(k 9 28 0x1860d65d89716e2bc225432061225586111608a9561cc8c9652aa809660e6229710ab2546385d8d64ec939492b4818972961ec6593f0ad4244889f1162ac619b2394212488b20c34244991e16621227a9b90728e328ab14340c15c89089922404b39552a66584fd130b26c85999a2265b8668850f6554a193324a40c4a8b323c2b4c72a4194849250cb49c4d8c30a9334398c710923c224751ca455210b315a25c3790308a2545d8cb0ad464b88591ca23c4f8af2423882ed130951231364fcad1cc599551121642cc9b95213632cab09140c479a21a24250d06189e1254f4ad9652aa434b995918625d131b22aa5b85d95251c9d0c30c52668988994725ead831d191ca2bca395252422d430b34b44e5532aa45420663a7a186b78569a627a15e898b50f627c9d9152aa51d370a5aca514549490b515e30c6296f28a49ca3a3222c9d0b343423259ca1986514a39631434e450ccd26e3948a92d2aa4345784aa0e5582bc4893d27212a3d9432a62766393713b5eca5a2623c2cc3593613651c729152aa50d0d11341cd10cd93b4bc4193d20e1bc2d434c4990722a15a4d95e4fd3713723ca595b11625e818c70d32ac31c8c86527a63c4790713634c6298628aa3831ca295330c4d88b49d010839231ac594214b31b22b4595012e654c9b89baaa2ca3a85917b4349e83d89b152ba85482a44f93630d6516e4f4c544ca388994b27a6986389ca1a23c5485b98a668e542499))
(br 166
(k 9 27 0xa92029e84080e53d2e49d869484128892c61844e81669d92f44c47d0120e26c585372ae30d4529248880952614a193324240c659551362dc4f49089713e2aca28352e4d1025e8fa12a294715e4fccc9572865246593343427a489130fe27539022c6515e4f444972116404849992062bca903b972c28b7a7e1529795912f274ca9214644f45488115e274979b217227e2754527a2bc2a8214a490d2e43eaaa242c089084e93d242689491211a25246cac22bc484c34242e45789090921e2bd3b0fa30cb18b0a8a4e5710731363083288494b51501114274548aa8911b2344b29723c8bc952664c489d2e28c94727a164449812d258ca490f0f25646c955242ba824e2ea4e84e8e65984d9761f46c8590d231cd116e2bc448ea2427288987912e19440489952364618688f64a855d212921229c89f0ea3943089520269848c15c2bc9d4e4d11166444788ca4e12a48c9789d24e5582bd734cc26cc7057a725b85498a0626989e88509119422972232174498732de54c5585c93a214c31394b4344d90999a2206629392c65544a92d52430c314b91b2224838a90d126c9993724e60481061ae244d0d0c505bcc592249c9c9b134231c9ba768c94525a434428e50f2254610205130f213a8c93929243483889952b88e51b24f5090a2847a722726293d17326e8698f0936044ed1f13725c4650311f56c16cc71090a94e54b01712f2cc8344c458a295655c618d91a68093216625e3b8ab040ae21865589d15e55cb49a10f24e42e56f12a31ca3a322a49392d21a5a8554af18e594479711562cc5548094521e26ca9246244428809023145a827d211023143097209f234a2a662023a82ac9930c404d90484408a95548d0ca5c4ba985424cd)
(k 8 35 0x11321249c4e8548b52262cc2d50f13a4886289135a4cda115a28ab1862aaa4bc1812d45928a2a53908f1e4128899ca214152204853644a90d16f1d45b8ab21e2b4ae8952f251cb68c721a17466a3210d1d46696a0ab15a1dc6399930cb9a3e41c275852a60ea468a90814244293d0d926611e9e90f15aa28e52aa0951862cc9f89d3646290d0821645b89b0a23945a8a94e41194f4b52f2554a48852e571185055a3e50c839b21b2618b9a925546992721a26d150315374ec2046389f13627659863a7a2bc6188544c12a568b547c44c47d3927e54c9793d10aa289788b1222bd150af276938215134241d42ccc318e204d911316a8684d8d916a4fc9d9532b649c2d88b2dc4ec4bcad2125584e4b512f4f48aa068085c51333254c8692329249c619094b422627463859a6623d3908f2262751912355413caba8a2262cd0309549c8688090a10aa488197212a96899953394d1)))))))
(br 145
(br 88
(br 114
(k 5 19 0x2264dca2a264d45688d10223c4e5211074ec0e55312113cb29411665d86891655c948ab)
(br 129
(br 131
(k 8 30 0x91119164878ad0ea2d4465650ac97253c3a9ad1b447c619021721ad4e46286b2a2ac9c131e53cd1a4a15654827c2e4a28af2da4ec2e4c52ca52d39102458928aca32558929462b23a8b78d62d57113917290855825a662de9e89d9722b4a290f2c6204b299a1720619474e44690f2e43e97d23e2545488129e54c4e94d22ca50b914a5bca294f4b413c5fcbc8751322944a98314ead97b14634c559bb2961ad9d4e44ec9f24a7045cdaf27a2b28f81da1e27256a6a2322aca792d06b2bc3e96326a658a796f242514ac9635041864e8ad19a27c9d86b14e153564810c35e4a08bc8b208d29cb93641165c90f16a1d4d1)
(k 9 32 0x1310cb58c51a9e4fc2bd1919a4bc5c93b08f47c3584e4cb22c6984c49d898999152614ba93f2a20cb245191a63b89894a14c68ae209118614c28a18a45ae23b8d123c48925296534979352421ccb68d1282514245315c432c0f88b274294a92cc1514655b2d61cc1b84ca965d47f16f16f1dc751a6a786595b2ca454a98d1276b18618a6a62494d988cafa232658585311d456d630cb27c9da7209d11ea790e2fe558ac94b1710ad94b30a9c8a91b23b88914a488d114b0914e492a62116438489961865587513154d1f009f53d1923c698ab5c4298710d6224b191f335570a50b798555c36953102274c31a611c53ca313108130ccb0c32e4968ab2b41725984713e28c9d93d196878658ad27265c9f8cd1721ac1f4c323e4bc9d90f1a6338a285d44711f11657424a8a6594111f26647861aca13ab986584789523e61a9e07d2bc8708f3344645593d454224b51312942e653c2596128a364469150af464978ad27a34cbd93a2984384728a2b48f88f931464448cd1a23648105ed3927e30ca7a3e5d4c29bb25a4f4b09711b2484bc99b26252cad87f13e14c529720c323ca786b31467498a76a38464cd1162b6147334549451122624f8988fa2654f0c558c9c86b23e2b46891e19a22c490a320423c6690e27222ca511913514a408cd34c2628f93f2ae51c9084895a3443e9191124ecab0cb8b19164b4b28892422b48c81549153ca3ab647c1229892516343c3691915a698a78b30a6078631630c634d4b0ad8e621c8c94b5ec21eb18198d6464bdae60672cdb302c621d1f565392c24c4998ad32e5bc878cbab62b658cd325e16622d4f1710d690b161a621c8f9b303b92251c31a9e1d84f8399225582cc24aa78aa454b19222b49c90f04fa9ea386b2f62ad3b2e400f24424455b161563e8470ae4cd3132c06b244b92bca7))
(br 131
(k 9 30 0x2f63ba422b651896902252b5896a26274a289c97262c4b54b08912a494a28350fa4b4668812ac2bc2252d1390d29384d2c644c569450fa0ee11c2f9720ee50c812ec2bd651135cc63c5ca320bb4845690f2c651caa8ab090a523141d9630ee9c9192e21166189d28a1f4cb05598314e2b53912a28c659554ec26a948cd146294149132325cc484811474b43b88f13a54816449c9f1521d4488af28a274cb0e650c698a19561f4349651725cc47aa61a64a454cc32c21394d41a8b52a629c92956252b889d2c626e89855a3223cb9894a5a594a293b5045154f2da2345489f28a659431165ec5386b076124908438ae116514ab06b5944e41cd5714e49c569374ec555252322042c29c88b2da664a2a5a1a40fa55855a8a15c568a711a23243ae206f0f24e96d0921a444945102464bd97124215e398ad11a264c58a71163b88f08b14309ca6a4b4a5a8a44c2bd832425d91924a54cb93442bc15e9c94b12a2a49d9292ec518a519a464a996d12234c61a3e0bb2322554524a49cd9)
(br 148
(k 5 22 0x1669a8ad0d62ec4396f31657c5593f19630c5792711223ca394f2864dc8a921)
(k 9 35 0x4e9190ad2769092715e12a6c8254d92ec232599162ac12a1dc2cd212e647c3189d44c6993929a4fc55890a3256c459654dc2e45985c53b1394d49d2422242ccb722a1464c8274871120c49b92a1a40c61dd1f2422249f9430d62dc9395e22a4588f0af2acaa9a230e4d4d399724e584a289d2e6504b2844c44c730d619c3b9666c8599214fc2ccab13522c3488995e4880fa5d84ca762429aa6e274b192d16f4e4a597127e19c4399727c2741661212bc9f44cba96327e2442726893a1bc4847f4dc6188b09d21cb8822468946254364c313f12a578345371dc0b344cd12ec4589f61c2b24e52124e504cb89d28a478564569410d151513127274b2889ae212a6188b1272ca3442f9712cd19156658454618cd15e32c43a7e4d41162ed1519652d4514a27ecc84e4b8a324d55d55c58c2325ca725543a8a331632c438af14a2b42e4d129c156a28b8972a38bb2aa4e4518399660ac0fe9b8730ec454812de5143455f0d14bc2f29bad61353645b1374fc32c9f137484478c30d10cb45527115091365650af2e42cd5b0d115a1dcaa8b913e2ccb2a961a28fa2618a49d2d0d112a2745c8d31665b85b9162ac3355728ea98176274a993f4dc364811372445189b99a26e479250c3a42438668ce0812ec4e96e8994711615e5595209a94d4dc978a9ae60b5a6a0d94d45697653440a6e2a4a59192446885653725e5cd6d2822be9e83595f65cad8670d90d94d42e468a7a938364bb2dc364c30b74b44844dd6f4ec514a59392aa14cd494d2e24f4ae97316e272548d147c11f4d53725e4f4cb92d16e69a2655c558a728e22d31047d3b2b62546896e13544cbb09d8d92dc364a50be2242b87f19a2444a8471cc1669a93b19c334a305b27c61943051a262a4344459534e4c583bab650c348d918634c4f90e1b254c9da4e2b2a385c8d925a59450c8f93d4d4928d329c4ec27d2714e574c59450d24e44494732d0f)))))
(br 148
(k 8 26 0x24a08485315a8f96618a8c94313e5848688695341c465311e430ca693f21224d0d112ac899016a4c892a1231452ab28f98e17669887ac215a24cd9096a0e4f887a6229c41ccb0c243821a83829442902b68659861b2e28b6a62ac856a7e102538598ca34c8c9460869371e55910d47c5792728a6042ec8388fa1e29c6590e14a518612629a84c820c9ca3e4ecc73221e4a994321e102294d90ab2a44353f07d4d4434b914e21a6988f96621218e558c327e52c59ac223227d3133414621c54c45a3e2acc725a194538d319a2bc288549311a629ca583898e9a91927e9e8939ca02ed8f2b25b4c088f10e5485295355c698a325a0a732ca88ab27c425890ab88261865822cc315e5c8f21474b4b50d615e668a983f93e2e45688f0d64482049f315072769089095e3149393918e2344e8ad16a58cb2a0e2049293b1863648c9452624fca58cd166a0915)
(br 154
(br 108
(k 9 29 0x4c4a18a196b10e2ec8316e47c2cd3b1462ac8a94530c4c8a92aa3445686b09d11f294b92de5142ed0d19a21a578619262dc518618b72ac55d3b296ac8345154e430c52996196938b88cd56c434a8a9e5040af4e4aa96349c9d8cb19a12a2b65989325e2341964386f1061cc9795a4e85842b9665bcb891f11a24ca887720419a4095211a5c8265270a3274c30a30ad2a41acb31725b83295521e1526584ca2a8682cd2f126234a094f0a312647c50495152294bb15530c24ea096f286a58a0a7e1512b4598a513a878594b34ecc744c47c9794b126494988a329e56ca08ab21a5382c2614b315647c32aae13e8696308e16652c4189f12a166658ee1668786591f2b49e8670aaa3e156618b927643c4f98e27a2649891f2c21565684f4b923456cc708d4ecbf90d0989164f88fa1e2626594e14a30ca5a728182aa2b4229852de1542f97b126334398a90ba4a8b90ad2944685489507708d32ca51725d8176488ea28c4e8ad11a6885c98e8986691f2645953b2b62ac4583aa1a27d37)
(k 9 30 0x1375e5131721acda99d107684a195720614111a4785c9664bc359435c42e483aaa15e938e50234aca3e38a0e1ac9795522611f40cb310766440cd314e13e2cc911135e4a18b0913134909725041ca720b913b28a838c34e4aa8ad2823944189118411a8993325a50c44d1f10e5846692f43c27a544af8d32e4b1957156184728bb15743c8f893196244579414c440d0d05d58911e30c52c4c48b27634c558bb30a6a4b895b16e4dc31c8fa264355125a41c99972594498cb2824089885989630c978bb1221345793a0ee2e62a24f97916b2bc44d0f10347ca19534c44f48fab64dc1ad0d13122c53cd311f41c22ccd0652ac9913907d47ca190d26e8a8750ac8e52b632ca0a0e52c9e92f24e1631ac58ccb15916c9d8868c716eb885146b2962b2658b75e4504489762a2274b91652f24b4e544c2e23a8b95840812cc89ae64cc839432f247cb292743c43c9e88311e5fca193729e58449831c5daa216431d1f172274b095f106898ab05c8ab5450704e95b12a584a288f21a29c55ab26591a0b95ac43d3b15632c5d9612865fc93a2a24e15e5192f2962e45992505b05f2ec4ecb31064b41225d95e25e49d41189276a585c8d68989391e2762864bc994542e45795620e29cab94b2fe0af0e5612aa56ca1893a8a4548f9969c89d84ca2622c4988995e1264882653926e2e8cb156434a91272262cc478a91722a29d93125a4f465915484d1))
(br 160
(k 9 39 0x25451c4ed5d294224434a294a52c9797529e519272ae4bcc58a72f62ac5b96d2c232d651134e4434c51075c4b7852a4208f2ecb698b14e5d4a58c551c2a555047a422143895a152358b296624e41c91424435190a50a55953f0af14a286388ad0a52445387310923c4e8b518a4bc9f8830a92ac4fc6b10e14a698d218a18a8994b11e10a5d8b714e2ac65862a7e5b4569550d64644e8b31d42ccc30c705993d0c25d8411225aca5859a7e20cad83b99641ca50cb5544589f0d6464559b23942a45e4364b32943588f40c1b24e4908c544ca29251254644595508f1ac29543156434cd0870bb1964886b24a29c458aea0e12a638ab11e5549090d2066885b8c728e4bc5592717632ca188f0d95749b87121a395310b2a1216a2b6568b28c71b2688ae93f464698689661764f85a9221763449da6e137424cb15d41c93a265bc9994711330c988e50349a24bc448c721a41d0306c8911961069f856aa2898952064cc988e529411250d072a24644a9551ca1d481a421524ec90889a4a4c4cd0e5314810126599a230c8695924232d1315e20666a2a2b252c5293d0668a720e2d451a325e4488af0d6295032f62cc41c5797b19a1ac969153644ed3f10d42452c15a639732f22bc358b71524b431cd94fccc95d2d656c23c51a0e4bc4f52721a898578a5a26a98528c315e4fc668b71663648b14520e664aa94334c28c818852aa54c538a51b2514ad91527e5d4978cd10d4249e8b32ac0b60b68ca062ba259990d61664597b1561712ad2f16e4cc56d472fe50ca990d21249d310af212244899832f65d45992f26234c9fa6e045a4e2dc6288311e5c49f86910e24d1939499)
(br 82
(k 9 30 0x2a622632c51d0715e50c5c9991061d5212f247c8786954d712ea4ec5c95d24e51454d1f0c4c08a390f1723084132e224c292d2864dc8396136431c6c939206a8829cb31121a48396110212141c5990f23e549432264dc9104e4c30ab4bd031024b44195311e4dc54d1320e4c8485134fc72844c8925e8685e418827d1354ca3a625d45cd5105c902c2886912102c1898b022a660d611512dea58b09514fc4fc989222a6435070d933431aa79472fe908e542444cb88bb15728e544818a5a5a8388995a1d42064945697330655c8f9a51125149f93725a584898a7071314b91229c8c091315a5cc9f883ac26743a89d21e5149293d13225aa899123ec48909131022452f09fa3e41c899470d253c4487908919d27eae88b4e447c4890216631c9f09113a11265952122a6892b022a6b089fa5a1762a42249f19a1e44c8c325e5c50d12d2ae4bcc093b18a51d2142414f13a14e2a53d24a14e438ab40c40cc7151484a196115a4dc34d132e4c68750a7226584208cb23e628914c443c5983b8cc9662789b92226e65889a1220c2ac5989d1722dc9b94747c2453f0b888727225454a3e53ca193155cc18ae94e1028389f95d1a431c8d14327c18e5398313127652d5720e2a24084bc4f8952cc910c332c4c45995681854cb329e60c9894714e55c8392514731d6136472ab222621e4fc27c5d84788925a49c9f8c331d1314e1526585d8af2ae434b305d4bb47c9f88525a584b913925a8385c93b29e44ca595b25a4ca120bb1666392f27e4dc9c82a65d98e0b32ec8144c549793644b45397921a21a5994326e14341cd96040d92e52523e1c50327a20628a2acb69612b623ca1aae20653884a4e4dc8392239565)
(br 166
(k 9 28 0x4348c8435450662329f87910e5c848a0e25eaa8398910ca2e43c88718e4e844d3f21a644c092710a544659551863642a8c23349e86ca0613d214869512325d4448429729082aa8991f20e574b89191b240c554e43a85d921102242c09390ea47cbc9512542268f8cb1b241cc898527652c4882745c90d194ca93f4644ed61084976ac85ca7a2264ed272aa27690884a7213a41c908ea0872ec95206688909ca13a8990d28e5c848afe4b4bc95529e6444258113e2a29b94311343c9e82e51319a6a4a593d4c44a8184b308a27ea795234c2a45c95605a9862cc268af3122a497a7e27c51c9117143498a321661045489f2724dca193b24e21c448611862bc4893f36420486886ab22450706387723298819aab86727a618a710a4885190e2e25a848a0e4b44c50d02751930c5a9022a65485995e8183a9631552dca380ba0641c4c52713928a4b48693128e5648c889a5e5782bc35a0e4dc3b88f14e2e449cb327cd114b20e72932075484618d923e20e44c9125a4c46982bd311a220c638cd16a32c90a062b24c441121187344bb1031a23088688d58c4341524aa42365610c728a594b692726e2346c88919a2e490a7223258490902172878408b8a8a264488cb10d4c490a1239469)
(k 8 28 0x18627c59a0e51cd396f37e81a326649683b81d5474650d3120ea4686193110427456aca554a285993133256caa92d0f222c3a8713144bc850771470bea0656d7116a2b4b7a3218acc94328a43c9390726e44c910b5226a982746290727a2c96528a0c42448d1569c83886388c96629cc525a8482cc5c8ad4549690d10a36831cc3336262869033122064f9130824a82d4af39408747c47d4f2b650c8393724e44c186a398e27e56849a1a23e97a324244c55325a3948112d09146441c8692d15e2b45393927c468e52a42260ee618ad4c49e9852ca514288a290a0e2c093b09f2ca215830c320440ca70b326e4fc9e88314e2b4a28a9212488999560e22ac3ba2a6c831c42a262dc5392d0e50e556caf2aa232838950af22c8188f04f90a8689395621e40c40d554c4262599132e4d1)))))))
(br 151
(br 129
(br 137
(k 8 23 0xb621ca2815aa0902234c72be34c2d42b45493243c698a359c4b86389e9326884c49e9732e46988115a25c4490113e28cb10588d12045a8235592742bc59a1a10d27a68b0e166548454b32ee1662588d2a628cd90545312723645449e896ac97213e54c5c8ba1062b8174b913a2d4b29410b112c5490e2fa614a093d21a2c69890117365ca296f4d425c54931097344930b52ee13a5887321a588812aa3343290f11a5dc6c9631122745489f15e34c57cb3099344b90b31674345dc774056b1ec528598d11621ac166688ee272a286898731c31c618d902e8a51a2ac9452aa9c972262a6896858b0e564b58572ee24d0113134d3b)
(k 9 30 0x11a808d12725241a2588454ab4d46685b0b11ec3354f0ad4ecaa85389d1a2a08245150fa348488ea535310b943428c41841a42578908d11723649aa4a10d29d2d13110615a2242998b1a217c6c972878418b91dc6181622aca88932024896521a2342accd186272554469651b25c8808b931c2bc489a28a84685c9629084c45ccb90ee65c6398535218ea7a2a2b49c88a986434a48a92aa2e6808af2ee495350b11729682ce618531524357b19a62ca186515a24c468d10ac8d92764357b09666c4f88134665caa98b286494689725150f2cc2762b458a4228e4e4869723648794a29a2c42593b1264e45c450d0124a908a698659450cb19a72a248429cab965202244528cd2a2be9392a69a94125a51d4b14508307d25d694e4beab2174348891620da6986987d51c2c4810b12a2b289aa922d2908a8aaa4b47b15a5c8618638971ed010af1725482e4638a710e30c7b35611c4b9b20af30a3b8870ca2259b19a294a684c4968b5152ac8614a2a022b4b289113a494968d3294468598a72c430d210c720c28c41aa61863584181dd714c4b292525a484b19471b22b4b952c29e31d011b22c4569650106b8a9658c39ab22bcb962c2624882395e688a2881049852a025693d1869a856b16152b6814a808b52da2144e89712628c5895ab2820d012bc4f4809733342ceb895d12a31ca996b2a20eab488326a554a4ab22623354d091065515852422022725c9120991011f4498891461d46b16a2ccab8c710229c468a69222b4d12ad1f))
(br 85
(k 6 22 0x5c899162454579a658c2c5350b925c54d5521a2b2688a90af13313cbb12151c1acc307319a638618c720c4ec638a71664b50147c2128f894a421b4868af12a5946c8b122a4d4548c713e344a09014dc4d927)
(br 160
(k 9 32 0xd913934459859a761664f8bb0af20c4fcd309742412a5b8d10832cc5d88906a0f6234668c311c30c6904c9a22dc4b8a92e634c1acbb1862ce645352042b42cd012942b45d9352c459ccdaba1662ba408ae0971b2b38b71764e89f93515e9884f98a1b2aa89a8b14e42dc60ca9425450d905ad792ce6c868b5650c69d3113e6a45ad734d4c58850d966c4d4a931a5549c824d310d13655d1514ec699094dc244aa9262ccb59321649c8831a64fc5ac810932ec255bb179095455ab33616227c5993a1b2ad86910a2029693b17342427d8b11213e8c8e615d42426459454a124f4629434ec2ec569391664dcb99a210298841ac65544fd010b3a02264850ada76202b294f10a4f4a50809329a88096b05b08e2ccd115b4fc50cd5a6a4ed2d0990b1ace5684da0214a9c84d91a13224c409a22ba4fc530a915a3582b49c94f12e56cb99361326189baaa9a82896713d26c8c94f1a22ea9a9766c98e0a54b42d56913e9687b136234185090d230c3885a99a2cc62a025e43144b4a519a2124d89727e574a90224a5404af0ad90e594578a93445144a89d19a5f4b4a6a07706d26c2a4bd8f61366389696a18b594b3186809321321455ace297d26a33501176b884daaa2022a43598b1765ac5a84c9094b44e88d08d2aa31469979224514d14e44e428a4ca028a84c8a5176202ac98d15b10254a6228a99a1a89929296524908a7)
(br 137
(br 154
(k 9 22 0x9b99727231cc294f376262ad9ab1394344d89f0770b90ee1ed3137656c868815cc34c598834b447c9512607509d106234bb4e4639370831e44b46b09bab2408499321625c83e8af2be23e5a45b26e5989c90d1724b42ccb393d286b49371764d8b885a55917231c2d9514e4328913525f4afab626e1364dca295309216e4cae613e5c8b11375ad3115143cd10d10b99a29c88f9624dc2e55513643c9695221e2b4a88568950a9ad66885a96631c9911a0b716615c9927e31c988812a45641529c8912deb9ab60591325a8ad9662344a8a309326c26cad1d45cc2649b29414ab98812b23442a951065244bb039a8a588528af1861e4b58831323442ec6b26e6a456851a8a2cc264549361761322d89f3121ac3a93713c3449c87935256c7b0aa968bb8498638d64b83b8d116214caca6e29454cad0a361c5cc469372ec4344c87b20c4345ad3728a1763d95b2cc64c5d9868fa0207756c0f6afa024e4b4865c7730c59d8735621a4c4b383cab65649b1b94f42e2404972b44e52d05b09126c86aaa126027936638529862c4af84d92d1ec244b90bc2bcd15cc2f2b2a6e4dc9889bafa4fcb89512d24e4bb92707724e50cac9731262dd870ce21c2cd5f18e56d7b2aab184d95909b2e4be89baa616486967131091565431674e50f05d10112215a98a6e15a5549715115126d3d13753c404989592c65a49b9a21721224da7212e554c30beace53c4a8969364c4b19011ec26cb88c756c5ec56839a7a5545154f10143461abe10d0c74e49eae253ca984da0218e9b8d15cc24c22ad286512e59c989511755c4438808b718e194569372a63693687ad60b94dc198b70152b44b4a90a91242bca51b517b4dc571736ec4046d0d112a588468571361244b4b11524350f02baea5a4aa9270ce0da968af2cc59d330951372ccb895928a61c3392716e21c6884397250c35857aceaf854d2d2be2cd5b2ecd9)
(br 88
(k 7 19 0x968409521360ee6c92d15a4046984c96e1363b9b25ba629b8a513743cb91bb2622348112d12d1cd0105f0b65d86c90125a2b83d82349d530771a6a688aa3259854ae60c34fc950a91a41724f95e26e8f84a93a09ca69a530aac84b12e0964d84047b2a69b8ca82ec89202a2902166b285d08109f13a5c92716e25c9f8ad49454c2747b1d40e24e96a09b8aa4fd590ba534b28a288a10e5a8af28c5448c9372721025c901454d1)
(br 82
(k 8 23 0xc4b793d4049d8b908f8622bc9d8b32da34c9ea6209d9662250921421463aa22e62044c53b57420247cc713e2629d8af33234c690772442ce9da7e10935e9d82782e6a989eb88a99525749d8a9ada24a43c8119d244d9056c5b12e4dcc72d64ec99a3e0ae5784053b27c2022d9631762a45ca1a33a28a9d8b94fc69ab2b99670aa67c4b8c30824ec50d3f15a2746c8b907709f2eaac8c515a50c3153f2042f8831012cc614e2a722023096b1a64352d04daa24241c426ea9aa204f4e49290959cc713727c5453f026c71424a92da2ba2726cab24f428a4d82da5a2ea5d98b2d631225a9c841b76544be8968ca0b6d5827b161669f96b1995b42a43b2b208d530791124f8c28b3a7e9d8264549664ed3d40457c87937106404b592234c264b68893424ccc884054528653c418850924cca696d2ec4b484ab61121195d1a62e49295943565)
(k 9 26 0x639534f43a90925a4fca28b713928a8682dc9b09b31d1509b0852cc9b9730ba28c4aa620b331cad3644f89d96525a6288696a2741a9364555991014c50d25a2b44f9092a22d49d8d625a2b68f93b2e41dc4c4b921227c9e92d2a23d81dc1dd532cc9b97311526c5689f98a4049104e8af172b890126e574b289325a8c84a82e82d4c4488b52a45b4808571060fa4b4b312226e3d89f0d612e578a2a1a12a548ad1452625c9a234c2da5153919a27c9e84ca121a424ca90b70e62cc2f6a9a6e16e63a0212e4dc910af2e41329c90114513b264d10b3a76848855f4136173264930f630cbea022ec5ca1a27616a8695513b31d3110113b0ea6882e4d14649884c93b31c96ab21324e413a4b9370ea2d466cb334415e5daa62aa98a3ea684b5853221228c90f0c725a42501171574aa8689514c42651f08d1ec171404991724c41a29693b5442647b23ea983448a8b3a3258c1893f0d12744ecb9119594a282b4d14b454831d153644ed092644645a9311b21668a89524a4883449116e4544f8931462d441868ab62a42e59918e5b49b8d634c344938b72322a49292d1ed5905b94d27e4c46689d1862d4b48a6a122e44189f25a4ca1a145424699912aa47c5c90d2ec81))))
(k 9 27 0x4642e415a4c8b9424b589318e21250cc310948434d0d056a424489505348d424a90bb2866c82354d4cc565350d93224849893b4544649993115a554a39151732b29a9a23160b91a69084cc8c8ad1465c4ab8b64c4619432cc4e9372ca17668a2a56ca58a925258820c2dc3396625c438a728e58c86a122e29982cd3b29658c4b99b1324e4989291063b89505b1466385ca861766c9351625282bca894b0bb50d211214dc4c9350ae1b2638a70b39372e60ec4c9430ae29c5ba76598d121a80a3e2969389b0bb0c71354b4428d90313644988726ca28470be2e425889146244a50a526a2143c8d930a2250d2b652c3653350c54854a762763b8294d91024eca1836484951245491530bb294499632b652c3ba0216e8c89d9510d9495291674c427624ca59862da9498e2664a45d93143426c19a6ca669a95704c5494ecd32cc1a69886b296244b28992c60c29494249c9011b2a994554431c69a8659c869354dc0ad9b23729e8672ee999732964e49b966514a189ba76464809310b396661880aae1ac3496216600fa589721624088d2cc9c9190d2214b2ab227aa28598994ed3313b1765188721a4c44c53721268852c3d92d2cc949012124c4a29430d34ec2cca31261ac9b96b18e4344249b29d0f)))))
(br 131
(k 9 37 0x47c9395f4843c97729261ca293928e4d45c49c94756431d3b08b134b18afaa61dcb909f1ac1998628c2d91909a9465490902b4bb14e2e44985d2729d86b15251c418873641861756710614a909470a952430d352a69e85288aa6a504a39322862425c8de0be941484968d915226d432c447c674c743c674c5a6e12124e66cc691920252543126574a986198e18651889132424ab14924213e294d926a2c48799a02ce969762a4be8af2e46294124e9089314658c2c4790af28a4944190f2248c8991b254c66a661720969725dca395f50cc312629c5791913a2d45585d0d61564c84c99a584449411672a43c90943414a9987d0d647c318732ba4f44995b2922ce5248f93d0d618c499212a48c8d910658c28d0d10e30c8499619a19a2fa5b42b52d2e45654921a9088faa623e2d88512615a3b828e66cbe8cd2e4a998d27250449a4299829c772bc87824cb525a1a4468af1364d50123221a2bd0928a264d3)
(k 9 32 0x13723e053cc34ec2865b521276659310a92bcb1a3e12729e4ed1f0fa514988a5b0a5849eaa612e3b94a62a7652c3e97711a2bc9895728a464af9414fc668a713615d485374049289b8a7a3e8682d4c331c2325693221a6c85649d9865c8a98296484a9146224bb96547c242a59612722b5530ee504cb11a26c618d917231c8689942450c40a964c88b1464251f1761544293f0fa3143b9372c24f5010ba0658bb4042e8a747ca524a2a66c88099a26c464b92822c2869660890832e45d886a1214a5982cc468a5186408b92b4405470b34f51f0808b947c9f93221a9a886a4a0b347d191366986589929e2b44194b28a4ec1a48c93622490a6600ee9098632c558bb4045489a95a2249e82649aa02a288086998a58c9e88ca965949c9354fc32c548bb1a65aa3e494999622664f91502623c9195dcaf9661020f23485154b1494c4a513d2248c87332c4ccb109f0b32c5530d927a8f86b0989964644dd5b0b347c0f29a9262beb188918a1522cc9ea921ac5245d94626426d331372324c4a491f0a629cb18792e53b13102955b2a25c4eb9c93766b4409192929d81729b95754c9a997232ac85cace13b2e51f13b4c4b30d6224d30a921c12526e9987d2e4539191522244c8b11263642a95714649c8f9470ce1acb5814a26e58ab65986b0fa19c8f8691262244c8d92325fc54a7652ccd13d137564b392528a49ca5a1216727a65cc597f2ae26665966618988c311f2cca593719a3149a91922a6385c901322136998a70d6464548d917621c658994350f)))))
(br 97
(br 145
(br 108
(br 129
(k 9 26 0x6394715612a658652fa28e29865aca2041ac9ea8223e3b8c507721a4ac1e49c90f1314ac3f8cd31c26517125584b3045499564a68670ea5549593129e494868598ee21cbf03993b28a518a693a276ba84c8ca29aa7899a1a1a4409252c6838b904e83c84998e4c93d19a598b910e23447ca30d213a658244771561724397e2825849e88d45c564282a29592653909d2622ac4c56121a28c4f83b8129669581dcb31ac284670c724c56cab96b07752c9d953156bb84e99621c10e1cc4688b24a5589321a28c338772fc52c55a2e3aa6a1dc952cc5c8ab4ac27d850b91845bc812ca1029297914b24425697a7226247d7709f272ac8534639660ae9c898a4a4ec530959669e831d1f43c2b60be3352b31c6705998e4e49f95750427a9c95b2765048789f45c45c408ab93a2accb12b19619440a8e2ca31c31d5913e274328ac972256408ac99a8394a19a6749c96318e5e49887721a2fc8f8b31728c8488a2a3211647d7f28223e514a091949445c2fd252c614d7308b17224a9ca6217f244a58a10964c4b1a7a28a2e2294295172e44c8751dc57c8b8ab10e4bc988ce4ec2e419c9d24a5044cd171af4ec2cd3d11757c57d4556c28c2ad3d2621568f898a3223e54cbf93d166b18988921dccb077172a78c28614950ea9c8a508b1dc5c836aca2ae244931466642fc4e4b92ea4657141c28c2e4591411d4b29151264ec254ab51c23e5994f0ee4ec23248ae2282465071424094f28e574979632a2988773562345196522a4f4409252722624d4b195f65cc38a69ab11a11ccb9871465c433a321711dc3397262ca084e48b17e5843a895102534a096f28e83a5629621c3394714f0d68385b035a0e3d93b11f20445cb3045a2e41c409962c25352b43cb1)
(br 139
(br 160
(k 9 27 0xb7947286274a6965296958621b42c5070bf20ead95914544c56c8c9435e41974acab2fa41c8995b13a3148a92a2de4a55315928e534a595b17654c899272529e925095a8a2b29293d4d46544f8773224f49494b2b2b084186b11a1fc156598931063a85590e11a238b885592a56d430ee13a6284985896694855a8e2ec2644896127c0c25595b20e4f4599420c8838ab33a5145f85158b1766bc5f97b2e65349d9432ba27ab299d4ac9a92506d27a50d790a5162b0846835a8a8c95b1cc2b29e84a93d26a514ac87f2cc4ad9d08d5842ed7906d4944f5072320d24e85090e1666695b31c52ca18cfa5616267d5312b2fc5c45f9434a417ecfba620e6393d1732e24d49595d44c6455b1640c744c831130ab2269586512b3344288324e2645740ad2b4f49996608b2749999627a2c825659962214bc8870ca3226695924aa2859a320e62c4369472665bc579590ca18e41a0e0b14ac7713928a5749e88724e4fca38832869481d45311a21c4c91920e1dc9f19c5148995d26a4f48a89289ea6a1fcb32661062ba5fa8e26a1d4454992322749f0a12ec5e4770993144d063a560e38c7b2e9584b2a6376b99662563b895b3a256cfac608e1ac4a8be2561dc4a94212b52c830a12ec56d7728e28e214418c52ee27ca59962328488aa8649c162b0ab211932c8705889d2845d84b0ca2650710912b494a3959334584514b08c5966958932fa142514c892d16231cac89131a464bb17d3145755344c81)
(br 148
(k 9 33 0xae93929a5c44cb02b18b1b4e63411ab18aa58484a564b49f884aae359772b21095854352cbf82848732c528a38b196530a4954b25a4cc9f97710e50cbf8f20850ca56ca99570ea314528791395bcbe95952c1dd252865fcbba3e13220450ca53021ad0717f1712ca47ca69ad18a51cae840b3a4e49aa5614284977095aca4fcbb93926a495430c8a5632895935434ac99a10e9380f2409712be55ca3a565fc9f97729a50c57859a4e8c8274a109921c669350da31c43d591452945988c8f29e84d43d8690fa6443c88715e0964c87724a388cd18a0e24990d0b25f8a5a0e2ec438af0fe2ac4989d2ba4f4298710c8a0e3391951417d4313d69441d6508d1ac2943e88a0ce6589926a19d2ec9c95723eac86584594a3a89597e26a368a5833a8a56ca191f2324cc4c9772b224cb312b43c19c5f8cb2b650cc894b27a1968792b12b28422c22a8a4fd2503ba562fc3c9472664d49f89945410227a339422bc439191262648799a49cb1)
(k 9 32 0xb11451dcc693f13e5ccbc94318eb88c716620c3b93f15e2443289d5c41ec4544c5bc590da0b24389d91325428ac8b122865f8c528e4cc2ac4c95f2862e51514327e2fcb195733e57c8a9334d404e90f1221956f2862fc4cb0ab89972be69cb298d2ee4eca393352c58c899350a5334c89454940b92c455ae25e44e8ab8a2ac61d4ce92d26a5cca18a2956cf8c719a51ca5a3e11328a9a963135494c8afa16351447c24458b222e58518552c58c5f9076ac0554ad8565c5758d2a64cca396518a5e54d113048aca1221321fd871761dcae925514b10ca3148a85899a5353d0aeaca4d527029a6a0a6558b713d22652c2f8491614941281cd791749687d272604204952942743384d10e1663587d0a40911e4a514413a2ac911791dc4a9320ea1562cc489322043b8e20ab1224c841a6a5f8c88b894a1563899a3224b45b8af1764949c840ac26289a89f0ce17c9d907072594898bb0f621c228510ba1a49687716e314599250bf2ac5297213517e1dc910a517e1e4b3091264878b718a1225c8c0a8e2ec4110d19a644b09250bf2e51513d2a60b0afe52c9e96632c9388d09d0ce134928ab0675848b1251f49102cc3e8955c49129649cada8609550d470750e619d0705995d286929021023b88389d840a0e1fc952ec0ce2bccb24e5745b96f35264c1c85b2f61229d9af09d1eca592d24a634cc95b0ee2ed1305d9160914945b94b226598710be47c234770b32ac22c4694a2fc1e97224a11626a4a8750fa4e94b1762050f2c55905c81549117651c9f846ac22cc4ecab24e2e4b110a3344ec7509165423565534898a2a7a3144f5253028c82c24b513145564a517e334284991613224b450a1a142d087130246509)))
(br 131
(k 8 32 0x458638ae2e437a5619c3b95903b8508cd2123088511a958391023143a87d0cd20cac94a0e24e86d0a52ec4986695e146358cba7a1a4b18af2725845da5624c518770fa1ac2045c89594a468752aa3144e8712b22649f0a50a54ad7514d0b927c9116516314d31ca30a3564418638f21165785285793e66aa621c05127c1ec7521e13248ab24cc958832ea075534a11292e45da1a27a28a55cac90931c578a68ea21c3292d096ab28689d2324a8544b097932a494ac85912a2045e5092949695f23221d131290c089d4ac489325643a8950d22525c86d2fc2762765bca3a56146244ae9555c4a7942142578638a52744ed3d09593913a5282f9462bcbba865e46289d87527c5c495a9a1023581025298e4c851a5213a5f84aab221d410af16307310230a2ca8a594228258172e43887d0452fcaa86d0a11291f52513b57c2ec5ca262645547509d2548b05712a0a23795f2262643a8811dcb1)
(br 135
(k 9 29 0x454544b92525bd2b12603a4f8cd2b214a2985889547c1fc898b10dea98bf14b13211654d7308e53c948a7b1647c1fc52c408a59724588d0a607f2c4299391325bc9d212334116a593d27c1fd2f03e8672c24b48b0e62b83b0d794f2cc468a113289a56256b588996f4ec7f2a64bccb9352de4cc368330ae1cc298850762e44686110624c3d97e2ec2c44c88117662c9293306acb0a5247cab9754ad4b2aa0fa9d91305ca769c89eaa24242655d0852842644fab22524989a8ea15158c8a9392264bc348cd21256430893142468d65b82dcb78a5aa662c9986b06e4ec4ed732cc5d8950ae17c8f8cb5dc1311d49495d0e64ecb317e2eca1a4e51c4a42263da4e26a9585091a1023f85092216e6684e9722f6a383485b9321c44089aa261724685b8ae61c488a122c2cc950a5a564f82cc40a4e4a4cb1272ed0d0b30ae12a25622cb32a620c27a4c8a12dd1f0b319c2cc6f09e9663d84193a23e0b72648344c20c6906910c22d4725e2764a41ed4b24c14a458411064a4bb0a108b226529720f64ac20cb712924cc58a60992dc2f92f0e22e48d0b727cc703286b4345c82f88331c204b117627c87)
(k 9 31 0x4ac20c0f4295711414242c5192622bd2b0b118e518529260772c4911415dc5955502c4b355c978c70da4553908a9195c49c9775f4514638d215718e4f44ac832be5bc979775c48d0bb162ac8a22569a8a58830834acb294216e529572721a49892f0fe22cac83f8591f4c719a314af8af1222a65886389314f2a22a6ab90927e5649793a4642c53909d214578cd18a0fe22c428832be24ca50b893a3282c557244b31d40a798e5d8bf0ca4e4598af1222749588aaae2e2ac95f1d42746911a1025894525413a284638611223a93f32a8689895f27e65cd38811625044b49a93d0ce2bca28911722c4bb49c4e45549c94f2e62729fa6a49c4ad3113955c2850912b0b327e63831d2b2864c59727a1734fd5312b53c4e5275042721f4c72ae6a4bc96f07d5c41dd512622fcaeab210226a4e92209155457927262868b126431c588b726a2bc9f89305c95b2dc8a85ba8a264a893d18e5988a84998e4a96f1229d84084f493a6a2fc8c87d274ae89c9465143286711a3144c8b717220c5d85f8b918a584544a14345055721c55c0915344091629a232b88a12de2ad4b12961cba92f1452ae58858a722ba52858a8e4b49e9554ac62c951394544555915744c15d4ac4a5572b24fc46a124f45d91554c2c65644093b455350a691327a514990834d45292b2522528c84ca720aa8a98e1562266544c9330e658ca28cb156598bb28e4a484aee22a2726388ca9a232948b121c534b18a3ab22fc69c7712b2dcc697f075554286a683bab244c44caca9e1325f8388ca4557105fa9a848a7aee0a89424697603b90e4185f8cd0773152b2ee18a5da521324a46106516b2fc1429a8ee1b41d4950955cc4d4b32564884888522a1dc598af25e334628950e28ca1a8f89f)))))
(br 92
(br 88
(br 129
(k 8 29 0x9595733234cb196f30e315712ca4fc9785644530a5d49d93327e4bc489652647709914a5f84cabe2ac968ac8bf17152c5097f21e54cbd93b2c28b8b991f4f44e46704ad1f2b447c5925a14cb086712223c8712b2b64ecb095908ea386155925647d151852e228c5093d0ba5f40ad8eeb899711e2fc8b62cbd8628771ec4f52b1636b422ca51474ec99a0e1565ac9595b24a4c4529532964ec4ad1527a57d35022d07494969b50f6664be99122a4bc41d3d14a4ac629611354c4b696509aa725c4b294b22a4f53b28e5155112b23e4084ac7703baae5f88f12219ca3a9e24a20e629310c547c58d1508a23e5c4c2a8e12555d2b11f27a2e28b89922a2ac4e8452cc454a2a728c8be91522e21c56498a6a46521)
(k 9 38 0x3584548729a2dc9595518a1342b52d0871a5211555942852714f095a5258c15a4e4a556c4852d08a54ccb890a8e4589ca26242269591275d44a56509092d22c4c88f315071212fc4e45ba4a22a14341c949515143e8b597e1aca38812ba1fc62975296554a78b747c5949498524a2046292146423c839592aa2dc4c9212262fc4393f0f20f21fcd323ec596d30a5948a95b10e0cca18248d623c3f97308f0f41ac9d2c229612d56d452ee5b44e99f0ae1fc9f9732763392722607f44ca2a7a23e0ce2eca5564aa85293b25629650a8e2aa5649da422b20ce228c525a4c88f8552fc8b08f2ac28e2c69a8bf1325cc8993b23e594629165544d008a9c9150aa4fc3ca3e23e469250a60ec772b65545584d11e5cc1dcad92b2aa49c9daae23e898ac91358423d2d1074844e9432b447c47cad0909164ac92a0e314aa856a8649c9d9132042560ad26acf93b22a1e46993f2968f89927a19c299132b63b8810ba0d491048a3e2744ecad08124ab289911f314909294651701151f2aa49c4853525a4948b4c405ad07284a596329e4c42848708722a348670692dcba898a5a22a898b0a2e24a5fa5623e3f88faa611ca395913923c8b43c1b422d3b25a2d84e47704ec5514a1c44c87b4ac5b94f0a65444089c8ee3384d07a12c5bc1ad292a22725b88f29e8793308b07709a44ca78b28f89e94f28649489ab208b2848fa6223e43c5b056c8b0ee19c5911a4bc2992d09623c1e8f208d09da2eab93f2a23b92706a43c33922035a2e44c771fc14d1dc8b8c525a899294840550ce8b85d06a4891524a25645d132424a45589d464b3))
(br 129
(k 7 21 0x4e46288723210e488690ba2ad5913d4ac468bf1074d44e43f82c8c50a54ac4f5310771ac1648709d31c8b8aca8e4590728e1f49794b146174428770771fc912642e22653914a468599560bf1fcad47c4649a90208107f26a48ab21a4959914544bca111558431521)
(br 98
(k 8 24 0x8b13944c1dcb311729a62422a7a5844e5590774bc44d3f14643458c4193d2268f90722e5654d28e5549d89f25a22a4b4839174e4388a108b29445c8391f43c9908f1661dd090458710a545c2eae22cc2889110a4948a90d1643684bc8985b2aa1645da9a43c4f9071514343491524a4b409a8cab2284b087920427216c8b11e20c4fa4212b47c879172c24f44282650d28423ca51171e43683588b8f22949d91913e41c8111f21a9882646b2cc1028394f48529)
(k 9 26 0x6908b4ac83a5222e86991129564368912ea5444192f1462cc25a9497e4241572769486d26a4e471049c868871ac4794f20e949424bc4f8912344ed1303f4ad5118e45c428bf3020a50fcaa94717114a388870872266393a20413a529461025584a48528417e5444e4a12ea1149d4d42ac518ba13a31c8390d07a684418ab1a4204638512b44e44d426951274910a888522e2fc478638fe2b44094a21c5585d1061a4508911842744f4ac9160791fcb30a52728988717e16635a628f8989290d29988982ea5618e5286b08128c1312951327c5589c90e1425350904e94a5350d03893d14a27a50a7214ab08611028b8b090d11f21c87822c871020bc2f8c74ac47caf95724e5e4bf9612624f4ac8ee102a783b93121a564a793e28c5288f8690c2294958a118e83a525d82529d95743c9f91712206b2dc545751669594b0fe4e95917154ca382fc5694d25e4e8c7424ae88105aa522fd0d08b1dc2ae6386b1668982fd290d6684c895521213442a2e21a2149147c42494a0e2624e5331424c8ac8958cfac649c1dd3b2ea564a7a6a114264510a1664b095d24a4349e8929028a8948770991561bc4e8429462fc2348b0409324a44ea8a5d45145503f9025a93f04c90659a3e08691a5da0e08d1322d45689d27e8f89a1660d65d8b613245c638b30ca2e85da260e22045687713e27a988b8931102ac88fa1a3482049f95116638a4a23e8aa320a8a6a29e0e4a50a545c9d85088d4f41029a91727a4e48c9092f2309152ec10e20e969152ec10a83ae216d4b4a3b024e44693d0412849587917e2cc3593b4a521))))
(br 88
(br 148
(br 139
(k 9 34 0x52c56a8a104515651654f42b44c8568f2668644a59b90fe6c51f294a511a1ac8a8932f25dcaf95706627a4384d2c656c5b87f60458cbb24211e2ec690cd1423e88396d14b23c49919242338c5856856a7a2ec8ca3eac89598a11e134958ea1562d89586b04d23c8c963176234af1391452b46294b0c52a613559242968528839421d4b091911927419c310508b2275710e24d44644e5452b4284af13d2da47883a42658c880c24589d4ac256c8afe5c49f8675143a8bb1b13221f4c68c5176ac856856ab2334c694b5dc41c8f13f3569296111f07532d190cd19147c969350fe5645d8c511eb1921204256348af07551c909b930a514658a28b224c24d1508f314bf07f2b62642488f91e4546288105918115e2486d0af2ec22caf93f1854508d3162646295f2664fc5f8b525a5b57f11f316bb8629252ca55ca0971059674969331021e456a0e20eb085d92b4644941fd1f20e315ad0cf9323a856c56815ead9656452b2c6a29ad0ea52cb09254d456cbd8812962ec5a8af1324543d82c8fa31456d6d2c20f218a9c97f22a55c9688109a1d45a91e4655918b2f62bc3d98108d15aa293512b2ed3d0644a14acb083dab216a4993f296204176c887935a67c9f94b67452ca2a4a4643f8ce2b22bc569964847705942ca7a2b43f93522a58cab9162ed2717f13d1969592743c6acad83da3e28a6596103355f2de62cb287d0ea1164694232c4ca561168784ca4e2ae96832d2b15a43ca08a52ee28a9e93a0e64b48f92714a5f92113d0ad47c9995b286ac896856a3e4ac7f165464b3)
(k 8 38 0xa307d285912c24f45d87f0d22fc2ec57d912ae4e53b29a50454565052ad6b18cd11f6c447c7507614519155c4c94119a508af2b61d5432ee5b4bc92d14526a3e815a1f52b56cc59772824b4bc9432fc47893185176a78558659461a559055cb1942958cd11e1f4bb9ad12653cac9390eaa99168383ea6208f93b06b334ac94f41c8b11e5dcc516a17615f41c1f53b284628bf29653c3f943494256514b185b11e24c5793d25a564a993123e4594b51cae8568bf2dc0c54e46595315a529332822ac5a93549c32d1504aca7a1e54ca08a525a284ad96e15c9087724e598be99b2765aca19ad2e20eab285bb0a51c5aa320ae2cd3f))
(br 140
(k 9 26 0x10727e5e459851d8b1662b24a88197e12c12a6595a28e6699918b58c988a1a56558839262ec51c2741962fc7522c5c4b69592557d1472aeae8bea0e2dc5646849545c244b50ab2cc62a3e14762c838b54849388aa2611711724433b1655c2587f1966646693129e1645991312616315a4ecab20e2fa9c93140c43927058d8b24a2d4cc90719a49c98956164a7a8e2ec8f0ee18a1fc39840b6e184b693911a6746287d17e5dc4e8aca2e4c49d87315941c66922818205072864e4ab08a91718ab897d2a2908450ad22a4e4d694324e28e8b95108a234951dc8b82f1165749f93922a5b4669312a253ca69272862dcb307d147254169752664e4398a31663148a8450f40bea6650c9cae22348f2ba4c49f8929562d42294d24e2588185c5a55dc4a8b311a644a195136a5d4928ac8810c21dc1dc7f45c9c859a2a2ba668ea0ad08151d170cd40c4cd2522a2425f9311172cc6701fc9991e20ecea2e53ca8915262574bb0c5276206a3a5624213f5c495a2a5e4a88c5aca2768ba26b084e959099a820468b28fa9a23ea393d45c2ec95a2625630aa393327a5744aca391a2ee5981648b4e50303988fa2e22695895a824883d07d4e4c50592b413b2e644ca191a2ed5927e0b4234b338a4cd250910c551c9c8ba15940c93861226664565472724ad150a69171dc9c829a9598a17441c8b93f0ee2aca588716e4c51f266bf8a6a8e083a06b19432a2ac8a3a4e2564c8e095a2cc58d3d0550b24688b9764a81643b9172b619c898cb2ba9593d2660c26644087127e4f54712a107534af9762b4451472ba44ca792720e2bc4c95f1156641cc408ee1028b82297622e4e93959545)
(k 9 26 0x992b2585031ab0535fd57087272a989597620662836a664f458432c2f93916a14ca195b2ba314872a6c38a284c95a23e9c9612764f47708b2c25bcba94113a5449aaae4f455832d392549d94f08743d032ee50c8f065a064083489592a5b81a45b88b4d4545390f289845881a1e2ac670ad84e5a532ce29b50f28198f14f47cbc82b57154caf8459320a64ad4509d2b23682b5772aca085f2f650c5fa8e226938a28378b09591994e45710244c5342b51f54d5727a19c4e49596e0498814d45096e878b095649cb303d8ac93529a4589541c5693b0b7a7a898b7aa227a116ac95119a4d49394d13d0f28986910724e99aa603491634cbaab64cc17d1dd3941c968b52a2294bb0ac8acae2a993b51c0f6ac8da2262be545531762b2a38479471a449d4310329e49ccb0da98815a8989d8b24cc5650323cb307510e4ec598c296f44c2ed431313146158d20607554c2592d2ee574c288d24e4ed4720414725445849166614aa8bb11a28c5aab24eca893d2ac0ce899591664bc5b92729e204aa94328e45c55a2a4ad21)))
(br 138
(k 6 24 0x910eeac89513e2cca184ea2623e41850d4731c40c6109d2b49916a8f89d19650c9293d226664569652de31c752aa584275390f22eca992b21e4a48b935)
(br 154
(k 3 4 0x1e49c91722615141cbb)
(br 132
(k 9 27 0x20ca088385454114728256c4e92f43418ea092722e2749595f24289886a3e5d84e9665092508b14d31c6dc751964ec57885086a2606551490a0e4885dab20a0a4231ca11cc1dc3994d0530ee32ca5942594988bba5e55c878bf24c0ee8691e2de9f8978c510d2544acc747c4acb29592964bc5183291655847d0d2f26442e28f94325627d652b6484b08ad91f25627c50b0a2fd170578713149894d23e20c9d02fc9113a8f84896545c9886716e49c9094118e2acb329430265c41c93276909452ca4c49290f14b32c45c9d0a28d65983495a0b34ad1f12b0e62bcbf93114a28c838ee296438c74a4314a095510a5344a85d08b126254a694a66818a45d292945b8a3166244328c713e0e4228512b25c42e86b10a2b44a89d11a3c820d6513f4942285528a5542e8b28ad93a21c568b713e8997508994227ca32e24bc20e296a094708d5d49f8b30a34a43c88725e50a9a0419420443089d2ec9494a0a89420c25292d13a5d88d25421a4a4528ad0a14ac8c93127629a56d132ecab8cb1669083a89d5643288f99a40846847c3ba2e2c2a69312825445587925e51c3149f13a4ac3392711f214a52423f84340ca868870da55c9d14215a3ba3e14d0bf23244c4293a335711428b85184188f25a4ec5787915a4e91341c10a4593b146554968af2264bc4186d14b2cd2b0499162544091712b4643b85b5292b42b51311f4c47f11713914a598a310a58cbf9472aa226b98568ea0b251d2b1651b43b8ac89d2045651912a23e668a125e9f845c9d50414a4588989d2dc22d312b22844ad4112216c9c8a513a17e3b8412a65bd170e62b23c8a0a52232a892f1412dc465272625985f889a5623c8b8a141c45c504a3a1a4a8358b1a1a45c969311314ac49095a5217e59a1e62820c4792d0ee284c527c44c2b4a889d564a69190ad2565948393b2e2668a6a6228c5094131c99)
(k 9 30 0x31c868d593a21cac898afe0c26685b8eaa68458c710e518710ee18e56a3e49c4f88fa2e15ac082863f95947c534b293a5f431c8b97133421c4a97e2b2a2869b02a385cd1750424e4ea0e18e47c31d312b2614ae9454f49914a076564256b290a15426447c692d41f46513e2b247d3d2620cb4848b8cd256564b2a0e1335945aa1a30a57456a8a08b41c3d8b30ee56c9d95715a5293924a9484ca2606919a5c42050d27a1f4204a0a524e45193227cac96f2a658453c3349941c27ca50a292b2648f96f21a89828a5b92928ea683d24e54c4f95914a50531055d2b5142649597f2c65e50d0d21e4b79532c28181d52925640c669312261e4248e2554c505193f29e434992064ec4f9252aa254568a08fe1f44a4cd0994e4939132c2564564b29850da0d49c87d08a5549294510a254568cd1c43c88114a46822c47c2fd0314641cc50ce1e49783c90221c2cc8f9071942fc8f28e13a4ac9f03a9665785f99a2b45445451f2d43147f15d4f42744f8810ca55a322545f4b79530ca4348fa262825292243c0b8a9e5dc9c9332f65bcada0e1aca899d15e949572e65b49d9132624acba95518a254bb)))))))
(br 88
(br 148
(br 89
(k 8 22 0x5143b89b17e59cc38a12c6364a997f27e4949691f27a2b24ccbf91f04656892880aae2b45588123e282658658ea46493825d8b2964f559171365430934544cc40a1e0be19c878a136656c2b8c53ae4cc6584099a26c4691f17e958ab8aba664fc50d251cd13958d2b2ca2024ac9914508c9e89ea4e2c68a92d4d42c626c529650ee264a127a1e43f88b12b07f0e65fc2990f2c24e852d6356c58cbf13225cd90974642d8b1a3e102364cd11949c9f89325a564b7)
(k 9 31 0x2ce51c878bb14240408a30ad58752ce4949f99657c4c86d0d31265f8ac99a12651d6352c51d070658d35144b8bf07d3141e4628af2be664b090728219c6583c9361f4a50cb4542fc8f8da0b23a841ca52ec5644559924a6148f94d14d5a54708f8e62accd09c8ad176498c38ab29a594a58c558c8f9010ead6a8611934c9f94127a4e4b096d2fe56d5d1432b228683a420698a6a0e19cab97b296b492550c3a8d915e32c3368396357c4d94714b2fe809611654f48792d4d41ac1722fd4b22a2958b2dc1326dc8f9152beb185731641ca38c510f30a0d628e8f9632f626c270593645a53911f1a65b84d51f2865f813a4a315450c524a4d5650bf2bc2be52c3c96d2845b87f2d243c57869c5f47ca50bf29665a5615f52c879630da264578bb16e26d270cb20e4fc4cd61062ccb52c5ba325fc232658a5ace5c54512d34c26c839420ab93699ac620256d5312d60441cd915b15320e69a3e2965d8aca4a16547caf8afa0e28a498c516a46455db315732cc696134cc394b2ae1f4b085517625c4d9190353145a9671574945cab212647d810ad17641c670295455a56d1193645644cccb20e25c8c8ea1364d5150b50a15ed4714750416ab486128a2945a5632be5049a92511a364cd0d928e93a8624a4650f16303aa3e454628a52dc4b8928c526c14a8f93318aa283354741c2aea29b728e60ce394b266674d596519a2d4afa6a15652ccb4ac810bb0bb47ca597f2b62fc204cb0a5996494a511924a2ec4d93d14a19c8096e1074cc9291f2c634c9ea6a0248b513255d4b0d33349e9332dc4b8b193320e9a84c9352666c8c5abe10212eaf93d5b4658509352bc514a58d315c8c85b94503b4d4658af97e398a28a510225c4d8c515a32d414ac2c62bd3349c77))
(br 128
(br 169
(k 8 22 0x1331415a46585711e25e13a5ba7216eb28ab14551c1dc3c93b11e9396529a5853925e1fcad94712623c819332da5d49e8392e2528a68a52aa40c505712041e51f1152724cc9e99928e49d2109da422aa2724ed2122c49d471a62ac8194526658c454a294332255c838bf28e58d1f11327258d2f13b26632c81845956a084c8d32c21169094512751c4cd4121e52cb2aea17614a348b316a2669c8aa8f2266658991161662fd2727425499a7aac84c8c39632ae60497975564ae94530a534535392ca47d79)
(br 183
(k 8 25 0x4ad3341c8f95516e11e5997313509991a57cb320e2bc9d0d315c11e9d8ba9c99527a13b534adad2266cc84e54b28a47c2bd4d2e634d130af08d2746d047d394eca5913624254274790dab889c88f16a1e4368b313a4c834c958693121d98d2e652c36aca13244c9091f40c4ac5a50351c4ec2c64693d2ee6553519a5b45a5452ac514b694120415615e1dccb4cc44d3b2c62762051f08f6ac43d7f15b20eb4857caa9812d24e45590f12a479474f44ec6597517347c730ab0cb23ca096126655cbaa9622627a9986d2fe23c4689b16611f204cb09a2764cc791324e8c59bb2da644c39632f243caa9ab18a5eca08af2c24f4af9472ae44ca589b34c274c588728e52c57c8f2764bcb39691562668391f14d2764bd2140d59)
(br 172
(k 9 26 0x41122574a082e8d22499916a1d44e8810268cb2045c53b46426c1dc8f17e41ca093d1271768990313552c41c8125e28641c9dac61391965795f17e2b44d94316643ca58814cc40d7513334c5a48ab0e60c3695d2e26bc69a762ac9990315a52c9788117e4d4baa3e2260ee578b1a0e2d24595708132c4d503036a82de881a9628652d750adad22bd1f1072be44ca58bf136698bca1e34852c5908d4e4bf93324e0815553b1072bc2fcb30ada0e47d030592669e81a44517e40c9913d26c9d034c9513324e34c150152ac458732445748d127594a68cd0cd114234a693a8ca8a2321a623445947255210f211537a58d3521e61c6997f0af44c44d8529626a4e93d0a19362664f50717e1566589eb0e34c34d1329624e2269ab0a3481769989244d991350cb2743b8f209d13356d35226594a69871a651c23543135664a590211a21e4794d22a4f4c596718a204bfa0609111a534b2b0a8c8664dca7a4ecbf94729a724c39552ea276ab94b156515710af11e11aa198b2ae40cad899a9a24ea38b995f65451d190d34ec0fd4b48561)
(k 9 39 0x23c15f01f09d49c4784ec8f1dd6115544c8f9432969a8a1a8e6ac0e61bd504af892a295523e24c4adc50a2a6a838585414548d2cea0a0e574c29993022829591323e50caaa6a1d4a582d356d088389369c15caf8ba2a832e23d35126a28763022d48a99d5cc3c8ccb722bac596d31a6b5391355c49e81335749318a5ccb8a823343e89131a68424d7502aabaa39852da12a5a85d0f21143a93d2428c8179464ae9332269c83b3824ac9789c96e0b2398690b71dcb8a8a1e4d58a2b2a0b2ba8752aa2c243caa9732c69a92127aa683025845538a6f4d3847a82a28c516a694d696d14b614038210ae0b24e97331a6ac3c84794535a634b689529656ca19b92ea9399527a484b894a2324ac4f48c9412744798d24e484485392aa2d4cc8795a40e612b69c5294b4e48ca8ab284f49d26a23290b121474e4124349a713a4a9611352bc5cc150b9a6a1c8cb046a725a45f88b2e662c9793b40c49cb1966634ab02456532224c5b9a10ea23c4e9891561915353b0d393ab48b50c5a0632cab93b504665710c51e497a32145664e098531257450a4e2828a8938922d29095526a408042245a7092a28b726a07726aa28762d43c8cc9352744cc8f0bf5cc2351324e63499))))
(br 108
(br 140
(k 7 25 0x5d8aa51c26641d3b2262bc458b194735a22c9108a17c951412be044268935143e92f36225d8f35a2bc358790e62e82ec5528ecc82289119c2041d89d59413a175654946850f05993b1472cab09a11751f42a8b1a4a32ad4902334750952f25742e849947534928b22560ea4e94721e2ec3b97123e164b70ab0ba2445b92521e5c4b9)
(k 9 24 0x559452453508226611632c11e6593a87953059a1e978b9a26196b494523e9e83fa4e2c2c689a8ea52ca38b8a5a41c1ac2bea18492544093315f41ca590f2ec4b46451f58c14b43ca291612f40d631024b49d82fcb328e298ae8ea44c838479762969aa4a27a2269a88992d115204bb2ca49440cafac626a658731dc4544cd3b09544c0ce2de5d4b28ea968912662fc2046b0b250cae94719a9589e92d49c2452f0b4ac6594ac9560e612e2ad2b28e4bccb8bf122575450550a528ab082aa4e4f48194b2de226598b8a864fcac8b0ac60554ac63d6312b5fccd97b25e28ace85919655cad88f20650cac8e633aa3889af29a8898b30164b3204528770e649c578bb2be2ac9e8bf4ac479431614d441c9a96151c4d5034954108b0cb0d61d452d1f2fc5d81d0912c62993b4f49d1d45d94113257c8a9332c659c87ade26a368b093d116208a293d2664ecab1162ac9392a32c5287d17e594a691f31a69cc58b74ac4cc61d452561b43aa0e25a4bc999430cb4ad5304ea564f4558ce1454d48385290725a564b99a10da4545da3e54cb904697222c4389912a05c89722ca522a2bc4c8954ac2d8bf12224c4789a91332c44c751dc44c26ab095f286624245530ea4584789d0ce50c8f9352de32d590455144d50f1355044d4594941dc1d52b0e64f4c5848aa611e2e8999130472742d94a2c2878ae895ae24d5430b09454ac9987719c5bcab0b1aa62ac9a94553444ca193b30aac81cd354542561d49d2862c6a994527e4b4878594944d4958b714a8f84589d12b24a23c8993f4d49994327a0ae4cc3f94a5c9661594943a8670b95ccb68ab2c2274274a5a7a51c4f5331254d4c3852d4547c5850f40d39))
(br 140
(k 9 27 0x91016648834ac620e5d84d196409560ea9581ca7a4e487859881494534b29b33424b49589927a4e4c512117212d2053b15a5b4878408ea102485332562c6a085918aa38a399a2063151362c1e46296e24c9d95b15e66cbf943196684b692d2ca664564452722dc2ea66266959890950951744692b2da5a42296551c21e99b0a0fe51c87a9a0814ac63c911960aa9c92d059c9d9852445f89d58ca592d196ac8ad0bb6846856528e8f851d5921e704254b70c26649ca7a023a3e19c8113351c5052b3626289ea4aa28409030ee2cc58c575271714e44992218a2292d057a8e9588996e11612251c8116687873046a4a4e8155252b456c8995d27250cbb125171575790aea8e2743985f11a24c5b92d12b24e5d9671714e45996921e28ebc92a139234bb9272da90851c659716541224aa1e59451c51d651266cc5b8b33143b8b2a7218a9584a9762e24e82ac951022e43c95734a484b29712b41764a845122282ae8b90f22745b965235331590c549c5d92d2722763b8d31474ac62d1304ab2a49cd687728e5749093925635ad9a6628e0f2408c621e4849c96940c0ee44c812dcb510f2662dc205471a66644a873159274ae8090fa2ac899631335b451c5b85213b205571332563b895a5a0b756ca19762bc2fc691d561)
(br 144
(k 9 26 0x14b25a1992865cc6647747c4d82eab623e8189c93f28e55496ade25a998adaf623e5aab213b23e50ccc9332721c55932c276614775344544cc9c8999728f8b50ea5f8a3ac22aa15947c99ade9a80ee5d9721612bc69a722beb483b85e2962ec659832864ed1f08f14c4d45d95a176498b715511f11e2f656ab2408999a71962d44cc790af3325a4b396d4e54d0b90bb5bd9511f6245849c91f3326544e5250b955423e9cade2c23a8b795aa193929634c4593f276634da94d316654b696924abd847996b882e539314244b093b2864e43aaa6898ad8b7ae66345d8b9a6a4b434c9d8b52f64fcd49392de6355911f32ccb847d433165f88aa062aa4ed332c2398498b7899a9a51c9293f28626c55ab20cb28647cb792527e44c4dab26ad390ab2ec173196aaab22b4bb96d1422e4bc98924a5355315b66c47c54d1561c5dcb68cb16a5552d13957c4549f93529a51cb0ad28382953914b2ecd085daa6554a382ec56ae24b4598c534e18a4953912d5545ed472da454b90971cc51c5c9569e8494674bc8aaa4aa98b5156ac8565252f29c8a9b325b49e89fa26a0814a8991f2662aca1a722dc4e55306951c2b48113928ecc95509d8ad13341d6f28622c0751647112231abc93954c4dab2668a991314d0a55853d22a15e4f5330ab50527)
(k 8 20 0x9584687b2841e88f0fe244188a515656429652b3e8f9852c249c295132a626c338cf96e23e2dc4d89aa0e9d85283f0d643c3f8913144d4af95528e564b093d2a619d1512b14743c838bf13655cac9551222b45b84e458a58c29634accc857c8b2dc9f8d31595543688f8699762b5351594944ad3b0d312e628528b718a3385cd1f0ad2dd1511322a4ec911dc0ee4ec970fe2665d85998a0f4a190f23e51c488ba27e164b095328a22c4896322a3368f85595a266a3897852a3e4cca396152c4cd3b01b53d28eac93b2c287a06059a26528b72ae054b69272aa0a529a25c9393b2b23398a116a382958b47d2d))))))
(br 108
(br 148
(k 9 31 0xa38ab8f2684a490d2fa4d4409190e25841e4a289aa4e2dc35d090cd51d4b0a59ae8f89a8cd4e41ac6696158c4f45c4b0a8620435d1f21a2dd5310d0791565ecad9470ea35c9297d296a18a50a247c66963564294770a2893284408d70e25641c4b92828380b9274929150fa2bca0a8620e4c88522c498cd18a2dc868b32fc2e45f8cd1425042e51910d24ea5a663162c2264509634349ea1e28627c8397616647c5294b04fa32274528a120435d3d4bc4244548488a8671d4348d62c65c89714a1714f48f9a10a52c20aa84a964cc7916330a4f44350912e454424b1ac22ac611092ca4e4a68672662bc235636040a12cc2f9070a11dc468652943592522a3143f87d0ea1a44c99a2d211631d0929235c9990d30a45492a8e04e98a495412fc19a5089d24a6a44b8b927a1422c8b192552c2758508a13aa48a5a8e1a45f91951419c115284431ae2e427d091ac2a8a592529255ca19330fe114168650d22648a8752da424790b19425148b0a12344b8ce925059ae225d2f28a4cca094a0a122d8104fa4aa0ada598970ca17c9990d2863564594523e41c5b4cb71412e52b661ac3141e8450fe6345b86510a18a4b9b504d2e2195451411d48691524ad087d01d8ee4c8284a52ac2950911a6688483c875292494a092f3665ec3995723e27c418ab14a5c56312f5146593a30a5946846b5842da57ca094922a4349290933455a8e408259092ca58c978b4b2211ab08e21423342ec508af035b0a2048685299a2a83b1ae2ce2852558cb085843c8e25f93d4d52b1411421e4ac8388b091912e23c4290720446840942a18af08d334498204b917e628990ee2dc87)
(br 82
(br 160
(k 9 31 0x10303984ec8b10a558590d731c83b3e27a818c508b23c5d2c22ea2acac94b082276ca883a922cc2986ba6a4249f8771162669692f12d32c1812859f102579022a97316f424164bb2be1fc65c54d0905558c4759c58cab1352024254b0b331c2054909cade5d4a4ada2de5252f1692c6a18a990722c93859a761161fcd705f28a0beb08c72daa3a5619f50d7915926a5249f92d19541d5b13540c4b45784ed330d74b49a87f5d43b89691e33e2ad0925e2124b5d310949c155034f41fc958972862bc6593927e22c8492f27a6292a03fa7a23c8188b13d31c4f4592b22e8531451dcae90713a584408ce09e9452442c94b18e2e9614942444093b12e1014ac9508119c2ea4095335661c9c86312e2548492d41c644b2933574254b30328ee16c3a95e10223c7f04259f07719c4c95d1943a93b1020eb225c46598327616c4b9692be564499612ae4fcbe8b0a4a33e2e95315b57457539092a8abc91624a818b0a6a0811ae4a8b31761323f98e07b41c250cca4a4283390308531d3d1072f240c9a89310a11e2c8c72742ca928c7266404d693d13d1649c90312a27a9a882898628ab24a5249a8658e60ce4789f2b626a8194312531c11e4ac610ca1d42481d24a4e44f8339352fa12b19c3dade5149110a59808b11c55a56494b313e24e404cb16f1dc6294726627e9a88f1130c728a4943f86514b1dcaea561166293f20627e9784fa6a2029994710123d97095a024ec8993326a49543204cd)
(br 172
(k 8 24 0x9a94513d524ce89eb5252c245851794249693915f11311359c3a922524928b9a7615e5584cc7943c4954b2124b56103b922174991392e62e69aa0629240ce097d27643ca581105244c5e5090fa334968a217330e9e89ea3e4e42082e8a227484b0203ba4a23c4a94d28a40c9988f9252664ed3d13d584910771042051318e4b44953964428e968cd18e44c819532862349e95f2fa24a9ca0e1969e8410d224e4ec8111eb08c70ba54ca287d1614e45cc3ea2627a3b97d1395a42cd0313552c1e42cd3d0be2bc8989d18a1f52f07747c32c9c88b0ba1d4288c51021025999a1275cc3b8991060ee9ea121330eebea0e8089686ba26494b9)
(br 64
(k 7 27 0x13514c4d4792da808411016641e56914d33496839a3e091494cb9432b64cc4ab2224a1dd8114525e19a59a12514508c50fa0ed651ae49cd39811356642cc939431ae32c951494b52f28655c9992728a6d4e094733a3146597f0fa35cc0aa626ab395d29a104b69251256452b17341c594b99992ae54c9f94320e244b69912ba49496a2628e524a29531014ccd3927196276899650a1ae6a592d27e2268399113b49561)
(k 9 29 0x1491b518128a6f4991431a4276b793f0f249d3d1729a8a6a3e2de8990714b4b4ae843d8510f06552d0118e4fc9695d1014bcc696d14d6044053d2269c84f59913d4e4a295d6442561e4969732843482729aa564b4991354f481985226b48b493d0e40579634d52b3064a9072ea1e42ea5146b93b1969a9132d28094b5842543b9693062745c8a4a765b45b432c5c89f0e69d93918a4b53d22614b5249992d20657cbc93d5142569c92f2965a543063ae61dcb7835cb7a564f4c58850eab48b913a54c4f52d2261951f12d41c12e66cbb88d19650c3b9734d4af96d1e42b617450d4514b44c2262eb3228a9782e9565cc4ea6a27658c7920e47cb4a02b889c89c84c933524818b94f44b52b12760449d992ba272b18cba8a50c838a20ab92a4bc5cd3b24e9a8b090730656c8f92b24e27463b0262ca99992da26aa28b8a26644bc9696544bc9ca4a27a52c9392f4242e62962aead97929250c1dd2f13a8083bb024fcb484cc8993f25561050a269282750113e5a4794d40ee2ac6153b2d256c3c8cb20644d3513b52d1f0a241c84afa18f172b087b0ea0745789910a20c48ae22844785b2fa4942e447a6a25a6389d10140d1329227c44c44c938af2d25e4a59634d45259114915622cb488a6149f93320e534524af94322640c5cd0f2965e45d533045a9220c3f8692966b857a4e2e2a3880a6a4fd3d25a4944ac256c3a7a2fa8988b2964949f9071491422e42497d26a2bd852c64b5391996045d0732961dc284b90b94cc6e4849335341cc5113d2444f5030b920c6584f9350ea5e4b38d727483880a262e2969251e402b9721e43a942278c708a4d4b182844f424559815740a14d49e8329324b4c70b3244405030d22743b828972574415944048491f13b4e440451c80a7a4e4c72262026588fa6a4941cc5793f2bea28458952ac5140825f4b32ac9110128a3285791f26a31a809690ca2029389e8ce1229290923ccd))))
(br 154
(br 76
(k 8 20 0x1632920a4ad255848966a29b53329597914903b2850d27e171245130a119a5b83352b504274a0a7a122ac8b88b8b825cc2087927e2faa095916e4f4bf0ab0ce2446692d2b29c97f27e11ab9857a2656c4e8599591dc4fae228a5088127a3895e1dc2acbf1132cca18349454ac1dd6f13e21a1ccb712b19c564810bf09144c8303b2842b65f91e0ee2fc3f9ae1e42665f90310227c5b88f1664e859959302286d29571044ac4ac6931c2845994316f23c52d134f501)
(br 52
(k 7 21 0x32c1d4bf1012bc22c6518e11a4a85f86a2c2404ab2545784b11a664a28c749c15631cb7a02208b09572ca56c8f9255a4418b908092a21c5c8792261946690215e3b82e4ab4f42e4b70b09021642747509d2fc5ba8219a308bb)
(br 58
(k 8 21 0x14b2b63592710d2725bca110222c6b19635d2b27610128295a261e4438488938b3206808792fc504808ca10d091102809135cc5f88d254434504af1dc21a9cad210219c2588b0f65bc5b9332ae40c3c94133231d590c09bd5ccada02a1ab22849d0aa2024399b0aba02c397d2d24b4a3855ccdb2a1843b9692f62345d92b276ba827c950954ac438bb0c2a093f1414944fc2dc3d9ae49c50d7b1166049596f2765a49695d1768984e92b0e9a4e1c8c7286234b487709143444c4b043a828085f9260cec085f95940c0e4490911845ba72b085650d2561e42c8af0822dccd)
(k 9 31 0x14130247c4b824455a9232c3893b12e9588f8f258412b2cc9d44c44c979420bf8915cc2cd6109144c388a127447861176808508ee282164c088f0ee2ecac850480945284489594bc284791545cc5ca2a13a44c5d91f21c0212841652b28e2dcb8a92564cd1651944ac1cc36867122584c092715e22c20d132761ec1a8cb08b35c0b444c9c87306b58cab8aa40c5302ad6f4accd10e508404351c431c142658832ac308509272869591f14144c2c93f0f21c53d10319418e9e8cb23e5cc9f8592262bc818711021566687923c089abe4785b1064acb990d11652ca114521a5843593f2964086693e1e44890319625c228651dc1945c52b2be50c5b8244154a15c45d10e744a49b914b20447c790724f44f5612e419ab991308b02f27d3d0f22dc2ad010ee16ea08bb15eac91a0ab2ba4093f1412823b89f12616c439032762cc4b4b198e17c478cb29644c49c2de95a9223c6593923e4042825dace44c9f91a5087f1540aa958e20734ac61073302208790b32826684042ad811ae409612264e42e8610e22ec4514124421a5993b19635c3687930a47c8985d176ac8650cd4f40ee2a94327632c6046d22628a4793f0b21c46695e4a840c6595b2264ac809610426246d21e5143d85c838ab244c809161fc478790b25044b8930ee2bc668b70c2254bf))))
(br 92
(k 4 8 0x4ad452c228a8c90717e1e49e8434912664f559)
(br 76
(k 8 23 0x29622c3d8215332ce2dcad9273025f9691334f43153b2862c6514b49714ac1dc2fc32a6613a9e9530b749c2ccc70952ac4054709ca8a31cc78ba956958594b7215410e225e1dcde8870ca2eea289d0e6255414042287d10a334c096930a408208752922fca68690e21f52d12b19a4b5412042ac9512b4ec4791321a256a28408ee2865f9270bf5f4d28c50a2a825d46390d17e314b723e61509101292104508b712a1a4c093919a8a81c54511f27442880899a7a2024f50325a2023a9565ec2ad3b04544c404730b32541142fcb30ea57849d0131c2cc5141d25a3141c445ae240c488af27c2cc5787522a31c628820d617e4e96e2b629622cb31265ec5b89f1dc25e5f90112f4e43892d4344248692d13e254bd8710d640ab21222b69988a94240c8993b0ae1949589d18e20507)
(k 9 35 0x910958d393a4a96622c4997d28e13a12a214a3a4e4f820ab245496859a4a095949404929192cd2f03993a5b8428ba2665fca392d24a4accb09d24a464a195310922a495610ba6b8a38ad9062966585911624c4f0ca1453168c86d2124bcb892d0a618e9597344c1064e84a99619487161202478978ee23483a82408969760ee41c9588384099125e958a596ea0880939694a48a598a13952d851472929691505549408231492915122a08ea04a92d2129582ea0e52441c932fa2dcbc8c512210916e958931221043ba5e454302b7947495415d4204629730812544292512510465c75272053684c71095840ee408932665842398127242507040ac2478baaf22451311321c18e23c553324fc1689d24e2aca29094f4109202212b68911d4a294918aa08585092025b93922a21cc28c7a1a41c9294727ab29421c412b2549693924a194ab23e4f48391312e1d4478830fa1dc308711763487907725604a9094ac4692711e27e9284b27251c2057d28aa08aca7a12a8c9560b189728ad094922a494ad93f116598598ca166be93928e23c8991f2ca41cc293d54c12a9592731e5648a93f27622c9294530a4e48f91927a41c388850fa51c8788711e27cc717324c234b721a6684a8611221e44985b93a1643b87121a5f84f4a10439421dc23d7d504284b70b20e6499610ca4344889d0f21c4af))))))
(br 128
(br 76
(br 172
(k 9 32 0x15533e104ba95306649c3397310221a5284588194a9e85b09d20c14a5f8fe1f42943697521a4d40507d5142fd1509a04752cbd8c72a644c4d53928a27cad2320ba4d84a4a521a1cc7709d5242dc4e4a5102614aa84d1565141985d10e1ad3b11f3326445784ecad27c47c5b1991d42bd551074544f56514a0d25f852a1a1744ec4584ea3e52c3f85d1369c8438bf15e26c2e85b604464578f210234c1cc7f0f65548a90d1dc4f40c8791021c43f84e8fa23c4d9190921dd0315708634c4b86710e1e42e93b15e1e88a14a0f622c22ca52aa26c2a64ea769c84e8e60734e4790ad20426ca596531c1143ea2a0f22e8a584e966c083a9224349309d14a26c3f8ab06607b1ad4507a554ba8911070878d65695320615a2097d4542944bd1508f2ac44c7f13613aa585690e21e2189e10e6985689d0da234208872aa8482489c93a434bf0d315e27a52c8c84b17e5d4cc86d2744983914a1348483692227aaa90d0b20f4750ba0a827457a7a1f48c89b0ee23e574a488d2ca5685287a0a52b45cc7713640c9e9554e441c568923224e4871394541e45d0942fc1cca59270b64ec4ec8f2cc11ea98ee26a4d84793e10326cc706b0f616c8123213556c1360ca8634d290770ea50ca593b03a24c6983d0921662b48193a2048c9220ee8682690315e5596a09b1fc4780f4a522c102a99a615a4f4c70638321acb50752ac2fa2acb56048692a2a607523ca089511f204b50792948c9450ae2868488f9a62a64e8a193e1365b88b2fe1631dd270b318723c8c8b714a27469a761272757304da5e8685f93341cc5)
(br 148
(k 7 19 0x1571660f44993515e5942ae8485b15e24c6a5350ec0ed4309d1f49e82fc3b4d4629532968f94906b2bc4ad4725e26aa18931432ca9ea8a18a4d4a108493d23e9595f21e52ca50a52864645586b0425a89c88fa5e24cc0895a9652450d6d10e2349e9771a6c6811d570da2044f9a71422bc55d2f4cc4bc6993d10e2665f8a1a3e424d709c97e09b2fd492a6614b28871a52da5ecb29b34bd27)
(k 9 27 0xa18814246387f2da2bca2a5623c8389c83c8ee5fd1f0a4a565c59917340cc88413025e425e9cac62925f8d71392565c51312f2f28683f95b09d8ee2fc63a3e15e4f4ba8794cc2ae97ae206114a4f5396051325e23c5589b27a19c4e4c717e2dc998af13e1246513d34cb38c215c4386b17e2bc6154527a44cba95d18a434b89474ac4e4296508b74ac2852f62425e89857a66bc80f9090ba4f43588728e2fc3c8d31361d4578ab2ba27c910b705f8c62cca515631c4f8af2ea18e498752e24241d555012a72194c0a8a4e8a490927640a9a06e539275450ea5c4a497b0ba2bcb287325e2545588f18e4f51922a2e61dcbf88b22a2344a8978bf16ea486b28a2b65244a9833562d4a588f4ec4ac7f0c74641fcd316f55c4e8a283b94a2aca188d2bc28a95a8e1ab434425c10e623c4e4c720e34cbf92618a2baa2975292a989c88ca766b8a293b292818ab92b28e44d3d026d7317e2ac95ac6142a593d20611e52d3b17d2ea898baa8a2264f4af0af2542544e9a699a8229222c6644a86b0c75549987f1335243286722a3144ad451834ed410ab2764242e89f2444ec95b122d4292638f222a4e8be95e29286a4e13940c3b89309d47c20c5989213a5783d1362724f53b0fa276124a11133224e4b18f22d41dc76c8b2f21424d9551631e44e8af2ee23c5985990d2fc6ac4b06112aa18e09a60d6382a293311e275130b1ab6498aa8bca8a8f84d893a5644c4997b6042c61428f8c24bcbd90740c17d704938d359d3b13b4f43b02b4a108b13931ca51755fc52d491a6308af10d2342959910205f92b0feb189f244bf8638d223eb78af2ae2949d0fa09d4345f4af1026648988998e256aba4e2269e8a48a51136f45f87d1dc184a591327a9dae60a531c2956f0fe1425a88193a1f4cc86392634c26c3296751444d1f0671162845a8ee2f62d4bf1130932750d35d35)))
(br 64
(br 148
(k 9 21 0x135124628a53321854916a0fac884d8568c51062845ba922d4790a10ca47895862942668b0a422ca266359661662325a8732ba5fc465652422425090924c284628a509b484328b535c296a48931ae256cc81e4cd1ae4d4a0953296ce83caee0ad52c4b89b34c33234caf9872a6a4ab249c59d211495fc848ee13a2849995d242425071672c634cb29452febd8b52ca3144f95b11e5fcb39071212ec528498f2376154839c12854309f13a2d45b90e2ce9783c8d31dc049285450a153417d67ccd524999090a151c284a4a963229aa56ab856850cad1a64587913a3142d42a94228a6b84e8930cd2856d0795dc2b4ad96f3562ecab89d2961a65aaa60aa8480183ba564245085b29429a514a1332424424970832344985293a2125b8a2a925652f0b54844853547c0832bea18a107a568c50c2256564cd3222cc57c8c95b12720c6b852a123c83152b2322343089d25c87866945075157564a51434d46f42107514a508529ae13ac68a28ca13a2a8335ab3144d4b552c4242754b16a55822ca52124d45aa4207713a4648795329a52d5915618a3487d0a5154a28cd4cccb)
(br 154
(k 8 29 0x65449c911a4528a18f21cc9d1496642b88f0524298f2b094b2cc1e44d0a547c1a4b70b60792947f0b324c16c390bd8925d8478ee09d09332c4d8f21a4559910ba23c4a91a0d22b252c4e8f26542953b28a00622c69879087584959430955f4911436641dd2f08b276898b9a0606a4991f2b45081d83c93a0399764a89d2941a52f142554ccb622762c23494b4841d45992b25e21c3f8150b61a4498bb16e484478950ee194508b21454bcb293b10e52c2e8c20bfa76b085d24e50c5f449d6109140c1e4770771fc19c3c8b61225da921595847d07931c0fe3c8bb154124611491642b232c2c86123e52c838f25f4931422562843b94a5a84e852c3b892069694ad11a488a58c25745657516f164d89b533231c9592f22648450b1210624c5b88f1662d452c7714b32c24513362594c492b14247d0d)
(k 9 31 0x9785252b22609d47d0d06132c13697a4e292ab83091f4848184585cca9a1222c4e865534ac8c2a8a4ac838414eca50950aa5088495a159276a68ea2421a4c516a1590a5a76196b28848ee28481a92528c516a23c79159276c8842432d2114d2de5a4ab907082314b696528a58d3b1572765a52b2943588709a24c81ac219aae8a28cb206cc8b094918f484490cd6244ed55057cc5564568651421d45a8cd226124ae95528a34c9d9634cc8c9151090a5049ae6848479094ed432aa09528a4ecaa94b2ba54d0944c29a56cae8c729689b520a124eb2b3214222a9db121095cccb086a123b8cc95d58425432c9d8832944e8275433143b850c691966b89d9665544bc4909d2d4b78b093b454b195b52450c6589327621c5d88b1648386593b2965c452d5d0ee31cc591333256c2b5090c724ca2a3234c57435866942514868b32ca1945247709a0c26589db126643a92e21c4f88b2c21dc50d650aa1a4ad86111a19650ca5276244da8ba92a12aa294713b2ec21c5d8a10d6a487f13a84825549464524508772d4464b191328a28a6593b3152b0c72c22c24bd1328e24c6589dafe25e166bfae65bc31d5b14358c838d355c44d030beab2524aa85905a16e309b122a1492962d446459244d88b7119664315452daba8898612922923b88998a454d899934c254898ad352184cc8ea2324694d018aea528348ba284292ba955093564a290d0ee978464ca8b52b22949503492a2743389333218a8c92213450ac60924accd4cd41)))
(br 80
(br 82
(k 8 21 0x4d56321a28a4352b11e52c569130ae11e6393d2429790d13652c4b86727a12f19cc70514b48e6a49415d45245d95e0939164a87521a2bc8f09510d4d46397544c31c3d09311e31ccd06713931cca97115e5e5211a44842924589531c20e25c9e98e4989e8a4a6ae88af18a3c85949a9214e4b8b3213d2542546916611a459560f620c4b8b511a244458af26a27214c174774344e457039a5ebc94b08b23c15ea6a420a6a1a9c9352ea5c51319a2c63c8b213621e0aa2448f1a449d0d10d0e61654113b061594c096927a5252b03b1665582a9210f412e1ccaf8ee5344356f0f62accd10d12f6142114d1e416c9583c9162ac5d98e21a31c1852b23e4e49e8cf92a4849d8468952ac29a30b0a11662ae6848668a18f21169587512b3145d81dc734bc2ecb50ab26c17c5049b31c50c90a0e0ee19a86866ada5dc9384bc7758c9a8ab242038908770bb4f4d716312f2bd330a18f219c4189b2cd29)
(k 9 34 0x4383ea5eb183e8a581dd4b24e3a852cd74f53518a2c64989396e0931d4b1ada0c51d52f4a42c62c6948d74e4cca8209d1a5131630d2488108ae8d29d80fa5a91f29a4e4750b75945109d18aa281b5355241544bcc51241a4314b71a7594569214244e40ea43821a948aa0e43e8ad52c5152f2e62ad351412442cd650920b28480ee398aa1249e89d1665b82dc4f0d40b3ade50c4589b4d4ab93d20e9c96544c504c894514142497aaa04f4bb062664568af0fa16448a6a04a9789316e504e49092aa1245552444c8488f48411f515354548d12b15a41c9e8d70da484a694921240c9d91330a5d4b995512f454a2ad20248aa4843a88b21e348613122cc731565e41cd7312625c2ac9127a9a83b2a615c15e9a91e31c4e8838b242441c13a8e1aeb48498a22dc5a92a093234cd13d2421eca58cb11613e41c4d90312b12e44c8389aa9a638570692745b5532d24244d46d0b7254488ea0faa48f207725e19c5598f13644c9e9212ec1765153910e5cd0d07a10e3086989a976bc80ee5d92ab486b9262fa84843a8e16413d1dc7312a4848996e0752ac911661566682d12e0721d82ed412d2212a497134e534b28591ae1ccba89112e22c8f0f23142b8b512b31c5d))
(k 8 25 0x3681b5392ac5981c46d06b0492fc399661661484389322c5d88993e26a0e63495a0d62b45fa8e48417e9a8f24682fcab16654d6505f93a43495a122722ac9511f126434054b32d40ab2d5650e423c5d0671a61e49099a314184558578d240c2bc9f0ab22c1a4290710fe1d4558ca0ea5787b12e40c3385d13e21a458d21fc9e9211542823b8cd1561680ce458ab1a4570458458ca34aa60cb0821750d21e334b693d2ca2b4908b36640e420c930c221a32c818cd2564ed491412ec2bc570951c4ac8b20d20ced58978723983b86917e174818950e627c1488191620632d0f1411648f08f08f0e64f4288a5aca33467d4152423d210952ac89aea25e4ac8693b21e256292a2afa25e2fd5910d49c17e869612924ac4990f276c2865a4218a478498e62924ac9eaca25e1745352119d090238831964f4a48ab13c598a597e4e83a97521215927a2fc3f8570ea1ec3899926a5993a3c94a14550519))))
(br 92
(br 76
(k 8 28 0x4a46048f9222142286907a6c424a3209451c948824b4c50722744b47117e4f44b53922609a23216a429a10da5c4d694d21a2fc1345f86b21a2d45686d47c9e88f93910a4fc878bf12c911714a41288d09c8e222955564134a108112212e508ba1425b8275650814a4a508f95b25a4e83909a554bc9910ee5249e8a11029a84888b0da1a45b9452325344084090a094228488ca23210247ca38855c48995527a4b4349033142d4a1184204c889d09d0ba3889142414247caa94960515)
(br 78
(k 8 27 0x21a99a6a47c9e9552ca2148a8391350d2959090fa23c2b88b1454f46992708b0c51a4872a650859a660c21c8790694bc5fa5210a52852d3540c4f95912d157136434968358d244c16895a3e40c1a48f9134d45684a435a8a2725ed592769e8a593d0dab084b425a525f842a12b884d1350544d4978570f2424a10c72064ecb09130e4710a12b226cad8bb2666c43389f2c2194a384d206488528c7114284898712b24241fc5908a25e21c309494341c85096e142598b08c610d284978bf0f26c4d086125a564b08da27c4884689a40c5108d24a59519)
(k 9 26 0x908908b888116e51c47a524d4564388b722a9c8418c70caa6890840a526043985d25a2148c90905621c359ae1021dc2689490a23c2cb2214a5a8295212cc2429a92215610e9592e8f89b13d5841391ae5241084a1553510a0c216d534aba424341169c856d1321e51ca49332569689e0a113ca695910a6988fac65284d12d0e41c450a1208f4842098d20420e90a2a1214d44090e25634c9a811a6990f0ce4d91f07243823c811165588fa420875249f2564843b91a59458c812c247cb68d724e41c289532841424689f4f422c13cd729410e8f9654244f52d020a4299819ca52b2684ab94925a3629986109b21c90a5e9485588b0a59471ac9684721a2d44bc4b26c50c8f07727c2154529a4ec9e9212268c828aa69090724548d244242424a507106d23442aca2041c84d0d3564488ba5d82842144389711e47cb88929424092f0812952933212411621c9691f11e4084097d4ac9c90f25a41c99ac62942953d0a549c8193b28408fa769c94a4ac971e414222c8f93f25a25c9e93924e35d292b25b822ca144c27c390a388b27a0fc4787d0c62ccac87f0ee2728184593e528bb0da214aaa4210725a44c8f8694e45d90d1210795948b11e0e4dc88120643c6107f0bb484b194921e27c698ba0f229451034d291e48992f24225650c8989f5c5090b52fa25c564338d724e3ca32244c5)))
(br 132
(k 9 30 0x9d126434b89912420ca8f88508f1852728696124e4aca096f15956ca38a08ea0eaa693d0e619c908419561e42fc2cc478b244c8693a5284f8ba0ea44c3b98a21c3c8855943692112a534598838e62b45b8434a551cb086b15631c2829789684351313e2545d1411415940486918e2784a9562b610947294505212ec2425d89a2b651c9d0952b6584368771a61ac958ad16e2ac638839431560aa5243993923e594b489110a1749091a52c47852a265d82ea8a2cc2caa0949274504504b087928a528422564844ab129e81dc792424345586109a2b41852f10e1ac638b314723e2b42c90f1ae41c26cd30ee49830a6292f4ac838875f4368334a5141575650a5514428978931661b414ad9a864686293a0751ac4e88718e2cc9f8d71265ba521a11cc9e831d3d504a396527e3142ca43ca694a478a6b120c25589d4eca105852b28e504a290724234d2904bd292fa134b294720e13ca12421423a83aaea4ec1a9551552b44397611432841cbb2944ec968a511a47c9501d49689d14a514aa97312e11d5b1664844f8b728456a2613a23e52ae22ca13e46ab23348109587522621a9c93d2941d47313923c315610c549c295210c55042054713e11f2cc9d13608f2944d89f1a65588f89d2b47f049a521a65091929244c9d9752aa14b244ac824ca54a43a9190488e2c88ac8662dc565a1149534c08cd14214226848aaa8f88514b0a5a9251caa93a174ba94519aa085092a10624e5fcb792b2a65993d09323cc0850cb34a45044888f1dc1c45d28e25444c9f12b05f274b7086a82244a384d10a2dc6116525226c12ea089f2aa35c498d33023b9426284ac568cd14d2842ea3e49c3294120499)
(k 9 27 0x408ab4348147c1d442a52166a48652743b85112a2b4c88ac98a49cbe86285a2b2a69452724f43080517116609d2dcc513e2bc594b50b317e4bcab12a2da869b12b20d22acae8952f24f57512b31c2ca868815140ea2d46110e564ae8952b43143150d4e440c18549125410598932047d12918a27c8f99a27a47c4096f2b627a584c488f93d4d53b09218e3c9331332b647c8aaf214a14a9da9227a1d5270c0830ea1967604c595d27a56d0729247ca9aee32c358b728e9484099a2520b535c2952931249c4297522a9e85699a252cd9555b411e27c209550aa33499a6a0aa9c95308f1392ec249332951307908b10247c3b8754a41e4aa94724c5b93b226174c52842265d8b4a2a2b4528e2aa61c4b186549c9421c4668651562946b9632c251d4121a514b29590acae22dca2832a924e8a09021fc16e4ca521e48d012cab30213a51c598bf2fa6153324e1dc2c86509d2ca4cd0d09d5142ac854644a925119031564a29534f424c5d26a11a5d8558932944cc5292b116594514b32fa2264e824cb32fc928504994e49e8691762bc3c96f2c254cc509345491)))))))
(br 105
(br 132
(k 8 23 0x44a9a4a410a4087927a4a880929292184909852aa4f42151f2e21e47295a156b282554529a5949914111f44c598bf29425252a1a294890d72ec908870d624c4a8e5039a7a1e4908951dc594729215844f48faaa1765354912923e2bcbf8872aa24ca48950955350d11f18b5353b04f565504b59630f64ecaa94d24229a8fa022021046b93b132504404952cc29a434a993d47ca4872a825857307f23e4849692f3065e4b08a527a898aa8a491f5d49783a8954f490855af2282be880b0a2c2a284494a23e1ad2907514a4a5474dca11290892824c88f8a099a8087d29a2945052308920c264b31232fc204a093d44c2950d5641cc558a1137254d1054c5091328e408a53221ec908fe4ec4496115e344b9)
(br 92
(k 8 37 0x12e13a464ad2be4b42de58ca99374e52508d51c8792112155423423e4596b0f62cd8b2aa57c0ee35a660d6a382ea5a11ab283b93b19d5911f0d41dcaf10f534b10ca232408ab030a2c83d296ac9191a29c92b11223eb890f09a2723488fa8e2fc6b8831140a85d2fa08b1664cc6b84d13a22a9aa287f25a18440932394276568d117e1b44194729623e998ab08993b2c52b1472049e90d4d4102394692945348511f0aa08c3583d14a0d44294721a394408992840772c49ea7251c2c4d110635ca69195841655149f94726e9c89d21e57c9290d2ba5b4be9531064f44084851f56426a9c9425845f8d710a8a8224d12b24344596114a14a9091922aa4846981035a3e5895f2660359628fb1620c394bf10e2e24b4274551dc204598ab334294d70d7112a48ac89d58422ab089708147c610668e52048515e09d1dc588588d62ac9b90d28415eac8d748529)
(k 9 30 0xa09ae1dc258550fa5549285f0e648ca996114226e5782bc9c8409ae9d97925268c35cb32b2554359194842826ba5611f0d223e569372425041b87b2322429d8569260ee5787d2c44a8d70ca2accd12920c8686681cc77142166294578578ee8f83ba8215e3585793a5fcaa857a6e1669d962584418d75142746684a4af14a4ecb121c2c4bf028a3b8e6204578a12e2124b110a2949a97d099a32a08650a147c86a260812424a4b29ae4d48a8cd5241e413a13a9d8ee5884ec9d254869211060af1ac2651f2b42e87d0ea1ec4f8a28751065082aaea09ea6e58aaa1161a8a290a3985647313e5a84b92a2765042724a95e2829a97d0f222447c9913b4fc2bc9f12b55c224a291a4e82840aa448ab942a291a2d429a50a6a5943ca1a07f2c44697112a13a8692132e4cc1cd3558423e56881195131452aca984585992e1564689f0399622147d09323e5a8256a495723e484812542c4408f219424d0d3340ee3582752b0e6578e52b222c2f8ab9022ae4fd0d19a2ac908832a64383344fa5616227cb313a4ccc29211ca4d45a887132256508834a45ec6692b2fc2643d88b1262343289ba7a2d2126ac89f2a64f44c93a2b21124ea9214144c9e8d61322ad1904d5132042990f0e64e4254a11123489c90e1165f80969d9323c92109f1162fc3290d0d25356509d2424d44f8bf11694828aa6929204cd35d0105991a26e142448610ea3164983b8b65ac3f85f1062fc3583f9134ac2768990e162b08e61321dc2f8a115a4cc9b87b2c251c498958ea20caf089145284ac9192922144a8871265d890a9623e0b11dc1cd2b2822544c99a2ec41aa611a8689d91f09da8a8984c9661328c8a11062323e8b4935106465591334b45056114154c44c8721a4080d6254368b50c22051f22a12147d3510e2825799a2849d8bb2acd1)))
(br 137
(br 93
(k 9 35 0x28496824ac494211a07a1b4811acbc84926e4f49c82a86740426e9ca3e13725a9c8fa2f24057506748428a4489310e20c428952bcd10468d131c205410ee22c57952202528a084687708624cba83f16a23e106a09022722a8a28a52bc1a43b1421cd0125a2b43a9ae18e344204234af1264dc9194b2b25487526647cba8aca5a8685843ba024f45689e98e23e284a50a93450914515e1fc9d98b20254c9e9370da21cd72a4184730825b49690911f564234850ba49435c579121f40fa574770288fa40828844a0211640887076214404b093d08e3b9ae47c1024047d5c4204490654d41ae8097923e1522045110a48c3487b20c35cad29454cb0981272102b89350da3a82b5371022241d87324c2a4c592d23e1f4578893442665684690224cb1028aafa6a4680a6398849ae20c50433514a592d08d4dc4247513358420885052ab6605250d62123e9020af8810ea104735049e96208d112528590d6404b09252bc1cc9a8da0a291a4f45792d0fa42456c0f96926e54c8f9652044489306a2143d8e6688a92845e42ae4194247c3e98e1a2869b227a0d64ec4695f15e26caba022b4a58752462c49d06b2b61266c89b27a2d4b088914131cbc8d7013b195452da6c89e90a2d4ad8952661ae578475041687d15b534ac92d2a48489989b2741412049d91a1ec9797513e56cab88716a344588ad1362544e8c7405190958d95042952d2aa2ca92863a7a53426d19065484c5)
(br 89
(k 9 31 0x564d110a585652a635c4f89d12b2843d88b0c224c4a8a92320b198e4942a87f10a274d90d12843d87717e5544f8b293a164508650ee13a3987b0ba27c569020823226c9324b49e89eaa6434d712aa0827268ab227c3287f0c22545f88b0f6584958fa09d4cc8d06ca8266899a9a12e0790fa47c990be35c8511627c498352aa1fc04691913265ca992f5143e8824f48f9ae25ca906891f15a4c9532765843f88b1d4264c70aa2540e6359420810731ad4112617cb587d25647cab93a2763647b09913a5f8868ad335010c70e64ccac94148435c468a10ee5e45693d29620230a0fa275653644a93229a8f88fa7620252cbf1a210a5543c8d12324849c86d2f24f48f99a848208504851266884699a52c9a92d13a2fc9b04e91a2646b8d92e42822560854349c86f24e4da024c87b2423345c98a1420824bc22cc72b207d31caf883404d904547c4d86c8f64cc20422c22cc74044d93a2340fe6b89d23e2043c88d0f65489f0d92e48488092a25a9084086512a27c4d89a8f24cc90880a3e6684d97e1b2256a098a5283641b51f11a4cc3f84b8d63987b07727c3e8a91322540431cc8b2aa4e83b93613a2949a91f2aa16425c668d914a9c9211325c86c89d24c4acc51391361e490901284b1)
(k 9 30 0x13e344334a9821c990631d41d43b1168689514a808a2a5a19a1e49088b1124b481040a820d68c925266294449092724849b8af3141326288124250835850a8a9e826e2ae4598a18ab89620d49295926a58459c4c9a2204868a111a20c4290914a5c842840a322e43b8af11a4d46504dc93a0221826440942449212b20865c8d123218a1cca5a7a23242490a761f44046b10a234c70a51624642950927421a4cd0127210a6297e0e6132ba93f13722d011364f4651011d41d8812aa1548482a44091a34435d452b6668328c21a25f8b513d0850daa28551162045f89c8ad9b248d0d13e1ecaa8a916aac86b942102534c506515a26c308bf1424e820c8d10126cc71594b4928265372ae56c5f93313a31c628d9464345610ad04fa6e6b8d110625aad89b29613735d610a588b2b66b9022fc5d5530ad1322c89b92f2549284096a11a5089d8ada026383b80d63b9b22b49e9ae2bc9d89b12a4e8af86c9ae1ae3654b06b4ec5a89b1422f69b8bf4cc202ad8cd1021ec4e92325a2d44f92529686835d0115220c9b89b98e2b45f92324aaa88c86c84fa32264969020ca5f90d2124f4c55045344055318a9086888d25e4343c89f079284b083f90226c3d89510d2d41b21ec4a9390cc1dd4b13e4ec5693a2823653704f93a9e8404d14842644684f09ea025085092f11a194d92426388f8569b2668202204772766b841896254568a110e4843d8cd1a25480d4869b24949b88315a2d44a86ba7a4cc8f87d0f2584aa880936484bf4d42349a89d9a21549283eaa61354048109f284c384598a0e64b81ac8ca8a54caa89b0aa568a291f48ca580ec358e62c8808ad2fc40425c6b1162a48c95558408a569b20b22b49d2c493)))
(br 93
(k 9 30 0xa526a0eea0897a1a2b4b088702244aaea4ec19c93116102ac857a1a14ab187308795915e2ad332be4e84a8a50661ec4d96a13a5743d9652ea54c25eba969066409426b8b192a1ec5089995654c2187313a13c459ae11a3596529a2b56709b21d010548a0a5e1264a8b524a4b45089d21a12a9a84aa721ccd70d752c3ba6e081504294d93144bc7509d9012044194d27a47c57823e298234ec4188724e26c4f87329446a4213327a52c4992110e434578c55044a8832b61d51909b31c0b62c69b90f1064e48c93664c4dd530d61945590d29626ea691f15e688594968831b22852f2425fc9b89f4a44ec4388f95e918a08d914a48429a6bc8093647c62a7659d090d113b083344398a49014d41a234919296438a90f627c31d091b20e635c3ea5e408af0410868c7364a12321ae5486ca6621c2126392a2824648110927420c849632663648f9a21ae4cc43a6a13614284a024686b8318a903391535c5794915a6ca5e212418b51093142bc871af26c58cc70d7464809334a45143650948c2a66c89b2c227a8095d15a2043146c8631631422ea5e2024383998e2024a84f90118a4344089b13a58ca59294cc36441a4652a5615b06b464a989b87d1264b440912112249211374e49b1b226e52852a960e61d8057a6e3b9b21fc8c89324239a4614a8f80ee95a8a9486890e274b1)
(br 89
(br 149
(k 9 32 0x2e44a4d90c526c58d3507f2029e880ac2136a589e852ac254d2712923414a978d950431c4d92a1721326c9012a40b89326293647c6c92946446418a8c839a8a0fa144a59370f25288111a1164c85f1332841b22aa5226cb912a13a9a9412022a4b10b09723648a9012826883c89d1a25f827cb1282134359451cc5587911608c2585f0ea49c3e89715a08b13358d292c410a528c26c85898a2528f88d12a0551dcb69362829d85c83a8b936425d1f1562944a9494e43643a8628f2604a488512a8c82beb294934a62cc2927204c093b23e13e504d90b15d48c858a724344e515040ac6364c514925411640a8a808204a51624d4aa8650814941b85f0b149c4ec952a447c4d4d928a434188ab1392e45489b10a6899a0a526a4344f9272e63b894a3e2842e8cd25a4ec08b504a51292842852f0d61f4398ad0948ce4c92d21a2829e85290a0a5a921bc879330ca154258791ac9392d24a4ecb68a106b1d48693d14a4e81e529584264bf1450ea8c9b223e17e6c8cd4e40a525e19c399029492721a5549a88526626a8f93b19a4b49e9391325c894a2a254d70282b292921a26c3a8593345c92d2724f42e5611522841294a30a3583593a0a090247c9486d3344e8a1234a295518a28223e6393204c89d364a9a8247c5c8a10f2614aa9ae11f2941ac992fc3144292a34509)
(k 8 29 0x2c41161b23589eab613a8f962174429551062b227c811561624c9722a4468949191026383ca125044a8528b94842c4bf1a224245447cb10ea4242b4589b214a628851721622e46893e254cd0b18b926e4fc568a128224c851562e659c54ca29670ca6293d25a2843e9394ec8f8a508112e2ac214a5282272359b210a4a8a58d11563f83faea2a42e45893a1012a46897e11a344588588d94542c8a0a6a1b29c856952102328ab9671629489da421a22c5190a914a868879721b22349389715726c3654b08124c59c852764f99a04c883214bf2ea5587314127466a020cd5045290252c9681ad014d42953904610a32810a521fc08a28a4e8ad0e6a090125a47c3f8a29b2335190851522d84092a0d64d466896a961944a87f27c2524e8790ea1f4404a512a126668ad23e4e41522b494a824c85523414a54a422828a81ac812e419a408792524849c93d15a594969360853644a89d0f24a4a135d33))
(k 8 20 0x5c8ad14208d3348484ca8e26a56d653443455314a2fd1f2c21b247c529252b228483242126a08e50578cd47c8a9612b65049292155446451cd126a5845fd41434344668950849a23a935159504b085095a485374043e91924619a298750e62b44189b0bf1164485298e19a35c3e89b2324c8364d710621c669020358cd62ca994714a4f423a825546b841a3e84827a6391f424a597122a48c998398d7364a108c9b23345f9152c25c82bd010cd3648a8b90aa424d106c8b923e4543447f0d12826692758c9e8468812824f4a391514c234b18688fe998688ea18e4e8348a108d295011391b24f480a761b291a6a0814242bd4114123e669011ca212638a586b8a09529788f99a4044d88f97e0fa418e507d25e63ac60b9335334a52b))))))))
(br 97
(k 0 0 0x0)
(br 132
(k 0 0 0x0)
(br 114
(br 109
(br 128
(br 107
(br 151
(br 153
(k 8 28 0xc529c6398a47a7a524638992ac314d2a5a196b88cd0a92c45984b4a917a878665611c416346cc515e91854abe0b6aaa8d91a152a88be9412ea584a98c516633438a32232ac854a5225aa18548cb10f23c63a6a18e19a2a4a7166274628b10c72bc4fa3e18a4e451d351354648d92948411e8d88fa6a166878cd2424ec5552930431423c52a7250d450a9272584a495926a4a4919471020554d51952c3143149114d18a608890ea204638cd14a4a50d15123228e9a8b136e2a4434a789d156484ac91926a2b29c9453141224c87d28a31c528752324a51b0c51622a88d94e204a3)
(br 145
(k 5 15 0x11951c5fd6317d56c5f5352864b48f95527e2daa48cc8de55c58d591154dc46d31)
(br 160
(k 8 29 0x50c465592c64ec50d3726253d4b35267ca789d32a4dc98969276b884ca0e2c24ed851314fcb695529a091455352720de5889da5a524509570b30cb1631cc26446818ccb464989662c425c4198a166464710b31ec479221320632a4c5142454408b11765185496d5c4464408cd16c58cc70388b311a52c912f6094249312ee4ecb896364c2921bccb0d252c5d87b11e5c4c9ad22329ca365141464651b29231ca1a521762721cc47965176524c50d22bc968711262cc248cd14a4a50d083939454b494916628c528b129e2655b12d0c52866391514f544949570a70f62945e8bb46c20ccd09332c17a28d6d2864a4b30a34dc28d3116928628c59937262ad89c8995151f)
(k 9 28 0x11b0c6a325e93f2d255caa85e98a2728f8abaee544af88ca862a28a8ab9154ec4650717143c4648f88ca369489ca8a27a22a53ab22862a68c93721e9a89aab626e51caa9452721f4529294344c8bd28a594b89311714642a4a506f4a51b2be41c236628af14a4a43792d434a888fab6252909350b10ae31c3792119a2ec2791f17aa988f9192c64a4548a30c64342d8772ae5449311f2e65948c9292be5f44b593152334b188faa2a199a5449d8a911923cba9ab326274a295726e2ac9c84ca360de4843e9392a24d494ac628611e8c9632722ad0712156c46cb1a1a12121a498a31764e48daa61485184c86f2ac6785708313c478af12657ca885da864d42655b08dae64645295b11e668a906f2c66acbd90d2360bc278cf11e28d530dc4846293923612e4c8a8a6a14a8c83799a23294820cc54345488a17a534548c28de5c49091932e0ae9488311b23247c3152128a132468710a94d47149ea72a989091f56c485511cc18a2f46590d11a5587719e334479b30992c4326a99761469b95715318e2ec51ae62bc28d4314c5449c837a364a490957135514868c22721068d98f08329408d58cb2a363188da76236518478a32c4ac88c85898a9084ba6a0cd2a4a2921276294294b1a864e52908d1468694ea785cd1927250c4652d262514bd8b9a1a25a83935059a3225aa996328a4ec3150d07556424d0f16d50c2f5151a923e43caa8c721a515290c72364648791528a30887844a2a9aad65354b))))
(br 145
(k 8 27 0x18e41c2325b5190f29c95731c5645e94741c6786b1352a45993218e1664c8ea2ba5884c9021324e84d462932558a189c9329b82c4c10992ad3b1650c72f4aaa3617a528264bd018e34aba29459932274558554d49d937236308ae91f2329489488c862a365b45890f2a22325285f55d41c4893227246559242454aa83f9494d446c46c9915e57cad9212a25649fb2a2b6abac611b5e49d93f2864dca492925a4f54d11b14655c678a3a92554b394d2b62329b93b067a36a185198e18e5789f1534fc2e6a193b47c4e5590bba36378558bb08f2da54c558b694667867ab21624f85e98e18e8f88da76839295044e42f4a998e2345888fa82272cc88113a2ac505371222fe2c51b11b1f49d860a5215f40c638cba424655911b2324f4a088114a2accd4cc2f69b91b18a5046388114a4d4a987b2864f531)
(br 148
(k 9 30 0x4cc11443c43d53264a19470b147c9885713e232a28a294d4cc4cca6aba1323489a8a9aae5953b3045388b28209750d210aeac64c4539412a650c126a59931362ac519732c627ea9a9e51c2ca87a7629e9082bc608c712e5cc55a9e4f4ae9592c65fca38a59528c83d8b32c6b08af94f27651c989672aa26cab94d2e650c90a6665818299abe1ecae96b2ca4fca589931223e5553b2822a44849f8cd2c651c3d9591365849e9672ca54ca093350d3901fc8721e3e9571434eca695212e5297a1e423c711064cc4a8a313a2865d850cbb654598c7023c4b8896248f93b146548950ea4ccc10a514318e18e9697a654bc8bb165304ae8a99462cc634a714f4cca0a320a61322cd432662ec5296211e08f124a91466544a8b30a72c4654c1154132b18c16a4182c48bb1962cc63867334152658c14c429425a8c9322c54508c8a314e55d6323e3da36099b525342cccd23e2aea99812d2484c198233c6394b2b21366650f1021ed0d)
(k 9 33 0x27215d264c119a5c4a48bb19621a2a91a1d45286b5b42d262907182c496547cab865a1e2a447c83af620e4093d0c14c45593715222429c990a713258841a9622c349710ea2049893747c2ec4599e0cf5049e8772e25357b0c51624b85399a176528b99562d22ac5399615232c4f04cccb2a4588de0cb3150f0629622a43a93d1424ccc146c0994e50d20654cab96121e15c9e9311425a44494915241c409375444cc32d1f1024dc47d0757c47ca489112e2744588913224c6688da7212e1395cd1f2ae6288d8de23e6594527a4c44e4c113e2bcafa8621e4d84cc8d96290808146d9508128cd48cb1222bc41cb1272335414542868f93925a45414ea181c44392d1249c89714e548388a9294588429561529982488126433c4b98a8d88da1e2bc50cc112d2821828aa6e5e843c4e4a7965282534588bca8aae89109f0e6244518b141c574449522be6081124caba66d5315318ea485055311a182a28690ea2945513318235860cc72ee5bc14d5319f1bc274771824ec2c4608cb15e2ccaba1ec4a3e26c4e4528652662749d87515343d2113321e4793d10f1214cd6105309b29c378c721e3042343a869162504bcaba22d1515d26655890860a2a9b8b18a98e633e638bb14a2665188f0a366c23daf07520cc4847a8e2729f853ca1a66548a9a1e25c2cca994352c23c318830c7294294a31531ccd1860a8a2865da0e0cb4ccbe96712627c4b88b30251c9696515e2a6678b317628e266478af1665e9561432964fc6096323c27e5eb522a6518518ea146538af17614354ca528a818608a1aba53d3746422a65a629a840c48457a6e32cd494b0cb22cc48608bd1762aca489d41ca885192118e8a89996228422aa1aae2669da6a214a682956b13b484a695b2668785293728224283a722664089b93328298890a8e43559))))
(br 102
(br 148
(k 9 30 0x2b46953cac82b489514b092d0c6232599650a51663f8a193e23218cab0af2a64bc3f94e236304568674a5464598f21764e94114320445c958608af53c9d88724615a8d94d0ba15a4f93108f33c32c409560af2ae6591f2942b46589f2823051908c93d29ab192d23e62cc096629ca914303f8d28f83e86b1524648f8af0fe17c3286f32c1bc9706f0791ac8b0971d4254c10c127c15214c99a9e62c869311434f4398ad2ce1d491887a3e564a28a7a324784a8a923e5693d28a5642d9630ad46c4f8ab19634897116294204510b21521f47911f48c4292b0ea4348c90604cd7929a47c2fa9e4ecb195225c4f8850ea4ac418ba23e304b314e5b8b282ca61c919332b4b19451562748128210a5ba2e16e868548b71e49b8a713e1d48c9391122bc598c126c47c5b89784bd17156266538aba36a788bab20e614cac8af0fe58c6bca72665b94523c47c20cb75cc2dd2b26e23659877044a660fe1dc194af45c9b94125a29c5993628215e8ba460349065b87321a11753c5495928a48c8f13624c9b87722c1165b83c8b657c398470ca2cc9992331216e4e88122e1b4448771265689991b0b747c9b8b343cb1)
(br 62
(k 6 23 0xa910245ca91565140584121a454b729229e8d89b0ca1dc46d6108f91b2a4b091e0692a47b0b324428840ab24641a885)
(k 9 35 0xaf19611753c8f0e22da1c43c8772be544a99592b69c94314f4dc4ec8311f0e21dc57916244c28b313622e9584c51751c2be9ca8a41c0af45cab9432a646ccb047a364ac9ba5e2664d84798a22c45c8d902544156b489f2dc2e8911661692045996145423e25e478951065b84795e26c9b89998a1964888b8fe2cca91894354104ec45499996a08b1aba5496d1735351f5cc9589d22a24c4d8c70ee2545d902988590c5244505490e2214524a115a23e6090713b2de879450b74f44ed2d21a30823ca905cd4126e40ca9122468a106527a8d89b20e2b460a460ca1524788b16e4dc55850854a92514488b722a8d89c8ab31223c8b8b722ab28a6ae20122c87908f5648394e22a2a519015e9c8712362cc609965449193121e4548d12222c5b8612e21748c87920e2b4378a20a91561dc32cb709996532c8f0cb46c568549220b72a4810ad1523ca2e6249682a5172ae20c9b845a3e0f2a28914ec2048d89143411e15e54a2e8785489b0b32dd23032caf15a2dc1648129a8bab211e244b08610ee26c568234a146ca7028259a5e48a322722a46387f2565648791925e8394a2321e44e42347910a41c2c92d27a2054d1d41821826251726e54cac88b2869c9072e243c8c860a360e2568690a92048a90d2242a423c4bc6f15e2ec50847aca2244bc8347cb0811e979371bc558cf46c9d85689d8de3b8a78a08c123637a1a5642dd1514f43c15a8fab606f4cc9b097ae64c4ac8c115a5992b04b41951f5349c88922a478b32e657c9d8868f61dc9b89b25611e5695915653855d3b2364dc498a11121fc5787714e26c13b204ac8f2569160eea389992f2062acb989ca1a23e23e5b9821ec0f224cc120629c448a926c26c9c9732ce4545592f0e247cad13148c1365ba560b64e48f92b0ca4344499522a534a089d14f56543139139594b98879522251b45c28446c29d154ecac94711b53c9190f41cb1)))
(br 87
(br 152
(k 8 23 0xc129222c38855c81a2e574a09332f226aa185599e23ea28678b215a5bc4882cab2a6860a1a5a43891a08f95253c5688b0c145d5728a29c998348ad2b258c9a95f13a4bc4b94550ca690d0a29484a44f982284c708bade5148792912924238850a1a0d25692323e4dc4bcb314e142564c70a12ec5194a19e294ac89d0bb242434c493328463a721b5171bc518ab15d2722a5332ce22ead94b09b43c818751332064791513b26e8f899a4612926c9090d1561d48f96d4ac23d2f30423ca128222c2dc48d392522ac9799e29cb1)
(br 157
(k 9 24 0x4545ad2f10f534b094f14d4849991712929a8f8b711f2ec4bcab12924255c9996122e26d3914d0be40cb394323e4854509c8b74ac8191726e176979331221ad0d04fab210d265290ae5dc9791524247c264a90691c41391328695915248d4d2344a4869432aa544a29172ee484468771f426c8182653947c8a91706b2ac28c949371dc4fa6a50c488933124a49196b47c519570d22dc2648b9362ac47c5911f1d40ee948e20d4b10879370eea78aaac222a4c97a2725c4b09352424a5333041942f52121a538529350990d6948b1aee234518a70ae2c24bc8909491245cb09334842dc99956156489150a50c1234a1a1a22a43c868ea08d4354105652b1414e50d2d655c90855a6a5089a91506943c4a52f272534ab94323e5499610f0a32e64695f2824bc2348912f0ee51c35961122998a5117133156399523129489a92b2524d9960d226543054996534ad08692907345c8f9152426589b2ae50c918950de28cb713e2c49d)
(br 145
(k 0 0 0x0)
(br 162
(k 9 32 0x2820deb5a969995f12628c4b844a0618c28a32234c195715f274264a126e2cc56c47c990d225c9598330432d210cb4bc264ab4d432e4bcb9a3e52d710a143450c9989f2f226627295b3652cc09652064b4b58912825754d09725e4acae903282ac85290d07d3045b9412ec23e609622322324c88b206678959211162ba9990351c5749996510e5c4af94d0a6a56469471623042d697a9656d0f08c95f66c5393913e47c2644fa862329984cc7b23e4488fa5e2eca088f96214f225214a450c6f45314b4cc0864e4a515a14c1589b306484439961963184c8c7ac62884885b99625c5688914226c9d0a6a664685288d33c2b49309ca9e56ca18cba6610e8f8a0b0a4f42849b0fe1328c89509d244b0833c8d136594ad40c2b4235030d624ca08b72ec18e225433064cc66c3187332ca0a5216e11e5d96206950c8698f11a5d450d3910e5848c92127a23e9795910d4ac264cb11f1cc47d4d08f1dc50d5b14d15b63d3330517)
(k 9 31 0x17d0ae4842ca63a3e17a32c5391f4cc5888d1435bc32cab0c14dc2740735f51f2861bc50d0d14e52cc717633c122909962a431c8fa3210d31c690b2a8631cab9390e62b247d4b19e23265863a561bc2950d62c3044c91a14e2749996219611e869192ac485374bc09931c6596f47c52d1926e2c54114b12f4642828f84ca5a55c2d625c868faa5853496957264330c722c1c44b98125629c5491913d52c890992c42d68f97633c55c9b50c2a4958e629625e8cac629a296b29570ae8788ca6e1194bca085b9625184c8bd21e2424e454a5e2b48ca6694823d1914147c679370cb2750304b91f1362b4aca8603eaf82a89e85525e2a45ed354a4b296f02958450c9711f2b44e84ba1aa5863a4218e4bc4a4cb31e594c18771bc4a49597729a5955d0529961dc4796314b26d5717917d4b31e2744387f2ae504cf84694e534c29d71764ac9087713633c6586f14c26c5386794724c4689d1965349095725e1dcb7ae61265584c8a198e23c564891221d4508a58c62724e818d3525258c9caba2968694d0bd4845584c99e21a468479762be588661561dc5d8cb2565343f895ac6484730b999655c6089715658c908b111e5b89ea1e0c60e6b993d56c25e4794733e1ccc696515a196b794d27a25e9c95d0fe47c32c9c8ad1622449d40d17)))))
(br 152
(k 9 29 0x1571175341a4b71566089f12a4cc8687f13a33c458a908b13b25625d172922b45488f26a22e818cba461825589d14d0c522d371392469996214f1520de58aae23ca58aba661264ed4311627451a521294cc9a96629c315410a10971a4629752061dc499020a915aab8a194126629c8688f14d3149a8949822851725a1429089495640c8a9750ea4e4cb0c115626c9988113e164b48a919e20620624d1723e5241dca185189710323c8f94b53c4f98211f53ca90a31568d867916193305332c44d4ac85913a22e5096908d2a44599611a3088b87918a3e84ec9a9830a60e44388d2bea79331961748a9170b227c5594e2665985886291707d32ca90a24d446827ca947c314a72b24344e8a10234cb2ac9e869164314658f626a32cb308117438a82488a48811821c44a9690b22b42742050f4a48d93931c5d84682047d2ec832722528688b0814f422c6b05613c48c9b12b1cc4a46114e5b84b95614e2864acb995f12947c53a2e5688f95243c2847f03e96e4e881854976518a08b715652c398a91264b49b8610fa28c8f0a911724258ca989b2b25a425c7d282274398a0aea5b890af20e25082110f174204a70b74e43b84595a28ccb0cb14229cb30a90568e65649c96e2cd3308b09e40c548550e22cc32c6116248830818c38ade50c811461023988f9762443f951069045564d091f29e51c9090d2a227ca998914e4bd390489175e53531ca5)
(br 157
(k 9 29 0x8104a47d20c438e221a4ad390a11e4215610e65b8bda0e1425e89195224624d0f12f2242ec2f84491b21e4849a99e5aca3089244097514ab90f1465b87526a1a44a89311218c4889d06629c991170692dc388ab26e5ac83897097264538911465684288b92f14e568811224a4518991dc29d3305689723433ca90a92f4998772a221c2ac99a6a24294853cad43c1562f51b41c2365694e27443c438c614e54454a3e4345048b96908628a8f839a661071aca908328a3e8a0ac650c1f55704143443c438c621e22d2108729c46ca29410c60dc998ab14e434a12dccb0bb06796ea796112622417639a0e15a9b8a912228c4e85ba560ec998a70be5889b855a0e25a879290948fa434a29210b743c5184c9620faaa9170909454e4ab94221aa18a795d20e43c548a31421ac9712122e41c918a7a1e2b837a666089094e0b14dc162bc881ab286858ad21829a8348ae2be1a47317922a8389d0972ac45ca90348ab2c45bd4513a9c83789d1222ac2fb1205d2c4810ab28a2b6609074fc4dc518992f4c514f1231564dc4dd1520e43cbd2b44340e6b5957126878a312e2d64584ca9a21c5384352126a2745591a4e44f4a290d45c5bc9aa2a21a4554312d22a838bba66658a29332461391965ad6f0e252c8188b10a2742494d2ae454528ab29213caf9334349b92920ea081325b88b434948aba724d43990712225641d0f0b12a4455231374844ac4ca9e21a8b8839560e6244528ee0911a4ad14125a2868a94f24210c8b8731715849c8b72f4498498c515a21e9591710d484434a30a94544550732ccf26c4c88d0ee2244196112e214a989d156839390c12ba43c4e93948c518ad1232dc3150d1434a42dc7d2424bc8f82a5412ec2a4a706293647c26c7d25426a8a9232a62749091f1464bc5592226e294870c14cc9f)
(k 9 33 0x1eca120e5d87f12e51c9997125228c4089111945c2f9372d641c9c97646c1986120651c9a85706124c2247319623e50c911362ca252408912b243c5589f22c1dd3314623cad0b70e640c8f87720e27ca985ba6a23c4d89719651c4e93314626a4887f5d4244978bb58420e5d85d96e27c2dd2f0be1763988f12e43c4a48b16f5444d84599e22e9a87f14624248933534174225611f42dc4085d9562745185da52244839191195842ea820612445696605f46c2dccf1224bca895714216e8f90f0b74340c192e4ccb732d170184b71ccad08faa64f4ab95b15651ca593722e50c9984713a17c4a8771422244987b22c8185b9361965187f2642725844d581464ab8a121a14e90865a1e21c244931651268b847a8e46c33cab0a70f64dc9a83d99647c6313e0c61424d8555046d45687341c4e4a31354bca884e5432661324995725a3f8308c094222c1cd2f2662721ec9593310e8f90f1395ccab8a325a204b71731352b49c9792be5045394314b1295ccb186615a9b8a312f2ac8bade2364a418ca728245cbb31c23c45853c830e64ac8f96e24c3389f0f617c9b89b09d41c518b326629cb1))))))
(br 140
(br 96
(br 94
(k 9 34 0x26c40caf27e54c858ad27229611d584b590b4cc4396f27e484475392b223a1034945a4b0a964e42a9650935154f09b32c90856c9b4cc5849145c8f0b508f2bcaf92128e2b6998ee0b22e64d93321628ca993f2722b465a5629e5842987128256c5a85f475032525f46395328a42c5692b15b055a06a790b1962165192126c64c772f223826d0b27e11e659791ac4944954508e4fc9996628a9182a44d96f4744cca588910248c948772f22695d2fa484a88750d657cb19592724fd370af47c05724c594532061ed171170e28f94726648c959530d62cc9ba8604083ea525645689952cbe95d196244a0847a864f51727e4e52f22a0af50cad94f0ee4e456887176256558b7166494a988b9964544552f23e4dd2713525e1290af4dc8f13656cc58a31252cc2cd452de8e89112532c9597923e54d0f08746c0fe38a518b713f2ac978498a91a12c24e4489461dc658b198326c1f55b09ab1651d0353c2ac2249b1ac4f5410a31451f51f051a4a63a3a0de5681f4c48cb13631ca0a3a1e48f96a2bebc83faba1364c94341c31c4bd2923624a3d8b511b2cc2789290a41c4d483854a6649c8d04b96a31c5793724e4e45693354c18d5d0b550c4bd470cb20e49459a3a1cc1fc15ca91122641f9530be4bc2645992e16635825c7d23c1664b8575b42cc4b9220aa2448e88f0e63a8c70531364981ac2356d14cad42c15c4b8a88c7252216548fe1364991f27e2164784d89a1bc57a8215a2cc578c748c1b4514ad0ee47c9088915e1bcbb09b08f4744884d0ea11e8583595a2a64991f0b0a6e578548ad2ec26d230b546d030a90a098e4a49090f24e3e8910a624a208ad10325e57491ab20b31f50b454d7)
(br 142
(br 46
(k 8 23 0x3983996635c2cd3321a61c8f8af20621625629621e859534a49a887a6e49c408cb282a790313e10f60c4acb9849b0650529042ca90f6299962ca3e857a0615e5ba660cb2b658d512a663cb79352924dc43d9928a21cc0b724c4ce975292a5969266544a298326a49c489b9256504b55844ac5993f0a7a1a2dc9195e5585a84b9ae2cc8685ba9e2ac9591f1229785581b54109f2ac5bd23126c18c1a3e26a28aa79472461029b82a51f21aa089f27a438504a312a2a4c396b27a27c5107d0552ac4d8a08c61442693d1124881cca310a2d4638b913e1ca0e1962bc4cc670a30944a4a909f144279491291dc3e88720e20e13d1f16120e25d0309126655886a56d38a790709328a31c578955041c87534e1ed3901f52b52c8593f27a4c49980ee57a1aad84353332c4bc5904d9966283397f216b385796e1968f865a064e517)
(k 9 35 0x21e15128ccb14143417c3908716c314310a913428c891252ac4947712220e3e8958ab13e1bc859262bc2249ca2e14f22e2a8c72ea0a43593147c2ac519690721844c50d24a81814cab0ab45d330bb15642c5791f13f15624a6590e13f23d031254ac18d3312545c98b1a18945cac9254bc5ac8b8559494bc9b8c4a721ac989810ab6856518319515160ca09990d769c86893aa627aa590b13f48c53d471275842ad330504ab12e9293345c2ed3140c45d2b12b4a410d21e2ac850eea787d11a25c3d8d712a28cc08b527e27e8381b4518b54944f5072661ed0313e4985cc9313335c83a5e21e9b8a089f30645d1f0910d62061ccc5262156868a892a35c1988689728c28c6388f47c2f85aa1e11e2526b95222e979964085c9614cc9cb061fc989672b621c419993025bca996521e1ec9493710a0b917b584d392f2de54d730ae4dc9c87b0ee5985988789f1761ec85112a48878fa13e4684f9222548f8999961664b89282dac241cb7821d031f45ac9caa620632d0b091166d392b0f64dc54d0f10b4a4a318310e16c4944f07d58c4f92f2461229b95b1664ac3f9561565b88384b95940c4992b0932b2658b709330669cc096b24e4dc3b87b19625c5196620632c24c912acb505b92f5b43d89110e48c398ab24e47c40ccb12949427939256578658af2c649ccf97b12e43c3f8c52ce1f49986592260c3d8b1a5615e5a8959061569c89508f2dc4cd1f45c75))
(br 148
(k 9 26 0x42c18735d654cc50d170d743450c5505d9aea286b90e1462d88596a2ca3e8b294505d5044f9831414f4868b52e450c574d72621968693d29e0f63ea5e14542d1b1591ae8a827c8a95a0aa3291716a1f52511b28a45d1f0cb49c09e24ca9ab22ec5b8ab0aa1743094104397249447c8f18e43d4f1591bc4f89712a32c85087a5e15d1f425ea79729586b8ca0ba658878b1aa64d4ca94330253ce295e21a4d4928cb21c35c9b0b908aa284356524ac182315150411e498af26a2824cd6528a20c6587f45c43c9f0b51464348f8732ba08ca089f06128a47ca195e2a44a8851ec1045bca1a8a1f43689f11b07f50453d2b06f60c6950d29635c329452e424c5b42c2bc8688b9961ad2709595d146ac89310e1dc8688f10f2ccbc9410ba2549b8cb45445d5129e4f4929373024fc9191b292a083fa2a35c939590938fea985cd0d25e999691830494ad0f12722a4f887a3e282a284d86d1ec172b9a16669320772bc598454b326227c448572e42594311723c4ac98b3e22a22e494c087b2a6b190619a9b8598e626e1ec8d90e24a4bc9a93d312594aea9222a4948b96513e428b28a9a1ea785c8a788716a4988912a25c5d8a342c1268b83da1e4948599610f1325a8a30495243e8af19a4c43985717623c5c89790b4544f9ae132938a791747c75)
(br 154
(k 9 24 0x4f8568ee18e23c4495e20649831af229e6583906391234230a4a292a2933103266454ab14f28a5bcad92b1968b8668a185ba8a5790f47c2bc8a89991f30218cac8710ee6b8cb22e2885587d1662449986f1462368f91716e62817c1f4872be6b94f18a0e44bd17156b28a196321e4548183b89f21e454266558fe1968f83d0ab1843143e96e286454af0da15646c4b87f2ce50c8f8722da9e83d823d5d2344f85d224cd06114351465032ccd29e45c9b8b32ac910399962bc3682f10e27c24a8190f4dc488399462d441c668615142d47715d47c43c8590311e8d81850f2ccd710f19a11e818b307335c8a90b06b2a45a91b24c574cf90719622ea38872362448591531c9911715e29e8185b90311b64ca993728aa088b99a59c59cab21e9883287311f2063354f16e1370e62cc4392127250caf8ab2b6b584e54f40caf02ac891f4551030cd42d3306520642cc49072d42d65bc5a93221c2895f1262ac5d8b746c206a7a620fa53c4f83b0ae5f49c9612ee64c3994658c55a064cc5a86b90342c4cc5118945440d315741769b8af21646cbb8ab494196558a18ab242334af45c75)
(k 9 25 0x1071430b326e978d72664948506ba5e2cc5a93311e1e49f98129226c3692622a3d89799625e2cc6589b2661ec6b94f26e5782ccd729e54c4bd3313e26c8aa1e0ab1963142ad491122bc9ba5e6684953d1234cca893f2a651c499432c253c8a92740c22449a8a24a54c45c4399631c49d4f26e15283891a9228a6b854a064682e5030fe5b42d65c86518a2248509b9961e42d27e1724785c9221252e49f8972ba1cc548a324c1728199a1660ca428cb45422a5c8b5196574c718b4f42d45ca8a2ca40d1712b26645c4489116a4dc4b8a318e514478931962da16159564a793f166524c086b9252922cd2f24d5f24616c17624ca490721a494d716ac185190d1dc24ccd15908116a2ec5193f35c21d772723350308713d53d1f16520e4345952f5b41728f92519aa2811a54abe23c4a89712226c5a84690e28ccb0bb1522dc4f91f19521d27107083a469395b2562cc40ccd1265b4a790d28a558204c512523cbc9390b711e5e49092f0b62545a897176a18a199610a6390d17d334a291f45c45c4cd451465fca192f16621c48d371ae54c4bd0d2d65788a8bc91549c2e5171271665789311718a4cca48beaba668184cd40c8f86289324a4f4d705c8b39664ac999375646b88fa7e23c40ccd1ac1fc9b88b8c224e8a8caaa646c40ccd15924c62b020870da66a1a18141c48d655b413940d172c65bcb586296f2728695326e46c9f95153c4cca9a3e1f4b196d2f249c4d92b26e1ac9f8b32ea4946ba46196b091b2d65454504987f166604b90b753c1fcb515228c4b89f27e40c478cb15124a5744d82516a40c122598be27c4787f07d2a46293d35c2de5a8b95142e44990316c594a2a2e85932a0824846a1a2565598330259c668818a90cb2ac5a88715e6a46693d25e8b8b712f47d31)))))
(br 92
(br 142
(k 9 32 0xa729e35c5453f09e1f43784da2e27c9790f10640851a6e4ac10a40ae61a4584af09b14e5b8a88af2cc2f4204d71440104855443392f112514812f44f98a21ea4821c4d8b0a2e4dc418b3214338b508543c40cab0931c4288a928a1a46149429d9123e1171175c48f9992eaa593f24654c9b94729254413329c4d8ab18e35cce97a0bd545492b619aa282f53310e52420cd740c2f4b897d29631c2f52928e5253f0b897a9184fa5e2e248caf0a597a2c281a2e0a72f53749440c13681892a1e40885a8e6ec2f4818bb2465c5872a647ca30d75b45ccc992327e2cca99472b2524ba9511aec891e2b28682e2928d718a45d0316e084c882918e51414e8bac2206a3881b1243445d2f4e430a5d48197d10349c2f54524628aad8819469285450b4a435d2b26e28a59814952c9b8ab24e27c5a87116e28c59945372d098d17a92ac247c6282ea1a2954118933a5d442840a1e5445a87124410648d9f04962443c9b92f2a649c81ac20ea5b8819460a72948505e91638851d8d161314ba9390c25454110b1bc2e28191f0de524498ab14119c4896a0e218428a4a0c718a6349ea824b4b28d20914fc9794728a08b4b47d26e0a29c84bc7f0e22a44994517629ebd86692230896b2a29e5e9231451392f541048a9e504858de25a584978a311248c539451564dc47d41292314498912d413e5da4a0ea594448c51a5730cd10325a2942a5510fa308651ae27a545410872d45185183f1c453c388a313661c5a941126488184d751c5840fc872ca628ba33e4945e9030a8a069e85e92217a878cca8217a40c5186732aa28628a31742f42f56131c28c4996a0ea0c71f4bb18a1bc5a8a88ba9684288b16a1c4a08a0b128f8458b8a3e2965d9611515cc22449b0623e308c1aca0c213c9b8ea176428b709f31c4d88194e1ae558915d48141c4bca590325a624ac9752c22bcca8b528243d31)
(br 148
(k 9 36 0x17a0ad16e6c4be94553d4314e8b93319a28cac84089e94b0a591648c999630fe1e46b9931465bc4cca9204bd13321e6c48519a286595590811444f53f0409656046125a5250b0a1ab28a817a999ae219026354f0bd1dc9b97b27e144a486132a17a56a1624a6389297661410aa1ab22ca495150a7acabe8a199a0bb49466a8a574968af23ea88b38a885bacaa7973165564a38b2a2e3349f8595594545795d25ab08b294923e4b45790f27c2bc8ba4e27e4b45791f2e253cb092326e1c429d2754c524216a2ace5c4999532de0ca84c99ac09510ba6c45a8a32fa929451661326b89297ab18c29455acb08928d72a418ec0a7a294545652ba17a9391f5040e252cc491531c53cbb43415a57a620bd0a1a2a684b889ba4a4f5592045a8a321a2cc2f4710c22565648b8b710a4ccb293d2bc5959d1512666c4a999114b5c4de9a127a64c5851753c15942d6522e5748693d24a5d825687aba6445b92510a2165d8b094f322ac91721ab98455733343344955113e4fc519150cd2a5410bd29e968a0a920bd26486a4e0715c51f07d14e53c9e866ac245c868a08ba2dc8fa629785e853a1610f14e1663892f2ca5e859b1e2eca48510c217a6392b10b17ab0a9e49c21463a2a030926b194f21e66840a3e11f54d2d08114e50ca492b16647d451154c51b)
(br 94
(k 9 31 0x1021022a52f13228c2a440ab25944bc4c882a088a8f21521896d27218e22a3f949092a2a2cc512da59426857a0628c3a939604b4815d5645999d4554318b49463d7f1592b62cd6b0ae24a5045688b1326b863ac24e4b6aa20d2272a09515141fc4d89331a2cc22cc72d228c712662baa78a888d8264b311515e6ba5e28d410f253c969452064cc5048b24411e2444d95314129c3896127222cc093723e674166979ae5251527a4cca796d25a5152112125e24258c5ba9e28225e504529692c25152150c504a1ace242d284d93316e48c2f14f20629c8714524624c7714125e21d2b2722c209a53d411c4224389390894849e95a25e488b2a3e8b89793f1464e43885728222c8d9032424cc48c81a4a4b57106387f12224a388a8a561ae4098924297848a8e22e3494523e26c4bcb70a341c8d94f43c2664dca09532365ad711665ed8146ca314367c409910b328e52569151694a599d2a62929992b53c4cd8d0a31714f4b714f58446cbb8ad31e57c3c98127a48ca49375944f42d9222822829eb121412be928a0acabe8a7ada24a8a892a5a2964dca99152464b5070a728631c0e6af9462dc48ca0a9641d451412fa039a9ec0a7a4cc5c5a50935b48b8a1a5a2c68a945246908a09452564b491ade08ba9e5249599349496953296454b696328a878a1a7e09331ca78910b60ad1125aca79ae2947316e1fc29c6b9525bc8a8a34bd0b)
(br 160
(k 9 27 0x14e8398911e47c47c35d711165ec99921302528b328a06babe2d4459512950d0ac90a8a89b08aaca2b683956165544b993f2c2454989811332ac29e40ae25148d8c528c2364990e266c186389794a5b847c9797127a1ac998b516e18e3144d8872ce4f4a98512c62ac812da514669315d4515890d746cd8a4612129e68461116434a2a7263437aca21c5596d2625bcae98127e49c9093928a1dc348bb362624498cd45c45d2503088f976494b393148c538912d629e47c9297731e8d86ba8624c28d5f27226c5591719a818af29224e1d95944551f4bc50d7510d29e45d7314f2949f862ad651414a8b94f1154bc93a7229e8d8a2a4a2d6116214a187124e8fa0e2863146b11f2ca48c3f84935c185490b293d184a885953945cc6959166454931252ca524b589323650c31d0760431c8f89329e604a48af28a35c5151b12f4349114b32628c5b92b1435448393d18d256868b2a462b2998cd0d749433492a2a5149fa1612535c5296526649c8691f1220c247851a364e48391740c99)
(k 9 30 0x5cc4088392f06550b54452c52d2f26628c9110b2b442cb70c72952d0c552412697afe2a2d089794919a228a192f54c990628cd265031512bc40c48892902918918a50814b4939a10e253c1b43894f0b6a0e60ca7826442a5e60d9d2ea21c519ae0851c4bb063932568d741c3587d24e23c869150e22b45d94523e286818932041c4b712f31551052457a5e47c25aac87131c819326042648508118420e5295a0a54b49992f7142649796e206ba841d5d48d9114f46c9caca25625a48c0cd4b591246454128850722b43697d2455912f53c565a110b494389396245145d06394a314a198922a2ccb18b526649420eb28d70a51229993f0a553c4394910727e4cc564b9a5e5256b0ba20e308710c714a478a195a2b25b896a364950b10b132be897a1e146818af5842a2a78b52664b481841c35d2d0c54940b62a2a592297848afa29449523265590569252ba50cc0aa20f46285b14a40c919750c55244bcaf2c22a43c87514420e9797625e40c57052d2f2448195d28e6041e92315e224cd0309ae2eae22e23022943c84992221d59206334584bb15e8b88b8d72064b491a620a525e1028389894329649ca296333218ec08872d68b838a164ac62915594289251a468521)))))
(br 144
(k 0 0 0x0)
(br 76
(br 107
(br 133
(k 9 25 0x5e8cf0bd14e2a425c6b14333cc58a8a9e5644289f09114e6285e96a18e918949069781c4c713649867a062c25042494f2866692929c819350bd5043b8830e62143a95919e1812f4a90515242146102d2b4388a58d20fa498cd25a9285b44b90d29e214bb8934bca196611631425e538b299e43c4288b2da14e2887731a12e568a598e14e1c85389121e6284b9121c4bd097a8226a8196a0972f4428832522d4538c74b453c2f4912cc2b4cd46c0fe46cbd0d6224398a90c211e678750a9314a889f2b22b266a0e30219a1fcc708114e5e8294972d42365484d96a24c448850f62f46503291e24c73032aa64dcc084091b14e5e93518e5686283c95a11c5a83d17a188a888d26a2145287f112654c491b17a288a8a1a17a2d4638e20ad5445a83f98e1cc348cd4a425e28a8d92250c948930ca598638b314e2a25696d0d2654668910ca23c628c22a22448784289116631ca5063a1e9a8a78a214a449251353340e440ab21d40a24890d25a43ca29253142ca6389118a58c615841c44f435875126488a992e3145a89b816ab240863c9125226e879330fe2084891e0fe638611332c24d49494e16a048ac89498e4d46291b21e668b190f2a2204a9aea2b251d0d5c4294948bd1475145151b24a604478c714e1664285a98a4cc31ccd04798e3f87318f2ca2eaa892526a16ac08cd2a44ccb1a9226649503504cb)
(k 9 28 0x10d25a4944188f17a2a456856a1e2bc668c712633c0ea2f48d939594868868723888787519abe8c784a20e28833d5921a49453b1a15605e8690f31426686965286a08ae8bd22405e2a6b58831268397324a46ca09334f4266b18a08b520e2b56519a3084f50f0c6544544a518d5049294f2869b85650d2824e49f92527a1cca89660af4bc4dccb14646c838b509995a638b29072f453841c7117a448684b51d441c999434f419e2f561144185410cb20e1f4ac88328627c228510ee2f4b186123e29cc510f1075245e8cb12629c5190e10e24a9b853d3735223454c751262bcb58a719e3344f8a310e2c656837a0e2944192224a4cc3688d0bd58c8d89f146266568b51c42825a88a818b0883952644368a50b198a5a84895a0ea2285a90e2f4288a0a7a206504878bd68421e4898e18a448920cb25e489662f24b4ab4d42440e2478c741c26cb510618a4f88d89152431c8523e18a518494bf8912f45a95e2ac2bccd16691843c53c4bd7132ca508128c52d810c73068d83484094a5e92519e504266a090f3342047d16119a4bcad16516f4bcd68512a6504548ad19e3355113e3022ca145512c24d49e94925a2bc928cd0d227d5906595958466a4e08132d4524650d29))
(br 102
(k 9 29 0x2887d28624c4484894e286978492c25243a90313629216e31c3889719e2d89b06b24c1c4998390fe1d44495929e5144d94314e31ccb07340c8fa6a3225c5170538ad26645cbc9030fa4f43aa6a47c488389961a44695123c1449f0584730a71964895a45ca888d0fa47ca90584ad1220e444a6a21432d5120647ca509294316108d4549c92b25a38843c715b48f9594d40e28794a45ce894504796f18eb194f24e514469170d21048f85a26abe84913e57840c4894516e9a94923e545230cb12d50c6245850b25646cb386925e22aa193d25a30863a8a49c8b91f4a42862dd0b206524678931121d43497d0f66243092f15e0614a4254af05212f4a4a503f42c3597312e51ca290320eb091b2721c48ba1a05491eb088d87d11a5c49111633c4b87315126c2449f08f51c4bcb724645c93848a1a628a985483928e4acb393313631c9108a49c3e88aaa20c29484944bc912a28a88a84222aa39390695dd630cb15e5ccce96704251c9494a2f22bc8d09127c4a42a29499626c628b72364e50d0469968b84d5611044a5232ac055a2a5ad2926e50c8dabab19772da5650d2ce5e4a285d46121a252a1a2e25e2da8ba3e0c7455512720d22528b95227a5e4a88a524e3884352f08f286639222c65e5b911728a4dc8d93960410d22ac7ae660ca188526e5e44385b2a64cc93945302628b1915236515350b1a2a50caca46093454919852fa4f4ae97725647cb694f24e4cc97a920be28a5b86b1064dcb387d16331429c2d0c521a2449b8871a418e538ee53c2dca913e8585e4a18a286b23caf40d41)
(k 9 32 0x9198e2b440c8116a2cc0e4cb14358424465a1e4342cc16e65902504498bd0972441f5230cb20e46c5b9332466dc5bd2d2ba4f4391411968185109116e2c265b228584091225a2de658a70fe31c50d3f2be24c2888dace43c8f97f4a426650c359961242ac910b294332cbb97d1125bc349a127e4d4610a2505170c723e2f45b8cb4e410a63850d45145584cb2a623e438b326e167081a8aa0a2e9c8638cb0e6388a18cb43433ca916143c4f4b8a4a13731c968a32a62a459939266979150692821f4678931462cc999450f627ca99152b228286a5214128a245172f24e4449152f4505232bc1430c24088f20621d0b0e657c5585121a504ba93d18e4cc8f93721e5297f1435844dd070244a52066595951cbe9255142952325ea88c5026cbd0a2a9e1a49996f1566585396f2be1bc3f963156488730fa8b92d16654c4f85984898b24a53c4487f17a31429d290b192ea19962b2348a1a821f52f03a9228a8ac8bd21c0fe4bcbd48c03c9669789f156489291364949c8ad16e18549065922a885e92313654c48cc5106838ac8b2a5e4a4548ad2722dcc095124a2f24bd4126e1968a9232bc8f8494658f61a44689f27222ea091f0e24349b9532a241c8da0619650c4d8b52665145295b29e4ac20ca18a588306a11c114c52de1ac299964b4818458b624639853d032ad171294dc2d448cbd292584a88cb25a8384bccb26e46c8393910e1a4a49031363150d33d27)))
(br 142
(k 9 35 0x1511c4a38a89029484929212910256d0f10f544a3840a2e5645c4a51372f451d35292b08cb9491262cda51294f428eb085b843c812f4584714cc43d8124e19e21eb49792569f82e88d2bc9a840a7a2e219e878511966c45a8b315e9b9494941172f52512d26ab085b96a24aad91f16624c95b16038aa2205290810e2929bd0a212433432c408a6294b898b29221c5d8a593314e194498bb24e4ac9695eb08c210e26656c4fa1e35c8f8c51764ac5b9462520814cc439372925c45d93524eb0afa15124a9493324e2bc4cd6123ea08a8917133495752460cf4cc9faa65bc2d45c5330a21fcab0ab08f4cca089994f27e33c23d1708163492840858492af2998c52ac22d8b1615a44cca99271064fc8b8971c4cb1761025a8658a510e48ca323e5bd030a3ac208f32c314b317a5b54b04989752c9fa2e29ca791f2de24a9b92b24616ea9899aea2c255a5e18a1332a6358730a22c2c7963045c8527a4098a2342ac5910f4dc8f8b08ab2cc9799628c18c710379965045a88b2ce47c4d87d2de2bc9b90f2f4438858b522e1a44d87d11a5d4958ab33c910a7853c7131e4dcad963634b29792b2294968c5585710de714d893f26a40c349412ea234538ab17f25a8b899a566588bade54c5da6219649c928a729656c918b725e1172c222e529960d24d8a713e4bc08a2889b33c668b731e58c91a665bc8f8b326e9c81bc1448f28c504b498a04510e4096a4dc196558c203298a558871fc0c665a1e0a73142acb50fa2349108f90254c2096e2965848189ba7e43cb79b12a611228c8533a10a1f4911614b49c97a08f2ec9b843c9b1ae112b08930fe54c5b8a08fa5e84789116a35d1f0b732c288731c42ac8789133423c294ab2161a4245370b54b4504bd1610922445a92721e5447133d07)
(k 9 36 0x1ae0879ae94846d2922a9897d2c254415a4088f23654ca390322e1048a90f28e9894b292684b59612a26a4bb9632b22d446b3a5d49c8855941264088311e859961965584a5312ccb682891715e488578fa26a4384699a02bd3132c5188314e2cc4391b21627cb09514a4b70d70d25d840a4e31435c4d4214539530e25844792249485a2a1f44d8872464cc8188a95e4f432c3f9313142c265a2e1ae5a86c51519a47c8b96526658442a520cd10e4e59f1532348d90b1172ca42c8f96f634b08851174ccb70cb0cb35c9c9b131a4d45ba0e1025d84689a8730e25d87d16a1745b8b318a42c9489b28d410948c984895e225170e22cc859961668d87f1461290b0a523889b28e5649e97528654ca090b16145ccb0f62cc0e26ba5a24c18d1f1032ac3f88713e5a88b90a1f40b540cd72ec0cf2824a49c92b2662bd172361f4a996310e48c5991f146988852162ecb70cb2669384d46589312d2acb526e23c5ba0e11643c9e85baea1568b99d10b4b49c907334a508f2b226c25a50438a6a24c558a52442458d24a29c4084d89148c1566ba5e26a2362450b2da3149e95914a2dc55a6626e4bc5592716542c5b8812b25a8204cb16e8b893855a2e5788d9272669489395913506f24e54c8fa82488b715a4e435cb8a4a16e578a7454181494389610a5b7a9496511a4e44ccad133564d71595b4245175a4518244b88b99162d44dd3311b54cd70409aed088da0e51c8ba1e038941654b296108b16a489812525b41f52515326eac8a9a4621632caca062acd7272116528a316e09145527544bd))))))
(br 144
(br 96
(br 139
(k 7 21 0x18a1269a88323642c938b915b26cb1ae65a45d873047ac62ecb724e0e685865b0e0a132d7d4742e54109ea4e998469452362e4a0aaa29a9185e945276204a0883172a184e4ab1432b6b097928a46cb114314531c3985594511e2b29393113b2629c94f0cb5844e56926c49cb908f42c8da4a046a626394547c26ca18af28a49c919332c656529)
(br 90
(k 8 19 0x4dc8693f2a648c9585ba5e32c4bcaf282162a18bd0b72045251f09b08685826cc741c5588e865943204568408ea11235c4096223a5084d94314215ca98ab26e5e83490d2cc4ac86926216434448ab11d26c910b312950c4495e1262849a8bd09a5550709d937474a09351122ac57d0709a282bc89a95e554591451534dc4ec8156446c34a624b89490d102102859071565c8246838831664cca6a3a3125e858a1a2049d826d490654bcb094d26a514a08bd27a94894a3e56527)
(br 146
(k 7 30 0x9d8c52e44387d10a2dc598a115625c4d93915e53ca29511712f258947256292a689da4e1d42e455ab22b22150f13715949c5996927247c478d729e584a69450f25e89ca6624e83893a6a21e8d8a088d8d22340f26b87d51435c5914522449d352e62e50b)
(br 154
(k 5 17 0x26e5848e92e3e8a3ad6544dc95754c9184b936839432162822b53d0c74c40fa83a362bc8a933)
(k 9 31 0xd723e6a5370d74346589d936284a48af08d2bc7d16e2844895b23e4ac2145092b2e46913b5dc58ca1aaa15e55cbc8771a935c959621728d93d18341c2529d92f1969389da9a24e20458a161632049dad20d249d3914d11a5a48d90b1ae5449e8b95b414949c4a53b12f2c44ec4d9275b45b493a1612249c8d06d2da55c578fa8693d4cc49c9493b12e284468b108691a9ca8a157216454a1891a6ea08af2764a55906910d24c306839271f459939037b262cd33021a3e9391fd7f1494fc4492f32c4e42ad2b2daab8434a88faad899a7a0a491a4e54128427c4cc2d2569d84ad332bc35d1513d13d41c5793b48c13632c284c5272a091b34a28293a6e8e85992b1d414948c41d1d13750c4dd3b16642c41d2b26647c41d1b50426e47c838872a222a41c3994d26c1f4b310b46d411266b8299120e43c97a193474afa6243c2ae9590f04d8d29e8aba6e2369888110b32c23d1f14316e54424a5e2844dc9584ad2f2be5152928215ea188ea36102628a092b30643cafa1610d474511f410a54c398bb2e68e92f23e50431444a9a5b42dc4d9620faa18a6a7a2868da7621e2168d9292be4dc8f92f286216a68ab1623a80fa4485d8928e89b0892bc43d5304f1a41bc732aa57ca39410b15e4a192f10d42c4291a11a26ca0887a5606943c7d12b2be4ed1b2aa50cbc8b490f2ae5544ed43143654a69730ea46d2913b4f45348e9960de2345da3ec986594d2869386295108d0f22250b0ea11c54d9308910b504348b08ea2369b8fa172af94303b922588a0a4e4f4aaa0e065b0649cca8ad13635c5ca0e2c4498af11d5c4ab92b14142caf9312864ec94887a9aac89785ca522848e858a365643a93d4e414c8589cae65e4b08afa522d23e9511935544352717352447d432562a29893727a565331591075b44ad0b2be2a657c238bb2763788ea8250c9e88daaa5349983e8e6286938af10f47c35d392f54f)))))
(br 92
(br 94
(k 9 30 0x23e13624d1728e5145394914f142a0849a5e4ec218b12da0a7504b745c5348aa3e16ca28d750c29d2712f15b18a4f54116218c4bcd714131c4894958c4bd0f2e227a4bd2913b2ae4e49483995a9b86b93d54c45c2c54346c11e8a9271364f48d89129e5988fa6628622ea0a4621e314939390b745c99a3a0bea2abb8a72a65048e91b29e958568bea4a584b888aab254caa93d25a5343154f2da2e68e83ea3623e26c8796d2ee4748d91626e918a7a8a4cca30a714316e2823f8a10e624a4793329211e5681fd810e223ccd9471622843b8b6a782cd4f22e8785398e2aa9f8bca3a23a286a7a561ae0e663a8a27a43c92b2628627aa796d2c65142b59314231d5f12209b50c4799325629e879451454b4a31634542dd27092a2a49d2f07d5bc4ac93a4685818a5192f0c223a9c89b30249ca18b9a16a78459265f4918498c528657c588af9364dc5588e8ab64c24c6f24e0c249ca395729256ccf8a51465fc1847f286918628b123e284af9434e45352f0d725e8aa821160be5188f26e57c3f91f13618c53c9e8a350cc982151d1468a867d590ce24ca19414e49394e11626ca28429464e46b92749507)
(br 107
(k 8 22 0x1629783891f24a869432821f4968a110e6292328c28c8512f09f0c623d432465c4a695323a2848111f1fc8788f88f21e21a9796d0de1fc919712528d8a18d22725288795a11e2c457c9e94a4944f8529252b4495430874ac11e8d9251d4494a113d4750b10d49c50423e409462745a83f0d227222caf8918fa2d44bc49a9a49c8f94a151294a989123e274a48a11261a43090b21c2d449c7d27c4746f05098a5249696d2be27c4787514a558ad0ab0de58885858d2f13e589832361fc558c549507)
(k 9 34 0x24e4ec2bc9da86282918a1a5220e56856a2e25e41c8a92323c56cb98ab2a648c9694d1161bc4f93d2921ac599152762bc9893727229c8ba3a1462e61dc5692d2be2be08e41a0e48c9f847a2e18cb10a327c0e4a710e4f459855ca4a9e57c4386922e48c9f96113e4b4599454a421c5889d12629d2b06913e2b4a507749c21c49c7713e29c31a3a85894857d450508a096263d7128e5245cdb328a24a348ad03341c5c47508e14623c5688520c52849a52a78a0a5a2e697a1647c9da362922a6b981071d49cac25085190a53820d5722c22c40a5a10723ca193f0ba1c45192f0b64ac9894908e9162442d92d3028692707f2dcb1083a5a3e89685b92f1461f51d2b2998839592d41275650b4941764792509a2151711713128d1f05196a45ca1a4616e077326aba3a1f44e8a113e4dcaba469690a57ca185d2c65b45a94513e1b44889d0fa19d0711d1c42154909687116e4596247c53cc9a5e07d214a30611172149b842a3e2cc519070a11cca4a4a2ae0ee85aea1462ec8e88a08125e4dd2523aac88ea7211f41d275041cc9c9271764dc4ac8514345c4385189b92b53d1d27e0b12dd1f0a327d3b0a491d28249c7712533a5649ca762741884d13b15947485454c513b08512d41d1d25e48c8b8b543c13b4944ed4525a20e2e9552043a8712c25249c8a0a7a13b1d50d1292669589788511e174b890d15e62c9ca3e2b441d1b21e08a8934954123e8b96d12f050d3d23ea092d2b64ec3a95945c5197734a5b4a88ada0e15c5695321ea7822e428b523ea089f2922bcb690f2b24ec9c90d534988a690d28216e8b92f26e176a888d8ee21a85887a562d45448b94e17313aa08930e255c5a88b13646c0c6a0a168381cd1720e20eac90b14e5694a20e29227d4128e4c45a89b26645c5793b13320e4b49594f22e4c49796e08341ca71571762d48b8911264ec53a3620e9c846d0725e21d37474c7)))
(br 80
(br 131
(k 9 23 0x2ec43a4e2826789c98e14a568c50ea29e294b10cf48c15a9386f0fa4888592715a5285307225c9b87d0c71248d8350e228d352f449c60493a6a14a314911272c65e87110ab5856523126a389a9395c4b48625415245244496a07d32c54485052a821f43496e22c3c86387929c4b8b594f2821a4bb05590a49cb083514a4885287d1d4124a989c9462449389ca4624cbd0bb2c414eac8811162c4288890926285e8b10de24c959230c490d524b48b118a25d4115b4e49b0a50792f4348511622ec2947d1c40e23c90d112524639752d51d0cb14e23a638bb0e22b45b85304493929c568b70d23083d87d0e23a88e8de14a5a8cf0b53142149ca822742ecb14bc2c641a4a26a05a1848f32a92943146204b49591ec1a46f0e22443e88518e1561f4a50a522c2ec8595a24a6584585d91e49450d632565cc5591b1264f45050b125524bd0a9a162b45189d26a5a8ba97310a2f4b09690ea4f4398930e224e3c9510b229e9c89c98a1762f4b11462925aa3a06a14a478850e21e456a46047a6a2ac5d8731622d48e8558b532c3a8a553cb18831261563e8a311d2143d923224d7)
(k 9 23 0x3913a11a1e44e892116348b126625e14e0de588a52dc45a722d42dc4d94326249c5898a27227297ad216223c458b523a5d85791227251c3e92f2e216e5297d2be50c58a3609d9961ec42a825443c8752625c44488f4942dc26cb10aa634a88c524a32c409271c49b24a2bcb994313532cbe842897504565450a0ab29385898a1365e8929314f450c494cb126214529122e6179504b0a861814ed3512721cb793d14a9c81969894a8d862893057ae62dd3d15b58ca295925e60d1d09e99646ca092f2869985054317d26a2b4af0834c499a3e8b82566796254ca493316a29c24c9ba3a51c8f85aa361f4276579962ec0fa8ea5e23a488438a2204a309a93d50d2313113514a3c82f22c4628b353d1b11655d1d24624a978b512f1ae4dc294a893732c8684691622e92ab214f23a658b521a4ac979252e2448bc8b70bd124928c211a2f446cb1246a488b92508d2bc8543c51410a65917474aa82491223c34858ad246c9a9790c49122153d034a7a092658a0a1a2c5491274bc2dd431272b41e47109d26a58458a4a07d2824b4b09252f4d683914a1d44f453c894d42c87901a97ab8846d614745e485067a565b49698b136554b794f2a62cc4491d2c21e4a48ad14aac85d91b1061643f96913e26c46ccf047976298c514e224998b52c44d47135d0b))
(k 9 30 0x12233ca08712624cd1d22e2ec45cad11d4a49288b88e94e2ac3f93915a2364589d26626c136919432a64ac5992f21e4542ed172d64cccf03b99e3145b117495570504910cf46d1d16629c4e9152864e4569251764cd490969413149c8a50e62626792528c176838a32864c4308a711b3149289b2d40b62623b8290b222494951434a18710c24543484da2e2ec5aa7613f20c21e4d894a5a1641f88795a1944ed250be5fcc296113b0b69590733c538b318a5b820e4d92933c8e93316a0fc528a722e3142da4e16a4ec9391721e454a48a4a628f845d312664944787724621a9b91d2560de4541492325a5185ba1e2d45395e15e1ec514ad27628c5992611220e4786116a4eca189c9251432b4858558c526a8388f26c454af16615e8f892a2e2568d97a10b43421a96862a5e4e44da1aa494727e4dca193326a48c9891e28c42c9287b122298a4a2a062a4a86a762164989995e1334351f10b13928d1d1332cc1454948f2f42169791b43c0c528d0d2165a81eccf0e617a5585a976584534890bb16ab985da9e0cf55c710cf176968b195717a2ad2513e2562b25e50b24c2d49c8aca82494c513518a244a9a3e1764d4a341c07142c42c930bb2cd250790de204b697a29448885915154519332b44544b8911662d45789324e4d45588925242c2248f29cd7))))
(br 96
(br 134
(br 148
(br 88
(k 9 24 0x8b8a194f0ee1fc2bd270e64ac8f8d2112a887f256ab9492a65349994b13e4bc22a4daf629e8783489729a5fc9792529e54d37057936a884d8e607f26d274c40af50c652a64783b87107924c4c96609f1a4998af11e15e1b4a98fe4ac1b44109b1cc4a8499660d29395123e1681ec3c89326c9b84d857a9e15e34af627c8f95311e20c598938fe8e8266a88b31c44089f12e28c0a4af8972722247f0491b40491c5511120ce9396a16f2bcca96b1124d89992726e0049796b29a61c2798925654c9c91f1e42722d49b1a46141b55149449c9935c15e4d8830da05e4c9531461cc3f88116616c4a91f2dc1571322549335c93a161261fc8b92f2a65ec24c8f08f47c9584c94950c26d2714905210447aa226632a174990de16c8904da869b80e8bd943494b31432ae54c9387711e2cd8914907726444a2a08f1ae4dca595312e4ac790fe064248652a213606abd9511dc9388316e2bca0a620f214c4c88942ccd)
(k 9 29 0x136224934cc388bb0449363e89c92e1e40fa59a161ec8b84296e13693826caf10e2dc248bb0f64a82725c90b53c4b9461274dc9f0172a696f2964e46594f2766d44b86d12aa8b52584518b70a895e1ec2549b10625c4f93723e6d4519851c418449292a085055114d4cc95a8243c9b8670a095e3e895b124d89bb5229aca88923e4bc24c2bc3343e9615049b11214f2bc418cb1fca689750c10e1fc115435944b88362c4bd2714f24ea9824e4da8647c9f1430fe5186687f13e20c3c89523e3d84da1608a2143e8972cc19495897a9e2ccb72643b88a3f9951722243c887106194338329664c85725e15e4784c92e1324a8958f61441549f0a7966858938e20fe174268790ca1448a99527615c318550e2518bb3026b8266a892a06b2bcb726e4bc8ba623aa5a83347f07f2e455c1bc2e55f22e3f87d0a79432e42f91e5bc2490f1964ec9b042a6e4f87b12e13e5d89504da765b89285b9328f842cb90ee49cd713319626c9795728623c4384797643c8a89707d22a6b94609e25c47d272162645584b94624e5b9432d48105ca861cc639470d714c0825c8a795e2d435932172988256a7a16438650f620423c408cf9322d4b71532664acab05992b2dc5a87f2728e82993e28631c858ab22418c47c9596e35c44a7610650c659653524e5270a489f49cb98b323e21c47883256196a58ee27642c4f93305057d6d4aa99333a42c3e8412ca25c4493b50c4ccd716549c604998f613355c5a87d2ca8e85787b10a24ccb06d20457c939392ac29ea18a1aae958ab8a7a5649c998af4c426258c95aae87841857a8610c3986722e264b70bda1e4dc399972c61fc9984c87b50c4dc9f0af4ac1acb711d10a4544b95d0fe57d0b09f35d2526c69))
(br 160
(br 76
(k 8 25 0x50c1fc57c45c9b18426c6b06119aa18b365c594b712511e334b112b24a25ca59392da21c4192f14510614c51428a6666953166628819460de18a479252be6b8499435440c25c8ab91b0b35746588f14f40c372a285814ccd20e58485a2a13624a3345f1252a2378379ae5fc9b87d12b24a8582f89b2160faa18cd16e2729b97216e358495172721f48195e14345d3314f22e3f8658fe524818470be42c358b718e24ca19722cc5888d10b0b9314d70b711a578578da1f42bc6514541d2f14312526ca890b0fe8a8314b906d3344d9372662bc2bc8d2a2454488650fa478c611f2dc47c7f12628c4bcb313e23c9282065aa16234998b313e25e8f8658928ee5187f1261223155135c28a9594f2964e49993620e8a89d91526e46c9288f2da2346b8fa07f2ac4cc9b12f12a1ac9f12e35c26cb106b2dc1148f3356b)
(k 9 31 0x2a84d1425bc5989f0ce2143998a2bcd6857af22f26b89da2a50c18a8e87f157214329431364bc99a922f23146d11518a388d222a31491046a3a288b694522a544148b6b22584a18512921944511d276454c68921ae26c5786f36a544c096522a4a8628b223a11d4cc8d88d0cab684d8da604585450390d2ab8a32860b2a490b15612a1349108d1244ed7924a2be8b846c34a7226d892c454415e26c692161542bcd71331c45d8632345188e92a144b084a8b213635c2c84daf2588468920de488ba24a46c8e85912523a46ca78ab1265888e98d28499a6207b23a25cae96d08a514d487223c0c82910e27c248379222ac308a110a42ccd0a1037aca1942a90b19a18a999791ae4946908a6342ec95069164a8ad208e8c224a859032862dc488a30522ecd895d09a5a49995731a165492562768a9172a23e82acc520423d5b26e19caf82ea0e2441fc858a629aa18818be4086f18a1369d9490c51632761024954f1064d97f2de4292f0ab9025b84883d1c44ac488a235c638bb23e09326c6b87729a50c20cc513b4549c92f2ca5248f8276408de8393e2661a4288b711e5bc4f9661361a44896d2bc0fe2e86f28c314a10859264bc8b95f2862ac2ac8f1421dc3f8fa5c8129ad362664ae96931a15f172524a18d25e42c8ab16628c4b98a544aa8950af0d2494ae962134b5))
(k 9 27 0x1ae498818bd9362965b9330b727635cc09372965c437a362aeb6826d6f26645c8d96a18133225c4a88d22e628c21375c49d94f0c224c3e94736a5d5250b9276a883385aa4a55cb1474a189288791b20652d1d24e29e5bd2f0722049995122ea681755125e4dcaf9272862c8248790ee53c650a797245c9d8b9a9a9596107912513b45ca98af2c453d6116a454938590fa2e4b4af21814ec5742eca28af534c0a3e4c44cd1b0d23348a9250cd50c2069293326c24a4cd7108a5454713b49c2bc57d4d10632c628a194b29a32c9b24e284bea2e22e5c8cd8c496d2c2544a2a9e24a55820cc545c2345110720654ca595b1ae2cc9b87b174534d68af29e0c6be88f0589ae2bc5189f1562ae2c48f01a0d222862972276b08515b426c79093342225b30c51ec5b98522e99818d3329a45c3fa4e8ea3a8fae625c9897d3666244996315740c545072364ac18d1728a256264a29552d2114a5937262b6862aba22ebc88e8fe29ea988ba8e24a166a787f1765e4b724e57c8a90e9c90b)))
(br 138
(br 135
(k 7 31 0x2c4b392330a5ac978919ae2dc56435d4b42c8b9554a4c486bafa2040cd48d255c4468bd1312a25ac4c9594fcb282ccb397232caa94b3122b25793113f35cc38c711a2f52b26a5dca995b1314dcb68989374ec56d1d12b4f48f907)
(br 160
(br 131
(k 7 17 0x6391b15654c4089f27a47c9f83e86f2fe2363f89aa7e27c1f452c8710227d1f11f2e51d24a23a4e56319926458d37062a3e4749295515f26c28cd72b224abe8c49534fd3b09d972264478ab26a1a45897117a4dd2f04a8de4748f8564c50e22ac97a7626c9b9220b91564893d2962dc5d8bd11f50d27)
(k 9 32 0x65856c4fa3a545372964fc27d0330a60435d0b246252a189ba762ae8b87f2721521528ea3e1724c89898e1aeac85988d0e64fc8d91723e35c9b85ca76928276b9a6245cc290b24647c910af49c58c614a4a764bc335390b26a428cc50d7276614599625644ecac9992f221ca4a6214627c558852e447d1706684795e254438d7102614be8a35cc1a53b19694894840a5eb08548b92642bc478cd2dc162ac892ae628c4894942c42c918692764a44c93749c9a8ca17212a9d89d95e0b9315310b92366b8af89213b2e4c714609f2e4488e226235c7f22e2a2948ac9315843145c96117a2345795925245d1d19711b4c48b87113256535161262938ee1572623f8b116e2bd291561729c97d18e2f4659ab0e652c9f9032762aeb7a2e28c50cbf92919f2bd230cba466b891a9215659851850c6294611a4fa76276638988be2d6ad9610a35fc58c8f27e4e455c5bc2792515e9d8b92fe4e466a469b8264a4a6e584911170a1a629b8992d64e53514b2c22f69b9234742b25c83fa52124b290317a32cb793f26a2448e8a342c1431bd3710e4952726c1022de47cb9194c888d92f24e45c3f98f13b2bc478549962cc564d70cb5fd7d0d70852e599151152b88659371ae664b89a919a2cc9891f7142b249cb88711943d1711341bce59170856a51d040b321323157957c21c23cd724e1841fc9385526e4d8911322ccbd0af13623cb09570992cc49d2f09a47c184d719a23e2ac8d8b33321aeb09711968e85e94609f2e48d89931c5848d87a23e98b120e60c24089924e1545e98109ba4e4885b14631c5d0938d24742f4249222143146519a2e49192552424445ca92f20aaac93107a3353501254916627cc08bb11e6651d2553d))
(k 9 35 0x9924a2c48d9551ae42c939531962fa4ec9924642d8118b614565533226542e5652ea5b4aa892ac246c9b8b295515f15e4dc838892acb7953236588668b0a6254c8d9075c446cd755c09b2c5171242a4abb1a2362868b8872a652c9baf62ae5649a97b2fa49c92854a6e2ae4c953234054996abae652c8fa3a1174ecbd17310246c9d9532aa50c9bb621394945acb923a51827a2869590709f234358ad262aca72474859352da35c4098e1a92c4acaba2ca574aa95f0421d4dc8a5ab23e83c9352444c4b689a99a35c5c9272161f440af212b2c4929b12f651cbc89da462448588123a2f55104c8cd3120fa559372a69d89117249c8595923aa485c84c4af89716e21c7f18e52c23caf0ee16c5e8a19968b9871575ac918aea921574acb195f2f25cca19234ec1329d89b2c618d3702c49b4dd7b08f0b126c659461312e4b5966286196959612765e4a49373341a43d9792be564b085eaaa524c785723642cd703198150c668af94355c4c5511431fc4bcb703f8d24d8ab85c8d21964d87512335c42b3612f31e5c897a764c82bd4314332a6b844aa22dc2cd7b2aa2564ec8da9211249828c9b2b42257d2c40d7286acaae1fc5252b25e32cbd8a326e858ac9a90e621c3e90b0772b23f92f16e5ec6397a92895a3a49d29)))
(br 146
(br 148
(br 157
(k 0 0 0x0)
(br 133
(k 9 33 0x16706516a2245698305c9262245a8ad12eb995953caf92f2461ac959332d23349a95d1025e4654a4a864dc0fe23a5b87b26e20caf92f07b1265986f21426cb506922410a5486d2ecae85648f2b424ccd18e0b51263489b9664f8a355c13e2cc9314623ca084f8810da5cc5192b2e54506696631c4792f14650c5a9962cc32a9e50c999692a2574dd9a932e6146396126e32c208b52561ac448349365144b8cd26a28c7d09f29e2d45d85b11213e8e99f2c6574408c716e4dc4b8a31963a81d41b4b92cca895d2c65145b84996a1f4408c726e4ac5185a99628826c598931734ac1cc811573345a46b2e45245189f0d626c8726e4d45242314d5146593219a5885b85891e31cc58bb0a932c1ac1a51b2cc5197a0ca2f41945a86d0bd104388d206e3e85e96635e2684c8de16a58c7b09b15c1a44b902136638408b61524985e97609b03a126658bb06e3498712e5685e85e96a15c3688115a2ec2649311ea285245e93625d1d09916a3a82b49316a25c2d9411632864bc4988e8b56a406d45082584bd09316a3886f2c42b4264b314415a498c72e40ad1a55716a2ba408992a225ca293727cd7)
(k 8 26 0x309ae27c5c8cd26e4ac3a83fa3e1524c4cb15926e578658ae2f4a785987b0b31ae4786f2d622452c9f1232bc518971490d72bd3314946c9b8df86f4ac1044cd4f18b25cbd0499ae8f824932588cd951046336a585e8b12a2048572fa6554506692b2c45787517a21c3e8b92dc33452d5116e2a29594514b57d2f01dccb17a998870af58c35854a3e2666b8a598e27c26c8307d25c23ca89661263a835ca91fc26c8f96e16e25d1b1468e855ccd23e20c52c971363896952c669a927e58458a8228697858d4b2ba6749f88365c39838a6a25eb5a9e15a3d8a795723ea28548af19a5344b93f4c453c66a3623e136a0a4611e3b85887d25e958a193123e31d9b0a5a9e0744292f2f40835ec49a9e8e8b994325e29a958732362f43a93532d17)))
(br 160
(br 129
(k 8 24 0xc25c8349274f432cab14f2f49a826d612c483865a5e1562e53f04d8cc93d53caa97932e8b89a90b0daa58d714610b2e52320e4e49f91e2765645597322eaf893a3e15f2048fa861624684c4ac90b27aab8d7a9e59caf8632d22ec838bd9272beb18af2aa4fca191f2729b84c48f91723aab86b96142c9c85b28649c5a9491344dc5245e8b510e2ac4c85c8cd2a416c9753caa97927257c8f93520e1dc93a361428e92f27e47c5089f1631acda9721642a87111d35c10a409524e49a8ac94f234bb8b115e5341f4bd12e49d51)
(k 9 28 0x48c30abc85193e23c58b2e32ebf96918f14b475591734bc2d29f9964e4146ab92f11a5445894b2a4474930b1524a78bd0c9a7e4e4469b530253c4ed452c65445854b30651d5f13709590ebe9614d44d51b16349c15266810a4792f106ab82288f28426d3b27e18a9c8a1a365c8a793b27ab08acabe142a284d9452721fd2b09b2ae4ac9d8bb2723b8a18c72c2514cb0349729889d8cb49c5e428a30893264af11b1322d4be8af4d412626c5ed635f48d8cb0a15a426c4993b2044d4730c52349c89fa4e8e89e8adaf250c8d9272f423c958a2ab63149193b28658a2e0a92d25654f11b0a10d7214b91464c8314509371a42e48515745ca6a3a0d23292b11d2e24bc5189f29a49ca495f4f448cb48a313250c3996325e57ca59272f441ca18d72045244c96223c990be1ccb486f2c625c519350fe1724084d11a2c4af8bd1ae1729393627a136408991ae28c3987d0da2f44692b09a2c49304297228ce48970b610a6b8bb09a2ae509350d72f42f527162b0811e6b9832be50cb9a3664ccb15914209932a5c93511acc92717a2c5510ac8c50c21f49911a2928e8cb2be4dc50d1b1492f45198e17217a604918a59365cc1c8c50b349c2d9321424f8bb05097249c690bd4bc2cccb514514204b90ca4ac4b9512c213e4c8b706d0fe0dc2693626e6585c9521669385b8a946c584b13350b08316628c8e8cc95b48cb58b894b54441d3b0c750c9f9351434e48d94924e4dd1f))
(k 8 23 0x4fd354743151b18e236b189dabe334a288e97217a13b584569594d412665ace2c4bf93d45c1728e8aba2e2bd730a32364d51f1662e29b89aa560c51624c93526e17a8e91b13523c6691f28a4fc57a4620e515272662761528d8af9723061725586d0ab21cb08af2b647d1d2662ae9b92740c60c3d8bd10355ca592b15e49c99866a6e47d511171455646b9352a227c9ba861521261a51724e26e8e94915615222ebc86924e8d88e94221e4dc9392328657854a7618a3069a92f2be29e8b9432664ec6ed795a45348eaa20c54748b95f2a25345894324e35c750cca1e50c9d93526e54491ab229a45ca591d2364bc9da3e2869c81c88b9710ea564c52a25c82acb129a47c534871374eca187524e26a5793f13b53c46ccba3a2b232c58857a6e49ca1a5e0ca65c23d1b2868b8564daa9e4bc9f8af13e47c1b55107735c8d97229646cad8bda765cc9f8bd94d45c9b9272aab0a069890b)))
(br 160
(k 9 26 0x4a429a9984194b53d7b28a2628d84cca94d42c499a562344a45e8a7a7a136ab9352dc4f5270a127632ca298a4fc4dd2959c1c95705ea525984d96254421cc50409962c8479330fe27cd70cb16c584599265b4c88959422ae5b46914525632cb19510fe53c8b94b136b989f8348814dc8b9512e411e4cc9322e28c49c8b996252b884d97a1264f83494229e17293a9207f184508bd2964cc28cc513e0c25345c8a12c227cb89ae54a7a17a17a5098f12228cd787b16e0a64988116a31423d1708f0de31c4b8a905e2d49193308f60ca6a6e8da160628d224c5c9cb1626e50b26222e27aa7aaeac82dd4d2668f88b82eac254cb49b50a96243b88b9724d45c453c5d9520e4518b513327c2e55905849b0ba548bb0ee27cac86d1222545a8921641525e95e31e65a7a4fc614a893516d534938cb0ee8f8a9853cb92a627c8f93512e2bcb88734f49396d32234821d1f27e49cbe93b2c2a480b96bd172765ac65a9e16ca996113e2de534c194b24654c9d96d26665d312ac0de548a30f62448b89326a2ac12a5497b2da2d53113d2e43b87d46d031bb10e18ab091f27e164c29a90a316a4fc18a9b91b13e4fca92b2858858a58c22d4b70c525648c8f9356d442d7532202d524c68bd2b2b683f8b549c46c9f98124e52c2a49a96155c489590c52045a82c98e5d5890c55143144fccba7624c8191f11f52424cb514949cb69723222d4acaa231a2b26288d0d25443905495723e2545088d14662ad20b71a428c9d9520c235c498bb16aa795106f1fc2a4c50872a6558548850c21fc558a111e51cb92b206f2f48d94b18a35e308378e60a92f4812b22e41bcd75bc1fc5aafe12654c5c90324e18a9d8a312a0de5485d0be1fc1ae9d93e292bf95914c21c9d8b517a31d1f4f417a23c289ae47c629590a91462ec5b8c62acb141c27e838a92b65b49d96124e54c6248f88f2d62ce918de146a8883a060fe8d9372664a539)
(br 148
(k 8 24 0x54d5714f10e65854a662de3d8b109f24c2d4bd1575145cd170b546d0b04b96a45c579871ae54c9c94725e3faa64cc5986b12e27cc09892922bca392f2761fc9c91b16ab0817a4792f2ae25c5aa6e28c418a785ea664d84b93d0fa6589993d16a6b89e87d2cc136478af45d0f2a229e1714ec276a896a4dc1d4b30f65349796326646c46d1743c4cc8b9511fca9a6210b4f48b87b2dc24c16e999872de2c2292ab8cb07d2cd4f42c45d730a4a162ccb50b72bc2bd4b0b74bc2dd1b4ac2e68b93b2a22f6a98a32722a23f93747c29e8588599647d27)
(k 9 42 0x629390cb1361cc3f93945d8b5cccd99716e4d54f4c45a84da926d44c54b04db1632cda8fa2cc6b84d8b72768788b97369c206a79a9292644c098532e5c4b68d726a32ca692f56c9385da560b723c9e9971772cc5a8d72561632061d4da8b52f66accb8b1122a798d0ee152a68c53068b8a7a72162b6832d174d49394746c45d8707948c081aae534b92f61fc468b724e4d487b324ad330aba9eb58878d729e4e4c7052ca90b92dc58a2e18e8785c96a16ea488d26a49d1f045c831265b4ba96726a51d0f0e62ccb18caa5e25ca58a7b322ac45c8f847d4f26a52c8f40c9f847d4b4e465d230c7524048a1e1dca59394c45e93b2da2d54f24e604a38892928d8aba5661cb5ade13113f5cd030ab65c3e862a365b45b927346614c396b1124ad530b9a2e4cc93afa51454c2de5ccc793532266ca394b196332c192f4c4b88bd24ea7840c999394c51f1735acbe8c729a514958b5544073206ad8b9a5646c3a837849a2e2d2818612caa79b92a6296204b50a92c41a96350f2a66e46b9692e6bd854a6a5b49ca6249c2760faca8b32c651c9a9672a64acb9a62a882f65b57310352cb29572364ec659394c455898a2e4ad333225f4288bd30e206b5889292b086398313b55ca28bd41c0d2998b53421d44493d2362921f4408989492762d54f0f62acc51312364688da6a61cb59274dc55c2e53304f55721eb99332c652d1727e2de95822eab8b12c65d46b88b996989a716653499ad254c43cc72fa48c22e9889c96f2464cca9ae656c2d96316a35c59a5e12f4c55112f524a293724e61cb58c1a0eac90b))))))
(br 92
(br 148
(br 134
(k 9 38 0x1460e2a1830e204b9a9e27d250a516258d2f25a858474714e450d3b24e0b11744d89f21e1b43e9392c60744e97b34a6348f9952f2564a495d2c4d0991139624349532ca0694e54121e5a4990a18fe2085052521426c550539328589d8ce07f23c20a3a0622ac5124e14f21442d2d23a4ec9c8ab93b4ac2c4a88312bc10495835a768f89c89b49cb71330990af0f24789f2dcaf96908268450d411432249b83fac61dc2dd0b08f474938854bc132a8937296574978a890a54cbe96522a4b460496a8212b16647c9304c128858da1369d8c4a3a2862c6a8a661628788e8ce49c613341022dc578b314e09326cac8f25049b95f2a6594c487508f4bc4e95d3349594d24e1c53114308f8b728e3887714658c879251af4bc9993714eb89a119a534c882561c5430ce136b5829aae5ec9b933169654a68a1a5e4c98105314f26c4ed2b2dc29ca350445c928b70ee2248f8a321e4cc9789f23c5450b09356429c1e49b16e0c49785147426c5283b91e47426c690c29898e2661414944ac9c8e254c2654b2ca52496aa22565250b14f29a29c8a92516662c9692b4bc25e5cd0b56428cafb024ec4bd2712b4c4d7)
(br 138
(k 9 23 0xa31ae5649894e262ae829a161fc20c458e22868b91d097a568d8a189b179334b707d16e2869b8bd0d2a08ac8ad2ce26c2b4ac8892822c45ea86524858b723c4ecbc89b166604a0949038a6e57d4311e45c54559236428538bd2b2524276408772922c4a8ad63028b8a8b5222c50c7112f50426d9d2f223c5991b2642c4518c70e22a46b91d05195929c5553b13e23c548850e2475512be5e4a088b4e448c5250b29c4c86695e5f43a8479ae1ae5183c96e5888592b21e5749f94b204604850579632c4c48a92f415758ca1aa2978518ad1c432a5b84f8af6044287713631c54a7611e6148d92b1ae28c5b8bd0fa2a4428af2cc544d88c725e674c297d2f24e4ae88108b35c61047ae619423c518c730a5f45eace35d4110b25e4ada108586bac6a586baa22bc3898116657c5191b16e2156115f14150cc79472564fca595d11e4e4a88cd0692a4b090b4dc31c568d707526c5484789b1a426c770931fc5ba62928b28b70e22148d8bd1ae4bd27)
(br 156
(k 6 17 0x17a0b15a42dd7d2b2a18571fcb88831522ed4f0b115558ccd16331e47c47c8dabe2b54523a9285da7a4cc93961)
(br 93
(k 7 29 0x14329e4acc495d2ca1b4af87725a46c3718e51453c05e2b45995155c4e87514901222cb114568cc191ea786d16a48caf8c714610a08b99f55d4f25e498cd28a57d4305891e1f4458751662a49195f1026b85187127c25e4294e928a48929432a62ccb984f55cc797f2465bc9fa5624a2b253c814dcb292d42c52927)
(br 88
(k 7 22 0x16e4c48d8ab8af14ea590b1564fc9797a48ca485795f43c42d3710b474418b30ad2dc0da8b866a464c43b91d2a28f88791746c9da4a17a42c9d9314ac42c4f9ae1ae45c8e8e20b32644785325e4dc4e88323e4c45b95d2de51927)
(br 168
(k 8 31 0x12b1ae3342166b885a5629c9b9432822045485851d10f16cb187326e4ac4d8a314310c9f902152a0885a3a2b40fd490de2aca399353cbd2ba17aac8cd02d2a1854a665046397a334c7a9e64caf8a30c727c9594727e2cc9b8af2ba2ad7328a07d11e52d4f2c631ca699316629ea18c3ab20a742c598a335c6684993e51c9f8af6045cc53d331a5554565371335a4d6822daf50c11e5e8ae216388b9b2657c23abf93e29e474a2993504a393f12b4bc57aae2821ae50d4548c2053123e92927)
(k 9 31 0xc492f2d222e4787d2aa5745594514631c9b92303b936624cd23e1665e449a862f45994733e4ac9b82055704294e52d0b16a216a285e966a786694502aa9e515170d620b0219a24d8d0cd0e62d451450c5ea9e5e43e8b545c5989d5a410b1fcaa8412965e95229e246a295e52455c418771452051f14f28c48d3f5042164cca395d27e46ca48af0bd50466a9eb08858978604bd256584334c742c8115e2cd0f10b08b16a2ac5185713643c2290247c348ea0cd16e4bc5196155ca295d1574cc42c5712f1a45492310b43d590cd23e4f88b8a1937335312761452dc8792d2c25a49b8a30334930b742d4f25a1dc3393b0b747c4c4a30b74ac42d372042e25492d13769485058c5ea9e4ad174bc10685a4e8e85b91729a23a26423a5650b19a1f43388314f23c48cb716a4094927647c5784da621024f8408d2928a790b2be24a5993723e46d2f10f13315e26c4f86513a4dc4491b14ebd90b17b0ab23c5b93b23e5e8a52be2d4a910b10b28a47c4f8b74948d95d28c55c55cc726652c9193f28a16c3493113e2bca493b23ea19270c409308742c23e5399a2ac878b313e574990932b4514b714130257885a9208a348ac8ea4752510b28c9d82dd174c424ca924e2882948f87945cd282bc2dd4b50452d1d2464cc2f51b1175c52514627c5993709b84d8429664dcc6a9e5bc9f88ea5631cbd1715549796525a8584d95a4ec9383aa623882820c213e3b88f58c50d4f2b216d0b0aa2823185ea4611e43d1b04798e27c3395d1523f82ae85ac6388859662e2504690714745593b0a92bd2523e6449888e94649cd7)))))))
(br 133
(k 0 0 0x0)
(br 152
(k 9 34 0x8a6698915e2862e8bb09190d26e5848aa4a4cc458f22444e8978bb2da544999536548f94d040c8116350c2c52321a2745788b8c51452c4a5b0218a8f94949431c978c529247d152daa0862840a2ab286b80e258c43a4a2a44e93323e8b98a594638d21174945d85da2a3a85892326e52c9989f2869685cd4323e544b294d15748d390588589772ac47d2f206629710532a450c7546c45d3d02451b0fe1a4174532664f492952144368d722a1dc868b118e1d453c979370e2584488a596f2f24fca9b2a594918818ab46c4cc9793f26e1c46310e24aa0886a722064d855cac9612725943793f17631d4f45c40d1f1332a696897a2a22e4bca592323e4cca09714f4c50c50ea1b44dada2b24bc4bd952a621c9e853d47435511250558ee8d9515351d1730929625c45598a5549b99709ba4a62a3a24a978470fa29ccb862a5a2450d047a66b083151d24a2ec1c8c618a9e8979022f63295f13b50c958574319628a88a8aa12f314b090323a20454c6290d2ed4111523e57c3e88ea5e274408870c52ec4986f46c08340c5996d23e4cc31e1c43183914e8189310e1cd7327a1bc959411028e95530257ca195d22a3f89c8a0a2a062a3a81a4a548a889292f2368ea462460ea8e83126c0e28a98e51822c66a4a2a212523ca89332a415749448ca123e46c518911164f44f53323c9698a29e9d96f13f2d51d22a0b14949e92b276ac96d15b45cafa1e06b9525195f136529270cd02d99a9d89f29a22a8f8b8946116878588fe2a44e84795e13b16c57a5e1369185894222e63828c92a1e46c5588f14e23e8b86394221e5988ba560b62cc47850ae68686385093345cba87f1561c48a8b31a43348b87d2824ac5390d23e2e81f48f11721e508a32bc2cc57899a3e54a3a11d45c3594a5b830845ca19230b647c8d9152a24bccd16e35d250b149c4888718e2a4ad)
(br 134
(k 9 27 0x4b4c52be978933061fcb1887166274a194249d592661842e8978e22e257ca68108450bc958610d629c6325a294185793025545d84d05d24c6b5154ec15931499274544638d709a2ec2a86114431c4196b14aa18d68a526c53c6695925a1348a8fea0872d2f2e24949994d2a2a382952f54c14f1a4a128621c8f8a715618450cb70a797914e4b4c726659c3b85099a47c3152b0a5274269555045d9810ae8b840c8f9072561c53b0b59464c9471591fcb19b1266504478aca2e29e2aea18aba5647c9b95114722e999073341fc24b5a18a8d8a509da865d866a4e08b941624cd176004b689d2ba564529275142764c88f14e51c3148b28257c3f9171362949389d1262bd4d04498a1124c88f0fe6b9620fe2fa47c9d8a0b0a628b722e29e99883a9614b3151b0c50f2b486b17117d5448914f2961626686f26c2da6294123e9b82a22996f07522c22892ab211634861314156278c624c57855c83aa25d810a2e84531436a821425445b9472ae1bc1c53b25e1458913b26c53d170a12a21269999a2957313349d1d)
(br 166
(k 6 23 0x24618528ca29792ceb9853b4a4fc5154b1371bc3155322e18a8d89b0d620ea384fa0e388b733a644b695b11608d94652cb48d71663897a1dc4d8a72ca1d44288919d5458912349c2dd492d62e29e933)
(br 138
(k 8 24 0x18ed688f9435f4ac9650fe4bc13297831c46d0750495a760da5187914113b41c9e8ad1121e4712f44eca9ad25b411f2b6c4a828e85385e9325e431091932494410d758423a388ea1250c21dcaf9612aa47438a821d45692f2ca4ad1724a5e96129654c8193f30e22ca196b2d22dc539070af1412d64ac97871156224418b72ca51a765b4544b68b70da8e84ec929466b8a18c545c2dcad07127445ca487f13b23e4bc62a564dc8d853a0e474cd0928a31c445d692ecb1)
(k 9 27 0x1b46903f28e18a22e2e89d20616e288cd2ea6b451969625410c51c4d282a8aba76194ae9ad28e306668ad16e624278a7256246a08af0cd47c53c8f94134a8b8bb2c404798a8391f28e45c3f89d15e588ea2822f22b4538d71664cc8f8a08d21368b8b757c9e84ecb12661629184794631c31283a826288b8b71442dc5053b1c447c8b8ae5e89d8c530a24c8ba362f2314125892a41622f446ccd15758c5d8a398e282bc8b1a8a08f2c4570bd4f51713ea18c58d692b41d511032be2bc9f88ba361d49e95b28e5444f91f49c50428a818892a252ca74fc5da06206a08d2afa4ec9193328a56d7315107e27cc28890e2cfa4a5845056d11f1894f4b70bd22e4fca29230ca2244d93b2da56ca99611ac2bc5b5172c64cc6b9612b62dd2f28e22e334638931122944f4a910a4ccb08a32828d8929610eaa48a88a300ec8b8ea928cd314a3962133495271664dc18a53862810a47861314a70ceb98cf81303f98a1fa820a728d1b0c50bd5047109f0bd08329c7f2dc22c538b696e368b68b119f0c52c4a70a10a56913611e0a3282184c52a2a785e96e55cd393b27e4bc4fa8e062ada544428d719ab982907e1242d89faae1fc4d8de27e52c2f45c4a12765f41e4b1694b091b282928a88a8a4a54c518931362daa798e51424c24a4fc45ab24b4368832a226c499421441c45d05086f2f49e84f13d55c174890695e4a90bb152528548c70a722c9285396e1b4a28c25b45c4b681c4a928abc86294228c2a46289a0e2a886d0a2a0b1211b1fc21491a0654d2741d1d)))))))
(br 131
(k 0 0 0x0)
(br 148
(br 84
(br 147
(k 5 19 0x16126e6242cd4d2762bc429232aa6444c8ad2724bca88b128647c8b931)
(br 138
(k 8 20 0x55ca89964b4b484989a6686910a1c4204d70d72cc4991b16e929690e24dc9d89514e2249684c9365885697626e08b564d72f42c46b8588d72561b8588cd1a44ecbb17a0d2a095e19a1329581a54150c4a8348fa16e268ac92622c4092d1951c45e8851fc32a9d96116e144589460a74dc5b8712361061fd1728243c9ca3a21e0de1eccb0692eca09532864ac43d170cb1fc4ac3196e58453853a3a2866686b8932c45046ba3613635c3889f10e2ec26c8f15a4ec538cd1022dc490cb28d31)
(k 9 29 0xbdac6c7865b36196b89433122662b89f2a20232650b0af22c42c23d57166a099a13342c5889f28216132c2b4cd13eab87135c2dc578a1a2e27c7d06696219a5b8cb13e4bc65445a161f549034b025a88597322e918162ab88142c5389f1121ec3e8732e65d852c047962879576056310f2b4459ae5cc43d171264ccbd0811621e44183d1162ac5a92315e1622b4538b54bc2a87d0f645c23c196858b1204162498cf26a2cc57a1e48ca499a0cd2c4b70b72ec4cc448d72a25e855d0b27d590cb28c2c4b189314f15e4bd0f0af1fc5a8a72660d259858a6e28c31265971306334519ae48c4f8bb4c43345987d1762dc5585e8cd2043d843c8f2c433c9316a1c4989171468d80e620d631663349193742c5d8a322e2dc5786ba625643347b13e438a090a21e48cb988114321e26a3499a19a8d8431462d45ea3e4ec23c5985126e16e16e4789514a23e8b8a713624a9b92b11221e2085133455892843d4b2dc2c699a6221e58d1b0b722e33d4f0b75241a14cc7b4dc20d571311fc9d899b062665591f13324c1c49896612e9595332c22c4b8cf2a627c958a716624c4d8872d432ca30cf16e21c9d92f0f62cc32ca52ae47ca9aa219e3065196b26e49433d1b266194a98cd35c126a590f11746c5047d2f229c6b91f0c652452d711635449d86b9712f2504b0a662669b8bdaa62e25197a2c646c3f93314e2d44a87117a26c3d89296654c9d8a32a235c9b92b2c40970de9588321e14a358204b54dccb0b723c2dc4b8d716a5985110f2ae23c998659332e25b8830612cc2ccd70cb145250b71465884389e9ae34a4285e9491f4998b146c4ac658659ae27c35cb324c2543499a19e96a1603e90635d0b14e54c0dcb32a24bc988a326e47cbb1414e51d)))
(br 134
(k 8 26 0x5789da6e45c31847a6243c2ba4da66276419530615348e8578e642c29e57a4e276184a525e2ec2bc5b1261251064d8ee1468f89682719e1a4af90b24e4dc299251365a8a70b72ccab95f1365cccf29a4dccb98921e51c5794b2a64ac5293927624c8e9310cf5443192723e6b89988f0fe4ac9783d87f29215723caca4a4b48f99950c23c4492b23ea8854458d432653909c92f53ca887b21ec48b1b022720b6a189d4ec4e51d0af0d26444e93723e26c4bc772a29384bd2723a26c5990f0996946714f09ca9ea992513a65c6bc47c8ba96b993308211e47c5385f326565430a72cc4cc879362869581d4530de1b43d8650be49c8e93b2565789389b454b705389d2dc5983c9264dc3b95f24e9889689309926c448671664749398142ccd)
(k 9 38 0x22e46c8583883f85621e399892724d45649985b2b50b2725142b94727e524c4941246668a714b25c9b80b285aaeb984991626e57842ca592335c2bd592f4334998af1269888789b15713659af61872bc5694b262a884b84fa168e853cb195f0b21eccd21620c9191d45c0bd12e514af23c85826c932b4679311064dc918570e22cca4a8612e1ae4d96a0fe24c4488311e18c2a866a6a50c4584b96a4c48e87122e2ae2cca194726257c44917116474cf1568d826cbd28c19a878a1a2e5b80d71a4930e648c4ea162dc4488b0712bc418a1a624dcb991d13e28cbb4942360ce1548d99a1fc8b9412a2475250995cc5158928659421692a922365a88b9761763885395e2945188796e4c52b25a4ec93824c8599a26c9a95d2ca14112b28e4bc4486311e1fccd494989351dc24d17047926538988e209359c991494dc2164d424d433349b8a1a621c45b0ad0490d24da761262629d9164b426c479312bc35c8d87f11615a264a18b3494bd23a15e35c8e89291d0f22ccbd236518a184788b0e64c46915e474538b325a5b804b95a92a86254449592ba6b823c6f2b28588b08f2dc9a84595e2828e866a2e0e2519762924dd274542dc9a86321e2549884482d28b91e194a291d5cc408bb13e24c50cad14f4d4418919661dccd16a2948d8a32a235ca993b24e4ad1f)))
(k 9 31 0x9b85b8b08a143d250b22dc8f19e1a4a493f0cd4dcb6a3a2742ad3511d4ec26cad28209b24a2ad611266648192f0cf244578cd15a8b845d6126e9c88b976206a292702722a49b4dd2516a2b46792d21e1365b8c5a2e9182b48e8930ea928a325e2dcaf94f22e4ed1f047a2e58ca59232064e46b8b326eb792b091a8aa18a892f54c2a43c859d1d16353cc7867a4643c494b31765b4a191e4bc9d84d4bd9232825bc4692f2666b8a723e1645cd6d3122ecaf8b3286518b70878b753ca187b0ee20d1703197331617c979632661cc9b94f1665c45da3a2ac9d8932be50c5b9175a433c40ccd2b424a678bb1262ac9d95f28649c568b722e3483b94a29a95853d252669ca3615219a50c28281ac24b4184771164783caba4ac45cad0aca5e5846ba4a22e9d8ac8a91225185186695a4d8a989b2dc4bc928d70de29c4d8b0a2e4ec958cf1465789b8a0a364d492a920ad45cb793714e46c6b8a34e416e8b8a0a368ea2a1653145e49b9390fe18a8789f1662d47915e24c95840c1ccd719a284c5091234498a51562bc93a5e25e2c8518929511394ccae91523c8795f09b2bc9699e29e16d474a8a7224caf94325a594c48e224e50cbb1251034e4495152562e68e8292364bc454910cf1cc8783c96a2bc20c5914a1ae5da7613950c558bb14e57c9590f45c4bc9c87209b22e478d22ae2ae5350f27254c09b5e4790d22bca89394cc9391b13319a534939652964b4a4a8614e978ad92f28629c5094d23c3349c94d4ac4ec8b9762ccb70aca4a174308cd14a2448e848a9a4ac389615050d))))))))
(br 103
(br 148
(br 128
(br 101
(br 104
(k 8 29 0x2347d16637a898712324342e88b0696a451889aa64bc4ed4108995e1e887ab246c2265790f0d23985788a23c4e48d26444c08254a760fa4383ea4e0e4724510495142685bad218444c4c927174469212b2ca844c9922426c5510210e5a8939060b4438af1452cc49963112909410b628cb891922e2a625c3b89314626c46a262564ec278610ee49c4297e52c2cc2dcbf46c28ca905728a87849c8520446c8f1451450e4225690aa18459837116214548cca4243c7317125e1065b93532658cac91323252c9388f169204b529410e4c8850fe2249a88d10644c5185d2a62ec4789317e564408b519426416ca284b44ca98930ba2fc5b8871665648c9211022d47b04f0a52bc2bca906a2d43091b0a20ae428b70ee0b45d85d07324c2a43b1463324ac8d09210640851895a761ec5791326c49c870a912f28c4c8932ccad)
(k 9 30 0x15a43cc9845a7658c685130f24d81282dc8b16c5ba2e4349787726264cb99632265d95f0851bc22c7d18b0dc22d0f29410a5291324c0fa5cc9b11e52441aba1fc2dc528294b716c878792ba4b8898ad0812948707d08121e529ae10205b204a52ac57c5288550459812b1bc2c87d1aea78391662aca50ca5045e94921e0cc9795d28c2868b9212c61942487b21e4ecae88b22657818c14a4b88a5047105a1ae2e8651460cc3d8388fa1e4106224a50c614c108a29461462885d05a5642947d2621643087915c498b305d2ac15c4915a5245796a059a8a8c92d2ba1cc45c9710e58c286529770b524c399892f616cafa362869d88d0970a52d43287b2c616a6b91b11a2f459c5b0a64ec2cc7349c11b11c5b8830d21cd4525645c9d89211b49c7f17b1f450c9b07f214294a308d25659c3e8191791ae5349685aa4ea19632762dcaf08c96a584348ad0fe2dc28caf14a4ac8ba1e14a2bc45d431664ec54ca34e40fe5a8438b511e0cc711992bc1951902d166272578f615a34859a562322d4bd0bd2344d85290a17a26c3c94515e2ac5a93928d1305aa4e50c4d87f11a5750d26435c26c5944915750428c4c8caaba43cd701d1163f8b72be8d83f88b21e1466b87b26a1f4a393f4c435d6b10f4ac43d0d0519ae43c5b9430fe9789792b2bc29e8d93f2f243d1914b0af092ab90f12654d1724e2ce1664ac9e94d04ca8e5342eb028783e8a5a1e248128aa6341c56912632a4083e87f2ca5545e98153c1bc6b99928c15c8794a45c98a2632a0ae3e88d8d70c62cc22cbd27e58c2f51311343c5b93109949c50c4f05745c2652b2942cca193f24e24c8b92b2326554109710224c3f9131120a81c4a511b2642b8b325e16eb18370a51549590d21e574c091714326a5749698916eca8561eca48ad2d4a9))
(br 141
(k 9 24 0x4c42645489390a23c4b5432cc5d8650b32f43d8b9a869383f9662dc368bb07f2fc8797f2d24845cd570b10af87f5ccc787b49cc08b1a9e51cb5a9231c0f659873292504b1a8a29653c7726c136988b34ac5140f24c9662b4398bf0fa21c3694917a2045b8a924c12b10f1124991a4b49c8570f64d85d95a2c450d4915f1dc23cb31272be2dc639492322cc959562ae1ec2e93915a22c499172a4cd01f48508515ca52322d4448b10da264969460a785b8fa08a118a797a2649086b0be16c43c9897e458ad09e946c785d9264d8a48f658ca985ec51ae6558668ee16243a761522d4458a50692acc593b2e617a4c85da860a9156514992cc58c22c991661ec7709b16c519ae17610a10a4c93b146a99891661dcb283e8991ec2cc31b5e1762a6a78d216618e4c89e16a2b45f84996628c205991326884ecd123425a3d94328e294599af2c462c52cb333a51c68a561431324d93b352234a98630d61cc368b11764843d83ead614a5190f1432cc294b52f513)
(k 9 35 0x26226c9699917a504ae93f32e62cb997f0fa21c9c8a319a918b1514498812a628c5153b27e57498858a1a2fc2dd7315621c2345599a22ea082c54327a594ae91717e1dc568bd0fa1e4d28cd4e42b48913917654828c44a1a42851b2e1029a8989532d6334b795d28e5249e9390fa344a08a327e4d5234ac17a112344830ab2a443a561dcaf8cd4bc242a1a6e0bd48c9687d2ba5043f97328a1ec868b525e4dca7a4e25628a6896616616698a1e24247850d450af53c968bd0ee2fc4088f1562cc93a320ab45c9185d9a221ca088b0fa4dc9892727643d4b05a956464a188f22e49c9911935c0b2a8626c4f0a628c559312d6568968af6642864c4ad2a4534cd0d161c2bd3b1625e42c40cd50c2da2e2a4879211564b4518b12760d6688b32b47b09960443cafae60a5156579732762fc0e4b30f215e4b8bb10a484b484f94627614650cbeaca5a4c293d26e4b4b99a22ca564b994b29a554b4b4a14d345890af156215270a52a40f64c8a509e1a579143335390468349664ec518852b43c8890bb45c548688aa09b2b46f06b2724a9990d11444084c8ad2c49883599aae8578ad27650d4f03484c95ea193119a2acb991717e328588bb0b3564264a3126204ae8d10ad2a42b59510a29a528cd5842a4286a78a52729691e14322e4c8711521ac4987b2565acb38890821543488117635e50c2ec26c5f1528b96b1591ec50c8b8661245195a09c9364c8bf5e42d69c9552be49ca58612422ed931592725ed5d0ad2429d8b321e16223c448810d249cbd9191aed497a03d95e2f45185195220d3909927c3c84c9120c71664c90a2ac288bb0bd2344a86911e15628c9d83311e2eca510243c668fa14a2f4498bb2d513)))
(br 108
(br 134
(k 9 32 0x9d35c10b23a6ba6616223a42cb31023452b2f6234639320b14acbd95e23aa98850d71ec4394324e15910a15e2c45aaa25544789d494b288d2a64b420c2656b2bea1855a4e5ec5450b12b4dd131334c42640a90e29c9432645889d10257cbd86512a2fd132661544692716a13285a7618135c4dcbe9332a6484ca92d12b4e51313955c2a9310b3071194ab94912631c5f93116a5ec8c92147442c3da9a09935cab0af0af23a35d2b234a309590b35c468812624ec4291d1331665589991e97855c1cd1d42c9c885155274a98871333445f82c52b4c44984949d2ac50c9c96712e2349d8ab49c2cca916a2bcb70d725645c98826c694cc2d48727644c0b41a54d6b424e44cac84a8d224cb515425a168ca2664283888b9025c4a896105a21cacaca0d72045a989272288204a917e4e4288b315e4c44289d1f409b07b35ca19135842c9190824087913b2142893915ebe81025593a29a9893910a2cc3087111422c8b8a905b8e29889510e46838899a264ecc49853425ac9f8d72fa4b42bd4d29215ea89272c22e8468af06926c4385110228c228518ba2ccd10266a888713659c9baae214a494d2b245cbda621522898925e49cc89392e24851d13b0fa2ca8994d2ae1cc4392522e4ccaf07d1ec3b88312623c458a313a42c4288d1272161ec3f83d08a28c9b344288438d4834ab24e4bea2624c5b9662a25c49295d2b26b8998a88a28e83896a2ba494ab0ae8d75643d9bd32a344228a325e2543882d2e224e438b520447461264cb)
(br 133
(k 9 36 0x4642045149d19655430951152598970b213235a4a13a23441a864ac2cc5497312e204378ab23c584b586b24650c688ad0991432b4b111a4d8a2a3209e204c70fa1965a850c9b0fa2a44b9712c21e45a88d0ad464bd07d11e26c558992951315155c979490810370a296a113514a8b026589a96626634a4a5c432c7114a09914a6584c8c227ca1ac212b2ac9b12a145494ad11a0d25144f83495a44c9987914a4bc5a97a0ad4ad210548da8fe2ac50c970ab20c25c5d0992d45846d0970b44cc814940de568aa294b135c5646589717a5cc919530b12cc308710aa6f4b89410b360432d130ad2945652f4dc4ccac88122c17a31cae8b325607b2c457cbd13228663854a5621d2526e4b44aca5052a8690892852a6a4b49b8b531657c4c92e8995725e518b99232962f44692b2fa154a99552ca4dc3e89994a42849471152544998792822544688109b3525e8831161165a9552c21062a94926e06949440ab2125274548552925043c89511a22c5ab2a125204a988d0e2658a5146a68534aa8c0a9250c5986914a54c5054514f5c4d714621490a362aa504b70d70fa2346389515a52c548bd30e46c162ab91b17a524b292d2aa2a4af892b0a27c61cc72e6254658ad50c20cb52ba286399532662ae50c4a87d2f64fca9a9e18149459028ac09029292b44c24aab91b16a5c44a89f3442969288993335cae92d2ca5548d8c71252dca197112ab084f95321c50c6ba6e2265292f4ec4642a4cb0a90e22d426c8b0b7162598ac90e31c2c49f0d72265443095692821c388638fa929461e43024cd2526e4285a9416844686bd252f416292afa26e5046ba9a14d504a50b75c42cc5899732658cc593b2665fc388d746c90a3a2262b527)
(k 9 32 0x11d26c4744296352d253025c46886bac25995314a1252cd572d609296634424a4da624cca994743cbd8344b3294afa36126294aa859a6297828897a3a34440ab225645c8c95e14aa7892a6e4e44783889e92545c599632a22aca9a3a2dc6b95f1512fc4a89d15a26ca784ba56989352c22626893708b8b51a2ab8732a621e9989b31222eb09252d62628d94129e23d191026584c52523a4389987d14aa2825d3127e2049a925132a1823c988b2a8665a4e286475210cb4ec0ac9ae5ac5a8c71021f44589316e878bf15e625252324dc9c94310a4ec93a4628c46c5e85787b12146cb50b55442a45845856532ca2a664c42425a8810a60f68d852a9e0c23988312126c4685995314a478c097a16a51a863361bc85095a669c84c4579965845e81eccb4e44085690a2424788345c2420d2528a90a24d4ad0658d22cc939512b24d45d0c4a363b8830c72564689d11914550cc293d26a3884694621c295392c2214409a21661a250ca315655447850d3924e998a52562d48b96216a59c4e5332624648ba3a11b16a23696868966475192764ac4653319645caa899a723e84cd512362c4990688d2ae88c82d18e32c558ad0c20c08e25e8531ae24c4188f0549465a85190e6a44cd9510a274568cb09d14426cab0712cc5783e8c23d84086b97a0c856818481605450578f66885a8aa2be16757cd10409522b44789d50c59caea321a2958688c216615e4d8e22f4aa8d219d57cc09772aa45d310b784acb32c6b3aa28e83d8af15638a398548bf10220c9707323c4ecbd0a321c1ec184b308e1524c89991e4d8b383696662c9188350c25c2049d0b310e4cb5e45cb149513)))
(br 104
(br 137
(k 9 26 0x28a4b40fa96927152154c99212761465785796213c468969211a4264850932940fa3da72a182b52d0e419434a9a059484428b32f21f4b296113b434484a3262c78868ad4ac0af13a2545d8b328c5f8b10d20b48d251c35ace5ec9a8b12a24e4b092130a6f4ad069155433528a8454a329649c568bb2f657c8586932a514989195cc6245d96b1392666553b1516a42649313b51456886893176514a890b18e3584d8bf13a31c5a87f26a2c5311711594e54307b13259a4a166276a19a91432f2528528b60e6c58468ee27a2348518b4941368aa6214a22a4d86512d28c46ae61262345f8b31f454d2b46c1fc9e9451663989716a2fc5d8a6936278af0ee2242ba34a360d24393b10d2b2b59612722d6a98ac82bc994348d961199514650a51332bc4393926a4f44a8892965148da5617626c439c50692cc274bf0692d42b54509b4ac4acaf49410a928578650d624a5993205d16634939434194930a91540d28c8e220427487112254254bb0872d47b005d1ec3b85b2725142bab2399661265d8972562044d85994624a4642c8992741ecbf12a2365291a0821a4534a50a62541762b48d15f1a54516743cb0834a6e14a9e92d4842664dc4290b14c4cc6916a0725283d272132468bb1f408ca1e63c939431431fcaf3425ec1a4b309921c1ed7d0492ed9526a6f41945126224c4a9210af28c4e8bf454cb)
(br 141
(k 7 29 0x2861151a4588a926a4cc9594d31e48d310b12fc1771a53132c1ad0b27a2ee8c89891a5149089925a5cc4299326654cb799626ca393915224cb89851192fca094d2c25e44795525a50cb193b29e5282051528a3e898849543246c587d27a484db86d2662648592d45c0da8a92d2764f527)
(br 87
(k 8 28 0x26e4543f927137264434435574ec4645b10d4840fe98afe1274556b038a8627545141132b08a293b43ccb27651ca494129e5f4a89962b4aa93d26a52c8b8264b30c620ca893518e2749da2a1ac1168c8491125d88ba8a15332c5d9154852b0b324c132132454b08e618ccb10f20c498b31122749b05287d07d2dcbe8ab96115a6142895d25a1f4832424ac9b94b2b25ac9a90f32ca294f1269980d2988632d6254a493d29e514a58aca8665a9a2ae1fc4bca50da21aa78512d231c909171122542e8ad12652c1f4a19214dc9e9451769c88a8a1a665048b836a762764ccac8c4a1e2cc4391929e4bc8b88312e514cb1121411dc9d16a928868652322565988794a4944f9450f62244192128c2428b8470ee4ec4ed372fe5349c8a314a24a87a460b228cb1)
(k 9 37 0x85a1a1fc9c84552516e1694ec4ed0d14665854a6616e32a2146592d50c1436553b146524478630ee58d4f0a3196d489da662543f85b89531c50c658fa5350b2424d89310d1769784cc3b92d4348a92f24232cb3055cb717e1dc499712724c49313c852d6584b795d25a42cb493f2a24844589d2b225c518b510e4e46745052f4eca98978979596748593955c2fcb495113b4dd7132c4ec49a9e2163fa1a2b4a594a14d2953d034a2a49d230afa4a6245199b2f64d4b293b25a1943e89daae4f4979212d60d28a898a4654c4390b43c434274cb2662cce487f12a21a25e9893527a21aa1886aae62c504b329a3169983d1411fc21a85a9e5282993214649858a722b49184085b1162144c90d09325450cb9a622745f8a3166584116349624e43fa2a2c6484a79350fe2cc4489d146584ac94d11a26549052483282555953525749f85b27231c4992314692a561312b42869396f28e5049f9570fe31c9c94f2945889932654cb18869761dca59230b14949693d2428b897826d2b25e5743993724e157594c297d25a4d4a995d2821ec3f92f16a275331431c449c95a9e2628a88aad61664c88a90e65923216494a4a322322e64cc58c99a6249c5d82dca550ca69392424bccb2922ae3e92d10e4ed45))))
(br 88
(br 134
(k 8 24 0x9284ed5f2bca344c28d531134ccbd9270a342c5cc9c93310b28ca98950e24c45faae27642c518ce0ba5982643493613635c938cd262558bf1663d82164acc4aae19cb587324e28c8993221628c28d134ecc08960b342c51a5e1ae408a50d723c49cb588589b15e99a920ab4ad650ab272204a388b3023352d05ec9b1661351324e4bc2bccd17e4ad430770a3494bb14150cbe97327e1cc9697661c3f92f24a23c518b52be2648794924e1a44b53308f14a2e6494599364b41f84d92d3350b1492fcb7)
(br 138
(k 8 26 0x13b0669660ad1a54916362438866aa22dc2b291a760e2a1823ca199a525734941a450c9b0ee2acb98bf0b223c8b035d252b4669494dc2ce19a9da4a54c5b88725e46ca193215753c53d4325e50447aca2568e92702ed4f2ae504ac8d22ac2ec5b26e58497816d1b49487a6209953c989430d72863d90f44c11c4c8ab2bc2724d92509b2be2dc1495e42c8d94316623ca31572868b889a4a5685523615a495810f20d2388568ee2fc4948f08f2a428d2318142c23c4512550428c990412cc6046102486a458aca5e29e1bd1d22e2269384c95e5e8a191b14625441955276474409592922cc5d90f2ae42ca395d2462dca09171164bd2d)
(k 9 34 0xf69c93109d9433021fc558cd26c438858b20ee2364d8bd35c4ed231672ec2a42a4992a2624a18a328e5993131e164a898b0c627c298872865189d19a2acaa85ea361766b8519064c4265af0992464d4958770d259a2627628c3b9135cc1121ec3786916a27c3f89b04ea562ac3d946899312ae504458bb2bc2f4bf0ab23611c988bf45d2511359449435d0b4bc2568591b28628654c999230b22bc668d229493895262594599172dc0439661524d8b512e4c8bb10b28c43d350b32aa5b88e89b1464184ecbd50c26c891334c41368d99a2fd2524e2bd491130af17a504978b5166518b396e1dc8ba420af2769285f50b47450d134dc14916648ca28a0a861ae9988b494939bb2a620d0b27228c98890846ca926c4cc8e93728648c8598b28c8b8990a32cc6ba260ee6689baca2945b91e02f4279ae1a44188f19aa2851a725445b8a28fe5a49f85e92b1468da4a22612511c6693f2a252c5591b2d60d4919af2729d93614659825d25352a484953b085a4a5ea662169b85da2e0b31331322244688f0fe1e45d95335c2648713b4dc5e91742c6054304ca762cca48792e654d45146ab8a2a4e2765282da6259407f2cd2526e56407726c4697316e27c9b9514950b17e2b2418a309744c4c96514a45c9da1e568ac98128a1565a90b15e45c5285ea3a524ab89909e4bc4594116e4e52d)))
(br 144
(k 0 0 0x0)
(br 84
(br 134
(br 101
(br 152
(k 8 29 0xab93314c5583d8a68269024d8590be584ae8c254c5184b8d62cc4cc8f1891664aca996113a5744292f0815947d0610fa2cc1ed591460b408a3a0311f420459a1e27443c998811841a4370e40f68e92a12a25c5d0be23c69232624b084908f214268790220d245c7d0bf0b40c55d1462046f12b151256999372be50c938999ae13a5f9192342a64cd472d2574ac8a322c4cc27869125274585633021514cc4eb1a59421e429371a55ccc086b2a6a685596631ad08822662048e84ba2e388a184a9ae288ab94d27663c4cd2b5042be999412864bc3891914645c5990f11649895892a660beb08631262cc4cd4324e2fc288812dc44c2b9250a22ae8e96a1731572ad333361249d8ababa12b5cd9112e2a255d0f0395e44fd411ae1ae5a8bd9574bc5058924e0774cd5f1574dc0e628ca1a6643c3e8b52fc276558bf10a0fa198693124d84cc4686e24c5989989249c519371164bc878b5464a5)
(k 9 26 0x13f25644d51494a193b15122cec8b52ba216bc8458d224ade85a9912ae5284dc5296a38889852aa25f8544b549c8b87651324e35cc8a660ae35d9515914349d190c08ae1ec4ed3322e14a4c86926ca489995e2fe0e2b98b53124ec9c9494740fa578b31561244cc878e28e91334a5ac9292d1743c838aa224ac083937a2144e8b50af12e24c3b885ac62668e91308792a1c87307123c428249161331dc3c8850d625c4112b2168b94a04594a27a4e1762645b86124a5743e9811942644788b926276ae92516a22c4e88bb022143f9270e623a3287b144ac84cd1328e50c2d47b0979566b85704d8f65f85593a0de4fcbb16e27e4b4999810fe1cd530d70f615cbb893302564a1aae4083ea2ab084a80422049c956518691f4469190ee1ec3f88f11606e4d89597e51c474b705324c14ab196612b58caf08e8a60a5584a49552ce4dcb5b2623a534b48d223aed8c89612fa9c8812ba99895846440aae998733024bd770af12b4742553b16a464bb0a350d41))
(k 8 25 0x17613b44c215334942153914a45c4cd41042a4a858610a31c42cc8991e1492cc858d22822052d10b27697824a8e93326243c475132144d87b0c210a408691ae1dd2b0b325e668858a32265a824cab9665048c97b0f628cb393747442a66594969592a624a2724992f4aca19272762041a51319a4c844c992861eca08264472cc1848d1331a4ac98113b4c45d95e1664ac2fc156504afa625988d132564a185fa761442cd270e65244088591e21c8790a24c4ec8599a24e968529762bcb7))
(br 138
(k 9 25 0x23c6911a54c5993915a2625b99110e2644096119a1029689b9432f42866b87b2a20fa1dcb32343d85732c50c7118b4ec57c9317e2dc4c84ac4326e27c498a0966256b992f2bc0d76f47d2f417a2fc9b20427695aa606e438a78959261249ba3a0d70dd231710ee24c578b32a245c4580dd255040dd31335571252a24b5131590928a19025e840a6232c14da144c2a657d311328e88ea7223aa08388992541f52f15615144d2d08d35c2b49307d2dca30cb077146124918af35c4c85d90e2dc9387317e0de495130cb45cbd8cd1440cd5444dd1d0cd264568c224aac8a18b720444c6915332a29e4ad1d0b723a8592524620471054c7132a3eaba2568b8a790b07d49c4089299aa081c4bd0d22f28e8b30695c49383ea3223a5b89291a2051b07d28246c2dca095928e4fca8a3a0d2938a3b125845688da4a28e9b88112544c8ba623f8232b5979292644988bf32c56835c1a97329213d510c494952d3149432d610813345b91d0cb45d0f)
(br 140
(k 9 30 0x2bc4acd725a2f4b58b095a28c0e2478a3a62204be95d25a4d4b592527a1ac132a58b514617727e51c9bac29984f59b3265fc5e8811461ec25b162ee2f4a387b23abc89993645c1266b92b16e1043489d1465cd251773421a56b43ccb14b53c37e2bd5727ea181bd312ec14a584bca3a22e5796b29e50cac8ad11e2049b95114621c598d754c14b4c4cb46c26c2b4b333431699a4e087936388a332a564288ab04d11b2f4879022cc46c9319a2bc2f45692d54435cc5a56474c597a35c4797929e59c2f57122e2cc2f58f2864d44e85115e0bb6ec4e89327c3025eaba15eb48a18d22369e95911a1362fc5a84d15a21c3b8ab08a6544e85513e1a4814945948ba6217a28628e50d612ee9998110f1fc43d3d17153c264a30ae94a249530a994a4749e8ad1611843d8692d45841a45f56443c5aa6223a5dc4ad9529e2b25988d06aa888785687b5444695327a1a56b03d855204468af23a54445c69494cb44c50c5cc9394b44d230a791d27e52ca48872361f56124614aa18b502accb2ae59c3e88b17650c5994a48d510c7a3a928928f62a251850c2f56132c9e94b2e24943ea261965b8a89610fc2941965ba3a268378d22b44744750f07723aab856aa648c5182f87f15a1a4b4a264fc4f4a194a1965b8518b54b453ca5a36c0835c35d8f2d6332bb9af3424d45b9961a4196a894b44c54ca18f6ca86586b86b8bb15a65902176528a3116296598558bb58432c7b0ab9964d84ca3a5245bab22c22b4cd42c2dca98cb1ae594b08659265dcae9310af50c4c48598519a2cca8897aba99865a4e16e918cca3628d41)
(br 142
(k 9 29 0x9991b11b16e2e614723698a6618ca78b9b12658c497e8b899abe266a88a691b2cc46ca31315249c80fa6598527a26c32d330659663d86596e166578890cb2fc2fc4117a12646c7143ca08c4946196a792b11b2ad250a7a624acb38bf2be4cc9c8d729254459aa60ca9b89893326e9da9ea3a6665c9b8992b21269296527624ac78a8abe2a2518a8b762b23493d2f2276c38499473425645292b614a99171252a2b88544bd16132c9b95323c266b09515ec0c2b0a5a2561042892d0cb4c49997116153d1b19d0e2584ac8b326e52cb4a72898a78aca4a45cbc93d2f6226a689290a2dc9694926e2a29c92f27e29e2c26058925a22cbe94916e8d971153504ab97649c2cc5a4a08b996926e4b4478bd0a55056130a2dc4dc9731216628c4b87321e4fca79714f4cb0658e25949d8bd31635d1b14126e1326b97952432c478b527628c9996927a214a888d0cb5045e8871331a46685117d35d2516144c32c4f4b31ae4cc2dca594f584b28ceaa24b4a49372264954d1715650b)
(k 9 24 0x65817e6ba9262c46c9b32e4fd3109194b16e4fd315cc4c5431764dc9785ba663129586582b9aeb0866a9e5044c491859a664d4ac99726e4aca18bb14153cb095e21e46cbd276286282a18fe654ac94b1762862490f0c60fa2ed231566b973056ab2998a304593223cb51350bb11618c9d9ae438a0966166668b70cb2150b05713319a53c32cb32968588910b5243d97311e28ca181047748c35d4110f1c44984da622144ac9195e2dc9caa22e24c4c090f0fe16a568b30af24c15e4993e28c4782b44cdaf2bcb08991464284c426cb09025c47b2662349c99629611a65aa227617e9895f26654459aee04689e11b57c4c88f1a5af146b985a49897317e53ccb10f22e2b8c0a860f63b83d90a1029987119a21e5781a4af2864fb32176624999512762bc34a5614b56415c53d5f1ae4ec9c88f286136a598b15e48d810a32341a4b51774cc15cbb10f0fa4f8932f4564a889db025ac5e92313363cde8cd42d13)))))
(k 9 31 0x2bc18e4b5132b42accd0cd21e4588ea5e28c2bc44d2b11332c96887b5e2666bd1d1af2dc474958727142168eaae11d2951705baae6bc9a94926e1b4929430f62748b13323a16689a9e12b4bc42d4f4344343d91349c15a5ad131ae22c5b87332652cb097711347452d3312b5742ba95a9e12e208a2a86196938568b733442d2f0a52ba86aa21a46111312d0af3028e96a4ccb0859a8652c938ab2ba4355125e1e43988b1844e8a5ae226cac91b0821a43e8a319413a26d810fa096a262bc6105b49c9a9690ab56426c41292668a79661a451a2a2f421a4749398d2ba6591b17a0e644c59b025ac33665a1e23a3d9152ce49444ca79672364945ba1626c2bc5991617a2948e9460e646cab83307e1442bc5b12e20c7d08997a32c8d8ad24c294494514cb2bc63ca3a3a05b2d48f0bd10444c7d089a4a6382f5131964acab94611d42cb711357442d2f0cb49c16ec09274545750d5443482d48988b32c928bd13e24c8a8970cb0a544caf13617a294a30d74bc4bca5a3a1366388b90b2dc286658a565435c185132b452d235c471052a261dc418930f64bc2f4d724e2744f823c25ca511621ca987b04649c299964cc1c45f15a4bc2951b24627c2f4a31265a8a292f23622c9287313e26cab14328a24cc70899365641092f0ee1e43285f0f621c938d71162ac8689f10414a2744987b31c2b89f25e49c7d05cd4521a54ca50a624e9982114659c959231265b90231a614be93d2f6594b595311d32ca191714b2bc45d7711d4cc4bd271775742bd1519a1ae2cc5aa362a630ab993325659c938cd1262bcbf8b9a4aa28494b348d41)))))))
(br 133
(br 108
(br 142
(k 9 28 0x1565c45b814f2dc81aea2154111916ea881228c95928a65ae207d1228c8e210a4dca088d2842564887128a53cb785baa248c8194b2644dcaca9aab826d5716e166bc84d0c61e4479195242947306baa2604a692726e16a8c861292868528411426384797a2b25f4a994110e58913028a55a562569a8c7296488b490f14952c1554526c23c5e8fa123514429ae19352d130ab8a322658a9e082ba85155953411ea28c725613489a662924d49195f33243cbeb62b99bb35261cc29631425d4898c72ae4cc8791729a57cb4af229286859d811492d29594d35a52c4ac6585bd2344d3511e08f4d4af92b53c26c6392b28a43491a66a88a292b31e4349a8e20c728a48a3228a52c418d72069d85886f196264cb82cd5748cc795f2fa1425193b29a184638b517a1c5370b10259325986706f26a2ac438a316a47823d6f1ec3689b90a152264cb0b51f42c46585504c9ae5a94f1464654516f26e2c45a88728a1f4548392842aea288f2f41845897d10a28a5e8b5152284b70730b72cccf93b2c663a82928a794116244d210adb0a4d487917037a82b795f1975a4bb96319732c65d8b12317a2c4b188f29a52cb48b714926d7315f49c9d93303b9270e632c5193b15726d4117b157514969a524e174ba96f19667492ae62b6b68518b3246af96506ba82b486ba6652d370b7a4ad48bc8a10f2174b19530e6136589332e22064cc6f53c284890b1a8257d91037afa1565ba1a1c490a3611e2ce5182dd411f44f8712260a924e4792228ac58478f60a23b83ea1a35c23c890a328411e5197a12217a284a331c1ae5890d0d61f48c95118e48428a4594f0908e66396e1ec484711221624f9370589065088f0c6073504a307344c2f4869524d84c8a932d07)
(br 134
(k 8 27 0x1ae1324d8b515113324a4d91725e4b43489b91b0826cc9789916e93896b2a17428a9da9258846cd763c0490d11a4519622a54d08245d7d2261543e86b8f25890e2d447a5e4844192b0de2044b8589564fca182cd4544c9d89d84ca862ac9f9372da518c711a2e65b90702ccd13022a52717144c3793b12e0d7264ab0812d4a4889942484cb12522c0e64b49f98113a28cb193712e4853b20e09f4ec28d2b11a25c28d2111e41cb113b2a4264cb0928f69384c9660ab264588a3286cc8494b107d5151326c2c5175640b728a5aca195756422d072664bcaf9691ae2ac8b91b2e22b2a4932b2919)
(br 140
(k 8 28 0xa310316e22c5487b50c438911661d4a88732c2408b70722442e9950e21563a8ad1612cc44c8d32c2c232c639ad0f6344389024d82045851332c90b42025d435145847d2be4b46393f16a528951221c4688ad292c48598b52462dc690b50e22445693315722c8b97a0ad244b08d12a25250718146c0a5484a7a8a4cc2ad032c22a414a6888990255c348b75744851b292be92f083afa484348831125d4658ab1a22b45a8a925a5a4a59612a29282d6234a344c1c8c715628a485610fa26cab89096e26a8d8a28d216e5e87125eb685e8a79961a48395d2a2b88919072de57c8b93f29e4d49b83e94633665899ace4ad412aca284ea4a5ac4587d03091e8d89b1121e41025a95227c5052f0a214a598692a216a5044bd510a56256505594a1e44488b58414a6586f2449182ac928910c2659650fa22d7d1451c432d7108d89b23c529231664bc4f97a10211652a0e2665684e8ad234d7)
(br 146
(br 107
(k 9 33 0x4dc4e92248c4082f9421bc1dc411412964cc2688e504aa91b204508910c0932599232ac0f65a856196318408aa03b8821ccca8152365597d08a154a90b31523e84b8911323f8298508992d48307d0a92d44e87b21c20c549331664d85a93e1c483816655859a6e4c87f10e1144f88312e5f44e90a0ab32c2a8a910a2744889b0ea478524b30fa41c3b88311e25c3f9b10f65f44f87107f2d45d05d11b5045a97d1a42265a91b0aa1a49986b0ba41c3883b91e26c4389f16690848c378872924ac54903244308971421fc8d84893a27c5a86911e56826a3d8419224e82cc9d1d4aa86310211426832a0e2842ac8f08f2d423c5985f2565244f86310e2d4a909b16c2a2548aa0de1dc4083291e13a4190710e33826c9107b2ac229370c22845a8831b423cac9071741a4710b31351ec2d87114210e4d86125627c9088f2b4564564b32c644ca089911e18c418a91fc49c4d92b25a53c9d92f3265044093710650c9716b06523c4091b25629256a06588a28a91021f42a8412c22444d84094227c5585a8ba122388488d24ec4290722c4d42449910a122208a289625c6848f0b3266458918fa08f52caf8972462e83e84c8b50f6a090228a908479211a48985989740cbd)
(k 9 30 0x3443598d29a60499156598264b36941c8831411848d9452aa62c2ccaa8691965157d09945c4d4970478712656b0329324081cc512f423c6f14227c838408750d222423c2990708a3d87114946c204cb10a282b98309492f40a64e96e11e2a4318de1669685b8aa9622b44289f1a24184285991e32c5b8bd159614cd859a5a0e6b78e7a8a1fcb18832649b059c9b5043792b2ba45c97949206174998a109b1525f49bab220c5a8fa0710561ec2985513e26c3f9451421f45a8ac8ca214be9210ea5990709928a1f4aa88f1375cc4197d13658c4e9961a4378b714b26e58d1b1032044d4418c626e26c2e93510241cb197a4382ac992061621622b2999432742c4a30e22144482746f2442c41d49d12228c8b13e2864c8aa8ab0dc50c484a331c284a903b13e114548a30e2214ad04c9464dc4f8890e21b42a8ab0811cc908691222b46b26c5a850581292136488a18a3266a29372061c4bd07b16e56c4f82198e4bc348a920641c5a8cb34456428ca189d26e40c63a8220c508550e21744f8b51523e84dc9b19643a760ab52c918654992c26395d196274b48aa8b7893a6a588ad12b5444384ca96266cc82ad3362ca18588a35142c4d104d9566382c45e4b08e628a2f8b084221c1889a94f14426ab79a250c5093259ab21362b23d8ac9665e4b48599465849d99912245c278c710a32ca5afa26a25cb50638914d4bd01fcb113a2a49b1961a24acb30a9112644568d113a204be922348a888122e4ec658b51f513))
(k 8 27 0x23c5e89f18e54c4585095612ea18a31414ec968731661365b88d12a2464e8ad1a29392d2ae50c8b8b512e27c479532364ec4592f15628cb113329e32c4789f25a25c4194327606a46c5088911e5a83794610a5985986f35c41cbd0a09612b2c08852de28ca789722c41cd122e528ac93f16216aa286891750d13113266504b794d10a4bc658c71562dc598a097ab88a286ba822149794912e2cc9f93b21c344a78ab16a21c3788f0a792eb586890648d35)))))
(br 104
(k 9 30 0x10d16a12550436a1243fa4a22499146ac87f12a50c9b99518e2ecc0949544548ad26c21c56a422821362a5252aa484b6b1224e2a455246242494548755f4564a68434850ee4cc8389f0c25544489d16a9d89094640c21a4bcb0ab21fc3088916a5352d0892a44b4b326e528928908c5ab222454936154264690a55f4b69534f4151504bc96e624638690f25a459aca14115292951176b885a4638bb26c5985545452497853c9ba4a2044e96d25615286896aa24d83f0811214348a92711e48c599421768383d8ee0ee484a510d22a8196208a8a912a1d54114124e2a4309152869689d0f22353b1125a4a49371762cc5a8fa162264a695b106224b09332b211616a9293349c4ec50a4220e5285d89b5942424daae24e968509529a82b209646c529230fa40c990994d4b32f21e444a4e2d49094320e1ec2348b1211664d82b24d48389f14a4ac9949d2d10216646ca909b28c494c72448c850c2869b966659730b618e8392516a26e3a8ae93a2d618e928ee15aa696110a4ec15a528890ca49c4d85698e494c0a420692950d12d2425d82322b55124a21a9089d32c9d97323431c4c8a52841469089d0a3434b114320e20e50d5110a1a49292145513)
(br 140
(br 144
(k 0 0 0x0)
(br 76
(br 142
(k 8 24 0xd611eb084f06b2ac368528e621c0d64884897321e21c6b95155c36ab216a3f8515b527e61ca0a6a2ae4d8514916244b4658ab97a5b9224d49b8770d65fcc49750fe4fc4f8830f22d46b91324622c3f19a31c26e9182e8259226285b1711b35ccbd0fe33411eac93326e35cb507217a1c4b7095a923789593328a4dccb1371cb62c879614d45cc3595b1165248791732e4ac6b848996cf8a593521e246a097112b32c66b1207e638a28c72964d5134941569191306b1524d88319a1cc44c4d996246cfa0e2464dca782b27e55c5b8659520a249486892a063583d0f241ca3161113156a295116e1c43c93f06b54c44d6f21a27c97)
(br 107
(k 8 28 0x23654c86b2e4acac95f2e64f4295410f22822952f21a3b89283b94a968a4a865445ac929510a5505032265985487123c2a42098a16a4b88110328254c8696514a4189aa0e14a3142745988303722c294b512e3b8a091e14a898a7902558548ac9661b44087f0f24d81cc1cd590f626c969130f2174379221fc4f8972a223c528812b440c2b52d33428a4082107323c528558c2226a884e8f650c2948308f40c388790a52ae1c41c54303892d40c8f25e4cc25c5597b0ee43c9790611eb88790a191e1b96a12e44c871030ab294418b993a06e3988d0565741e82445d2a4308549591e4b31032264bca18232661cc0dcb321eb58308479223f86287326c1521cc5983ba6a0e4819222744484d9021843895a6584b8b508f08f2d48b0fa11625c9592f26e5286590e1524d828ada1ec2a4ad13e0870f61f43c88d31a48961073594388652a222cb30812a646d230cb12e23c9288144cbd)
(k 9 30 0x2b24348d8314b4c5923082654c49431361021cca8832c8162c4d85f24625a638a195a116598638a22ae66865b2a0771442b561564294166c099626c8704d8c722e4342d8c225cac881146314a189a96e1cc411350c45ac3f099aa2224bd24aa288386132c409670be19ca188f03a28c458c723628612e6588b20e5e8cd25e28aab87f1525289b24410d56462a5ab880e4cb2a22a29b93d2365cc2f5332e24949795953c0cb13a46c6396719aa289b15225c12b32c6393f12a48d4527a5b90710d16c4085e9465292f0fa494b88e22ca3142cc638b527e54c9689b9232a653c9f9465b457d3d099a6a63cb695f25a52c56b7e296d48a1a8a25c29428cb35441ac2b8652e228a5988115a23c5116126a9297a5cc1663bab220c5445152514a558ae8ac8750912acd495d26657d3f17a2a69e9650be27e2d42f55d5441cc28ca512e3144d8408ae6a41e8ab20e9684f4b2a86274b789bad62ac5456106f17ca9048a6a1d42f89fa5a8a89f84f2c2575451614ac256a296f18b4d52532c1794b4a5981286b292313a5c4628c724a3346144c15a564565250c225c458b59651255148791532cab99512d3348d92f2446905a886aae46ca51512cc919252e2585030cf89b9962ac514659362a232d4f0874ac9e89991b40ca524a2a4978c5286a0949)))
(k 8 29 0x9297a0b51711715453321e0aa9f89fa822665045a94f12ea990d32c91a3a48c898a52f4868610de274399152a22ac6593341c23c89861196434584c521e17a488b888b20e518b326c26a294cb17a5748d04da964fcb99510d22ac811331574756513527e294a58690bd5449e90750c4d44d48b9435843492521a96883925246a48348bd13d32c4b96e0b332cb08838b30ab90724a1563488d146488a89665046289b32c4ad0d474a189d12d2c21e48a869204524b75649791b037996494ad02997a0a52822344cc772ac3f88f2862c26285a97a0c62ad2532c32ca997611d23c39a461964cd13065a6648ca187f10e33823c4b9372f48b0b7a4a46cce8479220f2b0a920cb0512f5610bd1752d08d0ab244b30919022665e95a6b82cc174359614745e8479026586b8971c44f8479761ec8b88b0fa1021a4598a5a3a9289294621c2ccad40c474cd)))
(k 9 29 0xa082829196f29e5ad4d524bc97123a09b5248b11d136266266475071dd1b26a45c224a09332e25ac9a9451635a5250b324613a12215a4d8771763788b2c254c53c9728a2669789390e12f49d0d5248e8b522eac846d0724a5b8a30929361dc5685925e54c8e84d8d246c998569ae9d84949da921068387150c53c8d9552864344ed41266184b4917294176528ab12e26c599532c24cc2ec4b91e28c5b8a0a762b48b8a486bab29288d8a52f2524b69075a441c41d494752d1590a650c2ec9989707a294868792a69686111e24a41c938712d4a7896a2e898478525251669381d52535c13623a0e22691825a822469a879256236b488994620e8e97a1122e224e4ec5e85f4bd26aa2861116449360de488b724622e5288b8f224a568aa95f14aa784f5171221a44d48b0d4494d70ab9171251d06b927494b50694cc1bc5f525504494092528791224358923a2c85049b17d41ca08de1d49a89a996154628588fe234438b70bb2cc224a318e9289a8f21ae4585888b0891bc504590d224a5b865a4e1364692f4ec11220d2545c5851d12212e4342791725e23c9394a4cc24a658892d5590cb2364bc9d90d27a5c4c481bd5916e4f4b8a9e23450d170a55049290a16e23a378690ab2be28c4b8872369283795a2448788ea464cc35cb51232f4b5a920f253c8989d10250c568cb1ae2369d92f11d5049590d266282929271c4a1))))
(br 139
(br 101
(br 128
(br 137
(k 8 26 0xbea964f5652aa3145e99f31a14a5a85ea8e24452c62d3d2aa3d8558d215646893a3224ea18aaa7e54cb482b24b8a12acd88bb15250c4ad530da26c6299f2aa2f53908c959142b292b16b256be94330a4fcb49552e254d451670ea232514d49675844697114550c5853f0d214a9c8938ca272a99732565a4711451452454d135179514628a92f628a4094327e66c5e9532e6554b4a762d25f45496543431eb494d4c42ec5a94d2c208d5545a9565142356916d28a3148c95916a2ad530a52bd21)
(k 9 28 0xe69e92149c5cd41244ac8ad9325dc939b346c9f92b14140c8c93925e25e90a8624e4ac3492f0b664c818fa0e61529391a25e28247a6a14746d8308f17628434906282868818ac8c5142a088d3664d4979a33264ac9c9212ac1435ec5f98b2d661ccd9552564eca591b2724bd271d160c90a8a1064d4938a628a18a8d97926a14c5150d2722ad4d0b717656c818c60ab4bc5350d15a2f2a285ba362365149aa862823e8751b24e5310b71434c4a28469435648c993141156938aca56143505830a213240c259611a23a85cd5914c318515431bc286869191121cc8324214f28e558bca864ac9d9830ab4c4c98514d4af14508da8a0765e8690ca4341b5410bf4849b11e1225599324c5642e8c5a324c43192b25e0c6dd93d24224ca6aa62d2958730ee23c5f8ab1062d25150f16954d311692f2cb8b89452725e56d1655544c8a1afa2ae514c993f14520d411a50ab86ea68891324e4505972aa4fd4f13952c28a2b43b85497e988892961123653927e65c4ca06054cb75cd3121e52c50d4114326c44898ad2264bea7a2f443453543564336a19314842fa2d6a588d1594e45652b099365452aa12b5149ca8211e498a93262ad350830835ec2825848daa65cc86886a56054ae6a6a5e156a284c8b710d6d05b9531cc7108d0ec4848108d16e1ccd292160c12e408ab10454c548ae106514909362da10c9e8912aa102ab86ca8a5e41cd391392a443c9316a21e484bd1795042f45a8b70821d90d50c50c499454d53b1792b666c9f93d0d2564a095315640c9598f4645144c55927a69450ca596f30e5f4c993b1522ac6c85b2aa4c44c45853d5cc4c51b1450b69c8dda82b28bc97a2ca8693515905b364bc9192722829a845919515031732f65acb390d2c24eca592b63c2aaa9a42938418730365ac9e93124252cb98631562e64852714f64c1cd0310f156548bc9434640890e2a28e660d352bca5))
(br 138
(k 3 6 0x13a2b4992625648e88d)
(br 108
(k 9 28 0x1c91d133286a291b122214a529a5642320bcb74c44987111b2844645a8892b2504b38a127a9689513214a9585b93a16e9d92512b0a946455c1069e9191268e88909d24493849ac22042dd451615f4b393b2942628ea4a2ce152929322f223a928b5102125244a592b2c22d43b8815344e88d16eac84684694a4aca114126205e5b93b13a9c95603aa62474928b0932232408a12aca187144c13b504a798b23a49c4ed4d21e234b095908d44c9892d25e529254840e6494b71f44ac428730ca514478992265e44a89d1022aca191929a5c50d14128a0b29a95d2e211a4851327614550c9993b2a698844a5a282b38a11351941a4b288925a58497a7a282a687d2b209aa72234ab2326c44885d3126749592f0fa242399310e228aa68b54742748e8a94941cc4f55322650c9908315310660498ab22564cd1d1315c454d612862568ca1a578244929893421f4389412442f29e88d0e234848a620e4958632721444b91308a8e95220c4990d12a3445b8b52425f8b286927644c969bb34a4e4c49711425645589aa4246c3889d0a5534ad)
(br 104
(k 8 26 0x2e29c94d2aa9884ea725155929424879112284c484e932236634bc92b26253d4114149c9e826caf4942724d85d0de1545b87d1425d89e9792b41a4b509b0992bcc497d0a1a1aac89c8c22249e94f2265c4938b521e5480d2a6a4223cbe8752e2504578b50f22a49112f0f65c43c88927249c4f5254b42f21654114a4082a499898ad252879132b28a09211834c4c9927266204a296525a9a8898a196b11e66cbb92724aa28a1a822a4cc8510ba1d42b57d08f1a402f514a7869282a186b25e1442e8951064c4af0488af5655321a16f28aba90f3624e44b89b2e25644cc2d4832dc2d4a91431745050d1452642457d17d44c1dc418912bc09e244732725c4ab92f073564ad29519)
(k 9 26 0x1a49696944c3d95311620c998b72621e414a8e9890bb44d3d0bd17c25c9109b27a5685696a27a24a449561363085e98a27a2341793124a4bcaf18927421e4d8b084cc93ac22621a44996ab284495643ca51334bc2625291a05e4bc9105bd8b23cbd17913a57a064e4a593f112654399752da4f4489592662729392d13a315530911020b65a9532722348f342122528b09932b42a4409568985b8bd2b22a44489d1615e4568ac89d2ad270a91272449b08908f274590bd0ab15a8985f10624c4d8511162dc4eb120e62acaf1a72da55c9595d2e61bca78571454b46109d14a1c41acaf102b888989d2725142b92f0d2624d08b708a5c455848a6a629320ab25e2345b8af13d2b4548450ad274605a109d314565712644e4615f42ac9797d0479335842494a2f2d18388ae1563284897a156348389362bc4682446b17a2343484521e3984898a14a3142f49287516a11e6289705b5f45792f12648835eb08af316c783a0bd2263593905a16a458650b225c2b89b15e389321332acad8912265d42dd6111643c9592f4c425c558452f25f42b92b1262f45b8af0e6c48be8ab18a11e5e8af17628a3a485190a2a864e428a1b56115e9382345788b4c4ca87913a204968c52d64fc4d97d16a574475454ccb88a1b02868584b289993a23a54c9931e13abe89895631e54cc512716c4c4938939322c2a59815e458589098a0652d6f0ab9525bca99813124bd0d0a5302a288e8ab95225c5d9970da4aca19454e490a324b4106b98bca062749c8932864348d9314942744cca912252c9896f0a9434a29670a94ac3a95e30646d3b504a687d)))))
(br 129
(k 9 27 0x49cab12f2ec8f18a48c9a8bd2e61cc9d967132132569192b605f8e6364a99271624cd4344c4bc7d09a95908f244264d927e89866a4e534335412761132ad312b62625d86ca3612642a4a28605491e809452d28d8891323645045e9692ba55ca59772e24d43b87b4644288d2764582c5250a0a4e55c459431264f42c4364a58550f6478894d48c8710b1125264b52445085a8fa214404c517641822c498bb25e1ec9e94b276334a08890fa665251325148da5a17a2c4628a10bd2645da722861562443d91e54c389892c24ecb112e27c499671432ec2c4bf15a1f53110a2f44c939454099514a995a22c5092d156564929152824bc588852bc2b42b49c8af17e2365d85a4ad2365588d9312a424c4ec834bc2ae9ca3280897ab20ee4645fa8211b25e2354f276534b395b10a2b4589133644e92d29418a1262c4990f65f4938cd17d2a44c43788d19a5f93b494528364bf1122543e97b0d649c628970f68d8bb15e09126a928c52622623d9561564289294215252d2f474282465010af4e45f93125a1222bd25236454d1)
(br 93
(k 9 33 0xf21dc499551434f49b484a689c89dad22f4919612564856933218c919271562f42c5390c716449877295010b705896e14d01139454399351230935a49a94122a16239a628d8bf0f614226c850285232ae9c8930e6478534b14b40b520c5e87340442a5e12b050a728d8478b110aa68aba462fd0133426c9c8aba82868504b710a23c9c8fa26a15a334908733264f4a99154ec5e92325a13658426d0d24e2d42dd214c420c770ce1424292f045820c6f16a40a024b49789304848327231c5596e22c499421dca50f625a4785b85d26a1dc3d96110a4e43c8fa2fd5902362ac6394a56a026044d88521a1f45e92d0cd23c8905e8b146cac92d25e2d45b9272a41062b28684d9452021065550d2c45496e1dc978892bc0a1ab29da421dc4994b26a48c2c48d89d9234c4a587726a9c8a91122fc3e8cd2569284ecb74742a4958578832dd1904d47915a2248c8af1524d89a8ba54c4948a95320211a2a50d236164448a191e1ecb10b11022142bd191121ec479530dc26c5889191e464569531544d44b08da824c44688da424b48a9190ca31ca98d208a95a21454a764643b88f15e5fc9685788525a53c5491956c7308d26a3e8b297e688588811014ecc08bd0b25e44ecb491217d0b10b164d3b15963c26d7b2aa1022f5350a549c9295a15a57847b0290892a5a1028c8508c98854ecc092d15e19c3a87d3448691d0af2a513)
(br 85
(k 9 29 0x55ca993b0f60b719a244589352961dc5a9524ec4ed6914d564978af4041522c49b246564b3942246448809062464c9330934648e82465489d31659c508c715e26497919106488a5364232578a919a6044893b2622848e96329a24611d284830fa3345489b2dc5f91b13115a48cb111b127083136b18932dc58841aa62b420c5792216e6684d8cd1dc3649d89148c364bf0cd2a64bc578f68089c858a368a88e93b0d94e49989105331c3e89d18a139364bea4e2b4668af22a5549690a15e26c428ad102334ce90d18a49c4181d4af284589554952b09c9364cc5f9272ce494285591b22bc8ca420b13645089b2e61b29397f2328097124a19c4e88f18a2d4668b10d94744893220452858a621352c4508cd0cd40449850936568515014ec584bc89285b3652d06c9274e45489b18a514aa92d102594529314343646287b2fa5549990d2e24b49888f152494850af152314479315345344e49287513a29449a6a314939190a525a284479b26045791d48513)
(k 9 31 0x13b17326650cad899a9a22aaba6225a55c999434843443b91a2146249309283d8d22e6868c75c4428492fa4f4959421431334d4b110a24d771691315c49112122a24a4c4692662728695b1223154109c9254ec938b12644e463d0d246b28891231411321ed2d2764e4528a11262145695215a0a1314a68589392d29d89c96914d264b7052942a285499a246568428e6a185b1310a148c9387356c48c770b14ac3145b8c619a4985098e2e649c6289115211a504852fd01061d3b13223cdc97d3325954333a11e5f84ed4322a2653907b1fc50cb11392ca9197f2b64ac9a92d24a5149997a031962b19332562f44489927a24d1d11911e080932b288129a0e2534b793913f54cbd1395cc2c9552b42f41815144b93516a5e9329285790616728656a761365089a8529252568c86911a284409b22725888c9790f22244a8911b2534468a5202204328bf16a54cd113924a428132b28bf13e49973276214a684c9a2234628a12a62945893a28a2e636525232988c485a8bd18a2a4b7ab23649c95329a4d442a5a08f1420d21124891910248c2097a4cc4f9360f6418850b13146c839aa613b2b4488d11625f8b50bd24a5784d8bd295210a508105b2843086928a5e8cd0ea2544e94d14a1e4b889a9a22349693b2429c88304848f4044894d1a21ac9d9692e623496880a32494aa95a4d868a6223223cc516a364c709685f9268c8c710656450993162484a693147423a24a2fab59369ca1a8992f)))))
(br 142
(br 108
(br 129
(k 9 30 0x2442be166549224346b89aa4a5349caa21b4711135c42447f2643c8598ea047152ac9711a415b2652529622c870489525282a5252262148c8a521a30824e929195f49ca821521562a43a94714a1c4cb0994ac868534bc28c978fa14a264891132341f4b502a50d27a2e28c98f26a6585aa5e2a29294111a98835ccb90d29e25e9e99616aa688b2ce4e42655118344c4f93b2b6a981ac9292b2724342991316621a458b51391f41f41ac9116a504598821c4a90cb1d4499452fc1ae2d87b27624a898ab17e4ac4584948f1060ec4bc2f1164eca692b1461ec3b8bf0da23491113294b104c95601a4911745a83908a18525132504b69a12e208f2446b9625489592f1562257502c4a94945a8c60ac8b15441c8450ea1a5251516244d5572e211ea08aa099495450a5a6a4ec9792328e5c47114124e48c97a9a16a8c88d2a62956f0990b523c28c938a92561dc5f88b2c4308c78a314a51c910b524c434cb41c13206f49cb5434589230b229455852a6a156468589ae09a956659222a4a11252a24d441d5312324eb786105b2c441c23d2550428a9290724c1bc938f614641c4995144cbd8a5a5e0e69d92b2f44f465923093196548478d214a3f8ab10a10e53cb311229e9c88d08b2fc2c4730b562411a9a9321492cd5f045a624947d0871569384941b8558939664c85889a1e41c8a10c6a488d14a4889297b19614a1bd272da4d416654ab61ae53c93a560fe508428aa24a3a8959620b35ec3a8a10a95b492a620b5294588930ee3184c92741c214938a32fc2cc9293117e3e8838ab23463ca38bf26aafa821ae126a083f96649c958892f51b)
(br 137
(k 9 29 0x869264ac43453cb311ea39a1162136918735442b2869691969893b0a593f2d24ecab26228ca7a6a151316558714f426ca886592e285451b15f423c588891311a4488932fa514bf08f0fe638a285198e57c52c712765e8518289528c91b4944c46114a3021cd21038973264659420e4288bf0a61cc2089d8ab5bcd398b14f4dc2641cb1e162c292113b2fa2c446a1ab6825a5bd512844f054996156469652b6308c78a7ae28d8a88f607d1364c43993d2e60a25789bb1e0a25893b16728c2c4bf16716663ada21a18ec793d17e18c59b5e21a3d828b0a2b290a6616f2faa888f17e2a4c587321a29e38886a3628c3d94534260490b1213246ca98b8a6e31c308a7a422cca297a1462b61c43d855ada514544a2ace6049917d4cc28cbf01f86f2849d94b11e2f49098e2668da6a1a14d45f4b113f2462ded7aa226ae283917a26a8d8a898e5152513324a1c49198f30a4d4be93728a1843d95313729654d71465390a908f0875442a50d28a928a5b220e246c4c94232e3084d5252b2b489594a0a9494b1242464b50a30b7aa24d84797a10abd8479524642bd252561628d8a79392329b828ca131c2c48307332c5f8a896a1364e4c088548507)
(k 9 31 0x19654c24a1f55168c4293f146644b883e8ea27c2a4511120e24c89296a1e5330a1564a4899a420b9a569294906d4e4b10cb54d0d10e18e48865a961532dd2310d16e12635e878b729e60ca109b069434468b72a45f88693535c284ab05984c9361750d1332fc2b69c94526253c26d354942acb50995a4b109b4f45e89e898a4a488b7a5609b53cb788916a29e4393d2564d45ea428d82a4868af859b0223cc19371aea48a346c5594709b4cc2d49293556c26686aa64fc65d2b0bda62a78266b996929261caf94526243d0d0a923cc096f54428e86ab22364cd210991622bc448a14e44d52355c2924c51b2561312668696e4d4ac898a6e4845794b30e16a266869964f4a892312b49448a5e0cb2662fc58937434b88bd12224a9f96924221aa88136a8a1a2440cb434a94c49089b9622f57905bae6494a592726a55ca29212362fcb529e16e2fcc094b26a49c5e8b51e446d3d1514ac91a7605ba665981394ccb8a1aab925112244a292729e4bccb3122f491a3214d16e9992f294a0848941063af22951b2a2146ce88d9ae0e6b3852a4214aa790d14109b07531cbd92746c4f90d29e21c5289126e20c4594215b4e4af16a0e621a16e3989b0a913649b02132878a9a5e51c2829da6e0e60dc38a9616e268548532422851b0a953c54c5794a14a418910b523651835d410ae318548a89225f99608528c790a90bd5045b8bf16a1cc8f0478a089924a1c450850a7251891a421463d8398ee0ee6b8b517e8d8832c507)))
(br 140
(br 76
(br 72
(k 8 21 0xa296a26c518af10649c528a98830fa48cab0f215c2968991e18a9f8658cd4cc25a21c9e8a90721c4128388835bc4996a2bd0305591e314498a50d624aa28818ce24a51835aea10332d472a64dcb308311611e9989314648c3e8584cb2cc4d8cd26e2bd5712504f5145290726e25c49d472921e449822d070f22945189348cbd0a2ac252c4f8af29215e838329261243d84997a15c44ca32de55ca9a1e0fa32c9b8ab86d0fa28c5e8a52caa2a56226638a992b3163152f)
(k 9 27 0x272a989c95631ca289981ba466292b18f1032cc659131ae55862a1a43c3687f0fa24a668bd15e1964ad5328a24a51465b1e31c5110314a1fc5e90f19a2bc5a881a0e23c6390e13321a48c5110e4ac145271393359f5441522f422957113494da98d2562246698f21e1fc438c515141c3c8a2b088196125c4f495a6e1465b883a5e5e444c10e41ca50a2996a394910d63c44d030cb28e93ac20b34cc9698155c2a2659812ea6248793f5c415e8985299622c294458cb24e0514cca926e1b4a296662444c6b161226234b793718ec0a7222611e6589b2f622cad8458ab2b65ec89a0662467c6b29251487855ca94fc9b8b0a56334c0afa14a18a9992b2ae1265aa6a2c22d43b89321e4dc32d132565bc4192e17d40c2d423d3344c9f8584ab4ac638a2a1e21e9ba4a2e62d431c81a4a918a597b26620e9c92b1364dc14a818d72ac668c71233145e4266348c54e4a892b434a4a82133544ab92b2c2314b710d26e2ac95847a0e978c226a2cc928690fa26c49c9297a4f4435070b524ab785aa5612523d230510ce1f44990751406132c4185b23c3c87f1365289719a11317a2d452a8a14a868c0a8e57854d512821e41ae44d510fa50444cb32d2094a910321a528578cb15c4b8cd4e44352f065a1a5b858491af2504838b529e2dc9792b28e25e8693328c25c8785725648c86a6e13744cda98912e4cc54caba1e4342469c847a0e5849a92512e44d035c471))
(k 9 24 0x184ab1bcba98f0e64ac0ca92a4612c09cb326e43c32d0d0954c42449355c5986f26e4d4bc92b2265ecb48819224c48789293911e998599264688390f4bc1a46596e26e0de4787d25e4c454cb7126342868e215623c1450d1264dc4494658422c15e2ac2725596699899b0e157434b0a6e26ebd86b20e658c18fa26250483a9e11332c585332464ac910fe43c594bc8890fa21c268bb2461e4958479070fa3889328c1f487a5e0cb23c584ab0f24cc9790f0a0ac286810a5a24cb50610825b94a05596611e5d8c540c5a96526258495869459a7244c5a8650a50b544c838e2494cb25e2dc495370b543c2ac3ea921512245b8690fa9688a20e2de114389532725f43287b10e81841c5652540ca489b58423c932622261a4b31074dc5792b08f0a5151494a99072ac45896889a6652ca484518a24a30899a6263c9392b5844953732c4cc92a1e1372ad2f0a319625e109792b21f4a498120e868435332f24f43594b2722d49297115641cb717432c49c2c228a66116918b7b3a1ec40c931272c2928871252ec4b91e26c48d37133104978b721e0cb4cc4b86b14b4945aa264acbd))
(k 9 31 0x46c2f28d801ae241c288de3144e53516e4bc9392b25a11b5e4868892d44281362cc792fa48c9aa364bc2262368191e152b6826c92a36519471254bc31489a72146af89282d49da36898a325e4dd354c42768d96e0b544c890a315620c458b73024bc918899232ec9392b41cb101529194b2d25891e44c9e83924e4ec958899465c44292f20e0a141c5b9252d465aa229e4e4a89272ae2dc9788b2460bf10344c96889a1a9895310352c9f97928a49c9b8b309b41c4592b16e58ab20b12ae8d890a26276bd89ca6a152a888992135c2c4af11b1424488d99a17a65892ab22424889c90a52c9384996e24a81859a5e99841c892ae4bc2dcb521a4e49392b13921a6fc959a325a4d4ac95132a55c9785aa0eb497d17548d8902dc458b32c4d897910a40d310b74e48989120e0a26592f45417411b494c78b71665643783b9365888da6e9888dac262427640d4f19a55c5e94b25e9c92727a14622d0705d8931565a8b316e6249c8c711226c9e93748c46c8502dc9c9372c49a8c517ace9271222149e9074544848198910a2252b11532d490ab1632a631c4287346c2ad3b1662929889314a51cbc8bf1374ec5b9571964c4428cd18a8d92b2d22a4a8a1a046d392c4a893524e4f48aa4223654976196ac811e2ae5589c96254496a0e5b41254929a1628d8bf1664ad2127a9185a495989484389b129a58491083a9a5a94b0b14cc315250ad96d2a4378a521a2aca994d2925eca59770f64ec9993f28e59ca795925681a820a329224a5b95911b266868c725e9887920e2144489319616632c929332962a4b543c3e899)))
(br 151
(br 128
(br 102
(k 5 20 0x812322dc8d94f272a094d25635c1b93b18a2bc879522ec4295911241c568b1)
(br 104
(k 7 20 0x40a4e1028c9210ca40c548af0a29029594d0f61d5432dc9d9962244087b0ee53c478b513e868938af2c4514658a329a4349597615e4985da464dc1322a4a50f64d4a58bb22a464879232cc1665798e2761665b92726e4ac5895b0f62ed1b)
(br 90
(k 8 30 0x528a940ca48a08d92cc3d9530a693854ae24dc6288916228c294b70991dd1b10607746d3b1755645652110d196264a08bd50c56852a6a09940c4994109327c3b8c714610349cab41c1b2529592764dca594918a5449a9072422f52b0ab2a64849f96f13d46caca320771665289f2a65ac5e89310d28cc994b16287859883a0612c588bd2362b4b18b70b32ecac94318e24c51852a564dd230ab09343432d031462cc5e92318e5785182ccab2a648c4b93b1021325e8bb0d914254ca30a33151b1414345c5212b22329a8ca90d43c27ca9a0e15348c8312150c1563188317a52c278418ee2869f8a0a762428396b11b28a8785596616b4ed0d32cd7)
(k 9 32 0x50d152c24e4bf9492b614b2451920e24e5786590716e43852a1a5c43b8931191431cc3390735c878558b713e9d93708c8bd2ae524b30d72149d9711268d88a9032c46389186ba364eca3086a8a46d2b0bb0a5264498a327a2b45b89aa2a09e8a52725a4bda360fa8a99624c5197a24ea193706ba369d88da8a22a35cad97b2b250c9d9372bc2650d18e2c45642bc994ac31c65d155c42366b9431652ec95a324854f09ca569886b8cb3164d4ac93710631ca194520e4ad4d0b189346c818b310748c5b859a322369d8af13b4dc6381ae8d9528682953b4ac4e42dd1b25a5449a89120e49d4502a52b4ec4794b12220c8388da061429394323248c5146c8852b631c9b851a365989f98a0a52aca90e65249b95f2a2464a288d91a4d42587b2cc1b89710624c1668d9272324d4578731265accb11e4fc4f94327641cd72642945486ba3649c91854a325d8528294a946ca28d915e49c248c52924d53112b12b196818528732d621c3d8bd02a477294b31261529881dcb32ae1fc98a462f69b8c70a52dc2625ba568d840ccb41c2728d90d10e2a4bb0bb157196598b718a56ca192b0e22bc639374646103e8a30a34e4a90a32042f5690a156449d190614c41f4af11b1664c89d9621312bd0345541))))
(br 140
(k 8 28 0x24c3645289f852a1a4c8b70b75044784789945443cbd10f4cc435272cc8389c8a18869061a25187311a24cb0a964dc4dd4311a544869210c24c426448a366ba1e16a265411412364389caa605d4c4929591328a8a58a08d126252c5b92116aa18a549c2d489135166494529b20b535d071350a95044894b2a22f683852aa621a8d8518b711e2cd592423453312513241c5293153c23c8392b2365b4449370a6126879211465e99611b49d231413344b49a835c9315e32cad937099292a784c91a5648a94b24e0ee83a8220e9186b8839524cc95aa22460ea8690226e4ac8d941166294910a54c42b2245072246c9212ac1a22d491a821d4938ad24a2f46688912341cbb)
(k 9 30 0x102869330aa1a46884c90e5c4a09b220c2ac9310d0e62aca30a348c5886c8b111a21cb310d2ec24658a62032d07564a29329e817d534428cb1021c4b4971364d746c4946892715632d1506b9964546388f15653c839651315244687310f264a096d28a46d350af09912b43491886a624f48a88d3443985894f3648d93540c40c15e8694136491893a2a43c8d93109935c468a7a6a2ec558fa0af41c8690f2da1f4b28434cb1026c8869071023a91b05895e8a857a6a96858899093a6a53c9d9592925144694d3449984191541c2cc4c51540c48c8396a22a55850a364888197a055d312a48796910328cb593b0a90aeab2878972e2664b087129a184cb2aa2644c5451654b4939a24cc448bb15652811532d0d0ac94a9594927a6884695616154c5189f18e53d071761a229a365592362ac5da0635c2b2938a6a564dc3451b1321cc558d70b3364b118a54434483ae25942bc8a87311e5145593714546ca59332a23146ba820af3448a9711ae524a593d2ca5352d0cb4d45e9234e41252bca10ac8b325a68861294408659ae1e41594ecb494917a4b46b97623cb110f2242f4658b12443453513b162294489560cb2944392726a2f4d913148c3445152b17a5c49a96927228aa08d929e294294cb41c32c8696d26a55c968bd10d5243d9930a52cc35cb10b12445353b2862d492a6604791a2dd0d17a4d51b4844949590f24624a434ae8a52d248cac92b40ccd)))
(br 128
(br 141
(br 107
(k 7 27 0x15303316a1c49c8bd22a554a485e91e1cd6517e2ca234bb11928c272604488a32648a96218a988528ab10a13254caaa4e51c50877244b30be0ee9d8428a62da4384297e1424789c8d916c13c3b8b31622fc838731fc58ca1aae17e66847a621361fc4c87310a54c6f0969565a8b68ce1022da4c931276464a30491272645193b20e818588b50bd1c455d4308f49c9c9372325da820119572a640ca18731464c8ab19ac392d24251c8793126e2ed4d)
(k 9 29 0xbf0e2a0841d4116a2dc2d4bf112464a515a14a524568c511a1e48f1371f441c9c94334440cbd2ba14a1f45e85185d91a152588588c7294214bd22c50cae879112278a093158c41d390bf1744f43e8a52c6312152a1a823882a45d9895045c56f0f24e48f0af95733eb99a91b25ac5ed0728e1574c5631572be36452ab65b8588a53445745e4c4aea52450cd10f22f49096b052a6250c6894920e9691511258d950a184788d5748b16631cb1b1608d22c41cb12722866888f2c6c091915d143504b18239a223cbf9192b6b68a195a4d817a249220629493121b48f26c468670b12ac8b08f1f40b6c49752d4438b31b20fe26cb7058a062843894a67456c5b9074e42d4525070b52725e94317441cd115a34617a5986f1752acd084d916282408a0949624504c4b1a56c26d5d214166548730d21249c88926e50c4288d1422ac2f49b2ed2704889b962a0896a0e1528c8a68f2174244851122d69c87d15a668bd14a55caf97908f604b685ea86234c48179272dc8b0fa0ae8c54dcaf94749ca595715a6258f0ab97a3b8b518e1b236e2d5372cccd862aa618a2d4528c72a617a2caa19664884d8bd8a08d111a59a9223cc799b3125fc1dd0718e54d630a092d524508b6a862865b85991e10ea98770b2a828384d9564e45a96217b5945a8d12baad8588bd96eb885b84d9b7504969395340b328e5e5652a65752740c50c9309b18a2ac3989106a21c2c88912a11c5087d28c99))
(br 131
(k 9 30 0x15708b24223d531532ac5882f2424dc428ad1531e42389b245270be2a2206214ab0d243c8c921272c583189c8ab13e4ec5da061161184c9365289d95757415322c3e8ad2441dc9b16e43c5d8d92423984c88b16b23ca593929a43cae9572425b42ac4dade116a98908e63657d02d53b2425d8ad16e2644890e0a522cd11530244992945095616a568b99622ec2ecd12ba21ca690624c294a090328609f5055721e574b39492725185294126e282224a312b1161dc2846d206664a18a3264388ad1260c52acb50a0956b78938b12ec2b4d12bc23c9cac61561561523b92d4d42d8631062ec4d4650ab5345e8aeab21564984e4a9956a082bc9911e3984788526cb1841a066b8c710f0a32ec4285098e4646c87925a254628558a52b25ec6c99b15a2f40d22329e89aaf250d6513e6385753933613693a6e1565185086398a364570730d92bc8d0a518a2f5530b78a531c13e1a44392b27657c3293529a2049b2f4499a74b44193213953428d352c42ba534c7112364548911024ecca9712aa5ac1324684caa615c54a6a20c5d92d242308518a916f4b4624bb0a92f41989a912364908b28a31768c96a15e27c469432762b45f8b10d64dc2bcbb3451312d29a2c4cd)
(k 9 34 0x1323645895d0fa4f44287f1cc90a860a12b436457423cad0a62deb58410fa17a52a726385691a55427cc517e2c41ac2f8490da19c3b8870f22a41cc969322f4588398c710e0d221c4aad65343e8a18ce1325e92113e2343f8b14e42648f2cc50c8144c2849c8de2266b8cd2624ec4d45888f1214e4bb02326387d17a5745f8af1521fc959214e41d8651022ec46a263349893b13e4984c96a55c2b23442645e8c50de2fc2f92b54c4dc731b21e4498a12762ec448d12564692d0bd5d47d0bd5b42f4aea9a204344b144c16626c9931c1b24dc9f94d1022c4992762bcb688318e4ac4a92227654c9589593b15c408bd17652854c638e62c4b692b58c15cb511e1434dc9d88f35c4655710f4c4166688b117a11c5088f2625694626245851a82115334878af24224243ca689915e2d4a51214c49d96e04c9aea988b1664ad0301b231c95aca1b22855d07f2ce4dd8709a9b2bf859aa62264f85794607e28ca4877314214d70a34ec2bd4126414c5185d0ce2ec5f8c510a26c5291a23c988cd1192b4364b713b18e2b4af8bf11e35ca393716e335154e426457962272458811222622b5032422d4ab)))
(br 140
(k 9 34 0x46caba8226c9995915e0ab49c5d9032ae3342e8a0ae2838839221035648109328c2d51308d2b441c9a88997a9281fc07f095272d4468ac9520c249857946838a09664ac14540cd716a4d49ba4a26c40cc50a531c4e4ac95a0a518e28d4115a1265aa3616641c35c498832a241ca532a4dc9592515a10717d3513631c7105e5412bcb70c716a4ac5b902102282818713224ac3989309b2b45784d96e28259849a4a4e41c8890b3544bd11b1020fc41869126a184893533446d432fa5e4b794b27e5acb385045b8af2ccbd2a25652717316c6388324a4e4ab87712640c5188126a4ad1508a99ab88244a989f15a838c716a544514af10624cb381085786e294ab93f10646c4789318e56c568b7141104b895609d2bc3b8bd1265c4439372b6ac85599a2cc95ada13925624441c69342126b8aca2a6b98598ee2344f854a4a36256c4d8ac848ad6a28a598e09126c8f05188a4989ca561261c46509141cbd0bc926126838c21652e2234910839225e92527257535083925245891028993248414a2ac9988d88b28ca39672568189326e544ae9592862bc5ba620d624c6390310223ca088b16a2fc50ca088128c9b94908184c96b26a57a8a2a45a88f26e15e639270a915e4594941c15e9aa562722b49b13918e2051507529240c4786928a5d85792717e4ac4d8812dc4d4a09374942e65294946c2bc81aae26a16e9ca62688a09312721a44f8bf0e249c468bd026c1c9462f4a512252c9385d0a52b4b38519ae1c4b8a0e0835944994b2e226c3a88111a2ac5747144c2b4a095d0e227c4d8af2662dc68868a869a8518bd494d9)
(k 9 29 0x3641664d92b0b352c66ab222cb11262ec1572c5592924e4838b726220e2c498a9a6884f971132624459572b62ec8397d3321f46b8cd2929a868a8220e0b3234a6a26334c71132a444ca890f16e5e82a51323c365370b52ec71604469a224c5052d0af5242d4d726217644c939310962f4a48c39aea18294969a235851922143142b686518a2f495a760bf44c850d128216ca496b0d628a509590fe31448aae14325a8987110a5245e88126c058a72254969070ea1a4359a2899411bc28c508af22c25a8997110255c5e8b52826c82b23994687844c578853449c8d72922f4308b524e504ab9661492b22244696b2ec5e86f14a44c9e89116e3445993123c41c43ca50684a8a9a18e6c92726e274838713443f88944c4097117a5693348413316e3649596b1129c89115a55c4593b16a9094929a26411e2ec8989141c4cd49276364564a8a4a2245a88b13212544d2d19a58851952125364549750fa534a988514a9895621e2725042b64dc5e94a2f2a094327a52545484494a08911265ec3b8bb1565cc9b8a54ec2b4b78791525e4409952e266c4988d10a1f49995d14a988838b125a504d119a49d1b2ca09aa36488a48548b126aa092d13e4d9512ca55c958a4a4a132b8816220c349214ec599a2578a1a2615a28c33a89962554a493d26e1132c45f86b2f25249eae2214928b711e46c4a9212829c8689022d64685b97a5646b8cd45411b0e65fc5aa8a6c86c93a5ecb68c51594d415a58a622623656f0122b79624f4998a12fa5149c93f20e2245e8994948f02449a962989562de9686ba5628a578a524e54d03))))))))
(br 133
(br 91
(br 102
(br 140
(br 101
(k 8 27 0x9682c87f5cc878a895a398a092a25d291292341cc3b17915c62d6d0a719450d1b0a50852644d98e0a25583593a11a21e20cab92b2a631c368ab12e274994d409928294a86574bc90f25a308a186b2fe135264ce97526641c9292d20c3d8970ad4bc5a56f06b43c8d89d2a42369a9af25e194a892b0a19524e84e98e164ce8e20ab1fc4183869490629c2390f26a1b4639a22744a88712e59807f3453f09950496947564208b313625c4e8950a52a4c08528d21c50d0c7314504a7a8a1062a24a45453d25625d3f09941c8b94f0ab2cc5052521e8e8a782353513554c1d50d12a689450c24a4790a98aea7e294b49812ee0d650d352a24b4a296d07f474126b6a1a4c88aab20470d64c8f22cd61)
(k 9 42 0x45d1d03aa5246c979173025b42cd2922e48c8793d474ae8185295843287301ac6155cab0a746c9794330445cc510f4942485904d8ba1e45386222e2086f1160ca4f8a18a2428498d225c22a3a8fa22e388609a232a5685992a2824e84345d05d24a5585cc8d89e51c5595325e31c3053f21e1fc14e2e8a210f15645d591ac9314f104514d68c21820bea7b2a1c450c54c6390d25649a822de05f0fe5ac93159574a996309b67c56aae10c22ea78e6136ca8aba36b384bc14555c9b30251c8795932a5ac9788694ea787f2a631c93246c483585cc3a86b24c39982106208712d648c928590de43c6289f474083504931a426c8b14356c99042a522e66087d18a46c4e824c62aaeae81ca8a5a4b691523a0b34748d82cd732361d44e8a724c8a84fd453025444c963574b68c209b14e498608d62d8491250832645909915718e58cbc8613025d4b687d0e645c931a4304710c11e48d04a56155cac9811593442e4710d21a29291b2869682aead9324bc565430ad53c266514be94313a4a5574ac434b311d1c453c3091723a3484d8f25281435cc4188712e1fc459264c95b09a1044e853c8e9322746284b4612e42095b09b030926434a725a24a474968661449195d55cb681d551564850931a425a604cca52574a886d2d20c4ac851082314b689515a5982082e810694a4a26c93302264d1099614be84caea5b48e91512a3148d0a5a3a50c31d5911a3c8a189696638ae213247468a0e2ee26c55ca789f94f2ac3890f25e46cbc94318e4984d18a136134a513a9a850c4690643c9a8590fa56c4582ac8d2cc0d24b44bc8d0f2164a187d4a44e96108d50487ab212408b234439661648b8994741e44e87b1161944a88d2c61f44186f0921fca720e294a9))
(br 150
(k 6 21 0x35ab2928b32765549a8a52862a4b693f1551722cd731e4a70fe31cb49472ee2ccd112954413e94a661573454312960454452ada2b283894a4e8693d15928245cbb93f24e4ecb7a5643ca291d)
(br 88
(k 8 27 0x4548b28a564568a18b626ca79512b64ac0239363988b12e1643887b16c4f27e4bc8788a8a71521665344e87926a574b194516620d4f1a22045cc91a565bcbc9671734344354302b27c87a4a24a9d84095a45c4586e4792364342f90f13b1cc458ad29c09e4d9321022b4598991b42cc9f9170611fc4f89b21e22d814a4152418b90e26848b89b0da29c26c992664d54124c0fe2a48696309b28a5bc9d8a713e4fc8788d2f2ab92667c248b99320b34954d12b25c1951b0b28e8418264398a1936234931761a4434650829489488e1c42c8c516660907)
(br 104
(k 9 26 0x33a102499234a4358cb24e5b4a384ca7a3322ae60969152a084d53d246c082648128e3e8a0ae20521265c90f0fe21c2c88b19617232c418c1205290e612653927053a529d85714331c13e22a7a14e1149e8b24c840a6a1294ed5506b15750c43c4c99649c9d85914e568791292a422c4ac4ec204931761849ea86164831a45441fc32c4c89b53c29d2f18f43c29c9f4a48d49404990629e29e4991a0ca5694b0e627c91846a1e31d251361d4494b90fa49d292da5989584993614f4ecb90e21523e95b0f209b24c3d95b0de4bc3f8bb116428cb14e0f22149787f07527e1fc419260ea348999150754a49399613e6e47d1150755057102d4942ae4984da760fe4fccb13f45c4fd4b1732864ac65a662969791b13b2a28a9271744cc4f9a125e4948a979125564452642a452cc124e59a1a00c89955c4a493996428711526044a5512d20fe2d89b29450caca0e0a096b0be584b992f5452b2a612b282624b593b0c150c2969d9434fc53c4f01a48324c7f059aaec38428de2fe6bccb4349396310d2e649c5d95d12a2b4b1a5e9490f2464d48388d29a4f565)
(k 9 31 0x32e1732764d92f2642044d0d61fc24d6b0922a4234b311d11a34829c24d431361b90629e2142644087d0ea1b44692326a4cc9325e1a42113b4ac434a794d2c29f8bb09308b13e104ab88520c0c22ce4fc6394510640aae27c4586f02390d53d3b26c55c58d4f2e622c3e86f1064bc3f95606150c04f24c61474a7151069494b30a70a724c1d48693d2ac598a2115584aa815ca091a254568a55449f8b0afa2828683592e5e4174418a711a10d0f2b086b264bc926141494a198133a2e45688eac25657109e8feb48ab8cb05f4ac1ac7f2044fc29d334ec1ac3486532e21ab994b29a53c539232862cc568592f24f4490990932042ca1e5484d89f10643c97813c4aaae53c868430e6428538830fc474b30b31d42564ec4086f10e25cab1a414e9d8731065d81cc5b1768a84ad0d14b06d494b338654c87993246514495630d610d2e44a92f1324ac359455cc2cc51459ace04d2e4694f453c9597327a27d3b05990f28a4d49d88353c7d091a564bc9a90f28243515013640a1a1322783d53c979c113e58cac9251335349a93d28aa18b18a792526c9eaf2499829489784da362869996324e48c5d9591661d49e824d5725e534b48a709995310d20d4f166608a921e48caa86922a2b457499849854ac22c25cafa5545696b12e43cc88569634bca69234ac2649590d0fa5bcaa94f25eb985c933126d7ae62544e957434c0849082534304852967345455553c568868992e6b099104c9264cca90c25e49ea860c20fe409961263826a4aa97926c548a70d232c3595d23625eb98b32464ccc896324e514a693d505290c12345044086109a5284a4934d44ac428e2b2907)))))
(br 92
(br 140
(br 142
(k 9 31 0x9988b8f2264628bd2c22c2459712fea589f28e62ca992d0790c24f4969414ccb192327e64d571574ac5bc9998e1fc518266599821f4458d90694c153cc397107f584459261573057514a31c2ccbd04d926bf85cd570deb58a794648c968279610be4b45187f0de1c4459c936e504b7a5609e9335cd5745c8511727e2cc21c409821944f8a512b2f42143896122ca90a091755c27e60a5652c5ad2d56c24c598e610f24c9705987e5444c90f22e514959330932525cc3aac206d1363149909e90a4789f1466083086212b32e314851043647103096631420c4787f30424c4c8ea3e85acd9252348518412f46c4b88f20de43c16323d6731e56c2988b3463149584990658452d330792f4b89b7146a79020815049e8c12c243cac8830d91a4b88b88c113e999529284282f40c15cd6722e4988352ca9a9e1bc3f8478d627c4cdb71460ba1ac3086f2a43050f2b62968685cc8790a22c5189f152598b29571065a4d298a18a56ccb90d2ce4cd3f09f93317ad29734ac9694e09327a608813165c4628439b227a5e8a294b48cb2853a5a43507)
(br 172
(k 9 34 0x45d650fa11e1b85b15714ea78ab8de0469f81ac991fc4b90f0b331c8692d083902132a094620c134879160d61021f41cc16d3f25e5bc17ca318e2cca288308a90a4f50f11e4c8408fe14e14e39a2e12f27e4949925cc10ca2b44e86083a94e3c883ae228254883a5a49841c59ca18e64990d06088124c8f14e12429c7909f20c5988b0da2b44e8a914a28841d811a42ca429670948b2b26a894b21ea19b127e362544c996736a31c4785952b2e259cc692f27e4f52955c28639ad21e42144d87327ec084d98324aa0853d575bc1e46908f106548132428835943f9690e6604b9811c851461fc39a4a25e548792cc62c99ada2ae52c5496f0f24fcc0a1a0a59664fc3f9324ac4bdb12d21cc3c8a94b40ea10d12f5955124c990d21345493f41c50c8393321e4fc979b125a1441c93d1432966149f8aba1a4bc958ad27a9489681a25a1e8ab92d0fa145812d225a3491704a529a20a20ab1661ad2529e4cc418512da1bc9ea1e1fc519450ba31c3298227c4586d0d24c84913a2b42cc7908a982c18a92e24b44f42a52525e41ca19650a92b4c4975175504a38793026886089aa48075156608832149900222c3689f13a25c519452d21e42892d314085494c683115a674b090d2665143492d204ca97129227521)
(br 150
(k 4 11 0x13322d4321e4fc959b15acab89f94e45c92921)
(br 164
(k 7 24 0x24ca0a9e24d4f0fa4545192b604a896118e948d917a5f4ba96d1415c49780a2484bd06089b1a2274cf8ea6f4a289917a948c08bd0d26244e92128ece83098aa78609212825dd7d4942cea08992464bd0712943414b2564ccde9452364543ca9e4f4c89710c1505291412f4305632da34483923594265850bd256434599522d64cd43)
(br 98
(k 6 24 0x16124252c8a85f2464fc9792b0d61448b9650d91252049fa9e194358512c248cbd2ca4ac97933504214a71432cc4f8539462e24bcb594b22a144b1965302bb8a19061023647d13d1252047913a1462f41888f0a220499)
(br 134
(k 7 31 0xa924c4c97124c959830be1e4de90aa18b2b5254c5c58f38a5ac5c52f34214eca9b13126044cd3f0a91431514ccd098920452afa085545154a48391b03f8a3304248a93326048d93f0d26c495a825d4a28a0ada484504c7)
(k 9 31 0x136949212a64fc28875029c6155cb488724243cb78832ceb39a24993f11643c3786890621ca990a10a504730931e4a38ad13f2ac214a313a25c4704d8b695907014e4cd29304b79210e249859c4f22e1bc9085326c398408f24fc568a913f2644e89711647807524cc14a42884291651c518310f225c5489d2cc1844590f0fe5d43c9693022a4569211a412b5954322e5f42692f15725e408b2a961a487895aea51c8d9332a64fc908fa081544a39952e6484a512514a36e634958478fa266598a198f282b8850cb3aae504958d22c25297d02f9065051721e9495304cd6555ccc86535e21ca9a361415c52f12b282ba8a0a0e2ce9093f3642946cada0a1860aae40a522cc4b91b0d21669795328e4f490a2a0790fe5b49789722e2669087327e47825d431b21cc3aa4a12112e1cc4ca860bc439630be63c9f8930459250720a42e8312c217c4844550c4993f0e242820a2e242b69360da41c9984791653814c810e20a74a49b20e3629092f4544cc1fc932ac10a2fa5614e1b4998908f2264189660389262ac8f2a422c39899242242498711663e8999410be1fc8b9612a6594b692f22a027a6654c8f2a49f92b14421ea196d2c2504b28598be62c4993315241c50d670fe4fc958ab28cbd0bd28630a54ca0a522869193f1414ac13e23cd927e51ca986c9262ce50cc713a2ac494a30408e64189496629c1434a4732ca55c0fa4589e5d42f4ad0a75f4364a50bd1fd5160417a4088314a24c569750e2594972660a728231d2928e48c9990f46c36425cbd41c0934a48116b495c906c9571b136ed7a824f44e88398e7045acad33a50c53849a2e90894883859c8113a6ca8229441d232864f49990f52c204a594317a2564c91b26643c9f9215841cc8793f0948fa0931f44cace1944d95b20e0ba2649ea864086d30545)))))))
(br 144
(br 131
(k 7 23 0x1a70855349e98f1b93646298f14629c364a10a75cd4127a8e9150c560426d2714d5640e66cb060b408f22c1fa8224e9983654148cb4821cd90ea4cc93ae6136508a18a106224c4594629cb109f9232368e98e30614622d4d344142a08dca3a4cc538d12e663c8693d2942924795617d12e1562049289f11e1c541142498c70470a64584b93629e29c9794648c505272665e88d94725624c4f92f27e60c1cca7106116a1855a663452d)
(br 149
(k 8 26 0x43c5a45e88e8294975342d21a514aaa9e12f2fad9a4a3663584549394f6ccd11274cc49497a822520bd53425d2f0a14fc5596751450438a822c4d296112943d8112955cc78a6a76282628a12924554f0bd0832cc528a12464289293b5f44e84bd2531c2de3995314a938a096729e2851d19324e9989d8a6a9e688c203e97d1850f10617c3791d27e2e668887a5a4bc5089d2b228c5ccc129c0529b234a409575354f2de106928528d629a2f892a5e4cc22c55c853445042b4b121c4b4a714d5f44bc8798e30453c53a3acc85584cca095620cb590a22c688b5b024941fca094d49c504c519350c2f4a49512d6474b095734aa789488345450d6f13f48c29453d2543c1a2c99154bd7f)
(k 9 27 0x11e2aa3143149750c0da39804f50434a9eb796125e514564971434ec23d1736499825ca12766296228a12e4ec998b32c571025d6f2fa58a2a06e23cc104994326c9d90a12d1265894e136638db8c50c50478b33154336a584498b4aa228e1a46cb2a29c3ea9e2aad09491435f45151725e17750c8522a11e19950c073315991b2534d491b2043f8b302d936388388fa2a2a28a1146a789f14f4bd4114d4cc12e108ab25e9d97a1174744ed5729a22ea68b327e27c51897142174bd15a584be853982495a50974a418414e59c932aa66c3486f1464cc5092569417a25d7345c495151173154f0b9a821d4d596b2a6252a693b27ea18bf93f04a45ca1b2623a11ea78a12ae2cc998a32944a52d08d94e4a40ae314a996b0fe5244ea821256dc8dae218a116a18931665249d89d53415cad1a12940a5664d48a72f44d93b2922757553cb08a1afa11641b0211e43c9298e0d2214969c936e5f4d287f1660e453c498ad2c6949a229e24a2e2a19172522958113a17a63892ab6087afa5eaae474b08c15153d0458b32f4a9883045962ac810223c5389d1169296338a5d441a82524999532c2a789d9a22948e9290bd1634f4ac93b0d95f4a9933534918a49829380fa1a44088e2854f2aa13b3054325a182b9862ab6182454a685a274284b105988e3a84088510426c2388f09289e1696d14d47450d3312555cd90d91934cc928a728230426c851422ad9904f29e1143648b12624a5584994ebf88e98e0ac9b25888f126136428a715549cd10544d115153c8524e25c558a12950d)))
(br 108
(br 82
(k 5 15 0x142a8a9e1fcab8ab23645c9496b1411ac1cc8f0a92cc535692b211e3e933)
(br 134
(k 9 23 0x1cd4b10e24aa693f25e49d5905d5145cd1d1595c456454493b0696852d2523a4bcb89175f4565551515944ac5c5335a49b0fe1064f86f25e1b72048f14b4fc13628c813444ac689662de25c4e95529658822d430e68b84ed57714969a1042a9e59cdb9932562cc54a66095a9e99a3a29a93a520ab9624188b03ca962b26887d08e22cb31362ac6549591d28aa788eae2594b484f8ab89f2cc378ab0b34bc9d83e8d125e4ec95a7e296b58a788b26c968a7a4e68423d1d4a44ac22d4345daf12714d474969252f25a455b3254495a9a164b29691421b4bc8c50aa3044287d2364bcaa94525a162b8ada2b22a28e86f2a620cc99430933445199914b60cbe92708b4cc5456512d0f25a44292f5c50704f25e0d14fc55d4b3226846853314f49d2914f4742865649796b4a4de9812ea12952c6887328e25cc1ad25548dae210256455969182554a68720b12864bdaf56c2b24cd2913a61c39927276312aaa5624a22d071276644756d05d0e2594b4a5a0b32c4b887d156a28d2026d7312e52cb688b1e45089394b09d13c752c4548850fa30549)
(br 148
(k 8 28 0x29e6142de2988314b344558652460614744ea1e08f5654322e1175649f2c62b243d2b06b1063785052b2e6584bf9174bc5689b22cd68acb1e2f46bd8507e4bc3f85f12631e59cd789e116bd84988362c59d6303f91655c49963346a182ca560fe5181264ccc128a3c94111d0ca1544d8a4ac24bca086d09b1d44e9332c44ac6090a07522d5102e8c25e80fe4292650c9792b21e1cc519a25985154b34a50d5503b08e0b49793309e1446f12b1462de25ca08a323a04414c8f0830c43484b9825989d1f450456849962274b092f0fa25c2f92b3068ba9e32a0d12148f15628c2048ea560ba3e8689662b44e82091d1c45046112b584a482054f2f4a91431414acaa8472964cc4fa7692927)
(k 9 26 0x6f1468395b18224c5586b10620e1b841d671424b4939232a62ad3f166a090f12b2925454f12746c41c7912d56424c8f14f55c17d172660a5a9e46c0e6a787f2365892b2a24b44ed4517321c554479752ac5fc429460ca9184e86d2cc4eca9504bb8be96f2766744987f2ee4b4a194514525d4918515b29ec2a965bca28b7ace588691070732c4a1a7628a1e852cb125c28a094b321c25e5054b29a4ed7b0a696f5fd2b33225e53cab1432f64ac8517d2a55908f0930fe09f5348f34e60c368971674ecb10a30750d128ca29621c43086f0fa2148302d1a4438ab1742861d4a8a9e162ac93b0d11629794b21e28226c8f09b162282a193e2ce63ac60a68f25ac6287d0de0d120c7325ec19550b369c27d632661365586b14d0b35043786b1066645591e1628384da769385490f07f5ac4f8a093323c4385484291e598598fa0415054904d91e508598b993323cb11450b188b23d410ca4ac51a0e14532ad08f213e9da3a25e1024794324e2cc9d9071751841522992b20e48c26ca302112e23c4d8a324e5982514325e2089f5043c97a0835042b22c422c6d0e62b54f23c58d610833442f96b014c832fe1fc8789f0be1ad7328e194cb8792765e51d45d25))))
(br 150
(k 7 30 0x14d544056995545250440224293325e52ca992708790a59aa2ac8ba4ecbc9650a30e49913f1165886109910a5283f941134494690b2a768a8429522ae152a19710c25a45697f2d646cb094d292565290869325048d8ad2c24f4a4ada688c50ea5148e8bd)
(br 104
(k 9 33 0x45d43494c996329a4ac9188704cd4f07329c978a8a961843e86e0942644d93d55ca68832f654c95a9e4bc5b0834fc1f5690831fc5689f05d11e2b4a90f211e6392656c10f26c10c26c832661fcada9e21d5722c14d494992de27c3e9432c248c6391b41c10ab186f15a43ca593f0fa434c193d2f25a424ca945421a8a88b2c25348d97b20e5a44f93327a14322cb183105b3049996f15a1852509f126638608c713e9790f0f22a53b14f05f21e9d92f09290a10aa094e22a3f89324615926439a5622a8389d9151345494624a0110fa2b234845332428250724f43f874c832a4c9842b0214429c4989b1d4aa86112b45426aae1e4b3027d3b33652c9f89b322a19472f22fa152ac9414ac4ed5b189554c096129a4cc25622a418b4a962ccb98d8a9a28c978a94a456947040aae50ca69812d22a4a392b2eaa096120ea79632464f565086aa2b6883894915282b2a4e25214d252252a58a5b024ec3f9322523584c86208228d5114b0e45bc5103f14e308a7a2a11b4ed4317349c01d53c992b249c358b30aa0e5410830ca54824c992b43ca4a5b4aa84d2caa4861d652e641ca388f1574ecb791b13b4cc4a54b22e49c9796929412b16d3b09f09f1a41a50f0da1bc478a522c2d23490d1cc28c4d08f1fcb1)
(br 88
(k 0 0 0x0)
(br 148
(k 9 32 0x4f42565048d94b21e8e9630b6674b397952445c8f24650c9989f0214690ab90a4c8972cc2cd432d2286b1842a4631a3993309b16c2cc510b312e5489f49411d4ac8559426c474b351493823a5994b2cea489f14e1ac16c9b2865a495a1a0a72cc3e84295616c4d02f091936ab83320451416d431521360b6a18da1d4a98418fa4cc87a7628612eb294625623c878b1a3a4fd5722a544bd96928a1c49992b106a78928aa25c5181304e4bc3f8298854344ec418fa2a44ac0b01b90214c3588f12b43c978762ce4f83085312b1742890d2661fc2a9660ab4ac2797324664cb796921e52c52d3d2661cc5189f10a59c75099053a3a16d5721e2a4a193315728252c8a8a70b398f2e24bc1296f2b20fd570e61fc95915085154b489713c289330e22a44f82a8a69283485313286859a8a28a9d83a498b0811c29c932661654f2de4bc3c86b0fa27c59a4a0e63f8408622824b94914510f0a894b2ae116878792cc2cca898359c43c458e610a9991715507a1c4b89450da14c3c87f0e6b182189750d4f0974ed2513b1ac9f8c209b494494b304a48c498ab29251859c3e943494a90ab0d612e2f8a0a3a23a28a24ca1957266929661c44bd732462aa2cd0f0a78be2cc3592315624c4593695850c8b2e61ac4b9532c60c4538ab14f10a499231665248f16149cbd11704d93e5044e8991592cc5193b4945ac6913b0de4cc29a1a2364ad1d14b2de11cc393b25e4fc8785f0de48c474a358cc7)
(k 8 23 0x9d8329072de2f6228b48fe16c9308b9265348153c3148da9228c0dcb304c8ea296a7ad60ab926a7afa4ed2512f594b68aca8a14f2652b1071349f85d2ca5190246d3b13b4bc4ed5715225ea589dafa1323482ea2e284ca84c87d5144ad911ad5b4a48a7a4a13f2142885314252434a2a0950d2661321fc9996549c56c55c5987314926c9386654929645d4f4f414f2cd575bc55d0d14f4ec53ca994518a48c5189f41c54cc995b11e5fc999231665d4b59574fc20e4ed3f4ac14b1369e8c521a544a9a9e51c1b41b93d12e434b332627a998b7a4629293845d8d2d211e5083721a48ca2ab61262cc999271711565387d18a5bc4d1454ec24cc693b41c65d2b5cd1d))))))))
(br 142
(br 88
(k 7 24 0x8798a2922cc4c8972cc1d9211464ccb38b514e16695a1a56cbf8409334fc4cd1713e21a8390f01c48d24c8b9610f656c3789f0d241c8f08f14112b2cc4d8a32c641d4f0fe2929f8538b320e9089dab61262ccd90d943c87069314c125a2c2508a5)
(br 108
(k 9 34 0x1570de6091711614b3044f18a204359530c52c635a0be514ac8a10b32ac9aa4a4840b349529524a692705cc4f30490a1a1424cc4ccab106178ab94d0ca22c791334ac2cca312958c49c4ad6326637a9e4d89324ea0951242304c58a12f6059a4aa78be2043986b1065345193b32658c919172a643859a1e0b353ca504f09392126aa79666045292332658ca992b1461ac41ab6151256a79410a54649399330254c86996196638ab941166194a98872fa10a918604cb46421c3f22e56c8794b4fc2ce9594b24624c1f88b10e27ebf97310f12b1cc4d9272ae5bc5190d296a789fab62cd6b04b8c71163993312628c4189d8a60e6b995705e1242b97f2a64a43050d27c10e628b18e6060a76b19a710e4345146394607e5e87b1f427c378a90d2294b509e16331c58d4517c31d7f1a353c1ec4fa465cc48c6391621a1cc8313f32c70ca797304f49c4f96f18e1cc8c852b0e52c5448b2fe24e9192b54d070a09530b32f45097121a25224a598be65c998948de484b58a914a14a65a9e2e687a3619624e9498124622c5588316622e508234c125a48c3488b156268598f21811f4c704b9665e883883aa62ac9192b10655c8ba7e18225d1907d24e5fd9305052932ca90b329453c25d3f13f4a4a6854a3645c5f10d27c3050f1fc56c53d2908d20e2acac8a118e4d49688b0baa49411521365e85987d03e85e8f25991712e0ec4f9632b61ec559c135220c2f4751021a425c592666085cc9b1c42664d96a2a426ca10c109f58d070509361843a85d1025449a95928e4a48b88b2ae1bc9990f31d2502a25e9024988d0fe1ec9388b21a314ad8a7aa65244b873107184418a9166328544bd042a9e1e43e859c9fa9e2cc9b3044944d96a09f52c6293f0e6838baae210a348598ba16f55c8d1528c8928939360fa42897152658838948e62ac9690f10645c5984da66908418a89962cc188a12948f)
(br 96
(br 77
(k 9 36 0xb986a53d02346149424c4f4b32645381cc291f49393b0b343427ab9a2e2d52911720c51859a66a789493e17a204a290d276ad84794225237824c5990d266948a12e648d2b06d05da7a4f44f10e45c338971021cc6108615c6282789a0bc2c6a08be20cb58a08de18a8694d0830954f06d16353d2b12b4cc48cb518e27c4f45a5252b245c9588356c69029c62ae6252b1915266a789f246252b789229604f52cb18a3266a785f12e20cc386f14f45c494c710d4ac23d6927627c791a912b504b58b48e2644a59231425d4ada7e05228a14f24d3312b4fc25c9fa921244ad3b4a4584bd2b65645093d544252a08bfae648cb484f94f5845a91714f282ac82d5575bc29c8ba36908a4860452d492a249c5853b2364c89710648cac8ab072435412ca1e5070069494b323cc98a32c64cc4f93f2761ac53a528784988788f0166c4a96346b99264cd4f06f4fc21e598d6948b990e1265954724618e23da710d56c4a49fb7204f57353c9345c53c428598be4cd2b0a594f13e4fc9941c4b85cc9f9352046386b2b61268389f12e16b53c7321e64c9992314f4ac1041f4572ccbd14f2b629c599330ae2342e86702049584508f2649317a314358a70ae19d572d231c5a9330a44387b1061cc2084cac21f453c2f0921bc4b9072ad19)
(k 9 32 0xa1106234499563f89522a49cc78812760ec2389712922aa7824d291522544089986055724d1929c53cb089e0d6b585cd4f31631c9f8a912e51cc995326648c9295b10a4780d6549061784a54f11e284a095b2d6298bf8949324fc4689f8d21265581cd890d249c2a52522a15655ca590aa78c49421d42ac9f8d6598ab84f4942497b18e4d4938972a648c24d1716a20c5056d0bd5ac8a891aae4793f0824ec3589fa56b7823c83142454204a71bc24c4b92311e53c25694ae65a52105593b0d64cc918734949089346c152b388f09e1848a892a1a31c4558f18a156909652762762a4b1a7e1e42f4558951521cc418a710a4fc62a32838598ab0d23d82563154117cac9610591bc3c9292b627e53853aca2faab8a7a4a1263f8a90992cc29d190b32c253c2387b12631c5391b1024548397a5182f88313f2acc98a92a648c8b86f02f92e2343a91717a5cc9187315613d2b0792842f4a30a329cbb05991953c2485b22a2a4358a310a1265395b08248453d1b0d21ec5093b0ae31d0f0a727e14729654cad8a0a42bf9192cc9d84a445ca0a363148c9594f4868a0aea2e668d6b14154ca893510d4844344b92753449d6108b9270e2544628a5966465730a59261cd631424ec5489749455c5492722a5ad2b11924a4acab8491022ac7f1652765f4d194b2329fa9e0cf96646c9da82c982cd2504794716a58c39849a2e92ae631c8d9272a616651493a1a4fc4a4411424849d86b13f4ad6f14f18b2c65953f24e1cc9d92b09d956a097324a5ed0707d09f9265cc8f326232a98869734ac6297619d5bc9092b27e91814c358a7106214919562544c8de17a1322f4a11252cc2f529081464498c728c28e12927a584930ea46c8aa9e62c5a85b24256c484a723c408a318a4ec5086b0f648c248c743c87))
(k 9 31 0x24a2ac2829593b27e1844b81f973266b591b0814944948f06143ccb0b327e22c9d92b0fe28c40a7a4b4498bc90e5c429c2828b93f32c51865a565c4498498868629024d82499621e1025e94a21a348658a521a20c478c51cc2f47f0cb1c43143894925a24c529460cb21c9708125623c9188b12629c399252ce54855ca31f415c4ac8119624cc726406290a4a4d087b0d2ab90224c5e87d10623c7908514643c3992512623c6389715259823c429961ec4185496648c3983f14525c3c87f08522c19cc72de2ae4ac4d123494132548c71a420c549261f461464908408c722e2ac468cb2b218a8683c97a1c46246928411e43ccb0712cc8688b1461fc9688753425a4c9592e248c3c87b18e27c478b28cb26c458509565349d9491231465e8830fa4c94b2ea4944792b0ba2344a8c706e17ca693b1164544284b0aa5644f87311926c930cb17a34843aa21192f47111911932ca693b1465289e9528384aca499641c1bcc713e16a6285e91e1528694d24a11e41d1907121cbb))))
(br 147
(k 9 29 0x14505e917284959612761d4a6a420a11d4b12a211e4c8a49411590b323c990b317c3d92b0de4ec3a85054f266408b7a6a0b79022752b17a56d630998b30fab096f08f2f49f0b30da58853d35266514be88d20e2cc58a4201e4813048d9550ea928b120c4ac278a2a66659b20b158d3f04f92b11e4fc214b33645a9330fa6882969294f2562ac9f8c13262348391b242554999b25342c57d4340f232ca68c517a504d94b4284494d14f42acac8c12368a8658bd0bc890a924548d8d2584248a48bd4f4c114f54c26c1a4c117622cb294d1622f50706591e2cc41d533443455112b0248ad10a4f4beab2594a12922345e8b21a2292b994b4344352d02c49b0f62ac628b51061f45685994241c658812c692832d733062f44ba2e2749f862aa6196468534b1434d90970a088d8a4aba0cd254bcd917a59823c6895d13a9296553d7316a2b22d86c9061b2a89630de1fc5bd530d94fc54d071254ac5053d0d1454296929072a64ac4e92d4d41fc8b264870cb16660ca08a70a589b53c29e869535ccac941276609630c14cc2cc6594f26658c20d2f282524d112f4548d8bd28a9483443450d132598bb1062d4a9083ab2161554a089d28a674bc94b534345291562641a2659074ec45859d2919651c9d92b20e51450aca15258850a6a1a29693d1762f48d94a1491b24fc9792948523)
(br 82
(k 9 37 0x4fc9797328a2d450a764842b9060cc278a713a6597f2b61cc4f8c70d141c1cd4f1561a25187f1768688f2462466c8b30518b0a42106ab85198e9d8a6845a8a6c8a8b1628aba88689e2768787f13f24283868850a824c86c86648c22cb326695855c5489509e17c5d8cb25653c8ba1a534aa9632ba46c4c9072f25a48792f28a1a262c8399915a5e43a94d4b4599230a7a765548b9b20d94ed75266a1836445a8a32c4791714e1c4999692f42ce6894f17a9e832d694d41640fa1324d8ad12a23d4307920c5390217412a2c26ca863082cccb1b2b59070a1a528d85e8c71345044acbd12a41c53883102288278b313a28c32c4e8e638865a7a141365231434cc1462d4bd2b209e638a722e20c99a5a2de41c45ccb48427e20c3788732c17c4787f0de27c3e8e65049090723622c4d8a325c55c9185f13e43c3644f4bd13a4d86c9661345388352c18e48d41102274364cb2b2132949331061e4364972964b43893d1a45da3214b2422548794513a46c9992f26a41c2a4a34ecb1)
(br 135
(k 4 6 0x17914e344344c11154a46c933)
(br 159
(k 6 23 0x21aa68d960c4b4992ea31c5e92908570c4ccab09e45c32d611294544b83050d132d194b02792d1b260d2b296c98a694158c4f95b0d922a83935)
(k 9 27 0x1020aba5660a1a2745583b236544458948b4a2a2543095d23602cb983b22e688574bb23622c4c9612a228c830a132c9984a49293e21ac09170f246cc988a8a18a1a1a4f8611292144b8ab2b6132a898223613e495292ec1324f98a1425e8a199b1160bcc70d132d9f04345ea5256c2ed2127c518c70ab9469591b63c242a793328655c3088528a5049a827d214946391b25a256c79932966c8628c10305732aa345671254a49a9c32964f8cb256a48284a29591329e89092950c1a2508a18811f49e91553c509472422d44b8ab18e514359821a250c990c12b625c4e9452c525005a964844b8470d621807d4cc5e9212824ad4f12e929af36429d2d04c88511655c5a9a211b31e52cad94716a4ad7328a55c8b98229c26463ca5997256b988708e2525591734629c933264cc638cb43456d6313c04c94f4a437ace45ca685394f2da25c8b94b282b084a50d4ac234a112546c4a490a8a6084a54f2f4256584d1a9e1bca29af25a46c302b993314664ca595525a869b22566582ceb993526615c4a9a3076a784cd4f304a491b0a14f4358470731bc59cab9636bc284cb1464acd10d9176638be29629e46c969b24d495a0e29e29e25cd925a07ca59151162c463853d0d04191703e2f94b16a1f4a2a4a56c639821b2238ab086a9e08ea189e12920d633260d94ac20c50894a8625245d0d07329a46cd93043652d03c88d2ae46c5a9b2658de2420f2242c091b21a6c8c717a1634948da6a4b41e5151761671bcb18cb0d631d2904f906178461561062c49f09718a58ca28bd17cc78cb18e22c430948c51bc5e8952b622c6394613e2ec832362145a95d2ae4b42184f03e29e5199309932d0d0b08de5449a89f2ae3e8a08cb454a486b08e56c45452581020c8b1822d4428a325a9484f9b222aa89796544a4811215b543037a5246d6311752c639a20309822f8d90e652c5e84f03e08e4acd12c631cc98ab24d6f))))))))
(br 94
(br 107
(br 140
(br 108
(k 8 28 0x13e21c4491b11a50c818710ce5487f0e624a2049b06925c3c843d252cc29e9998123a8385452521424a55882298624a2a4a9081c4b68a62ad5d04892511a1e45749290a29889312204c10b094b14ca49a10d2104a891d2522fa428811ec2c614f14cab28624cd690308147460848966615252ca57420e48a8a26ab688d5045285b4850e24b441d1d29e57481841252204126949820964d8a894a21e8d8429523e8b88598a2a6a6090725e0ca4b85d0f22945588108f2a4b51250ad20e489211712d46255d0ab53c1ec9704b8be2aca793757c1447f0c710425c0912124a348ae90a24224a28aa22d694813c2f86d0e21ec5a96b2529297713621c2b95f0f224c3f8a508531c8109291e50d410d095a878409210e22424282ac8f13c43827a0e1ec43cb308531c2cc7f46c8b)
(br 96
(k 9 23 0x24a24623a5496328a624154ad1024d8399225b415c7d0ea04d952298ad2242b4972da42819286604449291021f42aea5937256c792512918e20857c73286a2849418c8f29e25c9315343d1d049a96104319212564dda907f10e8d94e09728e225432464cc1e96a099ada2445a8730f650c9e91e54c3e84f0894dc2a51b2be13e2f89740c10a538a90fa09e52d4f09b19c48c8714f40c1f95331c2185709e51c9b9231121ec4f91e13635827ada2441ac1ec892d419c5f0a71fc29c972640fa538a94bc4cc29ca0a6a2641b89b11b0e65bd6b0a08ea2643fada0caa384dd351ac2641795313713c2f8ae1574dc9f09613e9189ba261611cd1d0144538e625c9f23653c8787f13d624a0a8a2fa26c5693311a12e4c86b0971fc27d2323a4bd2914b24cb308129611e2991304b48c3c8750c62242f83194e1cc12c9707e10e48c2ba5e25e3d8a796628a5682f82f94eaf89289b24cbb03f94e0fe299032260aa3188d0a721c8785392610429c878be252b794704292e0e64c84f15a5982f84094e4a4a2a6629e5d82aa5e08126a24c9990f25e5389728e478c789924451c25c8112226c1d53509743c8e96a24a11e8788786e15c9787f07f4dc1e44688126443c972a4cb)
(k 9 28 0x16a4cc4685712e244ab09624a438658e616a1fc9b0ab27c2884513d06b05310247a4a5942f87f0ee0a66588921e428a50810a5282244ab1f423c438511330ae1ccab12e338a084793326c4896113e14c23d071021443c8a890e1f44292f0e63884793710e25caf89f10a818096478e225e408b792f26e53d252be1cc658850a25d8948ab11e294d095324c32c1969b95f21e27c4da3a50c8d8428aa4bc3e94e12e1fc5048e91309b1c48187328629c4b91e24caf85f13e1332050f0b0a3aa88878ab2448b0cb0972445d8244531164f494a6629cad03b84b214812a4a3a3a07f21e8e87924ccb20e1028d88711b22c24c9703599631cb50c726c2a59506589729c4589b1412a2584a551416a24c810c42a252ada11e14a498fa1963481f426ca9204528570ce136a083991629e818970892d4358822a21445483f8a9143544b896d12625c2f9165689488b14e1fc4483925e25c8193e0a229c4b89f21e24cb30a91160ba11e3f9361965284d87225c15c64d2f12f46c879660511cc4b9260726292214b2d4568549261043e85a98e196528790721634949f05709e598495712442250308128a32c3e9c92da2445a8488a935a5686594a12612259a5e0b515c4111d225511c4992420930812b44390308746c3198f0925394708115a0fcb78690ae21ca398e48c46c4994a10a2e84cca51528389290712e4f8528820ae24c5384992e1fc5448509240c991070c714e928990c422c46c8f1ac27c90a5e0972645692222a24c23c852fe14f2da42a5e4b42089089290ab78730850ca1148d8250621243e8572a41711744488b3121ac4091e4889189191e568488a91442b55f09127cab0930b62e63986395a24654839a3a46c8186b29e214528e224a29c4984b93214a388570931fc4f8978770e229c512ccb9)))
(br 144
(k 9 25 0xa7823d430ab24a83855a8eb487314a24c918b308f32c4953d1250b5174a28c72c21cc4589327aa48a48a48389252eca1147184918a51072241a4c7124286be97126a61c9e95a05f4bb494a112618e204911071f45291d246176a68891e41249289f21e4bcb887d342474a094d15a4d4a70a496253ca987f21e95841d252764d4a68ad44c428a28c72de1a48d85d853926a989e88522a2ecbc87b18c57c7305da9e5052b13d2cc14551c791025049a8b484091e34a4a1422b44f8b32e689895a466085595f23a5e4309b326a51c5294f0b62c22ac51d4933693858a46998539412f21796854f0e248c4786126a44c49cad11d4ccc092f23622c52a5256a36538a12564549396f0ba2445587d04b91621e49a4a1fc24a478d62562b427a5e15612e50c8b41c0a72149315a63847a4612d33250caf92f2143f8c72569982b44b92624a9798f14248c8d8e60b62ac4993e08e11541c8791d2522c4a78ad24c7112510731c23cab23a8981fc5254f21e2eec08a749424d132462948e9665c82b52b26617218e10a5c8ab5f48d87111e1332ac8131e1569a90f25a1f450d410ab4ac53c4f8ad11e4d80e4408b128223c55972498be87d305251431412464b4bf8fe11e26c4f10a4ac9785f12d2b422c9f24e10a48d3341cd9)
(br 150
(k 5 16 0x4791b18550c448a295a43c428cb27a2949b92b08b18e44c44d252ba50c99a0e282979351131968a8a1)
(br 108
(k 9 26 0x57c292609662ac9d9030e64cc478710f617ca88a79162764984d94f342136be96111617299820a061725984292616624c208322a2b483685a0395847d1510ee1a8b1a6a2a226426455561534544ab13522cb488f18913514c8187110a48c4c89e286be8a18c21f41744f99b0fa1fcc18a792665c918ad11e40da104f11e839222362e45588529a57c479471454cc9393b26e8e86912e5989932e4ec9a859a8a46c4d87b0b913e1ed431032046384f9560feb181fcb90ee1ec1fcc728a4984d9432c624c5592723c23c26d3512617c6389f2c26082149f48c52c26d2323649cc188b0c6838a48b34bd414945449b8a49354cc979432da54c9da1e07328622c2c4b38a2afa998b30be8ba56857d4548c162a293b574172308b15240f2a291d2ba1f4a488111e498ae9491325bcb498529e23c4b96b2c22ce514933040432864eca7b021fc9b1662acaa9332926844982d2a258447a6a928aea5e54c52a5205689912e948949565e4cba4a41d1314f1291292c6879472465045149306758424c5f1454bc48c851412e4264c704287e55a4a41d2b)
(br 148
(k 9 35 0x4093357c9b58cbf977356674898bb11632c19d5723a30a8d8ab91321e548ab854b3a5fd330a94ed25032d13205731454bc11e89ade0e61969995d2de49c9d97d2c64bd6105d91b2c555031a4a2b45889295622c99a9e13622c3051350c25c5d8b49524f4a09613424cc5d0412861329182b36e2acd48573421b413ec08fe31c8988b2660b45da6a1522764ccab85d96a5143d8c71326a44b87108b63d250c129c50d4109b48c5855513e2ac448fa0c71322ac4798f06227c31c7116292972089891a8a6144d94f3526089a97d25c8ea4a49c5d8b59964bc5c88b2cc2c253cb78b119640aa60c11232de50ccf94f1962ac598b527631d8126618250d45058a8a50c2d087b1e6a47d058a46a883986096648ca19332a25156b1160fab08459721636048d93b5048ea4a54d490cb0814949d98131e5cc5592f16650cbe8ad226544919354dc53c29c4b85896648c568c7172166458658be29e2b8588f629253d6f4942eea7a861529789797615a55a5606914e29e43c9b3042b89f0c12364b8af9022ac3696909b31c43ca90548fa4481a55744c4582b54325e46c5897226e44d1d4544743049187f2e643c1fd2b17f53c1828eac20b92de5689950c4949f61c14943c1c4c1494ae8bb22a1dc8993d13e1b43a87b0d44ac55053a3a2640fe18e4acc796f61c8793b2e46094906547461d4f05f2343a8794944749f0021822ab0211d0d4cb1251962ec3049915627c7d043d8729226644a3a2e4658ab2a452ca792b54c4f4928bb23c18e5ca5e4989e9131161fc4f8b30f64aca5)
(k 8 25 0x7f2a4644991424d43a8b12de5449d825a9e514b091ea78e23490257c3f94718e27c9d9792c6515250a72a61cc5889114257c3f8b224a2a52709f17353cd793b2c65fcbe96f2be31c9ba9224a5989a9252861024882a14549507054a3a24411e929325b49d89f29e50ca292619f4f5330ba26e46c598b998e19423a598c74f4474bb2865e52305985b136a498d03e91eab8a19220c6838930575f423c5f13727caf83e9575bc11e54b120fa408c74544dc63829b1e958928b30ca46c959450d25b52f))))))
(br 101
(br 96
(k 9 23 0x1252248a85b4ab4f44c89ea361329b83f9522f64f45aa5214353c57c5f25e22e879474ec1215f49594949c9994326e5a4ae93551450c930a713625c518930fe839190479564dc53873102142438839371f42824093b14259c09d4916312c49a9e0ea46449d492764b82a64ba9e5145f13328222eb596528a4ec51ca12ea534499674fc28455850a9ec385096716628a204b0a32b988c816cb9a824ecb6ac2152a98c714161c41d1b0998a38f6a093b4dd8f0a48fe2ce9e8391025945d84089e22459d3f57c4642845a9892b649c9d9492449582ad194fc514a09352cea787d5442d62ec559120e4348b313f2d44793309345d211191524550f13f05f2d64781b0a618c3995f24e4ec4653310f09e1047d14f1521f49393b04717c87b4254c1c8408d224e5983f8b307d59cb9a564dc25c3e8d694a3a16610228c5588b92612c5988ca7e24e5a91e17313546426c9323c4d4a11662645489e1760c21cc549561781b51913b5cc2090711915c3c8a9132b78b193f57c14c478a11524fc28c9922e4cc5f13f12923d150ab0a317d87099a320b6b998e2321450e6949274942e8af8fa232a38909290ea4cca893f4d4144499814744d515023a324c89a9523f892932ce90e8c8810d226c959172c616c57d212e626a1e81e96a23c488af8fa28629e8ca2a0e66a53f08ba76ba89e92949c970811614d4be95d2ea5b4a3945129544a69714dd13)
(k 9 33 0x18e29e16b4fd2947428c5a90e252474be9953525a443a4a256494a388750453c9b899282a4815c3493207f28c4d8518d61a48b8b509b2a43a8409121449289b9668e9214642a29b94713631c5591b0f223a44ada0a12a4909533425342aa50d4f26e4549f93524231d1307f0a91368caa2126a48408a95041268c8ba27ebe89e13612e3e8948be51c6398726e21d3b1191191511651d2da5dcb188ca9e1a4285492ca534be88ea4a1f415a9094d22450d2904b102a084747f2fa51c1f95223a9d82a51d0be4b4d081f4a9342898b08711769089eaf83e8b50c20d22cc4b8630f61249905f21c638a714215a17644a42528548a896b12e14c7316a484585252fa5342322cd5326e31c4487d474464475252ac54c164a915631c8a87d5a42a42f92552454c6396115627e54a820fe8d8a785f4ec910971714844845cd1929a41c44c94a4a2f91b1564dc2e25851322e9f94909b50426c6713f31d6f04ba4221c488a525a46c4c93707f10e5244894726a40c59a3a93826439a3a4948b85b2524d4a194727e5b4b791b11a1b43c8b30fe31c9908e9525b4b796a58c23816a8e96f2365849125c143264d0a2623a1b5612e24943a97d282215370b52ac16a5ac3a8e222a3223a939491424845387d23c12292a5e14a2446393324a18e29425c5491736264491464465511251f4be84a51d46cae9152de8783992504ba268c824ab793331e2ad1313cae9031760e693824a899710ba534389124749b1255a40b625d134a424c8e8c224a3e8464b518e4cc5194a23249c929a12e22944796529a474232b786124e1f49992554429503244484465432e24a4ab8612ba5d4a69330fa4950f10f27e9d8c09572065d4b094d24a1fc308bb2ba5a49d9275044d5490894bd45))
(br 89
(k 7 21 0x51823c9f96221cad0a65a48e88514e1f48c91b1290794744746924249d5728e11e928652464fc8d94326e174126a7a263e8c483ea525a4a4941126ae8474871840f6478e611d21c3487e1362528993e0fa539824bc528b5)
(br 82
(k 7 24 0x21c5714e18c498672662364c87b08b5754510a2ec46c9113e11b22cae94d126264d90b92569d88c89926651890a822b68e817c2148f16a126246428fe27c4fc6ca96132ae93308b242898ae9462442e4a11766393b41c46cab05ca8a97883a9e49c464a9)
(br 157
(k 7 20 0x50c53a424ac9698f2664d91d0ee41c4c8d91152a64ccaa9292c22ad3f236242978214b914e46c5a84d95a1ec41c4f946264558c792f30495a4a25e304a1092a424ad4710f1b24ac838a127e9a827d5720e0ac488991b228d130a709f07d17d212561dc1523e81f4c126c57d1d0b211c28c774a41369095a1213054d0c14fc4851b14341c18246d2115250894a4e4bcbb)
(br 93
(k 9 30 0xe64949189f26e40c11213647a4a08f464ba99531e204918870b2a289326a9284792e129495812be1361145f30418247a7e242b081c445544102948822ae2a8948c224a26ca10b15b40964d88510e458494872d404a45b2a64091e1ec1361b48f24c428610e61e41944794611e5d4972be284c113e1172524dcaf8690f6284c125aa187709b20e494ae9290e631c3b89724e22c3d85d16a449651f51323610721c92a820c124a0c114624c458ad4a4b283896a144b8a320fa3989aa7e535130c16a411e1b8d229cb49492825489485a87d41c53873256252898314a92241c53f09b46c4943512348426c471072464ac29c5f28424248c9291ea682524d54f14b50453c8907d524495af24249c26a8ba7a29e83881819d4f24241c939560fa298a313eb788bb1e0fa9191e11e4b8a7a6e4ac51c9a91b1174f4a48a324e4848392b26e48c206a7a8226e1788992e11e2f93657c09645d4f22641c28c5f27a4aca687313e9f88b94212e308408b989609c3d95f13e14c31839142539828e826c4b8632a64f48389f13529cc12420b39173045a8929621d43991e57c4b89f0560fc1a877142498a28ab1522d4638b129a46c949210e241c6708cade484bb8c748c18291a6e1ec3044388b15604d8b68b84085f0ae0f4328430921c42586953c238229561543983e92e4dc9195d0f22848f0ee2a424c53d0707d08b83303a11c2a8750f21644f9262a42593f2465749b91e184c11191dc50aae31c4849496a8989e24248d2f)
(k 9 30 0x474bc96f22e2d45687346438863d230a34dc9f93329a45c958732524d496a821844382149b09b11923c8392b21e518b50732b4538288911191cc539432641726c87a08d2444f25212b4a471026d290e628c5bc8520e5c8b5039a52568d90fe408838a728613323ca392313258c4892b2868c841cb910eaf8428febb8488a707910229ca31ec27c1fc39822c8129cb90734ac4384789116a3644f88520e4d87124c10a5c86ca1e19ca187110e2448387b16a30a4a0568612c65b43e86922e13e51a8648cab90726651c279a532614e4297290843d8111e117484a09293028e88726e12523d1912123a2b49110716ac9a36296498471b4408750f21fc8b9532661843e823c9329c26c4f8d620ec58690be27e398a30a326652d370839264283587d146438918a34acc12ba08f25660828cc120e5388b4544fc4fcaf94759c9b85318a266358772de28c8389f2ac5bc4ac9184989b1328393706122c484a324a2e51d2da2b44851b10750ca100fa4ca321ac4893e1dc3048f0c10ae5184a49b2469086085722e484198475bc2424a43e8912464d91220e27c8b89b1172243087f12222c3b926129494252584b895110748432a4a1cc308458ae4d84888f2b422c48d291234849f035a4a4dc998990ae61ca307f05b50ca988b13e22ac790722e4cc21438a9609b20e2644f91eb79265c84c8b90c50fa5196523a54441cad0c253499a7e08d0a3205192d6174494ae8ad4a44992127e45c11d4949b0fa45c7f0ad264d917507a07d11d2243f8693049b09f4849f8611165a81cc1f4c486916a9f89b2de45c4f82989e364c114624a5695518a1dcab09191e5bc9f93316a18456942898908a314e4dd2f)))))))
(br 85
(br 107
(br 108
(k 9 33 0x2e4b29290ce8d86d24e5b4ae88da6a4b444897122554a4895142479592264aca689908c9061324284ca4615906e1a4992429984ca260b78824bc9931c44c274a09192426285a09a91e62a360c091e628aa2369489108109491e4ac3284f504999132465ca4a2a2063564c524246c48a1a0c71844594d2a22448d04591e25caa95d2b24d43394d2562144c9372944dc9992924210a2842e84cc8f28e4acc998a57c4b8c714511e56c9d98544c4647b24692a3a081123214268870ba464042b0e13cd489d5649689723a152919326286b1060ee2884291e2ba34a4a25e8684292223426d2913322c4a4b912f4849f12525e27c4291b26e1a494845a322525c88d2b40c64c8ad23a22c13d4f2cc2422c62c61d5190621454126e54c525352261944d88923c4e8950d2125322a092f26447494ae223a1d55115a25e5296a031922479330da5884dd4114a25c2a2514aba565e4418b32a613c13d1b2b6256a393724e52427637a26b784987e24aaf8a984191e25c9585308f44c23c4f1665a84ac9495f10eb191b16a4ec9393716626e14a9591b13c4857314d232a9a9e26a102b084a54f564c994129a46c64d2124e44d330b794758c9d91b106236279270a12be998a096611e899372645bc8992b26a46c9b89aa324a52d03a8c2264ae91313355caa88ca5a49cac94d2bebf83188f2a667cb291b25649c2797f08f4a43092108f4cc4ea1a2c2264b18cba52184568891612844a4552e65b434894a3239249c96955102a08a09294842c6a29212325cca39574ac4cc908b51424eca294d2b6554ac8adade4b4938971325289988ca4a294908378d2274599260e651486a6e9782ca4a52f1848d14f256256a685aa4a232a08a787e49c26647afe29e8d84493331c1bc2792e29e55c4791324e5fd9f474cb)
(br 140
(br 92
(k 8 21 0x10a0634bc9914a22c06e979454cc4bc1f8d211e2c6a7852a66ab89194f6040e64ccb8ab22785d88546c12222d592b41cc4991b0de2b48a9450b65382952f4b425a52840a82244b512f04c8ee4f4a29512a624c95aae1052906904f0a944c498489060815045390a2522d92d0991023484ca0e4855715a9284793e14128e0c61d49165c4488b25223d590fa4c84f89141c2685b09924c46c312fa2525684caa21162892152410a9e8a0847842ade0d2a3aae102288a3a9e92842b562de4cc5989713e279732ca4b51d)
(k 9 35 0x9a9332829291b0408690ba478922465a92955c9689314a2cc0a55442957d06e1cc449715d425a30ac2092428ab933494204d48b512e0c53512f23423ca997f04f55d1d1532de68d6932c20cb49252c26689989327a0bb26647a826044cccb1354bc224b508d524968978931164b430863294184cd41c11e11e24623ca90cd0c44b8731dc4cc850375944cd690856045146316923a249133145992d252294a88931572be0c229455c998735443194909297827ad22ca5257f15f6044bd2d31c04a2149aade18f10ab78b1ab2474a293523627842b260c26689312f4b41bc3188105331c898a20c2544408e607b23a3095910225e25e6390a1782142189b10644c6f1691cd5f052a821849d04f0694bc8987e1021846d16f2264bc3492e15313c3b91e07705291e4089e4741594706e24c4ac3f0931a4468bf90a57c2d44089310a378ab88d33436e978e611eb484792e5499612f2de52c4d88131ce19ad12f236658afb2e18e898a899a2ae47a0e4c80c66390a13447945055ca921447902544449290b64b4598b527c4d44088d13623c4a55108b2945989716a1a44f95a0832de2793722651c9992b13624c990265771ac8f29e1343384084188f264339772e2308890a506b2648508f29c4385b09914a4b8264a09650ba549930d20e42a86d10e2242a4610fc2647322a10625e5397f07e19c4399a132af85291a274cb059a5e2143685124a2344e8570ce48c3e91b1ec2a4a98cd1121f4b388b11e838978c099614a5988d1366382c8a52262044588f1665686393e48921))
(k 9 34 0x1d4092a9ea48492a44589d24624a5a8a50ae57c2d96912510432d3324e515410248b532caf915172408928b08b532c528410eaa88408a52b423c2ccc7a5e53cac9710ce1724b88b0da544322408612964dc459610b95040de4bc1f8cd0da5c8219964ac4eaae48c504ab92b28a4d491a921264785c8d212659a4a4c8928970812b4549350624f89989915a4487b12f14f2ba16d0d04c81589955c2051307b46c9199a5243985697629247a4a4b4495331252d4b1054d1b32644c399965644992519d08955cb294b25a4ecb986b29a2d4a091b4ccb784997613349424c992e45f4b10f627d1d18e0deab91e2844ba0e13c968a727610a29ab7a362de24883ae214e5689ea5227aa48b11291b45052b0b109e399132e42e45887d25a24c99a4a4d4338428f62822b4509132924ac48d0709594224c89a4a1064589794e1d42788da5214229e5889511229c2e9230fa1724091e5d82b483885252224bb2744a42c8a4a4e1ec11e2c8a515a5d8588d213c15a5d9125a82d4b927c11e4943988b504b084913e2845692225e5985284ac92ab21844f2e2524569960c541c116248772524b4d799f2c24cc9e8a72fe2d49191323c6595f0a78c522648c958470f65fc52a0e4cc294cb15929c598952144fa3a25e2824bd072261029291b31d21)))
(br 88
(k 4 11 0x24c8f25659caa8950ee2e423d0325a24a898a1)
(br 101
(br 108
(k 9 33 0x13713723c4995108f4cc90826a5645d1d30218caa96131e2be4d43a8692325349082055f1664741b8872fa65c9a9172b64ac51a820e45647312611e08f1265443709a1cc54a3a26c09e1cd2712e244810b51363f8534508732928e8c21272043f0509364c821d2712224d450610fe4cca395f16aaaa9e9292d0464b34752911d08f264959171264cd0d01851911921ca692b2a28e8532b224e5a8949372644dc732aa24e53d5f12b0fc0c28e8b51328d96113322e4a50d5fc20424420c7513225c8f11a0fc9692b2a657c94ade2324dc939632a2564285452ce56caa88ea9221a2ae4d8ad2d4ae84d84f2644dc3f09b4ac4ad4f08ba1a40d614fc09325c8b9332ae31d3f4ec25c64cc086b0ee3145a90312e2a41dc4b93603aa4a8189723c22ea793210653c318fe26e434e494f36e232818971175653f12921a1cc5085a94f3424d47f4ad1d2c263cb78de2f226a23a9b95d2662b44d840d1d302a792d322564b3840a56484638991374ed571422328d89d92e0a0a6e4a4909511428ea4e0deb0955294594a7869085484a289110e5d451517099a9e4eca993f0c25151d0a911e5a88eb0226693860899ac2ae88d08f0ee9a873099a7e638548772641acaa8b325c21cb089b1fc4a4a295d0aeaaeac97f1592664888713f45d0d06f1321f88e92916357c9695524e12e5153b14f4cc51cc791e11e4acaa87f29e488b484ca669a8a7a4292a2624a53c298a915a2255905223c46a4e0dc5a8c10c25c4b494934660c5193313224a5046387f2fe4b4178ad11248892a425449d8930de4a45152b2324dd2f)
(br 96
(br 140
(k 8 24 0x2263f81fca79134cc6288f13519a81887584468a7a2a6249084352923a206a78474488cd4f51714f5245fd470cd11e9983354f4ac23ca793708f4cd65242136314549930fe9a824ccd18a2048695f12246aae19a4cc57c991575741fd0736ea288e8cd09922621a8e8fe23a478629362aeaf92104c8fe2c28992112e5958f05d1022448d14141c314478deba8b088f0deb782cc9955c328931662b4958673344789b10e26a538b518106b564a3a3a1334d4a795d2565249095f28a5456103a881474c495d2b25e57d1032a6314b093321a56c3992145c26a1d58f1669488728a25c5694711e2524091521a524b6afa654bc95d0e65842658f184226474a78fe26c4788722e4684c8a7937474475530835e43348d2da41c334735053f11d09126428887252087226a78ea10e3784d91a50429ccd0d62b24d56f49453d1b04191a18a20c9909a2b52f)
(k 9 26 0x4883f81cca11a44285d18a5842488d14f1154fc62a921421f45a8de13f0c622ad7a92164914744ac9299a27e1c85656710e194318cd1364f49a8492c24085247f2d24f437af224a23aa4a1a27e4349588694f22e24e534a79174fd1d11d18a9e85144ba9e27a53d7f2369a893ade23a45c938b0ab24f55f05399a2b28e9350ae51cb79270fe92841d3f136494599450ca574b798e4c8928434cd264839154bc24a11559c9b9252a24f51d08e8fa868669023f8bf9571425193b2a44340522d43488d1128eafa2564cca7b1e2fa9e83349309357d252fe544a086f27a2d492a3a4348b95f684474a790d27ea683f84747f334a788920424c66846912438b1a6a0a955c2a22b96933e5fccd0d64fcc791556424a53ccd5144956f15703090e3789292e0de63863ade4f53b01bd4f4951b0408fe11a8696f27e2d4a29352364f5270b31414344994530a4dc3593d29297a52066a6612b55ca2a3a4f463d251fc6396f26a898494499af26c8a8b32f21643284944f51726e8e8a7a6667c24d151665149f96f25e266c79271134d52909b43453c939151364891e22622e1fc3e84ac9a93d53c9d93f2fa64c29d4116a1a4999171744eca488925211431848a1a378a14742149291e226b784fd1325641c868b4a6a494a08868fe23c44d6f04d2b24890212e2de55c3fa26252b998724a5054525e129112408a791747495844a0e05d2241cc8115a19d474869222843f10750441d2f0beab292a4e1411fc3991b29a43421d2510a2444d895a524ec9785323521))
(br 67
(k 6 13 0x3590a1f46391727a0de4488f0a524431d2514611718e28c3987d5648d08388924a1f5592d21a463af21270e549)
(br 147
(k 6 25 0x5fc9f88916a2948b96f28a51c9a94111e53c4853d14e2529789116144c959752360811fd0725a132a4890a2a08150525)
(br 162
(k 7 21 0x8e8928cd44cb28890cd26c2a8692fa1f40b55451912e334a5040a3247851c3344e913565192de25c464a516f59458c8191e2b244852afa489710cd2429a8668c54fd1909a366c0862a9e19aac8591021f4aa8a52d24a4294948c50fa5844b91ea095116a1744b89d564d09951614d4be9712ca157584b395511e4dc9294f102a085aa522324483d88f2ee57c378c70ce1cc2e8972943351b13c465490c74eca692f)
(k 9 29 0x731332542049d0460d40fe409360444b82050d26a5bd1307f554a78b303f9024781fd132242048d10d1410fe4094f16623c9591325e3485916108f204979352261bc668fa04cd411dc5189f8cd1fc9e8b3704c894f11212f4cc51853d1d1fc598395849a95907f44c4108f09a0740885915f14f23c3987d14d2051d08f0d444c9710a2665349b9772b223d2f1460a30dea08b32264f43388222624847a365282981accd14a53c599352645a84988514608c398de1022a84a86513a2341a8230e63083f8ce2264349f91b25e0dc8f0a508f204890399328a8c88d2288334b313f1aca8892a5e2240dc6f11323c518b527ab884f4a512227e3787f1614d44f41ac37a9e226bf91e1fd5120e23454442a82061505931411a4245170610cc5848b8e603723c584a50820de2a9070ee1ccaf8c50d224a3a46c978ba8a088d16619ca78c50b22e917042668a79410fe2286688d14c22e53c478b319a4891b25c5041755125e4a4b505d11e13c1fc690891bc208309021acb792f18a9280dc8f12e11e898378fe3349b09118e50423c9f88522e21aa094a57c4cc3aac241c1f82d86311e184838c729c4b8a89611cc3483583587521a41c949615647f0a093329451c6b0ea2ccba91709b2d59304931423c9f854d5155c9a9070b1aa21529992203f4ccb308f5c4166a88e618e51c4e83b89714631ca50e611ec783996657d9309f8b320e57d8b18e0fc41097092348a8936315132364bc4742ae868898398acac29f91d15955cb1af2489292ba2ba1ac475511848b81bd9f2ae51c9a9b35041ad6f236053b3e20d4126e978978a08de628ae86f1511fc9b0612a25054f3345043349b0d2226a88899221ac5984886123c97a4a4ca3227e1032444f44d965147494a921a4b446c5aa525e45393b037a823ea3a136448c513a2b497a9228444ca789b11e4f43f824a3a5843e82947318e4bc3f91214a5684791a29e3091511d52521))))))
(br 102
(k 6 26 0x1820b94a44c877474838912f2494959472a60ee4991d1362b4629324d444c8e8929365049797710621d57236234a78750933051908d40c252608d22520fa5c902284548b3)
(br 148
(k 7 30 0x8e9b229c9f94f24223c5c82e49314654cb395d02d249a26aba2e2349a92323c3989f1134dcbb0834ac9989903997653889a761734948982f09a214215372764ac24ca70fe3e81f55727e27c9b1252260f64d89f1ac59c899b260814e499824849687729e23c518d91725a85348549c22e5c8a70d65549389b46c1b224c899825143d91b2de2544e8992cc46ca501a424c8f13e60cc98a32765c9764dc968770d6674aa8991663652f)
(k 9 35 0xb93142d439867d412ed1d08f53c49890a9211915223a5bca38a323c898730ba5d87f1264b41f499122544a488e9361461ec504a286526c27c3790a6c86391a9280f64c9b29d8314d92fe20c5394f11e2a48391353444cb304fa824545044f97652427e27d5728a10a3389710e5f43a86b10629cb290346427cd90bb1bc264b30a713326c9f899afe5cc3483f88755c5184f93f16a28d0706b284818ab9251426c8379060c527c999a1346654c389929a5cc8395f1422d492a261574fcb306b2760abb66a09531522e4419591125fc9ea7e26cb991306f364504b32662ae5045d8972662ce9d8d92e690883b422fe279268c93324a2d4c394b2d210a4996529a5cc8193b292364a0845d7f2824cd3f0c75bc27d3709b166af8971671bc2390751c3648984da8220c3589b9664ccbfa468e89290322e1f4b3840a26167464930de574bb91e24246467cb29332a244c598d92ae1b29f8aba422261a4bb4748194d09f9b255c83a769a82e6409031420548f0ce29c3794917314b4948393705948f1464088520c959130850c50fa4ec9093722614c83977204508a08931a55704f25c2048d0e61742045846d22618c3385d0e614e838691421fa3a0812824845496514e3145093b4753553cc10991252845d84c9b2524ad011e20cb930450902224549492ce1af22e1cc629450c654c9d8971464dc28453a4248c638772ed1d26a172838911b256c3647f1322cd1b0c512323c838b528a28d2f03784691e4bc4f90708f20e43487304515370299653049690244c54a4e02042155121a475191462b44893213c07f41d195043593b31c508998d92265a49d9191462d521166534548434c74bc9394f11e2e4a5))))))
(br 98
(k 5 14 0x8923c9da66869452c24848aa8260825ca12762a44ca0e40c9b0be43c978b9)
(br 144
(k 9 33 0x4f093494d711a254ac91d24e2944d9761bc1764992d2d253439883136142929591124b8514bb5242e53f06f27c4bc5e4bb0652ae60cd71022245088d1365ccbb21e4552524e2564189f14a5683b94607110710e254399a228cbb09f26cc38b9a9e5ad1310728218c9489d1fc285171252449983489f22c1261721850725a474508205071d40766b86b8ee50c4fa4a4a420d132ec8b88b2661fc518a51224785643783710e2544996908f0e21bc691124a468856af21135f53b1165ac8b89f2ec5285523a2444d8a31ec06f0f66b9764d4a28a523a21c4990f25e1071674946897621c3188b14a4787f12228cad92946c11e29aa48a1aae49ca992927e1bc1dd0d2b24742d8a112d49431976112564948a144c9d86b9362524f89312228cb509792e494ab94111e6c826c8704986949491953125434b9837a821d4449ae276468950a4a4a47849ad625699847435d3b24e56d0d27c12524c4a87523a504d741c1363788724e23c1bc97244434b509504a90216a8694f35a1fc8d88f1574a425c8726cd905d92b1229298729e1ec4184d8d714c9496b26689892a2e10e26ca330429e4990f25e4945c88f09e1843f9272362845a94e17248c6b91d0d144c4946b90d1843f8971224ac9986b893304504d914e28cb3)
(br 83
(k 6 22 0xa19064ac4a87510e24c52426c44a522d84f8e62823d80dc9f57c28694afe129434958be06520c8f09f2cc3f89ba1e6082ccc12364dc5a8734bc5c8668b92b4968a1)
(br 131
(k 8 28 0x898d249cbb14f4349f9451224cc4c86f01cd2558cc994b28a1a44997b26a50c9192b2a64cc3648f22611e53c8727e6085ca5e2ce3f8d74941d51d0ca54c4e9371122e4388670f61b2478a5a9a0e6969350ee264aa94314222c6893e0a793650c9592f0fe2e415a5c9266b9351324b45087b0da22c970932261849391d0de1fc4884993626450a2a0c124644ca992b2864bc1f95529a2849a92d0f66b96a0da66857c4f92f4949593f23653c9a91512e514508a523a2d4a3)
(br 93
(k 9 27 0x2362b49394313b26e13619a56848d670932cc3193735c29e3b88f22c08b1bcad4ed290348d726e51c8b8b523d410a7a824ec3d95140c55c479030daa785f2761e4448d70c62ccb91293345a8a94bc2b52705b27d2502748326e479270835ec9d8410da5146ba1a29e1490971a468d290be1b43a8ad35c3997f25e046504cd1292764f825cd72cd250505293349b8668ab9122344aa7623c5491b29a524b69454344a51724e6081c5250c39232e6254a09ae2a24b8868949ae2549aa8a13681894a7e608928ee15a3d8a0a2e49c35cb9116166688b54ac52829e12b35c23c7726a22d252b44f84088f2766098f4a486847a2e2d51311315912f40c8a9292aa24aa484ac9b4eca19631264d44ed133442e47307712544c8d92b29e25c5312951444cb514a5183b94111e50826e519352da2543d9a2504938545252b43454314a24a50ccd0d146c8b88996a24a959454b446c1bc3489f9525641364989fa769486babe2769b89f1250d22248f0372cc4ed1309b08f2be224818469526b89f10d44c5330446c7708f2e45a92d14222d1d)
(k 9 31 0x97049a4a4d937040a4a2524dc4cc419432e663cb592329a2244088aa6e0ad4947316746c6912b544b094506d23a18427c7f08e53cb98630e65249326cc100e612441943525292a64dc4c96128a194c12a2598166e184984963d2529a294a091d23618c418732e63b815a30493494398b52e68989ba5a0378948aea924f94f24e21c31849a5613c9b09b224148ae84d08e52c2f91328a49c9b92b09e5984ed412922d493b121615cd4709592653c4d92e1221331fc2f89f26e104a28652cc3f04f9261a45b07f46cc10974bc24c7725a8684991e0878711664ba4a23c969370b34348d97228405aa9a54c2788314d2cd0d14f2443d8434524279369495155c8784d9372668d8948ca48cc10b3564aa886a562ae46c528650ee284a58a911ea088ea26252979352862b40de4b9290c6474958611665048d8830074990aa1341b92b2cc3880be3293225c3a8f60963c84b84e58c26c298c612e5683fa261bc99818c12c3789e1cc9b20c0ec1684d0aa51c3292221a0de3988328225c3a94727c2be46c4c8e652c4190f0ea50426c878ca4bc95a460da1a4a294d23a2448109b0912b45992634213c3291e608a94942b52d36446ca49332be9d95d1514ac5296b0ee29a4b889434063474cba826043c9515845995311d23620d2713a09f4cc8f22a48c0d91522543994d0e22045288946d0d24649c4f9692c21ed371154d4a29592862b41b21b21d4b5ac250cc286309b1ecbf841304cb86c88f20c9583788f0c650cb598953c0ca6c92b2d650caf92e1065a94903f1b2574c485d2b28680f6378870b6a08b52ee0fc3397f12e8d8a10ee11e5681b4d924c4e9454943f92d08f2e503)))))))))
(br 139
(br 91
(br 101
(br 108
(br 87
(k 8 24 0x2ad1d1a22740a15650d54c4f54102123a3443da560d150438a522524ac8d0a12944a51f0a98c74749c94513a23c3995f24e495310a0ae651c8691d0d7a4e0835054f21a47c53c7128aa5a3208f43453d291455058303e90d12b20c639575cc47a022529a8b98a69572b2a991d24a9083d96529a18e9d9271614bc3288d13514a98847a8254c2650d12724a948948c724a584a290d16a2b43286d1411524a49391a1d51907d0e623411e49473264568a12324e95a13c939850460cc3180d2f62d6478490ca0c24695727211a2184798a1b43e8b51352844ea42a184e45494b26a8c814aaba622842329ca828e8ba96a23a5cd4d0332745042e6869352869c932262ac89495a28a43494aba276b088c9a227228261d4521a2829a8d6a626fd0111d48423cc794b28e20c809312be106b390d29a56ca192b49d33)
(k 9 30 0x23c53ca0932132a99313165fc3d83493912e4943a91f3225149e8ab2965c4628b993215627aa989895247d411534ac5e49c9260a94c53304f51b21c4f47325e4b4a292b21a47c21d3126650855d2b28a21c9997914b4949eab216a20d190b50fa90a3a07d141204558991428e92120210c4991a13206925e6748f8ab2328e90d2c25644689d242344a28ad262438a94a429c2822e9591262d4469325846889d15a40486a9a1329a98328627631c479271614cc4e8a68a12fa474af88f24e5748793f28a594b49592724d42acc585f23e274b0839aa65148793b4cc4cd2f4f44ec1bd3d09a1cc2c85f0fa4d44188f18c54c8fa9627a262a9a52296968ba847a862861ec37906484a085b08a17ccf95f2a6344a18c710243d651314a48f92d28a22c4e92126a9981cc8505f67c4092128a2664e8a09162349a94e28a4384bd430ab29c5cd530dea78999312d631631ca796b2b65d4a288618d1d4642ac214690c22844c83c91a4bcad0b99a2087a625049c96711e54d1d25e5e53d26a2a6a280ea4e2a6b098313d50c54cbe9292b496a3612f49ca985f0d11cc43887a9e266a684b91e2845143185e18b1425044b8d64e4a286f13d2acc795318b5bcbc96727e47c1054f1211f53b13d1391cc479532662343ea620f660cab91f11b14517c9fa822368788d11e24e2d44b94327e43c469a24183984f05a0ec3088b0f231c1cd3311a5685e5434650102692d1cc5354524e14e20c2fa3a25e9e8509a513a5749e90f24e4b53b13b55c47d334aca5))
(br 104
(br 102
(k 8 23 0x348cca3210a94893943141464992360a6132478934bc256acb022b2464175291ec4a4b493b6244646109a1d43686528655442a825942652f07b4a5391332362b21ec7353440438989126534a090221a29c969651e4064249290f23e9410e6999190ea59cad94f2ca2524651f11b2664e55f0f25d4368359324ac8d08d27a1d53504bc46473214a510e25ca288f13624c3086d10246c3e87929a9880e64ca325549a9652621ec4a4812b450429e4c8ad2b29487909a1263d89eb360f2978868a60ba3188694e185250a98a0a864c84ca6a1843c98b32a604505270f6404b69314542965152911a46cb695525a4c4529332ca204a692a1260a6468630e219c4c88d9331cc4a44309343414a479311244b84d13329ca9)
(k 9 32 0x879272363488111e1149b0f624e568590f24e49796d08788f26c8d12951424d591431435049592121a4e43c88f60cb5843ab621a21d4b326252a9894a6615a9d81a49396b23652ca98290b21ed291cc2ec9394224e43c4792f2a65146386b264548a1897043a1a23c9e92d08a23450d191435147310627621a465450f618c1cd331ac097185432e64ed4f0a08d611e9895227628a4649da86204439730ea9384b823d3306b514732ae0bcb58810c631c3aaa614514520c3093b2f657c0f92e204ab83709218c1cca198e1369989a10601eba9591521a494894a9a5a8b585ec831321b89990d1244b887047886a9a999430e221c750832529694f1431843189793b2028781cd3b2ae52c9693331c85101276266a692d2822769e89da3e252a78a6a629080e68c8a9a422a61e97125e4ec8512a21c4a463133234a72942624b93915a2344c94509f9065d8a291b2824bc6b12615a294c71011f431c4990e18e9991515249d35045493847a623495915351410e5a8421ec198958a6214484ad0e615a99a522a411e8692105aa623d83909a07c5142d23e18452c3b1455ac50cc710e12e0ea5ac8f10a21c7307553c4358306b2660e64b8a7b060d68688510e8083988f12a21cc18c60ea20c4aa5652811ea79792be55c878b5a8a0cc378388fa2154309b4ac29887a6621c9915314a5349a94516a1328084198e28a87886a62272999251414853b14f04947550c35a5256cac90d08a3069992b0871529d8a993b2644a4530a110a23c4ec990c23989894b2ca40492899a1a1b41d4991292d44352b1291952706b133264ad94f0cd7308f84da8a23c691421cc8693b2ecaf))
(br 128
(br 73
(k 5 14 0x12943c2a48d1362b48c99a9984ea6a4844385098e1423e8b50b5264264bd)
(br 84
(k 8 29 0x2525789a93113f16123639a824a53311e27643c8110f10f50c6313160423c57aae14a5048511e14c8c8ad23e62c2a8a14cc2486517317e4698125660c26252a862769a89920c1311cd3354c14a9a84ea563e8528204a50fa2b48c93908f4a53308608b2740bf4cca1a76624d488f0be266398d64648d14318c4a4468926684e8a18925d88d89d25613a55c8d92f2c20c652a8654c55a9e116538264712d413d2948aa8264c4cd532d64fca784ea8656c9598926a5948da4e0ab4ccbd)
(k 9 30 0x7912f135133214790ad54c29c3e872ac8428710ba2c8b289b13a66c439695e48d93b0485590d252a1e14e0412944189711e53c439755644d9651432ca4ac86ad2a683c89208d14ab4899a9a31c9a96110a66430a822b227666b12046af24bc4195310e3c98a2b25a8184692f42aa5146287d19a5d4af88711a54c9884eca548559312332a0935236938af8b098e286c58491452b453d0f17a13624e668ad2861362b445ae643d3309d14c342a9a560e64383a8529764185296a94814a5954516a574a0a863145e8ac92f4cd1913d0478a51cc478d626c6393f2be27ea78850fa1d453aca2f4628b506327455d411454bc61c18c4b93b5ec5aa4ea181c46323228a9e853a5655d53029d2729423c2bd271ccc993f23e24eaf89d84615e3e95d055a4e4d90f4cc1f4a784cc57936274978970d61cd272364aca986617a2bc8d0a086f12e18c3595e298a298d27e314b993b2ae26c5790e04526c23ca5252136408295275142952f15608b1ac558e61d41565290a1164683309b1f4639064c8a184e5432f25044cd2b27aa28a1a4e256a982a90e0852644853913a4f4559334ec4e49e8ada6643cab9215cc2949c92b4c450c4c87b11a4ecbe93324e5bc869450ab0c6272b9b1e1395ccad94327a1cd41099a6a4e89a94f48431ca290e24e5e44e9550a64fc4854f54d591271565e84c8bc899a72529530a521c26c2f0832b426d890b52f42957146c2041065ccaf05da8aba95f16a18e3c9211394cc5394a176248bd5a4a1)))
(k 9 37 0x3095355caf9a52e28e93107146c4354308156452d8f14e21a4e855c493344c54d15760c534a1a4a0831844e8a719a1ed0f05f24c5041f53111d3349595714b2ae51cbe92d272574c79a50c259c3299162c4c55913a15f4744e9972b252849a860beb893515a5553318b23a5052713d0ca2b48f94325624c9296a25a4e52731a5d4b89b12f23144d90d2ba495613126a4c080d6308b096a478c7156434bc8851c5314d78a71268e88d11d1a45e4388620a188a52a8a1731852b1454d45ac938a223a54ccd06b2f44ac47463ae62d44758d28a27a086b6a3e11e9389c9455e44e44e54b53c55c309252a6ad8a58830d64746292715764c49d536044e45aa8629e4344cd27145410410510c55909d16a0d6514c197923e214ab8c715a4ac4e87321e50c6114510614e3194a2d61cd3312b24e97831082408b08399411362f48f28a60c0d6b098f4cc6692b1391028689c82046b5844d8a70623357909e8c2a18c508528a22c5288d14123c9d1240d610e40a3a5141c49d0b524c4d8cd14eb48e5852b165fc9f94123e2ca23cb898d2824fc4b89515a4bc8788d50c43d5909f8e2ad857a6a0e627a5784188f16125e23c23d7321e2e65e4af23e35a660925da3a0e61412629995e296b5863306c784cca52744c4ab897ac22c2b58ab30656cb795353c538930a093111a5749aa66266b6828ab2266a192929e2e21c56921e66862d330834c4b50af11d1c44747319a262b695914e24c50ca991f6042bd411572045aa5626616aa185297933e634c78a7256564a081f5845da4e54849c2653327a4e4a511a60449c871264d45c54f2562f42954508126c3480f64e94a23c40a623ca324ec9085cc53c4f5734e45c5610bb56c55c81474a292d2aa312a093513924e4c54313a13d26c2f4a51e44bd5913d31413b1a531454504274468d21ecaf90f11e1369392f1412bd2508d11d0c2988b20f214a5f53947ca1))))
(br 93
(k 9 39 0x2d6468ab15a2745295e49423cb117a2043c8a29424fc16268a4217ab692d22a4042389482bcc129a2c4cba8a4948a9011425b43c94b1195bc2f4b289f22a404ab99f5645652d2be1572bc96ace15e3793f26c2525789891f28e4555b27eb1894858a7223e929590c11620af4a49b18e16b23c4d8e65948a880adaa192d3342522ce2745095e232a295350ca692d49c2bc348688274694849b23e24a6686097a2f25281e49e9828e8aca1a26a0692049b14a2f4578a11828084c4a1a4a404528a10b254c8a90d08e4746691f2c4434a284d54517a2943445e89b24a4347350c162a28a29a28f8a58a79366385093a14a55a729d848d5723e5a44084717a4745386b24e548ad83989d99b2a63145882192e3354306624c56cab53c2761363799324e4b4a9a9e688399520bd50d9f021926214968a5165334a995715249cad83f57c0afa62a7ac6c7837a5e286359230608a74741a54314a41a360578c64d98711925251c9c98728246c938a11bc4295713a25466831a96d78a794a22c0581022f49da9e2992e1ed4304d95edf99315232eb79530d14bc558514c791d29653c9b15654d6712f5fc1f8a5842982538978b18de19812e668d63045891d1521a237a3e11f3042b211a9485d304928590ea4642a4ab0e65782a4ab2364644a89b1a43047909d87b18a468de0de47c8115a4b411a2a68e92728a144809822c4409422d412e5792910a23298832a5a1742bc7d0e60a12c46f1294d48d84d902234d118e294830a91621526891b10219c568a104344f0d21e4808811425fc4e8b620c9b16a31c5e84724c0e62ac20d2913a5783b16f14d59c9b0832a426d9708e5fc1aca548d2b)
(br 143
(k 0 0 0x0)
(br 85
(br 149
(br 95
(k 7 21 0x249570613043f862184c096906964cb95cd1d17324aa098223a459260fe9a84991919a468a0a4e1829d842a7211a628ad1522544c49494127a48c4d8ad0c22546694a23211a5485c8c25e88c93a2724cc498998bd46c51493982808534b94b43042c931093474d9)
(k 9 31 0x6284e3146c8990fa114272b19823657f102318508f60ea4d90622c4e88712e19c2d82bcb91cc5288099a2ce27826c1324d98222c4e8a91b22059714c6385c89311d1721cc5085c8468372bc4a84690e28497ac655452805cc1172499a30c10fe284630d906c95eb186d0d9494139591162644087314c3390633418294939092294348b90c22646289e1824ba9e0690d9474529330af1ec83094a9e11843895136298a78af31c4b8de14a91808d24c318730de25cc99822d4304750632145288713a2540a6b99420c2548474832e4a795e2969797f6bc13147443867232418af2526bc458cd16a29e6c8ad12e2544e80dc830fe49824c6c89519a25c4e87f0b654caf02bd632a62b480906a784f23420ca512f2049187604d8508a62545489914ab1823a178d965caa8a518cb59532ae578970ce13639828480873116418a91b22e4528a798e18c4b8de106d788093106c8b909e9c9152d62d56328a9181b89295e54dbb0c713653c2788daa62a41987310a24c870a15fc4e92f5bc40410a408b513a6c95511926220c055012944648d08e88d15e2fe4b89d365290bf9b22944b89d11a0cc4990159c10a9c89b1b24049908e9af0fa1d45697f2e44099a10625c4392f2c22844e89911a4044a8578fa548d60b91fc4752f1262044d8b095a24626c6f02f3045094f2f40498c52d6564bf93926d6524a4645e957276b195311d20c5282148ca3a334499014bc548639b22760f892a464cc47045499202234a12aa294409292321723352d0304732aa4b40f8c5066c697b0de234808418fe2948505097222c4c88d0a520cd90c119a99842843aaa04c338b523207c178c50fa22c4689b1274cc5097a06099a164aa8a1172a78d924ca7))
(k 9 35 0x2e60934e4468cd1024d49898b2ea5cd19276163464af153554968c48499652825fa020812144cd0119a5488c93227a464d9139454508ab95b25a2f45084c810a4daae2bc5a8c72724fca287517a4ecc11424a5411523652509b202102458930b91fc3d8b518a31c26cc114221c5789920c1061254742f4af97256c6688d13623d6729c198398c663c4f52f0a74345486687f40449811e54c3052118a8e8bd1291cc16b4748f64cb284752126d3d11d58c4684192914a2a618a1b25c8bd19a1cc52ae68e99724e4b4aa81269e91e3345084f2aa26c17a4a1b2b1a820b958d150a943429a8e8c52b658c90a5e1414956111d0d921a4957314a3346386097a45428a2752525e64ca9a520fa548b698927690a7219a484b493b11a24c53a3a2e4ab9212d21643e8b53263143a92f1061fc1b3505734f43282f0a74ec5a4a112954c4f53908f234c1060ac6638609520832145689d14249c469b219a52a6217a3149d893969106264c693b28a4d8cd404304304d921a264364418a52aa2f48a90d2e42d89516a2741728e91e18c20c8e8fa1015cccd0c126c26c6918e37a9e0fe18c4990d31e35850480ab667c9d9634cc91803685b204288610ea2623e9261fc99a5219a9c90d092164549822944a52125a56c5e8ab97b2c254c4093313329e2a55f2da604ae94528e49c9194b2aa4b44f515049a521b43589b5a42155b0934e4308af8a79570d648c932661cc9393911d4b4b284d5041353b16126623cbd0852da5149c9311824952118128a4749ca1a0212621042e90a4e4b18752ca27a9488f0c248ca52e42ca548cd276276b492128a11e20c3d98256d0104c485474208610a2174b294b2f248c9d94524e29c9684792114e9284295b2c62524592720455d0d15a2f4d92fd1b))
(br 128
(k 8 22 0x930f29d8721bc478652e25a4c115a2754d056aca408b2846a9e514a193d1334ec252b2a56134cd02f9264a417e08c931a225c668f223c18cc52565884282c4cd4a4b486f2de23d4104ad65214479ad28a2c4a504aa82234162a79a12fa63cc49411392fc3d96f4ec478920498c711e1bc999829484ea825b43a817e9c96f2be4a4abae650c9584b982588ad13129450c999a2126595451a4454a093926648c948c72be23c959322769385344cacaad84c9410f61bc4693b18a5089d94326643cbd)
(br 144
(k 7 24 0x9c92d11a2d4534c12f2514ab8c71694d4b78c51793445355b1411823024b4a694108b12e5c8c51734e4b11412e6c4a4a17229499a7a093276a08a091e43c505bf08d6b4850b927a5e89a8b107925c628c11412e42e4bd10a5bcbe9424a44b49c9825ac4a8a50ea57cc49792d22ae458611392c45a89728256c2c52d13d285730b16046385c93328a604bd0b94a51d)
(k 9 30 0x1025f93d31e49c5a8950fa2344ecd128a5bc1824c86096352c305150d120caf89710d59425cbf28a49d4f15729ead93511d4ac264c094d2664ad2d0a1860a9e1cc99923264a112b25a5bc9396310648c4693517e4f48e892062304b10a11a21ec4b91d1bc1628e94322a22a4b4b92ba4cd690bf1351826893316a22cab89313a31cae8514cd039a3a608588ca22c998b513a0c2638c09573445e45898310625c5cca7a764acad943434528f215d1e4490730a69624947918e969270d102dad2304794540ab8b14742a865334931161a42e68ea9a0499828e95f2b6b7860aba12643d2524e25a8a82fc691b423a5f8cd182314970931021888e98e2b424c9d15b0664ec348c12842c41b46948c3443088b246529720370da13324c2fd0f10618c6389983050f24c3192b33266897474475152e43d88691a2826888e94223a3443087b11a5290a9888e97a0bf1629d91d24624a2c429a99a3a48c4cc6292731231cd78992869d8a7942b98c793329ea28d097a11d5a52d13317d2f53d14124a95899aca23a23aa79314543048a91d5bd390d119a2fc10d250f62b4468a086883d3348a87b03d2c43e86915a19a4e8b50d123a639260b1454950bf29e262494bd95f11d43c5a88326a17ca39832464cc534cd22a989251a248c9c93514f1f4a59472aa1ec5c8b52fc9305d10f16a60c9a9264cc9c95529c2f615f4957332e48c932664acb2a820930712042eaae5cc1b48f0dea18478af831d31172b19832864549324623a5f84914743c43c4d16a4cc378d206e43caf88724650c419330da073494418f22d4b130420c57c2e63452553c879830e24d4932ca4cc918a50de4c88ea8a49c0d121e29e43c19a408751312143097e23a34b122b45a88313265cb289d18e55491ae650c934f408f304d89a110261caf9913022fca0a3a43c8a97a4b529)))))))
(br 101
(br 128
(k 9 27 0x2d6b095255a064fc9c9210a7a369d8a18be2361984b90364c9487712f0219564795f11617c8f90f29a46d3309760c4843f04489e3045088d0fab984792214a1dc978bb18a12e548de1121f44888d24c2ca4d9271122348c88f2524cc8194e08c9229392910313625c4591f11a23c949525f8c70b285f889554aea4ea98a190f2de12e16a0e22d94a25e1c49133e11ea98448999225f84b93307e68c9d92b252c789990357c2945f0ce0863b84dade93893090a4e538c71ec4cc5307b155484c7848a060b612e4895614a286948c51422298b2de60c26d7308c8e6a989d90328246424455ac21829490f2aebc82ac9b1bc2845309b24ca68c75642e616b23c505531568191512f4ec3164ca364849ca4e14c3792b3061364992923e3148705ad275ec4882acbe91e99899a862d49d9571614ac8f8232aeaee2b4b9897336624cfa7213523c23d4d4844e42fc9ea425348faa605708c8aea584da7e9a84508e26a5f82b8aa48421d5323e0fa2448c98a0bf26c8c9561423152b0574ccc714d0bb26c5483e95657423d3308f55c535432342c29e8a3a424e42fd570e62de9593b2865342fca583f0de22c2f9212aa1dd330992322a43995936265c5693b2aa17c3792b0ab4cca1a6a1331bc438a997eaf8a9a3e3d85287123223415c529652e614c608ab11a4d8a195a2a62b24c96a26a8f85555709e54ca191f57c1f4aa873119294a908f4cc464548ab35222c568b505a104bf4a513)
(br 96
(k 9 33 0xaa9a92526654cb28ab9270da57c998438b2635592728c85598e5543487d2d22ba4e49aa82534654a194f0c72a6ac9690896248c86acc4af2465352b62269993d282908bda3613d17d5e465d592b6495212d252c10e2651313657d19142c48a71565ac498992c25a4ac98d0aa1c4ad94b2a63e9772ca46c999415144949f890892a6a899334ec08f48463a262d4ad91b28240c998a71524643f11909aab2554c59361049c94312557c90849c572d229cb98411322a4af8711f4226c0b1214cb294114b54c484558e613d13289b5246c56533046813d19132c4a265dcb288caa646c999415141f93f4a426d2b1892722429a8a947c9790f1252863782ac8793654c9488f45446444c8d93916a4ac998478be4ec9b0e65fc2c81244486925246c9991e2524649d9362322c9562329790f1132322ad5f135232538398471191549d97526644c46a3e26a508b388c93523c8fa8228210e8c92b49c2c2479192a444cb994f24e17c3792f2ea594879692be4f44e50313346cad93b25647c5cd410bc1524790f25e4ccac9392a6136af8512764ac8f92753444c5082f9412ce4fca595f21e4a49d8948fa4ac9b11954c208e213d26654c939421f4ce91b4851d04d92722a495210ea1564742987323e8c89395a26491)
(k 8 27 0x2ae4944cd2b0ab44c5858104a5548f8b521e644a181c444c44c71294498ab18ab08730a24bcb688d0d216aa09690629335e4498712442a6bc823d8b2f26fc7102f2acd492502f17923c810bc94a4e59d0371224d848b4a2c24bc9c98a47d1d0aba3a02b91e5b4a98bb1c4498c5584ac8a71561444b97d24a2290f14311e1ac2947107124c8f90e1a44288b0a91648f93906225c4689b18e8e8528a20b528249c7128a1b42488110a1dc4b89308f2a49109312221c2502506b4f4ad09b0971ac3904596a2948908729c1365498a4ca3214a53c9790f0e61f4612762840bc98e4696109b1ec388ad12e898790b98a2abe899352c25b48792d15954d8925e504ad84fd7d2e654ca08a721e4bd3b14a07b224a09394f45ac44d392b68e89c9134cc4f51b1412664bc9a90f23ab488988918a5051f484242a19532c252c8d9031324ad15)))
(br 99
(k 8 39 0x2849f8e64f88f2565bc5949310a2bd012c24d9250564c9450964b494a722348e8792b611e4888127609291e11c50a960d20854049993e154b99451254a427d190271263e83486a09327d77049a328e8471024d8a1a7616a259821365289ca3650411d13e2d9232324d8470962045a8a50de23a8d86122a2fc8fa4211d2846b05d10e2045286093e1024c93307f48c9584b15e4548c8912b409b2846254311e54c4691f2643e8af12213639818a89a02429152824749d91627a4044094d24a5ec969152be504948af23a4640a60fa5791d2324ecbd86717b46c44c4726c5386f2be608c517e5580e42a96d26a23452a2623c6293b08e17c8f89f0d629c5691b364236559230ab3047b11909491d1435052526648c488a0a4223a244b2a3228633823d29454484b2915122184ad26cb91011562d48f87b12627c5393b236142528809365d8579211764052f)
(br 76
(k 0 0 0x0)
(br 93
(k 9 29 0x5688f0b6ab901246136102929a91629493910150c6296d13eab8afa3a4b44044048e87b13e24a32152558428fa89880a4e1122c4928da20615257a5e2863982051d5a449c475130da5d4a69432a65b4288551625a85794351450824c2c4ad13e25c1c90104796255c2592312657c4f81a4b12f24f43a893112509360a12b4298e21051318a15a57844a322143e92f14e4752103994529e14c9592525a454a192f15e5689b142474a0a7609b2762ac57a02528809272de1ac3b95f0fa1e4404892fe59cad91526a4b49494523a2c44052b24a8d810251c15e504ab1369e91e4bc1412ad1d4d4aaa9e5f48a95f14f46c8f9232424043b88ca8a1cc2364da761191b4a09290ee52ca29232369383e89b24e0ee3991f4ac2d25154f246a98a583e8aa2bc8d81550349c4d85b2b60de4bd2b242538a287b2461d48a921033a4693892a760b68189da36a180934a4af2341f447057a522044b89f1541553d07d1c45084a4af3422c4bb92b24e4ec9c93d1424d83e94513e47c4b98957c0dca912512905b4657d2a6a19751a12beaa823c9b534ca8a78a3a865ecca9271a42cea295527a5d4a6a6a35228a495191a109f4955725655455d3d276284ba9391194d55918927250c2a95527a5ec9a873119514c694d58455ca19610a593f15e4d8b611e9c8972a61cc55a0214729a29eab98b15227c0daa5ac29493d2564fc9d9352ea47c0fad086129a5645893d23e4a454a721cc50a3a07e06e3d88c81ed4710224ca99394a44653f1620fa3a88ca4e27228a92a7a47caa8bda6a534ba91e4ec2c65bcd29772ea5349c87526a4783eaf647c1f8974744e49e93540426c6121c2865783f0f631e0810dd231891f45641f12e478a1abe1432bc531232be5083b89747c2b45151905267c4f8971024ecab95f0af1f4b093d2ac02a47857162284af83f0e647c471354752144cc1)
(k 9 36 0x2c21564287113e5c87d0e629c4b945322604448b50852bc23c9107156c2e48b15a31446a4a4d49691514a12122c398499890fe49c3b86f0fa1e43994508f2446c88b0b62bc6293516a23456a4a1190b90e66446913e57d2511a184b29290fa164629561728e86c88511a4749a8b52ca2947144c4e4282929b29d894890972998488610e247c9691510240c1364ec8511923c6293511a92a461611b22c290a4a48c49d530ab4e4b288d2821b28ea9a2c223c81a021211561c48e88108e3148f87d16a11e80a263d8378478478b0a3a5e51908f49c232b088d322535131191ec1bd4309b4a491a4a4ec44c2b281871296574a3a3247496840a521ec8f8a0a861229193b2a64549c90f21450d3314d404a901234a44987926a49d250e6364c98752da1548f0be24424d9907362c24d5312507625ca584b9365ca261b2818928934ec4a5411434cc40d150914048e9622260d91622e4ab18a1f525286958694504a3842a76b198f29a5a50110122c9a92d28a2528e85ca422460e63da4a2724a4a29354cc2ca37a862022b81565c90a404a2a562720fa9490124c10a9ca06094a3a4d93b1221729092b13b206808e2282474589212021ec494913642944acb92b51b))))))
(br 129
(k 9 36 0x1acb9073232458389260fcac9132e44e48d028a72a9946146478b512e24a5389594a28a2e44993611e11928c5a9261245295324428c5c8ae14626d4d13958411654cb92a258c5a95f27625c23cd90ad96b2e49a8c50b9244b08276b597262cb0952518528b611e4d86510a5349f0919b25884987d2828d8cb2fc4cc5a836465ad64ac5384288a3142fd131361723e98b0bf58432d5f2769286945c8a72265f96141c16c65a7211ea68610d92c44e51b2ac5454710e11e4c8a109f8fa28249c9106d26c17847afe1222795f1595348d8a788c98b4fca09252be1cc9591b0762be41c958811f42044f0be4391f30408f305471023d8164ab2365bc3c8a51261566c9231622e4b307b0b924c548a10e255c51c4cc4c9b22844b8b510a11e548928e64f8a992529c28e5c96606c899494b920e23ca2a4607b1024c8851520458e22a54723c3995f1424d854c9289f27623c990a2a0e4d96224a10226d0723e2cd4d0a5a9e48d1b03796f23c14ea989994d5848992524c30e53cb7926c592b27614f21d1b1235ccaf84992e2ccc105aa32659ae1722642cc2565c9452fc17e9199f0aa51c930934f49d8e22963085f9622443787b0a38e22d44f93b1666083795611ea68872bc41d2f04955720e5349783eac214c4b98b14e14724649c9589394e44caf8939128c9560a709313e2bc6f46430aa613953cb79272464bcaba3607907d28e48c4fa322c44d85327a4bc538a123ca330412626d1914647c919251965349d92f23618458869204329791162d424a4785119629c1bc8f8a10408692ac1ed4724614c8f13e11e539822463284f49c9825d4a696127614c898650c222c978b554c35d1b0892c413e11e919825dc4597905f53c498a72762d49b14a18257952514bb)
(br 131
(br 108
(k 8 26 0x2dd3924253c6399330654cb58c7146b19a33065cc3b97b14e22ca988723c31d410b7314938504ce84f14e22c5192b2e654c3f96e318530b544c31c898bf1624dc4094121e47c95a7617eac892a321570714e4a30f25e49096b0910a35049096b09b2e43c8632fc26ca511b2425e57b16216e28cb50b705fabe2d43b92b0d6518a924c2fc2fca344c2dd2748c26c5a8a528a49c8c9732be2e44b95318e6b8464c714f2825186125625c51c8f15249caf1212724f92f)
(br 140
(k 8 23 0x5a8bf48c4588112262ca289196f2ce5e45789b97e246489492d2246a298b4945bcd70b518227251aa626eb08978408d724c9909195627cbc88b17628cc729e0d61026b96718a1f44d8ab11e1565f85f93e2c24b5a10d71361f4c10bf2bc28a28a9e982144bb0a2a8e54c62a9e09948c4d4969392ad71081132132a999f0d663a260a35044c8d709ea4692896ac253cb95045c8690f626c9f89f12e2943c88b15263cb1871141264a797913928c54d710a92ecb096e08921ca7)
(k 9 33 0x1846393d136608bf2c2558bb1460c23c96518a9c84e4ab1461ec5f8519765489191610448c8d8a52a628c3784e4a32dc3d88b17e3885dad6156182182548d746c20ad213b4e4b08559524bc92849a9658c248c72d665854a5606f26c938751151f4810c58c715626c4288123e2bcc118a4aca716a139304538a314a68cc19732a610e658af1ae4bc5489f09b272614a689f0fa2bc1ca46236b287b116144208c50e24c8c8af215612615643ca597324e4dc348872be6744e55346c31c5d89eb029186b8f211b246a0a7616e23d650c747cc12565e420a921361262ac478d70ab54c4f98224a51cafb02176918b0916182548990a25e4890ab196488a08498c705ca725b89c95616e478b50b75ac8789c8ee8d92f13e1ec4589c97616e28aa08790ea264da98d112314bd95f0f628cc29652d622d2312335c29e504628d70a22ad1b246a9821e27c5598e4d8bb112282b087b0ce1352ec5b87b19649d491391c45283090e1e44b8659222d4458d711b54c9ba965e42366085d95621c304d714e43c4888b16a5485b8ab27e48d2b1025089e85041f4bb33a59444a4627a958a09ae6089c94e22cc794f29a5e55916d26a3151305da3627c898af16a29c979530f617e558a32c42dca082dd730c22245d8910f21c46385d9422d616e59c5087d2e4810f62824d85db6a1763582ed493045049328e9185b4b928ca7821e5b96b28a57c9697311216e4f4ab26e0fa18cbb53c2e5230611162ec628c11914e4a9893504488b118b2fd1b0508bb18a8d8c71822244f860a5e26cbc8b115e53850857cbb53d131530a146c1f5230b95e44ac6f13e4bcaf91335c24c2845d8931134e54f0a15045b52b1393140fe439161ec9384996e4bccb0711122ac658971461a4224c124e0791c5232d521)))
(br 135
(k 8 33 0x304488a11625145c84a4315211b2458c135e2e292a9e2d44a56b16b29c1f4bf152284b72664b49a92f2ce8d84d8b72b6484508bf31c25e5ba324ec4ed3714d47c2361624d8a31665342c5211422a4932be89823c5f8b914a564af8b314654d1316255ca492116e5789295335c46c4d91915e4bc6f1330a324235c930a7252978949451461a4b195b2261cd191512943145096e06b9263129d9672f657c3483da3e2dd291425489b92114f4ec9132c4a444c2dca346c6c8732320a7b3a465472765e4a499334611c2f97f2e6498969352cc05ba5292a364ed5f15b226465530b317153d5715f29c16caf23e2766b92f21c060a26a38a9494978b709b364509492424ec9f11313516e928162929332ea594d946c2e51f25e28d23)
(br 137
(br 101
(k 8 20 0x31ca28a314f2ac1521524797b23e29e4c8a8aa6a59790de1fc2b2608bc89e47c53d530548714ec59959264a3abe94863b2217625ca28991464ec8fb0e2c62a6584c12be28e2ac9b2f218209b4a4ab10e514af93f2b2c4849af62c21c4a51335b41532765ec4387d24d291362345a932315731612a227a29ea885a50812cab1ae608691023f8c4a7e4ec2788f1391bc3d88b055850a726654f25224c870c10d24ecb517e9081f449a9e2b2998bf0c22d4910a8956152af8990a954c6b5393225b46293510e2452d08f1ae0572cc518690621045d8a551c52c528479462ec811252d6558a38de4b4264510ab0de9983588f22c0644fca995657c694379ae314c79372a42cc488d7051926478e22fd19)
(br 96
(k 8 28 0x2a255d4b2e263c4091f2764fc3188f2d65ed2531211b2ecab96b0c62849988f1660fabda9e266b695316b2f646c469322be5487f047ad656cb68b30ee4cd350c2abe2be2048d87311e9987f2a62964c9ae1471469291b2a624aaf8631325b4ca96b0fe4cd7309b1764d5370a8a4a2ed2308f08109f2ed673365dc9f96f2b60531f4ab27a156c584ad572ec6747b33e0bb23ca351c27ea3b0615228e578bb35c2ecb326a12951d6b49435c558b34cc04f2ec3f89f49455abe31e5ad6d0b354c2c2624aca8e0931f4c71325dcaf96b2aea7a3211e12628c4e4a58928c61cc428b64ec3598e3165584caa61ec4b8b11394ccaf82b96646cd9021d612724dcc387b1f4b592348423248cbd93327e4aca693b1374843f98e5ac6c95f2361ec518b312e136145494a8a8e624a99612ea5aca686127657c4b91b0e21ec6c8b352cb5)
(k 9 28 0x13236428c4294b272364ba84e4991462344d8850b9314baa8e26a59973494af93b0c211e4298e8c94f332514af89fae6a397b2e21ec9a84c93d0d613f28c599b24d43d839a8a5cd231455844997254c4c83f93531c9f83f8c256c3d8970c726c48cb30890b922c9f0d913e9994f4e44dafe5197312e47c9ca4a136308af29e27ca98710f657c2d4b321c3653b5441ae578a32e253cb087b13e5cc4b8bf12b2c25c86ca720d2af9372a61b22e4b356448c26c2e46ba461ed251321725793710e5484d8a3166a6857d2502d45192b4649c8970f6184af9731661025f93b11a9285c93ea385f87b2a4185534a42bc302544d92e21146b8870d715118527e6b891364d889f972152ba899ae21b29c90a232af94d05f91e9493b0408a92fc3e86b0b25182a4d718e5cd614945a8b30c2558314c7246508af855d2915ea39a126a4fc639450a32329c9230a2184bb0d70992cc5c94f11626c558bf1611295cc3792d26e2cc919352f65b4a989923cb109b98a2ed2107d2e24d44b8a5302584214a58b931c928b50b92445486296231623cbd8ab4a416a9492507e31c4b95326a23c5896d272314bb0d9122598519320a92ac1fd2135d1b)))
(k 8 29 0x12932c40860a5e0fa5795116235c5f8b70a4a6e5ac5f88b2a62dd1b09ba7229ca98d72e4498b305c96e624b89471294dd4b14f1022dc34871173304a316e54c4996912f1ac578a88a916e5587117e65c2ce609961966b9891734852905ba5259829cc126e484969751845a49109b94b32c9914f2f68d85b9211874bc938c518e35cb914f29214e2cc968af1965b91623658a560b95443493f2764d46089ba92ca89589948c0b71ae8d8bb2ea2464eca89b92be52ca9aae6082651b2cc5f81669b98265854b122e4b49590cb4a49ca821414e44c9512c24a493af22de1792fcb90c131c589691024ad1f)))))))))
(k 0 0 0x0)))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact one_case (by decide) closedAll (redAt hr) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 130) (hq (131, 1) (by decide)))) (blueAt (p := 106) (hq (107, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 100) (hq (101, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1.H3 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H4_R1_H3.result
