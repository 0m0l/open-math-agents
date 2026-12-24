import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H1.R1.H1`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 6 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1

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
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 105)), (Nat.shiftLeft 1 129)) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 101)), (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 105))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 93)) (Nat.shiftLeft 1 137)), (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 101))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 93)) (Nat.shiftLeft 1 133)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 101)) (Nat.shiftLeft 1 137))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 93)) (Nat.shiftLeft 1 141)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 101)) (Nat.shiftLeft 1 137)) (Nat.shiftLeft 1 133))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 93)) (Nat.shiftLeft 1 153)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 105)) (Nat.shiftLeft 1 101)) (Nat.shiftLeft 1 137)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 141))) :=
⟨(br 132
(br 141
(br 138
(br 80
(br 93
(k 8 31 0x398ba2525041dc8116d644ba9192aa474d6b8226ec684648159c174264730c413c6eb4e14eb983988214e8983591326c1ec7d047a5e6b81643fa5e104559430fa44c1d11322e578b495529a26ea09311ae2ac7386ba2e52c9514d282554b11d2262504a68f212a2ceaa95f23a4aca29171823747488a153504739171d2ac824cac8852ca4cc1f5551ba264951ce33c8c8511611a55044d8852da4648128a4c48e8e96144bc3d86528659cbb92922e57c468c105226452c5d2b21dc2bc9795a44c678e94d463466caf0af5fc738cf2aa4dc6353122626d0d)
(k 8 21 0x26a598ad2ce1dc2c2409ae23c4985994e0ea2bcab17f20c16694aaa1668e92725626a13e868951461cc4794d14a35cb086b95624c5355528225e8c8b090e2da8e9961ce5044bc869590e250c8b843ac22647493e24c3a439d4d5542648ba6e0f23a45992705f24c4c8cf2b45852b0ad2aac88ac955474b513529653ca29610e2254c294111e25621c578589ae65858b5a4a4aa84391725252caa9132cc32cab08743467a6205926e20d410e92629a8469361f421ca50a210e4c94d252434c1))
(br 58
(k 8 23 0x2ce0a98c2baa8229a3894b0b545c266aa8a08bd50c4ccdd4a42eca58d61ae3c8a1a262a653452d5549c5552b14d282a28514ad2ea374368a517a1ba57c89937112a087d0bd0c259ca98a54649596d132978938a6a6e1ae978990bb4a48b8c70d710a5e8a99ba4ac81081282514510a098146456a6a3a422e5694d252504aa8990d621c748dd3043751d09529a5e4438bd14a45c978691122be2824bcc72ee2242f4d714a45c438b514543436ac23044d56d2fa1e4288e95642ee9b94105eac29794d25250c608990d628c438450da20511)
(br 47
(k 8 28 0x659ae4dc5349f1061dca19624acb89552522bc534ab17345c8e874a2257c7388c99e1ce638dd0690621ba45c950c227c578c707133c2c47911910d2aaa695f23a2ac9592918e5184a91e12a5289491923ac089b87489f5c51109b4d4ad12f26a2544391214a25419e938d72b43692f26a6146ea8218e12a5688925e45c9a94321a5f4a587313e4685d845d4526a6b92b16153c6e88f1d226a8c8a2ab61624654d071042a9ab890214d5c4ad0d715f4d4a6a8621a2c4c296d1064d47492b5645349baaa4742e298a2237e57c978cf23a375412d445c2b42c53757c9493125e62c4c4e90ad1f445ccb16615a3a47390610a26caf88f2ec45d2b034a1a136568e70fa15a164a511216a55827d271063985608943442842a6a2086790d22e1ac7491325e2ec73a66374c1)
(br 36
(br 136
(k 5 21 0xa29372e64a4958c71765d4ac92f16252ca6941332262448c10b22045e8a5)
(k 8 24 0xb9a5e162a58a6a320bb1ae8c8b51625854114f44c27d452b221aaa9291ba2aa514e923a19e5d45cd5325e5f46e89aa622aa749131ce262535196a417a105a91122b4ac93523a2043e8c11ba4c85dd5f2e639c6e937153464aa94d0aaa9e37443a522524c4bd96f23252c539371ce24c99b5e01e5352709f4d40c65684194f2d449cbb04639c3a4933163746584f9662f44c4b10bb1ac2aa4087d262046bd9332542c45a94d0c64a43d8bd18239c4105894624c5284f8362f45982b0d631c8705104f8ad28cc117a4c43a4b99622a88607d18232c9f0bd2ec2d4ad0a21843a4b12523745d17326e4a4978dd232534aa8e735c39c6b95525289ace2ea5bc8f8b126e49c33d4b0a2a1a8b8b09ba15a8e8e92320b16052f0991629a85a8dd22e4bc4492b2c22c22acb318e2c26b8aa99644c74a6211e252558871d24acc58b11962cc2c47488927c2344bc8f2ec4c8dd30593))
(br 142
(k 3 5 0x2c49a8999d250433)
(br 179
(br 25
(k 7 19 0x9b10e5653315b4d453d2929a67427d112262be4454312952c8f84791929621d370cb252555271ce29e3a4869131ce49c438dd2324c440a5e2aa2c47495f1ba52c8982c9354646049b1714dc739762864a45954529a52c748dd23215a3a49889b232589592aa39cd7)
(k 8 23 0x5a5311533a4a58dd0bb4644354d2b24a453c7495b2264648688118247ca593324eaa841a6e29e20c5e98e29a25ea295b2e24445794b2864cc2bd372322ee9a955136568aa90e162146374448b321c9488f0ae2f44d9ae14f2b44c4e90c1434304891314640eca7a5e136658af12912a598659ae082224608b316152c4a8811d28b93e39c31c0c218c8d26a568dd1962cc2d4951112f415c4794329e5343789535c254b102f5531bcc194d1ba52c9b96b26c31ca68e90b22f46090e1761ba318889ae4648311128a6143e91f2b25349493755420c5e8710da464598bb11a304af89b1023a4204b50c190626cbb86d0ce2040f0b51664bc5e9551066b82b45d2c25782d57111a5548895f1d24387492a16a26c5688912729421cc11ae4793e39c1d))
(k 8 21 0xb527c8c9551824bc5bce90e92bc26ccf09b2ec738958e945c3a4c71311594accb1ba1765988b955232534b793711e50c949ae0ee296888bd02154329a9484aa6e308c716219e8c91f182296749131114bc1e458a1a25e9a8e72b42d45e9912ca4444692928a5045288886ba5e25e5195f15f5553105e9768c88caea56416a6ba261ae26e35c9f2c46e8ac94b3a42c42c5191714c4749172ca5645c46e8e9514205291315042e29893725eb08608e91ce33d8507d119534588dd2f416261444a622f4608812b24a4a6a220eafa26a614b088f067a627497522647c959332865643a495aaa25ea68568b32aa2ecd4a5239c99)))))))
(br 93
(br 110
(k 1 0 0x0)
(br 103
(k 8 24 0x14a0fa174aa8a103b23cad0d60f2a784688f43426e569260a63d89b96621a23c4088d1429084dca14c424c598ce07313d23c790ba6843489925e2952714b1352851307311e1a49a88517a244209310d62ac7709eaaa5d519023ab88510f209c978a124caa839a6a9b850a4e19c4089b932748564b991d49c9e8e92be53c598b0a2eb282421a4731322824995a2945096a08f4f4aa9532664ac3495f25e24e8c94f29645c214a10a13a45293e24252ca295514a2443491d2b627c5ad4f18561c428b58e931617a4c84123a93897abe24c23c428ee30689874ade226d389389f1e49b)
(br 115
(k 1 0 0x0)
(br 96
(k 7 27 0x9e82c50d514c296508d1c49494d1568b9311325549384703d9225989794e156358539420fa4d84d8be24e478588ee16229c4d8a52aa1d49f027a8b92f1662c455a8a26c7f0ad29c4783f93e4cd210a125e4ed131412424d427d3d0ab4dce9)
(br 89
(k 7 22 0x15e2826b92a52c19c4a89f35e20c529620cecb8a988e244bb85a8a509f2548689d94227ac384aa6a5149986716d0ea92a9e90d5a453c27d3d4bc254af1952c21bd312fa8b88f0588ad23a53c9783faee8b93b0952bc4d88f4dc54c2549929c35c0952453d2c20f68683da1e1cd170de26ca09550a74649b8d603f8de9789e0a51ae0fc5781f30e244479412224f4bb8f629d13)
(k 8 24 0x32c692be2344bc27c7493d17323c8c8f61425688308f4ec5aa4e24e4d9970851622d4318e908e284510c929a4ec234498ce5d44f89528a57ccb95e2625349793b0de2b6568b55dc1ec578fe0c61422542591124e498bd11a9b89894d17a4849b849c7b16a2f49f11a3b8508564a111a2f49e8990d2244328f64dcb0a2e13510a11ead8f61543989095a57c7493707b254ab0a10e24bc9095512a2622844a86f0ad12a2840bc8d1311c48ca5e0952ac450951dc284af14b21a4f48789145c23c4ca423d85096a16a4d9ae11a324a094e02b89e1643d95a15a318ba9170f649c2a9652542f48516a1424f8d3a220591192849f0e6658508ad2ac22e6585323249c3f85f1062045589116244caa86b13e3786588511149c9b02795a4644a8a1122538a693d2aa474991612560952649b0ca4f48c8854c42429e890a3215a228951424cc2b5373a4a5))))))
(br 147
(br 90
(br 110
(k 2 3 0x30a5691d)
(br 142
(k 2 3 0x27a388ad)
(br 54
(k 7 18 0x1552323a4bf9410539d2608bd1511ae868868c1684282a6b1a1829589a90d70445d9122201e1448894107619c958932aa45c73a6227a24cac88311a204a08b49d2464738bd21a21c8911933c464389171565644c49508f24c5781784392647ccb132504c9)
(br 219
(k 7 16 0x38aa24ec978a69422a2d084f95e2c4544aaa6225e88857a2e39c4bc304ab08933d4113b0a115a678af0ad14a4acab2224c47392f13d2ca8b860ccf25ead8a08e921aac88ba86a585293113e2ca4f51723e4189a89914f4c4234bb91246452d2f0be2b2a088314a39d87)
(br 24
(k 8 22 0xde4c8cb156534c593b04924c738a72aa2944389f18223e0f2538572de4ec6589b12607c2245b0de4187389f09f2b4748cb08924c6855b1461264c84c8e91822887494a2a83589e8ee1d49d883126126569130c621c648e713e294295552ae5785282f8f23a4388ad0b6a88c58ad21a4d49e89933c21c988cf14a444748b4a5e4dc5883a5691442d297a2639ca084a8cf17445c7719c254658871ce44c1a4cf14a2c4748678ba14e2942b49f3042b426cc11ce3b8568d713e554738cf16c2b)
(k 8 20 0x3b8226559ae21c3a8b1192d0844906112578868c935a1a844c63294294978e915a1c49f0889125e8869351352824f85922210e9893d17a6081ac539821362c9970be47c5e49d84123e1d50d0ab16b27d4d1a11e4164a517a56d4b05117a304990891324a84c52f2aa1735a4aaa6a4dca193b131444534c1a822b235c20d312565553d16914f222499312aa11257849b062f822435b2e60c5389f1552942256552c4d4449a129a50c888e7316ad835c85256254d8898b3a1d4408712aa6247491115a2655111926239c4fa3eea8568358e621c62c8912b284a088c89f684cf))))))
(br 54
(k 8 28 0x4293d27c4787314d2bc868ce86484d9421365898d0d72154d25e5fccb0af29c3248ba560c94c49a88327639c3a941102234958a6962638ad97308f2322bc3387d1060bc35ad61ae3b94f0c924c4f49f1ce4bc4d9171ec27a9889d94256cb58e70f6c2831d551624aca50a114a8e8988979424488c8a110a44c4499e3328889a9d218e6e853886a6a13529d5522226aa69292821924285894a4ac4d4890ea2d64ec8b92f13533c6589b13e5084dca526a748dd304594215190c1224a689b94a374bd)
(br 66
(k 7 27 0x5696f13644cad93d25e21cbd3424ec2f8a111e2625884f94a13e47c5705762c3581363d97a23c448a51d249852898962284408951924a49d88f13225e4999614232c4d88f15a25452886b221329e9132ac8e82945714b62c4c91d21a204388e9142678dd14e1132b44d4c28a728444d712561ac27ce91622e23a4a50992824f44d5a12ac4f529135534c1)
(br 42
(k 8 27 0x1961965681b713c388ae174ad13e62c5188114e594589a12561d2528aa875264209820f22ca5297a17a2b46e8a72aa33c6709897a17c539411624a8558a0889982568bd0bd4c44c4b10ce64897853a26564388a311a444588a51d215a658891bac6867a3a18218b304ad12a374594bd0c11923a9220a2564a794d26233c438ac956654a18930fa159434749312ce24c3a9575542ac950a31564bc8eaca2b24bcc908715a4d44a9620c14342ad652f4554dd1111822544c8a3294c7)
(br 30
(k 7 24 0x2f45088d0fa1241a85d07d194284538cb0ca535351313129585e9ae244389111d226a20cbe92f2224649495927a1b733c5715e534de8a52b426a5084d14e094d28508ca21c388b110227c4887d10431a1a8a52ca4c827627c679672225287495a2c49a8988f2545a50b62443385695e15a276328e71d263aaa060aaa264a096d4d4bc8a53221c4488d72e231c4489a9d2464c6855a1a2f4648ea14a14a67a3a2ca554dd)
(br 222
(k 6 15 0x3a4c117a254284890af19c658608754ac27a958e92941ec7323a3742f4518a70e62accf1192826148893d252568979172b24a4a091d21a53419535073254534ad18d1d4c9)
(br 88
(k 5 10 0x4d50d1d24649e9310c7254194bd0a52442aa528711d24349e86517a14445)
(k 8 24 0x18d03d9025e83508617a2885f0a1304888711d21821cc898870f239c7493614a488a68c11a52948e935122568634979171825c4a532c4d48911725e39c898e912a1cd31050982634568990d61a15ac57a262542b4b694d0ca254bd1124749895629c63460865a2e24c634ad167224c58e725e1824c91d14e518dd0608870c616c3394229c4488112615a518bd06a2acd08608a32942f49111114a3991d33c23ac694d29e554a08c8a5e0896355908944415ab49d24f4634ac93d10e64846481262444388992aa25eb38a98e725e4a8538bd0812948885295a1444f12f244635591553a46eaa2304c098e31a09e608bd1ae2222d8529421973052b12231a4d46095a15a27c558e61ba5346095510427caa8c111a374569324744c45e8891312947392f0912b45a4dd182604c705585e95e2344992f1ec4887115a304c90448ab31ca70ab15a31a5e85e8ce61cc094b0a51cc508c133dd5))))))))
(br 165
(br 66
(br 183
(k 8 33 0xb5a6a6b8bc992594d68dd22257cb095b2821ae3b827d1928413e6ba1a53c898a52e213e3a85993d2fe438bf99e50c304598cf4dc54c6791326c57c7491316645c54ccf5f429a5389111a18c2f8bd26e3241d89b17321d3b17129e29d29027ca52d427cc11122f417ccf1369584f4c193e54c9d89b2b66584f8d72564ed1f1ce13154c4c5850634d4528e70e74dc3f8a8ae226e5689ea2e262df8568c94ec4f5291510894d52b0e750c1e43f8e910e3747511333cab)
(br 63
(k 7 19 0x1511534c466d4d2221d49484da6a4ecb386b90e1462f8b888f9ae59826c874bc4acc289f0fa538cb8d721a1f489877156254ad07d2e22cd371ce1854f4c58cf0b35b47489bad235c2350d1355344354f2523751709912966c8997f25639d43)
(k 8 23 0x14525630e30e53b0a5348f84face2a61d8c91131531bac39ae14e9483e86ba6a438b8a7630e9784389f4dc18361d5f50c738db92b14a5344f8a71ba19267a2e1820e25394d16228cb38cb16621c15c6b8cf3244bd3707750c7385092b1d21ec6e8bd19e8b89e26a4dc648cf1ce2ac8895f2820cc3a8c29311355fca10c94bc9492b12b19e8b85389f50c124bd1660fa6149a9432ca5049595f5c40da2cca70be534949830c61d46593719239c4da76ab8508538d632c5988f8be8d6374b587b326594899ae14e1568b89f54429ca30a74ec13e5390613eb388f8c616a29a608bd19232c4c4d70da22629c518a52cc17d1255727c6f11714e2c4658b315723e4f89dace0ad2d44f8a132e32c55d2b1ae2b88b8cf325b702f1ae2846085708e27c8f8be21c2ac35c304a719e2794111717c3258317d55c45d650a72ae5ac318750be59c8b93e29a9483590e19e8fb0e39d9b)))
(br 48
(k 8 23 0x1945c4ad1ba1d410e3a8d71ba235550cb1e44d49ea2e2324f43584f90e528ac85ea6a5b46086e85719626a598af5540ca2f4875942ac1d5351141964391725420c5689f0ae3785bc579662f42884aa3e60cad8dd35c2515b1ae5185984393e26e304cf09f1928b82653732632467956119554751171663784396728c2ac9a8b3a2e374d71541146787d1465946e8bd1ae32c4a8ee39c2fe9a89aa7619ea69292c22c29e83585764c5543a93555c4d4a32be2bea09110cf4ac5849597f4bc5549596d21a594324c2a7a2e2a68b8a6a4444ac55cad1d2a0b6e0f64444196525e45c448d70ad3243c8aa9962644d4b111a15a2c4a50ee1564a85350d2f4130cb0d72b45889d9664ac738cf0cf1ce45c6588729a6488b8c916639caf13c6eaea1662446e88d11227c27c950ee20c2e8a50992bc8885f1d225e25e6b8c932c2952b0b333c26c418cb1660ea4f84f94a608e09352f46d)
(br 30
(br 90
(k 7 22 0x898871ba33c2c89b14a10e3a84d982156958830c9256538434c127c2242b95a13237432c890990ea2c403982132568821122cc65ae219e358568989128881b48d1122b44388310c33c4488d0869822249888d29c35839a222946e82e9962c41dc5e89f1ba4d8aa2d62de418553a40e213e4c8af2aa2083896239c2645790e2943585d14e13e748cb2863747f)
(k 8 23 0xaa81ecb3294958910ba2aa4d4ad1ce07f2cc569621dc27c4ed551e42b48c9312f41f4a70b315a15a6254532435c2ad5514a1dc39c54da55c45951153421c5e92f1cead8988992341f4469650ee55443850a2e10428499087106328b68ea62c739823742aa27c731421d4a28bd0554dc8b8608751d2464464b35c49595f13528a648648f2678529612ca4646e8872fa434a68b30508d620c529310871f43887913e18258853aa64646e8e919639d550a10b32c4d70a110e174194b111a3a4af0b313510e234c115e32c4c89f324534bd0aa9312fa508710fa1d24bca094a464648dd155434738bd5fc6d))
(br 39
(k 8 24 0x7b2ac97883102234b38a52760e64386b94657c324a70ee45c2b4c11ce37415a5999e1829585e8c9106374594b313515a234be8c96845285886b966aa83e87f0d726c3c88d14e2b8468990b20e66588713619e958d084c95f4ec2b8e73245e84c9662cabe8be9ae15a2347515f37e39c539462be1fc4d8e759c3044d8dd0ea17c3d8cb0bd28c59906d28aa29e2feaf8af2ce3424bcd70a239c9b86b8a719e21c73ae250c32555053a76564a191f20c2b42b88310e35caa9431ce3f89a92945c684ad8cf0ab1d42ba56a28a68ad10e5542f8a11ce234588399920e667865906192539690870ea2de6b8832ce4dcb30cf0cf2cc8b8bd0ee35c7385994e20c7f04394a1ec648b31ce578dd5d422422e65869264b38508ee1fc2bc87038992538558f64bc3248311a39c6e87499e10e29c6b9112a62846788910659832cd726c21ca509919e26c4a86099232c9b8751ae20d2b0892f46d)
(br 81
(k 1 0 0x0)
(br 57
(br 90
(k 7 24 0x19e3360dcc907935c21ca70990ecb884d07919e4683c94204a4d82b5ad12a1c44c8a12225c49b8d71d25349793127c13e609174ac4ac648e903c1c4958e91ba434510e914e27c4394a21a4dc958a51ae33ca6ab21854ec609892222344f9590b31825dc36aa633c358369d2aa8958dd21a2b4aaa8608f9564355f276898e7)
(br 54
(k 6 19 0x1d44f92f0ca4dc1bc284ab22621cd708745c284890af29c4188d1ce1820a62644a9564bc468aa93e11a5786b8f639cc908310e504af92f31e4848b94a1824c4979191061824fa561ae44c2e97a232374cf12b444294e9)
(br 186
(k 7 17 0x5684c8952cc294a987f1926592b1d20d745c678f60fe2b44097a1665389b91717a504538c91ce578a68a0a7a4dc7392f1371ae5e9a313d45c5349ea1a19695894a6adb86794d25e55d5b01292a15415c449961f473843a5e1668988d0c92f46785094d2b4534678ba3a5990cb17a888dd)
(k 8 20 0x1920f65988d19e15aa085d0a528426450aaa192288dd0b34c4264710ad444958e908712a10e529962de22e4dcb31ae4ec2cc528fe12b45c5295f0ee21caa8d72ac7545593b07c2b4529961ae5bc9b1ce069254528e729c552ae1822b45e96529a2feac887020afe584a6b0a1c455c9b8e73261c4c3ae213e418d08834ac294e907d276659430b2b0e4a49793b0c12846e8cb2ee39d5f06e97a0f6648559963a4af129256295175142b62b6578c115a554378cf1712aa9b845c2511c094a725605519e9a8a52ca5b4aa97f256b7867a3ed28678ee16632c6492f226594aa9ae0992f42a84d99619e538c10552cc2cc64c552c2614be88226a2be529655bc33c75455555871ce55db7))))
(br 96
(k 6 11 0x28850ade1f4a70e925e9b85396626e0383a56f3265149da2e16a29c5546f2261ac3dace1921b49e8912aa2946e875142438e7)
(k 8 22 0x13e35c97865aee01c418770af47c4bc4fa6e0f647d8322e10c4dc295171ac45ccf13b2be45cbb98314a1acad8dd05aa5e57c5589114a3746786b99210ebb8cb08745c45c678d61bb6e39c15a5a8e919e5381b8c926e27c418d700e10cad8a72fe1aeb391f0d7162a992f2cc122be87b07b26c2545e96526a2948c95528645cc193e32432ca11974ec554cf0cf29c4bc558cf09259cb30ab08926c4f83c889254b50a10a12246e8cf1dd5714d07b0448a650c6793e0d87703b8f6a9819e3caa64d845c9f2a613e2b87732c2aa5a8a519e3245e86d0f61a8a99660ee3a4898951ce21c594cf0b50b515c9b2763485a85aa6216a5992b5b468c538a993e8f82f88914a37445cb31962f48301a93d2a65fcaa9963a44c8e715b2f4538989620f26e87b07b15a648b32bd6f08b9370de0e26b8771ce29c1ac589321621ec6495e3a49134a1241f))))))))
(br 66
(br 201
(br 135
(k 6 16 0xbab022cab49a1534609132b64ac949912c24448e8e91650a726aa989da524748f92b26e185604ba93753c4dc1668baa6c8829d2956d3d)
(k 8 31 0xa794d1d554c5891f25622e9b8bf99e0b1514e915f22ea19131ce16235cb091126e1ae09a8f93526e4ec54c8f2d62953d0995ec4f5290732fe568790ad1ba2c51d0e726eb38a9843a76b8839cc92e235d130732a6958678b8aa21829a9d21174ac6786bb3650ca995f27633226aa6ae2182748598c9474738b6b78358e719e25653a5e03995645c498ae53c8989509d95614f35cb11d2474678dd21c32d670b117c4184389315a304468831bc21c678bd23a534a50ad162294438d725653835c870874bc678a72cc3045e8659ae2344c8830ea17c5091d1dc7389e2a2474c392926a5941f54f23e534b09712d64acc28a7aa666ca184d8b515aaf8770b312f56cd715f5bc26d3b06bade8b84f89da2e658868ad1124ac749260b516635c568b14bc6593b0ee8c81bcb52562b44f94e27a29c958e933c4746b9ba39c67))
(br 183
(k 8 29 0x18108916722e598ab1ba29c27d312541084a91e39c529110ab09527c478a52f41ec2d4951ba2e89a89f3042ccb3b5a117544a0b2217a1664aa5210d2543244f9664442cd410955a41664a97a22e528c143c2d632459cbd254528c160c5c4648891ba3c8276ba96926ea68509194d49888bb2257cc188cae64443069aa822326a44885f10e57ca79375b4b11314ac27c26ebe8a52aca89952ca2a624d351370cc9484face18f59c2b9774ec4ec498be1122d4538c9122174368b12d22765983e9822945cc871ae8782950f0be5cc499374ac10e9d85a94e2ce949331ae21e9b87907922429c93179294958a7a62375171ce9e8958569926785b55f02790e9d8b999e5fc19c6799229eb389e9ae39d1309ea1a2649498316a21a3c8dd14a8e8b884d8ab3042b4a52a22ca5891912a474e9)
(br 192
(k 8 27 0x1610b115624c478a313e9e8b0a5226a1c4890b38b127d3109f29c4f54d098a5e1665885983c962559ae1661429a8421563a89a8989629588cae21328e88d05c4d72cc558a50ee15c738a72b42845591914a4089e827633966c289daee1994bd4d15356c2b48f12604f21cab08757c2b4588d715c73817d3d14d14238a2e09b2cca69650c2b099229a5cc3c859a6a464ad92f30a156b48892be39c4988d262868dd0a11363744697114e28c528892562b47499e11226a86844b0a5c4419290ea3749889795a27c5ed2b1d21d2204a51ce262112c28c288a13e8692926a39d573040fe598c92321d4418a52e24ac87849aee57c4784f47d0d725450c8727c10e6490f2ee2862ba7628c4f4588a31dc35c498a5232166288872ac2feab8c92e244ccf13b27a8b8878988f25344f569169644be9190d70ea9784d8815d50d0ad374bd)
(br 39
(k 7 22 0x6b8528ad43cbd0930872ac9511a264388559922847483d96228c2951708917c156588892569886499e3742f43390f23a434615770c966c1fc5911d50c464751062b421c8f2a615b0de97985286266b587f35c4dccf2cc7385990f156538b882ad7b21a87887ace4bc958751662bea288316214239cc90a73a4c1)
(br 135
(k 7 24 0x1170bd2ac2c46b4b089b10e2693b06b5d4bd95b1565984a91e57c7385894e15659d9712613e4ec8f94311a23c4996b2b657c738be17a27aa091229a15a4492960c2ccada261624f43e8a115a59473929304464898872be4448e929294304e9)
(br 63
(k 8 23 0x2ce9894d08360c8888725e5b451458b421bac392b145474a089925244c748325c1322204889414f41045acd719215ca692b06933cb888bada1174351d0412542c4a71321d25285895614a5e8dd54462c0848325e8f84dc9f0ee1621153d07121c5992b25e0ea5e9131d222615a5e90d1d22c49a8dd5d41424f8b129a26a8e8e725224c9588208221c8e8e90ba2c89908f0ca374951311924ac67867aea2cca7897a3a1664185894a1ae6eaa2098b094d2e24443252914f4c427ab4a825948e8a6a1a2e29a92b08b89320c4d4a310e204146b3b422c29792b31644c74a8a22e4dca7b0ecc89494513d5046e9732861069d91f1ce2d6584b49312869b8bcae228647d673062d25048c8835944a42552f2e22c4338c91ae39d530bd1835c4979295357b)
(br 51
(k 7 18 0x5a56729a504cb8d726e1670f65985993e4dcb58a0ab69782d53117aaf843a760874cc748751421662f9832be2351704f962658448ad0f6498b8887162204898e929424c4089f14a538e702b4448a111e5a8f22f4598e90d644c57c8733c35cdd)
(k 8 27 0x27a644af9412765948e93525216d4f49493521a4bc7485aa6259c29d412324dc3b8dd544614a29952ca27a679a12264d444867af2624609712be4a44ad311855047488e94a12a6e83e86e9ae61519754b482288117a254224d70b31d427d6b0cb1dc4bc8f25226c45c3322614a9d826a6ebd8e70c92e235cb994f23e4cc4c499a823748c9370412a6978991134a4514568c95344351d12f4ac224609d22fa5ccad93729e1ce505312f26a49599123a2ee588c122259d3d0a0a9e60cb596726a54ca68d715f2ce54d9b1ce2a63891715f50c534b0ab615f6dcb113d4446eaea1ce2043b8870a22644a8529562f44f55b0895344f4cf10d47432cb125219e648558d726e598989babdb0e1ba21c8c8cf0dd5dc9b8a6a5e584a98570762e64d4a715359c1ba29d8717a33c6492610e4dc6e9676dc54d433364ec738a6a2e5a5cf))))))))
(br 57
(br 192
(br 54
(k 7 21 0x1261425588314a27c264b30990e24385991e39c26421c8f4bc32c5990206b92a5544096629449847a7645c738f61564bc73a2614a1c5111ba14a6785593d1ba464a089319e4ac7388322423c8d12f1561929e88310e26c4f8e73044644c8a50f65e8e9)
(k 8 27 0x99142464478411ae55ca98c92265987d066226608711ba14a468988dd14a578648711ac2bc7912122e658ac97a17a2ca599194bc2644f4aa9665046e86e9192944689e9821e42944a92b4bc3aa4a9a50fa3748c97a0a54bc60aae0ab264a088918239c46a261661946e8c11c42f5111541669a94d0bb982444338d715497859a4229a555571551d44bca537a568609d21a92b6ab89099e1445586b1062b6449110c923c38867aaa22ebb8a509521c7484391732c50c771ce0f64d49789f282464469551966b89090d26a5085545529c4d46492f0aa32c2884aa321148e91107d2644488c94a27abe84c99e27a4d4bd13d1191f43a96d29aa086b890a825684395719eaa96637575))
(br 183
(k 8 28 0x4d44d5594348e91116d504af9691591665098314d5545854307b464288af8be4ac5649aab611e65c890ab14e2cc8b91123a2d4a51432765a49595f306c88dd08f0d70f60ee4f91725421c9596132cad83d8af1123c85a9ba28222445d612aa29443c329550be1ec649351846e95a05392a5995b2d2264294791ba4880f664a9a3745d02791288a7a1ae1e48893b10e1ba8b8a0a522942caa99855545552b4c42b42e8dd232554535711022444f5411411d45053522215a94844a626784495913d27c2287514a2b4c11ce2860a719e43d774ecad89daae27650cc38f619ec492b1ae39d130a11412566086094a14a8887d2a24748c85295e254e9)
(br 115
(k 1 0 0x0)
(br 186
(k 8 28 0x554b491913733c498679561e44085113523447c35c671ec6e85691215a4882794a12a4388ba1e1614344a84895a43cb88dd2f4374770aa93224c3c85112233c52856a6a538aa93712f35c498aaa9a3745285990e23c4687728426aac91709ba4235c8b92b10e2429e971102294aa8dd2321b84f437276b08478992841dc9b053d370dc959890ae4ed8508724c264b295313e16633c8f23e35c54c9b19c484598a52b6878568c3a5e53824d0d19e2ac8b8871ba2889e9213a4b515313b57ca79370874748f9962762b48f92916a10232c2292a4d42d4a109929cd084a88928a1ed911d244caf15b0b53a4a687d2d25b4a28752be55511)
(br 162
(k 7 17 0xcf61c9798b0ae10e8e8af0ad27a2cd1703d966508679172d41ac4f47929a56c8f88732c20c4bd872a6554b982b31615cc112f137475211873a420cdd1312ca54ca791f2524ec5fd2f0a744cc691d2aa4dc6eabe13e2b42b4a71664acaa8af0f610e6b85697a09ea2e484ad15f23c97ab215e22e909963a467)
(k 8 21 0x13d2564d4cb95b26e27c978e92325545555f12f1ae50c4f91726e988afaa626e262af8ee1ae6e827d3711e54cbb88ca5e57c19cb295522613d0d1363747499e10d2d416aa893b1924748694f4bc6959715e182aa8a795b286464aaaca2625290f08ba9e5549d95929a204ad8a6a1a63c9a86489f15a4ec4198209ea888793119227c5695b2bc2451d4f429c979a331e434cb97115e35d130c113d2d43390f12a74ad21874bc9e88713e19c6b84c8c92548e855ae243c29a8b9955848884497112a435590c1156748aa126192578dd0af56c6153713e12b45ca51532cc21cc11171d235cb523e33c2d45282b49794a8b91315c45c4a8b526e154770350e92bc6795327a4ac8f92f13e538af86ea864bc9b8ea22e4c42d4a523a1126b8499961d24f85a9925543d8dd0b533c1ac9b966338594aca7647c4dd552a657c8e9692b64a4958b343d7b))))))
(br 162
(k 1 0 0x0)
(br 90
(k 1 0 0x0)
(br 48
(br 183
(k 8 24 0x584b30b12b4448bd0b12944c84c8cb4c46e8598991622f46d05d444142136294ad0da65cb32621748889511e24c4c84a89332c4ec32c8712945c4488d12a2f8568598f6648e71ba3f85e8752222044687d232254508cb13d2aa39c8e8991422aca52623747909f1172cc8991d0873242b4930991741748f0b317c1ecb122201149f25488aa64dc224870a145c9d8c91172b42f85d32c14245c5591d1265287b19223c6e8f257821c652aa44c8b8751132944784c51308736e9e8a51625585d1ce6086089a93b44ccf19d232474c499132a444b6961102134cb98112623c3c8911325d458895332594e9)
(br 186
(k 7 21 0x484a50892347489ea1a1d23685296229a5084497a2aac889da322562e2a6863a32a081d54d0aa648868a14d44ec4f519322504464d7057a1e4f88f8c72ac43517063a1a64854d85326474ac9430fe61c8f99b35e35cbb9572b6aa9660ad31c3e89094f2b611cb289313e54c33887102534bba1a0fe5087722e2f47499e1562f4dd)
(br 54
(k 6 19 0x1263d85994a3744689511214a4784a8dd1664c8e70ee1611245646e9322c4c70b49124346e913084192638830fa474468639312c47107f33c26c4487d1412849592926220c39c9f0ea374c11652aa485111311ba5e8e9)
(k 8 26 0x5942a898aaa464508aa95a55c6e80d0ad0ad2e24c45344787a374509192be07a15e598a11bab2b4a14d15a585a52ca465851a51d44852b0a11022b55523a034609572942aa5989095a2c4b2931182035350dd15a5e8aa8550552b45e8c2a6a55c1a87501a8684789789f2cc5585f1ba3a49502f9624d4a6899131304738dd0a095a6783a9562f4a3191135434af931102464b08989326b48b84110f0c72b4951ce15a6b8608410c14c4c899d232584b6ace374888e95a44eca0850d6d2329a95903d53428cdd1623a44d460a1a07a9891d0b3a765a4358a3322704988951d22c55509514a4d52b05681a374a096d0fa1943a8a52f42a653459d574d43e89514a4752f16d1932ce98881232374748608a692aaa91d0c115a868528ad1624c5211558d))))
(k 8 30 0x4ac2c4c90f62240ca439592264aca08691421f43d84daaa114749821963a85590d0fa5d44987914e468dd0aa89d9d2609712623743a9192562244789323a5d4a50b12541065388d0f624c478c92b42243d86d14e594468b11ba6b8e70c919c1fc5587933c29444cad06090e558cf1ae5e8608b383a9829d84194e35cb308d26a33c748ab0ea374508e70942ac739670f628422e328ab14235c3d9621fc3a8551ba21e528658ce33c294bd0b10f25683f8cf26a598529650ce35c538e7166898609d21e82c43c97a23c26c4198247426c558933242ac5e9ae0ce4c45299639c2946794e0c14f40f9692a629c6b966095a511714e204508272b617c3a87b11a4ec4989888722e0eaa699222e5683a89b196254890bd2946e8b31ce474af))))))))))
(br 101
(br 139
(br 134
(k 8 26 0x1cc952cc3243b8bf1b42b4910ad1e41851513b10e328512fa1025a95f09f5a44f493946162bd8589ab23e13e488a32ac156324911465fcc10bb22a5a4648c12841bc4f91f1762fc324af146284b992e176394930ad0931c4409490a2284368b50f627a608b107319c2446f07d4ec4a56107d45452c8a8d251430439a5e23a5252705a9922c4af0b325249c2cca8a6e4bcd754c28c9784a8e510a6e494a7a1dc438af9622fc9ba621312c4c898725228c1b4951424dc474bf15e1625d85da2a1942ecad15122a3954b1155cc2c2648b115a5ccb304893e21cc150c1e45186517625c489612765f4b489513b24c2fd1d0b32045789784fafe508508ea1ae24c28d1521c24cbf8da1652c4af8bf2fa5a4b08bb4c4284b498223a5a8568bb06a1d425c950b36dc255310a20da6085996a1668e99239533)
(br 85
(br 143
(k 6 12 0x12914a2b4a184488895a2553d14b13e9b84fa4212258824a6219212125cad4ec1bc6a4971ae4ec8a8b14ac4651d)
(k 8 27 0x35c58aa6988a1a3a2cca691513d4d41e5211534a46b1934b49382f03593d4b44553716217c8c83ba3a21c93b2e0891d23592e11d50c4304c5ab54ca192925a6dc9398155c0b2524575cc3953b06bb2e95854ca506617c9586b8e923a2449916a2425682b9420de9d8951370954ec8711d1292a693a860448f2398570aa28c908e50be1d44391d1d23b88c9156242143b8872c4930728d754cb08ad2e64ec7b11510a3049f074b564dc589432424ec9699b2525845689f0c90a135ca48b122a294609452224dc74b2e1d295a9616a16a224991421d4748c112e06c25caf14a24443849a763943a45908aa5662c608a52765686b8af10e1ec7492a06d10a4b49493535c5793e2e21ae9594f2ca4ec9a8b10be1ecc086325a4a44aa9610e5986085886ba5698915222262a689892e262528c989f4dc4549a9d226a59815e318972543d85d29221d2d098a7a4ad290bd6f))
(br 64
(k 8 26 0xb2d406b93254d612cc5185f0b09ae4491d1ca50850a761423885097e17e588328fa10e1f4970b124c488329922c2254298e52942c2508bf4ac514bc8648d70ca2bc4987914a25c950c91c45f86d0c92d42d41093528a18c5f89314a448e507d4ad3d05da96244474c913e23a589811375444ec9b8931623949aa425f49e9272ae093584b59491624f49d92f4cc53c5c5372665fcc09832d6584a489994617635cbfa5e1669e8ba93d47472aa62a247d2b4641325d871122324b089f3042245dd61097304e9)
(br 57
(k 8 25 0x16f0b0a2a1b4992324c424cb51150f24a4bf0af1a4728850af1ae4a88a9310f23384c8bf2244885a91d0792b47708b20c2bc359532cc0f2498e51664b8288a11762cc489190b3254748ea12e20c3d88b31e4844a4b317e5146f0a13044746b8b31824388882ba4223e9789108639425d2b0c620c4f4378952ec4ad310d602c95a3792623a598b513b21c2b44dc891162449589350c21cc10af3a4a5035837aa6598a995e2a63492b0b309325cad0b3474c9)
(k 8 28 0x5788710a1e43d93d0a24ac3488e94a5f45854b09522a968c10ea13e5a43a887166144b08c11921352b4959420e251499afa4b435c264bb1924bcaf8bf31a25ea18b10a9b52bb9730bb5ec0eea9b2e1ae318369262864844b1ab21c2d66bade2865ed1d27a17e21c35c8c96232421c7527a1aea985896a10e5289095912c2c46914328a8ea660ac8f24b92f08e8d25f93d10e9d8978a517e2964f48892e1dd2b4dc10e5a9d22b8215370a12643a8410de1b42547b1462222285b242142598590e2121286498991ae1ac9e8e50da2bc24c2cca515e4aac20da5f84f5451f42fc890a508b35cb513d1ca474870b094a8c821cb30de1ec4d5152c41465688910e2c4c104b89e9323e9611660a892e508b127a528528de0fa449190e221d4906d12a24c9485994264824cb53a465)))))
(br 151
(br 73
(k 8 27 0xb585896b454d699712210e4dca511221a4dc3a89925c1bc730a6a1a29444897604435310732d625cc910d29a21d2711e22221cb088ea6e2b47284794d55cb503b1272b45a8e51324aca305aa9a408a698115a25627ca68632662b91528649c4397e0ea15a4a899ac24ac489450954f425cc9091294988871ca94835d4f2564f4a490d232214208790b1a8a5f89512723c3f84bb0e24e4d850a6227c49cc90d72c415cb50971d25284b8d712226c8688113e23c398a512a10cad94d4dc324c389e0a235d7b2ec4545293512b2542c88f1ca1d43988912e26cc7)
(br 79
(k 7 19 0x24225215aac93514a2b85091e1314dcbb2321d2968598da11e2ec9504512a15a949922c423c568b12422547d0958ae4ccbf09e92e4644489b1ae28c1763e9621aea185990e12e5f844982408c08972962ec749312ae464568bf1364541bb0e0fa3a45688f27a938284ad102484518952622ec48856992262588b1a6e0692fc6d0ad2cc49c9a9151364dc2b4bf3042b4751690bf10e4293d2b64dc48959192be835c3b4650d)
(br 100
(k 7 25 0x12910d1d4ad27a154428991221b43288112a12921a6b9452d65988f26210ab29370949664848e89b21c254569532ae35c989621454349489926a50c9b83aac223ab29770a14c4958b115c7285690d0a24ac9b828a624b4b503a9362b52716b10e0ec56a321621bcbb)
(k 8 27 0x599611114f4478bb1220a15243591f11e4b4488952c225a9e893aca3947b07b102444890692fc1ec4a88926c1ed150893042247290e10e1f4a315310a4745d91524e284728ad2d425c8a9d223a5244d89712a27a182a489d9331ec5651514949c1e54323a28c3195a1668c8a4895232958e50408de5d8ac89098249ce911d23c2ec21ce92d42ec9593d1ca9494a09b1cc8c9350f62546b8439421ae5d8a306f2d44acc717e395311631664745a9152562fc294bb1ca2b53721a1ae0d7254b316a1e4464869222842154513b55c6048a97d09e2148b18120435d4b08e90e0ae6b93622a35c4c88554c31c8e8630922042b8b510a1e4509970be2b46b95349c1334349894b0fe4394615a5f84d8d74ac2a66b97627652ca195315a4ac5f8bb4dcb1))))
(br 157
(br 143
(k 8 25 0x15607b2545997f31c095534429372943ea8215c15a558f257c25c9e8e50da204b087d26223c59a220952b49886710220c4588f17425ca10ab5dc608b509912a3f8529551664dc9888116a244af9612ee2544195e0ce2ee57c9711923cc90ad0c72ac5795f18c12e568c92b659c988690fa2d4608b30a519c6f1412326b4b195f2c2908958568ab31c379620e52c2324c89553263d8d3b364a49090d28a54cb188515e5dc9385a5276fcaf93750c4348c8970de4f51d)
(br 89
(k 1 0 0x0)
(br 61
(k 7 22 0x5ac534bb10d5bcbf85698e21a998c9a9655c55456921177534664ae99f30a9e8aaa522b2be8892de55d5b1434b42c44c8af18e13256cad112294559932925bd73155162594a685097e52c5da32444304e90e9266112a19572e64455349c10d25cdd88910d534478c71d25fcab88693d4cd272c269c4846490e2664855b0de4b488ace18ea7931)
(k 8 36 0x6124c3f8950ce20c4586331c2948f031d2b08a4b490965232434ad95655c648a123a1a44188b0ce23c7316a0b12acc1008a3994a1fcb2921192558b523a1a43e85f18218e588498ce278528c121431cbf17652cb48af2ce53443890a660af182bb96523a29aa982448714a588638be1ca294890c14a464814d2859715c8c96f2ac21831cab1191a48eab616523c394ab2a62448e8c9162156294c724c162608649561d47291d15e8689b92b4441125595a2ec1124992915a1266397e93824cad0aa9492acaf8871061f4a79652949885542c9212b48c8954ac2b4c112914121ca112112ab088e8d215f484bb11105f10e1cca093549c988e51822544d97e1769985595e4b85548c97f2e650460896953282a795f0c74442aa5287f0da444bf88e14a428bb4ac438ab8fa1764798b2922ae7494d21a59c6f))))
(br 85
(br 67
(k 6 27 0xdb8af1623244f8412b624c2c87111221a8c835a6a938e92ea52498ad61fc49d6f1274844351d2224b4c195f)
(br 143
(k 7 22 0x484948be8bea7a15a509551554a55714158415a6ba8606f35d7b3b614c50dbf14b1535f4a09771456a4b79210be4b8bd8b1296ad8ab8d72861aecbac62c2142aba562864842d53d4445045153112e23c528950eac38a599f143565270beaa6534a188f312504bd96f2ae1fc579a92ee14cc3a6e19f54c222a9af649c6082bac656cc49211152c42f98e15754c529110d64651d)
(k 8 24 0xe2988afab62be888e91531424d4891115944d5191432de35d150aba523044a49aa2abb88c91122a5888c83a9d28e8479290228e624c3792e1d28e8b0a8214c318ab8be0794441a8ae0ae5094a0a51268e85b0c612e3f8c107f18e3a54116212e4f8528ae0994c47702994a3044890a15a3a458963142464d712126a4444b86392235ca291226e35cca8a34542b69492123a23a8caa2b5a562bc25254d6b31e143454b111226e474a88a512e2544359d08233abc9571154ac475491124b49e9895642822c42c88511230498860a7ab592d4d42c49eafe23a9084f86b8970be50c579bf2ca5044f8a994165d6b52c2b2256a5aaa5948e92d0b15043592144446452d372624f4a492129e10c498b596f50c5ad5b53527)))
(br 67
(k 6 27 0x8a94d1b49a8890fe1e44cca08452b6534af1221d44285791e2042f89b1422665289718226e4f898a8a584af8508e64349494b)
(br 61
(k 7 26 0x12704d87723e23e49d190e21fc3a48912e144811922e2204630bb4a4434c10a585a5685650d54405a568ea0ea4a5450a51824785882f27a328578ae13239815a4a90d49c434b10e64f4931292cd5315311e22c48897136304598ad23e2bcc7)
(br 79
(k 8 26 0x52c95a3e56cb293513d2eca19690ad51474abe28c534409122c40ad4a45d9111d2af91d0ad28c15cb10948bb57d452948c8519291628689b9294c42048692125a4d4518632521d4b584094a6085191e4541829b8a50ae938b313d14a49c9a91113d4ac254428bb2222442bc5694a1c42b49e8972cc1da5214a9889e9122c28a82bc4f4a52924d4388991921a48c9311ae3c8b315c142528d70ee064138910821f459889146a28409591b41042046b8770fc4c895a2a0fab885992a2be248ad0c6514b10a323c4a415cb111e608a68d70d250c2b4b3102544284b11221dc9a8bb1362526084ba6224e8c84ba3a8682ec578ae23cad89705e74aa60954a4bf)
(k 8 39 0x4753329a0ca1e4428492b65c43391d21a2d44887311d23c144bb49c94835c9328431cb983b87d0ca4f55318c35c8b1151d23a87f03698e1fc48875176218bb893aa64488a9211121cca894f286504b094529a578478be28aa58224932042bc4992e22a51851497040a6e9392d2862d4a086309323c639292942ec54c9357c5f83b95a16211524e444398b52ae25444aa64b48c94126e1b44448f2be484a8808a5197912a2d447aa62a64486d242ad89b96222c2f92631c12658a6206724c4b8632425288117e95849854c93242444948bb4ac14a5a91e52c5f90d102378b3127127204c10b129a6491f))))))))
(br 116
(br 99
(k 7 23 0x5452723a5ec3d95b1790fa958ab2c4678c1055a2a4488ca764bc49ca708d0cf2653528a24e3a88f14103b4846794512a0c44ad1129a0d2418b19222ac58497a2a03b234c114522a3e8228832c4a184a92f29c0fa308c114e5343991656812d3312a2b4af05595b106ac8930951ac4ac358b111a21ca30d71443052d0fa1a92a29597d12c304484ad22c3d856a5e242478a725c4844c93d2665548891d155574968c108949d0f)
(br 96
(k 8 27 0x26d4511249d152fa554a688d29229c9695927a4d4509410810ee1670c24d86b0f613ea58a49765ac1cd431494c41554d0851045348314926a4c4b597315c5aa4e19e44826d272c42254504490299aa614a9d851c97a8a2b52108114e8b81164f95a2429595524e4ec0fa508a525e5d89a8b522e3284889f22445c871452c440a6e0bb4dc999212ca2d44d8a994a8781dc239811221052b12d2420169a88513d294c0a2e30e4d49b95f55421d3117629cab)
(br 93
(k 8 28 0x4848a8a586723214a53c2951949c4889792a13e57aa6136b787b0be13e4643d93b4c42645099e0d623833ca11941bd330811dc524971910e21744289f0e61dcba9354dc22a294509210be5844587f0ee398972b415a9392f1330e65097510249854ca726e1022844a9411324f83b137194968930bb8af1cc4589f11c3ba1e0470ba1f44899e59426c9f10229c5783a83a93e22a569322541f53121e4789385687d4dc5388a85d23cb28132938ea214bb94b12e174298a72864f4b093e4c426c18c9906226248881194878ae14a264889212de43c998930be4dcb50b504b8772844d9024c4b112f23a52c5395127a4ec9b961137484a19310e6244969115144dcab)
(k 7 25 0x529425341263689394a27c468a9a5e21ead85290a4ac8f06229a38917026c7354c5292b444908b1048488a7a448572325544a9412d24d49689f16255829d4b514162a395b0c7a8e27d2b29629e9788b09553454d110b150c2c51922e015d7128a584d74ac589562969aa2a0d64ec12a4991e0ecc59170932ee958978ca316458a6a9611a504b495315a254a58b113e558294ab0f4294854dcb50f64c44b881))))
(br 136
(br 86
(br 182
(k 7 21 0x44c50cb59472be2be0f6a1a5e17a4bd1312f15f50d5d1135045055b15f54c194a695328257a8a2421476446526e23e5349497a13edb88b95e4bc4c9414f48791d1293529383c9414ac4f59507b2964a44b8b32d2504a285521e6b49b94d5542e2a58a2a8649c6792b15d5645589914b17eaa89b9434a42fd8514528c136c89272a631cb129a8a8e5)
(br 176
(k 7 28 0x106294316898b20c44c8af13e22e5595315331c286a28ba14b4bd37039aba5f828a44d2f1644f899156174a99956b42952b2b25f4a88a296922aaa895b0a53422e5fae2019aaa1c4a69952faae84117e61529097aba518574afa5e6149e8992a245c1454bca5194a69292fa5e8b51ca2765dc176a283296a9e99d31a1662bc4c88913eae8bba5e28a898a2ab61634dd850a543ca6846afa39521)
(k 8 24 0x1e45741e52129ad285d072544bc8309a908a21e44844afa18e4dd2b0794a5850851c408a678b11664bc6092118e208c2b2a0712fabd9b715d17f514478d76444bc852b6328162a28ca1e456d211542eea289098246823e45c6117652893065244af06788a5bca992f126304b5046afa1949909ba428e8e987924228ac88892b6112be91d11a5e4a08b215e15d2822bc7307b47c55d7b44c2395922a0ab1e463a4e02533c450a39912a645495aba208b896a47444cbf0bf27c16633c2bc5928a47c6bae29b8a282298e24e2a9150652d44792928c2ac9b92615d2fd0f0ab23e264a685522a2ba9596239555)))
(br 44
(k 8 36 0x51423c1f53113c5144491d21e4392915613eae83d95e01d19eae8ab25621561096a7a12851d2f31c2146b2942e855ada11e11e3053d39a67430835083214da90f15319454da5256176b68ab13e174358448ab13d26c579ae34aca8a28aa2a650cae84d4544b44f4895e4145194268352fa9e81d584bd035d97514b98a529629c8a8f20fa08f624a986528a4a4b081d0a25444286b0f2529a520417532a6b4bc97d2d25b4229456941ec4d0fa5c48914e2ecb28251822622e8550891943c9220419124a48e8bb87d4eca513e33d2108509597a3e9292fc1f444c0e91d2a2528af06a154329211561e4948c70bd454ae9952c2368e5043a26395550ea11246871)
(br 71
(k 8 22 0x1ad08916a4ecbd2ba5c4c295505590a5c43c8a715e5a49687b0da2344c9652aa1c4234b544c51c488b50bd35c3d8ab1063289794617a27c518092aa534248251161b4a51ca21e0e68f91d2264a42768992d21e16a958448ba4a48e85e95e31d6f0894dc2b63048e93115e44c51d455bc4c4852a22cc4f1734bc2945783d97a514970328b521e2bc989124b4b295508951489951332d28b294514a90829454cb32249087925a234578c1153594cc929044abea2955574214898812ed3d)
(br 83
(k 6 22 0x18e1b44545a8e259c5f9450c10878d713e5596a2fc2e86715e0389123293214a63836aaa0a52255d08925c3054507d2ed3d1450b5204a31ca2622344490a0aa9482493d1ca484b1)
(br 152
(k 8 22 0x30a2245e821cbd1565740cc4f8ab54caa8368e21622ed8511617c9b08950c224558a345c59c638a51822ec9b851a96b885d89f2fc19c594830da264488cf0bd2d45da261564dc8b92f4ec2d416a2aa6b8da28cb894b282244ab09f304528cf17614a5e88317e1f52b04da5e13627c678e61365882d171124ae8971462a6328c713416b44cab0ab2d61ed170ab52c45c9f11733c1321b5374bc5d81b4ab26e21c2952f2ba2fc1f4c117a17c7313725e2ad3b12f31cb30b311a948e5)
(k 8 27 0xa981565991227c4685997a8f8b10a994a6096b0878ca8b89dab615423e5990a0fa5f82445fc8915356ccab26978969532961e4b592f09f515430b32962ee9091725e5a929067a3e28a599852522ad1309b96643c26442aa65d8112304a516a4d92918e25cbb95b4ac1364492b1560842295d1262445145148925210a5594d0992d4bd0b32bc5188d0b32ec638b135c102369214741cca292113229650c26d2b17e44c518c728a1142647b1430844889f08996652885193302979124756509f16633c5f867a6eaa85992f19e1365592b12e1ec4989f2ba114428c723a554518bb1222c471))))))
(br 96
(br 151
(br 149
(k 7 19 0x23429537284b98a591f2be568678c644c8a88aa6a14547d3d07312c11a14e8f8e62fc5e4a119e8b83988f9424849e88927c47ca49021422da455614a422437837a8a5948a93531c14ec3a862525154115311722ab192932655c90894a9651531)
(br 100
(k 8 23 0xb29450652ec484992525d42093d18e2da4f8508fa0da538b11022f426e54d6111e2345d891062114369290e222c6388117a1f4750a14d45a848494aea28644c9d84bad6296575615145389f15f2145149096a2a644d3504f5e42d44f83126a9e8b12b41761cc90935514a99291135e4515310712d4939651024d8898bb2e64ecbe92714548450d6515f52c1f4b297a16a36819cb528a988a19532fa4c49e9a94dc2d456a9a4a42ec33c4389f284bc8594d50d)
(br 93
(k 8 27 0x25a4d99e5081894a44c2846729e50ca38bf0cf1f4938678e60a1514a595326e53c2fd4345c5e88b9621425985f95324e4a44da7a1424783194e0fa14e2fca392911e4ec99a8a3789094326e19e2c459a2e23c524bd15f11e45ca08678e6898a724e28a53c585154a450450d150f64a4899331625295a226408312508e62c2b68bd0d226c529331022c44793e10a11a2f44559b0be4b84da6e18ca186711e12e19c489622cc24458a2e2ca514459171cc0ae8b89726e508a70bf04124e5949a94916623c9e94d26e155432662f4388b6ab654c5893e868dd)
(br 53
(k 4 6 0xa149c2f4cf23e29e52889)
(br 163
(k 7 18 0x992925ac8a94d262b089eaa622aa589ea5a14a4549a9490ea63833d934844854511528a5d44f93d0ea9488a84ca52524ba9ba22652ca692907b0b644cbd05954c229490bd5149a8a4a425689a9292c2374909494cc50ca983753326c2fd4b27a44d27)
(br 86
(k 8 23 0x45445d1f27649c28a9d8cf48453d7515356447d4110d4d452c63a862ba4355b04513b4351309b4f421a3989118e458a99432761649994a34256c31c5654516a8f8bf24e584a993521a45d491ce15f514a69492964349a92722a2768b89f1465e8194528495141ecc72821a44d89f2c41ce2595b0a127c4ec5b13b2f4505330a326c5151306f14327c8b13329429a869172c44344ed274f56325217326c868e72d25049b8b494150c9085354322c26ea1ac629a5ecb5abe28226c9a917242a48899632a6ad8a18a12f2174a799122645cdb9632ae694b494114953414a484a4aba58c209755846e981252142868b54ed8d)
(k 7 27 0x166284ac94314a1f4c6829d73166398891535ac6e92912c29c5b0dd31c58c5891532e1bcc092931a294278c75ec47848ab605d0ec2d8ce0a52d61fc4797b0ceb194614b2d44697e127284528dd1ec1423d87d1ba24e9da6608f26e29c5f8a516326ea593e5cc5993b18e4a48b08b44c33c9b8dd0fa60433d0d0de2d6438c091523c3d95331a44c529292764d84f84484fac64a46e9421f475)))))))
(br 161
(br 115
(k 1 0 0x0)
(br 85
(k 8 27 0x12916b44c8792b24e2563b821513102264458893025aca093721e59825066154358a304b47b11a2aa9385d1161644890d10a508aca1e14249c9f1134c449d410a0b022448913b22e9e90e31c2624b49495744c2b6684b897317628cc5931132b594749c49d1f2564848f019a264ac8b9270fe13c3d89103b8e6468250450ea2089f15f13e2a8a31211226388f2b44b45d847a4e52c95aca147564949910ba13cc197518e2b453d550c728cdd08509944c5086b0ca0ae1ac4f88b244b285a8651871c45090e53890821c8989e52c3694215a148350ad164bc85325609e9e83694129c1fca30d6594988c72941ac15850946a9824429d0f434958bb0ad17cb1)
(k 8 28 0xa12fc598c917a23c9e8f6454938b514a1dc9b8a70991621d49b90f0b149c478939471623d8c70532943590e0b5a8e93946127226a3a660a728e899892ca2c48692126655c358c712143cc5937176af84ec7b1622145a87714a57c53a3e023cc717e1a44888528a0b53b1ec5e8b30964cc22ca33122c45295f26e1dc5395a1665ad532961622fc5082fc52ca123e1b48d1ec2f8dd0ad224234330ce1a43a8870bf26421c4c9661324086e97a0a12ecc908708b15cb50a5a2645493965176264a992929c2840f62795a21ca50ad17e29c409630a510ea39468b92b17b31624293890a9612751c9a92128a57cbf08b16c1165fa6e2d61470b661c93b16374bf14b1ec5191f0a3296bd83da7a1169b8a5a428b84284290e49d0f09e8c928226450a524844092728a9583888715a5882851711e17c8792b1624f43a9762521164f517162374519220751ec9593d1761cc538b58bb174a48dd142a984a4ad2949f)))
(br 176
(br 137
(k 8 26 0x28216347c2d933192484ad08e1ac5f8b31474c42084eccf1642240ce9488166c2b4a3a824b4988f619e0f656ace11215c6516711a55d0d0c906d2aca71672822829d90f082324aa92921c4542b45f94f27a1b4a49592343a85a912214565451022626481ec338b366ca296b0ee21c5a825434ab8a71c415625d1f266614d092108e164bc92b25a29c988b345c51c4389912e5fcb595730a45ca48aa96929247d3b14610e5a94125616a43469141454968388959129889688b90a488a55dc43434890a8e4acaa91528221c2cc4f50d4a496b1214a276559490a551c0254513211a64855a820fe1dc4693615647832832859554a28851295b48713b192868558aea528a8ae8528ca10e2248f0772ac2951721a6786796a508e7)
(br 149
(k 6 20 0x1460ab146a390f29627a9489122e1742b4bf23416a5f92111e644ac90f1a42fc4a4a11321a42a9530a65ac4d875112244594a2a4228c408a511e4f84491f50445443d410e25946b)
(br 135
(k 6 17 0x5359f27a554478ad14a26ca78a7abe39c224908411224ccaa9410c210a2e8bf1371a473a7610d2156323e1ac60553)
(k 8 28 0xaf8408e726e4a44ed4752c4ed7b1215ccbba3e4341ec4fa7a324aa86795514a5dca08e758cb794f2d62524385688d0e652c5982d52d27c2d8c391f2acc092906529419c3748d13c4f4a308713b2b46905695627c8693d10a4c4409291ba3da2e16b4dc8695526225a8f8ad4542b44f93d2824c4c092922a434aa8a30ce5f82952113e5049494f26e23ea388522a5acb196517e4d821d0d29217e6e94126222e3d8691571ba504599495fc45451a8e32428cad29e23caa825a3e17e58d3d0ab96552d211172944548f90d26c73a6615a2962944f86733653cb58e72f60f68b88f956518a10ad4ec9baa60733028f9292ca5dcb59531ce23e9d96f27a2fd5b053a7611a4342a95a2642768b89e17c488a52aa454a989b2b623cbb0949372824844490d336a588329e4cc5f8bb1ce21c6b))))
(br 171
(br 137
(k 6 15 0x8684c5175145d42b5170354ecb1a7a11e52852ab21565a8284ab50456cbb98d2fa5749d8a1252a38751470ad28a4ad175242ad551472b2b68e7)
(br 165
(k 7 19 0x11f2aa171555292824d423e948bd11248464a62252a78328fa2569989a9554dc22cdd08b2624d49ba1a19eb38e709e992256a49532521eca38dd45c2928b9475f43253b09490d17a2043749f28c3692126e2ce26d710a38e65c43e93719e26cbf1214ec1ec8512125a564c909b2921ec988bf22e588284911ac2aa9a9374ad27)
(k 8 25 0x2b4508b13261d4a494f5ac528b325a2668b90f09717e13d2b45f9316ec4c891142294a989896221e599a111e9d86ecc396d2923d93d1224dcaf8be93e5ccb184faa633c9b12119e51c9e89117a294589732b623c3a8e713eae83d8cf22e2ccaa88f1222943a8e713e39890834a2e54cb195b5ec2c42c94926e1dc4d8a98b12b4598bca42284ac8a52aa23cab0b128a2143a85d142554ada3e11727a999412b2524aa92d26e1628791f0b156cb695d2421cc8b055a2e5049a92129e29258cbf97149caa88b15347cbd95b28c64c6792917e53c399212b649c738d619222e5685f91214e558750630632fca113d43c2344fa422629d847cad2c41cc5f8fa0ba32622e968a128c5f8690bf22c1a45287d1841a48533c49c484a11ad2b)))
(br 153
(k 7 22 0xcf1045f93d10e93852c9ba1a4c51714a2049d833c9b8a321c8f11526e2d85ad37514969211172aa60ca09534a447c49ca78f66386396357c5254709b1025d4ac91f0ba1f4aa8ad1421ac478bd3744342c55326e13e5d93b18e1d4bf85091e878e7)
(k 8 28 0x558dd1765243e84f99e2b4ac90d28e39ca796b10e21a27c5583a9ba524262a99622a65686ea8239c65d472b2938448e73022ecbd96b29e21d750a521a9086e97e29616286a2e1553065fcd092d52cad94722a2ec739214d421a8f87d10e294459692fa5cca78bb1ce45c5f5472f621aad96b26a4dca494124231d3d09ea3e4785f8b11324d4528e72d2374a095924253ca38869922aa21443953162294a28fa2cc9886e93d1628f893a5a16a2149b8b12a61a49885694a5146ea2e12721c418e72a62ecbd91e0c71ba908ea9d8988bb25a564a392117e53c565372da57cd49171ba635290434b115a938c7156184b89a12ea60ca98b313747c5d96728210e9a8568ba28429463a421ac2b4bf25a4a50f))))))
(br 76
(br 171
(br 147
(k 6 19 0x13ea38e7654b28b505353128631ce296566cc58b123ea983dade05296aa19564dc29aa98e722ec289e92f3162ac4f4638b131659c3886a54d3b0a50da4c44b8cf5544c428d4337452d2b)
(br 165
(k 8 26 0xbf1466144a89ba42594aa94326a234578e722e25a4c4c91622ac50c6484096a294aa8e712933c2844294e5bc2b4959564cc4bd371532bc58864d2f2f433056a2e23e978b0a5615a6489693154c9483a1294bc8b92115e28cbf8b12e255428d431291024dc958cf2aa3744b0ad2ac491223942cc7395315633c8b94d16d324bf8e528e25e95856a6a2a62acaf2aa3747512f12f35c2d49f2ee2445286908126c588e719e2fc6e9161ca47d6714d4ec39d13)
(br 174
(k 7 19 0x4a8a517e252598912e2374449912622b62e6979292c2908a1a2e5343744bd2b47c4748512b26e4f49d8ab2862c47293523a43c6eaa62864ecaa91d2d61ac5594925a4a4589312bc2cd1312f12225e9892b1921445897d21e374bd)
(k 8 23 0x11d1210ad2429796f64c2a69592e292998908e744c2b5551ba25e4ed3129a2de11327650d9514653c6793712e4ac52b262fc5e95526a43c72a52326534a49310d625e42897a561665587d1ba8b84d850d612b24745895a48450cc994d2b64c44db6e1ac5184d8972144852b1ca22e4bd1347c23e4bc358bf26a475492aa2de87899a264ec4bcdd27a2442d52116f2426143593327625c4d8cf58433c5296525a5549ea56e4897890aca39430a98ad22929a84d52f4744bc9593325211f4bc9992b1cab69135cc25e569432d24c41e8648a52142b57d0fa3953d027d7536a9091f0b3474528e5256878e70ab256aa8528a483ca7a4ec288c95d49a9652aa25236890a3a394c711f13d4a48e8e719e4ad6f12937581))))
(br 176
(br 148
(k 8 35 0x90a5eca91707a20448432a52d2f19b574b78972cc5591315e3245f9172842057d0a59334bcb48cf14aba8bd12129ac2827c9528e51971015c478c7262ae95f17a978c94ac17e33cc991f31a2ccb4aea2f4b89854b4254ba8da2ea064aea4a96633c4b94d32a2141e86522e12a4b4a52569e85698512f28c679ba0a350d55016c598e753cbe85da6e175c110e5bcba95915d44c204cf11a4b4558bf15e4cc638255694c45e8c795d37453cc9946266aa814a979429586e8da0254bb5741e94313e4cc968c74bc6e8751062ac568550d2554711130bd375850a9abaa6971454878e5)
(br 139
(k 7 18 0x2864dc52d2f26627a2d5690ad4544dc6791a29a64840aa21634bd2113d4b4153534b48a6a2a2346792b1ca978a30ad3245f89b95e508484ad1661468f96511a4ac8a92d15e5589109da862349097d27a2a6b49132664acd69c52ca5c4c292d4c44dcdd)
(k 8 24 0x1ed3b056a3e99869296594438931ce5444892d2262042eab698729a3022b6a696d6549696b0a114a25c678ad2ec2425a8bb14a226679a129abd896853d33484b9aca3942ecc6947099b02a19872c65a47295127a2f5a509d89323c739432d2226c38bf1caae85d864a7a42850d211769b85a4810ad14d35ca395d1925952152d2f14326e29a25472a7687847ca79852aa3d8a3aee33c4b8a335a4b44f9371225947395605755b4848f95f17e61c33d4b286978690b527cd090f326614aa92d156958534ae97530216a9d8e51ce2ac50d5528e8f891176545531ba0caa2650cd0a5e54c4ed6523e53ca394d2de4cca58dd1ce2ac9b92d30a5553104aa626c4e084f90e28c255332aa15d53498a3e26215aa692629ab785794d2fcb2975052976634bf933112714be9892aa374989654b425eccab226227c6e8da12f4c4bd14744cc29712924ad15)))
(br 181
(k 8 32 0xc1a9253cb196526a5a44ad3d0b32c52f24e4542da524ad2ce4f54b30243cb89511515bc5bc9ba6615a8989e89b94a2da8a83dade1292b49f0da0ad11e1945287b2848913721c73a8625e534a89650ca4f4728e226e5442425690f2be39ca39a92e2664a68892a22856d2542fc5a8e725622aa5a620b34c45094621e49c6791316d45ca79311cec589d8e719e4c487aaa09735c4889b15e33c534c9226286598a1a424ac989562524bc9b90209ba2e9794d12f26a8a88ea562568782b51d23c4bd3311d26a938738890ee614a796727a4cc9591729653458d374c42eca896929633cd290f192948255431624dc9e931555530325314bc50d6d13357cc293712f5244bd1d0a35544c4ab0ab5bc33ca19314ac2ac93a2a2aaa68558b143cc704c4b50ea254aaa4e0ba4c4b8a522848b94f1125244c51526e4ecdd)
(br 186
(k 8 33 0x4695a9ba5e51ca9833ca14744dd690220c74bd811216648a86b9622de4dca891f18ea68850fa3945eada28644c999472de54c529d10da2f4cc97d2964ec089852d22c4b2b221449687113b29a4acb29910891449a96325a242a196921e52ca986bcb492d2664d49d8bf2b6978ab2ca26ea694215a43c908710fa4ac7296244c4ad6f181455490b15c45342c41d5541134d4a112e4eca994b2ba21c2a8851ca2f4368a50a25c4389512aa948324a68895b4308a18b15549686d14a284951552444a412e63a9251831c97a924b4aa8a8a52484b78a4a6e474489a1204322978e521e2ac58897881254544a31174d45452b0a51ca8e8a8a9225e449132524b45345f4714853d13d25e454dd)
(br 191
(k 8 30 0x4bd350d621c3689510259cad9132765097d25a6c4c889e92225e52c4893d0a5644b295923a4b43888750c574729350a269ca7881316a88559465c41a14b4a894b2c6a98a1ade15a5782ed4362c5f57117a21d491352564f52117e17626cb115311750cbe92123a5a44092d1cec289388f92750c8986d22a4cc968812faaa814e45c4ba5e51c589671ce5549693354cb798b4c41352b4484891ca4552f13d18c4f49511f22aa998510f2562564849397d4f44b8cf25a55847d5310221c8a92d26654555058a922862a297a7a5bcb282aa6a25c286aa96523ac686d25a9d82452f24e9898e25e2625a8409552922b4b8a2a1228f8a519e15a5e8978d62bc50cab27645cdd)
(br 196
(k 8 24 0xc8aaa374c086d14a4548796d129705433421849b81e54d2d245c5e9d917e684c896d2b24bcad23a0713755116215a9a854c52a5e1ca8f92919128c9691d12f14a394968fa0ad5354b1812a26e8a1a1e252544979990fa89a7a14d5549e92f3225b4729350ad22a226aa96225e409a11552a6a88dd6a41925697d28e4b4b295129a644ce86d12e294518a697d4f5210c6a6a4748f9132aa0b362cb79332521dc5f93750c4387d14a214728951022aa5186d25a374a10cf2aa25c7296535228c3e84112a684c286d25a4552b)
(br 201
(br 110
(k 4 11 0x1364548e8ad2c622c948af22e2865593b)
(br 164
(k 7 27 0x9aa5e15aa89213325bc729550c756cb2872afa6543b8ac9561628a9711552da39c6791726a594cc97d49c31c2b52122e4d4285370e55c41cd1553426ab49024b42866394615a9e815a484ab1ce66c4996510ea192d58c26e97a6215a4bd4b02d52f14a2eca3897a6a15a8aad2394aa99102b52f26e2c4729425c4aa98529e4551d2b20f287858ade58c4bd2d2964ac9eaa61564ed13)
(br 183
(k 4 12 0xab27612e5889326e39c6791d21e45c95959)
(br 158
(k 5 12 0xe51911534dca8a5e50c50ca31911cabe8b49122869889892f1ca9484a5432ac112be93726264521)
(br 68
(k 6 22 0x9095a44c9d85956933a5349a96d17e4ec4f8e52560b5484ad226979711212ac242455430e264498b1612f484a38a52264ecb291530228ca999156448498b0a25e1b46396522a43c729852e22ac898a35f496881)
(k 8 32 0x5b1ce57c9d9172c6534a582c698a2a4ecb99c10e224493a6e544c58c71312ba45c5898b2e650d1f14322e244a897d2ce5ccb298b302ce90f2264acac8ab0a6a6aaa84fa3a22ab885953124e5448792b2aa44ca58e52e22acacb221310952ec2549f1ae4ac648ad4bcb997d122474ac97126a644535551ca2f52912926a5458509ba629088109796522a2549a9513225c55333a44cc59590ee5ccaa8aaa8643c8e92130a4ac8f026da12266148f9271ca26e90942044be8c7162244b29710a154419e90b221f44d55509122a0c4b88852a25545ea5211519e50a9a20415a90915041554a69712562045092a1444bc9a92e1222a6dd9132862fd315b4968a989491f2aa27ca5a620654c49b19e45c558a1a565f4a3))))))
(br 206
(k 8 33 0x4dc454478892b422aa18af13623c5a54924e43c9695f0c621ca113766447c3e99e16d4bd6312932a49c5e9212924d4b29992b623d31115262898979494cc52472860d374d4af88a8a530224531115654969652ce4f54b09892a544b68f613d15a4b54329216299a9a14945c999132561ed850a10afa62329460f651d6f09b8a1a2e52cad25244c98b1611516a9b838a52be8d08953025c4c596530a1ecb7902121256544b98ad1995244ad3725a97844afa43cc7033c58a8e5692b26224d551ce1422869a8810ba594728b50ad1c49688512a14444d150da25c45c890a8a869e863a6233c739561022448e9510bf18e1ec459151714c54315e2acdd)
(br 211
(br 110
(k 4 10 0x4bc2b45a9152924c4a793b15e2f543)
(k 8 28 0x4d543322286b89172525449084a52b23a51cb295904dad2644ae91d2b258c3a9512ce2ec95aa65f49d89d921534b992d15a97850d552629985593144c40828626a978e52844a5912e2286a888ba425683c95133c56d3104da622884bca125c19eaf9532de4dcd495515643d2b12f22e2042892b10e1f44b8cf26239d135b425e45c4bd271cea18988c726c22aa1a5618e558a187d2144b97d28c26c9587513e2fc728bd2b22b4b89210a61ecc58a321e5f4b79851562562ac7389798e1ce519911312945e8bf2dea193322618e9d898a5a204890a18894dc5295b19e4ac7389a9272565948ba5e6544dd710ee18e5656f25a0b150c4b88919e2d43895621c18e62d431ca5952109098e5185589b9654bc81093a5e9886794329a39caf826a4749b8b14bca11ca5c4aaad216d4bd5112f4c4604e4af659c1cab497b47c958a6a1e1469684d9672668a96305d8972c4acadea98b793544d49))
(br 216
(br 221
(k 7 33 0xcf1769787b06219e368c915e2ccd685d10e62cb78ab2262fcc28e512a5084aa7a2ca4d4912e20912acb10b51172ec648bd1662549e91322a2448114b29a9082cd5328c5947298522a44c55921146be86a42944a9366149eaa6454af9b726a634648931ce4ec9692122e4cc898ab3165bc95a6212a47c9587d0ea33c4b94914a0d74bc89091594988e522a28cc7169097a62a697d2b25c52915111d23e4bc50a8645c96891262454dd)
(br 231
(k 8 33 0x8e92d2624a4a685594637437472ae22529e8729222e22ac9d8910ae664be96f26e408e72ca1ba08a936b4967286394c69632b24d48e8dd11d5cd2f25a43c559290dd4dc3b8912aa614958a5a7aa98a194b2a62b4b288130225e95850d5326e93897afa1dc879130a32ac2852d2e2244b792968425c8a8e523c50c4dd4914639cb2a4228e2d23752f1ce43caa8d2a6e2b68a88a95a26ec596f1335c433c8f24226e2628b9762762449b8dd2aa39cb78a32664d897a262aa958ce26e27a5989714658854d2f1566449090f2662c46449113b25c4bd2b2de23cc7045a5e1f47397324e62c2497d1314ecaa877122374558ad12f6843a8558ad122b889385da5e508b893117d52c55a5a1565885d9294841950f12123c52c388b11cab785692f2a64a447921262998614aaa522c4b297d44c7b)
(br 61
(k 7 29 0x4bd7323e6143890f0ee5c4a592d146a984494a44c2ed5511e1464889488f33c4a4af1713244bd2115504a8c94bd693165bc57a620fa2a69e8ad2de5e898897a7abe89892f2fc5882a6284d70fe2247387715e4c5432ac49c4f52f07d24425e4ecc5ad298893a4224e5c52d21e2d2394999155bc4b98e1464bcdd)
(br 51
(k 7 21 0x1694bca6ab661c968938974dcb78978bf25a5bc909760768782b54322c4dc5da665544f4a322629a2fa98951143554b79714a42fc459ba0938e62cc9493d23e45496aa61129990f22621c6e9551ce62cb793612122a9798e30e33c8795518e4b52b)
(k 8 29 0x2924ac126a488a9565c42b5211222142ad550a23942aa5694a2f44ec951025945549f10e39c36a8626a968a30a5a5e4d49d92b2de9889ba7a25e49c3e897a2a2b4c88a4aca1494bc651ca2629a89794b4b425e33ca147452d2b1432ac13e15c589364ec2486522e4aca18771561f88a931614352979151625c4ac92d1024a8a69732864b48f94b4f42250f0a4a5e5348f915256254ac98512f4f49690f1564782b4b155553097897a7a594d694b2e62c5532425c4729852265bcaa8ab5f412a9e897ad25bc25551122564aa9714a40a51129e9311272543a9354bc568244732ac28d851ca5544bd152de6385192925e4b447836a3a45c8a89112d5c4dd)))))
(br 221
(br 236
(k 8 35 0x9497d16a3948a98d21e4ccb29672e6296c0839ad2262b692d26a62ca893717e2965443e8949764ec6493525a2449b90f1ca3291d30a2b44082f697aa217698a7a27a4484dd3123a62c56a9228655844cbb26a3243e8bf25a43c8e85d9375245783d87322e1748e9512520c4899912b4296978e721e4b4b992a39449c5f91323e43c9491526623c54d5129a40985156508979311462cc4a96216d2b49893d2ca28d210bf27ab78ca9352ca3948a8a8a9212aa18891464ac5249313d2ac50d8512f24e45496a621568798e12728cdd)
(k 7 25 0x908a5a6a22e559532fa1422d51d14a097a6a4acac9172ce4a44a8c70fa5c56d11e8a95a4ec38931052a524ec8b91521e1814bd3517e394c28ab0ab484b88b118ea692d0e72a651814a5d8b317a31cb88a6a421c47281e5434545f8b12b4988a35245244dd4d2044bca897d2de1ca4bd4d10228c948714a895d17658c3e96f50d3112f4dca48890c0afa6648e9352ca574e09312a24dcc8a429e85e8ad11d2d49891725a454dd))
(br 231
(br 236
(br 71
(k 1 0 0x0)
(br 61
(k 7 25 0x978e72e6554c296509895d2a6535295a44c4c72662e65e8e50c74d44c53b1314b417697a9247428c98a2e2042040ad49cc3a5e4f5531431dc8b94b60450cab098a5e9090f12926255440949302484c5a2618e2b4a591321e5896f)
(br 170
(k 3 4 0x28637448931)
(br 51
(k 5 21 0x142a4854d2f13647d312664d48992930a5344dd3d1024ac2b5a112f4b44ccdd24239c8796f)
(k 8 34 0x25e25e4d48e93b29a45c3b96512a4f55330a44d8121e4ccae92d2524dcc8894937276324a689ea3e04f96554d2f49c8987718d2fc998c725639c96a621ca294949225bc35cdd1911ba31c5f87d24e4548e87127a604ad0ad0874dcc595328624cc2898a7a254b789f2c4374ab13715a25ea492931690803049ca10c74f44884dd534c49699130e4cc8988aa9626e9585dd374852f146286c584ed4315a39c5a51725a615292de27652cdd1432ac8782e0c75a4a58b4a86262948911ce2629698b1473745689796225e908959334dc50cab05a53117e4ec5891f4bcd08ad2e66ac9592d322484739376348796f0ac14f52c5d95b14926c5f92b1492b4bb8914bc52ca1b0262c5185a549204525851314f45f59124212b2b4a1890a96244c885f92b4c473ada1310fa9e8ad31c558979ba43cb787e14b1f44d4ad14b252394710b4a524a88909aa6e4a4a19654844c4dd1021bac08ab21e5bc53)))))
(br 61
(k 7 21 0x14d2e2a19490a14bc2b5910a15bc1cac892224e2acb114925e8a9351712aa374408a34740a150cad122204b78a345c1275c5434b45352112f4c4644a4894a5e374b7a961ce31d0f12123c3745692f1714a4408a111e48498a660914a513)
(br 51
(k 6 24 0x2924986310e0a550c6793b30a1ac438e6254409290ad4f4b795526225e6e8a98cf12e45ca30ad4ac50c9893d4b47382da1e1162869d91f0b64ac8796f31c8985091324239c8f)
(k 8 37 0x16d4c4b39652e658c4dd591534d49e92d2664ac2b5151537044546523a9785331623a6386e9314a4898812aa5c4e28225710911466e85691514a254388dd17a4f4408bf4bc6384890e18e98859b1639d430895bc28ca98912265584f8dd27a0d43496511a54c44915050a86d08e70da33c4b8511024c4030730ad4dc7395514662c32898a2e14c489c138a4748986e9314a44bc811435c4b789798e4ac4c4ab21e0b8949311314bc4c53712f4b42b494b221dc898978d22aab289798e2e24c49792215a5c51d1ce12a44cab0ac166296988e725a4f52f32215a528a194614c4c4dd18e0bd644729222962b471071262b88519912ac4bc738ab2e21c46e8a22962925699e0fa3688a92f2043f0285a12629b991156286519620730c74bc6795a5c4408939461029e91722629aa58b6a522a6988e70b318e878519bac086791527a254b89131ce4784bd6d30a2ac9696529a2046388f27a1565186d12e4c521))))
(br 236
(br 61
(k 7 27 0x4c495142948dd2aa25e5f8ad2ca27a39caa8e622427a4c54364489840a9238a284a5143262578910b34842b4cf0ad3244c4508ad23c292979312ec2045cd2f226485811621694bc968a69ba1ca9d95531643cc7048a865596f)
(br 51
(k 7 20 0x12f13b12f1ce555531624dd2715d2762ecaf9551532b49688538abd8535532aa57cc399913b31d8104bd435ec8b0568e725a47ca88b15349b17b48449d8b143162594a989b17623c31c6ea5e4ecb39374cc87897a2618e9596f)
(k 8 28 0x23c9986b86394621c9b8e750c5349ba7622a28c9b0b526e31d7d14b25c50c8b0952625d894aaa14d1c4a888118e302448ae1ce428732de14a224ab12f2966e8ad0b31314bc9b96f2fa614289c12a225e5247d0a523a6e8979120c94bd21115252aa8ad1432c45446054b21e4cc96896aca5f4b78dd1ca61420447aaa2c4908ab2844909b28651c8b8ad1550dd4bca38b11caa598b12f22c26cc71331312869391716c12756d2f14d4cc489c523c50c98a762865d9130a525e3249688f15a95827d432a6558a1a6e43cb785626216d4bc9e955322948bea9213ec584bca52622bc5185290221e5995d14331c4bd1512f33ca58b154c39c8512f3744b4a191f22a6448e9212aa43cc59132567148f14b15a4f49d8e523a554879333224ace292710a9b8a19565bc3f14b12f1ce67c648dd0b623c939ab15e33c5e852d435ed290a326c50d811432ec50cc721e4ac898a1a760e522a97a6e1ce428b11565bc53)))
(br 61
(k 7 25 0x18e5685a48aa4e13b49cb7aaa4d4438810ad45ca5851d1f0fe23c5089f15e45ca58bb1925592d14d17e6e9650ad1ba97897a6239d430a1a52374e28e52aa5c43751726239c9d9652ce5bd3313b27a2cca6a1e0284ad4bca887712a244e299150c2b49b1434f4be92d296224408a49465c409aa1e56915276a18a1554554c91434c46eaa61434a4b89911ca214529212ca25c8a88925a5243e88126228c738cf3325f513)
(br 51
(k 7 26 0xa9a8609350c9e88719e9d9990ad4a41669795b0ca644e293d5b42cd8b15b1ac518e712f4b425e524b8951162a68c3a6ebe9550b537450c5da6243cb7823c8ba8628c6e8cf22c23c27c97a6e4a44bcbb15b1b44884a48aa9a6788508522cb78dd16c252a69550cf47c8e88f21e5bcc70a493113e5549691f3164ec9097121e2c54d10e4d8524ad4ac4bd13)
(br 21
(k 7 21 0xd622e21e11e599561f43593b121142204cd96525a4485593e1b44392f1ce0bf2b4dd50c45c4b8b319e2acbb15b176252978c71ba4ed3312f15356c3b8912de43caa9373562acc593b26c4bc559334c42524c5431025542b4dd35a59450c5598b28ca98e71624ed4b0599291021443691526221cb292f50c58a261152b52b)
(k 8 33 0x614c085b49093b18e654a99850412c4ad4d44855d25a594b497112154445d9114a39c438569221443693150c0954bc2b2979515b4678922f4ae8e530a15a908532e22c4aaa9a063a9a979551c4408262284ab1ce27c43a8633c4b9460a112a98855a524749a90a0939429795d25652c4bc9086b13614c998712569b82425680d102a1b8a24228d991437042a6508a362c2b4b10a1146484ab0b115652c388e75bc28656aa208b81a23d43156c884dc715c454d3114317e614e08532de644b89510ca4c45590aa48478535534bc4bd291225bc9b9214f40345188d14d2629791d1562bcdd)))))))))))))))))
(br 86
(br 151
(br 153
(k 8 26 0x19528a6045b5150e22c411ecc8bd97a284ad94f584252b695b63c5054d1292c2be8a2a7a0b21884523a2c2908e526a0914a55304f94d2ae2c45287b1ca4291512e56d1f09094123c8fa920bf4a52714d14f29a4b91d25212a9380d1952ea4d449d3d1541e8e528a454505432be39cc70cf27a544b497d24e54c31c911420f65d89708f454242478e522a2f47d00d1c4588bf22e8c82488a8ca51d4b09b19227c2f8a12862fc5e8790fa1164545254d2be25ca29621362c426d4d1ec226b09291ca4749a9192d25f4308d211a2f49e8b126a48858469224534949352922fc0247d33c136535752922c4348e54850d0bf2c2284dd)
(br 142
(k 7 18 0xb14ec5452b04da8a678b482c54522ea98f649c54c610a110d514910cf2d2c09290c88ae8ada6ad08c1a8a508a29352c44ac552a2ba8a885092e1bc3d89f18e464751631665b4ad89b96d33d210cf2425a89ba861514645085d8a119e51c48a8a56c465752525282a625da1256509272be58c3095b28e66463894b028a8dd)
(br 186
(br 43
(k 8 24 0x3182351529a504bb1ba26c7385389b33c5b49f0a15444acb508d31c25c1d450a763949a8dd484234b69222761d4868e70de0a45a91924250cb30912825e88994a05d1844289b16610d18442a2654433ca6a4224cc90e22865149b8d7117244958a52fa58823cb311217626c5e929162184a509b33cb589d9196044ec851435746e8970974ac26aa190d4542c2cd8649ae1f47294917a26e5898112b504a395152c694598a89922f51313c5ec13cb32ae57cb192b07909713ccf1ce45c5a89f0c72c426c5053b22e27c6e9632562c4bd14928289a3e1ce252b491919e08c1d94b14b276514abae60962ecd707368c2256b0b3176b18b1a2a26a09e8a88519e2944889f17a1d45a9361426e88a93b4ad53)
(br 32
(k 7 20 0x35c2fc6b8892a64ac9f1411428a8398f226c23c94915052604a88792f4284b50e215b1cd2114131c5848989f21a17c959172be4dcbb96929664856c63ad22845d82d966488e707b13631c44c5091e22e4985d0c62825e84da5627c2845daa60e6a58710a124447c9096a67850915256588dd)
(k 8 33 0x735655b2ee5053b32a51c728a510a4f45654926a2c6958bd12b2822c45997717e24c9a91916d29246473286ae89daae2b24dd4b08f90d1ce2f4499371625747293d2ae52cbca7650d4d1a10a5485172262b2296a4aa632652d450de8e29480a8d72ce4a4bb913153534a18e714d52c5a9410972c4a28b3544534a18e713e24c869af326644be8b517a54cad9452a2478949351620e646449a824884d4912c252c8c91311e29a309915a41c4dd22a1263746485d84a214728a509b44c318b50f228c1f4488a516a678e713e14a39c6789f09f434b3086a2a4a49d8cf08a5145a97e12633c8f162508ac8aea5230e50cb1889296a091328a5f40731852911e394a2ac217623c9116127aa88398e222a23d7908b47c5041c4cf12263833d6d2b664cc193514a5352115b1122b66791517e19e276ad94d4844884897a8684d92b2c55f)))
(br 175
(k 7 21 0x15c5344d93b22612e9a9771bc2d64b9261924f894a5626aad8a293d23e4a4b194a2d256cb51ca0b16844f95b2b252cb088fa8a6044a849a1a162378a51612f45147118e505150a112e44c388a518e484729415247385185e92923c8a8732924842ed4b0c912c23d7917e2923e856d212268689d95b1154ad1f0412564d48a8930fa1cca59931422144891304f2f4518bb26ccf)
(br 144
(k 7 22 0x14b29a69c958a3514a09b50a4a9651ccf08f464514c713b282db82d431aa4a8a24c8f8c928e679434dc10468433c41514db96160c515351b72325f4b087b29a4ed170a4a9a51ca09512d61ec328c72ba25cc696d1374d49582a26e1844695d24e25c3d8c714a5855b12a4a46e8e5)
(br 160
(k 6 16 0x2b89ba924d4a292903aa8a19e8a8bf0bf21444ca18dd27a4683084713e31ca5041114a488a92a19e9aaba12a2969a94973419e6392228a4d4b105722a2549494b2fa514bd)
(k 8 28 0x684b4aa22b94908a95115ca9945045493276ac8212521e43a89b12256c4289b91a224564a51352cc6e8e70bfa8a5b4739191194dc2fd4b33617e295290a4af6224ab89f4ac4799e12644c5149713e234a89190c2214c9684728448cf22a44c22d4b2561ba5d89b2d4a10ca94a04f2cc571262ec5f8dd15925214a14a2244285d8e62d46b89e174868e76845189f07b2fc2fc2ed49234a110d27a24c911495447284992a1a52948a8952a2464a297a0850c21cda116a64ac230e654be8b51ca694b1957050915684a993b0b25f4a392b2522f4cc8e55144a5271495e44a56d019e8b915514a1169244939812b6ae8a2aa22526e848a321ca9eb22292574208891ba31c9e88694922a574ad8dd584a28911ca2547110d1152ec62422e59a9216615d6d51417686af20b35153d19221a4dc8a8972fc14286a9a27a26ea897a342c089583da76638d0949464b1)))))))
(br 166
(br 153
(k 7 24 0xaa8c48cf1662c2948c92423d887a8e2f4484b085850d45c49c6ea52192a888911e1152d45f94222e878b8a924f8c48a5a1aa285c48682549f584712922853710d2c29d83d838ac225c4d88b87653c65d272da6a44354926a514a8838a5222419e519421422b88f27aa983948a8c207b54c713126388f8cf137224b089312e2ec5f85a8bb11250d2728a454a5887a52a085d8648bf1268684914651c4a8c705f35c4d8a512e588e7)
(br 161
(k 7 21 0x156908c928227c9b8bd2a65bc17a31cab26e156588c593e374948a10a128257d210448571ba5596a10a64a3e27aa58a5a2a192498bb0a99263945391516a28c4f857ab6284a38c59492ac2c4a509da829094b0bf3752726a093284559710d71e4b58691120f25a8af1291425983c94a3744dcbd0a487d2848f92114a588949928b8e7)
(k 8 25 0x939622d64549384daae23d3713560446447cb14f43a89e94154411f254412246c4558931ba33c3d95110653cc095f1c44dd61137156508a896916118450a5251462c59c94a4e2aa9a94613d4dc93a2e0a143c1775fc7b2ce2d449a422c4428a712e654729450b12429a8cf2ba2f217e5085893d4dca28cbaa68b887a825545041c4caa325542fca11560e227abba920d21753703ea1a31c559621832c48c847acea9a4e1711c44f4a08e5484325770b345c2cc410a08c25e84b8ab2c4374b514110a54c4859333c2acac9428f8e74ec2840ec4483d99e3245e8b11372fc2f42d49f2bc252aaab29396f1660f6564bf98913e2b29b9472be4f44654115928251a3e13b1eca089b99e51ca28751454847d13723e51c86a2a39c1765597732e28cb59852ce5bca896107b54c94864a1a5144841ec711125d472a7a2ee5ad370b31764544b86914a484b145d4b)))
(br 115
(k 1 0 0x0)
(br 110
(k 5 19 0xb882fd8f2cea0894a4e45c9b82b9262bca585fac235c3f88f12727c504b896a2ee2acbd0bf24e3c8a1)
(br 139
(k 7 20 0x11d1494842946b87b2c448827a7a434bb0be21a194bd0910e22844a96d0d228c5f8b121a146558f222a2fc9f0c897a1a4890868a10f6588d71492f4b08518ab28a485290671d4578868ab27c2c4a50a51620cc1f8710962244f81e8ae9e85da1e598a48bf27a2542c8e50d24849a88aa522242ed0d0b12ac4347113e244b891a14227c5996a10a2acc9)
(k 8 30 0x2242ec121294684951623944198e24c5d8bd17e3d829d2712c31e87a1a15ea28909274dc5051326a9d847c8e8832262845d8af17e53c539471275cc258b08ae4d4868714ec9ba5217a8a887abe4cc1628aa5652c2248f94b1614542fd2b0712d447cc914b2949f031c488a54ec1584f07a214c39732820e6b48d71ec5d9710ae5dca2953090863a8e5bca98731463d9132c661cbb95712935c4ec588ae8f84b26e0d72263d97a52c27d6b22a4ccb315d12a4f42cc478c910f0ee35caf88f166ad8b52d65149ba4223e2549bade2b62cd7710a2b62242f8ada762cd9315912ab48448ba23a5d94b13d28c2769096929694890a6a2aa294508c916a25452521296938b0a2a28e17a8a8949662d48f846a4214e9d85989094e528a48bb16a3252744c29c484c70a092131ca59472a61dc4f85d1cc6b8bd08208a488b50e23252b0950f64849b91f0865445085712229c4989f14622c4287f05f2cc3893b2c4ab))))))
(br 80
(k 8 42 0x4587b09f1ce2449487b19209f1ae49cb52d61c44298322e4a41d8570961ac4887b3523241782d561112328e750c468dd12e15b21ccf1190b61ac9496122e1b4738c91ba25c448cf096a986788d30612c8b8632d622473a2610ea78439621f41ba2d41c47510a44ca683a99228c8f08a1b44584b07927c738870fa1ec5893616b514b08750d744ca9929122394b3087226394a50679763744b8912ae2247388714a9da5e15f0a0a621c4679152d4488479ae19e9486b91a3244b87d4bcaa8b122e9589784399ea58244b31430734ac3885716227cc194d09f35c7391712b4ec39c499160ec35c4b2de5a88d0b152c948c9176538af08b8fa5f8ab)
(br 151
(br 71
(br 94
(k 7 20 0x1764a8429191ca25491161434498b529a454c086508a9532565149f16a2cd3112e0b31045a8870de2821a8a313e5443293610a5288c8a537428a4647d2625349b85d0f22321749891237426c9596a15f4c50d144464145411ba434ac88cac2a484b89109128c4997b047214868599761740d65296a24e448a387d1335051509137481)
(k 8 24 0x448399210e221c678971125991d0b323a1e42e8711444091524e19239c8508926c2248d14d35c7284d86510a2ccbb09e87d232654b58630ea5988719e1e44589b2562344493e22a5184984ac93104468a506795f22486844a9a5446e8a21462e8a092127c4648e83c9761744aa760af92a1d44158413e3c8b314d1ce4a88d10a6484f96b14d18c9d8dd22a2243a8a491a33c738e213e0d66b84d9924ec9391d12729a908e521c2d62d8438c90ea2cc6788b0aa13e52a661922249308b44ca9842a764b45d92b204b507294a4744f8bb1842545d8890a215c318cf22618e3583e93639c3c8870ba28c91))
(k 7 27 0xf64748b9621d49894b1ce33ca389f1124b4a096623427d6112a57c95839cd723a28ea988c8891d42cc9f0b126c2052b0d712a50c4592b28aa596a22a0ce224b089b0962544b9272565298e3942c42148696648857d2b13618e08491131374a684a8f6102244b310d27c7297a17a4343d88928e4744d86511a31cbf04897a39529))
(k 7 21 0x4c42d4dd1660ca5885a90e10d2d48d12723e4786e98e14a9592908f0a99412242248d0c22823a8431266b95523a27c8687b14a558234b512723e4f855a5620c49d5314b45c2250d0c2102348959264a43d8b318e3942ac3d89f1123a92a1664884f90d14745c498dd2c61ac0d64a8752ac296418ca3942ac49a565e8e7))))))))))
(br 134
(br 141
(br 136
(br 107
(k 8 28 0x49c6d10a514568598f62ac8b96225e32c8b92710615a639461663996f08c92229caa9760d4478638512721ec558610e65d4428aa97645c9891a27e48c554c7154514890638919564287d15a45c2c4b32a41563d9532464bc408871d42cc5148527c54c9193b25e28a588c71762aa1e491048aaa14856a7e2aa55856a6e1a55548f0875a45543512f27a8c82b98b1063282cd551625789da620f26945d52f1360f4515591755f4899192245d46848522662c418a21121448c9525e82f92322e47cb787f1764ec9783191e20c578a708613117c9f13f0bea689388d1b410a5196627e27ca917725e26c3782d0d2104429120850e25586f0822cc4391d09a3584684793e4088e9591942ee4d8ab13e154579232f42a52112f1312ac5ea260da152475232b21948b9372e619c6583b8a72341b49b2c4b5)
(br 137
(k 7 18 0x9109d95a2d2b88772ac47498a5e2ae3a8a90f64f429c59829cb35dcaf9692b610e6096b5541668e87717a10e3a8590773042b46733c2f4aaade145554ab9b727e594ac86d15e938234a720c1d44c5270ee5d81aa538bb2ac41865d3b21c3ba9623e57c26d2f3265bca59710914ec5188317649d73)
(br 142
(k 8 24 0x2cc49c4d8328fe0ca9c8c394631c429621cc2cccf2d25bc26c428a312627cb48c7122164a90c71e42cc8305498e47832d972e646831c9b29c6a4cb8b32bc1942cc678d50a21e4850a92bc39832871244194cb2de4c53d0851621d4b48a72ec2fa9e87324e64c9d8baa8a0e2a8891aa60cf4dd5909b1a4a185d43986b0f264c5d9a539a514712b20d5552ae1364f5a90812bcb48328a92cc21c559272a613e6798716255d730771360e29e8b32ae2bca32d41c42cc7515e31cb4b0a28a2444687514e1644292318e26e274499362765789f09f2cc28c3c9562e628a3e92348426e599270f62ec3c8c713e064de96224e31cd51792d4ad)
(br 147
(k 8 21 0x13a2b454448c67b1656452d31342246579aa20c5e817c59d51634ac8569125a84f8ad6142b49193f1d44e45899b2da4fcc08793066143e867ab2a682c523035855996918a71392a2608ae28c1264d8822765784ec9b2962c41f45e93a3d84989da964185a85895b15e6345aa72c88a6ab214d18228db715a13ad08b533d5514d16a1aaa59653062c45689ca5e28ccd8890b120c8512f0f22bc5897627e6343d8c130a6a4c18cf07b106ac85696217126d7309313e44865cb123e21d390cf2ec4eca58b895a6a4ac9531622a69c84e9595545a48509b1d49115517697a8a0c0922a894d25e2341549f30a5642a4751aa4c4448851b42b42aca2a9614e439831854c42c51727227eac8588f62721eca2a5e15e2724386b2245648b94b20d7f15114e4fc608910ba5946584993b2ee32a97b4209f2d46d09b2ec5684695e156a985688760c27c579832b25944697115a518a988720c8f)
(k 8 28 0x9c8b88be2ec16a21c419952de9c8bb05730a48ca68790795c4304872620592c44792f1222b45d95311a2ac988438ea2cd394ec4ec908872de28ccf0aaa7624c368bb19e538488ee0712d43693e28a2a23a86516629c4887914652c468ab3126389c8ad0ee55caf8ab18e15a398791465d43688911a276488b50ea10e548b693e6a8639312ae5c4bb8890b3354b488d17610e4c4bd12229a5889f05993d32a9c8cb0da554a28a315a5aab24d99b0555fc2aa31c48a7611eba8ab22e29c658a92722cc2cc870d61529089f14614b48c2d48926231c4384f0892ac9f8919171ec4f43c8b510e272478a32f42042c97615a23c90952a281ed3b122554599aa06532c3e8b52c41646a8b30b31949094d16a5648b8891b4af13115a484ac8cf25e2c4514c11aab28608b509e30a2d48714e27424843975152126568b530a20c9ea76174518b13365fc85)))))
(br 140
(br 157
(br 103
(k 5 17 0x3a9921fc598ad0e6152ab9372de49c5e8b89274f4368bb0f24d953)
(br 152
(k 7 19 0x14b5844186729e21c1a8af14b4e42ec8f3622fa6a8a5b822dea684bd3919639c58aa62a69e8398bf8953542848716a1c4659531761bc54c8f1ce29a9793d3241aa5893d296a882c49789b30a29d6116a2ac21dc536239c2d4c90b54e4d7)
(k 8 30 0x1b425449cb78b321cd691f0b332a49cd52a61e41663d9620f2554830b31b4998a71551661e4438de4d8bb1852442ac658bb4fc49c998572a243c9c9571762749b8bd18e35a4d8b51561e45384391e32c1e4479222425683d94d1aa9e8368b30d24a89986712115c274b312a4dc5f2bc15e5386710e1442bc9091e0fa448a11bd1c4568851761622bd6d08726e2f8cb0aaa7e55ca99393225c45ac7b49c2c243b02244930598b126c369613022ec488891734fc99a5e1352ca644ba9832ce16663858a9a2ecc28f6122558cb11e0c2438554910ad194c0a7a1024485e843a6a244538a915a174c90871d4534224851e4595210b317a4fc4496a6b8e706b8b12b44297f16f49c1a4930931d4738484c73542bc3d93f29649c174938b131c6c4908893545549a9ae2447399216610a6b96f24e1d4bf8af1422444e89314e438909612d4162438ab1aa2664986f32d23)))
(br 115
(k 1 0 0x0)
(br 107
(k 7 20 0x14d0bb98f13e594a8927272a5956152438a5a6e2b49985dcab4f45d54f08132a3c85a8989564544396248458427c649315343a8cb8f632e31d95356153534b4a3e15a2446317629e998a68a7a665ea5e0851ac2cc7f0ae17a9984f9522ee5684e98e0d65782c4852d44d4989461221f4598a329c14f6accb9271ecc91370ce27ccb05126a32e245852a653451836a622bc9b94f2ad23)
(k 8 24 0x4897a48448cab0ea28c5383f10e55c9b9390488575c452cc926e55c678d527e544a69531332ec4d42ec951aa5348a95e19e9c8be93527a5a4ab89ca9a594c68ab97a29c3699b2fe978a694f20d3112f3425c4d497527e4cc419533365fc2ed350ea43caa8915b4554bf93709f4e448d3d0e633cc184d89f8aa8cf4e44e54d2d252da10648b51962093e60c5ea5e2542aa4bda126e4e43487d12a3a843832992b284389e9925343e8c70ea2aa678a11b421c554c95c419e479762b4354aa8439921ec5695e2aa30232457864a46272a8b422b49faa60ca554ca9852a64e4428752444e483048a62192a68a32fe4fcab8a5aaa20c5d93962d27))))
(br 144
(br 115
(k 1 0 0x0)
(br 142
(k 7 19 0x4fc2ec5389d1424fca2a765644ed370ad88f14629c3ead69c89b95914e284569832ca5152f1592722b623cbc89d1465998326629e3689cb4a5942ad5113764d5f09d8cb30255c9e8c714e9f92f24c266598a70b14dca195127a2a48793e2da5f45095730a1aad89812ca674a893d4c42b64ec9e95a1c4518a11625442a4d50a92d4515370d51841cd311815c465a460c76041cc598c711e5145689d11a594a9047936c9824c9c95a6483a9761eccf)
(br 103
(k 5 21 0x13909c98e2c247cbcaee4fcab96d2864dc152568e24c45a83998266c3da765fc338bb13e1462a523)
(br 181
(k 6 16 0x1392965c49b973246226c699b2fe1d44190f15a2a45d8af9770d548c6a53d27e304469371394c45c46093d26e564ab8c70419363f86d152a58a69765fd3b)
(k 8 27 0x8f0f610e3086304d8ca8f22747b27e50c3386391e29c4e4d507b27e23ca904b30446a7630a494a189c9aa5145199b4c46542fa4bc539ae354cd88d4ecd39672eeac89d8e614d52c5a8c127cc389c8538d54c4a684b0ee28c5698357c2c49d97324c15a10e35c999570e619c5399218e468639561924984996a14298859867156354538ac8da47c588498beaf8ab9969d86493e578538d72620a929cc908757d1309b0c215235d3b15e1dc9fa6e1390c22343789311264c1ec9503d92a2349b0af2d41ae30a261661ec734ec4f95b18287827e6495e18c3c9932e20ad0c9254c713b29c2bca90a72766a87703d99243b0227c3553114f2d44bc548c73525c54526e1922bc438e60c927452c9e95a0e64a8648c2296588a596a28c2c4a935d2303e8f64bc4a8559ae19c4ed370ee27cbb)))))
(br 152
(br 145
(k 8 26 0xb2b02664a2abe1ecc18150b0a965785093a2a6a687396a0e652c939820a5922608439962b82c4854cc2449da7a13e354538950ab29e4cc3698d0ce254578d519e2d4d08cb162508489672141dc8ba4a13a9dafe5440852d53d18e57c508cb13d18ec18731ce24a4e850b264dd1d12709d4745e94d16926d2f08714e0ac508730ce33c4886093e4f46393323a24c1f4af15610e368b312532c1ec4748d19649d3507b25e5e86596a0f613c39858a4e4a81f4b11422245a8588da2fea592f354c90b515129e514b12a64bc64cbd12a16a2ccb889513e2f4c1a9614b5aca30b52bc1ac578570da6c44f8cb49c53d1d08722e2244a8631ce27c5794e29a2f55b042b022a6545672b6514579374cc17c5996526e56c4889515e2f4730598c29363d86714e25499917324d7)
(br 115
(k 1 0 0x0)
(br 155
(k 7 17 0x12f27219210e9cabe5643253b0b125e6b84f92649c2ac7712753426c5d99e1ae65c6aa2e0b3324af14f16610a4d96f3226149f9432b28e85884d93b1e44bcbb3864545986327e45ccb064a4e12627c3697114d2b2439331ae4d8439562444d47707947426d9715e2f62deb3a762548f)
(br 180
(k 8 20 0x11e5ad351aa16a2cc5e94665c2ed4f0d7214b08c109f39a62c578d759cc885fd5f15e5dc26cd539aa58a194b24e35cab96744c4753d11327a514a194f2b227a6496b2662662795322a2ec9399e19252c2f86110a0b5284c6b4a1424757f32659c8a92718e1365e8bb1ae9782f48a84396a2ec5392728a35d2f24a9c82cac294b57ca79535c427c4e49109f2cc234b512633c4a8608fa1562ccbd0912b25d89799210e192489aa13e2ac3b8b524e6586593d14e254254d50bd28caf0a31561124f8b31831ec978cb176196bc8c935d17)
(br 158
(k 4 8 0x578b5956664db8578428bb20cdb94f1aa9d945)
(br 175
(k 8 19 0x9db0256ca19935c445d451174543994d0914bca88c384dab227c6056714f16f24517153276b085651528a4ec5f57929a29c19d531794fc8ba5e22e564774e45144cd6710a56ca893530a69430877091644ab89cab24557f03993e5bd8313929e0ae9d8a3196139354a295913b614659571464d89c8ab5844ecaf08720c5854d04897127c7752c3040cf584b88aba8a25e6ab02564c91465443ba261391564d86a8c72c42c4cb1a928c648abab212f3554f1816151d)
(k 7 25 0x1970d718e234ab9772a25c421cb51aa1b53b1761dcac91528a2a69a89f035c648bb1ec5648d4ec324d50ee29a4f8a8959276a9b0a15121cb88bb62c12c4698d176614ac9571ae4954f153185564685672b65c45648708d62c3b8de0a99ae31c5388d10a2e2c295115610e5a8cb4ec55d8322a514a1ac2037a764d8355951662845194d13e60c8712216b22aacac22765e9454bc5bc35c570de2bc3f8a30d630a4d46b885146538bb0ee49c83)))))))
(br 156
(br 142
(k 7 19 0x5445882acbb1aa24c4f93b0b1324739171ec518cb0ad57c2aca887526c2ed7114e0ad17d214b10ca2be979350ea35426e28ab9aee4ecaf87534243848a7e28c12264ad216200b644d714e4dc45ca3274b303188f27e57ca98a32cc7393b25e2c4b496a0875cc9b82895a324b492f0c726ccf)
(br 107
(k 8 24 0x13502cc491761f44f8a68beb98a704953c534ad1360b56844683a978685593222bcab2c4e08890bd0ca96212a0cc518f617a3185195a1524488d08927c17c914bc10a28820952494b3956c0855aa225e2a42145487b12264c9295b2a25e83daa65bc2ac9f584322ac9535c42b4224ab01949d2c4be83f92a1566492710a24ab784b0c22a64889791229a5d8af1ec6588f1552ee5bc978a914e2d53f0bb8c2544d593314e43847c7b2de46a7608d28c3d84387b15228c2c49f04a8fe21d3b09f15c4ec6325e598548b115e5dc468c929c5b49da660b314b2d4be9895ac52d2f081152b484d0c616299a2a16925412a588ab30e5f4c093317a8a97608d16658a6e16a146baaa20a9966b49251512c4be83d26a234649228b8e7)
(k 8 32 0x8f84ccc159cbc95927e9d8770d65442ce4da6a2cea29611270ab0439369dace4cca68772b2b9821d27224ba90f26e5a423c6a8cb2d22b4af0a6aa65182ee4398219657a9614b21c4ecaf14528d5f0b109b304b593e12717510235451951254b486b26a1443093726c998c133c2aca8a7a39c342182b39531ce2ec53a765b4ba84d9124dcbb93d2b2244b493f06089f84d9825355519659da11934f473a4e029cc14ec9b17a5645a89f1461ac6594d27e2c55f0e758499a5e2d607b16a4bcc8a4e2de60ad24ec678bb45c15525e53c6457315a2544130e4dc9ea4e62cba90f2964ccaf8e756c16a15a8b8952bca68cf0a21c46092f4541ec5dc5dc872de66c6a9590ce54c8ba7661c9b9511174f44f54511729c3546b09f1aa544539462b2288439822c4b3)))
(br 168
(br 142
(k 8 28 0x29c55a461229d8bb27a54c5a8930e21cc8b85695e39c48c9f0a721c6a810a918ad0f6274ad8d52c43888113e276a99171f41ec8313f1ae1743c89d1aa3684fc43a7a478519361aa2ec519422f2274cd9912fa354438b52ca5b4a190f24a57c73ab215f60c48d272d22a657d912ae2e6ba8bb22e1ccac9961aa55c18e488a72be26c439622842c5532de2e66451713d27c53cab8a722e5185093d4fc24a6b84fa2e2d450b261522ad69055a7a27c92ab213e5d9660ab2d2598671461dcc98d71ce2ed1304394f5dc2d53d0732ac568671771dc1f4bb038a7aab821ca728c2ed2709345c0f626cad31ccf)
(br 154
(k 7 20 0x1ecaf51415e9e9232c2274244b127e5d4a29590b3284a68aa99e142a9a765a410e5990f1461dc578bd19e276209452aa2ec348e744c514ac9132d410a9f8bd28a69443d8109156c4f8c0aaa39c6945dd8148cd70568d09aa488659020ad48c354b512256ca69592c421c56c9115e29c554b528448c2c4ad2f42541ec5e893244244b124a4f459181142554a29821ce898aa95933d27)
(k 8 32 0xaa98d05689149c4287351499850a1e9181932965f4852aa2d45493706a1d57514b2bc4e9a13162a692a4613d53d33054cb148d2735c0af48d451a44944f4938b50b52bd230d24cc6d05c49f90a54cc195b13d59c4f5272de27aa589fa6643c6aa46b58b888324a54c5d98b2aa608a2abe26eb684dcd75647380d53d13d2e25bcb298348ca5849c8720c26d332be0b89362453d5d449d530ab2ec49da10c11745f49513d2bc244beafe182368a10d72aa1372bec8a8a284348d50ea2d4194952cc21d5917f4fd3b0578b32ec49d230a207926c5995a2769f85996d15e284b38772d21aa58a1e12a166a987714622e9983da4e1669b8baa462464f89baca2c24dd450558a2b48e735c2d41025a8c72a44a84e9960d224e929652c42d45897616a578879612846a8da15a28ccd9251aa1364f982a685d45eaee1d44a8b50d2564b28e734264caf93f44c2aa9d89f28a0aea69252a666cbf91713d21ccf)))
(br 88
(k 8 23 0x1554ec555933521943b859a9e1815353d12761c5357313e5dc2acab94f24a8e85d45aa9a166a28d50d72b45d85a97a2448991d4bc5549db1a0bb17335cb58bd4bc8991f31620cb898315e494a9a2a13b2bd4313d24a514c692716a1ae8a97745c5149d94d57c2541b4899b115a9e859a4a56c4e8b531a8786656f24e55cba92528a9b88a8bd2aa5bca18aba9624e35d5312222a5793721e23aaf8489261ae8b93b0950822d41e8a30a2454578569425142e95f0f2a6a6a14d35c3e8a123e43c2353b106244cf8a995e22aa286f12627a9382cd3d4743b94f0935ac35d3711d57d3f)
(br 80
(k 7 25 0x770bb49c7386714e1cc4bca913e21c6a8539122769284ec67a26226979660ee39c93ab613613651436a4ea685552745454c49ca6a761662549b9152ec7395e0ea33c4f843a2639cb508715e19e599462764bc5999624e2ec488c945c166de969059873684c094326a1dc4893f5d44686d13a5144bcad0f222e518c696f12660cad9911ec29d2709f99e4bcc191713e1e4369710e65a85995e25e6589789799e26c599131965d88b9374951d)
(k 8 25 0x13713b0aaa7e9a95f13e2769284fc616147398d28a13d1852f1172aa57c59d2f28632c5794f28abb821c5d8c25148d0e756cbeac25a42ac9f8c69bd1265d4ad1355a45a45d13b1c43a82293f0c92cc52cb48baa289d9aa087324be844ad2928a28ab56c9108993d14522e5dcc916127cad96906d4bc35ca99132ac6a966c884ec929372be5dcb496624c7395b0934bc5a892a2e2ea3086d27e2887384ec35d2f2ee27ca192527a388af1ceb08790a3144ba9450ee5a54d0870c726e9d95309b49428d3522e1444f99e2aa5a4bc97113e4bcc491724a2d4ad9910d553467a4e11a13d2a65692f1b121c4f99d06528ac89170874942ec750c9354b89220bb1265699e19e5a9a947412f184a28308a715e20cbe94f44c739172e2b09250a293f584bb0af50c2b5270a235515)))))))))
(br 137
(br 106
(br 103
(k 5 13 0xb5039ca10fe1ed1d2469084d95a16a1ac33a4e0d68a893956266608e5)
(br 115
(k 1 0 0x0)
(k 8 32 0x4d49088b09e52c878b3a7615c53843c8f93f2ac909822ba34848a221822429d93f2d4394b49214c40c15249e95929e1b49b1122543097b10a4ec4595d23a4fc48a5e2b410f0f65aca191f4845692f0ae19caba7611e999661a730e439672661844295724e24e5587715a31844887296394938e60c1242438fa1664c49f8de035a3a3044fd0f32e55c9d85723e558428448c14ec50c4791d324214b30a59562a8a92ae1bc2ae2b5210ab43c7314b1aca70d20e522c7d13b11e4d8aca6a4cc59c670b34bd5f05a90e304a31212b619cc387726229cb49272bc2629d90f16b2424387724e5f85989490e4c4338830ea2fd151272d64ec49c75015d4349c43ca705548488864a624742f91f2ac978a494f14f49c670a712f18c8b0a74fc1365a8fe28c1ec5397e08b2fc558de21e598a493525259c558c14552302d25398d2e648cc92de4cc3e86749c358a315e1925987523a22c5f87b0912b450d1127639517)))
(br 136
(k 8 33 0x33cbd1626a45a8af15621c2c49116b35c468c6b2e0fa5f96313659433d7749caf91d1972b69e9730ab2ce1ec5792516229c43a762864ec919551872aa5a491a8a8f82b45dd8549d2914319e8b89394355c19ea1a6228a9781c51d15a2ccbe9270b35945145924a2142b4751822f4474cf08b20cb48912aa4bd3f0ab17a1b44d95f2764f45c43045aa42a293f2ea59425cb310e20d4b0569772a22d5272624a4a18af1ae29c458912ae45ca591d11a2c49e8bba765d8e5)
(br 96
(k 8 36 0x5844ec4888727e48c8d1435dc525150ad091a86938a2a2e558948aba761562fd2314e8785850f1062ec55d4548448c8ba4a12516a4fd6114e25cad9552964c44a543242514999172ae648a88918f6484a288d14e16a938918fa55c99899a2ec484788d3125dc55d0f262242648d20ad0c22acaa8ca1143b8a706a5dc9185fa4e2be48d170ab2665f49f93b2c2234a490a14348d0f09d90e10e879172fe28cab8dd2d449487a2a10f16aa88a4a4e4546ea6a5889486923e2aa2aaa4a664c49e9512421929192514514e9d93f0fa45c45c949212621acb98c917621c9aa4e6785e85249b28628ca78b50fe2244288d10229ccf27657cba96122e25c2fd570c63368a95d0a4992168428929923e8649172c426c5a8a134a4ecba88b2f629c4b92521c2d6aaa8a0b15553f0d224e494912c613d3245a9452be9898d0c95fd2f)
(br 144
(k 6 18 0x24ea186f2ca5648e95713657c24a5688d2da4c48e8a92d62c42b4d72ac408a30a321c2b4929631761ec8e99e374b98e7)
(br 146
(k 8 27 0x9389789d15e35c4bcc91ec598588de08f5548712f5ac989655248b8910c9262a58519562928e89d8e557c2b48b8e556425ea49312f46247296511e4fc3c9552e652c99aa217e2cc4bd311925843491d1624fcafa6a0c92ce998bb08ea664b8852ae10e2f52f29645c55a5227e28659a1e1635543588b0f610eb997910a5a494894a665249f94b1568a85e93532a5f45094b2c2514c491d2d215a2c4b79632c24fcaa89713652ca287b2fe28c28cd72cc2f5291493246793b25e4c523)
(k 8 31 0x1270bf15e5695714e10e4193507b45c21c93ac60a72b4ab08ba4e2cc910b124e5d8458ab32458d310ad23c3751d1ce4ec292ba81d9342a495a5097929e585552c619eae93d10a2dab2850a3a1a126d3504dad249d450a14fc4385a4c925221cb30a30a3584b51ce04d8bf112b9923166275492c25e8aa8ada664881d4489422d42f4bb5640de5d84d99e2d4438b31ce10e5e8a29ae15a428a19028a857ca48ada66474489232b4b109391e2fc6491d0bb585314bc72829cab1ce2ed0f))))))
(br 145
(br 135
(k 8 26 0x49c1672b65452726c6389d11629c509822fc398ad8d20bf4ed6127e15b2c44d9ae0e24a91d15114e57c8b86b15659c4a9712d258443a860e210a0b318e428a91368e9332c460a4a0ad49c5f93b4a412a3095e3024fc458594954ec5356b32a1151ed4323a908474b49752525bc3995d15e4ec9eaa250c939220a15445696929a3045a8a911a254b092905f98d1ec50c9314e0f64f89d92a2b6bf83d8d664c9295e12a5581ed510fa23aa197f24a284ba9222245549e917156254b39650c22a48a95d2664d49294d2c22449497f22cd5)
(br 138
(k 8 26 0xa1093a92554a189099614657843ad217e2d4d514d2d69b851a322aa9493e0aa9375345594b32a58d2728a6346a9350e657c9f97f2ea584a189385d58d4a4a297109393e5154d2be18c8b8e709b24c5e95e22cad1270608ad49c534a59ad2ea4dca28e727eb1a424d4b4840aaa2f4afa5e0fa16a051ac224cb135231c59a926148c99625c2d49515e1d45588903ca665ac9f9350b14bc146498b10fa8c82f8752ac5783e92131c464b52b42c4498ab2a4584cb91a2925e9690bd13732d290b5204d70aaac20a28f22f4b49ae53c94a9230525)
(br 144
(br 96
(k 6 15 0x4f8938a69926a92926c0d527c9b18ecd98d2ea09f26d452865fc31a648a32225fca18730b50aa3742c99b0ca28ab2a4e5d48719b2b421c21ca716628c7d04e93619497)
(br 106
(k 8 21 0x2be19298876192c692713b44458c64aea24ea68534c7093a9a648811662fc9e8b52622a897933262378a326c9f94303e95aa897f0c90aa13624e1f49311a2541289daea568ba9422c46953105f2d429a938e758c324b30cb13629c6d0c911a1364985398e5481f4c913e4c43692e578a881293d0aa569812c62d6a48578732d4308579520568fa9e92f324988de9752851d14f2f21643884da4e44449ca7a3a2ceb58c0a965244753709b27c57ca7a5e0d2bf93d1810ab23a2d40f47f0ad4ec9b07b2a46345792a14d49c631041428e8412fe70c3485912a18d3109b12719e2aca693b09b1ec9eb0218cbf9431cc0d2c68a326e69446a5239d5d)
(br 101
(k 7 20 0x6f04b95aa288726c518bf1490ad0ad1942b4a151424d510974f4194c90b8a4e21cb10b118e4fd430b2a8a2aa3a2cc444474649275149995e24e4745f8b291aca8568af093a7a2fc5685912625e5749b0de8e96a23a276309455d44ec2d4c915e4a8114c905d2553111107925ea294b1452ba4c434ac25343697509d08726cb50b10c9584558492ea4a9ae12e2224bcbe9512ce6b91d09549c25d951564a426ca11455d49f)
(k 8 28 0x4744746b9292965155b12e39c4bcc70c724c578548c71ec508cf17e12f53c2345a8f225ea585aa7a2c49b9512e20f2a283c8c18f6a186486b8b5084510c70b55358511d33c5141ec796b4514a6aca58412652ca4a9a31826d451f41ed3f0754a4ad09b1ac28c2a443a86458568a29ae5588e97527e58caf8c092a584678a2aca9d8598ad0b509f1743883495a18c9d8ab4741463e8872f6b88a199215ab18b88a329259c3e89732a69caf93f2fe4c458887534b0ad609491a1269d95b1161bc678ab2b44089f10e0ea598599620c72c4d709d5d415a15a338af26c584a307121cbf819c8735c21c21cd713466c97a9615a4496a13d4746bb2a13e5d4588690b509f29c568b312e24c638e20d42e86d13a1643d8bab222342b4af2ca5481e4ad2a249cad9672c635cbe9751f511))))
(br 151
(k 8 26 0x11d32c6a92515a1ae2447514259c608ca8654872fc539831522224d83a9aa0ea6b8514752b46382e992192608c1a6210e60c9105a90e444638439265a4988a71922da4e0a11d4608608bf21c655111273241d4d71834c4598f60c949c304ad1224c48897a1455257b03aa925948c8aa9aa214524bd0c10eab18c1a225d428498a8a4fc524ad0cb324524c99ae4954b15b32e59ca497926661ca58ad0c0a62354c99673522623c87515a464bc94b574739550658d7525691194fcba9452f6a68c3916167554998850e6574b4893a3a06b49c872ea182bc91128a5fcb19312f64fc4599e09313e59c4b887122a795528a58c658bf182354648cf30eb095f)
(br 153
(br 106
(k 7 18 0x12e0bf604cc89f0bf53449d292d2244a893619e9284f4912921eca594d17e9884893128c4f427a989368e82451d11925cb39175d41ec25d3123a49c9e84d9495d43254b26ea7832c915fc13632cc709b13b31e3dace24a9886593e34e4f5270cb4dc5d51d0c945caf)
(br 101
(k 8 25 0x16b09328d2711a13664893b4e6742c5752fe584534a5891056a9ab18b3a6a584648c185aa926553b11a6b827d272fe5944698932a584af9755a44f40b590ea8b564ecc88590ea2d44692712e6b8bf14d09735c9b137574b794b514122588ad11a2966497f2bc45c2c53b2ea16c35c870b12cc3a89393e2fc57a320b10c2b18a11822fc6494b2765bd25045c9f214468b594d0fa27c1f9172a61bca311625c4e89b15e1626085196a1624a8144b149410a6b92524c25421cb514b494c915124e6b49b89b9668c89397e98826caa8d75ac489750955849293b4a4087544cfad656cc48a330215d5ad5f15d5fcba93123e4fd1d)
(k 7 29 0x59c672de31c5f9170950bf0d65a4ba93512a4ec3a9512963242c4d75ac4c4a88f60b58f2568fa5554d0b1aa2488648aaa4e35c98a5213e2457f0910154d72b43d86928a1ac4589326221c94a9a5185095e13626e52c5696631caa8a90ea2922621accc9752aa5a4a493f2c654cd28a90b64dd6b1812629d83c93e18e26ca335c26c7b0b1262578bf19e04d93e989822769484a93128a2c4c94945ac57d513028e919)))
(br 136
(k 8 24 0xa194656caa9452fe58c9b93123233c9d86b3421b439aad88d3760d6cba96122614570930d65c456d4526e4d810ecb9310fa4654b29c50d1d0a935c574a28c7182544a993f07150c24ca189112e5697926245c544bd0b5a6e50c9f93b0fab386aa325342b46390a2ce19c9891729a28c3595b15e26c4394e2ce50c8c93129aa58368d72d42d49f2c452c2bcad1ae21c8908b95a1961964389d89d0d628c379536451d11d33c4eca71911cc10e8e91960c32c9f08715ab385398352c086b59290d54ec9b02b4c4bf)
(br 166
(k 7 19 0x2e22c4ad0c585e8b50826b95aa885a945322b49a10da4c45f85695e15aaa8509921469489889a9625545a85507d1d4a285155b232a58558b11ac324aa8934a427d6f09f2fccb0ab17e284588d393f2bc5247515d2b460529131544d507d16726e4fcb894516560d5115152c5453d0b51b424d310ad5245f94310e3549490a3120a121c9f2a21625684daca0d26e8209aa09b4c5450555545a5291311f4c1)
(br 96
(k 5 12 0x410b12e2146b1a6268450d551434a44ec4d99228a2d4aa97f17e6584d8c5a8656821d516242fd49)
(br 161
(k 8 23 0x19d0910aeb887515e1462fc67a3a0b5474ad08eaca9f8e707115aaa84f4c2891544a58bd30e59cc68752e2d88ec91d27e55473a9212a13127ac290a5252907132427a8e96f19e60c5088912a2fca59952ca59cd09c937a5fca488eb1a2a2949aa29231a5c433c7d2b4d88569aa292c489eaaa3742bc9514959ca584286593a5546a97e22415d310a30dd19698afe12264832c6a8538da105312921628e82895a388648caae22fd2960456c2bcc91122d4678c717a1425688504f996438604ad14229c354c927a104a29222fd69)
(k 8 26 0x2d45887913e1d44e88112a28465c5aaa252ca989e95b5149f9372ce10a9885549eb2e574a293f3464dc4b0b3aa29a89e8a295a1265fad215a9489f89faa267c3b86b37646421cbf0bf65ca2b162964759d0bf5bc59c3587d27a2c44c4b482ba526382994e3223251d03da3a5f83a99e2a24c4b53542b6a886aa6252c2fd5509728432d9d0cb59c675790ab274604a895532a9e865ad233c1ae214ab1262844f96a262474a71351aa29c4493f6245484a89b4a46d))))))))))
(br 153
(br 107
(br 101
(k 8 31 0x4849c8972d66048e9352e24649495307e4f9612a219c5d85114522a2c49309f12a454af8da29ac2856ad212e5784b92211527c8e8810da2c48d06d09f25cb593b11a126af93a24e9882cc5891922a28a5692f27c3593b05693e3785991615a25836915232498588932ed1702fa424a4409372d22449e856a3209c204bb12f0fca893112a3246388f2a61ac3ba7e09a3244647909331c4c51508b0ee28c6381618eaa92911e27e4e88d13625c87028c46a2a2bc40a2e2ccb5)
(k 8 27 0x1455305488a84e9264f49397a68417a4991509ec089723c4f84792a1769088b2962c52f1612344949899225e318b315e2a60b112a234b991906618c4e8b32966385b1369794613e2b626ca317a3243a8510ce614b504492127a4645a8b10b5324494b34bc244a597a54424c8b26243c8705cca916a4f48c90f26a4786315e2cca88dd30a4c53b0b11262624fa2e29a54c2420fa4b992234b48bd2d65144885996213e31a5e23a8b8324a69551bc948b112223c469192e254457a762b622c930474588de24d2f21e5d8b394b0b3a9e162a29a911697858a4243c4bd27094abe92a2a09f54490b0a0bb534908971921dca890f4fcad))
(br 87
(k 8 25 0x14519614cb394f26249c4787b0535270ea658631662245690f17a23c23c9314d4f424c6b17ea989395705754b49d4d14d2242fd0f27e2ccaf8dd2629d8568cb1dc57d431571151ba9394607b3248a8569255844a84b26a234a794523a24423a9d88f22a4f5390d55442b4bd2622c43584699657ca18a331c1969396129e514a58bd30612c4992509ea76a693f2d2454988890d650c5190e17607b5353b0ad5149485da3a252bd855d194c449d150ad11d2844e84e8d54c45d84b8812345a86d1622724a51513129a2cc4ed4b1626499637517)
(br 77
(br 157
(br 152
(k 1 0 0x0)
(br 110
(k 1 1 0xc1)
(br 135
(k 4 8 0x478939822529c8bf1124648e8b3)
(br 67
(k 6 24 0x11e163305271aa2343553d13912c4e4cf2f62b6b085f8ea5d4638d38c12cc52c8509787549ccb0c12964e442a4a2c62969095129ea68d68305552e65448c9624182d45eb2a535711296145cc928cf4747296f)
(k 8 27 0x25e0ca9c9352de5ac909512c423c608b116624c6540ce5f49a9732c4ba8278762929e95a1823c88f2423785cc975ac2cc27060ae65bd610972425c4a29512de0fcb5abead9850254aaa5e5455b18257cc70ad12642809792e6087d2c4448bd12a28447b4292831d5b23e12ca58b10ae57c978b51666a84e5272be5ec448c70ea25c418e52324745e97e12e49c52447c93a72242abb2a2429e9511caa68608568d50bf304305a12a29392102ba5e2f43796f2e663cc29712a223d5f0c15d44848c96f30a51561090b764bd1f12f5ec4bcab88f49430293a9a17e2c2254ad1822323c85faea1bc9e95115f4842848f25ccf02f8970ce29a3795a23cc294b0ae2745095f07b3045a8b114d2fccb)))))
(br 135
(k 4 13 0x13e938ce2c41f8b32c653cb097527a23d53)
(br 142
(k 6 21 0x244514599422d45f8489462c4b88b9939484a8862cbf24219ead9b32a6204588ad93e2d4648910cf5ec27d6b3544bc6a92612e2a267a4a2322c490b0a15b4bc5d99619e6e931)
(br 175
(k 3 6 0x4548f8b113e4bd39)
(br 147
(k 8 30 0x284678d531e23c4e9a71461825e84b3064845486095a4f462c4e5353562fcc71532c421c9e9922a6ad8b8a96394488bb09f66c17333c5ead61bc259c935e2d6514198f652c6849ab3617a2447506f2ecb18b11ba34ea4921306454a6a5e142324729632e25449893517e2b45899b16a2ec9313914b534979514940b52852f0bf3544e4418ad16a518b58336df84ea522f8d522a514525672ca9780717d54c64867a7a19258d830d50b250894a966082b4a11aa498608bd1aa4886844e54d22a97962292192b49ab30a4544896b4942962fd295c41aa94a6219b4bc6aa4217a6e84e55b1aa25e2f45d8ad33c908891ca2d4c29152625c519654153304b284f102234288c717a1ac5da964f4498304aa91954cb11ca21c519391dc494b38d484f982978a316a2ec369630ea2442b4971ca544305710434545349498f242154519a72a2d78caa621dccb)
(k 6 24 0xa3162274a48a116a544a6931097aae4541f93d12a1d4a296727c6792112239464887126354568cb2c64649291f))))))
(br 103
(k 7 28 0x166c58d52ce224478ad27a56c408952425349796b18e2d45e8c110e0960c123a508a92424bc2585512a1a4478e512656c638f6274568438c13241ec9797a10a5449888d2ae50c3889d12a20c608ad17e27cb50b517e254569461ba1da4e1dc31d6107d07d31c438bd17e5acb094d182bd8544609171f4bb)
(br 72
(k 8 27 0x1961274c4182988971522f5691312a2615452ea24e2c45e8d512a22c4397350c4c59f0ad58d1724a23c4a44a4c12322f52f0bb12f3044d5852622b5a108515a4989884f982a784bc9ca4e4653b09c91955458885185354a894b05ea7261d3d1ca272a2856aca4c41aa9393927cba89d93d43c8f935286ad85893d57c25e4b83d9622846488310e2a42ec9f07523c25c9c9aa232c29430b14c49284b9468e8978a12761468c88b22432c5690f17a3048fa7e11253c989ba11910a9793923e62c87838858a624f5171393044483da9e232568bd2cc27a8b8b112622e649550cb4643a88c97a23ca78d518e4ec5d8a926a2b48792523e4bd61)
(br 176
(k 4 8 0x28c7116216ca688f0a597e8b883)
(br 144
(k 6 25 0x2724395127a614989371ba52ca194d24a3045249c8a313e1d4c293d30e50cab94f2a210ea58c2b0610e9497126225ea68e50d54745d93749c5691f)
(br 142
(k 7 19 0x12916256c1ec4b85447d45cae8933424a4d528649416228653c92945162508c721d2f04faa210e9d957286af897859aa2a985688d0b328c10e589965a42348f09724c24cb49535c45f8b50b545d3913b0b130e4dcb294529e494af95117e4396f17610e8791f2869f84ec43a2e2bea1845d3d12e9c8bb29e23c92a621462fcdd)
(k 8 29 0xf623c5f1422f4c104ec9c9964384b8754bc648552520b10bf304d390e5448c88d1123245a845c8752c9f08723c2c4930979825e81129791e2c4a90d516a4549a9572e2534a89290ee1965f8104658b513a1dc4490e12c3588d304312439711523954528418232c874c5272be54c21c5e97f09f5c44095116220cb19312be54c49c9c96316b57c7d23224cbd8b9a3e16c23d5b22e0b145ccb1ca5189c89d9969289c94330a2145a89512e24c4787d09d31c8b03ea7223413e1eccb11a25ca78892621620c121c9f1264646a97e93860a5223c4bc588b52f42c4a924a2d6518d22cc5d8ad)))))))))
(br 157
(br 114
(k 1 0 0x0)
(br 135
(k 8 28 0x5889b1571626083d8c14e41e529055a3e24ea693701c47b565292542b648a322b21624a8a91a41562349b1cc35c3049b1f429a568952ca9082423d93d24e464d71064dc5389116a49824d2111a2844a93d2bc48442a3a39c35c8c9591221752b48e95911a9c98345c4f4b98939392de4d96121c14e609611122f44688b95e5f84a5270d21f45f9211b42bc8f9350b34749b8a70ae304304ad91e57c2588e8c12ac738b290ea185589ca4254c1ed192be24cb595714e1ae4881ecb598514e56a522fc24c488a71922d455a3a1bc738874fc31c5987f0c91660b11064394247d770598f65ac458b12be2ac3fb2e16649c9505dd5b1666388308e13c458a112a24c5895f0fe5683d97e24e33857aae15e2b822c872d44fc21c49a3a53843a6e39c23243a2e12721c0ec3d8b31425b4a988c9624d48b83da722acaf0a995e9f81ecaf1265bc8b90622e9b81ecaf47d4d09111e60893919224d5)
(br 144
(br 115
(k 1 0 0x0)
(br 96
(k 7 25 0xad9391961f45f8b314e1fc6795f15a2ec8f85889392529624abd9572da154368f63744bd5f17e25e5a8672c64dc49c154c921c2b42d5392ac3249797d2ca55c4689c8a749c5f5630da3759512504b8de55d450ce29c209372ec59457d2f33c10e6483e86d29e56cab8f633cd51652e60dea59064d81aa4da72324c6925156614bf93d2e220d31)
(br 103
(k 7 24 0x49c27464813c4bcc711eaf9190550d21fcd51665842557b0ae24e26e97882534ad07121c12649c2b95a1c4a712720c4dc598c90a61c4378ab0f68e89b89788f31c408891061ed1126c4e4bf0670e25a8ac8a912a53492976136988dd)
(br 143
(k 7 23 0xc912a1fc2b82b9aa192339372ea296928568ea0ea5486d1122b65a84b96629c0f66a95b11250cbf89d35a2ccba95f11658c9794511a29c5898e1365dc8327e07b12e2b6639aa514928951622d48894319657c339371ba2cc5395e0ab2b432c5e5252e65d4bd93f102374bb8f60965486492526e2046707b444d7)
(br 147
(k 7 27 0xd717e32c2ca5145da3a2ee2b22a55b4e44e49515b25e5b5b106ba7e69cc985732c508b50711b45946aad661435d1127a224a19255cc2ed4d14e11d56c29d4d0e65dcab055ae61ec2182bc8f22406c4999627e2b93d17e5345390e0ea59455c3553956c2b8891812b4354a730620cc28bb1ae8c85cc1945592e5344308f2242b9252962fc5a86d14d654354a717632a379361770a921c9292e9b8dd)
(k 8 30 0x5149319218c408a91624b8b31125349889516a192444ca8810961fca289712a2845f8b114e15c8e8ad16632ca693629a9284981f17f12c4d8568c22c4ca8810c92d424d110931d4134949661262b8638c66b84d9111961626b88896631c5388e97e17e398971112a4535250cb52c3a90e17311135c445372624984d91a3745384fc6f262a58b311d324bb0324d77045151d10e2fc5fcb12fa6545cccb0bb52cab9ab1754445148d14d49452d311ba3d89b89f96321c12d592ca5848c89ba960ae90e1f51d1b41f4ad29a6aa5e4f4558af))))))
(br 168
(k 8 29 0x9e8b526a2f456a9a1eca297307b55435d6b0cb2441ec8f08f5948e8a48af3542741aa62cd39575ac5f92e2f45782ba221bc2bd4d5dc1624449729a6144188f17a29c5a90e2aaa1848848a966449e86709127a5d9490b116a554538bb296418b9a2e2fcc11ce14d16629cab8ad694d697d3565bcea8bb11e68422254cbfa32255752aa564554c11754d4645290564d53a2144a69622d49aab62a63554b1ce9c81262851d10e204638710873545e8ab11e0864d8439825645653912a9397533c244dd15b06aa3ab594526a222aa84651154c49c950d7534738cf2b253c479612ae5d53f11723a9895f)
(br 147
(br 115
(k 1 0 0x0)
(br 140
(k 8 28 0x2f4558a713f2d46a8bb0962b5811525345fa222545097112f2f24fca6ada25eb29833222c4354c884fd4d11e3e8aa95a444534830429112c44a8d2142c08a68aacc8c08b11ae9e8979112da374910b5a7a0b527e275812f22b44296d162644c6a5e8e8b5a521aa554a69653222f4558ad19123a589715241aeaa8588c935456d810e20d796ab39022ce568cb0961b7181684cbaaa58ca995729a2daad8c69aa978254c090e54c2c4b5936292d696f31620c579716542e815a25af25bcbf0b12fa12ec8a3a24539)
(br 110
(k 1 1 0x12f)
(br 185
(k 8 30 0x12e4fc524aa8b11493558128a1aa6456b0ad16d23e0cb15aad8ca588a2ace1622588f36e16225e4aa7e13f2c4b797e0cb2c4b513f4d53902ec7b5246a91726a508604d56142b45acd5224354508ad33c4bc524b14940f65888728a0a4a5ead97908733c7d1452ac418bb12f2448f9851395bc2c4d508760c2e8408f213921cbf1a12729a85da964f42fc6a8ab4a4525171352b64bcbc96527a60cbfad66089a945362224678d523e64c4797f2ca554d699f27a4a46b98330a52d71047a922fc4a8b11962b49e91f17624c8e93950c25eae8bcaaa2aa2c45d96d18254cbc96f4e4cc88eae2286c896318528aad816249a7e3048f8bb19e5a85f85da5e9483054552c5552544411e64cbf9ad3066dcb293556c605992d6514ae97130a25e284d528649420d1156413f14c7b2b24a414c971121b4c28a1149494af)
(br 68
(k 5 13 0x1252962c68886a94b10a2bc888f21225684da5e0f26b8aca7a2545f939)
(br 155
(k 6 13 0x22233c554ac965534534d5145494574a29652ee2057915b4742c53d1252445ac26ccf4a44a4a9965162644b187d2f22eea298219e35549)
(k 8 30 0x4d9820c11eca48c9a722bcb78a71ae2846586d28658865cc1272d0858b060ad1225c4bc8a11ed5b143292ac8588588d752d3f04d9624fc930b39824d49f94314e24da917745c1450d51d28630452425ca49626dc9c8a1082182369292b210c56ccb8911ecc1936978579591744fc56c0d4ad28623c50925554950aaab22c43e96d2f250c564bb93f514be91d24ac284d9110d224ca98812ee5246093915b17624c5684daf27442b44988535cb7962179564d29452de305352ca60c8b84e49b2ca60c36a5e1754d019050813d49304889794bcb889530a2ac9a9366783d837e49aee0fc318a72bc2ec6d22e1bc6786557947452cc1252174bf0a719225231a4d8bf142149634d50c28ca4793524a09629c478715e430a499251826585dd815344946091d2d65c4a6aca14526c9a8d0a725248e92f56d550c960c870535592ae354ae9715553d)))))))
(br 148
(k 6 17 0x17709b254ad824435d1116697b262aa6086597e12aab8d514b2ac52c871934745dd6f05d52f2a6444d72ce354a78c117e9f8aa9ba1aa578e7)
(br 146
(k 5 18 0x32615a244b799b07b3054b2fa5cc448932be5646a8af19e4c48e8bf)
(br 143
(k 7 25 0x8b0598c92b49711a12e658aa95b1770bd2c42e96f25c8e95909a3d8598c61771ed670b10ad2aaad95931c5386594b2b2558b994b45c25425c2b48c9ae4445a962a688891e09b2c4d50d50b132c5695e05735ca5883336354d388b16a29cb386f11e1f48ea7e0f611e9782694d2e24fc4797a2bc5591237412f0ce58897a9632c429352de3542088f18e4d83285895a2244888b16623c7b27e45c2e98225e64c5a9111661368e8c127e678e7)
(br 151
(k 8 27 0x2964c473955091262104c089fa3a55cd5a32262468dd11d33c59c598d52da2a68c89faea166aa84d97533d1109110e534a28951ce478b9829d932cc644d706259cbb89f97358cac94d1ba13f2cc63aaa16326c6394d2b25acbf95d1ae65c9fb6e2325e5ab0ad0ad4455f1a153c464b6a6255c73ab619328a8e93f1ce37464d192aa52d4905e8b51aa5644ab0223a354a294b2aa53c4d96211e988a5a2e11935cad19e28a04d9663288111e2a43a8bd0adb423d8cf052aa88527e21c8e89f8b32d426cd5155244465bd14b4c511026cd72d4ab8ad0ba4fc6797d14b5d44a8889221ae648e722e448dd6343029f98f29e5ec989491ba5b4c894b2ba5145544d8cb2a66acd09312963758d2b255cafac2025c6395714eaa832a8a2d452c510cf16a2ccbf2624d9170439366aa22524c1)
(k 7 26 0x232598dd112234538d512e8b8588b32bc24457a3a28632c8714b162888cf11e4fc6085a8d54c452d5906595e444448a917a194468ad16a374678a6ae64fc6096f2fc2049886a97e33c6088d16a564a58b123abe95b13639caf955))))))))))
(br 169
(br 114
(k 1 0 0x0)
(br 135
(k 7 21 0x13e2451d2c4948790e62fca69272b60b356caf0d52242fd3d11d26c2cc09b35c7b2c4938892861564f49114e17a3c84d8b627a5785996a2d68b84fc5994d1423d87915650c9b8ada4e29c1ecaf1365d85847b2fcad06aa3a4dcb18d729a27e3688923c45c6a8954545345f98322e608e7)
(br 168
(k 8 26 0xb484f9765249886b16a939192ea2cc4c53d2be05d26250d391275651d049d592325d49e8b51264a86d4dc32d45016841976ac9191462d44654d1e449c2ecaf2fc4c44c4b987b1913061f5192222328b8bf49c35cb312727a284be8b524a4d43555b474445450cb12eaf88ea865889296326e204b89752c25ac49cac96d2626b9111aa5fd4b1ba0519aa139194be9712c4af92227cba8558f224e398b4a8a5849e8bf30405732c3c8c129252c358608af4e44189897e11e5d86b93110a2b46a98d2721bc9488f0ea1563d8ee1822c4304ab2448e86594b25c6ea4e4f45195f26c4c450c5154d2624e4296b48a31624e4b9a4a4645a84d8b1272608bf49c4e4dd1312ccbd1ce05fa4e5ed1d09aad60dc3c8e714e56ccd9631762b4a28ab0ee5ecb08b326c5a4c12ea4f4cf0a31372c49c892a3a25449573185464b594d2c22fc564cf2be15635d4b0a35d4ab97f27a39d3f)
(br 138
(k 7 27 0x32c4dd4949c4dc285272be97897a62036a4e5249b2be5d4419612fe4fc4651f3542ecaa9312e25d49f85d95e948568aaa3ea18aa8af49426228ca498d28a554c096f3125d55f27e4d45594d2522045797115a32c9294312f30e1ec5494f1022c4b894d26a4a4928ad15632cb78af29650d674e44949391f26e19c584cb0cb4c4bd8a692528658c9c9765fcb592f45c12962c9294949ca193f025c9b4bd3922e5d4c1)
(br 87
(k 8 28 0x4b8ad06d14d2ae60ca28bd2c48c97322e53c26a3d8bd16a29d390b149425c9a95a17624cbf49c15925c5f8a73069394f08624c5692a12e3553d0ac8f632c2c53547cbf8ac8c39112725597523c1695652706e1344a9120f649c49cab28c2523d8b4a9a4d48e95726257c9b89891e25449ca327aa18a28a317e59828a4a47b0cb27d271461ae5989395a1b49e93511735449d370d193e8f97f52c6e81aa23c51ab252c1accb49c5f9572c267cba93d2be9f8e7)
(br 147
(br 142
(k 6 17 0x8884885592e494b11294bc4bc6b12f45c23c2c51129e3544d8da1624fcb49290972b44899609b22e508b1222154348730de18c949832fc564b50bf16a26ca308511e50cb88c92324a42a8d50d21cc5a93933c28cdd)
(br 95
(k 6 16 0x14d252aa94519524a5bd390b5086274a1195162c69830a32f41764e5951d49b09d25e88813e33cb289326c5d8b29964fd9505217498ac62b24a4caae22aa204284d5162214a1897a2230426cbb1963e8ad)
(br 65
(k 6 18 0xcb06b97a9288d1522845386e96a0a2648928cb2ec1948f0932b427ca318212a28c5894b45c1821eca311e1accf1ce12645c4f8cf0d639d43)
(br 208
(k 8 25 0x9b4444794327215635c538930dd60c254bd136518a69111362044689313e67c8c98329219cd388f2864e4bb0a333c284478950ea2a4d514b3241ec4a8da0772ac5a8d50ce23c4f8a11821264d87d32c32c6a9250c91962248b8dd244b8ab212e304a193f2e260ca584da621466e89cae629aa48a493128a9a8a6a9e5641dcb9a2e16a8c96215935c2c49b222244534c117345c2452905aa9a2243d95229e12a4d8c1222464494b122e5d81024793113e28c9b33d2f)
(k 8 22 0x2b4518738512d46e85099e0b54e49509114b26c9ca4a24a36815a86324244988a916a6a83589309b11152c9f0ae658575110bb4c4a18889794e44e448a6a0da464548d525c53498a2e374b1056d311761694c44296a9798b2b22c4a58ab09d14d2c4518b52d24c4cb1312724bc5487d19e6a8a68b12965a4ad28613126d250658f22044684f126354518ab1621265a8589925c48b8a728650a9208f94952ca285733e50c56ca5b062faae93e1b4358988cb352514b896b2860de5189aa9255894a72222c880ee494b38570ce524a286b272c593624a58a9a1223e8a5a2e29a398cf0bb1625146553914e33c8b9a92ca60c649294bcc1)))))
(k 8 26 0x2243d8cf29e304474d54f4654950b563429eb3a4a15f2c5630b10b135c4a8b50dd6343052528aba88e8359665ec608cb19e5184dd8d342494b4ab20c68fa4f4330925645a89524a59cbd97e0a335c92a968b86e98d1d49a865c2496625c678c110a59c3a8d54a44d89886a8cf4744c55f117684464bb14d2b4608c691d262888888ea1c959c2487b26a554ac9752c2654d79a132e366b48c10fe1d4cb0d50b515a64ccf1175d445d4d0ea3745e8c12221965ed5f15f0ea515570afa3aa4af215f4443aa961615648ea52978989612aa464d397729a53c559291ce4949b8a719e9f84c48e94f2e233ca68a732ac989526a4a49f9552e65244dd193165147397730ead8ba88b9625144653d2b228caa94b2e62ee949350b12e68e89b2b62fd6f08ea6257c678ab2224d49495b2de4fd43)))))))
(br 161
(br 115
(k 1 0 0x0)
(br 103
(k 6 28 0x1d4a916a29c6089f1ca324399491764f44f51d0d524a1a44489311a2f4b19211824dc418b51460f6358a713a5243997e2b5270ee584bd83b9161ba8b8ab)
(br 87
(k 7 33 0x23e0d54a48f87924a49cac91128a0ec2b8b113e8b9310d51ba558c926e474569c30ce2721668f91532cbd89e96156c2cd210d524c8785689f2ec2b449ccb0ad454604a318e21c32cd50dd5ec5595b18147c908f621eaa88f8cb1761ec9391e12157d3f)
(br 85
(k 7 25 0x8a9370439824544a8dd2b61dc2b8cb14e13e284304a719660cbb8bb21ec28dba7a1ba0ae9e94f154122888c122429e4a49e93729628c888cb0c956cb898b2aa438bb5345687305a9aa14e609112b22b4518cb2e635632c8a98b24d171a95252709e86d35256cc297315a2ecc5a4e5548794926a51490a7e22e8f88faea57c5ac8b95b26e30e31c8b8a71812b45d88528a4a58522232c519770c290e9384fc5dad657d730b31cc8f8dd1174c51d)
(k 8 33 0x13727258c6497103fa7260d171aa2ec658ad222534928ac848a622d4648d50c12b4c593914b4442d86b18e2fc3a88f0518ad245290c132c32c9329253445c515832e65fc2d8c719619c3a9391922d24990e4dcaa8324a49262fca78891824c44f8dd2d252c2fea59292220eccd86b60c2fca705393e5d8ad4bcb78dd8d5146444b88752722ec3b8ad56d270c2a4e8f847d3957c728648bf2b690857c27eb990e4dc5d8912aa5949e856ab6979572a247c9c9711572625cd171ba8e83268e8c145d0f)))))
(br 115
(k 1 0 0x0)
(br 139
(k 8 34 0x4099b1625dd3909f32c1562053929a4f432cc917a27a1e48c9352c428c2c4cb23474494ac208a8ca2ecc089d4e49a9290f253428a4a35a44815cb994f65c439ab30629c5d85117a184599493265dc13ec99629798513909f205691452e2b28a4b366b8518e8a9aa88358a735450815e59aee074b387511618c2586f0ee29c4389f24a28cdf851b361566488d25e354911591b429e2c5391224b89b93d4446e8b09821aa32c8a9650aa4bc348d72f26343054d0c15444f47d2da29aac83052f5242a2b4887192525251512f260c6e915112644ca9712ee65cb69192ce5cca4ac624aa2856a22938e5)
(br 87
(k 2 3 0x2425155f)
(br 136
(k 6 21 0x2f2ca8912b60ee2c64d93f1311822f426d292fe2252f09b13eb9836ab61f465d832e22fd2712f1362f4989761365698b2ea20c7291f)
(br 106
(k 7 23 0x9b9351834c4b09512424f43f95f2acba8832924e43487d5ac60c3582c45913e534928a12ca634554d695f58cc18939924d813643b2a1446487f3064dc63ad64fc568631ca24e489754bc2440d639487316938492ce544c989794626ebb8438fa55c324752e21ec9fa9e026d2f3242a87313d075554912a22fd272e21a46353715a2cc418e52729491f)
(k 8 26 0x989492ea0488ab8bb1923944482b9ae122568a251415a9b8891ba53c3d9315652706b28ca49752ac548bf2de1f56b035d4d076558c90f6234ac8cb0de1a43ea7e5842ad3923e0aca528fabe09b2622cc871ca2fc5d85d85092511617e908b522a244c127c13e234c10a218c3e8911bc244750bb1364e42fc9f16631c728f62a42fca494619611a27cb518e2ecd717f12910e2544e91918e2d465a4e24ea6894a724fc6b8e52142425141616849f1210749aab2166ca84f9522ec469ae292508c11552445f8632b426ca684e9ae2b4428a30d7524728928c117e564a497329e28c564ad18e938d092212721c632c45244e44e89123e4a4c109b2922b4851462923a86ba8a5e82ca908b116107e4f8568ea204468cd89a4a45e96b35c4388a90a0c735ca307d3044893f17e18c72abe0d7454658bf10a464bc88b0dd2d2464c1ac2244a49811154a411a6b91924a9f88a9022326486ba8a394508c15d52f)))))))))))))
(br 135
(br 107
(br 115
(k 1 0 0x0)
(br 136
(br 139
(k 7 26 0x2a60a546c5853b0ca5ecb99672be50c438ab1192c42aa7a1d44b4c2a4a153465691431c44684292503ca6e4a493925232529690be2a44495a14a21c468894542363fa460ad116624488f22c4469194ac48c4c8a5344132bb87733613c4487116621cc48c49251665a43889ea322b49c90a143494b11191d48a8529a25e89e89910a21c468a52322c4b5)
(br 145
(k 8 28 0x1634f44f5250d662cbb9750e22762c65745787f0da45454aaa294409772c43b8870ad3225e4389712ea4b49c88127646cae95b2aa8e84c87f12656d210599432360a531d3b4f44f55b13d2a4958bd0d2448234ab2a629c4d92b24a584b492d2722142c49ca7a18eb19210b12a42c51b2522c63984c95e59c31d770ab2f46242a57723aca9a215223a21c378911121fd1b2762b42b85e8e6234538932c64ac8f91524a3e82b53d242204204a99321c4589552d434527)
(br 85
(k 8 25 0x49c4ac568409a25888b13f2b24684108f24450d410795a4b68b585da825282c51521458c4f55915e4dc8f9272245645b52110a4f49386d60c504b313d0b0abea09270de5fcab96356c4845a8a92d22449f97510a584438e52aa2c45782f91a1123286d0e29d89086896223450d69082244ad84495a2949904fc8a9a22d49ea865a45988524a8e821c37a7a2c46893f46c13d242214891ca5545d8568ba9d89da521cc4f5392ca4b447d1d22a2aa9f8aca4e2b292850cb12ce1ac599210de388f623a5d458895aaa58cae83da9a49cb39654641bc4f44f57526e58cc72aa4945689e97534262cb49252b62ccbd0ee2bc4783c92d13d4642e96a15a5d8529a21c41664885d8d10f68e8e516a588b6ace0f69383c8730ee1bcbc87b05694a2a42f2c2594728b50d627a598710d12c42c52556553)
(k 8 29 0x7724c4d9621625288911e09b926528a71522645344c8a6a36584538c72c435a7a27638818e1753b1ec588589762a47295a03cada58cab92b26e23cad95a2c4b086524e5e49c87114e2a49fa420638f62ea1984510a56c9092911a474464b14f48709e8ad1322451b1164a4538a91212ecae89c98e4dc2b4850ba598a685d5948a8588c72b29282c4871214fc2e8e515229c449a214d54c24d372b64a48d88f18e162688892ce24aac9155ac1521945e9294f45691f22a2c4598a19a2af853844a324fcb5))))
(br 141
(br 137
(k 7 25 0x2cd5125a55ca1ade2345891d07b1c43386f16a1571fc8e90a5542149924220c2aca90b329c3248f07b0ae5784fc8e8856f48c9512aa1bc5281bd212a2504429190e24d4b79691525e49f89091eb289f96a242c89769d95b)
(br 139
(k 8 24 0x2ee5d8b52645f43d8494991561fc1ec7315229c488b54f4b31212eeb987725625a50cb0b0a1323884f5592e6242b692b2d64dc999532763245a9352725dd4d09111a2bc3896115324a4c92b266948494b31922d52312d14f4ec9191d2522869a9732664dc9587716a2a4a11230bd264d10a7a4254ca19591a24482c4194bb1ec3c89095e2d46483294a1dc2cc3b956176294570b32749988d04c9621e51d04f29c29c8913948c224a92b42b42cc8e8a530a928d129a22485)
(br 145
(k 6 21 0xb284a4baa9e4cca99411843a87126a5e468b0223aaa853cada42a1853a5a5444ec1a29695529a4a4c0a7a9c82f46f1a22b4b394312121c448a12a40fa5890a181162a78a0a7a29e999612ce4a4c98baa7260d25)
(k 8 28 0x6d24a2ccc9aea122564a6a722bc4492a2b2c191904a8b31521443693f29a9496516a25a52889096aeea0868a6a9e89a94d2b25882cd752722da8c9772144644ab022b2d082a44c8a715e3245a8a890a1e4ac9354f4c08a10e22824a853a422ec9c8b312114a588d11210531bc5995a15a23d2914f2429f8a99650950b0a4252a7a28412a9e8654b42b47513d3449c89093d47c25490a6a2422de9ea8604aade9e90e03fab2a793d0c247c3caaa29a4f43096214d484b295527ec18850638ae0d12c47f24260c2191f0911425d842b221e42ec3108e10a484890b11744853f03eaea554c8a728c8f69d89a8a0a4a4ec26c94aea24a9c8a696226a0f62944388f0eea69812da8c8baab62256b02ecab162529690b12425686fc9e87924255a7e27e648b503f96f2b65687126629c3986b1021f44193724a59831d3d252484c18712b256c5a8c921d1d))))
(br 86
(br 146
(k 7 22 0x6122e294958b304a97647c5388f2d60f69f8570b79625ac47a3a29a49858a4e4ac29e9483d0ae1f4428c711e528528f2a9849ac60a52ac648afa7e58c578b317c2ac504af855ab2a192945414e58cab14154c8e8c9024d6b2143387f2c42c49d0ab454548baa724a5231171435043da420be454598a192727e8f96f14e5ec3f88b15e0e65d84314a1292ac7b44c48d33)
(br 161
(k 8 25 0x9092317b2762bc5d8672664ac5387f11623c2cd532d2d38525135bc15d3713524c17526ab68b31ca1a4a69234845889a9a25bca9abe12157c9c96f162244a892b4f41cad38b52beb08474688bd14a1fc57a464ec9a9611661edbf13f24624d6b03b92313b1ec9e8d12c22748e8bb0fe2bd210ab24cb783daa60f6b58899662429bb1e14a49c9a92b2664e4b492326e8b812a2423442ba26af8bd126294254bb10a12a3d84aade11d2d4638bb5ac2544f05d941584638d12c462c1851d29a1cc3d8f25593700aa589561f45288b15e1fc3c8d13062ccbb45d15)
(k 8 26 0xba90a2329a9672b623c448b513523e4f44997d2ea5049b84e96a908a795925406956d3b22e4d49e96b4ac4ed55123126654b794f2824dcac88f22e8a847c959532464a8a0a42256b58a7ace2468b851123455290c7126664458bb1270e65b49e9512e64e49a8932ee2ec7b09d9a71ca9099912623cab13b45cab847ad65bc484639611622a431c7d3421a42c4711212bc2ad630b124d19058a769b8b085122e256a88ada42948bb961162af88b87b1564a4209231120e24aaa617f0fa9095926e1e4a98b52854d0a692a26e8a91d23299913)))
(br 85
(k 8 42 0x50c48cd10c986512a59cb295529e24d23020aa2a199925a4f44fd7d1575bc4753926e49cb18a893d54c48d611534a450c948589274e4551535b450ca996b05548c5da821422542546d0852cc48c9b0a610a389292441ed590a19668b85d9a206f48c18cb324e21850d2315914d2b49454c428b156c48d210be3028a8598952422f4a505498112a928812822a65092125a256ac85094aa68534958acaa62b28985da3a2952516a56cbb91e1621a24aa762ca4d45353d22453c5985f24e604b68a524245443842a7a44d19)
(k 8 30 0x4a8d11122c4429350254c92da474508af24c5382c48515149c544a92724fc358538de2724189395e638548a715e3984e96b2728b8638b129445d371162725d84d837af64dc998a997659831c8e86b0e64e4588a748c8705e926162474459831762847b50489a4a058a4aa98872be44c9f95b5645d4aca7620418e529492ee0f24f5171a256c4952327624a439134a40ca918a90ea56c4a863a7a2d45d88ba6e5349486d14a284aba421392b29292123c31cb69832425649491345405e9262ec8554c3a92922a3245992122621d19))))))
(br 142
(br 89
(br 115
(k 1 0 0x0)
(br 86
(k 7 22 0x11b0a485d2429d8752be0ccc72b20ea4f8bb252242276639361621389e89129213e9094345c27d3709111e47c2447f2ac26447021a42354a98209564dc508378fe18c4189111e27cac88529427c2447b2bc0c72bc5d87f1ec4587313e274bf01fd3b1ec8d9432be23d13)
(br 164
(k 5 14 0x19127a2fc2ad1311323c94891aa614eab85893e45c23cbb494ad93b)
(br 140
(k 7 29 0x21c45c51c870a619c1583b11f12c21caf16a16cb189d14e13a25a8b8c61acd51360a54ec6f08723c4ecc907b10e2c4ab15b28e29c559930de4d5132ba2ecc482c5532f61f45f84590e5cc5da4a07b0e224454a7623d391252ea26cad93d26e45c56caa95d6153308f316354ad892a2245c9f)
(k 8 26 0x2362fc1ec2b69ea8e5fc3589b2ae2ec8b821c545172de50cb9a7a4cc9f92d282444ac8752264dcafa362747d09ea362746392d2524d49f91f26e51c630329aa5588891e1594f4ab94717e4dc06e5893717e6a8ab252a9823c21cc726c5089d26e444c19530c70d521c2f0d6246458bb0c62b228e4d9372a6444ab1332a2282918a61425449a8591931c5170899429489f91715951c919110610438da4c9114f446c388592c42c4bb1ca328438bb2fd251410852222366a89d18e51c8f93711b44c5f88da4269c4459309ea36a188f2ae2422944d89113a694b78a90cba7a26cbb94322655c8892146c5d8f63e83da522ad3b048c3295917e23c4f9a5282324d51524547d0b12143a89d16a4ed39)))))
(br 138
(k 7 25 0x15a2ea8894932215e508ab0ab4845548704d9a2b188f16a0a521ca986b136638368568990fa26c2b5391266387110a5d45a95314291847cad0ad31d592522aa3453305da8653c4597b2ea5a49095f1294e49695b24645c4388f2c62529f9332de47c559d229e2b45a9aa0399562ec578bf0ce1bc9495a39d13)
(br 145
(k 8 24 0x15a284a98505552e227a9d8872fc2b54909da7a554b895134eb783596a0ad50ca49392742049b07d2aa39d1b05a87b2b42f92716221c5796b27246caa864936558614a49922a215258891302156a095551c26d9913d17e2c42194e1925797d0c92726a843a3639d250579aa2645a89d15647c90a223a413a46c3092d2ba5455504e9629284524217e329130d20992c48895e0bf2747d02bd552c48104c8f69a85589a93a568751221ccd10b51d252855846a7a10a4d4908a727246c5d52515e0b223446d85292214548a74f4ad07d24c15a50c9e95e62c348a70762144e8429161ccb897e24a4382b47d17e0fa909af29262c1ed1f26c2445589b0ab1e42946307d174379492720f29283e97e0771ec8734453ca0939292344439553a4c7)
(br 95
(k 6 20 0x18e18e0ad24e9d9aa2142bd1315522c5d8464d54a451c7311a2a44ec9398b4447b0da2a61cc9f06aa8e54c2b9a70935bc1ed851a20fa4f86d13a4dd4311126c8b925)
(br 82
(k 7 23 0x143121564ad0ce23c948851aab68888399271529089b15e9e89eaaa22e358578e721c26c4396b11e8c8568d4a22ab82b4bb2c41368c85923664cb50ac8653545694218e2c5490a715a13647c569492369e89f16239c8b8a149439c3e9191432b492a260bba226391b15a54c538af93e45c738ab0c71ac899a20a7049444488ab2ee4cc5885694208e2b5371992044dc651365d96313a4fc4386722e23ce9)
(k 8 31 0x3542869e8d113a5bc949490de47cac95507d2c499953126568569562725951910a1aa439131210d52c4a108526c4f48994315a19c4386493e8d84f55511e888354c71432b42ee5695e2145d9d23947382ac4795a01d9332b4a191b10656c4ecab0d627a4798e1c42b4c915b5ac3f8a10ab1dc7b0ab2ec07b2bcc596323e56cab276ab8488589569b862cc7242a389d95f0ee2aa57c4e9871928da2611e44c4653b222264595390c750c2ad1b07d1562841ec8f3a4284a390a156af90e18e3a4478559920ee5d84b28ea988d83b84f48f3442f9212c61c48c95d2ac23ce90d22744684c90e27615e7486b23222c5598e1622ec8310a354648da0d118e3246a9222bc3e94e15644cb508c88723ca18478fa2762845aa360be5692639d3f))))))
(br 69
(br 79
(k 1 0 0x0)
(br 156
(k 5 19 0x39c7496727a2c44488f252244ac9371aa45c498ab2864fc8a87b)
(br 138
(k 7 33 0x28e598d150c2aca1a825542ad3f14156c8c86aa5a14a8f93317e4aca69110b32f656cdd8ad2569482ac1fcd52944a82cca52b4c09632fe534888e917e9183d8821212461c52517e5fca68e92d61dc469111a22a82fc872c448cb592b0e62f848ca71a450cbb0a11ce408a39230e6444a6aee0ea4647d091a524d88f18e4dc49917)
(br 146
(k 6 24 0x18151c3b93f0870ee91b1604496619d8b29c2ae4cc5296f62d29141162dd894af64ac2156b123156244c109123c73a261ce688a397e31c27e2c5131825d8738bf1623045993624c8b94d)
(br 154
(k 6 23 0x2cc30490929232438e744c1134b4948b5132438b118e24c8c8890f6d599b25623c488246398b158490917126214a195a113304bb0aca524848c95d1124fc568bb122b58ac936136a6957)
(br 137
(k 7 19 0x598ab2461a4539412d62c451c0af90e9d8732cc2ccab18215656a524ac2ccbf95511e29c2ba9d9192ac99a5a252919aa053a7a23c5592d2564fc609aa1a4b596d0ad295211411aa3043552d1624cc42a860b321cbf96b1122325a8598de55c4787d1a22fca914726c15c242609565d8e7)
(k 8 31 0x609111d211a9488f09b3253b2561368c9171262ac6a87b28615527a13d3551923e52415615c15c732b43191710e39c4186f0b329ce489313615a478568fa26e509194846889698208314e609551662642c8470e64644d8e71021bc3c9760e610e48cc14a4087354a11125547291f2924644696a15a2cc378a7136204aa8d113a29ab79622324281647287d2b43991712618e428bb1061bc438569665d42c5190c7344968394ad0f2aa83e9360f24843f8599622ec2989d0bb95a3285594e24c8b88713620d5d16a0f60f25689b0fa3448904f23d1113308247c418571265245d88913239c378d12a42ec438a70de23ce94eca5)))))))
(br 137
(br 115
(k 1 0 0x0)
(br 145
(k 8 24 0xa49410a14d448868a7a29c5f889057a7e53cb18a50ce5f4b79ab0cd8f69483d9295acbd894a7a27e58d410a74ad250a51934952d2fe3160bd60452a4a29e5996f16727e4899b19556c255610ab2bc2ad3527a1a414e60a5a24abd93b17ea18c08558a1305210a50d12ac8116f1f45d44d4318a527e192254408854f5610a14b42cd7f0775ac0f69492b26a4b5150ad5f4295852ca142bc89ead212a4f541129244448304649569283d9211a4294c089155415e3d8fa6a83d96707e5849388714e2d428e928b510e2ada70a65fc6f)
(br 85
(br 163
(k 8 24 0x504aa9272da544b493b162a19992fa5bc2593d08255c0de908b32944891911526c2de608b306093658951135584614b18aba4e1ccb6a820f62c460941244304bb0a92a25053f0b311921c454bb1414fc8f8a0aae22ab58d113210e588c916f3058b4941366089296615a5289911a9481929e9150ee1b43f89d16a9094112726a8c84f4b30fe29c3b8990f222a3996f24e55d250c95ac1591cc2594f2cd2908a93f252265250a5284c10952c42d45995a182489aa22a4fc23cd51422c44fcbb0b13449489b11a5a4af)
(k 8 29 0x302a09922f41dcbb14a1ec35455d412ccad8508991768a92913f1762d4599152921765289b2140a153cb784d1621645ac65494a88a79220ac9414d56b2ea5a4a889132e2ed612b61694953f256112ab91f08f9492852909b25290848a5a09b504a527a60871046ad6504b28af16249c5d957344504304a70ee56c4d52111a2c46a87b27e2cc26cb5a2a26a9395a2ae0b7915282ac8550b221421c8912223cc11761c4a8ac24f44a8aba5a2cc5693f23e49d770449aa574a496f162544489692528c8a78ab8ab89f95729e282c299529c4d8a532e5ad250875dcaa99357c8c8afab60875052d0772ae958b5ace2b629c4799123e5bcac92b2ae1dcb3a524f51b027a6a8fe01c1b8b112a14cb58c92b61bc47aee55c178af98f0de14c6496b11e23469c8d90e244aa89b162538554a72645e8bb0a515c4b494982252a485088714e688538732aaa18478c12924fc8c95d26a2cc378a72865684495e47d3b))
(br 86
(k 6 29 0xaf1122444188537e4cc8f93502ccd52bc4191f2665bca49192a23444a88517a2c4488338fe295470ae2ec6151b27e2744d86f2ee23c15cc1)
(k 8 30 0x24a14f16a609290e52ccb493662c6055b1021cc0f60f62fd2956c928b535417eb589d27e4f4938d122a15e92b0609d24a3da86136136928960ce2cc8f9bf03395523e6a8891a246427a8e214bb89d07f11c4785712126c2bc47a361290b358448941292544688bd13a2c47b08f29c5789b2d64849f8909191124fc4d9556044a533039a42bf8398c095f2c26dc999662e22249498f17a74cc588f2be5656f2422bd1b21c1aa3389e8b50fa5fcbb9290a3ac2598bd21c5f8d12925486a85725a344a48c150c484252509664cc8f92b25a15c5a93f12256458aba1825d823c871bd3b0a50872ccad93f18210ea392722a17e9286f0d64ac630b315e26c28427e3d8b5162304ac9aa624bf95f0609aab5859a4250c2cd2d09d09b1ed251595742247321c35853a3624a93821d3b1bc285152562ed35)))))
(br 147
(br 82
(k 8 27 0x23c3798e9089b97a382948a1aaa09b2524dc4789f2ca55ca3a42a48a6a7a12a8c8136908e61e45389089912639c5388f2ac4f12228431cd12b44288c90e2ce9686b08515a58810a539730fa2444189b1625d89313e58c4e855ad612628e3d8630de1ac5893d31c4388f0a096b254439471765e8aca6639d250738bb2561e441a4a26c11e559a20f2568a113e28e48d6f1214dc4dd2914d4ec53445d252669e83294f54c1f4569622ce10e9ea5a6089b96a06b4941049593d2464ec328a1a5a24a3045922a4841e911125464a684a85e2fe5ac4b31c1ce6389315e3e83d92b1825889f08913d194919432b25a8558aaab223c40892a425744a94212a2ba9091523239c5895a6a827cbb121252538299821943e8949062a44a8255292bc4485d8af2b416aa9a2222a5885a93a13e2ec44a7a13668814c9f4dc26c8f0d5494e9)
(br 87
(k 8 25 0x73851cada725fd2322e35e2929ca76272b5890a322b648456a8615a9b89d84f52125248c9b92d1cead8a712a0f6258918d627648d4316a6a8449431624a44a919142558568d515b50c358acaa639d5703554316229c4a935136a684499714e27ca39372724c98b1ce6ad251532525d8928bf2322045592d2c63444c88724223c1ec1ecbf10e62c58921156a192926e17c6453b16a2b66aa222d6464928e722e5fc4f53b2862ed330992221815345892516a1945588f0b24d44891135453559092a9a9084aa4617650845d253445354927a3681cc4488712635416cc7534d39ab3164a4e90444ad162a988f09f4942643d87d0ca5f453883112176478933162c4469d2484438c71ce2229184a4ad15950d5b1251ac4945f9aa0992c53707b17624a4848f2b62d4918d52ad15)
(br 72
(k 7 23 0x1590d54f4c10ab03d93e24c8f89b18e51c1b431d430e251cb192b13255ab22ce4a860a7a9286a952182bb8a1ab62aa4f52904f5353049497612a39c4c89313d56cad06389b2a64ec5d86b2ca1c4bbab28884e53d15b2765acd148c26c26d2b28627c9189ca7a20cbb93b12a56cb10639624f492a320f648ce9)
(br 77
(k 7 25 0x27627616a4793d26a564b3a72272aa96f15553cb196b26e252ab89e8c14b44ecaba564cc2b29c94d162a98a6a3214229ab38890fa4285083c95a5fc479191234851511503047b29a5587318e1ac428670c123d532661562548915921c51cbf2424f5250c10b14543d8609122d4494bf07b15327d1908921c4545a97728e909234442668a89693b1022ce5da9a51c9c85a90e11e5694f11a2c43d89493a25291860a7a29a9284e912748e7)
(k 8 27 0x7b1550bf26650c7b1126a89da2e25a5e811ea3a86928e714d276888d111148c254689d20f61aa2244e9232fca108f2b68a817e9285f94248c2b8f614c748d13042140da6a97e2c49288f22a48ca70c12d45342752318269c3986711e1ec738d617e6ac8a89f30656d3706a8e9142a691516b2244ed5b2522464e82d94e3242d4bd22e39c930d506d53431cc69672aa2c49c93d12536ea38e70d145c96a860aa2ce6a8908e74958b0a12321ec5889514e428478a198231c5aa220b13052314310a4ec73a925590e54c958bb)))))
(br 157
(br 154
(k 8 27 0x29a0c71ecc914e908bd162234a99371262ac23d6922e0875dd2913948c4dc9ca5a0f65d95e1512ae29caa93712123d1b11b47cae847d212365a44685712629c9b95a2fc47d592561771ed2914f48c2428da5a2ec7393627a27239c9516248847caf1062ccae9291222d4588990de29c5f8ab24624c4394f25a5553f09e9811a2284c1a322fc589512922729490a0bf1125fcb594d26c8d9750aa554565390d2174c19211762c44898214f2aa24c5a8ab11a2421cca111921c3c8b111f17c9e84392a17f6052313d5a44f48c9532722554d26e2b24dd2d2bc2aa2ccaf13231c2889d0f2204a88b10560f4278b51b44a4912de214448c13540c746c30a579632f213c4f4730da274d516a2c4ab8bb11a9092d2aa4e46896f3265a44888529230543)
(br 82
(br 144
(k 8 29 0x4a9aa2248f9590738872cc4d9521aa53854a2210e5783d8e71f4354a108d11746c09e599aa4ac27a47c5096135519604a488d9d20653542d47387f10629cab88f0421bc2b92b13a1a56129a26c4496d2922344dce95742bc4f48f07f46c559410ab4dcad0d514346c93027a599aa4a88f22226c1ecc2a3e6840d55b27e62c1563c8890fa46c3388f1111412cc5589b16d46c9f9651ec3795a13a46cad92d2c65451906653d09e9120f4088e6c085125a2a48c9652ee5754d0412eaa498e0b32548c8a12222343c89315e1425a87d2922748f9620af15212c5395b1562643789d31c739652ee6bc9f9292ae1f4508e90b146cd118207f236509190cda862c42b8590fa5688da2226c3792913f3a42ac608e90a650c59a6e39cbb)
(br 136
(k 7 29 0x2aa8d9432a65bcae8d11326bc555293161aaac8c11764ac8f8539191e44f46384f306064d294d31620c8b91b2564dc579a932238239559182464228931a22ccad0b313d21c9b88fa3224ca68bb13d45c2b55d2c42cc45cd115e2d44486a90e2aa8cac22364a446d552864fcae91e13d46ca38bb26e48cae9290f62b4689d21552860c74f4d51321f4a09a113a344b790e304c589eab22ed2d)
(k 8 33 0x26e599770b21f4d525647cb5943063823d1932629cb0891354ac89921cbf92b136166a19af25247d3d08d92b4a4575430fa2aa0f62649e969584c095d2a2061354298af2a225239aea26c408a0a86244b30ab2364a48f155534584258af11b04b15626c610de6387f1222a4b5a324a81528c9af23e26444a7a4280ca6395b27e534b32ee64c8f9370c645c4d84290615c3797f14e2bcb592b1265886a8f212a2ba1ca3083c8e66396b10a534509432b41aa398ad2522a47388526eab85347392a2c4bb11b16268853853a524dce905091f3542ece913222421d590d52cca196a26e45c8f87908546456896b4e15abf896aae6444f421d295d4b58d117550cbd1195241a209e969492ee31c2c9412864ac9191f15a55c74ade2ec5a88529a2c4c1)))
(br 87
(br 93
(k 4 13 0x1662fc5893f1ec478479563a44a8472b629c15c5f)
(br 84
(k 7 22 0x25424c12a599425b4d511b4f4919390fa27a4c8890ae5241223d81a4ac895354b2a4229c9b9552b455490a220f68b86395612a688bd04452d232aa97e07d1022ac9b84512223453893106aa94d12a484b10891595349f9492421f4e9)
(br 156
(k 6 21 0x5e9171652da45cb08634849682b91e2ac2fd550d512a4384d9622daac88c9a20ad4854315515525a6aa222429480ba3d98e5b45389516a8f8468a7a7e1ece90bbaaa918b68d115a3a46395d2aa54d49)
(k 8 37 0x949213549e93322e23e4f52323659411ead9d2344a489096a0d52b446ca11573a4c9a9a1294f48f8952ca2d4a793314252474aaa2b29682d4605654848b9932a64cca492d23e4493703255d11a1fc5f89917a24cad2ae544a689b0bd18e3286d0ea2ba6892d14e45c4389196a2843e937112594a487a1123a42553f1a245d190ad08f13d2da5752110217e8c88915725456d7f12964c4889b292161354a994126e554c9a9a15aa1844a221125e86aa5a3096600aa9e9aa5fc888590d217ca08a710626c4e88d0ba908452b45e9652aa2d406aabab097716a9085726e54cb287d11a554a094215a5f89310e2ac2344f5112244446d14d52456cd111b27a2b4605110655a5190890872cc4692a15a2c25a45095d2a23448d9652aac08354bbb028897f12929ac9888a3e286a4a461aa534a19110694645087d28217e689214b431c18e909692a2284889572ee26d5b0a217c5355d3a473))))
(k 8 28 0x4392903ea7aaa88f2da51cb595717e27a6895b0b5304304a111b14e2846093d0f28f9490c13a43a54d0b30a1535371294ac5885a91b08921c1471ec4e87f0ae53449a7246c588b50de5685a94e15a15d5711b284254d11813a41f4749824dc72a420ab4e4508752d655c3794d26e2244f48711e0d25a8a68f22aa498a70c71b44f468ad22665e83d96211e748bf46424621d3d2c24e45f85d53d2da5749c92b30a688aaa6e05555439a3217e448604574791629e96a2323a82d456ac290848ca696a748e54447393612639c5f9291562448b87b1825d93f))))
(br 149
(k 1 0 0x0)
(br 71
(k 1 0 0x0)
(br 167
(br 96
(k 1 0 0x0)
(br 66
(k 1 0 0x0)
(br 87
(br 116
(k 6 22 0x129282244b5833093464354410960f65585125a5c42248117654427ca111924a588a511b2d4294a706726c2ad17)
(k 8 28 0x918930d12ee2c450a2e162aa89092d24a48cc71251174f48712324209f2cc528510f62fc469574a44b46892945c45d150d14d44f48ba9211a5083d8d11532fc4a5232aa03f1acab08e1171ec9191514a5088d9662be4d85082cd172ec6888927c57cc749499117193126076194498ce4fca087946c4d84308e55c3b894a664dcc1891ab60e68a8a711b2d424cbf0772ec6395a18e0f656c8d95a484ab88746450c9192134e5ac588952c624a284639561061dc9b8a708e5d8c9ab62f6998a190e15a4cc918bb2fd47025450859a4a8d93513550d170b5a9a31d472c6236998a9ab64fc2422fc3995b0fa3d94714e4b44a99348c29c2a4a526e48c4f9391922fc930a10bf2b55d01049521cad9192a655c9b9351621b49f923050ab25742c95527a0b47722e4e45a95610e64cbf9a7286494b5a2a6a8e7))
(k 1 0 0x0))))
(k 1 0 0x0))))))))))
(br 136
(br 137
(k 1 0 0x0)
(br 151
(k 1 0 0x0)
(br 107
(br 94
(k 1 0 0x0)
(br 89
(k 1 0 0x0)
(br 93
(k 1 0 0x0)
(br 101
(k 7 28 0x8a91a2245284c96a1622bc49a8a4dc5052122e1272648a8e64a44f8528b52ac514af95b28245c9e9292464dc959750c21cc638991564085a8ea7484c4579d25cc9586128222c638b124e1c4590931f41592d4559d29682c5252e61ccad92b2da584988892824f4aa87124449c4493116a4dc9592925a13cae87312e2ac4f88722e48cba98327a4fd1927246c518ad)
(br 99
(k 7 24 0x1270ddaba95855a364649e95129a1229693109714e4b4b288b2642a4559021563d89895e25648d2512d51423a454a29521ec429267485791b15653449c7b14e24e46c989461148a93d0f2235591450a0a6e50c389272765589b2364944093d15e9083444ca4646c8707b2561fc3788715625c45492897256918a713b20c9893924228a8d842a7a29a8c9372c48f8a5)
(k 8 37 0x490ca26ca386d0ae29c4187f2be2369f94d0de45c909390f2454578970588a28b146c46842a7a2823994311b27a8c8aca5a236919d22a68b87484794a9b82149f2b4b5025aa293d0c24fce932a449150449452aa5049e85f29a1dc4f8b12d49c92128647c3cab22bc4688512e4749396d14a4ec3687b2ac1234f4ae88f2aa4648d88d94a2149f9152864e48e96a1f48713724c27a8d95526e5b48e8970f612416a74956112398749592aa27c8e8a54b43e94d2724c8136749192c42887912e164538991565f44587311e1c4448af4c44ad2503f9d24fc9587b0fa26c4588f12625c558732a24849c915112264548af20448929))))))
(br 142
(k 7 28 0x46c494cb04ba6e5d868ab61a29e854a421764784888f24a50cab13b29c24e5d8e62ee48c9b0d14c4968a1a2a24a32d2b06593f3065bcae9572c654c3991b2769392b09323c5193d14e03a568ab31c27a26cbb196578528b99371525a4ad9150ca294aa8a346c4393128648c4ed251062749599e7488a8a514e2a4588d12e64aca39552724f4558c72468f849d3b2464ac589652624dca393d2a24fc9ca322d45f8b3)
(br 147
(br 95
(k 1 0 0x0)
(br 116
(br 87
(k 7 21 0x23ccb98e2245489f13a46426c32c6d534468970cb29a27c499191362aa4ea622ec23c988bb1f44552928a09d1122354728627c9894530624c5394a22a24cad05148925a574aa91527e23c464cb13c1628c8da27c4d96a2622251b0a984fb0a6594327661cd488114e1f45488d15a2c49487714d4651f)
(k 8 37 0x4642e87112e2045f2c44fc539513124a44092325a5344b95d29646c6d22a1e4428730539622048a9524ac4488c8a728e4fcb50b523c21ca30b12ec3a8ad0a70ad1a4cf04e98e2ec568499123d824c5898e2d541177162cd83d8689623e865aa62aa32c5a91a0b1274568d127c14529a478872d4cc8a724a1ec6897d15a2045345a9762828d8a0a4625c58ccf0b3996224958cf282234518a72369892926c2624649289115250c3d93e2a63984d854d47464b50499622eccb1192e69489892523e378a99322e63e85aa56185514890bb4dc2ec971252a24fca391f2624649b8792964ac3988125246c2c49b1321a4a98971121ec6515323c514cf0992b4a5))
(k 1 0 0x0)))
(k 8 36 0x24213b2d44294a5645494d0c25bc5cd5d0f614a5889719e2ac638b4976276a189e95e09194a33ca6a7a4dc95a967484dc579d223cc59691a25f44694128654c59aca1d23884ec919d23e85d91b27662c95a7e12350d1513b0e947c6a8790ca45495ada0e913d2ba2a4a51822c4598ad4848a8af2a2504388196748cf28e8fa86344ac8831764ad631371a215c5987b2822bc438bd1521d46a95328626c468710e94ec3e91f256aa8528af2569282b6959232ba52cb491512e27c678ab18e4fca19372c674a5a13d19e7493f0ca1c444963166564a195d23e494a09552564891708f8a528a274ab94b27e74855a564ec9e9370ca48c2251b0af29c14a5891518e688968fa1365d8cf1662fc608b517a988478588b529c4e8571525b43d88725a152918ab15a4a46787712e32c63859d312bc295372ca5049294d28e4ac2d51f1ca5748b96327e8c939))))))
(br 94
(br 146
(k 1 0 0x0)
(br 61
(k 1 0 0x0)
(br 160
(k 1 0 0x0)
(br 137
(k 6 20 0x2b426d1b0a22744789110248c46d311822ac4bd650c1236236bb89d22e4a4b693510a4c49f9271a21a456aa21065186091b2c41b42b51b19e2745192322e2ac589332aa8c949)
(br 139
(k 6 21 0xa90b39624c82ac4aa2a4f9ba20c25468a524ac5d93b17e2cc6b91906ba521a457894a96464565950b15142d92b1762729d83c9822cc3e95a2324888c94a544978a3)
(br 140
(k 7 27 0xa926cb791f0ba1e49a87f16a6ba3633c5589f28e48ca98a5b1610a418b11465245784552d23e55ca895b296634938912ba4f4b693b09122a62c518af062204588ae9062ec68aca1ca4bd470988d15954d12a1222c53532a5553911b1150564d458a7222aca812afa272ae9292da22a9389aa7a53c1e4af13952452868a9a5543e9512b495933)
(br 143
(k 6 21 0x1622bc9e92918227298857aee35c5988dab633c2bc9104557d3261d4b398f12257c97a964f8bea8e22a9185884f946558948ad28e27c25891182564a52765849589b)
(br 149
(k 1 0 0x0)
(br 145
(k 7 26 0x2fa4c8fa28c525454e452571139604408a4899082b099529a53c3052914a2aaa88591224c426cd7374454a48b11a24bcaa92d2a224498a6a17e254a292f1a253c588b32f25446b935262428255292922fc589370c16545287d1224bca895a25e9e93b)
(k 8 30 0x46c0b12b61d56746ca688da960ee5689b9a26553927a2aaa89632da14f46c448d115a4f4a8a8a55c2549114a09954ccd8b13062144996b2be6b89ca8e0a794650d7d0ea3444c84915a55ca69672a24f53313115e55ca28c128651ca889114a3449eab22ea2653b11b11b4c4608bb1562c4488d715a4f4a89472769f811b2b6a7a724fc47881296654296dba62534dd1592b41d4d13025b45293d1222aaa888aa8a0b6a18a8a7657c5da5e2864cca5a9209f2aa6e8490be2b43a96d26e524b89572a25344c5392764f4a7a4e13327e1154e51b0be1625589b26e6e9490a3a2a9389127a5449d9554d428c9388127e2868d88da6210e60898a6e3229e88a88daaa544938b33024c45a5432be5d45da5e17146c46cd714a5b4a894f15a4cd890a54ec59d4912254d29))))))))))
(br 89
(k 1 0 0x0)
(br 95
(br 146
(k 1 0 0x0)
(br 106
(k 1 0 0x0)
(br 101
(k 1 0 0x0)
(br 144
(k 1 0 0x0)
(br 80
(k 1 0 0x0)
(br 137
(k 6 24 0x455551432644547d08e164588a1ae2252a08a1abe2742a48725612f26458a624fc93897a5a2b65ec6f0c14ec91857a2e33ca4919)
(br 149
(k 1 0 0x0)
(br 139
(k 7 24 0x1f44c8a585f10ea193d1334dca8919087584a683b07b59c27d3118716c24c3e9312f654c4c89892918215c6922a286438609022664b44c93a4dc22c5b28ac589484ca3ab58296608f629c4989d49c2f6a19932fe55c4292d23216cc587d23a3988c9271829d8428d611d2644992d2764649895e2ec978a3)
(k 8 33 0x1834bcbd8e52922bc1ecc18cf10624c278c728a67cb78e50c11ac4bd4b1462bcc08bb50c50d6b27a55ca882f8c116251ca989893211d28c608af2924f49885b1622ec7d09f5841c4988c127a16cb194926c28e8a99e1829b81162fa86304a88bb2a651cb392f0fa5689c8d227443a660c12729993734e2bcb597527a0e62bc5ed3711d4c4a88bb50cab96713a54d291152663449e95711d50c4e8af28a2ecada5a0d5ab64742597113a29c51a8613eab8cf15e22a4d9391855ac498bb49c9f89c8338c726e64cca9450f228a94a8657472826d392bc64d632d651c9994b1430bbaf65844e9954e42653707b2b4b495d2822bccf993296045a2a9c9610ea64cba98b5145152926651cb5a922b6a793f1154bc525511394f42a28e9630e62749b8af2722a25196928252c609712529388e8994b44b53148ca693b09191532a4ec639274e4359291021369789c96223a3982c8d22bc9f95526621d19)))))))))
(br 61
(br 101
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 93
(k 1 1 0x113)
(br 103
(k 6 33 0x2b20a329a56a2a26c3c86b27a20c3e88725a5442b51d1022244e891054a3652c948791155349e8e52aa47499a324c46a8c131c7488f2424949f92f13e2848b913)
(br 96
(k 7 32 0x7f2b610c9986d25251c358552726e89d050927374a986b2ac1a26eaaa23c3489b09a92f4544689b2b44d439ca1a2a5dcad88a8e651c9195307345c28d2d26208d454a98971ac4da3e3a40e2568872c422a518731aa2744789b15a45c7d0ab2449f82ad2906ea2a5042b529102519311362448b8e92b227d1b1294ec4180a31d473942aa89b13525255d471292b46a8b12625249f92710689889a422949e925)
(k 8 36 0x8a88a8d10991ae5144552f2ae4fc3e93b2924f4938e2244a88190b65692d13a22a8c8872622bc358b88279390951d44b491056302369564548e8830ab2b47395313326439d2f2b28d82a48a8a52b28d89113a4c43e8d724e4988c8f248422e2aa47c989794e45555711d4642854311b1a455c4c8fa35c5284da261369788ca7631cd10c618e438810322324e9212c40ab4e4978e526235c5282291512247c9b1162c4c715a0641797913a22a4b8a113e45c8990a0ab15e12d47c9d27a4bc6888a95a25a454a512f21c2945692f2362444e8d14744e42094923a4bc5789b10656c998a9464738274dd24c5898e48450917226518e91aa4940e225224e8c8792b45487d25e2bc4393b12639c2148a9326044549989927a48c7291f584295510dd2045898e232989211d2354928a122ea688f))))))
(br 137
(k 8 35 0xa38ab1321a44792711a45c9d91d1ce14726c738b122e2743a8d715a2344093f24e33c3592b1169786e90a14620c508630de234678850d64ec3989d35265cc28772562244da6226223a504d713126ca582f95264cb38664af9ba4b49889528252cc28cf2ce4d551276262978a092f0d23a8ad24e4acaca36524b51153442d52112f2e24eca392322e39cbe8d11168c8972521ba234ab93b1a2544948890235290825449d9230ae4fcab2b41566ea5a2b25889493622a28c5594b27e2b4a891f1624ec9195751c9394927a28e9088aa6245c528cf1064acc10738ab1ae5548e96a578a724a354648bb)
(br 138
(br 82
(k 1 0 0x0)
(br 101
(k 1 0 0x0)
(br 146
(k 1 0 0x0)
(br 149
(k 1 0 0x0)
(br 93
(k 1 0 0x0)
(br 99
(k 7 30 0x1ac6784e4d492325e33c33ac2344aca36236558688b20594e4a093726620cb088d5c43a95228e939551414740ea4c95e0738ab6fc459492861cc1561792a69541136064578990738c24cc464711360e25585923eb08979a21f42d9372b4167374a910646c9c86b90a19cbe85f1162bc8126208d1124a4b887714b2b43f95b37428c568992ac2c9310ad26c419825347492111e354538b1)
(br 103
(k 5 22 0x4394b0a32ac9088d2a6264398d5182534b50dd16c3746925e1ac4b89f0aa29c3e89b)
(br 86
(k 7 26 0x8d03ca2e4f89796a25426d270794a47483a89b1ce45cad94613e8d8a70a1a822849307547414614646cad927286608be2144d8591392548e87914215c3995612a5545087925e50c3488f09526cd109b2bc0d2224ae85126a5a9430e61548e92729225c749292642d43a85111226a48c8b9270ca15c378730f25592914e25c4689315e6b8d529a16c9087d)
(k 8 38 0x56c4c4909432649995f116979172e226e4bca593f2461643a8830dd47c2251723252440a720459ba142978530ee484938439364f8a192713651809b2344f94b374a322e2053909b13e5884f9392865843e8b220cc109f13639c3992722e4dcd708b0dd1624d9494744dc8f9172865794d1d211a0e726220c3b8b10fe23c609534e4938d715e25e8e92326a1d44088ea82162ca8b8a32234b529a2a64749a93728648ca68751525058314b45c949751d25644fa360b0929076608a5a8616cb89550e6204a112a2aa8d8931521369c91d0ca25e3687511e35c5794d3444bc4d8e727245c588d723a48ca68e912a2a45792e26620c4a94310a164478a10ea39c8b89315e4746b8d629c23c2d49f0aa06ea724486eaea29645d6108748c10e3a92711e4c4d114146c538a59364843c8b13041ba5a8a32bc5651d0504a324629ca38b3a721ac3c8b12425848c8570da2bc9b92722e524b535ca994d1d2558d5)))))))))
(br 146
(k 1 0 0x0)
(br 93
(k 1 0 0x0)
(br 101
(k 1 0 0x0)
(br 100
(k 1 0 0x0)
(br 144
(k 1 0 0x0)
(br 140
(k 7 33 0x13135ca312a1a4a88590338a546c5a8612a42ad2d0fa0824080b230a360cc3c8952ba5443692d23c2ad1d11b49c2ac8e8e21564bc8e87d58c2365490616aa38528a30ca4d4b192211b2d4488a533c2d4558912624e823d392bc0e25593e45c10e9896229c688a10c711b2ac8b87513e24c5792f13618e6b812a388aa2c24982d2922bcb504996a478a0953474a89551421f4ad2564cc748d5)
(br 142
(k 8 32 0x15a31c8d86b09c9431524b4358853757510e33c272568af1432c4bd82b4688cf152294579ba558264489312ae1149b8b1374bc8a29a2554a18ee1323587d4f40e62b442875262284dd12e9788d8e20504bc952639732aa47ca18244c72b45e4af0c7524979ba15e9889d1421c4ad94629c478136284a30e209e95b2664e4d728e49c23943544c099111b2049919e093504ad09b56410e4d93e0b25781363894113e58c528a194121cc0a7a28cc88590ea204508ad23c45c2f29e9ae51c938b11365582b5430da164408a12aa5048b0ad2869b8cb93d1568f81cc97b32114458a125a2de9a89c946989ba524b51aa3a49593b)
(k 8 29 0x4c4478911824f4518ab25e5041465a8ab0d64c44b89335cb19471655642d4cf1394dc4f9ba13111b4f4c194b28e27cb19ba2acac93729e56cb894149ca4829a4c44f9ba50ca49591162bca311b27a564b9a7222e2d52f2c256c4da3e35474a5a344538ad0418c105735c5789f374304a11394fc3042bd430b626c275550b2284ad0c116731ca7a4e15e999530a91369784a8d70b21ac4d88da9e29e2365189f31616c9d95b12e26c2c955126244ad142918d51d223698860a6e2d6a488b11e15a27c408ab0d64bc418d110a2a49e89508da8228a9c851982274a685715e1163492d11b4bcc71ca3542bc6091b2949f8911368f8a74a4958b1)))))))))))))))))),
(br 132
(br 100
(br 134
(br 141
(br 39
(k 7 22 0x1a962194c48508ea5a4c89710575844d5171355644d52f09fad22ed1d050a9a678369354f441cc08cf3425c4b091929ab28a5a421421c43aa6229617667a8a2621765892a0950e65bcab93716e1d44c8354ec4dd2f09154c244ab0ad132678679762bcb313d1664ecb3897aae28ab095f09615c274352a655421c589564c4a6826d2f15454ccf145484c1)
(k 8 23 0x142264568912ea11d1949b945122aa82d86116e15ea98348ca14c22ca19530af16cc1a2e15e27c3d01e8b3132254419191acab059a2e5955b15f27e8f89f86316e15c4309105990e9d8fe27654d2f52c2aa568ce1311e454ca58a165c4ed212b24bc2b450921604268a992f23c1e4b28651420d6a5aaa18760c2746921c2842bb321561a4910b52de19c409650ea264a987f1362745684b12f15c498ab1422449508f2aa60443a3a3985b82b8f219e908c10b71741f4b1045162488950aaa0e4f88b89f1625797619e45c0ca608cf16a9e93f25e14b5555313d46426eaba9a2ae45d3113d50d27))
(br 153
(k 8 30 0x11f04b27a938992d25842c4b535a48433d8908357ca18588b51654652f02aa9a4f88fb0a16a2fe4bcbe89f2c22bc50a0eba85a92f2dc24ea68ea12754c978af16e614af8978ea948535274c42d467858aca6844b9210aa8e8e511d2962ec6793b514302305271551c42c9832be2da8c8af93b7044884fae25d4a1a6a18221cad86a44b85516e9787d1226242844b0d2b499f08b35c9493106ba5ebe86bace0971164f5691ae4f897a323529b84fae2142304b89312fc54d3b0bb2c45144f95e26a535270b112a1d45a86d0d254c8393d15753497a9617e1949aa3a39517)
(br 157
(k 8 24 0xa5aa68f89314d16314b54c9489e90e2fc4a5575552714b176c182dd1f2cc41d731ca2e660d171575d43952f14d25e24c3988f2de2ec9f96b2ae5d4b297351455c83abe1622ba328e52525151d0aaad655c5098528a564b291d2b65c4b79293065d4af9731669a9311573064bc5997523a24c72a4224e24e9491d2e64d49096f16e4bc5993150c1275354b2ba5bcb18a6ab2252ba8aca7a1a49892123a27aa28e50b89629aa6e14b2d4978750b15d4aa91d1314f425493aca2eab089385548449c650b522e5948b16312e8f8c194b242242b092f4fc4c43a9212ca55caf1574d519)
(k 8 30 0xc115f2bc9f96513f1ca2d44aa3e1ca3d8aeaaa5bc2d4b28912e61d47291d15355527129136254b98732c650c4396524257c5894505a4a68d0b6e948c15d4b191f17f484b288fa8a4fc72a5e28a9e9310b725e5950712f252bb87295549c0ea3f92907f15e5151f28657cab0979664a44a4b891f25c56d070b335c54d1917349c6085995351472a2ea58ab8cd86916257c45cb736e4a4b287f0f626c5789f1564dc3b97311735caa9312fea596316b49c678930a692949d5323a4fd35))))
(br 140
(br 141
(k 8 24 0x2eca113623c4389f15e2c4998195651761d4ba98524c2843285990a1668389aa6225ea68311351642144d1532825d45daaa10a2284e8aa1740ca554a11d425032a5e1c4275852d426a26a97876568b28afb565fc2eccf14d2745fcad48424c4589b15e1242c49a8e21749f94d13b35a9883899e2b42d5214f41a415a3992f27e27c598bb24c9509f0558875dc1f99109a5890719e2e25685a8821743a85909ea7633c6513f29a1629d92b4843129a94d24e54c9e85a9352b44d5550eaa081fc6d2760fe5992ab7841c55d3b26e9e8438b311e4d49f95708654cb110710e184568bb15e1cc999372b64fd5f08317c4dd210711422743a96e166274cf09526a54c9f19c594aa97525e57cad87512a4dd0b0d724222c4388115e2cc32a32a96674214b719e242859911354bc2c443aea121285850b11344853d1712441945d04bc592744bca11d451)
(br 133
(k 6 28 0x244348510c2204d087f29e276bb93f1265fcb586513627c4e8a116e2b45787293f15e2b5210af2c44843d8b73421d43989fb265fcbb0692fc4fc9aa5e08523c979630d75fcaa8ab15e54d3109713f2bcab96317e24d5b)
(br 149
(k 6 13 0x2d4aa91f09f2dc5684e94225e6b8aa97e27e588588bf2ac54c979360aaab637c3956125c478bb1ae398588b2a7654c5952f0ea394585550854d531)
(br 153
(k 7 25 0x25e58c72995204ba83715e2dc968839762968b8a08e523c5b53f097acaa8931584254a598916e2c44f89d5546253d23a4d42d455473282184288cf04a8d25c43a94b1c4938498aa0d25d8d71221ec1cc6b94229609e4b96e27c4d89794b27465c9e95e13145cb154c2848b86d25a2bc9e9c50852c4b782ab6227aba8751cabe8978aa93a4f4ad0a9a2e23ca795f27e58c589571415ac938baa3a39537)
(k 8 27 0x4ba2e5c44f8950b533d3713a654bf839956394aa8b9a5a1629885c5731669a87b0ab4fc5356309b966394b1a5e5944fcb193557c4bc55a8249c4b447c9792e23e9f85a95e41c45d5112d49cb28e512d5545946527a2aa615310ab24ea08a693f3029aaa62ee23eb092f15a5945bc651174f445cab2aa0935bd271770ca5c4a89352aa594489410e657cab92f2eab1833d4d12a50493971141474989354dc204204979315fc5689b8ca33cca92741c5d4aa99330a254ab8672f609325d172de47c52d3f12f49c5dcb10752bc9aaa69d8284bf1621623292f15524c5995312233c9e8aa95a1d57d)))))
(br 152
(br 56
(k 7 18 0x52c478ab0e62a6838b092250c95895a16594978e50aba569a8a99355146145155d27a5344cc8b13355c9a8ab1ca49d171852e22c452cafa6a2ae4a83995724c1cc3f95610a438aba4e4dc5349a99e0994f49107916223c4f8cf1ae3052b12b45c53d0b13d16a4dcb29452fa97a3610a27e4a93724e46c9983d90e1342ec5513d5f42fc4a88707f0e6558a9a762dd4b0ba2962547525e39529)
(br 73
(k 7 25 0x1222847d16249c5d9410ea4b4ae8310825849a8e516a5544782b82b96a0825989f0d20ae5889d2541ae4c86b90a2444b81a10a558ce8b230a4a49a84f49526a8d96d1ca5c4ae836a861ecbe94112e22e4292d133484254484851761d4a28592e23ea9a132108264b71612cc109271612844f8ab0412d422cb111b0ea1f54102092a3942a85f06a0c45a87d16449)
(k 8 28 0x6143690a26c2785108508b144b70912cc1fc9912e49c9481148592f25249ca290a3988f0b71241ecbb03a554578410ea39411e2acb50f629a1cc3787f08b264b324e26c4cc9718d0f65d89d04797625c5989d0bb5849f10a13b2ac8d87511626c5d92209f2ec5597e14d0552149f13622c4bc5990e0ce6b95527e0da9d86f0f623c559621762cc9791b12117e58caaac28592a28a122b8858a426081b4598bb12e29a838bf33a2ca4f92a2c2248e528a5542888504230459020a4212a53d4b2a228a95895ada0824382ad2b2c42869582f4bc4ac20a4e2422559511b122504c388328a3044b82f24e45c9486b15e21cb4937082534b39214d44ad550630571763993322e42c5783e83ea862297e12a4ec9488da2e4bd0709996308342c8509a554a98871622443a936394a1)))
(br 86
(br 182
(k 8 37 0x9a8a591f14b45c4fc9ba6612a3d89fa560e655a425dc1051d042abe8589aad254c14b2551f13549c2ac8597526650d2123aa089989526a49c958df12e2152907d29aaa85145a84b9360ca578490d74fd212ba41c164c132a2c24d460b0a049ac290943121504690790aa0e8b3161264189550844bc8faf214118b4d4d28825d43e88512a182a99552f2c084d45049aa422c9532521e5711a5079644d496154410aa29631be49cb48af29a1cc5595321650c188a28f2604c89710d2264d28751610af48493a965644853d1210d42158502f90a5f85d04da8a2a8c1079074ca95518419ea29770f650450d1d1434a493832aaa2bac295312f18249c9fa562ba4c90b12b1743e81d1432662749a91715f42c1649a99e1749b8ab24e90824e978b24ac2ac8ba9618c858ea5089792723a4848392b11d57c8591715637cb1)
(br 160
(k 6 20 0x13d47c978411455745f8b10f242c16222cb30f625c8592a4a48e9270414842ad350fa1270ea47c1a9420fe5885f8b21f48d9752e24d4615590d24f43c94d12a2d555)
(k 8 27 0x4a814a4247c64441236114534612526044a47b14d18527645c4ac97afe46cb9a8a042a429792b26e21cb515d5dc25d0b14d5f4ca890aea22e9e9530b30824a8a293d1ec2ba0ee4fd3719e4ccbeb0a1649086125e94ac21614dc49c9530a10423e9e88a0d4d89a1322605791372361053515d29a4fc9d953216485710329664843c95f1561ecb114d27a2844dc67839a2e0843d95f14d18c5897d2e60fe8593f2a6a29271214a42664289b0824843295f4d43e98230a15d30a4f51f12f46c94a8a1e4589530622d4a885992a5c49391d26ab488d88d9624f41c5332ba0e64f46f84f2be25c6794f60421cb4aa21262c991177514b08ae8592e28f8938c14a44a4a6832a6a27c4c87d2844d48d8cf28a4a52b09da5260c9f95f12733c4f93316e5f89484e8f61cc6f8970b23c82289497e3082fd45162858115350fa164128710aa2d49e8612a28eaaa27a0b31629e8352544e8411821f42c8949425e507)))
(br 160
(k 8 27 0x50842aba594a69d50ab0ea515993821422148598d23a4acac8296142159106a0c42844508f942368c292b2fc514410f22c4939712422de53ca193f02ea9d95b29a9e9852cd1b1294ac4f56d13d2ae4fc55a3e1425f8c8a4242c9392a1669a8e50810ca05984fa0e21d752ce2565f91f1243b92729a22c5592a049284558b310e2c46d27a1e42c4adb220fa1d4a68c2084488e55544ec9094d12e2c2408592d410a509432b259c5f92d2ea4a49383530a5545142287d1d4284912e24d4408b116a484c1)
(br 80
(k 8 26 0x12b12710e255552d222e49d3712b4bcb18939615dc45cb31515e49f83d9174ec5656511750c53cb28aaa964dc8b85d2f24ac97a363221171949dac22fc729352a6a288d89517e8584bc12a9b9451045f81d2564fc4d87b2ca5556115542ca187d06a4d493a5a0a2a2eb0842a5260c3da9a21626c1ec4a90b15315d254aaa9611e97820a5a1b5611615e4958e547c1262ccd68b71ec9989f29a6241cd5315345c53c3fa5e52cbc8e52ca838369272565888b9452364ec5b50b1451944e92f14b59461c5ba563569b897897a3e4ac5d92d33c72a420972fc4e9532364b4ba94510e1f51d)
(br 162
(k 4 10 0x2048d92912e4fd8533230432921)
(br 142
(k 4 9 0x911ca20490845162594a1955)
(br 74
(br 131
(k 5 11 0x1371bd3d25a166998cea561d4af8949172964b45d8bf3164ad3b13d49c4ad6d)
(k 8 33 0x598e20e558454c715171c427c97b320e25d849a7e2a2958ab13625e9387b4f42769391b5c461495b6215649c3e89310e4ec9f94310b1b424e47cb387512627499aaa3d88b1764bc1c5174b411b6144993317627cec8e253cce81c47f12e2ed610b08e24c81a8220f64d855abe4f48b92f0bb5a44e8575615349fa5268412e2cc5da525ccb09bd16a574368b987d2b28b92f2165e4af9656445a4ae86d2521ec4104cc5a51b16a49c2ec95a2e4088b0da23645d514f4afb021174f425a4b8933224bc8b86d16638836a3607313612e559d91c42c95d0ba5a49793f29a948413421889f8a59661ec5953b4842c24cc9592915649c2088b9761023d88b07b6453d216b68a788d99104291732a8d9662a69f8ab2be9e92b24226cb109e92e4ec4e8b121624e5593f2fc27c3482a2585330da104b310657c584bb1169e89b13a16658858a7e42c91))
(k 5 18 0x2ca1171b4a695113649c479ad2425889925e4a40e8e525a0caaa881))))))))))
(br 140
(br 85
(br 133
(k 7 23 0x282b785130a2c29697736e2144b4a30a32bcc09930b098e9891529e4d41ca4a8b14dc1464854d12e9f84d4af45c0ad0c2ba89d1624547298e24254ca093f2d264c1d8511264b85691f1421548e89f17217ca48b145c17c9a87316325aba8b122a25abe8a1242504a30a327e64caf55c29431cb12fe35c22a5888314424c950ea1225186bb0a22aaa89f46c31c5789f2fc4dc9a97b2c62d4e9)
(br 141
(k 8 23 0x1755546b828da10d724ea09421c45d421cd724e4dc811222be14667a56282c88308b94f45052105bac635c1cd2b2e21550b221c792e2a6815c4189d3260789e2a6c196509e8e62e8b32be484504b293d4ec554af92a37c3fade12a19e9095a27a4acb28831414844889a9462dc938c71be4982bc59aee4dc24457a7610e638d72c428422457885242419550d710e14a229460e60831021fc4c52726ea68cf0834ed4b2566449085d0a321c9d0478ea21c28cd72761fcb90a52442453d0871ae454578b9115244b114454c9f)
(br 149
(k 7 20 0xbb93b25a64cadac6282a989f12d2625544e94131c5052722e262588a0a7e2ea2c51d11714631c9f97e14f5845b96f17725ccb9272fe60cb19370fe5549fa962ea08f55c9726260d351312967488e9172626f8518c724e4fd15)
(k 8 37 0x58d152a2094528952de60cc697d2aaa0849c2aa8f8939065a425d830ee64ca896f2ae2dcb9aa6a587498318e5cc7b53447d492be5d452d3d0bca966149e9493065d46b95f5dc52d2107f0d747c579212be2cc6f8c72c450565049cba96f2ae2dc9e9932eea992112257d4b2ca9686f95a53c1be6b9272be9b88fab62fc498aa8b112a18e418aa8a896b2ae25452cb158cb98cf2b6645270915bc58d37093ade568a094b4c420ca69262c69092d1412fc535654ec0ad54c6b8af1422f29da9615e204b88a527625c3aa5a15e4884b4a311454cb98d72fe5ac96a4e2c44f46b9be1d298a2e39452c9b8ad26228c9385c8fe5042748b8851624f45693715e1d8bf1be4f82b459a2e28c499830fe23caa94118e58ca993f0914ed35049c9715e9d92d17e31cae8df27e28d1d))))
(br 103
(br 90
(k 8 29 0x90a5a6b9852e24dc9d8670a325e30e4e93527a294a793b0ce55c5697f12e23d17059916838a58b356c45c5d88717e504a9ade2a64dccd8bb4fc11725a6b8bb142a988724223c5fa4e24e4985fb521722b439b1a39447c296a9a4e434c49412deaa85fa3a2c2294554a325e0ba104ba9264c428c8f16126a22c9f96f26e1e4908a9a824bcd70931312fca59729582ec6b89f8b2840aa66b851a8257c1fcbb0254ed850b2a588911e1769085d92614a9e851a5624e9784e8a12b4484528509264aca9ade8d8a985ac37a2e1d4d71262b45c8519271262852f117294438485171a44bd3b0692fc5446ba7a394584c4aaa0a11125bc9b8a56144b87325e2369089310e4ec9385095a2fd410871ab25c39a3a2ae1caa093b4c533)
(br 86
(k 7 17 0x11f14a4847291528235caa8b31332423389a92146c2823984ba2e52c4e9462aa1648d8e523e434b0852a422cd9b0b092e5c49097909d35c8d8b324c5e44e91b1065bc9d8bca422e48fa5609d5548697e10e1764989709d2365187904524446ca514119c54cc4ade28290852a2e2fca1)
(k 8 29 0x510b70650b346cb085186b0842ec8f0bb3a4868ea1892dc748a3274a10e60a2b885b872052c9b03f20e519170e249c2b85f13e3a4bb0d621c750f65dc449650da1cc8108e93a5f869036a82544dc8872ea1444e8e924427c438aa39425e1425d9490da3948aa6e0e9244830e90e94dc7910e0f22854d06529a0a250a4229a448a30731225547291d1d2598594aa94225690a360355049088730a4f426961166242418b28a091723a4ec96a6e534aa9421420684391e0a2748a3122ba81ac4cca12a61065995512f3a49e8652ec5188f17122481081274a506707f1363a8b30ca1424883f90e14c52c730671374ccb98b311e528198368e64b82ec7514249c8e88726625cb08911ae194930631662ec3585d94a3789796114a5541c93a23a1c53d1152fcb914b1211724b87f11620c9e83997e49c329151463945d)))
(br 91
(br 90
(k 8 26 0x14d041a1a4fc36887116124448868e90d612c8b8871cc71137174168af126024a084bd0d27e9083985909b2241283327a22c9790d0d61241685d15a8d84d8f202d4843a91e0de1a4909510e218c498bb236124c490d09b1e49f8090ba19a4bc728ea2089887112e0e6b893a2c25284ec9895122e109b92824fc26d4b13325c2eca50ce282358012c4a9a908c48ad2bc13cb490e0e64cc529152420c41d82246d2bc5d89d08a7484b89d2fc7294213a23612e3a84b93a2b42f8870854f426c4b1ca38821c7115a3c81b4710c4a08af14a1c815c9b10e0b426c8f14a24c578e9077274b1)
(br 114
(k 1 0 0x0)
(br 178
(k 7 18 0x15309b11e2622952112650813c8e8e625c45912142438910854344745fca127454c4e8bb0ba13a999d210e3a5550e94f410a2eca12c41168692b2fc46c22c284bb2c45f8e94542442944385d26a0d48e92e46c5797212e2e4c7)
(br 138
(k 7 24 0xe2b89913021849892f0b61bc489610ba1d4a08588338f2568410a52248585692e0c72c4cd06112e124534ad0e2244989612e420ce912f21a42cbf11b2c641caa92b0399761264b87925a1ae998ae96615a43a5e2c253ce907910a23c5c9622fca1)
(br 82
(k 7 27 0x509762cc5786b0a1256418e64fc99850a5a27c48887185484614a692d23c1225344d242e689b90b28226ea6b3a083262da99d34a4bc3698513e24250a361428e81a8a128224447887092aa8ba8214f44f446d2f242568459730f623c1d96226630a4791715355c2a63995e0ec28449176484589d21212b4968bb0de5e4a89312aa112084248670c2288b110e4744888f2c21a4268b30da6384893a13e13ea58b115a2ccb9)
(k 8 29 0x10d052c751e452c8d88510e2c69991d25619c23c2569790d1cc228b931a4749715e508c4ad20f21c845cad5c5751311666543b89348447421cd727410ea6aaa14227c6b92121624c978892ea1bc5c91d1ac1c45c99a08f284489d212e9e84e8a12fc5d45d8a12c435c908509211cc1cce910e1a49e8bf1222ea588af19a31c8309111b2a65086b8bb23a27c9f85d8c66344390b17222c63850926978e927a33419cad05ca5e334a592e063214b117f2a65549e94f17224266a662965f8b985c56f24d170498511625093d2ba2ec6682ec731262b4b8850a7e428693020a12ed311d22456907312e45c7488b19a2e45896621a15a42815ca12c44887518e3a4669062362444386711222c39852d1b2e4b88bfa424f4418e909117620cb111b31c2e44199a1551e44b93a2665f8ae9210f22c46688317e3a50b11416d54cbf8c72aa45c9d94f2ba988bf2d635642cb8aae296c48b915a5d4998e94ad35))))))
(br 88
(br 95
(k 6 15 0x13c932aa1074bd4b08b1ec4dc97a56126c9820eb193113e49a4e2c685841c3f262998254b94542e4858691442665ca2e0fe22e458931be31c9888321c5d4af)
(br 90
(k 6 15 0x7490b2943388732211e4dca6a2a29a2f851a5e23a86907063025284438e924c4348e9314ec20c938af2964dc2e8c29ae45c2751d14d2941c4870a522a7487e0858d70ee1bc49aa61fc83093474958a994622d77)
(br 80
(k 8 21 0x8b8a68d594d45c3284a18c49d3f0d70a50948691b1beaf85293e22e24e9594126646c8593f56c28c4ac5155c71452a6e1ae2bc8b91d13e1fc6d0328418a335c250c61fcb309fabe11e858c1a9645c4dd2108514abe82e8a321611ecaaa622e86aba04a24c99a0e4ec5d4228cd08f13e5291726e1028e92b0cd0632e47107f194294ad11b17628cba8ad24e4fcd70a53a46f822c5191708a9a8951743f0458954fc45ca30a549c655331d22bc0fd1b1be4386b84386b8fe4288b15a05a668568a31ae27d5522e083254af11b10e4749585ca7645c42caf4d424c46c429022e43294a37d7708db06504ba90723e49ca596504aa3623c5ca5e4ac15aa6aa62a6aa8a5a9210e98860c636ac42d5d06d65413e3688543515)
(k 8 20 0x13742c4dc458af2664ad1710b22e9d842b220d212a4091b1262443287e15a091254a55d45ac938772a645c268a212a27631cad21c4349f13f2162e866846c933062b45189f2cc959750bb1ec4d8e21661c43689b19d15e4e85f10e114638aa99a2953107f2761bcbb95f14622c6691729623a5784ecad21c2b4c713e83823d0b1533344a97d1168a8c488b14d2bc3087f18e276988851534545990b3a40851ae4547124c5788b01f8aa434409360f64f832866a6a4e89114d1554fc83845a2a20e998a3086568328870a30cc8a84392607e668a9b220da4d53b19c0ca9aa2e10b26c4384e9ae13a3d842a2a9889e93513617c4e88f10e13a518a215a0d49b91b29411417c852660fc23d3b1353344d15503525627ca52661c45348b98926619d3511f22a5690d09f1b44888a8cd35c4c45d14d22a478488ad27414a554ad1ae174652e479))))
(br 73
(br 95
(k 7 19 0x49c9989ba3a454729351775c4aa94d12b58c58450893a6e2044bc9f96f24e5d82793f24e418caa561ed3b18e13f2564ccb51121c42ec951552b48a89d1ca5c8a795529a58421d6362420e49c4395723a20c9e9374ec4cd3118ea082ec72a2e534a31272662e44d93e0872e43b85d98e07e5185da2e12e9ba161723944194d17621451)
(br 90
(k 8 21 0x2d226e4395504d8e61d48f08f2362b58b146262a98830310825d89d041a42868988bb2e41bc528a32a65548683988f2244e8ad1720882085694612cb485d91e5c472898972b08398bb0923a42943c91e2745185db722b412cb90595c55111b2a64ec1bd072d611e8b8e915a2628689d037a825c84f45995727e42c568e926622d414dc4c41f88e8e62ec5285920eaf8a993b2625348bac212a29a7488327a4ac105651ca5544e90d15a2825c91d5446705912b1045352123a394aa8ad1dc1cc3285f2c22744284e9411a41f8871273a4568329722623a8fe191484970951ca4ac5c88b92e20eaa890a161b44488f0b91765990204346c084ba91d0929d89ba1625e3a8668ba0c68b8e518128245c9d9314ac0845052b21a5548b897902534ba8830d616d4ac5d06f254908e55840928e90e17628c5048724226cad04a86d14a9b89d3a4a1)
(br 93
(k 7 21 0x754c438972104478d71660f22c84aa420e23490d0388f2329610610f2164831223a4428978952b4408334478511221d5410ca20e5343a93327e61d2f09119a4b8a307535c25d2709545c26e52895484144710a31362548104f2364ec1362786609e9090b0e2568399273a4a1)
(k 8 28 0x4549a89d2429b859a363a43945119a0c24a88d87310e5a4c286b115334ca84eaca49c4a89794a3a4728a98e9282aa82791b19a1042e86b1d210942045284529360612542c8911d215a90ae20973344e93e093a365091713a294a317115362441d5f16b45c2853b0a32444a8514342948f0a120420c7298e1e428c4ac7127a194188e506129a4a9510895843949105d4790d4a513513f20e49c46d37266a091d0a342c4b87287523a439950cd4ec8b849c4fa82a687128445ca095a12222a0ea9794225cb28518ca2949e8ad1ca1088e9552a64ec8d92b3625d41e8550b325e3a8911752949e8e51441e4729025c84549a941216569370d63a46689ba424c42085993a37c4584e8a22769589f11e46c2149511d31c4d8a31021e469))))
(br 82
(br 116
(k 6 21 0x54c4f48e96329a5544391e4ec8a94f13349c428790de4ac9793704ba6e574bb0af1161d49088716f23ca792b25e2449b86f1cc1332bc832746243c8870520e4a884927a6e42c9710d2274b5)
(br 133
(k 7 25 0x12d04a92e578c75d41e5212361bc5554d04cc90aea504951465d8068909764184a9662429881d4a697209a5d8a212e1083089733428c66b3a10639489059a42328ba8bb33a1342e4a30ca334b50cd1060f25d8870de4281d89dac229a9095a0872b44a9220a225c568b522e4ac72a5e2aa2365d88ba5e3948e88d90a242334b52c626e5686695726ea989091e2c25548e89f2e4a1)
(k 8 24 0x2bc124569424842188f13a2044b854caf03991f1723d95a20e5da760ae0fc4ec752c62749b8650de0912b48722a9985c8ad0ce4cca309b887504b30671428e824e3d9334ec90859a3e4ac8e8914b4214a68a212e26628c3986312d1dc25cc72ec8f82490e23c22cb30a49428e8329220ae568e50ad4ad2f09389693e4543295e3948e8910de4ac46cad176418908a101d112134b883922a4c43290e3949596a10219a5092f0975fc3c92110e27c7291d09689152d8527a1764a84891223ab9849cbb4ac2045788728c166508972e40a6842d08e65c44f4912425683591d2562846512b23c13e248af0492cc4dd9d11e0d44293d1ca25a4f51d02119427cb915a998a688527517)))
(k 8 30 0x2e48d85b0de594aa98522a15aa097d15e23c3685c89389719c8b8e925e3a8309661d25bc4aac210d1724b96515ea8810a620f29082cc952742cc748a30bb92e5c9020b920e3c8b884292e4f4c291f1c4b483a9661a490931102274578760b32541d44a89d2e4cd0a593745c999691be49c9e88520e184989412564546690613a484104b9045242408714b40da254b9244334988691d2484408710b25d84cd7515e5348d9550b3176594aaa9607a9a8598af12a36863045d351d4210955041225d9d223623d1516111e46c8693148408a4a99a18945c150af1374b44591717421c8d90a24e2cc428599762bc48443a6615e748ce21a5684386b15d2e42ccbb0632144c521075204748cd0ad174578765085c95110e1ec6f87f3721bc5d92d0816849886d0722cc1049d117254184690793344886715422c18cb913128c4185c89d3341146b15a2964ac4cd5f22e508afaaa0a34bc959712ee5bc93933454bf)))))))
(br 95
(br 153
(br 103
(k 7 22 0x4349495728ab58a2a0e12b20e9488526e5349e96116ac4883a2a26e9084fab2256c192d0c593e5fc8693126e395172762424ac27693aaa454c793f1cab28584ad0da5c4399631272e4a48e516a45421d832764b49e921112a089489f262434a693b282af843494abe2929693d2969784355f12b5549d94527a5051d)
(k 8 26 0x13d28655cb492d21a5849594926253457c9daca2caa597f2c6554a084dd2b29a48458c2ec9b31c2648127615a8b85d95e15e438455434750b02bcbb45c9b92b2828381a4554bb4eca093749c4742b50d14f484a689ea823048391525a282b094b0f652428d7f4bc2b45d842a7622c9089da9617642d5f12721a41852cbb1424f49897f45c5348ba6e22e9596224e216438ce39462c959592d25344a94126e4542e2af96326e2650b21a28cbf8b888b9724844090d0ee4f4bf95f2862843c90e256a784ad1541c57c9b92d2822ec5097f12a53d29043ac64352f1361494bc9a97149c284a290d47442c21d15554146859290a63393e22e2c44f51d2161b44753f20e23ab18b1a5a55442d2b14121645d3110d22e4ac8ea2a034a524b91721a26c4e85527c13a858ce394b7))
(br 161
(k 8 27 0x22a42c4e95710225e2eca78373265445088b2ce55c33a7e31c2ec8aa4e22a5a44090b1272b51711d2bc4bc4c88521a514b588b21619c6388322e24e568af1ec4bc15eb08f6a58434265374746f88b0b25a43d94b2822540be49937182568730ce43857cbb0bb31c2f8670ad27e4385da76176458638f6282418df2ae3164ed270af9269584c50b2bc4dc6fa2e0631ec8b895ae22bcaf96f2c6a596212653ca095f16a22c4e96114228a8a88aa6e52c9e9692d65341ec49a4e55c49cc10c14a486aaa06392724d8b1424ac4c5291162144486913a584a290d102304b395715f45c4186728c728594caa4e22c3589bb060792d21dc3885b0d64c4348811265d94f0be27445a2e1822b8b8aae296af9552de2de858858ce21c9f0c7155256938398df28a52c2b9352be5691723a4549f88b9152ae50498a6e10e2bc6391710a8589f2ac2b44f8931834fc508ab27642cb7)
(br 133
(k 7 27 0x4ec9b89b29e18c4eca68bb12a2043594f06e11c3787f16229e3b8b093219c5588726e18d3f30612616e9b8ab2c241814d4c49928c3687b1822244e96f0b2474438ab16219c5698e0c725a51a5e2c22ea2aabb8264c728d2b15a534299151622ac4f8870c620c18e588ce27e8e85c96eb18285371152b63044e8ab16e4dd2b11553c908890b1977182484639765685690645c8eae61624c4af)
(br 149
(br 81
(k 6 18 0x9095a5240e294aaa3e8aa99a13e45ca58631022aea797225ac980be49942b085087619e57ca581f3869880fa67a3a57d6324e20e3949b16325a398b0894aaa58c4d92725a4c88b8a12ac5043292d2aa264c7)
(k 8 28 0x2aa0da4a8ad2ee6bcce87b0aa9823988527a224458cd0d225c5d84193208304f264cf1f41cc4707313b19a264832521a5310832d44548e87312e4a43d89928427641962132204a292d1122d4b08951722ac5095726249d1707319e1ed2f08ea6e16d5e5212224a4285af0c76745b4a488e27e2e54111d4b45d4445794f4558515410c726aafa62176444989c126a1dc4dd2735e674c38c764c514c193f0c769c3694f1325ec559371374444ed5f2625bcb089da52aa8bca2a2f23124e8792425045551133a172b08444b920426d290b922425c7b0b92ac428949320fa9e85088e0fa504b18630b21ec9795a2522749088b112204a08d22522753133c1769693724e8b9262ae19e5bcab89758c58c8322e2c69385d8b613a339291564f80cf25c8aaaa45c9795f22241cc185c8a2a3a4a53f1364994126e20c1cd4b13f0ce1bce387b0ee6cc9b89f13226c33d4b10615c508c62acb7))
(br 157
(k 8 33 0x730b11fc2bac65bcd78970b215a6788397613cab847507112304a69612825ecb795719e25c98911252c181cca0a5e444948cf09e67cbd99313631c6f09b1ec2c639956156198b18aa886b2a2e44a85d10a938c728226e888ab13d5ec4dd6f0c98c741cac95b19e5dcd396b4fca7855527524604589494d42e57503d95aa68889414bc20eab8979634fc2ecc71565ec4a96f26a13d5f17b58455c4448392f49c9aa522924f4b0a422c698849cb92624f413c98aaa4bd2d24c4dcb9a2e25e58c5891704e8e64bc35a4ea58af031d1d24c3d97b2961321553025c5c5316bb9672f2524558579994742bcb10b5ae63d8c9b5e2e65bd7f17753459ca6a829388eaea27a9680e231d075551117345c4fcb194b25a504948ab18e5bc9a94d60c58c8bac212652c8b9634c4830508cf12e938950f6338e5)
(k 7 32 0x5ac83819e56d2727e25d632ee1dc3992912925a4458309921c0d84fa9e55ca4a5e15c4a57112920c08b21a2044388918cac96929e5dca88974bc8892924e9b893b261274bc9092927a435730b193e25e838de18325c439072ce55cc99710e6af89b93f24e444b896210d41cb70b4841d8325258486ae22849f1321cc979730ae0b2348af10e2dc58a2e0cf2b47b16b25215cc596f2c24b4a290d22a66c3998f3063069baaa22e2bc2b94113e558e5))))))
(br 90
(br 155
(br 88
(k 7 23 0x8b8a108b24c5583b88f0ce45c9506d21c2543495e11720c8a9ae12621c9f9214741b4838a11942ac2181ab0a1363691d1154ac6310727e5357312b20e10d3d13b16e10a4988b22e4bc2bd1d04320e5da1a0a15544390721a4f4db9a908656421d9108735cb192b23a11535d1713157d3311d2aa0ee4745da1a4c46ba8606b1b4318bb11653ca187727a41c95845926288aa91b24e23c329152422149894a0af22e869820da294e9)
(br 103
(k 8 22 0x11724e1fca088b12e17645cb91415bc505331311a4b889e933312438a09ae4544bd2112f282ab93f09a93d13d4445715345c3484592735c35cb1a3e1062ec228b32b4908b187316b35d2f0a52aa99a963942ae9e9212a64bc9691722a5651d050ab24bc2989791516449d4b11e4cc1ae99a7a23a2c252a4212e24c690a1172aa8a48a4a424f4569069584c56314a21cd988911117615d93085132284ad0bb4cc214a0ae255c5045daaa23a11e5d9571ac4f5270ad45422456a960792e52b0a12666b85dc8723a23a9095716f5042146ba5e4cc8a96629a5045bd792e2614868b88ad564998368b321a3053d5cd1b)
(br 91
(k 7 19 0xa11151769784bc54c572854b0795c447c2a65da5e9891d11b0f2564ad12f22c2845bc4b21c2b44585689e4bd111550712b47707708eaa62bc28898ad2448592aa46ccd0a511b4fd211110e24ac9f8a50a22ec839552a24d490a7a2624cc8d84b286514d49ab157634a88771155544c48712f474ac93d2428689f834a22484e9)
(br 85
(k 7 24 0x15e8f96d1264d4a193f2ae4b474aa664cb7951242624bb9410a187515c1ccad93f29a2955914b35c908b595e282c48e523a4f52705292e52cbd85b11e10c31883182296398608fe2d69f8e94ac4ec4ec9393d504478af0866244f51d1ae1d42da361821c4ad893102444909312a68b82549722e1443c893286224568a51824fca493110a0e212e568a51825455912b3a50b02b91754d15)
(br 87
(k 6 23 0x10b35c988ad21a4c835caa8632655312e0ea8a9670d752c9d9270574f43385547321c228832421212649e9491724ec9395747446c8b90d242454938c12222e5890aaa16a08e5)
(br 76
(k 8 25 0x54c748254ad1353a47290d117484608d21773a4a691512a4c49e9550a11d24849e92646ccd0409424847294a1260a989e2b976bd88b91e1764d83f09312a26c4486f19a3048391524247c8d8fe12714b5ec3a45d2c24c41795f2b24557711b45c9f9330963948710d0cd4ec5c4712224851d0988a5aee46d1712e5ec4d8aa8e614c1f91d35c49c0dd172565541ac871ca4c4770772625bc8a94b16622c5d93b0c12a6b08c622e4747494b3124d4b88c12ae4849887723e4fc998554cd12a12a1e4988e652c9e8a51d247c6b93f54d2d08e911102254839870b346cbb12e4ac5648f11d256ab8ab91b35c46c7709318c3a52d07317641c608970852cd170d721c2954311714d5a435d1f2221dd4b056a6a26a9892d45472a5e14d4c43b91f1594ac6444092b4b4ba83893110225d1125e2242ecac9535248e89f9d20ee254ad1ca3050b)
(br 52
(k 7 25 0x5d87324e5683791242c2883987f10e7489b13a45412a9e9670fe22ca094d2c27046694b3323949a84d0b23a55512143459c52a621d210e568ea12124c4453d09232228890a1a52c9889525c254449171ca4746b8bb20460871)
(k 8 25 0x6686722a5c4a69411068d8888b923e54d3b2aa52446c4494942c5553308f11621ce913d2aa3a425d5352c10eaaa621d246c98a7e10e938e50cd0ea1e4284651d25d83783197642c729551dc08e5ac15c4ec97102bb866aa60ae4a95b2422424451d49caf8a9a6607355c5689542c4ccb314d45449d3113b24e8389591d2628b89593b4bc2d69993b22c504aa8732b24f49088e8a13342b48510b1e422e478674ac2163391110a4acbb9060fe93a3622e0ce1948b86f0f249cb91d2434989210532622888a8e622e17840a7a4ac4849b088a2a3b85995a12b4bc8b9332de46d0702845d2e4970cd0f23a49388312f1dc4294a5d82245ca16454b391110a4c4b090d15a41c959272c660c9093d4fc93))))))))
(br 165
(br 114
(k 1 0 0x0)
(br 103
(k 8 24 0x23e444a0850a4e45c8305088fa82b09271351c426a8d9492be5ac4192125a4cc504a2a3e988a789a1dcaa89a8ca6b85094a0c61ae46ca34ac10e2c23993f5244ad310c611252a5e11616628c3193b2ce2dc9390728422c6512e1dcbb0a324234846cd72aa5bca291120e177085170c14ac58ca51769e82225249e95f2de4fcb39172ec4391654c10e6b93a1749385d92e12e4485d8c62c6958ab2e416647c9dab250415c3483b0f2a980eca3114b78448b345c264bb16e1ae21c349410fe484770b22c25244189928420c5187325c45cac8a09ae4443f93f1664acab0972e4ad)
(br 91
(k 8 22 0x50c4e92f06326247c4193f4ac1d88889d12428a4ac8381b27e50cb591618ca9ac626250d3d15322e0774c4a88b1274116989771c49f91535c22a38aaa15a5d84849b0d616c3189910a2ec9f8971065085d89dade0a21b48a8a11ccab93f0991241683b0632944e8569120e64384bc44a622b4ab89d1315543a9161425049e95e15514226c5791f2dac19610bb54c8b93d35c0f2568a51761065092f1531c4aa9171651b13d25a454909d23664bc99897ad647caf8a12762665688fa7a45c1368a91f22e55c56aa686844827a448a51cc8893b09920c2d9210892b443a3645c1656512e3a4ab)
(br 85
(k 8 27 0x504d72b653c3f975286584ac94d25a25c8a94910e5ac46cb917d08954cdf86b8ca1fc4a8970e258d1f0a69972e6a994f2b256ca18a992b28656d7129293841a2224e9d82886b9725bca19591534b48a911256aa8454af0fe28cb106b91228c8f8af10e2cc4a8971628b8a986f2864ac4287f14a2cc229d22762769396b23e584af91522e29a4d893a7a076989214341e421c731661fc2248b95b23e4549508fa824f42182528c564c108948415c3b16b50cad)
(k 8 32 0x570909d22949d0e91643a53d10a04c92e748af1d44a8b107492ea28630d71dc5147f0d746c5c93121a16926653c8f9152364fc9897f22241c3192f264b30b589e84241c608710c62b85914a25c5c90d07e5c48114626c45c6b86927a4345c87326217c5189b0c61fcbb12f28a1ac2b96731647ca993f2361fc4094f26228c17cb312a20c868292164a121a8b8692624fc2f97627a4c4770a52c455c9b08d93254c8a95f12e2543f8832666141d93d25a514408458a128a54c408bb22a8b8b935c45d071bc14246c9094a4c48691f20e49c4d8b115e1fd3b0bb9872222c44e9430c62e52f09749c8d8832ce41d630571ae294588b925e1d48704b9d24445c87f26a4c420d1b21a2c4319570ee35c3791f5544d48b9270c64544bc711174f48895503ba1a5549e8b3584445213121664449d2b42665288729a35cb593d12a5c4418e915a54d41)))))
(br 88
(k 7 27 0x13b30621ca68532fa26c8384aa365c4268770ca4f48e9451d209897623cb714a1b42d83893a222328e908f21a8a83890209a90d27a8d97728641c9f96e134578d727649c528651273a43f88154c1fc5788f1ae2048f93110e4a88890d08696e8a8de12754c8f93d0492dccd0952624d48f91d2560714c549102514528959d223e4ea16aa8438869ae08a92a1e5552bc7495f10a45cab09d9063a4c1)
(br 150
(br 116
(k 6 19 0x444710a1454b196127e2c29797908f53449c9312750459897a422864449393a27a24c870a096e228c115724255945)
(k 8 24 0x49c8a89da2e4441269392b0ab08a8b96303992a5d8668ea276408a5045112564b713d33d5302dc7119e24d533825081768bac24c4a996324e554a182dc712425d4ac963156a682aa9392a8886b95e27a1c84b95529aab8ae4d419a2ae51927056466aae8b8a517658caa9434ac9eaa621c90a9214d484518c11574ac5d85944f2c62eec196712e98839967454146a4ab22b225651a2226266a162562869e88a92b5546092112b49d8908fac22ac294558750b2195490a12ec9e92712733c83898a8aa082ed6133661c9f84d33a5e49e89531a58ca191122a47cab90b0bb54c4e9274bc4bcd08ab2225049097d4741025193b19a6449880c4a30e241c8fae207436895a6a2568b85909592724c8b9763124d4baa8209320443a7a23a1e4cf0752ac1532ec1992621c378812542c29d94927a50c858872ae1c49a8c14bc5048b92f35cb9))
(br 160
(br 103
(k 7 24 0x4c446c1bd2b2d6176ad8b32c62dc4cc9735c19469276262528988e62c2b982c8b32e6a7893a0e1ae4087709d95a55895961524514408411561dc83873051ada44855a625441e53b11b1acb386954c46c569072624448f91d0ad6044b8e50852c2204b793b4ac5bd271769e823ca10a34ac46d9122a4749d9312920e4368510d22ac3993d0b24455513b27a2769789ea360f29586095a0f2558a891d54cb9)
(br 91
(k 7 19 0x732765944294d22a514b38ba99a22a9784791b164534a48a14844c59d04b25e0da668e50b2b08568850a225690a7a0824fc2e8752c21b4a49152622bcab090a7a1d49f93125e664b18e50da8888d9612623943b8ab2223349e859554534e9)
(k 8 24 0x2aa2924ac8891f2e4669352421729885911d2244ad6d16f11d0aa90e88972164729210b95253b0871ca4a8a18a4a7656849ac223a49c339af2be10c8a98710b27aab8bb20e4ac6ba3612a2847284bada27a568ba35e55c5843351b2f62ec29abda4e1424742c9152221449e93125c50c598752b412e4086b11e114988e50b21b44a8691749310b24e31aa625614a20c5d8851ae41d1b10e30456885a22484938ee049c9a91d24cb92be674328a26244296109a5144a86694923e1bc4381d0ba0f2b68950ca214810b2304908ad5c42faa495517258c4a96134a4f4a79430be4d49892b12b5445445bc9ea76474bea4e2624ac9395154c12a2e5272162a63b9570851666b92b16f57c2a69ea628d885a2a26a2b45c84290e2fe939751594ec28d310b23a95620e50c24d3b0bb46c8f93116d42c50ccc86328a9585dafe2da584a4ab23946ba5e126514369532c2304578b312b4fce9)))
(br 133
(k 7 21 0x74850874a564795712a47cbe8ab27e0e28d89d0bb444a883992b4ec0b8a36a694f26cb589712623c3b96d09545428d112562ad310498a54c4a89571ca5248f9722922568f90212e14a9591511f4442dd3112b3a545060d6746c4b8e94d4624888cd11b26428cad0a15651d)
(k 8 22 0x23627a938a2a562564b97315733c5b4b304ed2b4f5312ce236668959d22628a89d888ade62cb69992c2156a19830ac8bb1151b13157c668518422668a8284572922acb70c13a565033d0d12ebb8bb24e26c518a508124c8a9310b23349586692a22a999651153a46903312e2661c8aca1a5ac5d84f24e236b6893a8624e328b8a8a3a427e14299a9a2c2ac9454542548a92741c24c585154ac2e44b88d8572ac4c4b720e27693851902256748e54443065351b4d428c25cab24e60aa60ea08118328c71434499490b226a5082649daa247cc094322a5c4249b111b5d4871892e25685c4a7a3650c9f9810d22949e89356421cb711b22a4ad111533351d)))))))
(br 85
(br 155
(br 133
(k 8 25 0x25c755d4a091f27654495917254498aba8611523e45c5796f10a4aaf61068d85695313a53c4d88712e2d8c10fe4fca48a1054c2b25c10650ade144608b08e514a5984b8861ca448c992b5242d8a4a86ac85795d22e514b694909545414c5b2561ae6388504d8fe568c12c460c2bc9b4c412e9f9113a412d0c71714b4abaaa2bca188d96618e8f82e52d25d7522e4d4950e2274609491422365442956f1821b4b495315525cab9351ca574534728c1525592623a473)
(br 142
(k 7 20 0x1914f457cb59272764fd2116b21c4f43594f2ba4b4ac95b0b22848d94a23636e9e96624249c9da8624e4f5550e51264d43a8af2e2284969432e4a986389392b4fcb10939428a8568a114a4ec5c90d29254c4ba2e27e31c9e93510a5f4589411425a4599ab2c6694e9)
(br 88
(k 6 21 0x2553f15a09d98e4888f2226085b13e1c4908e91420c118e9d8a113e35d1b14f4c446c2891f2ea5144a9364ac296b589110e8a84997245c1424186522a0d61dca793d306c98a593e2868d973086304af1311664acdf)
(br 160
(k 7 27 0x1554acae8b92ee4d44ed272d22e69494d12156c0e64f56f095694638af1be8d91f0528e61fc638af1be24e0793f0a51424489093d1123690611f61493aa614a394525211444ecae9492a62e490966242166448762422aa8d8df292a18a18aaa761d4c11a52ea58c3b97d2a25a49d94530a5acab95322249c1b53d2925742cd4314324e6084aa423946fab2454988e9)
(k 8 26 0x9f14316f27c498b92e64f488a3658cab88b9be31c9f88ba5225c4f459859a362949f8df2e660c3f9552c60855ad1f1caa5825c4f9311be295171ca55474957306a881224f9152e6a1a4e2e613e5988333c14d46c732dc46c6f91118e25c5283316e4a48b8732e624c27ce94ac4f49491f2c22546f8af2aa50cd792b4ec0971d54b1224f45687f2f618c4192b04aa3e6aca69832a21fcad89337c2564baae2c69f8889152b26384aa8615e4ac9f11101d95921a4548895127e5cc96a96624aba522d2a68a5ac62aa6b84aa8653c6152b49c1e45ac6b0fe24cad93f3126a4638b727637ca69832ea50c9e9514d435c6f92b2864c49ea2e39474aa60da6944455511212253c3c88905549d95747d8522a50cb094f4c45554928a28a8b92b0528571d44f8df12e5c85289387919eaa885624222398d70824a4a28911424343f95a13e2868ba362aa2942e51b2cd4b0bba760f2aa92b4f44a5211d239421)))))
(br 150
(br 116
(k 5 15 0x9513a4846093522e2dca0a5621c4d8a10952bcb193d)
(br 133
(k 7 25 0xa32644e93f2b2164209a10a231c8896f0fe5e42f24a8f222a5d5910ba92e45c4e96f2042049109521ca089f86330435d2119d11160cb0955326454c89174c455c4c4d727e554a107504ba562848b91122a4c4a192a4fcb9)
(k 8 29 0x27a4544386530657c909730ee53c30a0df45cd7524d197336e2949f8aba9e2a6aa8aab0623ea184aa7aa5847cc19a929e4fd532be5dcb29114c4242ba97129ec682866b84492e4c452cb72d2286c386b9665ec50d5b22e8f9931575bc25c7f1be31ca793f26a594bb8cf24ebf88f8a59532ca53ca49415356311f47450d3b09719d23e35ca186fac24fd4b0a494667488ab22dc9d86b94314928215c5287f2845b93b5d425c52cdf24eb789fa4214954c3c98e04898e08a518df294a28b70991b43889f1ae3049fa7a098a224a8498ea33c444a53064d44d51527e3068e8b709549c3f97205294f4449f8a308a1644892a1d4b88a9b0627c4e95923e454a595716e304679771422a68e9355552b)))
(br 165
(br 139
(k 7 26 0x5884a4a32424d43c84aa9a5acd19ae20c4acad0d662c28d0d09a92956d7113d54c748a992b24ea484d53d2cc0a128c5ba564a4b7a8a13e252242b88aba4ead9bf129584b994f0a52b42b8b7256a188692b27a8f893856ae26f8a7a761494d4a79732de2942a2b7a565849092906b4f41cc95a3e4b8e5)
(br 141
(k 8 21 0x1cc678f214c3186b8ad17215a9e85ba1a128b30a11ac35c9501711ccb75bc9f8432b62cd77242a182dcaf0a09222b4aa8e635c870871ae4f833d5313d24253cbc90d2aa129431432ccaf89f276ab86b94315b21ca3143146588284cf3561dc5793105347ca79bf10e56c58a4e37c3f8aa95325661c6796130623e5b8a69ae14244835a8221a554a695b29e61c9510e25653c5895b2a2514a094d5dca1895abe22254ca092113533d6d56435c1d49a93f0ee2949494f2864ac67aaa09588a2e5352522dc910a11721644094f23e244a8ada224889212821771324484d489214225152aa2e43694f1152c40f29588910a1148a8e248486a621211225286d06d434678714f451)
(k 8 26 0x18555c42a9a4544b8a51a3306c38954c435c114be95958425cad21a9491137e6dc5059717d1ae2b4a19634f450c28cd712e2bcdba7e0512b22845294658ccf0b0aa62a648a7610d5ac35d1f0a6886a3ea989e91f13d4c56b16353c1fc6bb6e55c51053c515ac3fb56028d1f5ac5133c4c5111791632c48f98b2526243d99b1aebf88686baa64f83b96308710a2743297f14a444a09464ec3d8570a30cc2c86b8a61d86794f2d64ec55d1f12ab8819eb5b0a55ca097f2c64ec88ae60b91fc4c94f12e31633ca31061468f8a68e65689a94923e504bb89a99e544a79295645348693d1296fd4314d56c72a4e09726c4493d14a2145696e0c8aaea984b99e18c419651625042dd151d258ca1874a7e2526f8b8a4e19754c9e93f30e0ea2dd5f2c25bc749434452b)))
(br 116
(k 2 2 0x57897)
(br 88
(k 6 17 0xda29228c578638da49c651914545254d115174b68c1262127454ab8771ae1a88a850a164ad350350ca4ed4512b122122599150b3644609311141ec5094912a37c85)
(br 133
(k 6 16 0x2229585695714553521163694609611491494857512146c4fcb911f23655c535214ec4ad3508917229e90975474584d296d26a50c4858113546cb4ab22fa98915)
(k 8 28 0x31d1f1be57cab9611275bca782b45ac9388525257caba769e97329e28c47441172584106b7b7e54447ca111f5246fa8624eb693526215f2942b46098f0de6bc889a11729d89f11e1dc4ed311ae2c64b9450c794624e608ea14649ccf0a198e58d610cf5442b43a96e14649ca11be95847c9094d31c6f91515e55ca1ab612629290a7e2aa25447c909575249a8df22a18e2a68a9a12c65dc484c12a215a4b97d19e104b4a4e12b5253f025d6b4ad6d052b0a12a4ed7533a174b29110da3043293522a5148908fa56b0ab2256146528411221741d45293514656867b825844293f1353042c85bc578591225285792a4743a94526a4fc6091223e2ae9da4234a554a117519e4f4908b718eb68555754546f85696315533a27cab8d75ec9a94f25628c8fa4e0854f45c8cf2be9885691526a1610da2295722a35c8e8ad28a5444ad35284b688a9124849e8df5651b)))))))
(br 80
(br 155
(br 114
(k 1 0 0x0)
(br 103
(k 8 23 0x13a1221f4959762dc6b89b11e0d65647f08322c15c4324224e4854108321c5051b08347452cb9095ac62364b4b92924345695709e97820e9590625656cbb967296b193b5cc16e978d712e5bc20c4d8d7484b39932a6172ab8a9a4e1ac5048d90e22a1e53f24c1ac5b8830de35c2b81fd2f484aa89f07d10a434c995d22a4b49491f14a4389791b22a55d1d06b45ca98a5a7e5984f8aca8210e4ad2921a45c8d8a0a4247421cb34cc2ec459612665d4aa92b0fa12e2ed1d16e2cce9)
(br 92
(k 8 28 0x5745d84aa2a3792729a4c46089d1222042e625e3a4952942e9670d608b194cd25c584748d72cc0932546529a4a43197511647448b0a0951bcaaa9637c194b08fe02c926178aa985182174a2935194174951d252c25d1753c1764a88206524c8b9330e23042e93f24e2a6338e90d615ca58ea14a478af0652aa35cb193b15e49c6081d08214a7492f29643849887216474144cd26c2940c695a9683820445d334ac35d832360c6b19410d70943387d06f41c1fc8391b24ca184396629e4cd0b0b6a9a20e2e9a526a084a29151d20da084c11048f83c86d26c9f05b0e647425639a5e1ac338e92dc22c5d841c4327c478d710e1264d847879116078438ca1ae4749d17b49c10c4393b1fc0d4a68521167485d85117423a9995e0a524d4311737cb1)
(br 180
(k 8 28 0x11b12f0bb46c6b9551d257c9d95924c695890b320496897a521264552723e28246c2649523e8584d4bb15a2048391b1be1144ba2e22e57835c990aaaee1329795a2bc7490e0b335c8512f29610a08a2b51515cac899085204214e90571762cc950955542650d0bb26c58d0711e4f874874aaa25e56a3a26646c4f8d72aa42c5794d0ad4542b485296a285792f12f19a5d8e914427c2b4871d2634c10ad16327ca088d9761768595f12908f4552f0cd4748b88b9d25281b44d4ad2ea61486a3655446d4b14b25c338a596355c21d3f1294cc21c3995e11b4bd1d15521aac8e92dc17623aa4a2a554938428da22aad842a164fc8d83686510a175350575e424ea493a23647499a0e2a25049a90222a4a846d5515a6246f88522e5288d88a93625e8392722e9884a93123c294aa8873a4b1)
(br 86
(k 8 29 0x1530598b154c838851129788b0ce25c57897858907166d58af2dc2cd0b08b27c1574ac9d97729a50d2f20e46c4486713a4fc9994b13e22c578831822e85ba4225e454a297723a6145894a0c21bea9aaa2524552709729658c9995f26a304449150e645c2251d2162cc9790e22a1628d83f0ca2da858979272c2438d5a525349d8b6aa62160aea995f2521cc489350b21d55550446c9391721652c3082ec610fe49cb10b31d46ad0d13a54c50c5da5e12f524aaac2ac88a9532564fc26c4b883116112318435b4858a9a5e4845889795322a10c3088b0c6528a491f24256c9793f58c22a25d492965449484f90b25259d5d26aaa84bd1524e5148d92941c25ca991743479)
(br 147
(k 5 14 0x41c7f1ae4fc9883292b1364ec8394b54c528971a71072565d93e3042c4aa90e2241ae999432425ccaf)
(br 169
(k 7 20 0x11d4cc214b729623a9f8668b1454195290b74342b29494d29255c988b12764550711f23a43458ac606352c858fe12e49835844a66475170e94d4608b19071634ed2f11504e96e165332c633440895162958cd84bc4a8378caa5ac22966b89f12622ac6898a663a44a55526a16745495a1622a8684d51558c5d4868e94744553f2ec45cdf)
(k 8 26 0x35c9907927c5846514a4fc438b705b2244fc971174cc488a1a3a25eb188e9173a4868c89612364d4a094f2be4a55510b1064a4b19361312c47f15f41c2949995b0fe41d2b11737c5d4aa89b162224838c106b1b4668a490a28a58c96941175475a115d4a442c9692a0ca45c8d87319a4a44a92f21a8a832a4227e304e90aab0a2aa5b94a28257447d2d20e2be9484392d614a49210d725e8aac20aca82174a598946c4ad2f097aba9485ba3e14b4a51712b2aa4bd2d07547445d151152aa2941a9912bc2945b8da1122dc5991d5b44bc439821825d4aaa921760aea58aea7658c4552f27e4cc3691b2162928e93212b585211410492944a8852da6848a9212c4484a48af13e1b4525751365549f8c112a4550d0893a5c109790b26cd488db0a25e449071334a441d174c461))))))))
(br 134
(k 1 0 0x0)
(br 150
(br 92
(k 6 20 0x11f17616ea79432eab0893262312b188ba5628c25440a4e144021584ae86d5043c92f3821c48b8a32f24ad1526a0a34543053513a294a2a922828e859d0b26aaa82e85110266828d0725e47c938c123a4d529)
(k 8 23 0x23c608a5b2253421d0b14928c685691a12644accd09f4bcd88c2a824ec292a2902254524256d0a6a694388abaea294e089aa8237c97943059b426684ad492b2a789554c4758915726649d290c13420ea334979274d48a8513126c44aaf214d2c616eaaa3e19ea085ba5e20452c4b93e12a4bc529552669488aa9e22a838cda7616e27c4b9071024ecab94f1be36e57a2e19e958a5883849a769483a94f54cb188ba5627666840a1612a4794307b11523c949ae2524bccf11725ea283a96e5dac222e22e50c8129223c2cd1f189082144ac8d72fa26d791635149589d14513e1b4b298230a1b4b296e4749aa4218309591e4a976294678871822cc5b84ca42256a5822a8a0a24ea6211e2aa408478a9a824ccb097629e50cb70974ac4ad2114f5f44e89a966304e9))
(br 116
(k 6 18 0x9385c8bb1d42e8a983f8ea8e85999a1f44a8b79354fc4ac93a761762dc730a4a4ebe88e9352144cd752ca4bcb0921)
(br 170
(k 8 22 0x12b0af8bd97624aa61d4a689b14d0d483853c9f2c420e4992b23e49c108352a29d8df11b23a3348a9430d74cc528a326a47c41c9f2cc2c29d8b321c57ca993112e0ca9982130e5cc8e93f22a28c5d4b123e20e3d8352bc4ec9988d88a49c8a9350b24a4ad0ab9610653345d8970eac493b0652cc4d915021d852baa287322a524ad1674c44554d42c21c939353042c4124728f2454a69350ea21c46cad1225849496e099a52474652c6182958b71072cc47d832ae5d4a6860c9a9461b51b1022e4cf)
(br 152
(k 7 23 0x95252208b125e58ccc845420a364bc9f93b2bea784494a30aa28a7b5a29eb28949155743694905fc451462ec28d5d6143689519a176b2823c89294454b107458c46c895b453d350a7aa64a453ccf2669386154b1264d4b68870fa16e4bc852c2334578a318d2c46093631e51449963276594858a50b7172978cd0952c433c5ca6a30493a5614b27e0e8a5b4a49cc692b1464ec9488aa5e838e5)
(k 8 27 0xd396d1434a52f23a21653c50d611624fd1b16d54c21d270ad14522a574948832a628c9fac242c614b123a49c72a3e306294588584974a49f85118249d2b12b1831ca27eaea3e256a78a1a3a1629085ca2a1ca46db916115c5848f0a22569496e28666cc69533aa6149f8aea5205a9092753423e204a32ae236599530fa29455c6b2c659c30a2051f2ae58d3312b594615152b20d63688d8f23942b53511f4842b51d24e6784292b25e674be95d15a57ca69b531a2bcab85ca7e2ec328afaca58c33c97a4e26649c66a422562dd3512747433cb19432e624cc196123a1465650b11f1cc569c145472a922c2176978cd162254b28b92c62c2959672ae484938e523a5453b0ac93e4ac9d8256b094621c5c87933c52c9596e296978b10cf49c7291d15a54507)))))))
(br 150
(k 8 25 0x98932204bc96113613105da624a8ae28c28c9792b31c1ad610da24428c8f09520412a9e8ca176a494a0fa1824c91221629442c3d95e398529260312649795d09f4f43684503a5843a92926a5b8aa824a161f42888f22e22e4386524233c1f54913331c2547316e4bc498b20ca554a29350da524b304a93d2041463e8b311e988554af06a529350ca144cd05ba62224598910f61144f92928a1b43289b12a3884091126a1263885992a4bc254d70a53048e8652740e447c4a533166244b19a925e42c4a4872543985119a33c5053502c96e1a81a92606a9d83348a935222498ca19e2223293a1264d54512f1712c64a4aaa6629e2188ba562563393d06b30427d1110b2624988704990e8e84f88ba664ac42c978a247458c4909f21ca30a312a0a23c8e6529720ea1f4448871221ec979271022626684e95e2625992126a1664a9410cf304e9)
(br 91
(k 8 23 0x888868388aaa2225ea095a145af1491ac4d4a09450da544b913522a4c8a89413342960783a93a9893327a1725142b47922e20c9991510c47c8591711e4c435841d31172184ba91d2ce42ca09490734bc2b48709ed78cd2665283a8b994a74866859b5e2745290a14a2562747908b99e568514842e4b194b25e27c3496d2b215a9e834a1a4a42b4a0a6a1444c84390a014478750c72941d4e92442745c897899a3e5684bcad106528b4a2e4ac4ac449413a41c4cd242b082290d0b25141a89aa824ac9e86b11e0ad4547d1d20311f41a86d0c24a4b92a24c44d52107d1444d49d0912142e44e9152826684c8911d45d)
(br 103
(k 8 23 0xad1262929097723e22cac8bb1931729591713e3044844a5592ae5348ea662664ecb18871161b4409350e214a4f8e54f4554348bb2ee58d4b0bb03c8e2184349351221cc2291d2423943b95a418398bb1151744e8750912942885c9020611e54118213e35aa609e8ae4bc2989e274b08e50e62aa3b88b1023044f93213d49ca096128a4449a888a564bce9013d331143a9350da2043288513a20c3588f1d21331149f22413e2288507d1d252a621722ce24eab95925e3948a95a4c43ba1a08308313ca9879172568510da0b23a8810ad2144bd0d2622444489d04f3049b)
(br 82
(k 8 25 0x13d13e26623a4cd1711e22c3992f2e4488a595e0ce2bc669591ca4749794942c20c858651322144d92f1224748708758c1e44fd3d24c4f4328872b26384398221623e419631164bc22e8f93d322474d799d24e454c594b0875e4958351cc21cc106f10c59ca593d23e5c53305311120c9f04725e4983c94125e9081c8c1524ad0bb22252c3490b122254cd96f2b221c555611824c427d170bb4842e52f3a45c45c8a492645c14488a5e15a6389e9294842e43b8d609e408859822164bc6385321c514305210515d42e52b145644535113a42a65c88110e4847492a22a4449083113225e608e94c41dc218219061ccaf12b37c7d)
(br 77
(k 1 0 0x0)
(br 76
(k 6 21 0x4348b88f8934c4bb84fa4e10e8888923a56421d3b2424f448445d4b4d413e8a8755d44ed5f1350bb4552f056aaa9589883992f4545246542c03c4e9312c22044f8772561e4850b322e748e5)
(k 8 26 0x3053321c2cc568c12ae23aaca162d69790724e10ea583e8ad2223043986554c9584f854c9f25e429554a47285692f24e1dc959311d23a89e90b09d52caf0979210964f8a593324e438438a0a2a5c85c8f231c3688511e1cc22c9d1ca194890948b925e1f4988151844ac7122a4844847903c9728884a4b32224e830a1a4a821c5c91122a3054b2524bc8584b0d26343292b09d15a304908694cc4791d1be26639a2e24e484958c725e37c3ca761171d24f86510a304578790ea35cbb09e97621c45c9d80e1ac3c8e905d0da4f8ba90a1cc478c715e15a15a9a8730ee31c5d90d0d61e47489f15e2661c9310da085511823943a9220b90f24f8e924252c9d91707a12a9a86d10a15e4e8350ca1cc729020923a42e89303e92a3a4b08870e6408650b92742552110a6684e8b90e955451)))))))))))))
(br 133
(br 141
(br 100
(br 107
(k 7 25 0xb10de1664f87511a2644e8b516e2ac4d89895e11a3595b0b116c2cc4f89d15a265391672425043a846a6e918428928fe4b44f89b123484950af16a2344c89d15a64cbb9732b62ac4d85b65c2424a9311cc262918f21232b6908ad1214c489096b5a1442f9850c26043c836a621372ccb4a1a4744b5215642329085a9622548f07321a45d2f)
(k 8 29 0x284bb1aa604348b52b256c3693515a5888e9361534e41369ca7650c9a8c12e2594b4a1a0fa9f92d2422729181f4b32a25049286b30a4d49693f2421e491a8a22441d610914644e495095214b7818141c9b15623ca8a76304909432c24643695b1663985d84a8a996612a1c49c8a126c23c8909153d59043539244c18b728221a5d8ab04f16ca79621661cc6b15f6041cc850afb0690854583242614969654644d4595210b541c39a3a9883682f9772c48b82ed5f27e9088c95656c4fc55b2627c568195170be318989176042e6908b155c17c608c224a2c48e9190e64b5070b1242358988b0a6e5a48392d2aa1cca091915a9c89c88391d4348c8ad5d42de30698a422b44f91d2724484c53748c11c919665788c85b92326d2f))
(br 140
(br 107
(k 8 26 0x2f82bccd156156588c1ade4195114d5cc54daf0b61bc20d870cd55c4c4ab9632e2544bf8ab8be998a68b1a828a858d6f13b09ca9a9e05f5cc6bc1998f3364ed57115276558cda9e298a9b262de5cc99a6e0b10af5bc3f98520c4492d0e1aa631ccd5dc33614a8a9932c4429812720834ec2b89f2e264cab898a6621c2d8ab22ab78b791261496ad213625a5d89898e14a998332f65dca79374bc5a4a69152aa5fc9795704887f326d8866b0a45441ac61569897729e2180da3394a2e46acb52e631c5d8910ea5c456881020c8719c5689d18e588909560d6ab855aee1063f8af0cd27c979660912dc5a85d0d61fc4784da5e16a9096917221c29a5c4b716a508274cd2bc2dcad1372ac2248109d2cc73043ac6484b888315e61cbf94f2ee10e19a5893766c4f98515654d23)
(br 102
(br 177
(k 7 22 0x24c454a69061069d82b983126284bf8bb2dea989f0b747c2bd5725e64c2c40f99715e64c2ed0757c1cc244835dc282a797725e57c4301f1362dcc708d16a2ee4184d9621c44a86b14224c1589f0b72ec2dc430b131c6f0af95e142378bb09d31c5a9721221d441cbb08720c4f83196a51820c870731062d4aa93509121cb708719c298838c630e2dcb11314842dd2f08d28c638b613e30e8a898a0e30aaa8a68c74d523)
(br 152
(k 6 17 0x20c8a84189cada454a6836b06aa94112210e5c89310714d19c9f0af27e9b8aa96a3061625055f2ec2145545da9a244791870af3061cd532b664cc69af07366c126c9a6e162244b32dc11a388852723549a896a9a16cc7)
(k 8 22 0x2dc92aaa4e423579242544af8aaa5e1662aab892212320c1a88d2bea08438909252becd9071ac504cf9212ee508234a6ae29b85daae15f24aab88316e1ac4382dd6116224c5dd5f27e2ec494c7058af664cc695112631cc086d3545dd4d10716257c4994114131cbb8915d44cd5725eaa82a6368d155459a722e216226c49aaa2bc5a94112a22450870c832e666d0708d63454d7f1414e45fd575e42eca6a6e9d8ab9531575549ca6a2e2504528839152ecce8a98a55344d5250bb0832443796617120c929350ea27c48933107604a8824a8256c5d54d1334543548d13f4bd550d529a1d4c89512824d4449372d428c2548d2661665a9734e42ec3b88316e31d215b427e418aa93b21c284a308327c969572fe4dd1f)))
(k 8 24 0x2ca4653428d392be5799b1262ea2aa9993f10a35899a6e2ea4dcc08a527e2ea91af2172294488b1146598aaa4a29a978979422f29085984a8bb16e10659aea26c57c2b4bda5e2de5593710652819486976244c98ab17221c6385d966588568912140b52ec5889d16e26caf86f10a2457510e1ac598a130283819cb10da23c66caf2de2c6bb8d513f2ac5b91f09e714979331669c8588bb2ae504235790d260c32a588da5bc254b308d4bc4898164419c568af14a55cc196f23e23c428a1302448294a896e4bc4d8ad2be53cab93f1572cc4fd7f4853b08d0911765885710e2249c8931553542744892a1d42c4529392d441c9f06aa0e508730a30b61cc9c8c712a3545a8752e4598588c72e267c9c85912a26ca785713e55823c832dc22ab19551392d44f8379769786a91508341caf14d27e53c4e4a7b0e2acd389f48422a5894129e27c2c4b314a48c2ed834dd31)))
(br 90
(br 134
(k 7 26 0x3685c966ac91f2864bc578a12221152aeac8a326c429331554e45456d155222544650d71dc45488ac6166af85ca7e1554554501cd3b555070b34745452313930414d18256c91a6e4d85da0e54cb495f0e62669c84d9230e62bc608b32721dda925e58c51a622de35d21)
(k 8 29 0x23a1792229b85b1461ae978969515d4578592be2825693326a5c4918e51152da8e88aa0e2ea23ab692d4e44e51f2e40833544c8592ea668668a7a2aac8ac92a5a49782ec284cd544a98530ee2a25c94d0c24552d12d5bc20539036943454a08a325e4fc15a9c95e28691897a7605535c610b922a5d88aa3a0e62eca54441b450d152da20e514a114a588aca6a1115bc9ca3eaa8668b388399a4d92f17628c4449510a09909b59cce945162aa8aa99d0da5fc4a96937663cca9172ee50ca9899b3ea783889528c5545c5672a69689ba5e30a53d594544b483abe23a23a83a46165444968a31621dcaa91d2e23342eca110a2dc2c94d20e3054113f2aa12a4da7225a2c6a096714123c5292322426e675154d41369b9555b5310544968731762dc9f99728611b0619435d4107255d21))
(br 85
(br 150
(k 8 31 0x2822ea9b898835c26d310ee295ad1125e44789baaa3444f87f26ac98af2824555930648c5d56315f50cab8ac8a1a62b386b95128257cab82aa3996713e55c57a6e54d5903953716ec99311ae45cc19572ce9d9632e40951a29889bac23469282729bac2598544a695f4c5832825cc5cd3556424a6baea24aab923175262a1817cba9224e46b8e52ee9dade13e26250cd71ca55d210a190e4849ca3a17113e989390bfaa68b957115474cb9461352aab0879392694cc9bb14a68c5c4b1b0654cc2830ace2869099736e27268a3e2b255545)
(br 145
(k 7 20 0xb392129a66459d831672ee534988a32c629aa790a2ea2142143f879244930a1a3a35d350a35045dc439411729f8af8a1aea9c93714327e2945c92a0a190e8e81dc5b35c50d3f1392e44d853d772bc27e9ca6e588a0939139475b10c709b214255392426a86b8ba9772c424d452c66144fd8314359c6aa2a0a084f4c55522a2ceba92110a2cebf8a50c3a62b18ad1214e56f)
(k 8 26 0x2b66149aada5693f0d716947452a4a1ae2ae35d255bc614b095e16e688b7a22166aa8438b70b135d3116d1ca27c9a8a1a3a35c9c872a9a24a1667288511ab488fa7e28aad892aaa0872b472a2216298b02222254a88b711135c9d8612ae4d4b91591432c410e9895b28a35d872ae54c5653514660c9f8c7454222aa8c19ae16c568b90aaa4a65c3193f16e1bc4789f1621fd9329e2144ecc99ca0b35b4a09775cc5c49288324c2b54312551464c3b8e54d4214608b115e4fc98a1a15528a60c5793b2f64c458b263449fa3a16215e225592c23444445692a1a2585311312e655457a9e2e22549b0aa88f29ac997b2e6224d74e42624d99333e5ec6b8632ea56cab9512862e22d8b327e5dca28b914a4746390d59c4c41fc418790795dc608851222b43549b2c44395729e14c50cb314a23a5144d8af30a638289435040fe8e93124c50c7345537)))
(br 80
(br 160
(k 8 22 0x16e6d49091f0ab99a4858520e3949a94526e53c1a241d894744288eb022b42b4ad8a325e21c9f98912a304728cd2c24d4b48b92624dd6d153146a6866aaa2a648c568b32f61572ecac8529ae2b58518d1aea68a69592dc2ecc118560426a5d858ade2246087313558ca68855a435cd5a423822ec42a0e10a30e4389115a1d44a94616e72a4a0672622442c4b89ae3184890e16f4955911d41c2e2344632b435c8518220e3048e94f126144b906d20e3a88388728a23c6647529441c6b96953421c5715514d53d2f1352e25349796e30648c20cb128d15)
(br 86
(k 4 7 0xac935161484978919214349d915)
(br 145
(k 7 23 0x244b8a621948e94f0a899ac185796323a9288e8612865c49a86352519ca293f2d2664a796223a1bc2bcb793ec98668ae172544d7048aa24d44c56f1ae4fc5cb024bc0f4a2a1a08d4c4a793f1a22944f8af48466448883946294c189b2142a266898ade9b84892f29e4b4928a526e60915)
(br 66
(k 5 19 0x5a58311264c4d8870892cc3197316150c334d12e27043988d1823949790d)
(br 150
(k 8 27 0x58456460852a421f53b23e112254b188713e234498b316e35417971332245310a55540b3564ad96910253498ac25c892855d85484a68acaaa47c2e4870873049b072898aaa2945457b17f45ca6ab28384ec790ca294294950a5484484c13444c420eaa9510da6dccc9a32ca5ec9283cace3949a9630a547cab9535649d9435dc5540fa909764c443a8a0894c46892113651841c870b3484ab8989468e849a5e312204b888388d2a65785d8ca1aa8e85dab20af4c4450838652c250ca689f5c4b909113e20e5d85b2f247c951254842624d9ae4d44c4a285dac635c328b923a2449a88215e132b091217627c9a9a26682ec5c8a3554564b3aa655c9793517153515)
(k 7 20 0x594af8aa94329e6649d89123a988aa91d276a282c44b2d28a94d0a18954c4b908ea6656caf93b286344455672340cd1628a8b3182534a1a62b884558328622460c4699a304598b94d46ad730bb4342a23690d352274b497131a2e25c8890928da5151d0890c22aa8e99a176474a69353442aa30935585591154bc304e5))))))
(br 145
(k 8 19 0x668c18a792a8a86114a224254ad14641c6888e888aaa4d5310a099a17720e669729688aa5e25a262a794327e5bc9aace1624c4c11152144c4a2a1a0725844f88695a50457a4213114f184b896215e599451ae21a4289889b3042bcb394a222345150af2b415ac08a515e21a302989622ce8a8b3aa28e85889510e4c4b88c128a4d49fa720af10e9284a94613a255312721f4b889311a12a8a89115f2625889905b1c42545049f0de6899a07213c6b8279663049c8651a22bccb94148483)
(k 7 28 0x2ec7126c518af2861e57128a294cd07919a28c5793214a06d264af0e21766389f10728c951021450e5212ae19aa085f47d24441cd513a0ea2728a9821372948932e20eb98a1811e99936988b395922421c7f0772ec50c6513114c4c42bc9f41c31c3f9261361368386b10e1b47303993631ca18af2dc4c49d1393042eca509cae69797216e28c176aa89f0b6654c29750ce56c4989d12228ca1921272504328b922e6692f12a3949a85c912304d1)))))))
(br 153
(br 140
(br 112
(k 6 15 0x2ae12eb085fa5e21c4fcc9b0e2ae5889f99357c204852821971724bc9748c204919ae2d2b284e8c3ac2988aa89519a54cb78851915849c86751c48d25)
(br 142
(k 8 22 0x55c21cb143457d532560b14357329e1622ed3708d2e44fcc71852d2c88aa92b29e398468b14e41715d495aae53c9c92e26e176588a549428c638baa7291840840972274568ab9422c426c750b12bc28d251810fc9c86d0b231cd5061d6b4fc918b5a6e4e4a7842a4a51c8b97e30624a5f9394ec16a5956b1222e4a795536212e6a97f1912bc5287318e9882d65785992e4e9410a12e454d35137194bf89b83aaae53c57b1226a4283a8b54e42aab49411a26145088d1cc2d2afa4a0934fc1d4831ab25c2cc893021422292314a1b4d504ed5526e174c488527262d5724a3545f98e0d55ac528aeb0a53cc888534a1cc639b54c4cd18122e2145d98930622ebd88bad65fc3d8892764e4b189309714a3455729e504e9)
(br 152
(k 8 30 0x2a661ca890d136594aa8d715157c2a6bfa2e5045c4b494109b594b6a8e2ba9b8c18ca8b753c31d3f115484648c189fae2b1853d872be958b792125a15f295ad2ca6b8418d729e4ec21d872be4ad9f15316621c6b93b16214a9096f15e8b861c4189d276438a33926ecb88b2a462ecaf86697e4ac4884aaaa5b44482d19245c3a94151c2fc454cd2d2354528c92a2575375841644a98522ac8831c6551529e214b116d3545746b4aeada2eca785ca2a31c6897e27431d550875945f4b288f22e57c9596d2ba90a7213614a2fcaa9ad18e45d610aa8e21a85f89217e6a8af28e1621ad5541b5473544f8bb12228ed889f9474b45b51733e16aae99a171171434752765946a99512a21c8b94721460c5d992155335390710bb1629c9412ca1e452b2283858caf0ae2a68b92b3165044384688f51c4557f29e1e437893051ca5162a989d2dc1e5370792ece9)
(br 157
(k 8 20 0xc88b305896f3165291729e605750b367c44855cb794a2e458a7e15a3244d96928e284c09253542c53918f27e1ec5b86f0b1a7e10eb98d51921d49722e9789781aab4a5eab84b9ae51c57b5e06384bac29f96955457d472e614a5086a8a54bc295252722242dc529ae16e12eab8d51062aedb9251ad51c64ca8a725999a16f654af92d2e25b4a79412a227e32e5bd4732662ca7973584979390a55fd2115f0a520ce90868c71425fc978b71929f89fa8e4e49289b22e5f82949709c9695d4af17212a5988516e6dcc08a135e0d515e345551b14e454c911622e4cd0cd14a2e65884196e5d84e89b27e12eb197f21a2e4e38414bc234144c992e638354334af18eaa90d15a302508569725f82d45c94f2feeb886b5e5c458852ae62cc334a128e324418671bd07)
(br 107
(k 8 29 0x2462a251d850e62ec48d2f2ae53d63135224294588bb21a31c219c70be48c6716e3241689f0c718525c1687311214931c871922dc5692624653c3f0a51765985da6e0478a521cc2ac6c58595692820b56f14f0c2aaaaf94126e2cd831694b42aea78e95c45c453c871394dd1515729e24c339851d2246598ea64c8b82e4394a50d2225851472beb485996209319ab8a2a0b926a58a2e16925c8a8733a421c74902282524a7a421622ec598a892655c8b95f4bd6d)
(k 8 27 0x2444f9953225cc6a8488731642857f17631caf85c8bea2e4fca984bc7351c51ca89aa13ec185089fae255c83ac622e1cc579761615049cabe1392c651c5db1663ada27e9584e42c53513e544928bb3349b8672ae2e2b68648599aa2a89795326e3486ab0619a0ae3546b2fc21c810871151d4359721620f26686b24432a4392b25e2de6694a10627c958bb0752e469c92942498ca90719a19a55d7126c2e42ecb32ba4e55f53c2e46a8c1a464d4d694725e2a2284388911352c460d53183344a08439831764ac25cb72e44e460cd5282b68b1aae29e5a4355752c2604918bb14f2e571334172b89022726382a2b192b28261c599832da55ccd3265844d87330aafaaa3a48688f))))))
(br 138
(br 112
(k 1 0 0x0)
(br 145
(k 6 16 0x51c872729b84e487524ba92f13f434b385112f35c5254d2422642e4518b09aa5c4a28951a24949795553c5ad1d)
(br 150
(k 8 22 0xb094932a4bd5907e0ea6b843a862b24bca98d51444d51730a4949b8d114147424aac8ac97223c9b95d23a1aab28acb425fc2e5410a3a0ed385c54115521c59d370a33446a95d58460cb393f17258cb791d2565fc6a94732aa98504871472fd430bb16e2c25c8c114a50c1f85a30e35cb797f45c20e6a96a142172334871a25c48b87916a28a6209b524b094124a20c6a95326e3454d0950b0aaa5744dd710cfa6e5f81ca9258c9589ba0e3542ca51cc74fc1aab0afe2d431d4309723d3123a4d499)
(br 99
(k 6 26 0x4399a59c8e8234278b912a2243b95e59c978530af15c1365792b2e63688526e1bc5d86b0b910c4b8a31265f8514af14a608a086714a2648e8915a4398d7)
(k 8 27 0x1d23345691d27e59d5310e1834c46bc8f23aa08b09ae1612bc608d1256495730b889c8e92d48704bda7146508ea654468aa8ee16ab491713e4d4a6a8a2aa284bf12f16e41ca385713e2c44b89307917f5045790e4e4b48ac8aa9a21cc6b8a08b5284a2935182a685a94d162584a08a68e95241e575122306609350aa3785354325659c839491224c46087311a2d8508a0a9a518b09312920a35046090e3a5a732a45cb90bf4346a8438494b099a98826cb086d14a4fca11ae5548e98917250cab9250868b911a1b4a12c4af0cf93219c950cd45ca68504b52c2434688554e44c5990a794235d491415d46089895515a4aca68b294d14d6e4a1a722725c94506a95e2dc2648751c2e44ca3a0ad1a2b891d50428a5793123a594bd9531768b97e033a62494668d7292624ab92e51c8e84397e2c44c49922e154ba8c159d37)))))
(br 134
(k 8 27 0xa383025895d28e9884f0832ec24a5fa72262b48b31465784face1ccab82bc58a625b45b8bb22e65c5693527248848d451624d4b684b2ce2ecbe80ea5fa6292873073254c90c916308551d2313e4e4278b71769082b497095324588b71762ae5a88d22e6b89b8a389892e9185fa725445a93517635c399722be35cab85d91754448d215cc58c2a6579672724fd45172aa86b9234bc2ce26d3124a5d4a3827c5197e2845b8b396a2bc60d7512212e5687b1665b45ad3f0baa46a38aeafe2ec39aa20bf4c43da7218e545430c9272ab825cbf1768b85d93f13127e61c409232e254cbf32e5ccba9451662b4aa9574dd1d0c72aa2422423791d17e24cb98b70f62ecc928a4fc555512922ce8394d25e45d3b02592e4bc4fc8715e24aab8771924dc58d4718117c48d712d226e58ca3a8a2c22e45d96935c2424ba76242584730bf4c4e1)
(br 142
(k 8 29 0x5fa866642aac297126a2cc22e5299f4ad6b3021434fcb52fe286a78a0aae15a6492d05b8a125a9f96b34414f55ca185b97e344a996b2829faa20b526e5cad2043a8257991326214c097f2d231d231694e454420c5889717e60ccc88748cac9571ad4dc7285d8b12ea664c0b0a08157cc91233449da4a2da2da63a4206396e4b86a90a20c6b8910c721c244b314a34426c6bcc71aa244d195e18e5d85acbf28c344224d54e435450871122214518bb2c45742848514a4684b8e623c12eb58bb2726484e4d52e42bca988d2aa2849f94f1a25945289ca461cd7f0279992c64ac26c59162b594f2d42723166397e61cd298114654464a860c757c9c83e9432726a88914a345210cc90aa082c8c74b531025d694dce9)
(br 146
(br 112
(k 5 12 0x5988964c4e457a4616650844a9a1f45689507b4c458921)
(br 100
(k 7 19 0x4a92125e16e5f8b10af2ecb98979022a25a49898215a102579aa10212e9da0e15e254751572cc23c398812442bc3045b92f17e1845d92b1f44c4909122cc23c911029684e4af48c53c4a8988ea9b89d8bf24657c988b31222c5450b316f614c984ba464c4d7)
(br 95
(k 7 16 0x27d4f16e07515c5546690e10caf098a6e334bb135176db840a8a12e4e4609314ec26ca99ab0cd654a289d0de2dc4fa8e1769581024d88528a50c3d8972ec264af31c2ec578b71dc29e4f94610e56860c4b99a12e6a8c703ea76328afb5650c27cc110e2bc31c1ca4615e072918b3a76cc8265074ad63)
(br 145
(k 6 16 0x26259c614a99310f624421ca6966668578ea0cd28c3a94d332a384dc4092e184d709752425c6b8952b415a1285921415a4898e1452deb1863a62608aa8970b12bd39)
(k 8 26 0x57c63c669422ca4395116959c264c7554334a989515e5143b9762aae98aab8a102255a91072b457d470cd0990931765094f5445b8ad69c122ac861112ba86b9454ac13266a722d2748e504e9422cc2882cd5935c2bc811120af2041225999a39444a8a20e5bcb71c32c6a484e9a2166908b7858c4aab24b99535228c484ac95e26eaf84b93e0a1564d70b72bea38509669886b8991312dc9597519a2049098e968b095311226c2244d90725c12a4b9571a2205690972425283696e70c72a7614a1d2b49620970871ae55caf14528c25d371552cd2d0cd12d5656915314695857a8e2925552f0cd2622743a93b1ae1443098e2a632aaa9351a21dc525692dc54ce915a2c472a9a1221451329694211e4f88515a394c09390974aca78b1304564534b7ac62c4908ad3ae4acd59812da2c6a28b78af524484d594951c3b94f27239573)))))
(br 116
(k 1 1 0x13b)
(br 144
(k 8 24 0xbf15e16119a5b4399572e6a794223c6b835ca14ac6393b16a25612d33452abe21c578256b0a5a2d45d906332a78a6a462563d85b83988f3541cca511a2d5470cd10a4f85284bade2d413d172ce51c4284eb0653cd7096afe58c428d532263ca896729e57d5d07b28e0bf4ac46abe60d430cd5b42ec5792d16a648106919a75345b9172864fc5d94711e2be64ad615e3545a88f16e35c45cc929e51c51c7b4e53116b19558c0d5590ca246c18c913153c8b96d276a486395f2864ac6896d2b435c95a8215a4c4e1)
(k 8 24 0x20e5545c54d18248cbf96916320e2b2a683f584c2841d632ae5fccaaa221c41caf16662c0b94ace0ac2554438d72be51d4525e20e5856728614541c58567083504a499d04fb0ea68b3aa62aaaf85250730ebf81d5552fe6a8579922ce6b86456f51c2c618ea6b066b4c886396f1aa554a89bb28a2e2d68a6b3e838b7a86326ac8d98ac8c71cd4715929a51cd74ac67ca197f2c29fa620b941ca29512a657c344a48bf2a6a693f4dc9d89d8a68b0aa6544535470996645a8d519f4ac5c4a987916e2ecc593716a2bc9d8bf19ac18c94c4ba92f2ae28e534b08228b52eab884a9a2574648e55642fe21ca2ac2334b98b0a565d4979ae2c22dea2a9219328a544688975253545c524e1))))))))
(br 138
(br 99
(br 112
(k 1 0 0x0)
(br 51
(k 7 32 0x3a8770de51cb385252321d1d11d16c348b7136244b08bb087294ad2b21c4668d725a17e28c908b71629889192a0ea4c46ba1a12a39893234524b685fa62ca846af619a24cd194714a60c518d73364ac4a8ad16648d19066a32ab94d)
(br 95
(k 7 25 0x908b6858aaa504be90d2329f94d15607f234870aaa7e2324dccd4c4b4828c558b110e98ade2144b86692a0a351c9b04e4ad47575066aaa183555315642b49f8890e22144b92b17602caaa9fa3a0e266a8a19a444b7826c319320ea5587f12e27e5d8870b2988d54b44c44c92312e2145892b3041d411aa188760cb913f17223a4c49b16248ca182ab261365584ba8a49826446898972258ad1563057b)
(k 8 26 0x16709b95528e50d310b24d4cd1460a32344c92a55c4c54925e49468a5a5b415425d314645644b947232a084b84694624c1b88704a922474b31312c4568c19722a6c985195e262a1a7e1675048896925a4e46684e53f2f228cb908d484ad9471363452315953450c8889716e5ccbe9692721bc9592f29a564a096719a49498a8a08d12296897a46484a68992da2c4c108ca5a0ea2b4af05560c4b46f29a10c599ae1314b40a54fc950ca5a4b990d28655ca2ab22c42c8ad0b148c475371360d66b8cd95712d5bc35d7b3265cc4dcad2a648c4758709526cb694559c5244e4b1282254ac8af5d417ca0a421220ea578a515a608988af464ab))))
(br 93
(br 112
(k 1 0 0x0)
(br 189
(k 8 25 0x1310931729b95d09b8b2a2866906484ab8f21fc25d3f13f474254910b93043385f8ca61c0fe5cac6434968aa90d1222dc3e8a5242494a291d2e22324945b91d2a64c4a397150424ca694523a335370b9137474b48c125ebb86693245c12645c9b9832e44f8b72e22645985c9494752d12c24c518b31061f49591e2a6514334670e22b47492121a2e45987b0aa5d46084987726e3c8748ad28e5d490a3a2142d49519f23c2d49696e1fc30e8b9712343a49792112a4340625099a4c8e612f06712a9b92625e598b507e28e232c190645cd7)
(k 8 22 0x8ea6ec38af28ea08951464ac9c8e914d4b4282a9ab24844dc9696d58453c335372422bc970c191d4b57521a2560795d4c3ada614468a7ae260cc092d46404b0af2e41d8ea20c86b066548c862ca50af60c9b86f18c1d23a99525a5b8564a08a32424645fb0665446a9e21a2f8c190726e51c5b9952ee53cb117724c2a69b8b30be24c90959326b889b9192824b44288316ea68869320af232508aca5a25abb8b523d3f08c8838d7284534bf2622c4a08a511a25e4fca9b0629a1269691911a4b97220c5b83e895aaaa28a2ae21726554312d26426c578379724744b89916a29aa289f23c1ae8ca1ab18b090715e33517)))
(br 87
(br 139
(k 5 17 0x14723a2a69898310e20c5a94529e4d433470a6e2c474896946484a18bf)
(br 159
(k 8 29 0x41d2d3065ac7095b29e2cc51d532821472fc4497250c20c6a9460eecb8a38ce5140ee98aaa48c4e491a1a3069b86b03b90d51c909191c258c3391e23207751ca32861ac338b320e4dcb1aae0431066acac99b0b128ca38e92ac0563b8a360c1dc218d628e508cd17104a8912347529a0565286b13723c508991462581dcab55c4c5635dc1325f935242464a08bba4655c54d071663d81946a88f21a16c9aaee334ac921262464a092d2a60cc1d25287b20c708991664b84745f9422c22c250906504568b1a724642852305f85616cac866326156c186715a18c8691928c2fc0719351c2e4a7819a3aba8306519555dca098720e1f45690d1aa25c9b91911a1b4688592c611a4a84197e38475097326598e917d17d2322b48eb0e2cc5198328265d210b90830fa50c5f9aa4dcaa8e91326690e1560da19a9b88c91e3a46a90d20cb7)
(br 172
(k 6 20 0x49425a2fd310a4aaa5c82fd314e4c79612860fea089895b28655ca0ad21568e94530a5754721a4d454c9aa9e28e90897)
(k 8 30 0x14126e2cc4b88722216c4747327211161d2306ab0e9083355746433593059aae5b44c88722264c9c891a42ba92d09f41c58cb9afe20e53ca30cd5dc709311d229e5f8b88478a7956434435451ae2baa1855a3a2cc39b2275c19866b762c6ca8918bf5d42853529a17e2a6354cd3329682c23545694131255c92a322fc8899529ab18cd1ae5cc3e90d23a14aa18b328a48d2117526461ce90a328aaa93751c0a19561d4b8b22162aaa6253428d830e62cc668b59833548695b2ae28ea9896b5a04351935a524a98992c4a6a8e9c8a18bb9194957513928653d6d19119aa28ba8a08d750d3505f9752ac2fc6bb063066685693219ab888c8b51aa59a6e04aa324d5393a43345294108f4c45f90d2865144ba4228e4940b6a395614d3344c98317e2c4244ab4dca989a972153194a305b35453c970669192849687d58c1d44d5195dc50d931254e486a463856f))))
(br 112
(k 1 0 0x0)
(br 107
(k 4 7 0x5cc4656316f26e9694112f60c59921)
(br 159
(br 82
(k 7 24 0x2ce1724b95312a919591674c4ab891a8e172304ab89e4bc524688910da1643e86b0f2254a992f4b4514b11661474b48f20e0b94ac4493120e5a82b49310650860c55a628c87496e12e48ca68b72a64649693119c1425c9452626a8b3a6e1aa2dccd)
(br 63
(k 8 25 0x28228210e5085fab22aa5196d2724841424395615a4497d0874c4748504ab3442243296a28aa985a8d22642923e9aa8e883855922292328a30fa344ba92f4b45044a89311a28c348b523c8680fd3701d0ea2ad770de4bcb38a120e2cc5dca30d532a4bd6308d0912ac4aa8e0a32ac2592e03124c50850a5a05f0f62c95616abd8318b60f62984992e282244b300d28c41c5998243972156214248a31310bf2ac7516a354569214642843282790e14221c9303b891354972aa1aa3685c9a21724a8438d51462c4b30970b13545913908628c5892324258d4312d264cd)
(br 167
(k 7 23 0xaa84b80c4872ac505350f65c9211a255c6085c942182988b102c9722625196a1721564386d106304588a12344c8b18ab2dc25c4c4914642e48c9aa1468385246aa3a3385c93926254d370c1a6e48c688a1122254aa86a90e3065c843962172a286aa9a0d51b563137264cd)
(k 8 26 0x25a3b97d12a5c8470d520c2ee3b84b4ab28a2c48711a2646685c9aa8e84b4ab2c6ab8a293119c868478ab23a4882349115a194e38b30ee48ca994529a65c669575042e50704997228c5984c4b91aa61ced97d2c641c354b360c41da314d5844183a4b954c5dc8f0932fc5546905089a972355312da3a4569221224754515312a9b85c859d1d525230e92b210e60d312820ea1aa98b160b91b563132164cd131434970518b93544289511a1725885c8ca2dc9b85c922434478ab15a8c85743e8952921a28e90719a9695328a292a092f25655c86866a321562e2474a311d2cc5dd530d561c68cbf15a1222ce8ea6e3a460d6d1314bc908564988b0ac6bb86f25e9582cd3751435459cb948c2e50d043a622e51925d9f))))
(k 8 29 0x19a474aa9254b428e9689127250c2846097708a2c4668952c25c89f15a4846892521a554979465b48c8304b923aa79450b929215651c2854f0ab124a98a38e64ac9188314919a284488931561cc970318ab2e4650b926c25c8f1aa434688244ab2d62d44d90d1aa56ca787517213e5046890e6dccf9830994bc9595512e9894615c51c5a831a4615626cbf0aa50d450bf246434670338c620c4f89713663cbf9772d2664a295516a48ca79972e62fc6a9070974ad1d16eb18398d52d259c4c917156304ac8e921a484a294161c5cc4c91d086524559672a625537)))))))
(br 114
(br 107
(k 7 21 0x2e49685852d2244a8438992d61ec4992d256928aa94a14a3c89290658ca1896a5e12d4744188125e554b506512a888a491a11a073494ab2b426e88925434292578b524a274868ad484544ae8aea5a25cca98126a1029c839aee29ec192f1572a2498a093958c908126529569589c94f20d19)
(br 66
(k 5 17 0x13b26e0914655714a26e9589aa2e50ca68951a25844750d25e1369c88ea42136608ad)
(k 8 31 0x1211b71451cd252f69d88726a434649172724bc8c853d5f12e28c4d8ad12a344529a129a45c8c96926a182534599434948895508715318320d4f2864ec52a6e578a89170f2524aa94125650ca693b28a5c81cca5136264318c734654c4a9ab0a60af5cc3892f27e68c448ab2a62542257b0a66ac971260e6a1939146234648b51660bc8da41cbb9532b2959722de515490af3448ca5a1072846097b2a2294b28ab2aa5d49f93916621ca181ccb78b0a723452b30654ca4a765a4af98b1394942ac92a224d4b6892a42604b18c9232c988892b2724d4a29812ee5b4b192f2b228c5990d16f22e4bc9593b53d5d09d0a9a32579592ae5245a8b30c9544908712561261ec579361392bca309fa725b850850a6e4ac518b71f44d4ac9222ba5285750711925ca29532ce45c9d92b0fa1c46a8a4aae4e52d099142928d28a50ab4949ca821394646a94509727254c8ca5a4dc0da225392ac225572e51d)))
(br 144
(br 99
(br 140
(k 7 25 0x2aca503c9ae2ec4d8810e22244692625ca38732721566a8a31a20ce35c9c89b07a1a49d1631365b858858a6266828ccd2fc4fc528a309aa622946b8ce578b686b90d2f257c9f92517eb195a12a35c234cd2925045293514d26a5892f2ea2b49fa4628e598e1)
(br 145
(k 7 20 0x11d0a314a256558b315e09651d1d4c450d6709b4344ad3f0528b11323545784b4743c89b1834c4a694125e23aa3a9218b1452354929a5749a92f272644c396f12b584184af0f25046895a04297e8e8951360c2c18b30492bc2785f99a32a9c89325628a50c3e8cd1362d698866b060ca958528de11a968b19262cd5f08d1e4a68ce0c98ee50cab2226b8e1)
(k 8 34 0x19419a26c978871aa5f8951629c8990962625d844b3217e3c8a1a8e17e2788ea5610a2249309da4a2ec9f93168c24d7357c3d84744d8871565192e294c187316635cab868852a3a254928e119a24a4b85f97624a6ba822621765f8b7956384578468652225146a92b4742ac3451d1c2a48959822cc21c1f531112176668e123a2549712509d2ac9a89535d2d05f91a17e328792fa25c4997330655c4a87b0e62cc6b8bb43413b2ac4ba8229a9591d2ae4fc5992f23e4340e6528a0a3a5ac5d93f28aa18a48fa1aa5795a0688bb0ce1e45f14726c26c5909b24c4489511d2ad5f0652b46097312e60c3d873166294ab91f25635d93)))
(br 93
(k 8 23 0x989591b4a10852c435c950af324468ad13b1944b49a9821923e94f1c213b29e524af2629f88b97e08d4b4cd23a0fa1424c49b15a24c4f8569c21264b8b30a12042b51d1ae25a234b19312fa26c5b8973342bc609623a545059850ac640897326304499731461e43e9430831c244412e928e1204ac93f11a4648ea5a2764a8ad1d24c4a50a50b794d26c8f2d416a6b9510ad5bcac8af1194fc4a8c924a2fcb394514d50ca391d4342da2dc6153b097304ab8d1a8ea28e91a21aea491928629e9f91d13f38541)
(br 87
(br 183
(k 8 26 0xa28e127256ca68294d998328621c5b8b51cd3b2c651c61d3f29e4d428a748950894944d87727e38418c3995a15650d4f0733444fd4750427ccd13b16e51c278649ae53d3114f0b351c7093f22e4c4a3064a764c41954327e112a389fa3e4d420c9b14514335cac8b6111585711493061ae5b841a8e292a0ac6161494a304ba4a4c44e84e99a4f858ca395668a5a1061634c5472e628a158c109e25cad8e129e2b46493b09765cbd97e23e0870dc4b97b37e2cc105c10832345f8a8af26b46fd5f4ecab85b13b53c45ce092d0b65ed5b0b6ac6534caa6229e3b88fb5604b8b2294d583f20c5987709e61d3f04f0c62043b92521a6cc8f95b27227ca095716627eb694614a2acab883146708354a316d1943b87312e2dc3d89f28255c51c4fae635ccd4644642864d487282a78cc83d8c215c5a83d9aa9889889e0c26485589f25c2869884f27e8688695a38523)
(k 8 22 0x4f88ca724346a91136e5c4a493b32e324418a28989ae4b44c53912565ca488f21a1ae9d8d557c4eda7060abea189896b07d60c689792e626a8c95d29265c3996d24a4e54f0b6a7650cb715d3a450d411610a550c9293516b4c448d4d1922b6a090d182145505391d2a389a846a5a25cc197322e53c35d4305099a4f84b95a4742d48f88d28e9c8c109cab6614968b192e434c90c916314a574a4897465810308e929e4ec8c9252ac47c97166334a6a82ab82cc9706150c58d2d0d15042dc6048f1022748697115a1dcc3a3221a384a28cd1b770d230334af9414e4d38b09391858728c61c6498116326a3287b246514a092d51d3f))
(k 8 32 0x1670ad5253f32e53c6895b2ba4ac9aa3a1e424aa28d1292a089faf6146b787322e23aab892855d1d524b092b12a9683f8918b314a2244a95712e519912fa1ccbc96d1a24b47499a23a294b708315a2849f94130421a2c656a3a254748cd2d414a1cc8e92e51d3b04b99a167524518868a312a24c6894f1f4b695b2c250c9598716e4b53f15f4ec4ad7b0ab5049297e18235423a51c91a925a8ab95a25a5b8969560de5f90d12d4ec25c7f26c0e6968b35cc12d4fca08ab474c91471660ca12a6a9251122fca30ee2945691716e0a3334568611664b82cd4d65422e51ada12e2d8570a52ac28c7313f23c4090d46459c96860987162664355231564649c92b1d2b18570871dc4788c84bd9926a5349692521a1f44d9912863045993928c5aa8e23a5b8c90e645d310232ba8fe504a18a51462641fc4b956156b795f0a31dc2b95a27264949262146928dc92f14639851a2e12e4189f3842ccd7))))
(br 150
(br 99
(br 102
(k 8 22 0x535352b21f44c4195550912620c4755c42dd5d1021144d4d11231542e44992a38450cd509896e18cc29231022549a9321723786894a2562e46a91f10e294449460d54c44a95e12e41c2f89514a5343d84b88d0734ecb70432740ca255550aa47c9886f1465c86b95e385190b7232264578e1146344a19234942ec4985148d0c65344e84123a4645c92528c1d428cbb23a4d44a93211aa08519121ec344af09321c254449aa384bf11d0e1464928499021543a87b15e48c518d512a294b3)
(br 93
(k 7 19 0xbf1461464a9364743789728617c6b8444bf2e660cab9350ca5d49788e86526a4bc399464c87b04aca325e1ccb08752e4318992940ca3c8bf0731224aa3214655d6713b0c61f43d9370b24bcb9873102514a1a4a1320f25296e132598e1)
(br 151
(k 4 8 0x16128a264689a52321632e4aa8a54ec2ccd7)
(br 156
(k 7 21 0xb92542564e9490ce4d43e9252fc2e4a312b48c8c8970de12e4885784aa620d44c8bf1591224949a8ea504ab86507a5585d535474564579ae1ae12a4c96615e2045981353111e194289571024d89923a6a84b8ab1665b8e1)
(k 8 30 0x1250e22cc448489550b889d18248895a9212268a62b7825c13c4b94a2cc1f5714c4bab4a1222c84ec7312e48c519360b31829896514a344ba9350caae9190599632ae3982b0fe24c4785510e06ca19670a19565744f1323444e85846845194a6146885709762cb3877167264ab20e4644d9b74c45648d0fa12c9504a86526a47c2c88111a5145b88725c4ed192460f43a9720971d426cb92fc28c5642fd312324ed552bc13c608a5232338e11311a216648ca989b20e1aca489e2e4399570652aa1146a93f28a4d44094928c21c7d0a54651d054caeab24ac730734745657334650c919670d12fc8ca8e017473254254a510e50c12a4c8e2558b1a46262468919251661f444aea524254af09310e2cc39972464d7)))))
(br 93
(br 92
(k 8 24 0x1590c1142959832aa5d457d19155474b188b9460c12348c9632624dd470528cd232474b1aae1264689f30622e54ca325c4c4a39612aa0dc4b97e262a18c193b4444dca1ace222978979c20de25ca489111e0950ca508a50a55d4931734bc2324bcbb98526256493292254b312f58cb383451728c0fc08d6327c26e4c4b18964ec4697e2c2464e11592c6334af5ec17c25c4993554c509610e613154c9515741c41d7315360c0fcd39351025dc8887358c45c4b9462a658d470cd50c5654d13728628eb18af27c2565f8a33042fce1039a322c2ac96612a26c508ac92e28c5849f18220423459294345675bc10712c9327616c24c592be18c6083f11919a2fc6f11e12e2943d83f9421bc1f88f2342354728614a3b8328bf25e0fc3d9473061e4478772862f83d95e07720e4995328a3045f9830ea18ca19463853f)
(br 155
(k 7 24 0x1255648c9070d72cc55cb09593345646baaa3042bcd112561ca4892a8a276464810a28b313273ccd5ec24a4ad57356524aa96730ea98ac9c20b315315cac99a634b398b07219ac189b4c446459a3a0988e1494194b320e26c6892b3340ee25c93096ac8c1ace5cd771591ae4c4488e123a25c8f1111c29782596f15e14c8e86320e5f8b7a86065232258b711e3853f)
(k 8 27 0x29a4c49f8af13e50cba92a15e6889b14a2726694908f46423c4ba5e143584e109b20e1c2479460c92322943348c942344aaa760e66b8c117b06f334e18974c435d6709291915e524ab8d76bd63066a4a444958d729a584ab8c11661aeba897232194b196761c50c575593840e626452a62518aca7ea984c85999a294334811a28e845ccd146146b189f07d26c3b90715e4745a97e11725c9d8b308251ca184ba5e30624a9d95f2e23845851727e042ac8599632a64fc5fa9228254d4d15150c5448312528ca1038481494912ea08130a328bf11a608838e11c435c668329c2564ba8c1149234228711cc1c29791e1469a8498a54742fcc90a54441cd3112f2d545)))
(br 87
(br 183
(k 8 23 0x25c139224b0ab28b90711f4fc6482b28f96120c3187358c4c49283d30a1cc9aa8e2a623e6ed590ba614329572c26b84aa6e2c2b9892a861422b28b850946598baa461424c4d197f29258c4c458c508acb06b0a3e2c6929550ee0b3565072e624a5d54301f53126a4fcb989720ec18b948ca390e0554754c441939184cb97b27e24aac89889e524ae8971594dc9a97e13e13a20c2c935083294ab0bf1ec4089935a644ba8b73440b325451d11564255370832a65f88bab617ea1a7633e2446b9634644945f8a338410e505630a9a4aa385753126a5d55517232a9c82551f2a64d5590a113727cd105ca62b888f96e12e4c89c94745c708989614ec254b8917112194ab935282584408e11d464c989631c28c89897314a24a4185eca52cca196335ccd)
(br 177
(k 7 21 0xac84386896127654d590ae5046b8af93f146358b716141d390f21aa2749708ea86504bf1430f42fca28e11ae918ac8b0946ab85e4b095528aac9411bf524c29532764c4ae94323241c730c3aae4ecb094d0654fc06cd1a0e0caa18419c24c45854115120e3844c89f26291870aea66857448d0728c5dcaeab216161c32898a7e6683294954c564b71232fc25d3b0a355d83)
(k 8 24 0x9b86692e18c19a28ca08c126ab0aa65fcad892ae626ac2866b061aa8e95d13b23a6882345a99aa18474975d423a66aaa384384aca920d71924ec518e11ccaa9492ba25c790af935334cf9370f22ac4b8411924e46899110224470a3233e5646bca3a625242fd3716e07b3345bac223a8394d0cd23223a9caea1555d4aca2223aa28ae93938410654ccd26a2aced9c320e2dcaca7617e0a351c6315641c649c307e20cbb9370f62dc4311d262445430432aa1468391f0ca504bd87d11d2e4474d1292325830d1919334385931221ac3c87b19216c5f8ab25d3f1111774e46894112a51d23)))
(br 159
(br 112
(k 4 6 0x9d1392e4448a294212255965)
(br 75
(k 8 29 0x2dc50937262262ac8aaa7223c4094513147cd1911282262b08408b74ac3c92f0cd0cd64cd1840946194bf02c99a35447ac63242d4ab1821923043291925e2326688124409d966234489aa6692a14619a8c92f0832dc6094a30a1dc3288928a102508fa05941cab84194a534bb97525e58444a9219a5852314917e2c69c95530a3062453125e2c6b094d1074ecd195306a8432442c8b514a2541c94d1464ed1106a95720e4e44e9635c4368a52b6524a68ab2c225497a320bf64c1026a8770fa294a30f62e25b86d12a1652b02caa62ac4391a2723352308d304b9)
(k 8 31 0x61421c9d20e5a92f0b612a378771121ec1b84b2825842f8d103097217e24c689412466694d25e5085c8f226e95843a8e26e4183344e4bf2742fca12340b92844193b24c910b923c2cc24ca11f416a5f9323244c4c1057523126439450aa4ac64883119246488438d62de48c792ae1dcab059a222ce988d52c22fc5c92f0aea3a1392453156423a3baae2721850728a06151c1d491848a224644190e2c2838558fe2fd6f0a3a62574408bf2721aa8e8ce0d12944c4912321025c8529822fc3e93925e1e81dd3113156421c52ac24e42344c4930a22944193a1265c85c922256a08aa90217e6899a518b7)))
(br 81
(k 8 25 0x12b2b25842f8d10ee2246694113e18c3a84ba322568393907951ca18838668b925ca186694a5a8294b93040ee25cb91450d14744a94a27cb38b395323e8b9564bc1945c9351422546895d2720912822cea390e25d3113128e50d1d1412d448ccd14324a59cbf0970a0a8a409491672449c97b0c199a5249d2ba1cd07149065514a09611474c4488ce1472ce8e891a62444475432ea564c1ab613125c48823a8e5746695f306a985a8b94bc2ad570b946451c524a38b94c44e51d09f304cb84baae19c318c29022625a84b9472ba20c3392318250c6508318527ca391d5140ea5c99a8f83a8668c612a2e4a537e57c2749909554c1f8a28c127c4788f9aa1725582e4972225749c85c99a4646888f0b5254bfb2e20e35466a3a1722ac5a98734e0b961ccd55d2b58c2e42e47512227c529662c221c4b9190ee45ce1)
(k 7 16 0xb70cd0a6a988c96647c14cd711f514a482845a8b92545e4792ba5255912b08658c2c2ac9252c6524a28e660ca0ae613b2cc465611320e6929494bc46459892a561666b852ab226435cab24c12625525166b38cb86a8a21d4464933425644c8a523e5051d05255912a464b9179166204cd1922328ea2e093334e1))))))
(br 99
(br 95
(k 8 29 0x98861d43182544ad94724a5ec51d632aa68cba88c8931434c45ca7624aac9735b4a985ca7e15e19ca18f60c624c650b95044653509b1464943e945286958988a61a310d58cb90fa4fd2f12512b2c69887b26a6ecd692f27e5d52307114651c9b87d2e650c9792325621c2ecb90ea2044ac993340d54fd6d26a5149289d9411494fc988532b6b18579414dc23457c65125564a097519a2eac8a8624a2da9a8592628c85789b13c4fc7b0495492624dc7d286326bca468e8e1)
(k 8 31 0x27e4c53b2861f448cd70ce504a291d0be1625184996e2622dd3715e107146214918d74648f89b1712e4474af112594a28d50fa254a188ca621769b8b73343347513219a232988991ae1d48e95528ac88a29823848d24a1312e416e4ecaf94d1952cd190fa204474b90ea4c4cd04e9269181f49328c6a8518d52b44bc9916f254234c11c24b86695d2e24fcb993b28e4bc9591f15e4745897b28658c51935564232434569622244281b451a7e1628c87b12e2cc46468a461626ba3a10e398234b129a1d4af13619756448d431262349504fd1913a554a3aea644579434ec2c435c9d25626d450a330427e344609615648ca62384ab))
(br 93
(k 8 24 0x13112b16f0954c43296322e5c97e18251caa90716625c708d719a2e62f6648ad1823448692b13635c70a6e26e5d54316920ea08204688ad30e50ca784da8e5f8cd10d2547093158d250c10cd4dd5712b12e434a309597e2dc429751923353f04ad312f24351112b25c4acb10862b4a48652da2cc8b95719a5a8505254d42d4214a187b2fc1cd3111e2c49a92503e9664fcc90b527e4d43a9952a24ecb1a1a8e886860ae6978958a39871ae20e5192b58c5b9171076ec3d8970b9162334bc90d24a5d4aa8b19aea8831892a2e1946687328e5782caa993716a494baaf62aa83b5a2de2b45a8c90648cd544b12cc2c41365fac6126668a30f654ca092b11e3384359112eab82c4cd26e11e4357527617c6486688f192488af1c22dca39354fc2e49889da1a1dc5b88f1ae4dc709171732cd2f464494e9)
(br 87
(br 183
(k 8 29 0x709733669b93b2a650c558d119212e5f8c10c118c3249b8ab2c445d074945cc8f96a2c651523092ad248c8b97b1ec514868cd13e21c8f8b522e53ca30c10d12c42b2aa92a514344cd07a3248688d16a98850c9193b0f65b48f8ad1a2c897535a53cb18a9ab22b2488734444dca18a319aab8928bf27e41c91a822825d48ba6a05ba7eb185b356684d787b2d256c1183317268cc99072aa0c6a99231460f62fc488d14c4254b32ae3845546a8952824d42d4b91a26689890d1662acc88c911e5547087b1a2398b9963166322989ae8c88c95b16625c8f94526a524a18c12aa4fce9)
(k 8 32 0x51d491aa5fcbc97d122326b69612ae17e6897113b5ec1234956347cae8b329a56c494ab9492a628cad9430f62cd550bf1a25688f97215f2fd0d125276838a3a9e2865cca9a6e24650466a6a2a68b82c45f97b3165949a9550975d41da7648c8f8ba9aa6ec9b8b1a9e45c58ce117535c25dad1668c8355471ae2dca99432ee41ca78d128a554d68668b1494ac911246988bc83e90e10e8694910d5dca788f0d54c418d9f16e1064b8731315644c5430b12ea8f95716628255ccd0cd4dd1d0cf858aae8c94f1634eca4943106554e90e123a25c8383b26e1f4ac8b09534c45dcbf1c520e25cabac62322ccb1a6a141166439372c68f8ba898a22a388e85f8ad29247d372c655cb48d11464d4a79551c25854311d0bca3a58ca38d55d52308ca6a594aa93716a1b46887d2821aa4b8951c22644099a19a1065896e3a53f))
(br 159
(k 8 24 0xb311f5642c82e5632a610c5985c97720e55c2e55928c5d47d0b52ca53d371928e85192a13b25c8ca5608ea6eac9531190d52b25c93128c56467192488478d11722d4989622562325049594612e59a5e23e918b68c58b35c4b288ea622e2a08c9a6e16e2c841aaa2641946d0b6aea584bc9652825555d0fa1aa4a84e9a2204cd09706692e4bd1926e54ca39c217e2468ea8621a29a0ea5c8ab26219ab89530a99725053b0d2262488cfac629aab8ba9c251d19086972ac8232b19692925c8911923852f1535941724dd194ac445430d117253c418911322aca0943192565350e148c2b29b8b535e28cc395728248c4dc918b90be1dc558872824ecacb6a19ae2891aca2ca839470910b321ca08972c641c519231235e4344cd28eba88f96d29e50cc3931292292869652ae51c64b2a8e8fe12e274e9)
(k 7 25 0x4bc748888a3941246524868870ee25c478b323e5ed1d05694929e50c9a8bf2aeb1aaa3727092b22e518b88d516a26ca9963322254568ab0862622fc4747513a18c558871775d48b84b88d17e1cc224d5334a316312e708a8a7619a4d4d70d73a51911903e8194bf48c8f92b28655d6315a2acac94f0ab5144b8b322e518c90a33849d8709ae21a988e949425e4346893128c589171924dc9a8e92b24ecc1)))))))))))
(br 131
(br 145
(br 147
(br 72
(k 8 29 0x419622641444c89d07e638d512a52c358cd01f926568b89464bc3a825e4995a6792d08d28426c5b0cf19c6f8588a313a2e4a28851aa0fca58950a318cca92f0d63b84987525c4f4468cd4a4204a88d113a4dc2c8509372324f4979261423c8891724c42b42b53d1a252c44931172a2868a5a1d4204689311543589521c164468792325e49989d2524b46f93112a1ac4088914231ca509d30a2241d8551195946a89710a554ca89914a4f81d4a3106106508671be31c27c5292e21426ca28d110e94841962608594931aa27cc9031a7a2ce25aa593e32418cb10d12642664cb5613d12a9d8fe1024f45c86514419c2a835b1a5141ad2d2e61fc870b12966a81a441a7a2843598d4a4464418a113e5188c93932a2344a8a525a10eb39111aa4a4038b3a6617c3d8755bcaf)
(br 160
(k 8 27 0x2ce2c69e81288cb225748892d5345341b16a30409c31a7628a1fcbf03fb8646c5f8a51bebb817e1e53b34e2149326216aa68a51aa2884d8a51622fc288f619727d4b11b1724b424c970f22d46084d84a8b12e45291b2963181b0b11445714516a29a4749c9722946f84698e3045f87e2320a35545a8a55e458ca5b1a32e24da71d42c42d4a51ac6449e85ca96d582e4989710d24e4aa87d2224745a8fe514af0a126228a969115bc4c44655517e59c3e9454cc2545f84295a5c42ba98aaa6349c9454a41645f8852ee28c6152912a252aa85c912266a28b1b1a232a589e8a323224ce996f322554b9a3629228ca28c8ae659cb121c5346a9392224c4a2a5e08609b554a325a296a286d04319c4a81fd6328a2fc9c91d2e426c3394a1464748512d0b25a8514a335646c9694b13c2b4418b528a1f46491d0d62d8a28d54bccf)
(br 204
(k 8 23 0x10e10e634b114652c668438d610e34e5897e32e318578fe5dc2c44a8ae0fe4984d99e182428a287b13a25c4c8d688521c434552362323f85b1be2b62c4a30d508692929a4a8949aa1aa8c872142a2868a5a5785152d0394a4b1857126464bc94a2aa294c103912a264609634442fccf27c24cc70bf14d25c5c4a111a13a679720bf1fc2763444e9626ac21da732a2244c8499464646513e2941942e49325c28a10eaab564ecaf0a313b24c5f8329722bc8d0a3059194cf1971ecbca3a11d07e37c8325a164338870b628c4b87914214a6088e9332bc474cf0bf3549789e1624742d97910a5349e89505faaa2aa5788521a8c8589424b42541f4d54a4c9)
(br 61
(k 8 23 0x6394b1be2ce33857b0e16c2bc4325e2963f8998872724a4cf92f2a6d588c99a17e35899ade24c8e819294aa266c6389d222514668669451191424448693d2963355118e0ea5244a9514c42bd3b1a72c4a6aaa28a4f58705682196231d5528a9c8978bf2764e49e8b1475db1112662968c94a2b62964c4bf2de2549e9ab27231c5289f2225c52d11d1454e4b894b1aa27cb918d1624e48e8c906727c4b4c69192740dc7d18b21c59d29057b1a3345b1bf2326a8a512d1296acb90219362b8c6ade0fe1d44c84d8ca2b6a28a49aa2944a86b151274418572de2a85f8a51924b46396f0552e458b2e0b915aa58c714a21acb96f0ec1548e89b24c16c5f8af2ce2945893b5cc4c46389717e59c5687112a3245c50d09715e3343596717e54c2c49f14a1f4988b9272325511315fc465874cdc5)
(br 79
(k 1 0 0x0)
(br 87
(k 6 24 0x2ce0271fc56c969112524e4ae9af29e5244490e27a0387d0138fe66843ace2ce2d8439460a6d5858a663289b09e93b2664446552c1621fc408a594228c6510c13218c418a37142493321a204a987f37e3546b)
(br 50
(br 215
(k 7 24 0x59ca9858d1d1634eca99452960876445194b0ad4bd0d14b2768c83f9922ce9c8a2a664a549053067a1a5148c95314b4bc9b2de19e518a5897a329984447f14603cbf19528a9c88c94a17ed58a2a5a0fe948b3a362961fc5b03fa7659d1d09b3346f82189331d551651915c44c8cf25257537)
(k 8 23 0x554a89264b4555391aa0eaa4843a3210e3584396225a2b4a113d26413d2fc428a324ca991b12f27a59cb91aa2646384396a2c51d03e8792b421cb111a16c4b8990ad28c6549d94b11a5c5190870fc1f4c7087232544a596a10e198468a325e61c8d9190d22768e89615a60a1a093274aa93d2320a11fcad14a11a60879049a766a8830c72c42c4519323185451d25e254285192722c44c99217e15a2fc6088528a3495319a94820c970b190e4f4648792364b4930c93049c824c4f2e2334b50c610e588438ea1824c84c8b516c1fc771be11a63856a522b8a28474a15244697125a52c3489927a20c2e2568e2136608a4972292688950bf1728892906717224d190a3195434b50a309e4744d94a1262fc5085b324cf))
(k 6 20 0x16f21c20c8695323a0b66487910235458977236b38df1531dc5dc26ccf52c474bf155266d382d8499469784998e25e21ccd))))))))
(br 111
(k 7 22 0x95274244a893b12a5689492d13a28c3782d0821f4929425e4a58c703e93e4ac56859252474bc972172255310cd081142578988912e4258a315a05a4f84e8f219a4284598e2a28e96213a3349492d2964f44b8b9272194a085092218c4cc9c8f62b427d1d06e4ecb31371220f25c4408951425892628e33457848a625e46384f962162958ad048a629e91d11a5288e93b2e24b4ae9292964f4c9)
(br 141
(br 102
(k 7 18 0xdccc91d2a23548c828c832cc1425c9190d63384cc0bd6f20c219311192344f9620de091464b12722641ad1d22e2b63185f13c17226c2948b244790588f21d4bb88d0afaa28e8832de13c99929276c180dc870ce1ac3189908d56c8c84f16c27a4188e9192523295b15307d1ac9f046b063a84748713c2353909f45caf08313210c4c44586f2324698e0b120c4d8793565bc318cc90e27c57051a3221c5093112a4e4b5)
(br 66
(k 6 25 0x3064183e9268e96252c518c910e5849c85888a0c65683694a2042c4d1058a628c88e8b221a46856a521023c84889f3044e48c96a254434508a516a31c9b)
(br 48
(k 7 19 0x4c452858d252bc648ad16a2c454cc28a529e8c892a3a1312948e9a21414b4c395f22e3245691960c0f24f9722829486489514b1426a93d12615e4c9451a215e5185195a31c2bc9b0811a25881487923a1bc638650d5244a50b13044c48c972c08296634834c4a98c0a8a13c5a8a595a194649972b62beaa91d43430215e09243aaa2953119206521a579222e460ccf15a4e56f)
(k 8 30 0x28260d5513316257857b2a262c085898215e3a8c0a1a2b420c33c57a32304545250b19852d29da820951a228460c9d079264af16257c458a309e15e4646490e31c284649820ea4d86386b1bc30ac194a182218b78588fe2b85999e98853d410cf464ad0aaa623548d086b5633cb28c711a2c4ad92515aa2a9627a10e57a524742bc2744653b0e2204b119e2641b4c10af4b44f8638de4f42bd4511928c948d10588596b4989711a256d1d03e906514ad13123a23a4c44e95521c588952353906a88708b29460caf2b6a58cf0af5bc49852a8225aa291d2d40ea468a30488de28ca12721663284c4915bc5288c95a2625a8a0a3a4a4b9))))
(br 153
(br 152
(br 134
(k 7 19 0x6b5991720952e4a2b8a2cc52c9d9511366a848ac61aa9e84898207a694a881913a122159622d426c8514b09158ddb0af09158c4294716a0f5af12512e304c90589922785c49131c2bc3554b0c913cae8c110a2e251cb31722d5830b888d2442444d16a4a4a3)
(k 8 27 0x7b0509aa594b189293e578598763045a8418af13c4b4c90d509295e3349f1263244384f25c1dc2fc5a9aa1aa18b4b49f27a5786a89e24858d255142bc6a92213a9b8514af2c449422c4f0f62b8418af0ea6385794709e244678cd54c1d57128213e294b19472e433c4f95d11a19c8b84b0de24cb887512518e488b909313ea08419625183555d09f3042de4386094128c2926a96f3355517f5346b5450832a2c885bd5527631c264af2fc2a22549f29a5c85789b07b13a668911822e4a6a8e15e64a521622de3d93b4e415e33437aaa5442bd5315315e4f93718331c2cc91051b06b285f9721aa58845a8e12e648cfa7210a2559117f14f2feaa8d552c2549c8c74f519))
(br 134
(k 6 18 0xc08a4aaa2b53b0b92aa4d8aa93e5a44898b28e12ea889d98e12eb18b3a521aa54c979692c24655d0cf2145196f)
(br 140
(k 7 22 0x554a5850ac20ea598588bf4945553d4ec274912de54cae8baa52272091162585ad554b79170af574a99713344bc9498709d15519a4f44295d2957f19235852c53ccd5545995d272138668b127a9b86a8a52824ecb293d16227d630579254ec9e894a9e2082ccb115a2bcc998e0af2349491719e3545b0204a153ca30c5aca2d45693919a1d4b9)
(k 8 23 0x2857f2c24f84da8e62c4a8c71632fe31c58d613442bc91282149515710a59a55053b13b2822c6a294f14f28abfa7a0cd142265510cd21cbf8cf28e514b894d0d54ed550d15bc5bcc915119a07b09158c9f2bc6789305090e2144996214a59cb297512a568a2afa14f296579453542a2578ce10e25d37049a5e3344c91616154415e4fac633d691832fc58c355474ec1ec308dc92e1aa588aa97e2b4428a4ac215c9db5229229ab198e1492bcc92de9281ec354b92a6668624af28226487141172ba8a30d509127c3d9990cf4eca09a32cc2824398228e5f8458971a25fc5195a08b51d810cd5340fa244cd1166a43c8a12fa3045696b2de5d45fa4a28e334850cd091282334e8a76605710a50a52bc468508af2fc388c10cd344568a4972a283e8bf15a304c09af17228c5146f33a2ccc702a95e64a5225224a9d8b09925043448d1722d539))))
(br 148
(k 5 16 0x334b089b282304a28b91aa294d58a353c5155b4b486931)
(br 134
(k 1 0 0x0)
(br 156
(k 8 24 0x1a22bc249ad31252458458d6528e534b898925e19a12e489729684c45c92227c379c322e1257713154c4c5191252922144a92b25e51cc39c312622c7b14b5f4205450970b184589720d312564e8bf2ea2045aa2209710a0e4a492519a9883da8a2b86789895e2794102548d28a668ca068a8a1664e89f28216a5c9460ca4c8cf32e8e84a9551325746b4aa8cd58d3709119a1225789b14623a2c55b2322cc0c63f9061824b84ca9a57c2bcb892529a2549887b326218334b115c171244b132a5bca689524c4746683aa5a28c474b112e464599726382ceb0859d6120ca499717d2b4b8a9632e598469792c62ccb90b333c504b51922c24983d89d17264ca89492ba63c8b92b25cad8a49255153b)
(br 99
(k 5 12 0x2e4912561328e89708d3044ac570af08d304a507b20c6a8b787f172294b305c9462cc93)
(br 165
(k 8 22 0x305310b503316a4b88d0f6354a78439661aa9892f12a528194a395b2ca584a6a8a2743f8954ac25cbf1310815043189925e2fca314f1aa2fc9f12b06893e1eca786f14a1944092e1065a827c9d28cb88a4a8a244cd0cb88d2be13e669832de05667ac628a61c4b89d25e5dc22c7f2ce6ec9b0b512e4bc2e8be1361e8b30952624885290e51ca78a30914ecb909b324052922439313065356f37e45c9d8235312765f4a894151ce198b2922923a8990592626a86a97209d20c45cd503d1425c89709d1aa358a7ab622e2cc2747f5149f0d5324af)
(k 7 19 0xb514a10e13e4b8631653344c8418f6578c909599a5f84c8668b0ac657a6211a5153b0a11a28e84e83284189325c8e8b3147575630f62d4a4afa14509f334b79770de33c958b5126b192f192c3810e4089f2bc9892f3042b8b78dc93e25cc697719245cc994523a4ec6354735404d94a5183a91ab18b509f2fcaf92f0634ec3545199a12e2443d89d22c5bd2b0d52f24f452911292a397214f0bc4f))))))))))
(br 141
(br 100
(br 142
(k 7 24 0xa0966554a888d2b245c4c98313a2d45684196e26e5789f8b62aa1229e8e66bc1265bb0e0d6282598b52d2a984889fa4ab985b93627a10e4091721a21a988938b258872a5a1622ccb29592824a43944950d4e4605551362625d8b515a37d5f)
(k 8 28 0x2cc21c9982c89510e4d843b360de9b8235335cc0d24396610e11a3f86f12239843a522146f824cb12ed3b13327c2aa284428e50de254910af1f42bd595040af0d64cc4986f21cb99590ce136b38852ae37d3b03e11cc385b14b4dc95857a5a0fe5dac615e22e4184f10d0d63184309b4cc4f9290de04f4ec3189121c598932dc1024a886aa621ccf033ac654d5f0a58b21143c83786789d26c9512527c2555313b2c42d42749509b4b45c4af13e57c4f49caca6b51913b25a3683993b2a6354e50951768b8a996335a4fcbe8cf13e61cab843936296af9332de2aeb49592ca2ec9ba1a27a10e678b32a66049c8e50d524a2d43c8e54354d09b4ac2cc555714a53105893715164c9892d24c4f8c104395a679731532d494821d3b19e4a4910630b18c60cc9e9310b626c41a96578418932ed27))
(br 140
(br 157
(k 8 22 0xb195e122604c58a510d2b45c8df272498595734cc20c589394c42bc3f8df09127a378c71392c493aaa1372be55cc70fe58c5a97612257c5c85caea59820ca513a2e4588ad1224fc3f85791aa58418bb16a21456852a962e4a102541f97612a568b124c6f94b60c4cc5889d11a244bb81b08315c4d9831724e4cd0cd0360b22e2aa96915562c988b91774f45cd8f22c379a3020d7709e1ac7308d31d8306b17286858a7e336a7835aa61064384b4834cc2842b96627a4996e12a2e45993116e2745089126e2ea2e45a8650f226cc18692ec938508229221cc5cc7924e26c46a9604a976ba8a64cccf)
(k 8 20 0x9f2664b49e9530bb14631c5983f8a0976588a58bb1cc27c8735a6442ec5888719e2d4b90cf2a69e8a58853949c8a593d1462c25c8bb16231c4a8cf24531054531126a993d49c0cea98733342d40aea68319aa1244ea62154638bb1462cc5684544f5411cc5d84f1464b43389f2942c4910988912dc4990e1269390619a27a4cc9f941142b8975146106598bb15a49c67a5216e5ccc79370c7aa6cd9971535bc938730b795b2dd631461532dc3316f18c58c871764ccaf))
(br 90
(k 7 22 0x46849abe55ccd93725a45cb4a76224508a88712d2224508bb49c6784e5512e45454f0d52944ec438e50795b45549d99e25a8b93f0bb4e42952b4c42962c51714a554c1a2a1061ca9d89d9122145d89316228c4c44d8b125433c95a4e2bc569392aa63cb693f5042249889d94d2dc5c99a1154e44e54154c21c3784555514a498b313d2aa6789c8e61ca51824ca3162a985b8aaa7a6682953745d1d)
(br 80
(br 150
(k 8 25 0xb729e55c6a8af8b7072a7658d6124a56ca7a82534938c19632de2ecbb8b72ae454adab22622c63191530664cb482bab249ccf13b4cc09f2e55924c26e4cd3b2c65ccad97924a53c614b929aba8c186153b21c5657768c33c3289326669cc898315e24452d411aaa88266ac9514ecb791519ebd8398a79155651d11d28c2941aa9dab23448ea5228a5345d83c94d28aa589514637c93a560cba765989925628c578bb3344ec3345b93320c218bb1263942b89da3a0cc2d9870b752ca895f13e28d6715929a53c5dccd2fe19a624b2881514c182bc9f5445151d0cd1643344a8de37c2e4234d1336a58468871223348e8ca15eba859d314541722dd713545352912b49517)
(k 8 29 0xc185790d3665bc439270cd45c24e9294a21a6347288d4ec9fab2126688b296923ab18595590cd474a297b1beaa886866a3a3984ed0d1594947289f2e251433c72a3a306a6a6213149472891172234b995922eb0898a6623a5dc99a2a23a2ecd387316e454b78af29653c2dcc189f1712c45d8ac94b2cc4744f95e0e6488645536cd312b613158cad85d2b25fcb096528a5444f96f0f225454cad96f28ad294b4ac24a678b112552c3988349c52cb192b2e255449867a4e15554d912eaa6824a5baee60c4f90e4fc33c4c4951629b82dd1d13e56cb294d11d5544a95927e0b1474cc93f182c18598e613e495531852b4605450b13444c54b0395bcb0abe2629984c58512a19e9395b26e4ac408e527e5c4af9722aa2c647458d4b0c796e7288e9765ccaaa4a262b896527e07446951172126939334ec6fa8211d5d529))
(k 7 24 0x4d84c96e988a08a58b7344a51311644f46527214a9485292a2622dc8703a85da6219c8a9575c4bd92b0ca614528631022544e85ba2e28ccd09b0bb4ed2704f9762951d0992662744097324e1ac3194112a304518a531c4f4528932241e461c9393e474949610b22764a93913921c6888e93a2666686396e19a1f44389d1ccb90bb2760bcaa88123a56c3f89f13d28caf)))))
(br 153
(br 140
(br 152
(br 139
(k 5 9 0x2e4b289c96a6c4334a987321421c3354735427ca394a3626485f8af2725c561)
(br 157
(k 7 22 0x5a9aa54c578a11922745289500e17e2a8a98d5224604cf1531aa272678890d54b4a7a960cf54c6f14758c665410910b196e4b9411929f8355552d253c4495110a51c3794b0c943420c9d1722449c90e0731765044593910e25c9f97e2449316927a4b5650b721a1725f8b19aa24c4299127a37cb1)
(k 8 23 0x1124d89109f16a3243d89b2962dc26cbf29ea98af04f9aa6692d14b6e467c9498313a49c6a98f29e1c4cf1830b74a496b4e1aa9e8a58c199e438b5aca4e42e2b69410b73944e8c19aa1855c42bccd18358c5190d0d24fc28d411728a8b8bae09d21c5c475372aa82754b1724e44f8459aa4545d8a321a53ccf0bb13a2e486b5e30ad38554bf30a28d290d52965445ca5a1aa2dc306b189d2aa5f866a5233c2fca329ebe89b84397eb2a8e0b927ea382bd3729660c8712627c2093d2a658814443460cd521c4a97d19e28ca98508b91ca28c868952fc2fd2951ccf9270874fca78c1b8617e498cf92e17eb28c730e4f595)))
(br 147
(k 7 20 0xc09954341ec1edad162aa88684e881162324d521c354cf2c61aa5c8aaa829d98913b13b52ca78b906b3355310d2aa2d25f94114a0f66696f1552826a8b22822c4be8bf1461046694219ece89e93e2aa67cdd8c912664451a5206aa962fd3b09d33c25c4b1720bf4eca129e674c789f146b28284bf2721641d851252394528931552b45d81398e17e868528d62765884f8bb2e424c588ad2452f)
(br 102
(k 8 26 0x6884e8e29d95114231d550755acce9a916206aa7637cc296f5545a8b917e54c9b95d51c4ed5714725a8a81446a8bf5552f0a56bc2dc9112d12d2aa9d9760af4ec5fa7227260c2fc830b6674c58bb0b70d44897113e55ca3ac613a4a4a992f1222fd6d03a89d14a1aab68a3142aa89f0c72444ecbb2726244bd6313b2c42088e1622844a89131228c2852914f54c2d8a393e4bc4ec3a8af12a2744f92e13b354b51762aa9c85b94b2a6284638975bcb31551390b30752dc5f86f1622fe9c83aa7e55d550b12442fcbb4ec54c9f1ac4e44f82cd6d62d17)
(k 8 25 0xa13125c8a8b2a6b41a9a11a24dcb296f15d24c9f98f2a631c338d50465c42c95512f4a43585cca593f11a12697892a5aaa84b859a96b885990e10e0b2569aa16a4e8b989758c31cb10d51552cd3d0d5162a38508278ad176978811064f44a8b50d52c455493093162284870bb0731bc928413a231c4497e19e21c2fc6f34e25c41a1a4d8b98b684389d1949296528255d4b1812845f843841322b48c9aea0d5194950aa9473554f1af0ea25810e6aa9631cb30834f421c2755512a6449e93921a12c1aa438a12c41a4bf087272598bb1bed695e2960cc378970a12445f96d27a0972ecb52721423a84b8b50bf1d4b285d4341d4ad1730712b4d52e53b))))
(br 138
(br 95
(k 7 17 0xb71762b45889f12645cb998f1470332845689313e2dc6790e1aa9694d0a12924c4949830a3ab29685b8d10424e456a8216e54d6313124c21c4f89307d1cc8b95333c296a3a1a5c8868a2a829782bd4149c16e19e2b9365349798f15a2bd55098a8e25e4f96312f16a284b286d18eaa92b13163c9c94909f3444fd5312d06f4c468a2e11a1364f8992dccd)
(k 8 28 0x4d90e45cb08334b98d50cd5d4588a32b245c20c6f1a31ed47284b685c8a12dc4b5c314961c27d6b08b99aa28172a39372529699e15e0b92849b9614b4589892d2594b599f2da53ca48b5a8aa589884f99aa98a49595349c845c19aa5a9226294a6e272ba9812ce28c3354f0f624cac96325c1a2b0a5e49c1724bcb995b2e24a46391a584194678b09720f2296a3a621722bcb70cf1832e52f0871444c4ac9a71cca6851d3112e2dc979754a4252978b92929385b8b912733c5894d252a994228a4c537272a08a086a94254c8699513214b515171414e4589830cd58c3552d12a19e1724dc6a8cd0cd25a388b3acaa389516215e8689ba2e9885056724c5254d0cd2ce4c4a5a9e19e938b08cd4bcb5))
(br 160
(k 5 19 0xbb1a25086889b2b42b4c91292bc729630ad2e417e94a7225e6392b30e2529b8b51625649e94b)
(br 134
(k 8 28 0x14b4c45442e5372fcc093b05c97e568a3ac22967297f0650654953911714552c9704c5174dd8705249b10e9daaa09b4ed6312513b08d21d4b27e10eaa8a5b0258d7d0588d52bcc488d2c627c4998319e5ad7308b8b928ea293f2d633cc09552c6b48aa9670c14e42fcbb2ea5ccb48ad3126045189f4a42e4aaa5e03f029243939194a697109e55d3b0591ecdb863a5210d552d24dc5456b1296cc5189f0870f64a450a5e19e5c8a5a625fa4e3320ad18233d5509b2ecb5a4e0bb4ecb126e24e98826d2f5a44c57109da965a56112725e4ec4ed250aa4fcb98988bf12a4fcba8b268c37a521aa8b99222e4dc9d9272ca5549785792f4a4284b9131544a29221474ec4bc1455253b0aaaa96919e54cb5a4e2725c89db3255cc19371274c4b5)
(br 92
(k 7 25 0x12a5144c5592e656ca4aca1d45692b0acac2c4898a7a0a14c4a39665b45852915d25a6aa2e1aa0e69694f2c65d44393d1666784996a13127a5b4b995b15a524aca2e9d8b093d13652cc5aa60d512d514c084fab228a9e9293125b51719e63c4b53b15a394b196b2a6b393916213b4b52f)
(br 77
(k 8 28 0x588395254dc568a318519a54cb696112a574b89495644b8649c302ba4a9892d18e1ca5bbae0ac94f134ab9672ca49ce987b1265ac67a4aa889ba8a24a9e82c53b28e9c8938cd19e4ece18a328e4b52912d4bc20c9bb5e17649cc597525e594ae94d28e5845085d8caa5e1769486710628aa385d99e584728a313e2625b84ed314e55512f28e9684f8bb334252939474dc25213d551c45a4968cd2e220c9c84593e28c8912d2bc4b53d02852f2aeaa9372da33cb293b1821f45894d10e154448b25f89792d1272a65ec9682da62614a4aaa1594bd451ca5fc4953d2e24e58702ec57897255311821c4448ad2c224a5089696e51425a3d93718227c678da28e408a392d16451ca98bf27233c968c712e2b4a793b544ae8648b15245243a94713e2ecbd95d2729789d9ca4f4bf97152c2544b8bf26261c588a31124f4a591a17e19d4953729619aa398311a324e09af262958b5)
(br 146
(k 8 21 0x439470979762dc4199a2fc4c8a88b72925793931e4a452ca2ad62c410e264a129a28e668974dc49812c5b9951462c49494215e5f9392d224d311392962fc5882dd55284488ad256146b19450f624c97aa61ca10625d31063caf1ec2b8e516e5f859d2d4bc2fc6f2524e42bd531262c53b0a68a5a5e31d5549c2743049b94a4aca99272721cccf06aa7660c5d8b313e2dcb095328e61452c525552da58c3b85929a54409d524b14c43552714727caf09115a2ec5992a28e12a98a6e1492bd290914bcc9)
(k 8 31 0x2c24f4c796b2a652a8a4ec588bf06894945c9d95318e2c4af12d2c24f56929e2ce51c5953717628c5f88518e2c53125e057a2e25458a62648939475cc4bcb5022e9b8b2614a98854c4ac8968de5ccad94f2922629d84c5175b41bd3d18e2c45a8832c24bccd12d027d714b55952c4a4b495a306544a68c5aae51cb5898a7613e5f8ad2b65245152910a6045896d24e2bc334b512d4bcb995329ebf8e52c62529c85892f19e2445294928a61ca58ad27a4c49baaa09b91a5bcb994b0d21ecc095129a5b5173123549e9392523245898f2a65ac4f8cf117292584b68d118e2ec588ad27a2dc6793931e5ac5f2c65552b))))))))
(br 149
(br 152
(k 7 26 0x1ca13f4ec69cb0ac655c4a89f19a1ec2eccf05b98e41849ade51d2d1be2c69c8c1a962be518aaaa61be2a64b45b8a32e433cd518e24d1519551437c31c9f94b1112dc6f8cd4b43d93928a54c9d0bb2824fcb58a99a72d6296b097b2a29793b28a37c4e94d2be5084991534664ca592d49c37d2908ea5a648a393b3663246cc324bb24c8e9151aa54d17)
(br 80
(k 8 26 0x52834649a761ec12a679711725354149c5894b0de1224f95f13b2dc33d8328e3349782e437d3b2924bc6a8e651517027d4b13b564b7895122305272c24bc45ccd16ea9833d2516a264378b125e519290a30a4a8a4944d94d1ccaa93f16e20c5289112619a45c51a5a4dc565271374a51503d85caa619e9b95713222c2197e27ca39170cf2dcc18bb0ba0bb24cb189da4e9688b99a4fc3348325e17e588344a894110a5f8ad16a3345c9713062c44c93f25e51824c398d52b2a48d397e4fc938a314954c97a2a1774dd5f0bf4a51d)
(br 90
(k 5 15 0xa98544aaa3a2c4a593d272445791554bcaf8b70894b466917)
(br 170
(k 7 20 0xad16224e4e46a95318e1bc568b725e09514a96a229d91525216249d1d09ba4a4554509688d2dccd0cf28c2dc4f8514d122a5bca994d1823e8cf0d24bc345392824f44ec668cf49c335290d544419e3e8a313a1bc49cb112727c3d98316e4bc949151253349b15319a49426cc713a5bc6a94125258427c47254bf)
(k 8 22 0x14a24c588d50c65689c91d22a3343228a8d5144454792be5c8528d16742dc890890731352d0a511a418e694158425a5ba4a24a6482a2304a494d0b945d2d1494542a296a4a23aafaf24e44b5110ca222294a29275bc4949391d34a6a89caa62729485f8b8a3a23a88872a7622a979af09690625e3792e0cd5cd171b925a3284b4ac91724a5357912a55ca893f1624a49c92654c5e4a296327a474929516942768888e99e4e4a6a4e9b8968e511d514a594d15f17e24456a4a5bc6a872aa624a9c85f92d44494a8223a15118292a4e3942c4d50bb45cb792912a648fa0b92debc89692633c505530bc97e938c725e4a4a3)))))
(br 165
(br 89
(k 8 28 0x176929110bb4645b8e513e37c6381cc8a94a25c9f8b10f64ec6f87f0b14345152d0509224e84893e28e3784198e13e6aa6225a1ca8699228a2dc4f95925e6344e8df45c3544b48c83d9429d81aaa390e868968d545c24ac193e5ac6385a91745445d530a3a5a2b28b931222a282e93128212d4ec8725caf013c4b9763052d28222eac83a94d0fa3043889d11257c2e93b16e4f53128a4348886092d21c1d4b51461aa9f8b10cf12d27c911be0b5a325b9ca16a33c6f0b71ca2ec3aa725c825cd5040a2e1769794727c25d150e22c415e3f86d112214b189692e1bc1b8872761cc5188b15f22a418b127e37c27c9113a5085c88310a27c5889c93a5b88a8bb2d4cd)
(br 81
(k 7 19 0x10d27c4684196a9887d2822040c696915514ac88697e1625088ca4aa384fc6f05fa8aae8812921629289ca1a2325682f9769783784f97e2845a8330c626cb78af54c13d51c9794919a968bb0d660c1f5392a643421d252328b812227c408c728a54d2f32e3183337e2d4a09772e200b18c7f49c2849695f33660c9c9472de53cb091112d2743069797e2325289396a45ccf)
(br 65
(br 185
(k 7 27 0x2325054704645728e6549c9414b4be846a6e1fca29af30a564284e517e9d96b13b54c232aaa2229e0af4e53b2a65ad6712514224a9b99d1a2554b684f97e324b58fa0e61aa4fa2a0aa9630b61cc570fe2bd9718e5c4d59411769384ed372c20f2458631aa1ecb798328e274a989f17e4e43f99e0bea8e57a2e10e4e4b58570de4544f9171275150d)
(k 8 30 0xe519d4b46699f27e16c18d6f2d626c4dc971be4540d64dc5fc734ec2649b94d2da664d99452ecd596f14551c0c6a3a2a262b596e2624ed0d29e1222623554712527e4dc12a07e929aa1aab2866a322642848111a03e3d89f8c651c5d87f11131c3557d0972752d4ecb589b89b88751d1513b27e31c2b298aee5ac3f93d43583092887065294494e50fe9d82dc6351c4dd6b21a53c5708b21a464c99150ae31c3f93728e3782bd631830a395e445371326a88114715ca094f1be25c9f12d2324452713b05f9274ed63127324198630f65acb7845a8e2da9c85b9222c6355152222c65a89da3221ccf0a48652329d947332514b396121a53c4fabe24a4645b81b05552719261c9eb2e27c9b8d65c4af89da7e27e8a86f21a276988b89416ac26e27d31232c18579411fcb785785b8cd0e68a8df51c2bc7296a24e2fccf54c2ec25a4453b29e464b78bb2bc6f96721a22d17))
(br 139
(k 5 18 0x4e432e51d394ec0a39723993b29225c97ae60bf22c96a726344b5835646485087b53c4e49f1255146f8bb)
(br 57
(br 185
(k 7 22 0x4b84a8a515a5bca995928a51d551922fca09370fa24a7284a8b89ca888bc97212f5543ea2a1761f4a495928a50421d1515a3244eca894d2b2515372a624a4ece50bb334a10b9232678325252a22448ca1a27612e1ec6795a15c15cc10ad5dc4c85f96a0f65d85088d2e44eca50cf1721989698e06a90e2995e2baa082da3d99310e9dae215e33c7d0cf54d27)
(k 8 33 0x130c917e2a62327292e53c9683a8b52b66684b8cd21c458bb4bc578a9a4e2ee24e093a1a3249297914243891282574639612a61bd6306f394c5835abecb95729e1ca9b81fd276fc2fc8c9274bc5fcb18a1514346728b5192465311854b425eae95321a465831852225da760888928b8a3225a8890e2eca9a764356322a0cd93046872aa6988cd15a5148893b0468c69685049b96ec18a996a1dc4ecbf2ae0ea3f87292d32421c458de4bc514bb0e50cc2dc7b51c2ec1722d45293958c8d16e64ca389d22221c4548b1ca2aa568689221ec9283e992464cf))
(br 103
(k 6 16 0x26c458ad19224e5d8b1ae61bc3c9933064e4468b90328565310de13cb92924dca116e1532e454d3107615c6a97e64c4c5834548c911)
(br 49
(br 201
(k 7 24 0x9897d08d444408d506a95d24a9b85715a2c4bf95f27e37c5da7631ca9ac62ae4f892a8a2b24b49296d2e6334a2a2a13e868222464b289b0aecb8b93165f49890d22a74c218df33631c2d9952e256d6349c0874542dd1924e5acaf8c721a54d6313e2ecbf)
(k 8 26 0x3948a80f0463342b92718e57c4692f17e25e3f82bd4d25e4f48895f17e4e4c194511951c9f05796e1b84f96f26c378df058a5e1aa57ca493d2825ac9891637c408c713d1ca928ad17624a4bd450b894d30659caf93d2e49c8d51be4f88c88aae24fca493d2ca5653706f13ea984c51917e5ac6388128a3544c5412bc13e988b10bf51440899434554638811aa5f4b296b27a5c422aa38e54c48694516121a5acaf93756446553292098a2a5ca8246813eb896713157c4c8c716e5552d24a5ad1108ca5a444a9857057a321f4988c11622b45908660c8685697e1163a8509ca4bc638bb1be9d8244871ca4b44295f2a637c5d89b13e6480b11fd0d08e4549891125a06e509a303662c870d610c2d83f2e215c4d8df18e29aa98bb49d63))
(k 6 13 0x4f8ae09727c1ecbf1fc5286b18e3045dc4649f0cba9a9b95e5bc27d471192760ca5048a8911924b9451ca5b83b9270fe394b5))))))))
(br 89
(k 7 34 0xb1b2e9c9bf30654c2187d1762543d84994251c574d53265644c9550b927248a7e1cc2be5d8b7272bd8830b94dc4e5570a09765285ca7a2722442450d32410e968a112d3248c86326e2ecab91727a10caf0889724dc5793d29255c8b90d51423a9798e1aa25a5b8968f645c2b9372ae1fc5d99a1651928e8cd2c424cdf)
(br 73
(br 177
(k 8 26 0x5545d8950ca3544645c89711921d391510974b45896a28454c4899227216a504c189c8ca8e9552fcb585a89c852af25c8850e62846f1311671aa8eaae13d4b5450869495e4aa9592324b44a88749427a2c29290d10a274bf1421e42da5acbf0fe6dcdd8a13068c83f99e4445b86710e1bc9b1310b92fcb39610a8a3a5092f0bf434638a52aa2b4889ca0354b514d552221068c84085a8ca4b82b8ce1363988caae1aaa082992216a528aa84db4e55c6786708e5cc2b8732ce5d8bc8912ce5c8aaa5a17225e5298f2aa1acc711923a1952fd0d2b24456b09d1aa2e68c90d29250a4e21a21a20c910ba10e2c84b8d62945d88691d2223e8acb5e10c5e52d15722c4b4a13765d4cf8aab0617698873096af26386f12551497a6e162284df)
(br 201
(k 8 26 0x49c5c9454b4b695721a45c9492513d4744b44b4e522e4944e4284d7aaa9388691d4fc26c832fc23a5f88b90e6488e8862220e68e93d0ba10c5c88e96a56896825cbf27a8e96e0ca434a49693225844c8950ce5649491124a2b4aa91722c25a2e497244474a509b21a2845b93910e2449fa32096b22434bf33e244c193d2ec25a8e8910e62ec8b8c95d424e21cbf06610c5b91724a19c9895f11660c379750baa329f8a52c42c49397312a294464b931c1516fcaa9250b15acde8bf0d54b52726231c4b51d11112755456917514c188b08d2ecae9754dc5d49e95f14a17c2b46f18e25cdf)
(k 8 27 0x11d28443929068a3a49d2d179464358b2a1a0bb49d5507d176648588465c311669d3f04ea4eaa88ea5a2d45cc564b08874b43792f0bb22c9e917232434b911c2c48311115505aa5e33c438ca15ca89912ea8e84b29eaf87290d13a2c53102157325c444948bb2324594a0832ec9c92731c1425c9831cc4642e6b38a122e4949ea5a29eaf98b139434434c90398b1232b988b33620c5d93d31631d1d262d189b09737c25d5707924a37c4591d2aa1ac4392f12f514ab86f9274b49ea6e09d3860fc469770e62c47d0de55c2b62ed1d2be4fc45b4631c25a5d829a6e284c18e52e49e9610bb26c8b8ab8bb4948c8cfa625f8524244c08b4ab225e9689510a2c4565bd1ca93ae65d43385048ea5aab89390e2e663896a7236e458939be26db305c92f49c8c95f26e14aac8852c226cbf86729e1bc8b8df28a60c9e8c72ea2dd53)))
(br 65
(k 8 27 0x5a9ca54425cb1a5a4e49484d8cd27a464398b549c394a29273a63349c8360ae1784b86a8c9164669675cc870e52b4232939622143865788627e25cbb03f54c2ecc70b18394875849c83f03e26caf2be214a98c718c458b185716a214458bb0872b44d97e2c63787285a4d54745f8398d54b44b492b0624a4c4648b119a4e4431554349b929035a5a638c18992222d4568b121a3245097617660c868bf0ae8c96e1630812ed2d16a2728c85786e2fc8685f91619c60c730de15d470fe24e0bb26e4e49b0de136508cf96e2445152d0ce3556312d2941153112d60c8885fa5224ea98929163068c89396a0ce4399e26e2dd17)
(br 139
(k 3 5 0xc92a667ca28bb)
(br 177
(br 103
(k 5 15 0x3448725a4944889914a25a474939361caaf8b712d22c2ed110de398a1)
(k 8 31 0x5f92d2728e9493324f424e43a4a214544c9141584275311252925049895735463458a1a44449c868b912a2443393114a284ab94725a60d191194bc4646485784486a9429387d12a334bf2224c4a28ad8d197e264488d54b421d2f0bf22cab8e615e0f82aa938c915a2943e893a1a0d6588b721c5754512523a5249895121a46411977162127292544b49192622e4a290e51cbf3065083299a24e4288b2ae4bd371be31c0dc319360c12844a8ad2322645890d26e10e22cbf09691619a5298e14c338c92ae26c6f8de28a24a398c72ae19c6fabe12a2bc458b72d410d1ca22d8d35e4942c81692d17e3590e1aa5847f11d16e22c3f90d0fa2844692f06e9b82c81e26caf82e51d1bc57cc72620af4b4c792560cab92e16a12e11a25cc708d2bcb71022c43f90d24e218638729391cc889271be55c5a91925a0c6cb8ae2224748c8c70c657c3952f26e26c6f92754c306968c7137464bb))
(br 159
(k 4 11 0xb725c5286715e298df14256c6495f)
(br 111
(k 4 14 0x3357324e4c4b393d33657c9b86f2ae64c568b1)
(br 193
(k 3 5 0x96896a3a464c9957)
(br 201
(k 5 21 0x728a61911428e9252c24448697b2b225a5b97525217e5d9192a64f4669571cc988c7)
(k 8 35 0xfe015a5f9194bc2c90e06e4745a95b3245c8e6294488af03676c2b96b2ce2ecac8cd2c22c44586f5cca3821c96927172b986f16a5ec9888517e26ce508631c2bc1cc33c3f86b2fc588bb07312e23a4e51c31d750b108c0e69386612d554a690d2ea3449e9612924c4a3aba0531cd451ca1362ec6397525aa088b1276dc2ec430cf66c378f605c9451cc668c7232b98bf2dc54c54c2990d2fca78cba6e4bc1595f0de1ac6794711d24e31cb088527a4345a92f3944d8430db9412aa434bd92f394b711d22c31cac9764c5510bd91121a57c378a992e12ea0896b6eb985da3226c3344310e2d415e282569590aeb985f8f618ce18cd1222e41cd191596cc1cc8518e26c5d8bda5a10ceda4e2c42ec4889d1322d48b4e40f667c5a8c90acaa656c5a97b17217954d192fe2325a56d27a938b7043a5adb85dd9125ec586f0b9897af66dc5b8f66385d93957c732ce4c5a319714115e9c82b2be39557)))))))))))))))
(br 134
(br 145
(br 138
(br 112
(k 1 0 0x0)
(br 148
(k 5 16 0x2d64f8ad0a15545758d14d51c9a8a1a9215eb48aa8af2444d5711272ce50d3f2ea494b088b)
(k 8 31 0x3065184fcb95145989f18248428a4688724a5785797e16135c8c88b1aa4189788316a3049b88b0fa31c6a8bf534484971452aa604608b117e1682346b9252aa2e5450fc24c5a89714435db90af1ae5584845a9ae464cf0af45c232524d69252ea52c558b935c465910ce31caa8c1116a38a29191d416aa287d28e16a8c86ba426e428b2a0a315e594a9ac64d48dae21331464d4a292f58c6091b2de4d89513214b1635345357f242a497d17f136b5947121322524c0a321a92ce56955162978909671722345352f35c555790b38fab89351a9292a285ca361d5271495a424a5785342b95a26c469630995ac534b589727c1f5470438ae4184db422e4a993516314d59d690b94642b48c8c14bc5351b49cb094215635c8d8a4a4e1d4ca9b92f25a44c8c1ace45c494b0947132608a29432fcb88951554bd770b0aaa52c91)))
(br 147
(br 72
(br 151
(k 4 10 0x146468ad0ad464b38a113e304648e1)
(br 136
(k 6 18 0x6a86b35224cc28a316211435258859cad21c3c8751944a86a96f5cc2b432a3a23a1d45c87b13e26c6a85692a4b8771292342b54509b4c455519)
(k 8 24 0x3520be5445c89d4649f91732a0ad465650ab5144f4e126e10a9885592a1a918e0aa2889f0e21b4ad931172a8a6a16223a559aa08512a2aa588aaa962e42e4d5544a293f4ec4f42e555192234cf9912a65f4ae9952ca514c104e93254c52c834a42ac751450da508dc9792fe2626b8bea5219b4d57115563424d3f0ab262cc89aa3ab384a4551462344a8d531a54cae9310a12143551d17128e164989620ad5456514b1d44f4b485f1922843a94b30aa2a8614b2b44298d0a58852c40daaaa7a27c215855441a44f51912650cc29955a42c5311551d44fc9e8a88ad10a9a9851551d49d99559c1b44297115a3885892a1312ac508a8a7a214d5063074cb11fc358aaa7a1b42d89eab62545184e93e35cab04e8d51fd3b0a31d44c59515145c43058a6a6084289e9732a6a8a8a3851b)))
(br 204
(br 50
(k 6 20 0xa5945151474649470a89628c84e87d27e2344a94b32a6046a947554544b3b12232bf888a5e38456d2126a15624c4398915e2544686712e3246a96928e5fc5fa7a17e2d66aa521c22c549)
(br 39
(k 6 17 0x16b1926a8a892a1d4709310af12a33cd70d51362fc6b88e8f633cce8971643547106aa3a5144987905a1d4438e112a4c4ab05589926a1f44a9ae34e5f90a10a0ea5f942192608588d74bc35511)
(k 8 25 0x2c45589d26a1546a8c909765c35555070a3233c950fa16211a438952e4464aab521ae26290a6e1726094914b284b38644b1165484485452aa4d4a4ae613e13e58a5e29a2644288310e106d688d1421328e92f0af25c23a1d46712a10c5093e15e475112fc35c3c8b10fa214638bf1ad21c4b8264d517221d4d03697e1549528a9e84d4b111a0c64a87d0b119c438589421564b8cf1552e48e83554d0760aa558b917e2149f0b91629781aa4f8d72ac438c914220d1b131172284978c9242444a39453049b0578bf11d2e4d50990ea2e4388a14d42c48d14d5143551109f11a2e4550a11724e8950bf13e42825c853042fc9889512e10ac28649aa292a28b923a12e708a68a697e6ac4689d172578534af0aa2e5172ac51c6481d8b927c588c713d2b6579450b6998588850e12e460a5e3d8a3)))
(br 61
(br 151
(k 5 10 0x9f13647425c4397e35c52cb90b927e2d8569c218263863893136534b1)
(br 226
(k 8 23 0x296136b594504f54b48428a1569eb2670d5113b46464d47292cb9730b924c59c5554b4fc65d890ad5bc35caf0aaa9610e9f93128a35cb98c094564490a2211d44425cb935454410ab61551825146388313a35c2b94729256c6a8af2a2a5b5614d2bcc69210d23249f84c8fa51c4e8831263843389510a3568e89f83b21d4309f0422aa56c9b34e0765c97327e20c554e119327e6ac7099215e8e8e19ab35c2cac8830a964fc4a92151c1d452cd734ea68860970be568d513e32421ca11c22861e44b8c8aaa15aa291927a28aa69352bc10c545470432bc3f95615e10e4b9722d82fc1729e929296b888d2324856b23a2aa6a8b9931242bf9470a89aad38639622bd33)
(k 8 20 0x1824fc3c8851322744192108d17348470d670ae578589c21566b8575ab32256c8715b26c302df95b2badd9ad0ada8e554c69812ee286b886b97735656d7f15520d4b026c389622fc651452b69085695121c1945b021a7645c989290f2228d709d2e426ca58ea162484d51912641e495444274b39262aa9985c85690e30e1fc9985b12127a4b89918e2429f8b3b2ab584b8c72ce4fc2d9aa2ce5bca38872bc59c4d8b133651c579820fe28acb99b10635c3255b28ea586a8b936e20cab02a233a6613cbb9a75ac9f8b98fe31cb78af28e5f81dc27c971566ec5f9211c235d511512bca494764c0aa6a93f1512ac6b89526a2e45457117130435d451495554d1552ce13646425cb952c988c394b51450c57a4214d55495445db)))
(br 79
(k 1 0 0x0)
(br 92
(k 1 0 0x0)
(br 50
(br 226
(k 8 25 0x5885f88321cb398516a45c4a8a19671656447353d12ab589a8ea58ca389d85190e6aca3a921366a86489d12a12a5093d10e578389531aa948a894523a6b80af59d49322614c386927aa18d7182bf8a8857a867089ea3213d14223a4d49e9621d4679170f2255511353842ce58b026542847d135304162c89655145157146c2d6c093525251ca2a960795ac4c9292de352bf93b27e145475512e2304a589515e2ca52c5a99223aca8468c93542b4e115158ca49471ae9088e8ad276544b89532c61d46b85951d0ea5dca989922e4ecb889b242b384396731a3e8b8a8e1631c54b0c131a5fcb9824d4550cbe9632b659c3a9851aa2644ab2212a555290b146511046c87182568950c12c42c4569421363a8678751426485a9ae3852f)
(k 8 29 0x1931211625783f9065bcad84f19e4cc4845b12a264498468569621e41a91709d33c558830ea52c6a8bf15e22e2193528c4744389d1aa254498753024d44754932a6381448719c61c9b1210cf4bc3399216f266bf8990a290e5454710a35aaa93513619cc12c638426c6a858a3a8d8c097335c2b46a8af2965451912116f514ca8952ca2ca51d4919155450d7335a26ccb91926a384bfae20c6a8a43833d4326e46c9f88d0fa8e83f95e242b18d4ae232ea38d496755451454428c9325e51467b5252ca385dd4530e52ca99632ce56ccb8ab64454459d1d5741112113759c979ae242146354a58c72ac4387913228a468568d229628c6796a388608a29730ea4e8ad0f216747424cb9a8aaa8d715d3544a8b2312474a8a328886b857aaa1aa90888afe304428aaa924d529))
(k 7 22 0x518ab35cb79ab27e1f41fc8718224c28a56aaa1260a2559920988fe4d8c714633c60a3613321d7f1551ae338499c21365f8318c910e2fc5595e2362de579aa27e46cb88bf1aa2d51d09d936242a293f29616a978a297e4c42fc5183c9623e88e9aa13621caf4444743f9732ee61c8d8c72525bcad85b2962543c8c116a2ac28c8e89509a4a43c9550fe15aa590e2bd43)))))))
(br 141
(br 66
(k 7 24 0x870c70b324ccb9872ee26c978cf26e21c13f0dac090e2a24d9532ad1d1a55a44f89e8a310e4bc144b1166988988ab52c26c5589f10654c488c127e468338f20ad2a24396a091304978b316213ccb86527e4845a8ad58431c4da322a26ac9b97707626228c5a93b1328b84f906146cd88d1314644ccc70fe15a33c670b11463e9ae2622c4598835bc4dc2b4870ab35ce1)
(k 8 24 0x18ea581e98d1820ab464c2b06534b0843a4a0864a8b516932431daf0b107f10e60cc91566b44f09f2e5310830912aa0fe639af52c4fa2213b4fc1e9ae15a0d6b095b0fe65caa8d751435418ec1a9635d210a6a761ae5dc464b0a620eeaf92527a2ca5549293f1aab384c4bb90e65d6f1311aa2d51115f5148ba96cc8a186b9671670d74f446a761ae378a2a2ea59251942bce123a18e2de2bea286d2325796916735c4ecb91c2494584b793d30a4646a8b53265953123a2aa06560c209611229e9690f21d4a68568d71362446792f5149284a96935435cc913f15e8c86ba2e1aa51531091136474aa9250da2b4a1087156284b089f304514a69c20d74649e972c08c20ab07f0b92c4518993166b81e4951aae88568fa1aa5a86bac626c50943262a58e128a47551))
(br 153
(br 75
(k 8 22 0x1742647b12a48426c7925e5688e97223a4f85c98238a9488ba6227e27d4d027a4a5c54ecad17e4c5610caa3a1f460966167584978234ad1ec9b9533844743848e9312e23d94522e4dca58d72bc2cc4651d28c27e9e88d086354bf8791362bc4757514652c474b9167296948a89822a22b54508d3844f49d8951c24c4638af0ca52c42a3212697922136474b509909b1f48c84696a24a8e88eae224a35c9111d24227ca30b523a4bcb90b952435ca8a8a0ca4eca10c93045144a8d71251326a91d16a9884ecbf4a42e4b088d38599)
(br 99
(k 8 22 0xae95e5887513215cc492f10a16217e4392f2321d51d1aa10e234a295a1252c43889928c11a568468f64d82451d11a378578d511a6244292f1e470829a518711322144a88d15a4bc8c90e26c218af35c21c288610f21645f93108d1f44747b12a26c931550d710a4c44cac252c1ecad1615d4b28af0c890692858a325346a92f2cc2b46b91d07224446860a5e5c82c2464c88792fa9d94d0ee28cb196951ca28b5aca122498a697213c126d687928ab89892aa3856f)
(br 87
(k 7 23 0xa488c843b0254c51a96292d389283258cb483da421dca884853b2a21dca99892feae8b913e61c0c22a830a4a2845a8929921aa5186ab4e3028b8d3aba98858894a96574c089da2e4645c87713e61d7515d4dc584306a688d6149293b16a194339ae043ace6494d1aa1928b9371ae278574673845751d)
(k 8 29 0x24a2328e8e1147090b0264c41a3a35c3c8b50ce4a4850d72c62ce4851d11928e978d522e4dd5d0b14ec10e58953116244498d524a9884293132e1d4489452c661c9794702b962308811852343e8d519e19e6b8930f64d847423a2f9ae5a87d1222b4a39630f2234194610ee0ce7087a03c9165889127c21cc908712f0d74749893733c588d511d24c28c6f0854ec184c91c245c4f9660962764d92919e38422c9f166b784585189d90e4d83093e0f48b87b12260819c9f23a1bc9f82851d0dc4983e8f611c3b84f1473845183d22e5f84593b1220ac709512ea4bc22d4523a35cb905196f16a1ec51c5183e355310a29624bc468571aa1ec5f86e324aa8595472fe3545ca7626235c4f12945d4b))))
(br 112
(k 4 11 0xa30ca22c2b49734a654ae9711063241ecaf)
(k 8 25 0xa3828e9d98e296b39890d54449485b2acb78b51422c451c3048718e1dccc98719e458c393e2deba8438ce4bc9b8235612b6534a19373322ac4e8b107b12e3286489e3542182189b0566346089d156264c71450ca5744bac615a2344ec15b2a4a458d810ad06431c4f0ee25cc394352c25c4e93e1450fa50cb3a965bc60dc330225c3da623024fc6387928e18e21897147194948ad2542763546106925c988a289e28a5696a578524b5943043a92b388b4fcad931087544262d78fa64c3b810e6646a92f2b6db92e9b9a528e5742bc2149913a10e274ad15d3542785692e63858cc70c24bc4b9368e824c25cb1831d452a258d3f1951d32e27ea396f2622544f94b28c3024743e8c913228a599912624b8b116128a579af06160c27e194970fe33852d3f25e5186046509752d5d0970fe4bc5151d26e278535650ce2bccd91109d2c48e92f1321f4c714b2ca3244b931254d7))))))
(br 165
(br 112
(k 7 24 0x938b69831ae9884f0ca244a28432ce24e609372ae14620d1b093ae28b845caba5e5c49b9552c64a4a396612f13d2cca68911ae51caa9636cd770875ac2b68b8f607b2b44f8af26e58c5988325c4a49392f29a5dca39852c64c53b0ada5e59caf96b10660ca18a332a4dc4bcd714527c1bcbb0b3494b1a4209727c2b91754c58c4bca30de46d3f)
(br 107
(br 100
(k 7 19 0x5f23e1bc2a68d92711658c9f8da4bc438ad11b2dc49c9711f24e2dc97a4212754c9f9852de3d84bc21d311cca39452de27c8f8610fe1ed830b9a422ac8dab625e2b493a662328b85844a85bb2a6048b0fa514a984a9222ac5782549127c1568f92125c54d311621fcb3)
(br 62
(k 2 2 0x2452f)
(br 140
(k 7 21 0x14d1ca5d49a96522a25c379771661068d89a965102262589810730de21c4b8a328e389950b31621bc4b87b22a49c9119b122568a696b26a4ec519720a2bb9562a2b795f03b15149c9f08daa64545d82151b20cb711f4cc2dc5881d9561b4a98a9a4e30a5996a32a5b4328b916a8b8275b1075116cd8b107b4ec2193316625d2f)
(k 8 25 0x9889b06d17219445c9892a4dc8f8e604546c2b89f2cc12221c949212ccad05c8e6245150b71669f80f65791710a29851242454b107b11f0f65997706b46cc700a6c7a4ea993f2be5ccbb95b25cab1734bc166b286913e2c49788612513b584b989fa3657c219530468ca2742c95e1dc4d820a9a1541caaca622b22cc7308fac24a828a7a558b722e2ec8326610204a0da5b88b132418b88832344dc93a620ec51c5b8a20662dd2f12e0b746c9b87f1ca5d4ae95527a5144094d23e524a893922ea98418ab10c5dc5592f12e4848a96608d162264ada2e9996a0b147c28e4e4ab29a1629a9210d25949292930622d1512725caf89faa62a69889fa5e2a68d9331665182dd531175cc21d332c628c21cb3252272a39650f627d6f))))
(br 92
(br 85
(k 7 23 0xc1048a6e61c5689f2ce55ca987716e45d1b07551446d4313911b5651511f1ec9484ed1f27a4b82993b4fc2da46d532c618213eb18ad5345351509f25c1b439aae2a6a48ada8613e6dc489cd10e0cd6b49c24e0f24f95a57c2b51b0b145c5088105f1d45a89528c54c4f84f8a68a8a52a986d27a28cbf95b2869393915f4eca4a622a61aa4883992e2c6cc819aae12ac18b18ae2cce5)
(k 8 24 0x4d4508b71854547288d9aa4f4464218b310251c588bb2523953b1151ec2cc50a3e18e51898a661f429a4f856d730aa4fcb1899a5e13e518591ca244d50fa938298b356414225c489aa2dc378e5236304ac8b3272455172860ee22ca993b0998732a615c318432763a9363949e8ad0a12044b96a0b726650c3a8b54dc58a8a0f625c6088ca764e41cd4530646c5c41e4c11025a93f11716a60c8d9155645884d94216213e939713264ecc193d10e988ca897088a628c85d13151c4ed2705d18227c4a94223221ac622ea191a1a1444535592665442b4589112525344a9512b22844cd151aa2dc274750bb27c72a2e2721caac88625e9f91911522221c5da622b225e9894312e10cb59712be4ed6305d84695a3d85090e2742b4b11ca1821825d93e22e218ab93353427ca9ac611145c27d4d50d270c12da0fc279832624549f87528cbf))
(br 87
(br 147
(k 8 29 0x8ca222a6a68929512b22925449498d13f66cac9111113955327a5588cb4632a27a3690e12e1564faae6e44a4989212a24f47291916a2fd330a9a9a55c54c9f0ab66cd193527a63c998875c44657f0df91f2ad1b1852d25fc8d9772a22e254cb19a1302484a88bb26e524bfab24649495b5cc222a89290364d4a29212b24dca48509490fa5652527e2a68c8ac86610c9e9852e603f2aca399b2f647cbb8bb0d64649f9731250bc4fc470ab07b5dc970fe1062223988d28e438468be1562b8a61821ec8899319254c2bb461922a2a6a6616d5357f06090e2eca985746c54d574ec27c2223295b29a4c44f87508d1346a8952aca328615a0508c61f44197629a5686b13a5f98d0b539456d191221ca56ca68b507b4cc97157236494a18bb15c5349f13528a2e64b9252366486094626a52451d252324f451d4d19225c8d9432ad17)
(br 177
(k 6 20 0x23609cc295928e4848c8359664fc4ba761854ec5989713f354ac95b2d25351f11f57c2329f8a32ca54cc998f2be5a49a9772b63043051b17e50cab0ab13b6044b9431764fca3a6230a46ca193e28e4dd15)
(k 8 31 0x46c554c29669d8430be4f45895b28e4d454c2a68b95711a5b53912e6089ca3e23e57d430c160c3247b11f3943069d93913b13e59a6e1434e4a30c11622d5151370a32a69c8b72fe5549d8c19caa489b93529a28c564b0a2a5084dcb7a3660c72aa209ba8a9c98314621ca697e0d52cd19060a3e948c294d15f26e51cb32b64545b8a317650d210a9a360c946d834fc5448c8a68c135e55cb487d17e2c5390f20e52ee4f4219490ae2b4b38c74ed8105f9850f22853b26e534a8a4a26e908b705725caa83fa7e5fc1b4bb137564234b78f656c3954713e28ca192922ab981325f8a292e5944e89545c5891f1392d45143053921c4888a9422daa88d994619292843a4222e5b88ba6e22e8c89f2529982ed1b192236929452722a69e9212321568a8870be4fc0e69ea8610c4b8b31462fca39332521ed31)))
(br 147
(br 81
(k 7 29 0x6b48722e1fcab142122c79490e64cc988b509d28a1fc4288d041956234949310e21dc910ea15a4f81dcab13eb291714d1cc4c8952661025a957142a384cc98a323484549135445c970ad0772d52f0ad26c23e48aa62ec3e8bf)
(br 77
(k 8 29 0x2c620c588d50da54c4891b2ae5ac58c608ad10208c1d87517e1b46a8fe182cb8a395338666c4a955252354ab94d2c68a84548338655ca693b2d61984c4c714c0e63f8d522a8f86090e558bb0bb055a2a3047f2ae4f84f82b98e54c5891f16321c5d8c617655c3bab609895729a4ec2796331e0fc2b8e60a22c44c8572762041446d03f08c1d8909aa3f82b8c656c62ccb87f2b66386385714c58c9f2ad930bb0fe31da301b44f8fe13c2d91b2ac3993b2b668c3b8bb10c63c2555325c0bf2ed634bc106558a99922fcad84198e1dc318e510e27c588f625e21c6381993e39533)
(br 52
(k 5 15 0x1625f89916a15a3a8e51221ca9b825d3b3244f91707f50c2d43321c27d53)
(k 8 41 0xa891926a524ac9112365a41f855b1e0be0fe444928a2564078450860fc2785448889931cce97f2521632ad6b12a564508b52d224a8f85508a28e1b85b21c5451b20c4a48d8e656cab8244ab91b2ac948bf4542c54d04a956198454733542d6a3a6219b4a45cd111aaa1814465232a98182928e615a21d432a6534a48f60c12e65648a93d2ac408b501617c588d50c62644a8558da1ecd194315c13b2fc2865f8c643a5e0c10e61ece19b32fa17c8d93129a56c3595628e5f8ee0a392908618c6a95664cb595725e2c4a9ae650d170508f65d8559732362845f9191064f83044888122255c368b51ccc981b2d61aa2b208a55c911cc9894927a1dcab17620c4f83986610e2f84325c2522c48a8c926e464ad8a10c925c25c9121c2b93108727c25d531192ed330162a393a3248b90e4a46a83fa9a284218330ae1aa2fc9713e0874cc198430fe979112ae64ca191b1634dca98730632ec7d))))
(k 8 29 0x929923542c87d1424bca38970ee4a48a93705ba360288fe31c3991f2de2ec20cb746c4c4609ca156468484c129a5085942c5212ac5f1633253b13e18216a1cd634bc3d88f92f25c25e0b54c4b746ca393723e4a55312f56c54c54d2f4544bca326c19225d2f16e21c4f84310628c5597e06aa3e4d95328e4d4a884da5256c5991513e4dd3304ba5e09145464897272484438c711509146cb113a25e4dce516a11b2cc5db0a1111768d90608d46c4b95610a26c5a87b2ae2cc4b93f28e4e53b11b2544dcbf16f30a5ac4b8b528e4849f8bf22a5188d8831466aa6213699837a3e8c83244d49b2b651c948e54c49094d0c94fc8a89d88896e64cad96a65c4bd7323e15726e9895b0f64fd830ca0979364dd531dc5689d9372be21c218ab34664cc18832fc324b309b28c5854328aac917))))))
(br 141
(br 140
(k 8 23 0x9f0b106d2d4bb13a1d4648e51469883084f8b32ec728ad2e41ca988c915a34832497a624385c955072a62b688d4e46044e45b9574ec2ae9da6656c2e5532a264c26e9dade2ea2d45589f16621c9c9334f44ed211466782dc728bb0a225451a62428509211942ec438a327a2da9c96f4fc0b14d5312222544c4872d227aad89f042a6e4ecaa93327a4e52f2444ec53456d734bc2e55312f24454d3f1632625189e90693854d3127a4ccba8988870d52cc938bb0b718e49d3f0b74cd3b2bc5a4b29772fe28c439552662b4419751565c45796127224ea994d4544f44d85b9222a658c998430b62ccbb9621369089d93a24e5181d97727c978588ad0b526c6f0912ac33c244b709d956336978b72c41bcbb06926a4bc588912b42749db0a4445107513e2c4559311ca29a8a8b796a2cc4d5851465c8c19af13b54c1bccf2c649c2d93719cd709f1651ae2896f12658c5583babe6143388724e444e1)
(br 100
(br 112
(k 5 18 0x9e8508a28ba5d89315627c5346b27e176338569ae1e4438c0abe142b38c9a422e62b46113d242b7927)
(br 86
(k 6 17 0x979ae4e4588a127e57c5652702cd59126aa9632862f843b8a0e24bc58d2126c16f4eccf60c49c90aae15935ca6ac20c2b489095e2724bcc1)
(k 8 26 0x2d2302328598b099324aac93327610456455455917584b78796bc1c4cf35c5bdc51692ec5848b85f2bc5854d15530456c9f93b1429388eb0a13b35c9f925122c181bcbb2723049b0411534bcb784a92f26c9fa6213924460c609612e22b68b8cf16a4d46b85992a535691172ac4c5271172b226ca68cf5cce293b4f42c460d611365ccb8835d552cc26ca16640399221764da6249c4f4af0ca35cb996f29ab4aae4844bc6794d1832669884dade2868b93f0245396453d32e0bb565850b32bc4c4c117332690809e67ab24f4e188eb2e59cbd85daae5dca69552869d824c4099e50c6093149d3702bd3b22e1bc4f92f3044fd6f19e564a689309109b0da0931564889e2089f0b733c2dc7906796e3e82896a24226caf09b30460c871534fd31027a628e85789c9222623945a921584b3040921162b993f2d20cac295313e45cb89610b323a9d83298215eb794d1855f)))
(br 155
(k 8 25 0x678b789293566cb19c2142a285da2209333c4d8e62142b4d723a23a5149e91148423aac91123433c4a9671624f44195b222535272721c22cc57d1d2ee35a24e8e89a304145970cf444166aca721666a8889392a28b8a89391b44ec57c8523c45c4ec7f24c24c59a9a1ae49ca693916e45c831592724ec438b12221632229d94d49c57aaa2a21ad64c7315ec184293924ea19560e14d4b691d10e534428bba7249d3f13308709c9936b4939562c4e18af17613924cb71633049993645ca18b34c42e6ac8c12224e498a5e11a0961665d9ae35497843a8a1848e8a89562845883490a1ae58caf96d2a256458a4215633d390cf2de1565ca7e2da474398ee3042da678588ca93931139131534a89452de49cc988314d18235c439271769d84996e262999361634ec6b88d28a5b49f860956474ab93124e5796a06aa5e989892f2194b489515e2b4ba9271c216eb889ca2e61515)
(k 8 33 0xea1fc5185f2ce1764992f16a22eb788513e19e2d8790599c245c6d0b54fc13e45d8121c2e48d13525e21428c5687d08a494b292110a2e44a9762c45b49f0b523425e5d8de1768b9ae10e4ccb706b8b32ed3b0c996a15a59abe13e45c910bb27627caf03693e2dc83070a6a4f49f8852424448f9172765585d828cbb33d1d15532650cc397d2a65cccc96912227c8b8d4a22938b393d25e5b539057869172394b519e2ec5689f22e16a978a29220f2428889392343e8a6877484c10792d22545c8ab0b121455cb691a144439274c42cc2eccf0b145c3e93f1222b29888716e10e5593b15549c5c91d182484a10731764e4b694523a2229395726c25e47cba8992722444189f15655ca193f16e2bcc798324a4c49a91756515))))
(br 153
(br 112
(k 8 29 0x9f97e2c4b49452925449894d30658c9494712517e2545793e27e3b841b0e2a69b95f09735c2c59f04fa4a51d670af98b2c62bc9a93e2cca3028a8e4385f96749c4ec93a7a0b34ec6b47b17658cc48872522c521147252a18554588c91292b58109127c35ca32ba51c2cc4b8512ec25c60a4e15a15c6ba7651421c3da869785989492e252909712d2324208a10ee5249884f97626a4c44f9472de21d190f23042149485d94210c2b4a3aae15a9089298210a4c85d8de5f84581792e20c4387328624c4e95b166b08a992f28658ca89492625142c94d2e42429d92f4f4cf)
(br 140
(br 147
(k 7 20 0xb899522e4f4ad9574c4b993713d25c8e9492aa2722d64ba761622fd53025cad23a27c9b2a61422c91f09b2ec5a99e05aa2e9e8b5a8e2856916b4541aa5f8874a43025682d8cf2fcd88c90cf4841e4bb0bf31c5a890a2a2c52f)
(k 8 23 0x1570d515a584578871ca6249e84f46aa6227472a72172164728b519e5a4c0ad62151726a4842cd7501d92e8f8ba8d79662fd2f12f35e5cc5f846a6227c9b0b9a5eb184c4972ba9f85c53d191244a88a10912c43984694616b2cc2d68b92e4388b8b105990225c568714f4d50b151c4ed3f15114255ccf0a31624d84ec43a2e5f85d8d89352aa6749c8508a2488c709b3225689c96a1426a85a84d942d08cf1812fc284b90bb27e58a5e1aa5ac9e9851222747296509d16a3548526e31c9f89b4c51d04751f33c9d85a9352d233c2d57513a8b8b589313e9e86f08d19e5684c5171e41e446972272648b093b25c908aa84e8b095a2e49087924c5a9171621bd2f35c4fc9a8cf26e63ca38a112a2fcb29292a62bd15))
(br 100
(br 155
(k 5 9 0x1ae1628e88ba6213d4e4b6a3e58c92921058a9a47527067a4e4a49b)
(k 8 32 0x3228e87d0914a42c8a10b726cb88950bb27a988204bb14221d27093a5e56810d311314f4af09a90e1f4a99250a125e2dcba88b23a2bc9b0c2142d184d8de584bf13126a08709b2fc8fa4e2d4729753064f5492c24a4379822764e4b29a12c6494b799330a27cae93d28654ca3890a9a4d43884bcd70d52a69da3e23a5088f9392bc4fcb115b2444bd6911f5c4494b68679366149a8af4a43028ea2e136608728b6a7227cb798112e4ec2c8b117e27a8e9212ca4944da62af833c9b11724e4393d25e1bc2849111735c9f867ae62629289eaca4ec322af8cf4744e459962a280869793d30a5cc5f84da529d82fca292f3021e49e9822c4a39a909b14505a51cb125e25c305355244a47295d0da5143049486d2d6b993512a508a499112a0af524bf27ab4a4e24e6b85087727a2cc1498527e1c491129166614a6894ad247d710d725eb085d59147555))
(br 72
(k 3 4 0x22e4e48f931)
(br 143
(k 4 11 0x49c2353b2d24bc3d89f2a645c2d4979175149091d)
(br 107
(k 5 18 0x45c8e98513658c4f95724e60d3729224c90929262494b092f)
(br 152
(k 6 28 0x4a49293929a3045a89527e2e43c8bb1325f96b13e12cb18b10b116a31c4f8a321c2fc5312e17e93845d3709b49c92aa617e5789ca7a5843d93b)
(k 8 26 0x12e27260458a3a5f9851373045995b45c9d9552c626c3d92f0654d795315e19e9d84d4ca93a4dd9316226450aaa286b88a2a8e28cc29172fc2aa4bca99c52e255c1489727a20d3934e1c4588a15342a69a8a88526543b91d28e0b29788514726cb89172d425e69c9d8af2d454ca889b376d799922e1ed5b49c12f162aa87d33255c4d9932d254c2d49799e27c9e9170f693819eb994716264cd995304253427c5a8ad26e4d442893154554bb09d28c8ba4e13b555630de5f8b327ea48aa94522e8a86081f4a897e5ac1629da726148a9812d24d48ea4e2dc26d2f4942be4bcbf0e525e2d51d484494979175841425a4a393918e978c127e454a69371065c4a88af11526e304a88a329a4ec9095b16b06aad69b9692b6524a3953286534979a70aa28c9a99e9389ba2e2d24fd8115f58529))))))))
(br 138
(k 6 24 0x159010e5897e4dd551591dc609852ce18294a4e25e98939242385432c223e4882e6a3a4e2dcb095e1723851712e35c4d919)
(br 157
(br 147
(br 140
(k 7 19 0x498cf1ae284bb91d17e21c5c8adaa6a8890a7e244aa82fcbb29a97835458926614a68b54f40ad92164cbcaca23a6a8bb122499952224fc56d2f0b15542ee398cf67c5543c9734f59914d1531ecaf0bf0369622ec3988d15a9084ba725548884fc369775545d8d7136484b295329a97855a7a12e4f55709724563)
(br 170
(br 90
(k 6 21 0x26aa484e4888ad1064d5630c6534a190e614ac8c993f2f6278b108890e368979ae10e1568894d15a284a195e12e4d858aae2ce2c44685c97e28e4d9532ae6093d)
(k 8 25 0x88a6e609572ce54ca38bb1265dca48439924a49c8a1ab229a1268896b29251c195432722ed5b13d1261789b9851634f4a98a994d564338d70fe29a588c98be27a5c8bb346298a88495672ae1ad6328621ccf0c92a62e45d8f64fc4e4ac9712525fc5656b2862ba9e951222b98384931561924b8af07521c508c70e62ec488438b1ab22c49e94d4dcad0b112e2ec888c71729785782849b0532bc9e9515dc0f6a687e10624cac8418fe284a885f23a4fcab18d07e2a65d8c60e509630577332156328e655c305430c14bc2b4e109d1431ecb90284c115e6157327e6fc87060a925348e8b12f210e9c95727a01ea88e158c645470b913a2b488951342194ca8caa3a51c0964d8a48ca55cb59561821648311d50c26c499322c613a3990e678948a6ab2384399474d4bf))
(k 7 18 0x15a398831472ac498d70b1aca3f8498ce2e61ccb192e07b28e3f9620e69786a8c89112b2525530c12c4b386aa422a24d4bb8d558c20c565634f42c6aca4a12e43825d512b22c49a96527a484445a711130456cbb9455b4a495d5cc27ab197b2ae17725cad8b117615c339262b2a68b190eb5818c872522ecab91d1c2244478b10ce31ca68af50d3717725e51d3f)))
(br 93
(k 6 18 0x4e4bd8bda6e26e564929952aaab8b1972154a985f89314224464a7e50d2f13730419e9b8bf5144196f1532bc5d551)
(k 8 30 0x4b87b1622cc2547088d16e2845a93736670c3fa5e60c4185593f47c5bc2cd6327e55c5b95e23e39870a8626ea384bcd74c447c498af26c4bc6b8a12f62dc5a89b10660ca39375cc55d1d1970589670fa564569472424bc8e8579aeb185c8de8f855b6670c25d570534ab28eb187b2f65443395731c2444a9360ad9668c8950fa5644d88d16218ce18c12c6b980de8c88e88c92eb98c74fccf8730c727eb192913649858d3f54c58d4305aa7e58c64b2611d0cf2f6244b30fa27edb88cb3e4c42ccb918218d2f2ae1cc46943106544a999315758c5586095e26d5f1632be64c4d9592ce2dd6f4e44e415a9cac62e4a99510b19734e57b2de2bca199326e60ca38832fc55cbaa2e1824bc9292934a214b799326233ca895715617ea98564ada42222399250c155ca695108893698a6e16ea18649264e44c53f0f645ce5)))
(br 77
(k 1 0 0x0)
(br 169
(k 7 23 0xa393733c4187b2ae9388526a4f49291f19224e55c168851625445193d0e557d170a158457c9b9551462e45687b0652ccb092208f95e15e3d9371222b52722e24e4dd571465849e95f2ac26e4e53f2a2514ad93116628caf93d47470a8658c6b919)
(br 175
(k 6 22 0x9482fcaca62494b18b319e7291d2421ca45cb595b4dc979510e14fc4297b1395bc4742869897e244a323231c6b897)
(br 193
(k 3 6 0x10e708b49ca5548c963)
(br 89
(k 4 9 0x6493716a47c31d1d15e4648b8d7)
(br 177
(k 6 23 0x4845642ec9798f1725ac8893d33cb489f15651d2728a2bc156939c227e51c97922242a6850cbf26a5348891d2ee56c9ea620632fcb086526a445991474642d6709212aa4e4c79772325144989f27e4748f86f25eab897)
(br 185
(k 7 28 0x4fd4703f8bb4bc7329a27cb796d1651294fc51d51222394b094d2424d54315e2b64bc929472da5bc5f8ab16a324a6a2e28e9c93716e05b473142438b71564942793710a1f4a68432c24d48b957176a184bc7093550c5a88b12e6648b9572e4418a323235cad99e1274dc8b92f29a24eadab22a24bc4f87b1222c4558b728e5acba95714622c5792122e4f51d)
(k 8 30 0x11749ca888b0ab028a5faaa4fc4886491e0ce4f90e6145549326e09317e2b23990e4f4ab2ae049a925f95712f2d42083da7a4c4489729389b96e5841693247b0b5304989372c2544a293527e28e9c95e09ca8a17615e9c94525e5f458a6221cc929a5443d8b945c27c9887b1265549f94d09d4bc559c216b10e4dc3292f2ce3944f8bb1320671944c87b2b52706b4c4304c910a20c9a91f1554f4458772c245c7099e13a13aaa8a8897a7e2445896b1fcab85aa7a5d43246713f26e8f88b15e17e639172628e8708568e149d2150c45caa93f1224bc5696d0ca15647cc111d33c7293924251864d2710645d19))))))))))))))
(br 136
(br 145
(br 141
(k 5 31 0x17515e15c27951384c48d73329e94d2a64bcb08b92621d4b28d522a26c9d9272962c4a089f23a344aa8b5)
(br 111
(k 7 20 0x4884aaea069254989621265d59509d514b29150ca22467ca515560c26e244639552344ecab2f24c44b9190e22fd3d0a347428a5589513a2cc9889e88708b5149f09f1514ac988ab1665291508f91a4aca696522a27c5997d08d27aaa97929e4c4b114f28c9384084f48d2ea1bc4c4ab2543284b0a35942acb34642ad1d14512729e474b112e1bc518ab2fcb9)
(k 8 34 0x12e9394117235c9d84324a594ae97527a29a27cb29531aa5049b92b2eab184aa720b92345989519b4e44f5530d22d4a09272ca3553f1711a25749c85695ea289eb062aa1029c97e28a9784f94512251c5c85b2c44e4a30709274fc49cb515a28c57a4252c554908c3a5a12d3849c85722e345452962aa4b4b926e3548b0a796a4d82c4e926e59ca092b2c254cc29252ca4f4608b316a354ae96f15e28c9c92925e2fd3109692e49c58a3a1453a4c193d24a594ba8672561d44591d1661a4c08939ae18497874a4252c49cb91822fc4d8a315e2b46a8a523e5749c98e14a2342c4951123544f89b1272d431cb92961d2458748fa2564b893ac618e385251822fc568d11462bd15)))
(br 140
(br 149
(k 5 15 0x58ca791d27e4946a8ad16a35c54c6b94b49c6783394a2fc9791b)
(k 8 38 0x2a630e4c4af13e24c2a6a3ac626c4dd9b15325c5757b25a14ab985aa8214a67a4e4f4af85582ad270de1ec458a318e275312ee21c2bc9f0a52ec598cf2be2dc8f852b623445885797e2528b9612de3554b055a964dd5b0e52a64fc1a24f88d16a51c678971063549f8931462fcad8b995693a9e2c6568b1a7222e5c82ccb19be0529375346397d3024a4aa9472c64b4554932827494b2e633c6a95b1564fc4689749c5fa7604794a4a49e9d221ccf9370ea5949297517660c728a31722b49c93f35c9782444e9272da98937282194978bb1ae2b435ccf1aa344116529533062ec951412625a8234a9a6233ca79372722ec568d525e63d4b153614104419465d4a893f29a4f45889f1722bc9da3614a12225d4b13928c13e45cb9274c289c92a49425445ca32aab7893153276569631562361768bb0612a8f821cb315a2ecae93911e2ad3d0872fc2ec9c8ae8954bd47384554518bf27a51c9c95127e4bd1d))
(br 95
(k 6 29 0x8924e5597311625c3493f0e21f451825c9d45c688bb07b2b4378b51262e45889916e27c9e92f12113e09752cb912a5bc6789327e264559c22629587094321c4ed1d)
(br 85
(br 104
(k 1 0 0x0)
(br 116
(k 5 17 0x29e25aa5848a56484439812aa294a096d26e4744d94517227e8f963)
(br 90
(k 4 8 0x127296194a292122e24e5691d)
(br 139
(k 4 15 0x544a59151264b4a28af2362cc9396929e50c92931)
(k 8 37 0x8d8b6aaa3548a87b23e1aa939390e52749507b304274710ea29607554c95052ca54dc5b46a92a26c938390f6728729820390f67291a1aa388054289ca4b43c8931462345284109a2cc6091f2ba4f4910e5595310952644fc51a86131294a293913a4fc608354a51362aa938d71822783cb322044888d22a1ec3891f286484590484894f45189d0826446a8e52da52c938750b21c4650528a33849e95d12e5546a94b16b49c584528e11ae21c908c70c62cca193d4ec8f9150f65688d91f1391649e9270b352c568a31aa1d4b90a3ada50c8f8910f652c9393e2d20913949390625c3993d28a296969150d54fc1ecc114a2b4c48b328624c5189eaa65948fa4a1374c51d08a8aa474b106782628d92730a9d95127e14c3294a4545194b24a5644f93928e4a95d10223446c77051a36b089d98256c9091d16247ca193d1722b444a8214a0a523eb19ae112519272ca4742c5150951d449c831552752b)))))
(br 88
(k 4 12 0x27e23c2193d276294458bb22e57c9b94b)
(br 90
(k 7 32 0x26e2e45d91f2aa4e40b94dd77272304a289594a2348a9692ca26ea08a9a8e1361cd4f2b6172224bc98f2d6594a98d725651c5da862049091f22e35467a4e4bc2953114624e8d8254e52561d2938b30ee46c3f8a31762054b12b4f414a23c44a4e5049f9452764843a51f2c22e4408d527246c9b9312bc5548d94b09349c1bcd72b44ed1d)
(br 150
(k 8 29 0x50446ca393b22e24c519152f226cb924a0932e4419432cc28e194a50ae4c43d95f08316646c5ca7626c52c9f19e50ccc9414f4294910b09552e49d03295e3942ccbb14624a4f88d22a5544d91d2641ec49a7e09f2e4264b314650c4191b23a26c4693d1224547109ea764a8b185da76958469d20d73a44dd1d13a26c419452362945c96e0af45c8d92b34429e748cf27613aaa9730e2224265252563445c8a349c2e42ed3d23628ea5915272091385551264ec4e91d2c649c4d97912a344638b74bc6a89e8cf062164a18b314625c4c89e8a312f2e44e8af22e5044890227c384892f230a9884c54b1465e48aae2172ae84fa4221c4d927256344c1)
(br 91
(k 1 0 0x0)
(br 149
(k 2 2 0x4f8e9)
(br 160
(k 3 6 0x688bb1662b46a8b9)
(br 175
(k 7 29 0x296a295a264ba86d14b15e2ec3c94a53420c9e99e15a9f88938446d79057a7a5fc3189327e3945d96119e4a870a4a13f3856316d0e14f49289127ca389c91b2c258ca194b2ea3943e9251aaac85d89722e6b89b07911a52cae85b51b286304bc95d29a8b89128e4fc8f93d2e46884e94b2ba4fcb088927a25d3108d85738498aa612e4bd5523a25e354a994b1269d8e9)
(k 8 29 0x4eca986d2424fc8a93912627c8b8b298224214f4bd5504aa96204650cf58c64545132494484c11252943b98518d2240ae569534f45548f08d24c22c5995327c5549e946584988d28952d21e43689d3221c4448a3032b165c8a7a6213a4c4750795d410608d1956d2b4104b90f2a282a6b895a4bcb7ac28d9c237c6385283c8ad5144c88daea1f4575550ad4848a9250f63a42b5691a251c4a93b2ec2345cc639d29386a9360b92946893d25e2b51d043827c331464c4b2a9622eb584b24a2ecb79832c64fce111714658c749692348e825c4f9c21c23c84b94a0a625c4d87f1065a48d24a28ca191f23a4fc9daa61434845c89f2a647c9f83d2d24c43c8f65546a9270c651caf))))))))))))
(br 138
(k 8 37 0x1be4aca10a18b9ab221cdf33260c4ad751d2484639560a0a8e9389f2fc0b92fd2b2d22a84f8ce1c24ac5985510e15e5f96930e9985592b1aa9f89592e47c2ea9593f2422ccc193326e354a09352a68c818e66a32191534b932a24c49c27caf4a43e85c9220cd53ca515625231c4895d0e2224589790cd4dc8f92b2861f492985172a284a9354e45551d1c2344749672425252314126e4a4a484fa562864acb126259cac8e109ba465bd1912b18e2b45d97b2de55ca18f612923ea09992e25ccac89b15a4c4749211a2524959552325286f8ad29a524ac8b117656c4f8572ce5bcab93117235c3992b24c6a93322c4e47096d1a23a4b09492424c4ac94f2ae8b8c123633c4c8b725e52c968b5)
(br 139
(br 140
(br 144
(k 5 22 0x262131274939851572ec9aade21ca894729633c528d72464bca69331563549b961)
(k 8 28 0x668b913b56c35ca31762763995d0b94b424c588c915635cb78d513e20ca8a4e54c2a25c927156988998569be4389394d2a62a29892e2b61ca5c88712e534c092d1a2154489532664c5690b724e6780e6a9ac266c3488d2d64bc9e9692ea52ca518b2623a44392525e49cad93d19a35c5693b1623549a9372922ec59a3a09337c598cd13b4745188314a54c979352624ad77024ce523a27c5887b11a35c5993b2e44ad7729a2149289126a5d46a8b519a33d390572a6244ba95f1065a44398b0d65cd4f1532d24c45296126e354558b90c628cbb97929a2cc2cd3b13e2c4748cd1ae53caf0a595312e53d3923e2969d97d2ba4f45a52f11e4c4bb95b2fe272b08499610ad176b2891192ab8254af5ec4d585097a962764f55314655d750ad214092b094a15319e9ca4a13a14a5c9a349c2145852d4a4e10df1852a24cc952ca24ea59251aa2d49a95f165156ae8a314a4c46b94929e54d23))
(br 150
(br 142
(k 5 14 0x914c42ae98a564cc749852524845d8b30ca4dc68949)
(br 112
(k 7 20 0x5255729663452585157594339710a54c429450a361492ed751122624bc608a51d4332989ae1ec488a497f13d4c49f04f89752c5c4913521491ac5f9761532ed9b14f14546d7f0bb4d42ed310bb2625cca989317eab80d8bb5bc35d3d58413a9a9232ea4c5391470bb35c9895929228e1943d96628e4c4cd10e2622cd3915748525)
(k 8 36 0x2fc5288d4c4508d126a47c908972525bc4f8bb28e52c4c5590a135c9c899a6e0a5514b485d946a48a28d75dc2966bae6106a78558508952944ccb92e25e41cca29461f49c8bb2e635ca4a561562665c87516e2c2488830fa5c4c58871925cc9789f2722ecad8d724c514509662a65bc6b97715352d2704c54d24c489572ea1533953d2e63249a92f29614a949212a216aa2898b06142689331322745193913e3045d8b326e2bc6ba3623e9182caa684a8b954cc182ddc332424c870e2989671321aa514ab96f29a2e455af24bc53c49a4227ab994b1612a6265590954e46f8bb0ae9ca51c90a66272938988fa4dc4ac8f2462cc284d74ec748578ab2e628c4f92b2ca54c918c90af2744aca51ae1ae598d10d12dc5d92f182928cd)))
(br 90
(k 2 3 0x5a45c943)
(br 144
(br 142
(k 1 0 0x0)
(br 85
(k 1 0 0x0)
(br 80
(k 1 1 0x97)
(br 106
(k 1 1 0x131)
(br 176
(k 1 0 0x0)
(br 100
(k 5 13 0xa29252da33c9885797e0fa5d9c226e9d8d726611a918b1)
(br 95
(k 5 15 0xe10ad3044192313ea289519a344998b71322c44e937)
(k 8 32 0x2728d95732a49cae92909f4f44a93524a7085256d62c2c48f08716c26a708956e448d810712da1f4478b7162344a4a8a24aac93b0a29c21ccc28891a227c598b74c4294cd17d35c48cb686d1665349888f292494448e91a21f45895e12a2c492902146246578871ae23c668b326e2ec9788516e27c588521235f49d0468954f453d311664cc8f9432e61cc4f54b25223c9b84f24a34474b4a0ae27a48c5987126a534c2852a622629293b46c3848112515a1c4a48e92624c9271a210a4d4c29491a2265290ad1664e848cad166438cd06f2c45b88f0f42942944ca4a14a2cc3d9272546a43d9454f4625230592c448c8d1255240192b4609c2388891a23a4c88ca1621f42c86513a52cb68a51851829289508d2bc449472923a4688b715a3c84dd65066564ab8452964bc3d89f24e28a518384ad5cc4e9310979763c82b4e14ec668b98a32349193316e57c97))))))))
(br 142
(k 6 31 0x142b49292a253c4f8b70b256ca28cf05097e5147d0ca2043897312e2ec589923a4568d124a524959430f629459937)
(br 153
(k 5 17 0x5f92912a4d46485ca726046689ea461926b891a765a4688e924e1729892f)
(br 70
(k 7 28 0x5f93b26e48cba86f92a24e3e9791231c29c88925653c2949b837cb914a9196910215e588948ab0af1f47b081224678c15142929494f2847296d0678a14a4b68b69762dc588c11725c4af96916d4e4ab92b1564ecb29351321b4bc88926e8d8b096d4c4688e9)
(br 111
(k 7 22 0x2b45c925122558a981aea9a965596513e5284a9421425789b9391374949ea8626a5185d54b514564a5abe14a4986b8951424ac8309f21c4dcb109709135cc90b92fc35c5f92b334296c393949c4f46352513d2e45085ca6a27a9489593b2942945099a6ac2954b13d49d23)
(k 8 30 0xe515e1444c89114a3346b96f0e52626489f4a4a48bb0305252de2ec21c970c933c588b90a3144e132215e2e46aad2252bb94d1ae4c466a7228a3c872a5e4ac918b789494a28c5d8a295a274524b92ca2c44a4d525654d270ac94529e50cb48cf52cb7a6e15b16635c95937246a29421ca24e3945992b24662450a525bc9ba6a25254cab1452a25c44f49cab22e4ad851a5e27aa9891ac224654535041a7a2b450ae62625144c9752c22469e9352b612a979275a4584598791822b29895b25e3355f04aa7a53c56992354ab94d03025992335235c528ca5d4a1860a522242c5911232842ec7913912a64860a4e2a627c51879142514b28b1112304368589aeac9c2534394c2a621426693b29e5a525050d8d1124dce12a254cad94d27a1b438559125254634cd29e4bc9384a58325e56c9e8332d25449c873162224d712927250c6b94519a56ca68b11829a9713364ec5c92352c958949563451b)))))))))
(br 90
(k 1 0 0x0)
(br 91
(k 1 0 0x0)
(br 141
(br 157
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 140
(k 7 25 0x17115609d1cc928af3249999314d61c518a788748c2acb11232ee428518ea2be21c8319a10ea5832a7229a5d8648c197652cb096d122594c693925a2552f1811711dd531232aeb18af8b79535dc9f05193325a9784faa658c418cda466145782c55324628cc1956246339ae25e334bb89f49ce1)
(br 170
(k 1 0 0x0)
(br 104
(k 1 0 0x0)
(br 145
(k 7 28 0xa98b10ee234bf94327e0a34957730a184a08348b128a234a98b0a725049eb0256c90890ade4bc215370c14b415e5c4a096f2b61d49086f58c9c99a708514a09c248492a9e027977322929411254dca693d28a4bcad9c22c235ca28a327a1dc57b0652c9694f5e44d8306b18571aa2ac3f9ab126419812de52c3b89b09e3249c8914c4638615291126444a97919e26c5094b25e33458a4e25a5c89f)
(br 169
(k 7 34 0x38577066d25252559ae039885106b793f15e224e10da304598bb16226c338933248f8b78bb102ab8708cf3265bc4da6a2b24c58719a156b384a8851be2444a46b14161c95892a3e2826485d16228c6695727c35d390ac8b126650ca29730f26b4678c930a53c519392ce9293d5f437c6689eab228c4aa5a07319a27ce127218c6789b25a2e55f06bada28cab97924ab482bc9f19ea58aba5e31c9386f)
(br 187
(k 7 29 0x4384fcac9512965bce12ce4c4b089b57c324578b1146244a5983126635571761566b8c719a53c938e52565a5251722342864f92f1062cc21c518b327a558c72ae25e6b94b1ca5c49584992f156c1a520794f49795f0d63344bc871462be4f89312a394958c91069684d46792717259d630cf66c33cbb12f4b42acd72e2634b992b4dc9c84b)
(k 8 35 0x484242564e127214d30a70ac6139385452ce9294f25226c6692f04bd59272244579272b44997b27e5a4679512e227e61497a821c24bcab9272e29484aa6226c44ada4ac09b99e92897aae58c558ab95e4a4e119a35c9392b1362353525a027d2529659d5f25a50c498c395670897a9e58c57d3113635c6692112ab089c99b4f433c2c6ab9672e650c9c96d266334a292729e244acaca4dcbe9890c94a44f4790ab26e418d51314bc5cc67ad224e156ab80d90e4dc9e8ab92933d9b0cf2ae49855d6d26e33c8d25614f33c5193313661c498af12155c4953724e51457d311063354104fabe4dc318cf2844dd4b066c7859cb6a5e57c55c4b15625a57d1f1264ac9b97927a5c81763052526a5cc0fe6789310659c5595a234518b10ad1562bc3f90e10eb085589e19e50852a7a13ea59c21469786792f13e9689799a16133cb90438730be5cc3b89b25655c66abe4f498a524fd83)))))))))
(br 172
(k 1 1 0x137)
(br 155
(k 8 33 0xb1474988e51aa5549e88ea824d4a696d02ad85465271190652fc4a94d1d24e4728d526a4494b14151423a2144a95548c6a935272514a596f17653495aee23a1565f94b15a254938e51a261448d6926a2ec9896b1aa535250c19312566f8bb2864e4a68e5296a3826d1d47c2468cab60a123a5144588348ca694b28e35464966264306918950aa5d45d8732da1628e8bf0fa23a9888ea6a0af9628e8d718e5d45993f2861e4a8aa62e44d94d2564988c94d1165bcba850aa24c4ae91f2962cca28bf1763953b131119494729352aa3544c9671d22549c8cd4a413f48d1d15e5c4a69291aa324958919563a4a59451762649392e0cd474a50b923a968c119e21c97921)
(br 142
(k 8 29 0x56866aaa08c4485929e1f449caf0d61565988c97210a494b12724c4172072438450ca4943a93a5fa460c1a7e51c4b991554448d711e5e4b488526a514a99432721f452929292468c28b1a4615c998559624c45d86697e9589f9572a60a3a7e525195549994347c48c2e4ab1124c52d09c95348c559921551629193925a17e8c89b14a35c3988f18e2ec59821d2314a5596d0a54c42cccd2ae24a4653325227ca492615a2340da58a322eca48b914a4b464a7624e4ed67)
(br 112
(br 147
(k 7 21 0x9d9620d65787313d28c3d93313d09d535230579620bc1e8590eabb89f191146a389f8af3245083993f27a2bc3395a2ec5c8b29852aa25aa399f27a494bf1470655bccd0a3a9aa585dc4f9236652f0ad0a528ca68af13d48c4f5930794cd29)
(k 8 29 0xb785cccf17e3349713f13d48d4713e2de8f82ad3f15ecd858cbf0a3a7e1cc5593d66c8716f35c28c4b92609d972584a9a9664c489391ae53c4ec970519664f9312de20c8f81ad3b2bc9e85799a24c4ecbf11f58c4ecab4b428c4f8968ae5d89c89c99e6cc4589334e5acaf88318748cc197b2c612e5189f28e35c5d8ce0d748ca987f12e2ec4787325a20c7705692e1266b8af2e62d6b18aea4628c65c7709d61c2ac8713e2ec97a420e616127e2452327669c585412ca1cc6792e30658ca793b2462746699138e4b5470c199e69c2b93b34256ccb87b1264fcc9975246b784b4a993d2fa9d9610812fcc4867a822c4378ba8274952b4c48b12e453c4b9762823b94714658d570a999e4fc4f9231629285694712d555290c90b34b45f845a8e0e6518b493e1872fc528b11661944084f0e66c48715528e94a5e14228c43896a5e362568671264f4908c90932c45bcaf35d33))
(k 8 25 0x14b09d92b2acaf95718eb18b18de29628c9890e13e51c51b060cc9483229391f28e6256330e214262584632ea524b78a3ad61bc2192b52c2ac3317c1274eca58c72523245f8c6298282594cc9a7336b196911e33494a4e41855893a7e2bc9e8cd29e5a57315f25c4acc18f625249d33045a8ead85d4998af4ec8f8e627e498a593f0b65d4c186f17e57c4baee18e55cb30a8ae24f4cf85589388b1465c83393e24ca08b32542c58713125c24ea58ea16234827caa9722ac499852824082e49507567ca08a112e164c39611025789e93f09d92a5c9335d42ac09519cb92c4c7091214087254348b12e44999a15549c578b3106324208ad2f26144495d142b28568ab1552443494129e15ab28b31262bc652520af53c4093b49523))))))))))))))),
(br 134
(br 110
(k 1 0 0x0)
(br 135
(br 89
(k 5 20 0x1210ea4d49f953122254578a715a0fcc789b11e8d8c126651c92897)
(br 91
(k 8 24 0x9faf255ca19832e25745445f53f4f44d5bb29249424aa8961182a38a8b4a0bc0b98fa35d3b16a50d3f24a26c39a4211b23a52446d3514e9f9090aa1cc4d8b0a4a2d4c903d856aea2644d9594844f4909614fc8d8b556c32aa38649829989297126626a64ad22ae6b43a91d2665a49a9254a42b45e8b51622344ec9129620c4d9491594f4cd9350ad5a4848a99253049992e0e246c908b52b25949994323ac78ac854c9aa524cc6b8911c4b49211594fc179794544d41dc6d13651c25d2905089b25c58a4a5244a52104d8a26084295210626c550a394f126ab9354545b45248e96d2520ea4d9951516143291555cb88a888f22a5b55511d5944fc60ad20928f29495b2aaac8949061514ed1b1f418248a120e22ae4ec948c92d23d9251cc27e5692924a24c484b5152264b491535d77)
(k 8 27 0x6b95934e142ab9554ec5e47737632454c90a4a15635cad12e9f89fa922c29e98f26649c948244ab1854a4a493324e4846052512938446cb90b15bc4d8999291f4c109a93d276574b399330a5598f28e524b89212528e855c9391b2ad5b09aa4a2526098f29e51c6495b24e5249e9575a40f690927193494d09692ca0fc9993523a4fd431350928f22c26095751c4593f05e694709790af485150539252ac8492127a1dc4d9492ce35c9393325217ca3890a2a56c6f09297f11e4f49d95754c8d8604475573b669cae90954c6ba7e4849992725245493)))
(br 165
(br 133
(k 7 28 0x192a38265212922a4aa96e5a5251722541511ed2511626c5c86f30e0dca78a388e5f9650e128a525570b11c2514b49752ee59ca48bd16e8a84c4909672ae238b728c384ad13b4443b89896a131454ab16550c4c45f8c92a22cca49751c25c4b791112e55ca293b56415eb0890a869f892aa60b74c44c87d1525bcba8512aa5a45988d16a24aa293335c2bc99a6a29255d17)
(br 139
(k 6 20 0x2ce848a7064a66b096331a609592765941ecb32ae1b4a985448512a594a49350da938608a4aee928a89434445a8888de26654cb7)
(k 8 27 0x9fa4a0ab11a9098259c6b9651574cc20c0f2304b12225583eb260b12ad610c128caa9690b156c5dcb30ab284ba85f895142574aa9712c2134409691724a4ba88d4544941dc568bf1824f4468af15922ab08b92ac244bd0c1172ba89b05f8f61252fcc116226ca166c15692846a42b2855a1216699a8e24e156609922769a8165144a72ce558458fa2bc548379661225682a4ab06e5898f13615a50a362365a846cc91110a92b2928b885ea4aa889aaea262b39452fe4f4b085dd3f4ec4455729225c4d4aca2a33e182d29111151e46b8c92a25fd2909a97f31e8da1255aa650c1921053f066cab49446a8e2769e94f0ee2ea3e9691154a44848dab624a4540e655a36608949212125149d95a4cc1222bcd297131e0a2988ac9920ed1b4d40e68a91b2124fd4312924a46c46cbd26c54c970aa8a12768d9572d428e4544b96a5882b4ab444b7)))
(br 138
(k 6 24 0xa14bc4c9332d4cf1262ac2b9652e21ecab8c129249494aaa182494979792c6514848aa9565245e470a7e2aaab97e1c24bd0b16e48498935)
(br 144
(k 3 3 0x2224a444565)
(br 136
(k 6 22 0x23a28e694368572fa564b295b2c663c46a4e2cc5b90b09fa8a5f455d1d0ae5a42d88d1822dc8595d0f62552f12e45c2f6bca4a4a498885)
(br 170
(k 8 34 0x17e938da25e2a9750c123c56c6f0e226ac08911622ce56d3b0972cc1b57908b3843255912f6341274a4bf28c49c5788b2a62cc949771ae498604c12ac13331a2e6bca5ea493b2a66149e91d4fc4945995a097932368b331a5d48e8c158c35d0b0b327e5a84bc5fa6654c5589127a474bcaba2bab8849467b4a1c48e9752c660c9e93b216a88ac8b12b660c8e9512e22929d90b156a281824da5e56cb894330a4f4569511ae5b8b493b16242c9f96527a4742fd51156192ad8979c26144bd7728aab849c9a991324519c52d26c46849914f6945696312f2cc408b12e230492a360e1169694b18b7276998912a25dca98ab0b32eaac89fa8a25e2ccc09692ae51c4b96a16e85ac219e4fc938c92b2594a986f15656c5b89d94f2ea8d86492a2363e88d8ea15a5989711b2d509)
(br 90
(k 5 17 0xb394728642c8b95929249c998952644b93f28a624ba881)
(br 95
(k 6 20 0x26c9922e49433d271272143844d9260de24c5f070a5e2d28b91d2524ed571252ac24e928f60c149c730c12bc3050908d51430470897a1211aa28750ab1cd431720de33cad12525449ca3)
(br 153
(k 7 30 0x13513516126a694ad9270ee2e46b9810aa7089aa1228e25c548915152f2e2292ab8950c1214ae8b4a521491929794749411a3794627e4d4ad0c1169495311475441c29a96517a2a43a89510a4945c8a30cf2b458a860e1494978a392f4a4c09092ba54456885ae64f48bafa26a59d1b092a628e93b)
(k 8 33 0x169182928a32b661c3da4e0ca1c22e4384a4aca2a4518c15a4c697515a0be5e87097504a5089510a2d2928750a7a6a8b95d09522e1442a9614252f00994c45e875324b095d1bc59a5e11ca788315a50c60b060fa234b714354445c97a8a1694944d9091462b4ae93f2c25d48d8b72a225cb98855f42862f4ae94f27a4d4ba8b751cab87512e1ec4a8ad11a584a291b22e5586483793516e66c4b94524a97926292304b187512a604d288516e5c4ba8b328a42404da36494b8ad2424b791717a2543a992604a297f4c4568324a1a6225ca39492f6b08a3aae4f4ae951061499324b99510a129e2b4b99512acb193d17a5f4a39090ea5153f54c12746d6929e5d4be93f13550c1dc2647d15246c368b712e2f43a885146254568b31ae978b912745cae95133c4bc84a521b12649789b2ce5ccc494f2ea514928cf4748593b)))))))))))
(br 135
(br 91
(br 148
(k 8 33 0xa5a2a096a924cca5947076544569092841746d116164454a90a103a584348a92641645527a614474d103ca0e5e828e53c99b968a8c2aa247525050a2a5449295d2c235c8494f2764f4aaaa6388838a9a2aa085389b15a1743d8458711f44b94f142429350aaa0eb48124a71360d44c8ab15a52853820c469361a45249714e08ea996114f3445585d2123883ea82608304aa8e227a9284f47156c9994105d4d42156914a8d84b4a115e544c297524a3345694114a694609d20af2ea5ccc194f296ab93b23633ac288a9d23820d27494a2c2af89e9151066b88aa6a9084f5753821c43285531658423c2ee5e982284525072d24cd2511a2ea2151925a29213692a3a0c12848c91b1369a89290729cc9)
(br 75
(k 5 18 0x161232142265251162f42883e982136908b515629217a9f9d22828391e0bc41c831212b468845)
(br 141
(k 8 28 0x12d34425a5089b17918119a304b694f16229c6ba829fa4a2f4284990c10c11d47d13f1441be60aaa1554fc7115a2d4484495771be554a50d156c14a3054117a60c369932c25a4a19330e22649f8b51414953d0b28bd13226d772d24ccaa9531820a52852d27a2f23246f921494284715640da14234e9aaf22d53f15a1a2d282f1922946f84f4a50da4b4b8a4214ac7a3a092abe53cb48c9504b09712e656cb682f31e5641d54b0e250c998d114b4f5070a526a304838992e22da909334241b424a238a5322594c793d504a799315f56c8392d2d28c8a898f30a2d4b68838b8af253cb493d30668c3d98f464285570a0a7a1c51d1550df294ad17114a232c2b3214237c5691954c1f4bb8ad286908568a520e62cd79191855e4649090508e2aaa7e30a142aa982121214d108e942182689194d53b)
(br 85
(k 8 24 0xd614222a21491114478551d22b46043282d1c45a8538345354545e5251d23982f15b0a0aa69f82f0a22d48c9a735c26a2b5151d2c786892510a4f45388f30428e55d530a24ac9a9a52822bcc79692b630474b321828482bc4593f2aa35c2857916a8a88f15a2b2388305590911ec179a94b44552b0b29a29d8e90820622bd191155b484ac20a90834b49288a5282f2ad9774ec6092d27a3448a856a6a494848e94841e4294591252445790923a4545945049135c4988e9320f61654f115464aa8468d606d0148f13f30a5a4bb9530aa454aa90912214aa38a23a4494c116abe8508af24a2d4c9)
(k 7 22 0x9d9330ca8394725650c1b5250b526451d1527a3a45682760c28e94a52c73037d414941cd1d2e2604589192962bd1508eba24553f16103ca828a88d2b653c5a8b11a24f4848515e41784947b32445436951292564a593d14a50cada8e2ae37d2b54c20e998399150e94fca390954c29ca512428425ab091e5c45e8509a25548493d276132928df4d42763d9351474549e925212908504538912c223484921079284471364ecc1)))))
(br 85
(br 116
(k 6 20 0xf6a393f1851163044b93f11e2b4578d15248482bd474648d894a4225a51d430a48914a57713f2524b51d13f2c4153254af5040e6c785d23a694b9)
(br 141
(k 7 21 0x141304504aa92554c285210a54f463c9085e59c6949093d2c2424b4a861823884b46091d17234429d19212744450ab9820d6b289532246468a421745a8b094f2b2424949af0ba1ccc88b52d2344aa9321c447a7624a4ed790a74d44d44ec2b492941594d734e23a5a8928d72444d4e113b0ee8c909077304144ac9192122d41c4b9091304a70a135e4f4a194a2f2b3a7e09129cc9)
(k 8 30 0xe649c6b9552964fd1514a22a1eca58b12ee55c55d2712e25a09728eb09272ae5c9551060265099154ca88a1a1231e528e1304454b092a2928e88e92d4f41ec344974ec0a55251512e15a8490a26a2ea9da560974b4689872ce2144a8d724ebf8c90c10c1454b0860a6a25c28456a7635c504950ad2c4b291d03995a4ed7d07f12ebb86b8e21612943693f35e5945a8952ee1c44b99d15e5e435a7a908ba9770c2aeea78e124e51c9ea520af284294ad1ae26a8e852a4e2544b9320488d72762d4ad1c24746487125aa191e4642b41cc5044883330a56a2a2f43684592123ca8850a5a11e49ca187328e2f4af1694d422c8aaca09151c8517747452c654d597725a5fc90b1619351d6506b8bac1822a5794325a5945d192464dd94b54c6ecad29e9f8285472b2528c98a515e57cbf957304214909351321c423c388bf1b4568a092e4a4c98a538525)))
(br 154
(k 6 20 0x4fc5794f4945dc972562e48d8b50e6384b392702426b9191729f85f2de63cafa3653ca38539820a135c378d12922fc4d8b929ebb85c92e1cc5aa764544ecdf)
(br 73
(k 8 26 0x27a49446d5f0a525a13f1d5250b6325411792322d4bd12538446c528af2d2384af94911c35c5293242446d2b053ca546d291661ae474df54c55c5f1532d253c9f89f9024b9970ada52839212660df35ca78470e646c9488c95510a35c6f94a2d42841c450a36214958e915a25a5f83a49514a2b4b903da5aae9490bf4cc4b4df1992c246ca19732da3a4ac9492664648f13d37e63caa9490aa8e82fd550b374c298a50ba6bca785f9322b4428508ad2b62cc8f0aaaae578e94a437e38696894b4655cd39491be4792b57d070b31a70ae5092e2be2e44b81f88f69c5545717955c464851322b4379532ee4846ba7e9d823c6f9430e22b48c9950a25c47089954c459211724ac998d720e15355c83a528a835c504972e65ec3da4a66c5298f25a46cad97729e484af93f26641d671151410b12bd530e925c2bd2112525aac852aa24249596912941cb293d26656d27)
(br 92
(k 7 27 0x4d88b12a1d4a18571222bc478972364fca09091470a51023a422c469be1ae568608fe34a5e54f0d72c4a3829ca111a838468df1cc304af0c12fc3049111e20e50c6f9791d22cc950df1d21c4a08c127a614668ad26646c489092322a4578bf11ec88115071573043c85b16635c748ea3d8aa92e9d88eabe1745a8e1)
(br 157
(br 163
(k 5 13 0x1192ca64c9e9572863a48e8ba850955584c992115b3a45e8c923a1551ed574a4378b5)
(br 90
(k 1 1 0x107)
(br 55
(k 7 29 0x529653a40a50a5232b2a4263cc88c90e22b42e94f0a15e4688e91ecaa81ed3f2a44d8174d71424fca789b2cc3995f13f31e5fcbb89b0e657c8eb2614a1323a4569663444f4b10b363c468c95a51b1be2ae1cc8f16156c3a897)
(br 31
(k 7 23 0x8f05f12d23c4c93d14a63ca1a0e25abb8ad2a647437cd70574841fc1ae5085852d4649994a1ae2f8df11e3044b49908d1c413cc923a1062646088d4f4748839a28d8689092ee54c6b9611611ae46d1908e588838a108e5f8f60649422bc8e85f29e1fc688ad0d215caa899136294ac95f41ca98c89ae0f660a521431ed6f)
(br 199
(k 7 23 0x838cd91d0d115a1ad41c7494308d66ca75ec3a4471291fcbb8df1292fc3a4a1ade0572fc7503a4bbaf655c56a52244ad9bd0be4a8aa8e91bea99970df35c35cc8a360572948d8a91a22442887f32e16c5986517e5dc29c5f8d141c4686f8ea2525e8c91cc2f45d11b0bf4a4a98991d237c3f8c12147b)
(k 8 24 0x1420751325e48e955053a9e8c9091d29f9a528637c46c418bf2cc7b02b9211ecc10e625c46c5548eaae2047489530a35d2911b057304ad96512e5e84b9922520950a915ad284b4572eebc846a122bd1b1be2cc5dcc929211a9584b4b2ac2524748ad2646351d0851b15542553d2322c2a7864b8a34474846aea132568aaaae2f469ca712e2bd290688835c49f90917e25c579852924acb11ed07016d4fc58577484548af28647405a90a7a165484270415544847346c1783f8ad41c41cbb9660a129c9e982142748f62663a4df0c125ca503da524b4848bf136294b793f18217e598df095324909530a525c2b86614a41d5f))))))
(k 7 28 0x302166969470e2244688772e2304a595154c2ba554790992842845706f1023288a95d214214c117d2441f5ad1162a651d771532549683b9471d42ea9092e94893a122a28c8528970972cd2512514725a8a95f0d255454d5116a4785c47916a23c8c94b0de5e8b08969029f8a992d5942949693f4748d8968b50b649c22a8212e4fc8d96112523cb1)))))))
(br 131
(br 110
(k 1 0 0x0)
(br 92
(br 140
(br 103
(k 7 21 0x865092601098d2842a8431ec950a60ce3b8389221cc05e2185525a1fcb3931234114790af8499661c46724e2045f8532961663f96a11a5848f04bd1512f5d45a9425c50908e94128e5943b8b5187634a594214c4248a91e49c5b0b344423c59898aca2549b07909e2fc9e8b5136254ad0e096a234888570a62043c94b1361fca5)
(k 8 24 0x8588a91e29c6f8670aa1e442c810ad1624a88b94a2ca5f92914b13325a21652a2e12a2d89112e14a2842d13109688e8b8bf24e1f8b2a822ca8e83e91714297899a8e22e2fc5492d10228c488aa1be1e48f088949282ba95d22e3a83a90b144276baa5211752cc396608d42c8482d0a25944b8811662c4a5a2a3d8b511705b1fcaf859a76276578771651465f8968a893f5850b11729425eaf8bf2528a82d8b525c9e8b285f8ea3882788b1521c43a95d0ce1dc4a89b17e2d4ad0b54742be9d93d12253c19cb312e294a08b14449312d04a95723c9f94f34e6742551717e25c9328e07d24c8488f29651c42c8d2361c46f8f626627e1ec47a5e8a8408470ce28c3896a2124b4bf850ac253c9e99d1be09524da530a4545703d94212e2291d23629c9494a12d0ea2c62dac22c28b85a8e222eae8b11a246c6fa6202048f24cb52cc4b))
(br 150
(br 104
(k 4 13 0x5148887d08d254488711263043c8af11728c8a897)
(br 103
(k 7 24 0x3503d8b3165099a8252cb2a2ac387728ab09422c22a8530fa14225e5992923a2e83b9631451025998527a1cc29891194348205872ca4c4598019411412cc670812548b93b09e0b63489891a52cb503d8ba584b197e11a0ee5a85e07523cc102a42c8ce0bc2106a1cc298812e652c0cc8d294304509361715d45a93d0fa0bc790b30b52544889b0fa1ed11)
(br 73
(k 7 18 0x49c0aabca766941fd1702f1dc4bc55d1725c4ecb313322e1024b8752d412e8b8af17723d6307d11a3884ecbb8f645c8883f0a62d44d97e02da7e9d87d29e13f2c21dca89170e61d43e91e9784687d14a4b8bf236af81c51712e13c179710ea5183a95f032a8a4543e9652841953b14a22a4b89b0751c46144089b33a4683aa2214a1d4328711422884cc8f1cc26206a4793b174888952d428413c8f0fd0b)
(k 8 28 0x1949888f15e26c1ec0f6a583d842c5313c30963057304971be09651a2e2e2b9885abe09c5442886650c5994a16c304bf05389d94a3d8712c612caf82943b9712be1748d0e28589b15e2cc5188f09516c9783602a54514e11c528772344892f04719c668468ca544598f657c28a538912222944d8ae0f62d83d8f21c4168aa0388f625c609a528623c2591a2922d8b34a4305151110ba304388b314623c4d8810ae3a82b87b14a1f85649da8a08145d6507054b45c42d5906626ca51454742354108b94a28852a5e09e6d44a8ea17e474ac8710b65dc1f94b12eba885a2a05b1ed2904b860a162babe50846895142544b5))))
(k 8 32 0x5724c99899a762d4ac8a5a2a1d4bf14a46c939291150c15e4a3933256174b8866cbc94f16562cc795b2365dd1528a51cab97127e4ad6112752c27e8aabe28a9d8e927a16a1021ec2048f0c22444683b87b254518508ba51c949712bab09910b0a66704ce97128657c5992f24ea48ad0a130449ce942451424d630f653cab94b27e254469152f249c9705099e24c5a85088a96ab08e94c433c948d219e6889d9152c541024d2f276a094b09b14a67a2215f2525f94f2f627e2d498a364f46fa3a05516a444c68a32c6a589325e5642553114a4a48e8b31be8b80bf4c55f16269c3994f2ce4751515f504ab81d54160c4c4951335d41542fd310fe174579590f62056515f4ac2d4a52d2544b89172764450b)))
(br 141
(br 103
(k 8 27 0xb882cc3d88d614a192d1525bccd9273244c49d9592841cc7907b15f28467c4782dd4b1cc3d87f4ec57c791772be49c949332c6b983e29ed18188694ac4ecb990914a2848e96a0861cd8f1262be33662cc796950419daf32e13b5cc5aaee2f2b6894ab661c8a896a3a5bcb1850a8a49c1fcd124a33e9893d1872de505330b19335ccd99454ac27a4c5772be494d183ea562ee8a8b8a32a58660afa825c4332764f4a1b060b08b24c45195928a5086489e2c2548af9661b45e8790e2614266c384caaa282988711152145547925430e58caa87f24e5bca89454c4b52125b411e594aaaea5a4989871852d2999272b65bca8a322c229e8c95914661cb79272c61dcafa960429662dc5189914ac387d08f234389831412d53d0afa769285c4a124a8e860815cb19224c4929424642342f1321c4d10518bb8f6294e19af16a52d414ac47)
(br 175
(k 7 16 0x7d1be13b284a58c3ae258c4ed8f0a9614b689494317a9883896a0c94eca59692a224cb198f2628c85a9192b475c198a591a56c3896d15a554ca8b54ac1922d54105a90a2c51d0a723a5144511616a8c8988b542456a7e27e2764a49691d24aa0871344b7)
(br 185
(k 7 26 0x12d14b494192508ad08324a545191a729e494ca9852f22b48e9bf12aaa8b881e37c5387f32e29ea584b0d3aaa4257711d4fc2148c9452ca424608ad13f4946f92d5041615a4a129e494a596d1a22b48c8df27e198494969690ba24d6734e4a4a29512b223269d4f23a5dc5548ea82142c78df15c1fc24ca15fc5b4569092d53b)
(k 8 22 0x17152d2d0218d615c968a139e0ca2f8470969255dc730ba97129e584a715a24a5985c57f2844b45b89e3d8d0896aeeab8198b30e65fc9e8c115a614ab95e37c16ea789515a22c598a74fd3b17124c4b51d0d169c4ad830959924c5290c293f2562a45e99b0ee29d4b2d41141946888f4b42dc2ca2349895559c66d7f15c464af102474a18a72ee14215d2d02294b4646511e05704e174d394b14ecd93d3266bc479669d81f4538b115253c468994ec594932321265985bb4e0b24d812485284214a7b1e2ce4a8a18ae648a599f32e624d396523a4649992b30e50cc79630663984b48c93f22a4745096e254408992d483))))
(br 148
(br 150
(br 100
(k 6 20 0x9394266c2297b19eaa8cd92f0cd1365bcaf957584564cf021244a8917254132bbb2a0a92545ec4087319e9d94f16e45c8d08492ac28d38ba14245c679852c2335491591229e8c113d292a091d)
(br 89
(k 6 19 0x12f2ce5dc3f8a714a0f64196f11e0fa1a44889914a0ce53c950a111c2551113b1cc3345d0bd23ca099e31aab85ec5099e55d5f07d25c4bc4cd4945c2f65f8974f416ce9)
(br 56
(k 6 19 0x4c8ac8a88fa0fcc88499222aebb89b22e5088babe2eaa28aa857232104ac85522a585491822322ee4bd5528a29c2a96e16ec284988d12e614ba8c10aa45c5b9454f426c8c8c13a41f45b8a934445cbd)
(k 8 33 0x3448d08d4f48b80e82e8ca5089d92f23a8c87d05bccf28a5549e8a324e55c888509523d88b15e60c5393b02283094228c488a514e3d91a57c2c25549e91923a5045299e2bc20ca71ad19e88899b0622c4f4aba2e04199e22abe3384a97a26c0f6678952be15c28a22a2e2fc9304685d1144a96117a68819ca19872aa5fa5ec781466788a6083348d14e44404a9523d97e1dc204a71146080f9222f429ca51360c855561115344990c1161174970239427488f0678a91360f69d91a3a412a31e8a8af53c25ec7a4e5d4c5846a865c4a880d4954eca083da8a5086797e2b6498c7b2619eb384d9610ae544408c128252468a6612733c4a92f0d12344993d2e2dd89dabe2ce53d1717713363c4cd1728657d6f09911a2bc4d83b25c464aa97a2d8b7))))
(br 175
(k 5 15 0x6491528a254689492325bd7b33c3251723a2ccab941)
(br 91
(k 5 16 0x4944d8551163445688c8e245428492ac2998b6aa2232ae89ea126bc52945)
(br 140
(k 7 27 0x830a4a9ec397f2e605e5296163c1656913356c5f99e0cf067266524aa87314a5cc7b61c31ea79262fd2f26225e9e852a760934cc8b13325e25c9d9662d2454af0cd9553129997f0b3504dd95b27aba8ad8d28b34cd510a899ea389daae19e1f4549571272ae498972f40fa9985049292f0ee678bd0ea4a89b14e13b4cc4b8bf24c478ba91a2825789990a4f4a395723a64899ade34e5ed17)
(k 8 26 0x26625cb985b12a424c69510d388eaa95d15551416c7324a17f19e51cae92b33e454429872b64bd090214cf56cb98af2c21c45989b2f624c2e6aaa761364c85cd7f15cb78b787b51c285bd4cc4ecb98ba276ab97e53c1ec2ce5545b15e3045e8a530a4f4b695d2a225c53da52aea0a4e29e02aa12544a38cf5545bc731095f43c8af12e266c38aab5a5244c52710a4f47b147494554a49871825ec285512624f52f099a12262b496129221250899a8e12ab989d95e12ac28c110a468d394f504ab91d3244f517)))))
(br 140
(br 147
(k 1 0 0x0)
(br 103
(k 7 28 0xd9a962920b323ca78a7ace5fc11e649852baaa8b29152ba2cc71049694205511552a25054758456a6605e871554b4848a96544cb96f30e63cc496d2b6524af89d8814bd611d22b4295112ba4557b1334f451ca892f4c429e524a8a6652c8a8bf27a51ca0a4a28e3c91d)
(br 132
(k 7 22 0x13d2628b92d0408a7a5e9696d22a574989512aa4fca082cd1709694a3243286910a3d84788d24d3b19a097204b5047a765045fd2f16a3a49897a25e4c4b1897a92504b7b1e16a454b708f11a10225c5aa5e4c4b894b1d425e4093127616e9fabe2de2a28b8b72ba4fd4758445cb1)
(k 8 25 0xb9859448a2eb7a660fc8891d2821250454716513327a51c4735e5058f16a07b51c7316f56caf89d9312ca2a28e94117a4f4262af9921eca3aae2e697857d4745451c24d7331e56caf92f2ca5b88e93316f2662bcb98b711c5a91525e9f8b08505612b69993f1494f48891d61c4ecb295d27a5244ed3f2fa23411cb115e26c3e8b0a225048e92f22a4b85782f52529617509c1265787e58c9787512f19c604b4a8e99892aae1422948a9162f62c4a496324a2942950b222a8897abe1be14a23c92a928b84184b8bc965216254199492e21cc598f658c4d846946528a919224c5fa5a0c921623c5f9952da24c1f8314ec979474fc454b558442c7d13f47481))))
(br 162
(br 95
(k 8 25 0x62c2b43992523a4b44249694b109204589251f51728255415c548a72ca69ca59172ae1448895f25647452c8b93d24a96a760a11cc45c988fa494284929112042c4d114e3045485a0f6142498a71621f83288a82c942398a91823a822e99a762924c449a5a5782853b26c2928b99a050a124749691127a4c4428e65a84253b10945d4712d29651c9d84d87d424ac94127a4448e866a4a09e494b796310a4ccc10732a4525311b30f66892733c1024691d2aa4c43891124a1a4548851152c45a85a9363350b)
(br 139
(k 7 21 0x4885c5311f4b283e8812a24741a8792ea444928573448489899a2a42dcb50d133c528469791cc494228aca92164408a590b2c22165244d0b22057129e2d45c5511615945252f1c1292848b0a62474a10a488d1f49892f4f52d)
(k 8 30 0x4944c55f2ae4ccad94b396266bf92b0f619eb8884a7613b2be2a4678508e65cd2f3522f4b192b12f29c25d3d18d23cb8850852aa25645eaca2ca4183985ea5e688e926219e294af89b0f2614418a70ba2cc928972f22a4284810b88ca1cc9598f30a3447b0a227e4acc788d2e23a8b891e24a5e867a6210274a82968a09711066545055f17a5ec256494978df2853b16252d550b719e2a4234d11d2888509490ca1e4418cf19a614ae8a91752349e925111344568851628e8a595f15f2dd4705087d075294284831251dc2347104d2dc5645104babe595311312f52d16107e8a84b439851116204489422a428cbd162478af93b14a144ba8851822a4588bd26c4551d1552b4495111d2858294398752845051528e10a4088d16219e2b4c7abe142388a4a165b44b4e90a0a5a5e85ea4e25e33c52a222a29e89691115f1653112d474b5)))
(br 147
(k 1 0 0x0)
(br 90
(k 6 21 0x8f2852d0c94c44c51129611430a84915222498b1064a6658ca596d5049f8a08d20fe528969412962954907319e5b4328bd19a2dc589472964fc33c6914a9e82848145c4bc399d2b0899a1605a8e8ad)
(br 71
(br 160
(k 6 19 0xea0731d4a107357c4289b0472441682d8649061f83d95210911c570a12044ecb10af8e62bc4d9261632841ccc933c6f4bd049abe61c9985099e11a33d7317a1426faca12212a6496d0d20f68489b25c4b4e9)
(k 8 31 0x12b07b4c4b485e99e1d45b8a12e655c859491671555bca893d30e5dcab9172be92827657c57b362c4c3973292565612169f884a5e47450c10b26ca119a1424089117a58c42cc923a30e9795b2e614328591222b283d8ea2ca3e8be84aa6250d950815e411a2c28b87912669c952eac288ba9225e2c29e8b7aa242c45c42cbbac2a491127e928a184ed61544495492221872553d23a24a3e99e2d2334678991254c49e9111822f446892b0a2a4b715f15f0d22f425449992494a88970951654c50b2c6b0949161093235590a1262c88af88d2ee122858a927a58cb70bd12a8885099e21620c7309b4745952f554174548aa0ea4948e91111a17a1ec888cd23a5f5310aa13b11a3d97d2222bc950af24c565171511cc42c5092f2a24749da861553247d62c4fc4fc3895116e509d2968b293f17356515))
(k 8 27 0xa385fa9225c5552f0d65c533286234af8a4a2a3444ac494cf31e57ca392f12e0ce8584a9265b4688bd0d22454122e2120993343688d2ea2bc52cbe9651be25ca52845498522a15434897a4a19eaf97117a0df29485885a4a29c298a31361cc5f8c91523045e8550d2175411091424949310924a8b89292219a6884c8baa2e1429785521224ca19851a2a4a5a2ca654a092501ed094eca092f554bca7a1494bca09d20974b4af8e928e33c8b92f0974942d874b7a1b44283d1a21c511))))))))))
(br 132
(br 140
(br 116
(k 6 19 0x22a1265089d94a0f25749a8910e228c9092d24e15c8a94e1dc4d5311622624b4ad94b2de4b83d8af2424b45295611e15a5596e2b64549895f15658547)
(br 111
(k 5 15 0x5947b17a4bc648b12ba49caa93d16e57ca081944aab65c931)
(br 183
(k 5 14 0x15308d17a2544287915a2ca9d8f661caf8a513b19c49927)
(br 141
(k 7 23 0x2894f13113528454c7b11633c2153f17a0b11565a4853625d48f04d4a0b3226a8aabe4d89f89a99ec4864963276b096e04533c559212b64fc588b32b4bf8a99711625949094b32253cad89fac22ca528bd0850e29895159c4fcd705688554d27061d631ae69d352ce1ec528b32c256c538bd24e12632459a7e27e99858cbd644a78b2aa24ec2a637a7a2552f)
(k 8 28 0x1bc2d8372161ec3e8b111a40866d1729259d531362142f8bc8ee51c4a8a3ae61fc5385397a1024cc970671722543b8a717a25c42a7e27a4d48a93f26625c9d8bd2b42a66793117a2c254c54d3d2928b9151474fc4cd7306e2a6198194a325c57ca761c15f06c6f0ea22a4990b0a333c5ec5a88b16213c5e9ae0a719c7306f1dc5ec998378b354d1706f51c12abd83d94e0dc9982056107e2c4d716517b2d5170e615345d6316122e5e8678ee19ea38b6332594ca9750e6154a48851652f456afa10245c9723c2ca624ae91525aa99cd36e684999831533428b97349c4c44b9690b525a53c52ac25249f96e0b9284bf)))))
(br 150
(br 116
(k 6 19 0xca5e87712a24412e4789112a3a89332e29c1d8c10f633c4094f0a79021024b8a7284284b707714e3984a8772be4fc4b8b52ee244ab)
(br 111
(k 5 18 0x11a4ec54c515612e24eca51172cc3a899161554c283da7a1692848313b17c5b9310b92fc648bd)
(br 136
(k 7 31 0x15d0751174ec478af13622c2f8712be2a64ecbb86ba2e4c8b317e12e5a92a14a978528aa9021fc338771ae2bc5989b17e2c86f1825142ea468c12ca5544896317e0f6558510ba5142a84112626caf88f1461c45984993b2d40e97d19b12a1dc2b88d1d423c6095e5c8144a513b54c9494508a2623a9551f425c1dcb917b35c5a8c10ab2be5fc5184a96a304ac9534ac338b30972fc4d8b0a5e8583e8a50b91d4cf07d28a2d4b7)
(k 8 28 0x9d8b512eb0828a524652a65d48a833b6a3244c85299e2dc25c9b33a276aa96516ab099926a508a48fa2f414a5ba7a30e42c9a8b314a4f4af92a216304810508609022448a846a16174478550ea595610e21e44a8b510b24c379721332a64a49f9170f21bc6797d28a9e89118212ec889e97e2d45146b8539152ca0950824794935ca28998e62446488d14a0a525c9b07b1463b89f89b2fc17439982b08af8fa5083889549c1612348f0410e253ca10ca1f41ec9305325424cb314e22e5cca50cf2fc57c52849a2e4a4488c1166519720ae9362925a84526a5096e978161234518a1304b285d26a1543a8712e45a8d711e14a4a85096e49cab))))
(br 100
(k 8 29 0x11b09326cb098d2fa5145952f09b02dd1b31a514b698929e1dc5f8c11cd350ba2364c5211350255543111b24446c450a7a42a1842902121262b299a5089ab0a2f44bca296115650c2796a11b2f46156d3124bca784c921282514c4871594408451f4165214bd282264ca88db0a0a2b48ab2aa0c4554b795f4d44085597e4844bc452c29e8b28215453aa704810afa5e5e94316d1d41d555085614b888da421545a9355d425e93897855aa60f6b089d8d22444d94e19caf88512617c584bf0ee25c8b90b2544bcdf)
(br 95
(k 8 30 0x558ee11a2c28b846abe0fcc116a11a4283d92a28a0ee51cab27e5183041f88519a1f4cb84d2342351712a2b84a8be0b92521f4c127e5948588319a2d41ed4514459851cc14ec22e3999e26c4ec1fccf19c0730fa56a86144338a329c1ec970a2a8634855860a2e4c84f5432162e43386095b2964fd470ae17c5989727633c810de0b345cb111724c57c2c4514ad25c598af94528c2e4670bc8b113d24c972045dd2914e07714667a8e2524c4994bc4bc62d4b0de5ccbe9552de33d2717716656c6092b27e49c978b08924c41564a93f24e4bd6907626cb294116215433c608b32ea154989651cc408b512f051a564c45516a15645c5195f25e19c1ed410862d495145304b944445cdf)
(br 90
(k 8 23 0x9d88d94a5244d5271551273a51515a15a9e852a422ce51c8a8d72665989d85b947485610e924e4b85684533c8b860d550e62945c9174440ab4f55516e1645e92128a4d4a39172922842f8cf4ac0d22c4a199b27a2f48aa362ac4a90b19e2e4499610b727a5bc5c8974ec8b9470ab0d2514398b94453125e12733caa8b916e4fc46ca51434442953d0b925c24cb313342c52412e33943584ac9350d223452451222294588b096e292858a4b2228a9d8498ad4f52f16117250c9e8ab30a4453106b92717c5988d12e4a89797a1722f48d9273a541)
(br 85
(k 8 25 0x8f08f24c294952fe2145847b27a5249890b2760f65389713d0ec1272e585304555750b11ae49ca893b50c1268d96e27e4a49092b16229c54d27284484a1a8e18204546cb197511e174b9292288a393f3a42be908b199128a51d5527a61c8a867a4e2c2a48e95644ec9385093b222b2829d3f2623045190b64c594d70bcacaba8bc92e27a8b849d552b44c4b711b5fca496106dcaab0a42c509bf31e1eca88514c145c7324e5854315551c242b29613a4664a18958ad5845bd211292848a93b11114329d311612aa524a990b27651c88aea2be2de569851628d82c91b05950d27131236454d70832f40ee5c9d2c8a9628624e4acb1a3624ea38a70ad0bc4b93f0b642c888a1a764849a850d6114345c4853d13b55457d8726a42c14e8d8b75dc5552752c50494955073484bc91526ab69490a73a54f)
(k 8 26 0x37ace1be1ec8d29620c2395312e28a8581bd2f35c29297a4e1492c2a98df2664fc4c43d85f14a2cc8d8df29e61c3f8998ee1024b89b11b3a4939494bc9086ba16498bd9332aa594748df2565dca591b4ec16c608df2c61be9594e2c21bcad94b1d22cc9fa8e049ac68d94511542c5148d8ad23c908452525b8338a4a5e4a4a288a99a4d45288531e2dc262b1a3626aaa83bab23a4908748d72aa20c529660623a4ad0b923626a7494512e2dc3b883242a78748fa6784d5311895541f4e90e9524b1)))))))
(br 133
(br 138
(br 112
(k 1 0 0x0)
(br 85
(k 8 27 0x15707726a4b56110216e8e942164ba8530968c12a6a1896aae688518b723c50c5cd212b4504b50b75545f8dd0a595a55c9516d46428e5b8b517e5152b1531a21571cd4b2425948c8a5a8e53c232508a911651c3b98512e4845888111e0b42a8951a22d26b8a5a8660459d31504344568a112e102968c12c623ca30a99630b21bc588973a66dcd6851b4652c6ba824c4a292b2445fa4a2ae59c1c49709551c3786097e12a478d71412b46e9552324acb91472ce53c2853f24a47447957093464e9)
(k 8 27 0x2b219c669421ae96847049abe3994b0fc3d85ec8d32253cc398133652c8c8ea1d25282d16726457c4c97e2f429411e8c97a2fc524991d24b84b9192dc3448c8b312a554205411612ca1bd244528418e614a968408932841f85199aa0866ad2564ca89949423209755cb75252b1252829885b9314fc464bf1414742fd3512d2d455c39a863a5530bf25e2d46084bcb09253126154108d2fca1abe0ca0b12fd5f6542fc608b520428438ae23a45ea8a0662b41ae1452f17e51c38abe2be518470ad25c28ca515f03f08d1d4573042fca18f612f0fcb11d25c8dd)))
(br 144
(br 110
(k 1 0 0x0)
(br 85
(k 7 22 0x14b0951252b457931294ba92b2223a4295470951d2ab89594f2ae3442565b9472ae4695f1d24445698214b6149596529e28541131464478968a395e504888e92329f84446094a3a43892e2d4494294568950e625d4b14b57c688b528e4acba9730a10eeab892a32504889ae2324fc6099227e45ca197e15a2de3052523225ce1)
(k 8 31 0x14751423d672ee1dc468a514f25c5a847b124fc6b89897e28a50c9d94b29e51cb28b511a2949f8bf5244949896e24abf89889d84b9452a252454a5a58c2054b25651ca784097e11ebb97349457cb994b1173045b8e62b29a8a2a7e2964c54303b94252ac21c2ba83255f2c252ca392b0f628c3b8a914a256968bf83f98211ebb94235c23cb70b08852c65d46babea18b50cd4fd571592621922fc3b97312e1ec5ba4a1924093f09327ec4819451877494a18a91624ac5b88d23c4957f125594494a194a09b265751f430459a2224a0b3324b989923c5f93f2962c2888b52544ec3a8a55045141dcbf16e5845295a344504e90578a315ab087319a234988a51c23a519)))
(br 159
(k 8 36 0x23c6096519a0ea978e117a195610e11c45f87d0ce172518991a296868aba2dc5a8385110772e4b385ca5e5743289796a214caa3216116e96a8653c2665cab22b4a88dd1d20a3182182c28978651c45f9a11061f45786713217e508d14b42acb7276214b2a92286b6812e9684b8ab1ecb916e2fc3395910654c25e15ccc95323219cd38bd03d85f444812ce2d52d254248650585570ee9685a96e3848f111264a8855a92156508b0a821c22ac648b517e564a48b750c6e89795a53c74aaa09711a2dc444ab0e220c5f8479462643295d0ba2d4a09491a2968c11ba2ae508ad25e9581747497729eb0a6a00a24b97220c208bf166345114b43345ba866dc16e65c60a5a12a4b95d2da15c428ba12e8c8bb9c2286b386726a3a497a620b38970652dc5e95558414260a56286b28cba622d4585114b412e4445892b2e58508f3244b4bf1d23745694f51446547)
(br 110
(k 1 0 0x0)
(br 162
(k 7 28 0xb987517e2d21cd611565e43b8a911e2042fcab89b14625c55847161614548771ae24cb91671ae615432aa5945e8a1a6217255d110bf2cd2d0a1131304c929e11e26c5b96125e5a49d823cbd0c95253309b244ac85088a136498811ae1365986497e2a457cb10a12ac22e5094a2bea783ea22928b49852625a855d4b1574ec2e4d717e574b88b51425a45cd5316317a97860a6a4749594729e5b4aaa8224a568e9)
(br 165
(k 7 23 0x30415f54caa8ab25d251a22b4554b929e4645993b1d224a1251c258553133182508a49772e4b38b0aaa2ee558cab0a1668c8d14b55718535c6145985998253c2cd190c11564ecab9192e25645b92e25a688b19722aeae96d15a8b892a8e172585430c297f2c63665c8952be968e116a464a79475041721255bc88956969192c259c608851d22dca3a62172b4935)
(br 92
(k 7 26 0xab18224c1ec4cc9722e2c24452f0a1a22aa8a10922b47494a53ca380a309b1fc1e459304a18d72943b95511e1c42e8d14b42a8e915a4ecb2a9212e5f82c28b9822b47494729e9a8bb8a50da1249d88d0e22ac9a8ad1d25a8584a7949256aa83b9115d43894126a2ac468ad4644445a96514658c3b933167504a49812d2544a39352aa3a48c92f4c4474b1)
(br 152
(k 7 29 0xc28a50a6194aa84b84ed7b122294c395115658c8bac22c6a4855a860da2543397b17a68868a22928b5047af63b8c683ba861bcbd9460990971f42c99714a928d114260859d6f26c16e92a669682b2b7963266544a49554b4b2a5651c30aa18c92a251d1d17e4647492f)
(k 8 31 0x9a85dd2f177025d3b23c5b97358428499119142558a31491f55730e2b2b196f1821829a8464509022dd330ab92a5249987d16a2fc70a8613668a5a25e5a4688ad1d24454113b0b495323c6689112a2329da5a11e9594f26a2b458409759cc2959585332fa276418a10e654cbb854ca15246b88ca2e22223d2f18551c9a85a4a899323cbb87b22e1bc4299250c5a54f15a59847a821c225c3857722e5f82ee479932fa5946691112225497a5a4d4a0ac617a558408598570398ae4d8af0f6324958479422922f4489332dc2bc564a12aca185b9a2968709332fc5848529e2b4c104cace57c3392f0a12042992b12e28c9994730a50c204a19491f45994f13b12a384af9512ca2849992f29e504a3885464748a988122e1dc5252b25e28c7489529e4eca39432821c2c28608e91424b8b4a32102598ca2b4a54940d1444959772665052d14250c9a8ad1d24951d)))))))))
(br 61
(br 110
(k 1 0 0x0)
(br 141
(k 7 37 0x15652c53d3b17a4c45784b4a13165fcc193105e14ca892930a63c2847915a4ac9e9350a156437d6d2ca50cada4e0df49d770cf1564bc770ab4444bcb32421422ac2b8c12ca2c4528652224c41998f12633c339275bc15653c388ee9f84ed5524a5dc6095b2a24c49f933286514969210ba4d4ac91d59c6b95716e20c468c9)
(br 92
(k 6 28 0x14923488a2e0b52d1661948c8b1052a5a4645982d07e9e85123a17127646a6a13b4655518217e9894722a4a43c9410952ac454970ea4fc67893)
(k 8 31 0xa3a4e5545552f29e5d4ac9492864ec9f890a6a4740a125c538ee2bc558690ce12a39855a32057942a98bd49c54c7d0990a133c3e97508a48460a522cd2d0a52764bc9a8e92b24749893d1672ae45cc395d24e4f4a78b723a4bd192966f82852f01dc9328452c974b44c8b115a15e55849a6a0f22ad470ab4fc2ad211192cc6f89fa3a19e2c4558df23cab8b745422e52c5b92f56c5293122a9985287d0b714a53c518931a21e42f4971229693d15aa288c89692e156398772521f49593d1a25142ad211ae2b459a2207d14a968952c22c28c91a12a14b2ee968aba624bca38a9a4e4fc49ccf1274a41949728453c790970bc25c5330a4ac9e84b9a24742bd1515a1429091113532454c94a320e655933504166968c90bd464831171622645783992629cbf))))
(br 136
(k 8 31 0xa793d096a5e344428ad2329f85592a17a464568950ea2cca795127aa98a70ab5140e64a8b95044188d16212e0ab1529687710aa98a095129e4944188d2524f49fabe4ac979262625a85592f12a574a095128a5282e48c96a9d84c49f97714617d2d14a6b85e84c92e2d4b71410e94fd211822621d2968b925225aa783325624a9785aaaa20c9d91d28a5048c8ab16e6782e52d0ae2ac908b728a1c29f8b50a54ec4a45caee2c44188d52c2c69292f16a24c988ad2864a442a2e1721bc8e95d2a21d4429692aa2dc4793128a6f94704b96a2943c97125214a8c85aa8e56c6088c99e16a5896525e45c4188d1569384c89b14e344549272421bc5a8ad12a17ca292919e2c4a393b0852acbf)
(br 85
(br 157
(k 1 0 0x0)
(br 139
(k 1 0 0x0)
(br 100
(k 5 15 0x8349c5f94b28a1c2909531322bc4b895162474968b7)
(br 142
(k 4 13 0x50a5a2b45c8851ba4649e92b17e2d4a3925)
(br 70
(k 5 19 0x25a4846e8c130ea089092d0b62552912e514a592b14e49ca38af0ea4d44c8b7)
(br 56
(k 7 27 0x2b849aa620c9e90a56415c991520da488b905717c569550ea2545a8bf28a2623054b13f1c29687096528e108a4839895095244568ae28e5c8a98e10cc369271ae8a85096e0ae2549092716e35c2292e17746ccf060a8e54c4a945296588dd)
(k 8 30 0xb791902f0dd172a09d211b31617aae282a1874a8e14f5f457c9892d2b255ca1a365bca38bf49455c4d46d152564ad96714e53caa8a518250c5b83b8e1454a4817a5a26a55d6f28e2fd5301089699ea096d2aa4944b55f14e2dca493511b16e57ca49312f22b45f98f232199470b126229c5ba2a0180e674a8225a15d3513550c5f9310748322dc0651513550c988d758c3a5471252c45e4a391524a2c4030a728e4d4a194163d4b12d262374ac852a4a51cb28bf51450457c4b8a716e17a7a3161820c91917263c52a4e4ac504a9a5215f5042153527a64c54d57126254518a729251c5e54312e454a594525a2dc284538ad28e1dc284af172294588dd3a49588a0e6594374a51ae2c42143f89293516a264652f2524988970b5464589c22ca578a0ab249d2107488a1222b874a5a15e198b91411cc3a4b114750cbb8d714e49c5b)))))))
(br 103
(br 162
(k 5 28 0x3e89125ce915219c5c8ad32e51c8a8c11ae45c999272364943b8b30e650c9788311a3245f8b5)
(br 139
(k 5 29 0x9e9612622343896726a56ca78ad1ba5fca195d17e2d4649292d246450d7b23a2e49794b1462dc99927)
(k 8 32 0xf2499872c22145e5531065ecb79672322ce9684b06652c494970672648a8a327649ca385052d1294c4b79492b24d4229432764fca7840a8e12411c8f09b15c4b4a195f13f46c49d3522a4849d961022a4e4852914a102504970a9a82a3942102132294a114111c2848f036282a79472764c57709717423c4c947594398b91ba748b085d096a4e4fc5296316651c70951204a084545b1665d4afa521cc54d1b12d2d425cbf1723252f15523625a9789516a2148c91526a4ec4c8a324e51c8d1291ba282b38b92861cc9291b1062345f8b5192544a3a3a08f282374378b52c65551b14a56ca492b2ce57c9789513224c16a47a8625c23c97a5a20c8e94722a4ec599271466b817a3748f4b49594729e2143c82f23252c4b5290e2114398c128620c468b51924bc8d96e1ae12e97894a4a182c198f09483320c25a8e4745989923628c4792716e4ed33)))
(br 91
(k 7 37 0x1be4c43c8b10fa114b992f2564744b95127e50a82071244a087d12622c3c91d1521dc9d89f94250ca78c108a55c1f4df2ce0bc6b8a727a3452d24252c2d49f84b854cd114222c3b8790e24d46523a4ec1794f0e645c978a92ce2952d5144d5330ada8a4544891a25a418554a14a422a508a513252c3e8851164fc3c88312e4849489212d26a344a488517a2d4229411528a8b114a4bc468832664fc90a323248d8dd)
(br 73
(k 8 34 0x12f55cbb9422948e8472de0cc07337cb98552b6544c38b3102a092f15e474239191411668daa62a62d82ba7612f2768c9412a64b447ace2621be9693325659c938a32424748a92f35c2aa8d8a516235ca99411e437c8301f4df232a991a1322bc518770f249c4a8a50e61bc4197d2d257c979331423445691d08346490a2e07725a1f49789514621468aa61a46689b15e2c4b791d04e17c4c93b22e2ccbf15b12f2325248e935454b49312822bc6b88311a2fc8b95f26654c90a521421420bf4bd3130a46d570ce5a4ad85f0572cc5e92927615a5cc388851222a45287d23a2f44b53b35c4184712d45c3c96751409a8ba328530922b4aa8a2a4e294e92de4845f94f2564cc9d95322e2bc9712d2e40de8a92106f2949e92b15a20c9989794149c5f897102474989530ee45cb51574fc4949d92f12e648dd)
(br 70
(k 6 20 0x1612522d48e9352d25f49d94522a54c1426fa2e28ca38dd26213f1ba28c6f09657cab94b10611c578772a64ec288a746c909431211ba4b4689412aa454c1)
(k 8 31 0x752c22cc5a87726225a478aa846ca114a9684c92d5842d53b2ee378968f21144b46928a5045e84889b1822d4688ad0920af1363344a84da8a0b31748116a1bd2d0b55545154b04da5a97898a2a1c465142294971354841bcb90970ad2cc2da520a99d29694107e2e494a3a24a1bc5a847a2a4845c8792c42d44ca8e08d9292e6644aea5e5945a9212625296f26a0378ce12cb99334bd3b15f2c622aa393b0fa1a449d852b64d49892d54ca091d11e25c4943793b2622cc5e8d70f224e4b9621152843992914a2524b8ae4fc5ca321328b84c9062fc648dd12d05448f0975849e91916266c572ce2145692929628c9aa4a0b3a36132081584a10f2244538a914a1f52d25211e5688ca4e12e4c40d97228c6f18254d2f12717261cb197d1325bca5953182a384bc46d572924f49896329651c6f57c305210b950ce1))))))))))))),
(br 144
(br 134
(k 8 32 0x17127646cb713e55cb18b29672c651cba89512f29a5a93915231c5695746428c5f0b55cc0ea4ecb697d0c6204978512d43e8ac9522c64c8ac92a2322f88aae62c69291115a6b88c8f650c2ac4943296e5bcb18671261f44d91b11e2b49995e0ae296ab88315e1fc408850f623c4f94722228cbe87d18e2c4b30a316e1f49291113e2b44c95915624c5988c95e5dc970af16628c8d81ccab15e6b87d51451cc106304b145234c10831ec3b8b2a665d43688f0792d44a89328609924a5794325e2546396664855919222514608ad4fc2d6027a8e5449b27664c5729e25e4ba9609b264610b5444bf8639464fc568a78971ec239430ee19cbf0ab96653453d3f28a21455d630ab15a398a69260cea184b8ee20c5445945488d2ba4fc428ad2eaab9714cc25c92a6214d4ccd73848e8dd)
(br 99
(k 8 38 0x35c8aa8212a3e8a69491a212a9fa1e06bada5254d2f22a57313f5844548d0992cc21ea492e22aa584b9364b42724bd5f26a5144287b19152c3c97d0e635c478b72361ae55a62051956292055b1e57c7910ac29572c646c3f88d28e264bc84aac24bcbb93f22a2c45194b28aa186f2ca25c9995a11b254468854c45994a0a185f0f64b4bf10a4d46451b4c4b9915166294a08b121e668988b717e0e64d89732420422c1f464a621923396328623cb987f264be84309b24ca08470f65342d8790de2dc4b8a915a2c426ca50a088e55856a8a1742dc2b4ab1cc222558731625045487d136262b18b311e6b86b85356d1924e4968b728ea1a1e15643c6694d455250a312a07b2949c9ae3444782c4972cc5f8519560a899a1cc409472124bd3b324214a904723457c8d9391629882387716e2342cc732b412a2ac5688e9f82356d2be18cb28ab1ae1cd15464708dd)
(br 141
(br 110
(k 1 0 0x0)
(br 140
(k 7 25 0xaf8d18ad1420ec478732dc2b8931670b753d3306896720c4f89511e15c498730a662c998f629e5985288d5cc2fe9d8a6a7eab85b8aba7e4c4a695e29a1069893f2be62c2145b8832124c4cd1dc2de9d81aaa2c985ccb3aa214aa597126a4e4548caa9a64c9782c4851425995714d53c2ac7315a29a479ae2de07208335cb998b13e1bc5592d29449a9a4c452c52afe2de25895185234568e926629aab85294619aaf8d0a9e50563)
(br 116
(k 1 0 0x0)
(br 90
(k 6 19 0x296142328b7ada4e53122e1069984da5e29645d5f1314fc1a49516d27e5e43f88113e24cb32ae22e878c92e653c1c941)
(br 146
(k 8 24 0x85099254568c12ac1dd7311e1f40b28ee418af2acb183b8da0cc3e94214ac98528861923181f4c126c49933042aae5985589f2ae59c8b87d2722cc7b0b3334284594a59571974ccca9321424784d96e2fe608669455cc0e6308d72ac276989332ea2a4ab9a22622ac7707750d2d0356558cdaae52b0a24c55cb332e324b1a820d75bc8b9972c2594b589b2e6334ab93b29e4cc608b32ce58d4d09a9ae53caf89b1434b42ccd589f33e2dcc595911e5d4e09792d63444d9972bea08329934e460a1e2622aca3)
(k 8 28 0x15a1a23246bb0a2cc9797922e2860d15343688f15ea09172f25849c8c92ac4eca0abe0d12ad7714b59c0b72b54331659c479a92f23343689b0e21f459b4264c55c2dd434fc11a52d451a2534368a592a4d4499331462cc3489b19a2948e846aca22e53c5987b12a3ea622622945996528a65c9988b9431676444f837a66b084f98228620cb716726c34459d3152c5bcb28ee1a2b984c8ab14a45d5f11716e6492f0a31a21dc3e91d0f2324d0aae9681092acab91d50c408931523244f88d19ac2856aee674c9859a72654b286d050b0a64ccb8ccaee1b45b5652ea5f464ac22c2968a6a6a59cbc855d43143334b3a7e1a214ab09673050f))))))
(br 85
(br 112
(k 5 10 0x1254c4608a307717c24a5689925a5249893f14652897)
(br 107
(k 7 23 0x4595a10c0ee508458188f25694a22a288509111b458ca09593444945d50f64c2952d0458a6204318c210f5b44456115e424bd9631a214a9692604c96e5288f03c94a5686d0e232a958b50b74b4534d1272a484188b0a11dc1b48512a23c5bc9333e2d453d394c412620c3795f326454bb96716a5e4a39572562649694a444445615cc15a3b92b0ad0f252931045344294610988c2508a19311cc1e5151ec20c5cc928ee185190569264b8dd)
(k 8 34 0x28e5085905094a22c5196e4449c85baae042942528ee1424c49689593125a848b505d32416aa4a8215a0328825b94a4d4a296316a324af85f2ee4949884f25a9d8294a12c65054710f29257ca5aaea18528a32ae085284770c24e4888de0a52dcaf94f1464fcc59312f255c8a88d2728c8514a53a41dc710518e922255ca52544f84c86506518c5b87704685d0f618c4a861284830a594245ca78c94c42dc3b86122a18c328b22e68c9391263a48895e15e0f215a508e91325149592d1415e45b51114659450c4716a53ca51924c438a3a03a96123a5b906264609a229a45c3b97f2fc2547492e37424a534608bc8a09192dc7522a0ca468a1aae2328b95e2b4298970ee28c9591e0830591042dc610a61263283f89e16e378370be28c6e94a25c748711312544f8d117e23d67)))
(br 162
(k 8 27 0x29a3845792b041a9a96a621829284fa82282498968af10a3d93f0c15b45985a8e112524cad050a4a2cc479520e6234348b3584234cd1252c40a120c45911126234988f22cc668a32942c497075212584428cd12e6489689688d14a4543896b4c4249752824e41926087b14a45c548b129a454518cd1472cd2522228e568d712e3e8bf09aac211e2144d8930b35846b89719a294588b54c4294ad0c115ab98529464fc15e2c4c10be214348a312e2722c49b1662d428c9323a27e668599c20fa6497e2922b557256031931304498512842e88d08d1c46b8b3106262668b51c296816230498abe0ce259921dc304b722e1ec8a89715a142528d709794a70a4a0af851b06508d711570470a4aa08ca14110a9291527e2fc9c8a92924ec848af1820e27085094a2d428c8d07d444494d7204748dd)
(k 8 29 0x578a30e6968b303a936648b115a9289290625a4a9091574ac4448d026d2515a3a4a4a76ba91d26a1622dc599630da57cab93913e4cc95899a7e324469314642fe524ab9172221dcac97753426c9725630492a1e21e27e8c8e91a23249293113130485095836a9a25a98936444a193f2d446450ca11312322a4c1943494408a1a1e2b4ab8b12824449589735c4c49591713e70ade4794b14a53c3249283aa621c48c8e907b2224944192a28c2549f0c92a45881b52527255cba8c11922cc5490f15a28c5890926c2bc2bc952341a43692d26227ca195921e9a82dc888ad24a464b1a9a2c4999390ca25a2dc58a626b84d89513135c4f8c9214534ab8a92925648b8992868a84c92d0d258cb685921e3246b852a324fc2653913b3044ec968c923c276464a545c4b8668ee2342cca31192ee8488487750c88851d093a4082929092da24a8c8e912e28c9688d1aea490237561))))))
(br 132
(br 141
(br 152
(k 8 31 0x4d47729e2944c8750e726e8c83344294f2345c49913e244608a507124c144c91ce4d8c70ca29620cb3171146c88b285902c94266a5e1ce3e8a684191528a3e97a17a17a64882042a322cc508e7334d715605f07712223428ba69a89a96a1328887d14a2f47905099a126979611432ac738c11463245e87d1741323c87d1921dc5588323c6e89b9171ae52c6e8ab14a31c5797213e2f44d4b533645c518b31724ccaf94332253c3e9621321062cca99152be2c4218611725356728229a9784299a2324684c91728c1222f8f210627c7b01f49959c4dd2f14629e5884f8ee45ca10832946e8e71832ac2a62642509927c5dc1dd4d50c2647f0cd2bcaf8a31cea582d4b12968892a0a6464e9)
(br 110
(k 1 0 0x0)
(br 155
(k 8 20 0xaa85c8e9117284b31ce29e5587496a1662b48e9691322dc5e8ab61416a598e946420c388ad1420be53d3f2b226a2ea9a29e2aa2b4b34442c4598b55140fea78a79063c8a29351ce464489552963b8a08e910259c214b129628266853585464514bd2942848c8b91d29784a91a1720ae7498230a122614951420955c45c9623042e52f1714d47382dd4b14f2c5191792225a45d1751734bd611554742e24a95530a5342e8c116e50ca29691422e25893527ea08b896133515)
(k 8 21 0x4ed4f26a45c2ac2b5172be6454b18e32452850cb559c52d610c94bc22e9a91516626c979672be324b0af201ec77534a7a86544cb8a6a8245cbb85cd35222b48b6ace26c4eca51415850f1ce29a28c31c31c950f614d4ed6559cc885199a2ca5b85ea9614a5944a94b31e23c3d9752822cd2f0b35b41625b8ee25e6b8b19412d25c4aa9850b354c638a0a7e52c55a2a11e2846b92f12a1ae5888116531c4894116716e9fa6a39d190588b319aaa96d14645431d411928e8878e730413e4d4b08a159ce9))))
(br 116
(k 7 24 0x16716653c3e95d2b22aca6aa62329d8508598239428e9514dc4dcb8aee232a089ba7e3042ce51c488c12ee5ccae94d0fa5648e93f54d1507d29ea289993752414a25c488b32ba8c94129a5256117728e58487a8612e2ac9b93f28a26ca1a621562cc9f8b12622625293b13e5c8478b30ab4c44a8ad22a2d44da2212e4552f)
(br 136
(k 8 25 0x6082565594f16ec1896a8e35c4d88f26e4ec5984ca1e25625c8a87d29e27c5597e13f12d26e529414ac9d96916653ca194d56445425d2d27e20459851282294b5099286a585a8810955443e962aa8aea5e51412f4dcad164256ae8bf28a08a9b88f47428e53ca0a562b4b195111e2825894527e26e67d432962cc4dc5f8a1a7e2cc3c96316a97855ada22a2cc559630ba5b43a8c1a7e29447a3a16a2ac4b94628a608aa8bf2c2a69722ba2fc2ac26d4b09918e0aca78674dc1652f66393225ca58b51565f8caa5e29626c5892f0a32fcb911e4a81364c85711e4a8732c628c1e84d1822e44dca50f25142ac7510a0ae3e8b19616b5850b916623c5b89910a26e52c6388f12e3165196d2a658c2d5152542fc4c8fa326958b0945244ae89b8b52c64fc2c94512e35c5f8c7172c18c15c426e588a3a9626c978b52f531)
(br 142
(k 6 14 0x316a49532aa17eae8284ad2aa15ec08a4aa24b53f0a7a7e5b82e5490c895a5894a1722b4a895d10a45c9d88a1324dcaf88f2c62bcac96516ab889f9021726685f8a106524c6689f19223cb3)
(br 151
(k 8 27 0x13f2861cc4797d3265a4a693529e0c15042c2a0a625e4325692fab18af98e2f69b9731660c95154b058c650ee2dc39a621665cd611460a14dd430592e42e4b508a26e5e8508bf2825cc4a8971662c4498bd2d228c4c9a73169a82b4b94fc5149a8990935049b9022c65cc8f13131c2e69ba568a89b8a19722f49a8b528a968a5896abe45d3314b19b4dc9688f126296998c72f65cca0a920735044cc3126212a9d8b28e24b49a859a9217aa38b298753458c2348153c25c56a962c62cc9f08f22a5b8638ad4dc29a9d8b333e27ca596329e292a384f8ae2628b8569ae1262f4c19314dc1e4a55ec45451d634fc15a9b96522e1665192d1922c4528b72d41ccc996327e26e4790a8c8dd)
(br 102
(k 6 23 0xb913e26c4188d12e39ca585088329a52c8117a519992fa22aa996f26e2149d90f0989362d458a3204542887328d4331c3787914a53c5a8c91ce20c2b8972de35c9b89b21e4c917)
(br 161
(k 8 21 0x2fc468bd0ea2943998223caa8958f217e4acb39770ba58c738b52aa5049f95a1832665bc5b9531ce6096727e535351332cc4ac554b094157ca68b32d239ca30b6a6ea582944dcc145c5995f1634c445cc92e639caa96f18e4fd450a0a5623c5695516652c9508f15d58445cad28a4fc9a8a49332fe504aa93f262a58d714b2aa23c142468b94cc6b89f0e6254b4a6e17258d2b18b2625a82b4a1282604609312c259c4792b1625b89baa615a28cc745405b96110a264b18b528ac29312952b0b1a2e57ca09829d82eec196328ca399128a39c459672de2bc9d8d726e26a878b70a352d2d)
(k 8 25 0x49828ca105c97e4dc64941304638811ae2f46ea6654415a9ba6a0bf2852b11506ea2a2cc3e9492fc5e9354c409b17298845c8d28459ac21644097526a2945e8dd4b4262b08dd23c52c28c4c5170a34ac6e8b317ab09732764d4b793713c2fd551152543269b97f11e0e4349612822f451a321532325049989f13255496a9a8782b45c88e28c558b3a9e2645c5550bda32638568e74cc2b45d14215ade88113e2d49896205553752d4d2ce1154dcad0735fcc885683d96235ca28c15d446456ad626a4dca0955564454571352666384fca34b46e81cc5196f2f61744993328aa696718e23cb58dd322455310dd4acb7))))))))
(br 135
(br 116
(k 8 25 0x2e2334928b32fa5bc3f93f28211554c5296e22c9c9672ae3164b853d1d2e2504a48971a262ca6a6e26e2cc4d95d22a534a59472868895114f16626c4ba320534fc8898b2e62d44945c87b1223c95f2ae52c4d8af28e23a9c91529a5457711d0a54dc2b9391664fca38b94ec26e9f9852222545a925266544a396f29a4545c91e29253ca895716e5dc478ab2824449b850a76b08c113f1554745458f2a661417d6719a5044d8af0f64cc9c9252323051b)
(br 102
(k 8 29 0xbd07d264509190864ec5789c854cd112a5f4928fa35c36852a322bc26d4107e164508e611535c2c9251942649c98e2322945089524a2c54d04a8bf2641ccd10caa18578b11ae284a692b0a51845f0d71a251c638f622a408494528f24284086514231d3f0a51951424fc35cba94a4cc1ed814646885cd1930aa78534a112a3444d891276505590a124a8e89a91d2644dc92aee14d2941ed191229684da728d84c88c8c72dc4a88125c53c31c6ba325c806f35c6390a4751b25a5dcb4864a7e51c4ed3712556431d5515e2e48a8972cc264e1)
(br 88
(br 112
(k 4 8 0xab2ee9288f27e294998b9)
(br 142
(k 7 17 0x4e4ba9430b3554558812222bc4447d1722d42925693945450c2b5372841949aa360552ea4645a8972d6455551552dcb48b910a4e53308123626c888a916e124a484c91e31cc28af117294194ad156928444ad2e2464ac9512ee4ec368c8a722343d9252364d4d1)
(k 8 31 0xa3a76284b394930a29e9593710a62c5ba3250cbb95912b025d2b4ecc586d07750ca58471194e4a49722d4318831360ee579671ce51c46d3709ca325baaa15eae89ca662642e51709c95a1b453cb716a214c097713250caca6a1374e45b8c715a15726a67d4d18e464579172ee4dcb910a23d1518215e2ac4089b14a1c4428ad0af304488c711e18c59a4a063a7225c46d37266614c99432cc3c8af14a4acae8c288526aa68b912518ea48ac8ab15e31c8d92b2722e499a82286478a696e4ec2940c63c93b2ea0f45a854aaa5854d14d46c598d14445a44ec8d89b222a69850f22d4ae99f24a151214388b8a362b54f15e3224784796e8c824cad24a504c194b2b220ca18928f20955649a93923c5b84ccb72864453715918c598c7454d7)))
(br 95
(k 7 21 0x1660932658d0861174ec498830990ac2389712d0994744b8f64643b8265432b4af12508624abb8a615e15e1949916a2346489f1a422e26e21a86554b58234ad4744b93b0608a6968a7a324ac4ed3308d12e11c2194d0cc0b2568888a226ab397116a11c4f8ab14250c8b9265c82aca6a8e45c5092518259c5987e0ee4285c92531c5ac5c9191432ace1059899276384530708ae4b93625653c4d9171c24ed7f)
(br 74
(k 8 31 0x5794210d59494a08a0a2a4e44087d12226c4ba9e59c2992b0e21ec4288f25a2724d46887926e5448d85295926a4dc958611161fc3985d0e214a4b49a8730ba1c4959370fe508af13624c5493322a0ab5648f0ab25c25cb31a214154c998b31ce344ad0bd15a46d3949426e53c46ca52e626c4792b286ac881052ac253d511252b4689326b84d49c8b526ea19712be1b4aa96929a184b98972662844089f1262945985d2a20f6969720ab53429e1e54d14d504c196935c56435ca54dc53c970ab9ae4d93f28e1ae8d84b95e16a5983d88f0d14b4a393f2562b4831692722cc5a95d22aa18a7a9688835d11025c52a22a998b2e65a44194f5d44ad3f0992cc445430bb957554a894111e30a9b8739722b49c856b1e4fd1b29621428696a6a2846893313745d3b04da2211e5c8a595a62c46cb30b960c0ad0fa25c95a764b48885326eba89f2941c44b96910a39ca391753c50857a4a29e49463ace45519)
(k 8 23 0x14d464318368a52821ec3e95d157554a789907b29e6544b9412ba2145aa229d8c129226e8a8a9a2e50c53d331c20a1236a78972de464a493318e54c5b4ca8d12be1b42e87312e454a49410ab236a785baee6b89f1c2445250a795e26c18b50d1529a182969720369425a4a089123623d2535c1b41f49b88d122504569ae4fcb703694929a50ca122a2e42ac4b4b93040eac195f504494c70a78da6a4398ad46c22a6b922528aaa7625a6145093f26653c5a8312da50caa9c22362e57108d9252865089711e23456856a2a2d2a888d9725c51d0468c715e47449b0a23c3d9c11222dc418a51322b41b5ad25a664b6a2209722a5692b2224ec9996925a1c4a6aba2ea26aa78c12d21f453d550e626c6b92534559))))))
(br 138
(br 102
(br 116
(k 1 1 0x153)
(br 112
(k 1 0 0x0)
(br 131
(k 8 26 0xa1063ab2284529850da2f5552c65b450c4b8833321d44a84688309550c4b9994b46385089718c528c3ac62f427c7b07b28d310a52cca28369722aa264810a12c41cc8d9a218e12a26c4b81d2ea114a328a2bc5084c9022cc19c9f13158c2342347b2e4bf08b84c89f1669b97d07e5153108d174348750712f4c08a50ca2c4b694d1022725c96a1a24c4388b6857a624cd1b0832f44c425a6e17a4cc5998e2da4c4a50b90d128d634647382662b8114751949b09204c936988e64fc6395924a39c4b88c8e727e5184728a50cb7)
(br 91
(k 6 23 0x2c4c29793626742696d2a65546894d17a0572f44648d0de27c9118e06512654c248470e62bc34a321b44f8d129a3a8298a325c8b89914a50c17126c9ca62534b49593022c4a089308e5b4a196a12ea28e7)
(k 8 32 0x22c1190ce474989430c627ca115e31cbb81d48d35c8b8f68d827c8da5a46458a721422648b9772b216caf8c717e494959432c64b52f046c8d19c1dc9317e2944c89f2ce17ea380be9885108a26c498772fcba9712364643286f12225a9a91d2822945898e17e8b8bd28c49424c468a12c646ca58a528c584992042aa5f93115346d4508c8a59ae8d93906f1cc5f90614146c8c8d728a5a45c89b11a2fca38771e42a6469250812fc2bc931394742f8a511b1e42fc830570e64b5691314bc60d4f4dc4c44a8b91021645089ca8a1222c4285410b2465250bf4dc971ce11a27246c2086f0950d42aa4dd1b2849a89ba8620c5289717e4c838b22146c08690695042c8b90931945045c902099284b111b102514a6939174b5)))))
(br 112
(k 1 0 0x0)
(br 116
(k 6 14 0x4bc3b94714a2c4998a191916e2645989b4c440898a361f44d4988ad17211e46d332bc2d4a393f25e214488af0fa23c56a8a2629291d)
(br 88
(br 203
(br 18
(k 8 27 0x4c423631d3111d4dc6e8ab22e4655301608c4dd2509f2bc2bc9cae613146d3511d26247831a562844dc4651b1ba2842bc81092236244ab13727247826d1b2d41cea7af6418a48a98c62a657a1a2365281ec58cad18cb908d9362e4928ab14a39c6e9460c625c4794b15e1ec5b91729e64cd711916a3752f0b91222945083e97e5647396624a14b284434bf18e989731724d4ab92f29a1a4bd83112f16e8c8c58672ea46d39031a32488a794a2aa4e5630a1172294a6831272a0898854a721063198115e5142e94f16e6b89ba3a26e21a4651b23a5a9591ba39d33)
(br 28
(k 8 26 0x28a21aa985fa3a46c54cab1ae2d4738dd05326241d1929e0c63068ea6e15318d1706316a9582853117e2acb98dd1ce2d454d2b14b4dc19ca7af604bac6a59ae1074dc928a999146c8888126a26e5a840a562365585a89fa6e47b06418528e71ba5186e8b94bc18c1f46f18226e4189b05a2f44c91717e39cb304790d11b2f4638a51720b231a325344c44c45933e62c465694dc1f54519b2d44958523a2625d4a58b925e468988b5264614a09751464bc489c32961f84b94b142d88a9098a6e8b883ab221a0e22e44b8830928392f24a31c408852fc2fcc11ba39d33)
(k 8 27 0x4fc6b9451ba5cc929531ce61420c4c86329a2c6558e71ae6c54b13911b5d4671392a4296b19532fc16a4b89f97e39c6e9411aeac846ccea628e8a98e74ac2fc298e745c5cc5f8b50bf5052f1532969b84c82fd4b0ce1dc6316e46c4788e9422ac6b8dd1ce2725a94f040a8a35c508990b72d446cab1ba41815e5fac639d170b92a6958a9852c8d9062d44fb062fcba9934dc14cc715323a5d48391129a2e4c58a504635d7b0631ce284958b52324dca7aae16a2848c8e71ba51819d191ba9784789703f2844c91717e474739660c628a5c85c97e11e0585797a15e4c94d0af45c26c8c87e12e5346928213123c5b9ae17210a3e89922e488a694a2622fc408a50d74348c96a17e8e846d372324745c94217e15a5cab221a2645193115eae84c4bf3046e8e74cc11)))
(br 218
(br 89
(k 5 18 0x6b91b19c549171224fc45cb90fa2365289fab23228e84d8b95d42a88b1821365f8e7)
(br 73
(k 7 22 0x25e35c8f30e4d49c84bd6317564c57d870d72f4ad05ca9a2f5070b9282a181dcad1431ceb19561255ecc9a221ce5b86e8a525650ca31372324d4989672b24acb189b936a98ab9072a615abdae212226c7393210758c8c8b51ba39c9b9162865782d53905c9565c45aa5630e5dd311ce1325b8b1a9a4d45e839d3126eb3841cc5ac619c3b883b262dc4ca5e9f84bcbf2326382d55f24a3269b9951222bc5e89b9322628c8ab18e37473a3626e39d17)
(k 8 30 0x1560ee2225f96320e1fc3487d0ce4944793708f2bc41ca105c8860988d8ad1561a4488258a68ea862dc528330de0964b89b93613150c26a57c4fac6554285412e44445691b2ae8e817e5cac64bc5092e1a4474911912942fc9593631c0ee22c4a90d2224e422c6397ea18970d22444da6e31826463143294b5023cb526e23623c46cad30e2d4ab15e282b1a861fc4d86f12e0ccd71ce3741723195516e23c548cd9ae8c88e9312c254c2b5390d750c409111194941bd7307b2f4194990920b72bc8f13727e1dcab131272564a086716e41c6891d16a2b42625a9361a44d498a322eea987d1372946e8e746c4e4568d13065243e8bf14a4c473a2e14a0f26b8e75ec39c5f8b51165cca989b4ac59c3286314557c4c89717e4349f92b0d723c35c4911d2046e8479560af2fd171ceb190616a2945688f0a547415625cad2e43e8c11ba39ca3)))
(br 23
(br 198
(k 8 27 0x5a8dd0de2fc1f8a313239c1cea6b0e1072cd4b1373462729f88da96af857c73a7e4dca59061196cc5a9371ba39d570bdb265585a9192822fcc38d72964fc41cb31ce20c6304e53f17c6b94f4ac21a4997b0932da5249c8bd1baba855a962a4b38a5a6a1ce598ae86317a2652f1574ac4dcbf5cc24c73a2e1312642bcab07e5c45e94d1ce0e746cb70af45c4c473b162cea78259255ec95aa60c62e65594d14a39c4589931c2844884c46322253c608b7126578579061f42851d11d5142ad0d25e1172bcbf0ab31c5a86914aa184088d2921249f8bfa1a28ca194b0790b43294517254cac8bf1312ac4c86ba2e1ae4bc9fabe16e9588896a15a5291d1ba39d63)
(k 8 27 0x2a65c8a515e35c3d93111b0914c50726e236888b1898ae2374caa3a26a4dd17038ac69584640f9372f64ac3290669ca08c72c2444ab88da9a5b8958ad3042bc4c54b1731ce35d1b49445c284ab0d22b41dcd717e4ac2ac48a3a26e5286b8a62d5431431724644b89116335d2f11103e9721dc248532862942e8af0a519c5e89141c8e93510710a5cd2508554c46c888a11ec4749893918e54c4647b1ba2444d8d75c4444ab05fa5e1ae9b89ba8654c3389b21a1728d86bae22865e8dd1ce568a68a6a3639cb715f1434dd1724c1ce8686515613158cba94b29e57973106244248c72642e48c8a51434746e8e728c2f446cd713245cac91d17e39cb3))
(br 8
(br 153
(k 8 26 0x41c9b11e16e574d726a504a694513245c26c5296a4bc4648b92f2e418241caf14f2e4bf0971ae2e84b93116e45c910ad4745345788eabe45c4c94214f4642e5490aaa8aa082dd194c435d9508d28a1f8af97e0c635c911072ea2fcaf0772622bcbd0a147414a8385b9ae4bc8e8a32d40af2fd3123a4c8a5a2edf8a086556435cab9992ea22c465630fa4d4a6892a924fc46498972262a0981182262a288b86ba6e514a10b92fc5145fab210728418ca297e2e4af031a3253c9892226e2d51d60c4e42dd1914535c5f8b914528435d2f17123224aafac626e19d671914749f975131564608c751c6e8e7)
(br 193
(k 8 29 0x5785785597255450817d9f0ad22d37111514a792516e28a47a8605f2ac530d226e4883194a0c64b8318662364d84d95f15662d6313f2c69585296a15f24a0ba9b9490632bc95a861bc4d89735c6e8e713724a2844794920e35c5ba320c64dc3d96722e1bca993516a19c4784453722e514ac83796a37452a361ba58d1d1436f44744dcaf4fc4652b07b5ec232928c11322ac9b90753c45c26d4d1222646e96e4183189b2325ec6e94f16a9785a87d14a474608dd1ce5188c84b9ae1ae22ca117e39cb3)
(br 198
(k 8 27 0x12528e39c6386714f6e454d7116e4442f5074c459d5f29a45c2828da6a296b98565415d446c6b94514b4c5390dd47420ca58b722e2bc83831aae46d3704b26e294458a126a14a318558a12bc12c5781659c2f829b264653f0bf1722d49b91915954d2b0b0855a962b2a294158c23d3714947446d390b75ec639576442bc254d70e22b49f8690ab2e44689929a2d223ca6a6a2623e85fabe2c695868a3a2624745d53f29655c5ba6e23aa28b512526e4ac5a9422954306317e4449c96d32a45c5e90d2622649b9191ba2d52f0ab23a2e4528dd1ce51835d190a3236508a913245cac8bf23a39cb3)
(k 8 26 0x579912ce304c994d1166dc31818caf11924a33898b0e156b3ac61362a64188b13c2e48c91113141ca294d29259d3f09295eb986baae0bf4451d1251ceba9171392ce9a8a9a5629a978838a5aa69b84584594239cb317d28255c9a9692aa2d48692f26e59d430bf16650c6b98e15e1724f88b8f631c3387716e0a6478a98de0a195e5f85b1431ec3386f26e2dc4791a13718c9711d15aa288d90711e5144289915a494979421a44dc9b050a6e5284d96a14b26e5594914a19c508b70de26c4b9ae374738988d746418c6b8478772ac5f8970ce3043049b08f2bc35c7b1114745688dae212e2d49912b28657c4ca0e1ae5b8a520c1c4568690fa4645c8a5182374739461221ae508b923a5645f8e72cdab))))
(br 73
(k 8 29 0x9b8b953457d5515e54c9c93f30229aa2863175494ae9430b94ac21a9cb2a2329a8b99373026b4cf8912ba554b69452ceb891d08524a50caa9530f633e9c97b2ba2dc57c5cb2228d3116352431c8d88f12e88857cbf1ba53473ab233212555d371ce46c638af2a655815aa19ae374bd13526259c55d9332a5ec928bda5e11ed98a316668ca19991572366ccd18a32a6236a19562dc458b895e2564bc73ac615646cc713126e26e9596726a46497a7e11935c6e8af2f5ab15912e2d47392f09231c4793226e49453d391661754e4aeb2654c4ad110b50fcb182e54d16e514a0a922aaa18525371ba8e86397e07e18d3f0e72642fd59055a829a8a692559c6449b8c723650cbda6217e5045654d122434ca8dd06ba9a8ca5e11935c4b8af1ba5eb1a1ce2fd17)
(br 28
(br 153
(k 6 24 0x988285452629b89b2ea4bcb194f2722625f850a3a2be468608bf45c2fc3f0a797eac88e96a26248886b2a0965e85b93127e2fcba8afa9e2d6839a71072f4978a51724951909b23a244479592646e8e7)
(br 198
(k 7 19 0x1494d4ab0d7494578a7a724444c91d14b45c4d4aaab214d2cd1911914528241ac61729792b0a523a3747393928c26e418bda2e5545194123226c528e71ba988868248ee65445cab0d123a1245d0970f24885f9362d46b886a3239c39c5588b31c631490d14c48c8a3136374bd)
(k 8 24 0x53d3723635c8e89b898a365642828da6a302a691716a29aa4898af623a8882ac3f4947390631c2bc489192a63745a8cea6a39d3f14108352c23d7b1595c450d350e75cc888b914b0dc578a5abe296bf841a3a31cc996308c26ea992555c2629b841a3a20eb18c129a55c305350a54946b9191ce2d46306f17e4dd2f0672ae52cba88b0aa2e4738c12cc57c979434ac4745a9191823747394613220e265311352722ce9895626ea18a1b4e146c987385158c5049ba3a0a24e4c996327e41cca82d26e2dd1913920e3044795713146c2ac73a6e0b412499116af8a0841abe39d2509b8a62d473a2e1ae2fc739172cc23251a5625651450cd714a47435c810992bc2ad1113f1465c8ba98b31c6309894635c4c9370a6978578d70912cc17c8314626c5a8dd2f5ab)))
(br 63
(k 7 22 0x5328c5f8dd1421bc28c3f0460671bc9b90664ca18b314317e9289ca2e39c304578e712e31cab85517255851a562321426b91d16a2944f8e716345c4dcaf1823185186328a56498a5e29a4749783b9561ba5e89ba56494284a515e0de6b8419660ba262868af1ae4644f8b518c4dd171cec18738af264534284d70ba6548b8b52e22f44d89115e0c68c835c6315a5dc4794f20c4c8578c72ae23cab09b28c4c48b8ab26a4ad1d1ba39d8d)
(br 13
(br 153
(k 6 24 0x2fcaf95734e12cb189f29214357d4118e2dc2b4d71372bc46cafa6215e8b84349b14a5a8aa8d71455043f1172442628391b1462dc4794923aca85697a0b735c8392f24a25eaf85b95e294318b94644c45a8af2646e8e7)
(br 198
(k 6 19 0x204a10832ac5a88f1a21064d84d8a554c2647d0ab2e42e4a197e14b2fcaf09b9562d45fa3a26e4bc20cb191b4746babe3747385691b1568c8b18c124a5042851d1ba294739460aa25c458c11ce46cb3)
(k 8 28 0x39c8314b2369b85f2ae1068893104615457859c831ec46d3f0ad45c4dd072564bc1064888f0ce4fc5a87d14aa18418e73042fca593723250c5a8c626e0f218c5586d20c3394328450c4c5632f62c69f92b14b26c8b0af2642868d90d2dc18c559190632d473b260a12e45289fa3a3747394617e3044591b2cc50c35d4b16a2be8d89297a2646e8e71530c750cab15311e14ca193134635d3709cb4e6545f86317a286419712ee68c230632a69582e4634bc54c9a8af34631c20d1b27e55c9594325e098a196e0c6c98b1a2e1722d48c8dd1ce5188b91917e39c8d966d58a191b24a58c5b8e72e61221ae888ad20e1f4608af1312dc4c8a51ce418a48b51ce8b8418b726c50ca58c718257cb998b1365d4a78af2c613c2313726aab845c07ea596e1ec5593f2f62947390655c5c86617e2bc52c832c6464738b518c13631a5e23a2d48c8552363046e8e728c50c8c9534ac22c9f8e72cd83)))
(br 153
(k 6 18 0x15e26e26e868bd282988cc9ae5d49789896a1072d51b13726253c57caf4644e4579452c61394653123a45c910512325284b98e146464259725646e8e7)
(br 193
(k 7 23 0xa588b9254c44790644445d350ce2864d4a695524a1069b89b8d722e39d4b15e4444fa361ba4dd1d15964c20c52cd75ec50cc70b90831dc578e74fc2863d9172c612c46cab16e57c19841a6e39c4f8462821829aaae2862629f9632ae5646b8a195645c9a9191ce2d46306317e978608d71422fc739660b91564dca18c6958868b9156464609251ba39ca3)
(k 8 27 0x11724a46c1dcd70d24fc9887d15e25c23a9cac62945a8e71ba28424a298a6ac68c86657724a3048b8332360ec5794304c64c9bb160c64c49b0631723753514922250446d3106f122b185650d4d44dc48a722943751d1635ec54d3f1ce1ae47498898ae245cb720c232318e72a69582e4634bc45c6b84d9422fc7396616a4645291d24a3046e8e728c2f425cb891718c4449f1572ac118770c150c578a19712be31c9a93722c2fc9a9192e23d82bd252c664c11943264478a11532dc8386b89b1ce8d89283da0e46ca18b71ce17a9b97b20c54c51473a962dc8382326a35c9b9432562e4174c722e5ecc982624a4c45f8e72cc17231a5e1312d44c5191424946e8e728dab)))))))))))
(br 95
(br 92
(k 8 25 0x1c5430a185341ca32ee1dcb995315e53c4685182a8be22c548af4449b859c935eca385198e286a581654111d4449a95a25e204b38a2a0e14cdc87b0ea51d33018942434ce8b50a60ea518af0f25d4548af95a302a6989222345951630a34b456a2e0a61ec5654d29e1dc9b851a2e0e24b8a389b4449f05795a1b4839670be58c4b8630e22864448b10745c4a888a623444d83894223a4448129a07125ca360c1430af18c8b0fe54c2a8790de22e2989708b27ca784c46326c4088ba1a4694d1466083d852caf45c6e85306e25450c7711724c3682387722e568a1a220be0be298af4dcab)
(k 8 28 0x304a798324a50d370124c14c48e8ad16a3282329993686911050827d0712e1fca782d30428925222254689361bc548ad0f639d4b0e731c33e28e61ca993552caf87b2fe30e6389ba2218e2592f0e7182b192b4c418e20e9b9365dc2598934e5fc3d92b26a4bcba91162c26d4f28618e4cd1d2645151709c9322d48689523258497925222304a5902053d494dc6391912a3e860c7d5042a4d12c62044dd111824bcb090d4fc5594d057d372969884cd3727ea18e70a9a6e4982b09958c264498750fc3069bb4e0a1132988f65342b49b9391a250460a9e26e1688386094b2aa4b48c8950ee9c90214215cb0989272104408b095239ca69255144fc254814440c152d431264dc1f82b0ee5581323d87729a254338814345491115a58c73afe5797b))
(br 81
(k 8 28 0x50c11c284b70688ca2ac3f8ee19c8b95909a9424682d0921566384949522e524998492721f428871132304418a125c505450b8a322650d0ab232478528c722e64ca189911a9784784889716e45cab0e241c8c8488fa2cc3483445f4b453d7759d3116a0fe1dcab824c774fc8d84f91941c2ac194b5294608254472321f44082396a9682d54d1074b40dcab2be2cc9592e15641cb389728e52c608b092a5085099f1615249c94529e8b84098e5c826425c650992940eeb896e0e65e84691e9895709731c408b926c514988c715646c4b4b90b9102888aa95a15a6893947414aa791d2961f459d491824346888515923a568b30ab20c4d8bd1322dc9288d5d46e8e7)
(br 142
(k 4 14 0x4b446c889722b4328a52ba114a48a10fa5b4738dd)
(br 74
(br 76
(k 6 21 0x1471074dc565434c4408aca2e39caf12614c3d86710606b51b1ce49531256509111025296718e0738c70662bc3fa5a9894f0f24944185f14a1046888126c1b47384b06a194248ab102284b50e75d49788f)
(k 8 27 0x8241c1569c8e73068d97107b3062151925a2723889c8ce2662cc5295f2c654c4b5430bd4e42848d88b18e35ca98e721416c6b926106559174c41565b54b14a10a4f95320e26c969191ce24d2512d11b2965a87b05aa5ab894d1312ac2ac832da8884695e14f26e1f4528a90935dc5056335c968b313e26c838af0ad0ab1ec38885464738dd5d40792acd726660c489190d72846e8970a654c5988313e4782f4838911ce2e249848a2e6c43a85e8f6122479a14c45c8ab312204a694304f8b316a53c4d97115698a8213646cbf8931ce9285a89295639c389ae23652853cb92b41c42e4a110246ace0aa94b28488850a2e5c4a688895611a6385c8b6156444d725625609a9696d25e53c869252e2b98f657c24c57c8d122077504ab0d22cc3e91e1ae2444790610d284af1311ae2448890d29631c348ba26c294970a11563886b8931565a85c9110ab2d4ad1ba39d59))
(br 186
(k 7 26 0xf2504609712ba51c9a92527e4acb094312f4dca495316613346c8692b28e2829b9692c22cca1935143494a489792e5c4c09ae14f25d1104f4e41e5770794b40f241ca4a5aac82f4d712e54c4989920c35c23d2f1046e8e7)
(br 25
(k 8 25 0xb51721723452d0a11269b82ea9e29e8c8a797a2644dc8ca6237426c4b92d1ba0c624ca11414cc464b70dd2f45549922e0838da8d86086d2e45245c8ad54c54d5d0b91144b45c95e2829a892a8a434738dd564182468a28b5262529190ad53c2ac831ba3442148892d24a194419532361fc1f8c116a4344093626e1bd1708d35c738578968b526c5286d1421068b96e15e35c6e97a10d26ca98d115e5cc408ad09b1532bc3888d15a5cd371ce4ca963c85084bca516e45cc18a093115e23d330af264264832a614a26438931182ac8f215a888bd1ce3744105293635c5c84111b53cb3)
(br 152
(k 8 28 0xb18928830f6374342928d291926e5fc9aa8230ab891728446c4d91e3c8a093712564c930dd1429985091a08516e5c455942a98b18792e22344d8b890a1a8a18dca4a22e097214d70a26752f2e22486e8869251e4711436c42ac25cb722e24c6e89b2be5c45e8b50ce23c4689e08d95321a508970921f43886903694248a4a39c5aab22e44fcb1ac24e413e25c5a8a51264bca1846aba3c85d24a1f426d711062f46884144426a50cbe84f2ba5c54110746ca988321a1065591717a23c4b455ab2584958968a6079156a592d17a23c5c9a217254ca49612ca57cb388f2829b8411ba39cc101952d1cc5296b2f624aac9672221c42994f0a10a21a44f96a23c18c8312e4ac2869b9a22565589312226e978e72644fc4d8b929609e4591b18227cb3)
(k 8 22 0x2e48d93f284c58ad1a2a085296a45c4cd391614b45b9192c612e0b7504a116a24a888d105d2042351914a6b89f0d72f46e899041857a4a2be998a5ace15aa194d1262154f11e282173464c589ba66398aaa1a25ab38a0926232418c1a4a4aca48a594950cd70af2642824ccb3a9e60812d464d74bc5289320e304a49711562bc418992863195314922e4ac9983e94925e2f48688f15a244389811ce92a8a0d74bcc287d1063445794d25a494a9a220329565c8a11262dc8394d15e3122ad552224ac1143e893494444508c14b44c8a492d16a5285cada434738dd56479))))))))))))
(br 141
(br 116
(k 6 20 0x8c9251662d40f228488a7664ca998527e27c3b8ab294a28989721ec2e57715e33411e5cc4fc5313e54caf96315e558370ce1b45989b0f68e8c1)
(br 102
(br 115
(k 1 0 0x0)
(br 140
(k 8 23 0x153534a78abaaa29e9f82b8a159c4e53114d2626b83d96613931cc90c71ae4ec09f284b31bc67131039942a6ac614a2bc3887312613135d4f2be4fc8313f29a2cd370850a514f26a1e4214714c49b09b5042946f08d2aa494d10a52aa4bcb395729a4589a95e11a3e87b13529a4984d9352c44f8429221629f8c92dc4c45088d2e24d4aa9851261944a8b90369362547125a5a83b84196e31c528b313e0e65e8b528c58c5b8a31061dc4c54f0ce63c2e6af99335a9c8c72ae0ee92851a7e2a29989b8b1906284af8671729d8af8a12cc20c494b72bd07)
(k 8 27 0xaa965284a899910216615f41c2b87b07b1bc579921dc9b8b709993741c499430de4c8a189326e8b86489ba0e2f84c9171b451a4a1322048396a26eb68265253442aa2642645446d0c61ed2516a254a116552c2c8b7146234a506b8ee332a9a9a16a5c92f0a9a4a4dca094d4e417f4945455517a14c4c94a26c1671ec2f94522e5085094a2bc294c708d1644f8bd4c427d370d12dc9c85084c9366483896a0f61942991710231c3e8b924a4e4af8518de5cc4d8b526e598508812b24c4a185f0a11849c9ab07313e4684f93617a418509311dc1f43b09915c19c650a191a638238531665449285f0ee20c399460ce1e43b87b14b28c3985f106284710ba91a1c4a28a52a24e49296e11a254508b32ae514409512765a84697283a5a04c94228c9b1312d44a8508ee2346892d29a9a8a88648b54c4a08d118e2dd3f)))
(br 88
(br 134
(k 7 26 0x12513b20ea294d146264b084d92a54431cab17a2b44c48d14b1661dc5694d65429a57aea0f628a83ae612a5c85789b0a34c4b08b34d48881f9511424bc2bc97aaa31c5c8ab0de4dc15e4a9374fc26c478ad1721a84a88a1614c5354644288b97309ba628c8b335c2ee52c5196310610c83a62296a780fc319368c82899250c41d550d75cc23cab27e5a83253715a608514a116a4ec42836aa24e48887b1568e8e7)
(k 8 28 0x1310b715e0ba3d837a8217c1893534e1a44c47d0d72cc4da4a12a4885591d27c5150714b4e40a945c1f86315e2ac9aa4a2540ba9293928a2bd310da6488391a28a3253f026d3515623d312d4194b909b8b71363066baaa2143e96d1661721f5454443245698224a5045a94a39c6e8838294d72d46e85b9674c4554baae2166b08838671531446e96b2222ceaf89895664459c6b8b7534ab87753c1692a54f169534d68ab49453c57d071ce4f8b89551baa08529314dc2e458d3b1ae37459a5e0a514f41cb888f5b45995f2a655cb08ab0a51564f883a8264c6e94b63c55453d7529a23d3f09f1722bcba9a727e4ec6b8dd4d42bca98aa9ae1752558f10a296b892f0d74d454d254e519))
(br 74
(br 110
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 87
(k 7 25 0x1254ed592da50857d2d4c44f94f2664e49f9351364349911e24cba808d4d49929e2e49fa6e14f14a58c8b88d2a63988127ea58772ac2ac9f89b2961b48303691ea080e6a5a8620c4da2207e55d190398630564c89f1222045e8932ea2e48896626e41cad)
(br 85
(k 7 24 0x5941ec4c8a18be1e43891132e614c88b510a52d3121a18c4987329e1dc23c56450d2d4c44694f0ee444444a51351634b4d393955452d530a55cc1b50d1115d426463282262428ad12d16f2ce52cc38ad29ea995712d5cc638418ee286888f66b898a3211e5184ed4d0e6294435772c628ca79190774c4b906d2622649f)
(k 8 24 0x9d84b5592765091713b27e4353709f2cc1b4468b32d42d5111192b41534ecb511a17c4f93627e4892510732423c54c50ca127c27c790a6194638648f626e4d8489a24444689306609309f1eca108f234b907b1362ccbd0d117211e5094616641c3f8d10c228c4292f2221b49903f9074dc1989b91e45c1b4472d53104091a53c33820e4ca5a02ca092f23257c198c68ce5081eca127c2351108d31c234a315a528284889750b252ca50572d43484d8fa28c2646311e11e488810913241947b20c16a1662d54b0b35cc4785087b1364193212d2cca68c70fa2943894f10a4d49c89b21a444348751722b53712d5042645a87b234408869112f4d7)))))
(br 81
(k 7 27 0x1a2114408a91321a2508a2a1a4e45989886313e2ac238531265048c8b310250cab91727e41c4796a4d45682d52d15657caa9771365b4a782d5074644cd5912f4446397216e2325e88f14a1225597507d5643451120c2829a90d28a928689191522042484728645c388751562849a90d16a23c5691a20e20eaa83452d4c41728396a2cc4285a94a16ab685295a16e9290d4746e8e7)
(br 136
(k 6 23 0x4346d2be27ca098526e172434b8a622bc4885928a2142d52f17a2a619c4994317a2d4969852b2528968fa14a568ac875172688559823c869ca78f23441e51915e9f8b3)
(br 156
(k 2 2 0x2d443531)
(br 160
(k 7 23 0x2ae4bcb790715e26241c9f0a293152cba8baa0e2b4479431aec881fc97a325a8989432e450ccd8932c663c8395f2e22e45a94529aa789798e30a9f9551e435ca294324a9a93723a18508b13624caa87718e35c47850a620da4884fa6a41d2511a5d4568f22d4648b327e2a559)
(br 176
(k 4 8 0x2788d02eae66cc99a5a37498963)
(br 168
(k 7 24 0x4d44f1ae4c44f8ad16a53cb1827c4c59152cd3852a6e10a8689b85289b4c4ca93b11e3684dd4b2fe4ecca88f15a608b91195d443413e4d8a152c465750ce55c5c8ad2d4296464a516a5d44992541c5c4b390d5544653f04d9429984dc5aa961dc9997315a2625c9752aa9a8565432fa5d4b88932be4fc9d963266a784fd1929a4c44c8bd26a232af9374bc41c9293b2c635c3d95f26a4b4408bd2da53c98a8a2626491d1ce37479)
(br 186
(k 5 17 0x4bd1926a2f44888d27e3c94523a3245a83c9594b41e4a516637439d25)
(br 193
(k 8 24 0x2be54d3127635c9b89893715a5150d22e4fca182bc649552fe31ccb9631ba345314d43569897f2d64b4af9572a61dca28c91ce45c568d74945b4a68c2953554a28dd15ac88325311714dcc689109b4b40da92a0e156608ad1352343054527e29473ab269c0da5c45e9174c44c5370854645cd0712d50c9f94506d4d44fd1d1592e4408ad1ba5a82b5194bc79041898a862b45289b0a554c644d71ba39cd38294631ba41ca196a2b2c08f24656701b5311821644190710a5093f2864d45548d1593244c5713024344fd191ba39d33)
(br 104
(k 6 16 0x5c89b2a64d4791ae05589f1e45e88552c8c95337a24c99a6264429e2b47920e036937266928931224d4c689f0fa3c9424fd5913527e8e8dd)
(k 8 28 0x13c4da6226e5c8d711a2146082e5594b4284a52c62b46e8b51a117f2aa35c5288d27e634648b51724646e850a3a368aa9254344d4ac8932864757918d342a2892850b22304c29431ba968c892d16a27c398caa1a57ca182846d26e1829a8e71074b45c84c94a2d559039d5313ecc93714b50ca790d53454d451071354ecd987b2a650ca78a530a49a622325645652517235c464a50c9514d3917132534af91d1ce3758109b9911ae1ec3988330235eaa8a6a1a39d591ba3245a88d10a12d5649f98d2d235c2e94526a4888a13658c232564a79263695f18226aa59734bc4b42ac74c4993f2fa4b4b493513e9894f24a8c9912aa4341aea5b122b46489128a50c608b2296464568dd2f4284418d71722448110714d4c4c48851072d45e8a995a5a453535159304564c91932b25153712d24c8e93f1bab88136ac94f182654a69851b4b88c71062045e96d10a2b49a8ac96a324c089fa3239c6e90d4cc79))))))))))))))
(br 153
(br 140
(br 116
(k 4 8 0x15123a528b2a622622058b3462629b8b5)
(br 131
(k 8 25 0x2bc08c4bc62c5c8c72fc7b0af20c1f8b093612a488b50b921a568b68c749426c530571720fc2f8670e612c418931c42b45c8a1175434b49250ce3c82952f2dc31c2a4bf21a4fc4890a0c72548f16d15115e86949282494528c710d2e45a8852c53b07528c11a1261a92a151434a30c91cc12ab2972124588b2a7211e5785188f29e504a389f0922fd5504da72214b5095172528428a51e53102384b9629d8a510617c3b8b713b2f457820ac62d45543b8af1cc4f8a32ba2e2b58a12de53ca384f9720792e47517545ccd)
(k 7 22 0x6691d116c993b2c61e4968af0b512a4d43d8cd0a34e4b78af29e1cc528e15a40d7136429664bc5f82c53b1f42bc6b97a23a518214b3334142318bd294142598851d470a4a1668684589791e294578e129e4346d05094a334688d711e4bcb70cd15e1466390d4c417a928b8a3a53c988bf4dc4bc4bccd4fc28c4c470a721b44687914a2bc9f9852e41f4488330b328c4a8af1062d47396329e384468a50e61e42c4b713b2e4ad)))
(br 160
(k 6 23 0x8e96128a5c4a696717a2c4668b715e35c6e9370a1a5608f4aca1b064fca399f2b22f49b95f162124429674c47085895a4ec2b4e911d4e4a592f)
(br 116
(k 4 15 0x4fca694527225c9896136658c9d8af0a626c9a92f)
(br 142
(k 7 21 0x19259931494ab8d721a21a132649712ba55cac942192a28d1172058ad217e9c8cd11a55c50943265370c91315648f038a6e324aa96a24a4c49c96e06515e5d45c8cd4dca50b71434dc5fa7e1392cca888d0f22dc4dd3f16a5685b9594b4738dd)
(br 146
(br 115
(k 1 0 0x0)
(br 112
(k 6 17 0x42a9a51cc989926c284a50994dc29a5195a10a328868519664dc5f1594ac264978b11b42c451ace0ce1362945694660833860b262c45693912e67c4995915e4c4a98a90ee5f8978932ea2bc5496715a2c4d7)
(br 164
(k 6 18 0x31ca2aaa2b417eb397f16e50d4b09b09b2ce649471f452c730b117e3d8565310de31c549614b44c4a38c12a25292b2ae296a78aa8a54bc4bcd70c92f42fca3)
(br 100
(k 7 16 0x2bc4e5074ec16741c554c415e9c92e276cc8989535442a25f9990e62dc4888f0f44349d88f2b21cc4899926a1e4c10910c1a624d88f1422a4408c14b42cc2444ec9b305451312144b43c97a4bc18e8394f2a64c42bca9a760994c52d0c7564265370b307eaf9450992dccd)
(k 8 28 0xa89993ae51d310d7132624b2ad22d254d391455d42f4afa9e1ad284cd1312963a8eb8b48a13362bca3aa2a68a68d714d12ea9866b3651c959a92ea96857d310992559525e1422d254c990cd2dcba8c158c25d3b14b0d712a5345692b15e334688730cd54ca1a6e2a62a69b86f15a3056109931c54c3b9430e631ca692d06d344b08ad2dc2852f1692c45a5451524d5591315fc284988951a223c39883095564a309895e2b41b9752de4bcaa94f2be61c238578ce24c9684fa8a28c265530af25c3b898ace0fa194cd18306757c428a9a9a1dc5694f4dc15e4c95315a4bc3d8a356433403121a988459664e49b25625c990ee0c6519450de1ec548ad1626381b426e5f4652ce86a6258ca792f2be51426c8112e4ac4349f0f64b43a8ad1466084353750cbf)))))
(k 8 31 0x14655c4c426c988dd564738a493151d0717550c2e412e2ea498c193e5c8c7102838a3a862626497e26228c565612a64d425c52a9a6683982f88397e1cc37b1639c4b8f618241c8f0c12b2af823ca19465e8838c726e304a1975292262ac8dd1a255c4796e2b26ba5a09520e9694d2a22626489716a2b25f94909b23c6b84da6e5d49a94f264304e14ac4296b33e59c5894b15a4e49789685f8b1296a2981149564ab8d11450c14c44b4bf2ea28aa58ad2862c5610525611495652d4d4524262b097526a96a7605853b52cbf4e428a2dc5093b2bd6d0a58bf12a58d2d2d42c45f9072c612c3992f12a6484c4a2a0e4bccd0a59672ea23459a5a6b8ababe39d17))))))
(br 156
(br 116
(k 4 13 0x4fc3e8a92862151d28e4ec9784ba4a26c5a8c1)
(br 102
(k 8 28 0x14728235c4d92b1ce28c1464092e064ac2408712a24c458a0e385250732dc2dc6d09563c4b55d2e21029a84b55316e8b892a3a4bc35a5b97522e8c83291934425a9894b2da4d49284d1a239c2f8bf12e4c89591916625c979075343453f04d8d10ea5b892a0e232a682c438a0e554378932cc2cc475072a24b4810b34bc45c8e95317e5b44c54b2ae5cca689726446459a7e20e12e92a569b84ed0704ca621d4a295720e39c9a946534264518e717e959370a30f64988c8a310cb994308ca0e5988389921441c8b0aa8e70ee4d4a197716651a7e0b34945188d2565885549b24a25c9a9432dc12b1a232aaa2324a935166594a28994bc49468a3a1326b98e10212641cbf26a2ae8e8af13622c378910951264d4972762322d4499312762052f28a4dc18c5891a39cb9)
(br 95
(br 112
(k 4 9 0x2322225c8baa8e172a28ad28219c3b8ab)
(br 92
(k 7 23 0x15a5b43d92b0a94b44da0e27c8c95526a2ac47456873aaa4ac9685a8c9aaa8883d9569f83f92d28a25ca493525e58c4451922ea68a79372ee4d48e91725650cb189b0caa98a18da5a441c2ac9507b514b1a622621f4515113040f68c8e726e52c8b93109e2d4b486d28641cb182a982868b799f15253ca49350934748c88128a434a994b14151c6391708b93f24c639351522056309515a4b89888b8f6558c11ce26ca3)
(k 8 24 0x1522869287531ca7892a1a514738ba8ad4dd1d07b4444fc928d15049694d16d45c608fa5eca585885bd3b494166b6a3a24a15558d6d1065153129e24c2cd3709b932b984292e1022155309923a388428a8a3a5cca99456bc4ed4d1251026bc6894123296858d3116a434a311d2628888686728a25c588592c2276368a30e23444f88d26e53c9a94125a609362da644ba8b126a504a59552c207b0a99323e877106504688b1136408a912a26e839630c15152509690288883a3205122246446a6e5680f68391729e2a445cb352c9b88d28626e3393f099474738a7aaa0c256860a225341ec56a328695e2764dc4c94d2924d4ac94f2e64b4a29414bc26e14312632932504af2224644f877152254aa94d0e70fc9f8530e2214568a32ac30e28c9ba0e5152b)))
(br 88
(k 8 28 0x14b0569560ad0b335c429434dc4dcc10c1154348ca1f44c44a8852865cc388a93243254949451855a222e426e8b91a24a2b4a693f1663448887d2762e464aea28a2884b8ab50428e12ea98b72929294113228c288b911a4d86494d1824c52b04ca2297888888a6250c9f8692d445ca58b929a4fc978b54d4194e1033a6e22cb193f15e524b49350fa2925749a8ab117434c91452e468a3a16319c4bc5b97530e494569ae2c65bd07040936a584b9072624884349b1564d4a686212a21a23c9b22c2ea8389a9668e82b51d4fc276ba86d11a4c48e93515526252c9a9251922a95e15a4d49792516a5189285791e28c6388525e2aa98892b2235c7d0a39370e24d53f23a2a6988652e65a42b4a320e2ccb90b938519)
(br 151
(k 7 15 0x6485990d0b361c9b09b2342cdc308d20e31c4b8b32e41262b24a8b32e573060ae6a7849a8a0952cc9889335c16a555311724fc45c8f12235c4b88ca5ab18649752ca4d44c4b50d74b45d08f02a9725a9452822344c8c125a518888b925a5cce1)
(br 149
(k 7 35 0x27e5bca99172be674c084aa9e304b68c906b9311322348392a12ad78551162dc2a4750951f44c53b0de0b928cab9712fe4ed5f0a320c2ad75051abe4d84a86d2d441cc9286155445732da146a0ab22b29b949095282568558b5262cf8aaa6a39c4ed190d749470945)
(k 8 25 0xd74948888d15a5343d89f11e2aca794327e4dc1064dcab13e25a6491927e02cc4b13e1dc9ba0e648ab1636446554324441c4f91e136445654c4464988b30ca2b4b297225a9a84b90711a2e51705691141ca689726a244bb8bd2b24944f8990c91324fcb328e20c444ab2864dc2ccd722eba8ba80ae96a221cc9b10a204329412da53c569350b946454498a2e5a8b081dcab23c8694f22e4648386715a2822228c888a622048d2bc58c32a2e42d4969365244ca96296172aa8b54444454310a5948ba6219c6094526a5d4a084fc5c9770e651c5989b5d496943132344989452928e86894926a434408a915a214a29412ea928e70b924a2a43e8ad384a3)))))))
(br 102
(k 8 22 0x2f45289f11a4d44a8d110613606a5286511a174b089122e4bca083ea4a344b70b750c39ca98bf10614a5b8f616f1ec9b89713118e25d2b22e55c978e1161294991312b2504579534fc25c4f96605289b0e2a89a104a3449da4a0fa284418511a250c5987b27e5190213150d1d1432624644d8baa9a39cb904a8815449f8639a2474a397d1631641c4b9040ac2509690ac9429b8929661668b8598a6936584ac8b517e234b88b917a1c5450571514944091d1a252c831b31420e6234a2ac62b29b94727e3444dd1d0a345c2cc5a9729883a8a50751cc18ca3172534284528f649452c9f09f2f428cb705720d190c723a4fc2e4be98968c9794b2d25d4b094550d07)
(br 95
(k 8 35 0x7917ca3152284c19671ce45c9b9732a622c4f83d896234b90a12646389716a1569d88896617270827cb94bc09f2e511156194a094923220c51a961462224b94123a20c9597f0ce24c3298726c132639a71425144f8812224bca18ab0f625c1d4e14940f688af60fe24c4b87b23a514238e134e5fc2184997220caf0558530d21949587b0fa27c4b8b3494408e112526c6393f23a368dd0579af1c2928c922e2de51481282374468ba9724d426ca38e122e95895a7e608126328af49495828d2b2e49f892a864bc6e91923ab185bca192b3162849d84c9265cc2043298716a444499663169fa6e58c0ca468e75142bc4713727c5157b0a111a204a304c51d28c5985994b276132b180528a28c9b31c12a1d4930ca3221ed592ce60c97947081474a584aa320f64683da762c628d17050ac626c4f9825ec24c24c750ae0fc4593b11a5a8e72e507)
(br 81
(br 177
(k 7 23 0x2229f84785298e585310b52322ac238751425c8e715951c2c22e5112fe284a494552c465670b928a16e98a2e37424c4f96128a55416c8f30e284ab866d4762c27d2b0c637452c27c40a56374970692564d82f49b1ba5b8e7106838608973841ce5d51d14a534af8ab3524d4a596130a3445e8e112a4ad4304a95626c839450e12848ca4a1192e52f)
(k 8 24 0x34498a922ea958295491363444453115637457d555642ea95b0e2562cc989555842b295a9a29a51cab98e30e8c8a288ba6292860d573840be38483ade55d671112565144088f1832e42d88326a1423445c8c38e7156ab8a5474b38e150c24a70919286978c992512545c54c4b2c246451d0718b57c495a31071bab7898b061831cc5c957316958e12cebd892839a8a17c689670e726c156929452aa564a38d12ea4bcb295720e2d5770d150cb88b39720e22e4638ab1a28889891168c262bbafe13670848907166204638b91c28ca960dd5945997f29a444a08bbb1605f62d072925d43062f943222d39531bd306258ae96a15912d7b0a138411c2f9314644452f17752d3f))
(br 91
(k 7 21 0x10602b906508419ae3054b3261190caa5ae61ae465751250a1244d127e1825352b14b2765cd071190c11cd5714d14b14292a8a0ab35c45d3112e4fc5a926262494558b50ea515111572ea2e688a3a3744643d94912635c2e8c112e4fc6e8d14bc28a4446895318e23c9d91d1e543)
(br 74
(k 8 30 0x4ac0465cd5925e50c4192b153082529321c43b89f08f15e50cb18bd3065cc958530ee5d44f9561f42a6559223244d8e712e0d74dcb34940d749499166638811ba4fc2be166bfa62534468dd27ea08b90b34640734ec9f8f618c558830528a664cb285d2be4dc688bd4c44f8930772bc0cd6316a16a598155294ab16a9d93250c2865ca5e0fa264670b326c2ac5a8971c42ac58cabab22f44c4a50479692ad730b25dc4d852847a564692f12e2cca19ae888989633065643b8c70ca52c57857cb926e554c196718e52c8d1ba25c4189b1ce15e5e84994727e4dcb393109e68c508bd12220c23c1a966504c914a26215e39cac8c1a6e31d3b17b4fc4dc9b0dd51c58d2f19c04bac2408af1ce11c32833a6e9d93117231858d3b15960c4094133a4c45c88f4ac2c25c8a523224a57ae60a124c599732ce58c4c4c711e4c8b9823c508e6374338632ae20c4b8c913239d3b27e1192e4b314b4c47b12f50d07)
(k 8 25 0x5282eeb09c20f21371e4c19632d25245489dac24cab21361592966b8f2a8859a82029aee5294d28a5a49d8430ce3245e94154c23c328771921645e87330a988498731ec24c23cab18e1c44f8811521ccd14949f8498dd1668c8a692f50c8e82d4478931b49284d932514229710fa2042c8a517a2323845288caaa50c4d82eb1e5752f04d8b94c4549653451111114a284339061630a524aac9751c212e0ca8b97220c1cc9b1ba0da1f44d9a24bc7909b8f223d430c28f249468a221c2598264e1276374ae93511a4fcb18d1172b09822c21493049782bd7311a39c730ca11a498531922040daac91e0e2638478d22f4790b991e2782c64d98318e3c8af102338dd0bd344494529660e226e499061452844786517a142468dd19225c55c9326239c5cc8317368c7b0b784b98eac883102584a59731664c85c92f50d07))))))))))))),
(br 135
(br 115
(k 1 0 0x0)
(br 139
(br 104
(k 4 12 0x4f55b54c8e9332424e49d9371062429a925)
(br 96
(k 5 15 0x10d135058966434435352a650c99a129e8a19721723c8750b929e5284853b212508a78b30b348525)
(br 89
(k 7 21 0x3184a9420c64c85d1620cc5e8849922d45842d452a7a4f85a97207b1ae9d97f2ce5dc8e95b26e57ca7933172cb8cb89519220caf0528c61cc2e8bd16a2bcad19a0f62bc8f08e90927ca78a615a21a1c456a7a15a5a85a95222c2b4a103d8ad484998732945c8c917a14210a3e9b108a2a44f88b14a2e4b10be9ae1ae52833494114cd1bc48454c4729e56c9994324a24420caf13e2c493)
(br 134
(k 5 14 0x585532721af4ec469690ca62c4894f2b21628e8d724a4e47b)
(br 188
(k 5 17 0x16284856a223225c8cd2fa4dcb08a10d7494649390b94b54d13b68cc1921)
(br 40
(k 6 21 0x1292145b87312656446835d2123a5682ca22424148b925a1946f94a6442142c4ad25a1ae908831334d46f8f627a1b48f13b2564ccb494d19a4249493528423471)
(k 8 26 0x12b1ae50c1e43349356435c6309529e4183e8b21423349c92d0fa9d83e8cd1c40ad56c3e87138e55d3d2762b6bb8a1ad22445787525a084a9a49a9e4e427aa1a6a4ac668a19514942fa1771c442ab69e8969422a2928df272475531ec15aad93b26e35d330a994d2d259c3292d13b60c1aea18b54853d14328429a5dca7a42b686b856a869b82b490a864a4ad86f13e1dc969262a695896a662c27083c99a0f2164328cd1625f45852113e29a5398b16a28417a9eaca2cac2a12242244408651428e850c9b9ae334499291373849691d2a6928df29414a3d81eca553454d2d27247424cb50e20da9a8df2e450c4944992923a4f45395f2ae56ca78950b72c224292a8628635d112a6528c91be242478668e207b294b90958ada860a98f24aa7a6b89f13d3342ea6692628616a52a120b11b4b953443)))))))
(br 157
(br 61
(br 131
(k 7 26 0x834243c8b3554bc98f3222e24fcc7ac23444650d2721a28e88e8ba55c3258b07914c5346b0b12bc2e615d1952c254299722722cc6892d31e2545c9b333414b2546693911e25abb91d5ccab85396639820c56aee25acb87307e15cd39572b253cc7a7a16263c3449514d434306c79092d2554b2a7a3349ca8611a23c9494d2724b42550d1722dac794127a37d33)
(br 107
(k 8 28 0xc6554ab85d2ca4d49685b5212b54d083584c586b07914c295770950a63e8298de1be328568e229a14cb91a229a474949772f2344a593528454c05729483594a786b11e62cc888b1228c85ca7211e25456499434464162a78df35e55c5c8d12b25845354354c1786526a615691111be4682b85054d20c474cd1536b49081950d60c5d5613362c253d590b99616fcac8651422b4634fc18421aca84595a37cc292d0ba3346f1021fc5783794e244242329422e453c3798f46413d4306f2f4b3)
(br 99
(k 7 24 0x2129084f0ea4d448883126554b30a50b32b4b11334fc3c86b090a862cc9513f0ca668848951c429e5295553453c2cc4aaa6166a58a6b22166b282a4835fc56a321662543a8b72724649f91e2e62cc4894d12a1e4a5a1a0de7481bc9304729446972133474d1)
(k 8 30 0x50dd70de2bc2cc6cd570862342cd0d1531d2474c98cd15e5349f8ae29edf96b1060deb98a9b0671c0a5484bcb0a0f2a984aad2052b26286b78ae2a4ac9572f2a68908d24d4868c188d0a167caf08d1742946f15312a9f8595212cc2949e8d627e5c85989ea428e854d3f29a29ebc98b27a50c254b317266811ca53a5a70e918b2ccb995538e42455d0d52ca7037aae1b850dd70fc2958f054ca5464998b12864f45e82849fa42568a90538e64586921a0f2498294a11624ccc10a114a3049f8932bc4fcab91e14a284910a71734851d0a714a6685d51d2865a43993d344b70424832ea62c2b54f23a1cc4f4a50a513c194b111d0bc6896e1423585b99a3a44a8b90a62cd77))))
(br 91
(k 8 23 0xc623a04519a2c49094a8c94318e194179061692848e88d1cc2426b91607d01aca71f4329064ccb08732953d09119a3884749694d284b093d41c35ca983991a144218839224250d12108a2345582854f2949a8b12662bcc113d15e2a4328a116220e39883a3a2d46b88387d3348f13d075424579260fa4cc528751222344588f1530f2398c987314a62cdb8d72be65caa94f26ea5886aee0f2194830a0a9a668279261624cd070d71422e68688d23a504bca424d84f45045086f2ca1f48ca4235ca51212c4aa841a7e24c2c50d0ba54c5a8a926a5682523a88541c3293d1553049998f2424d4d1)
(br 107
(k 6 18 0x55c6b08534e2c48e9391a24342e88f0e26fc1c46d20c4583690d1a2bb8418d115a234a0939086c7820ca51bc21a2e54d1be484328711a22b453)
(br 102
(k 6 24 0x12631c31ca78b90c64a8b11022f43c8b502e1ac4d88d1321d2528498ae09353d3f0e62bc3a45998b0d650cc1aae0dc53907)
(br 77
(k 6 24 0x4b49c95f2322724b54f2de4f474858a9a499a306d20e99852ae654c3a5570254c901cb314d1bc55d2118205c3582946f29c1b94b)
(br 85
(k 7 29 0xa11bc478d10484a50d61b5a72aa286b08d127e14a8c8485436dc52d9721a5384196224204a8e6244508c126a464a7162d398f27e1c46f87f1a25e48688f07f4dccb977014d4d55c179932bc570a186d0dcab8be14a20c930ad31c2b49fa3a0df1b4b9)
(k 8 35 0x57057c2b5a733215c3493d2ca10a86871254c7a0e1b4264a51be1bc504a68f254c1e51d1d24985282e1ac5bc2b94d4842cc3703794a20496961282554458950ae2843c89929c14a54ca70da2bc2b94152c60841c869592824f49c93331650cbf96f31e1b4a58ae2bc5c80f02e1ac599112be37c379532ae0dc9093518258809c8fa418a528214cc296d2524b4488b941c749261ac3b608f41c3890d14cc790622c688b914d5cd3d0a51bc9a874a4213d24c7331668c121544c698129e4e4db96f3b657cba9553966ac55593282498b12cca581718254cab8371bebb820d791835343598b2e654cab95f0932cc649212ee1bca5a7e0b107d2143a88d2323a44a87907e11c9317a2e41f4a908529424c571a22b45385f2961acc7)))))))
(br 91
(br 153
(k 5 10 0xa08a9ab260cc789b89e8b15346f94a23a9a857841aa61cc7b09ea126085692504e4646893f57c50507)
(k 8 24 0xbd23c2c49b19219a5a84e4d7434282a794e28435c2bca109e1bc5388b2e610caf84b4fc35cd10cd1262c49113f50c6542bcab2be29c6b92947429a6b8731363185697714d162424909422d6c58c913d2f420c690909ae2149584f0d619496a9e06b5346495e22c4f8a90d72342f4568a124c484569291922c51d0d727a4745784b126488a689f1a22c44899a08535ca993f25a4a4ac866aaa62c1a26691921a1ac5892114252c9faea5ac21a3aa3a31e55849b260d754c6316d50d5b1ec5b46f82ac27aa98f22c4909ae2c2848a994f29c2e650ab22421f46506526c8315315e2c2bb86524a398929554742aaaf90927a2c427aa69ae4dd430a1a3a2868495527a54c6b8b12b44843299a528284868869625853714e3445653f2be4948c849a7252c9586b28628652d4116b26c4e52913719a56ca7a7a83848452d434249e8911092c43c8a724a344c1))
(br 85
(k 8 31 0x8482861ac9595b2544c85125a564378a691e234534af54c909ae1ae2bc910bb9ae65d35050d6d27256437921302244d759c34e6b94e00ee4aa9aa7aa629a424ad096aa6928df16a4847494a0bb8bf9ab15c6382a8ee2b25795b35c5284ab7655d5316a69c3792119229d3f16b4dc5ac578d717c256484b69572ce4b4928e92955f0319371d28496730408252824414c8d54c3289f12a294198731ec294c11094dc1dd5f2e41292e44d4bc9aea9853c9e8df14d1113f18c2f82294a1cc27a23c8c92d28659c2b94b54c25a2092b0a62e48c9970be4a8418850e6528a726e28663863534908a7abe36817d4f286434368368c94f453c74a421d2b4874ab603b9d29f95b0e627c318834dc50cb113716256c318732d2484d71531ae5dc4f8a98ee5a43187314a27e7482290d162638c91be4847b47414c419430e6242528b92ce4dce10770a79d2254a528654cb38df11e12a3684a95e31c93)
(br 107
(k 1 0 0x0)
(br 112
(k 4 9 0x1948f0fa5ac3781dd4d22227c9b93620c5c8ad)
(br 99
(k 6 18 0x2f40e22c5530535552cea9a121626683d8de324419430589655dc8f02799a2e4528b12422541f86511e599262b6c582320e0f62f90d)
(br 79
(k 8 23 0x598c58c68383706689557c2cc2f9425f4468c923a1e4730a1941334968df0e9474a514d26a344959670a6bb89081b9662549c91924a4b42b9414dc334469431072e43793726a4883197729e52c9b9070a54749b09ba3a284b896521a4649582152b30e2f48e93d26ea094d2524d50904792525248474967136af896a9a33441d3927a4d4598124a54dc9315524a11a529820ee3d85049326a4dd6b26607494a0f26084e40f2825994353c3189306f0b32d44c95b2d2234a587b1d22841ec7912639837d770531ec4c8632864d4295a712cb386f8a70932e46493614a3a4389692324349a9432f2324b68b355c998498df19255c5703d83c882398529260f63183d0a62cc1cc6d0662ae53c6f0a759c4242854f07a0cc370852121c4b51093244244715726499a9aa988e83b9d214c3d8c91664dcaf)
(k 8 30 0x14f0d226e0e63b8f252c4f565232528a117a2c45a92511d126a992d2d64acaf8096474928af3222f4b286f5dc2f8b50c63349b8ee29d4127214a998832864d41c45dc1bc774dc668af2f24cca18830c662c64a7e14e5dcb329a0b154c12c8d2d2304a680b0a608ca586b3164ac528af17a29cd38b306e4cca195719220c7b11d16223c49ace24213d06d335533264644192b21a0968480f62b55313657ccd8335dc6f8af53cd39b70a559ca19970be4993311d2129b8a71822b907))))))))))
(br 131
(br 115
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 139
(br 100
(k 7 20 0x1669e90a57cac8a1474468b492a1d44cc9d93721a27a468428d229c8e931424254474732d412a9ea9604f92a4cc4994b2452d0a7007d63494468672ae56ca783308e3988f16b4f49d839a6e11e5b8a6a862529999a16e27ca58a714266c3688d08f334af)
(br 88
(k 5 17 0x8e9421724742b8bd122868b315a24a6896d2c24f48a8494a11a22445c8b30c69885793e9b939)
(k 8 28 0x14522a4cc9882b2514848a1a62b197129a66d37266262c1915284349292722969e824c8499b2d62b4e188d3462bc928f260cb19ab276634428b32ca4e498a3a276b38424b19452722bc489514dc8e9590b95e4689252522dc3199a03c9095644dc3b99a234a10cd4e44c52b2ce4a55f1461ec5e4988cd2ea52c3589d9661ec2e59b146172d98b19a209526255c8d27a063146469b368c24d8b09f2cd870a32b22546897529a544cd9291e43446b531163564ba8468f2af8ac85ca962969d92960c928b194b1314acb891d2d228ac39a708a972514a694f1634c41cca797f2cc8e825657c730d6b18b32ce4dd771654ec56cbc8b72c22bc9d9a22763d8a584694623cb0b062c6544ad94f3064ec59926ac816b36296382668b228a9494227a534534592ae59c9d9514cc0571021e4489425140116a52c2bd3d1a21f42191d20d2d)))
(br 103
(br 100
(k 8 21 0xa6a623e867cc79ad08c99a24446b06122b8a624a88ca8219a4242558710a9e88c85d2e62d4af8cd1944240ce4a9771529d89328612a9e8e21190349664da764ccb1b3226252d2b066a761d4498852841554b4312f26149e8652ca1f44c5410da2a5590554953349e94108a2aaba98510a27a3289b4a42ae5fc23951614bb859b0e166a78c3b060c6af8c1959152398a8ae627649898a8230a94a4a17158c5dd290f25cc5a92b09326c8c92549c5644dd3d4344f4868869661e51d)
(br 90
(k 6 18 0xc7a622849c9150668d228d190429424f45187722a5283352d4ac2cd411314745690d0989392da6692728208c92a1e5752f2294509314ec8694510d2824653d22a21a84896a3a2825683885d52cb9)
(k 8 28 0x28c1785c82f2ea6144784742f28c4eccd252114335192344ec71066ae628d4d06691a3044292511e264235290a34745687119425463d194f42621362e5412721c4569092b25ac8d29aa58469411194f49293928a4c4aa849ab24245646b0ba474464cd13b50c99a6e14625468a562cc4dc09ea69330fa26c5b8c11325145653b0d6968ad2aa34466ca0a4a25a2aa5142954d0b94554b11563cb28594c428aa092724a5d48aa562622cca1893266554594a19334eca2975544172a597517425a4c54d24a29a598633345440ea5544d9150e23c8b30d651498ab22a4928854745948e9594242541724aa76334989830c649d1913103292225409e488622cc1989b504a79332ea464a58492122045054d14b334a30d1232262a688528a25aaa91d24a614959410e29494226e26c429252724cc228732d61ecb288d2760a6aea8c92a4f50d)))
(br 91
(br 157
(k 8 23 0xb13445085791e02cb38a71433345293d2961ec50c968af152294568a59423988c8a588e83e3c90d1620dc53c4f17a4d84d8af86e5a8318d64fc998668590da24c548990bd1362a519065232a594f05f0c615c17a6e04a1648d08d4b42bc5d0d613306e4d8a91626389c86499a9f84d92d2d416a4b4710a94941ac4e53f46452d0d29c14e6684895e5148e9a22320dcad09123a2943689b09b184578a58e623ca120c2340e6a5942324324991520f25284654b3448e8b50d133447)
(br 187
(k 7 20 0xcd0aaa529e98314a454a29731834943349b99b0ba1acc196127a96850c7732aa68649712c42625e8a9142a584c4a128c4c41e40fcb88751cc498a328428d1d11e24a5892918329a9e83e97a2c24f5090bd4dd4114b14b0b250451a625a88e95924a29c9c89114d3244749b4341e4282399425685088314657c948cd0948a32351d1624e4d1)
(k 8 21 0x419194c4424a58c1a4a27d410a1192584b69ab2b652d3710d5cc2c64554153c18eb18a910cb38869315642d2a6a8a32a37e8c99a1622b44f973256514278c92b24f42e879234334aca521360f24c48693d18c3aa3a2122824d84199a5a8a08595090ca2644f8a6a9e58898922142469450b12125a9670b15cc1e51d0834a42845d24c2c64fc9c8912ca24ca0a32282136a59712ce334a19931a24a531092992ac868a8a0f25684c54124a2562282c943514949671463445494214361cc890926e19263868a7e2944296d1854945bd731912ce42439b3e24a424a89932d2594ad94529e59c9c8aca6e4b4b688d5d4494cd0a12d4344ad4755f)))
(br 157
(br 158
(k 7 20 0xb363c692e213c54453d330a7a32499932ca50469d4328a162504529ad0ba5942bac629ebf88687b14ed78b1a6e0c71ecb0a5a4748304d87b1be23c578a70a95c45550d10d0fcc928a2942a8a0a4a1062b864896bb8a797f2ae59cb1ada04d86520c7f0ad5b48e84733650c398a52d45dd4b)
(br 53
(k 5 19 0x5e5bf32e55c0a514b4c48688529d8331e15c6891927253c335430a931c23cb10a1254254b320c33447)
(br 90
(k 4 8 0x1411751752e47f08306657c849621a48e8a5)
(br 155
(k 6 17 0xc90c95942b89915a2145294524a10d5d4b1a322b2d38ba9196142c42c50d04f2546889128408e162c889931c50abe0b15dcaf0df9422e8df)
(br 46
(k 6 14 0x15cb12849283dab24fc1396719a0cd0cd284a28a91ec24cb90cd2f449479132968988ad1663254b07e142af90d)
(br 15
(k 6 18 0x5388f0e24348304610c319410831e42eea58531cc254aca8611e2643388e14e5e8479772c46f811e58a322f4b30af14250c868a90a124431847a664743c8c79621ccc9)
(k 8 25 0x8315219c3f8990f22bc3184714e64857a66474968a51721cc15220ca5a3237c5795919208315cb15cc20c30966057906648450ea5144288b1222944a8649662663c8255731cc4b4d112d50c2384697266820c20ca7334988630fa4cc338b123263c4b433b220f22b858a1a2a44b559092962a084287550c342a58af2cc13c066bb8fe19c9507329a6881fc598c91beb98831193341f86711c11da728409e4784d83991e19c5795728a5645cd2d2342f84a96612a2bc2c49b0579621f85894a0ae4883da5a5dcd78548849620fc194af25a2441399218e23258abe0a5234d3847abeac9062e625a26c831a2244398df28411e508af0d20f60324791a31c6488e08e0fe5289923a2bc23c5786925a264528470f6474bb9061362344a99213626450abe0af5d4731e493)))))))
(k 8 24 0xa32a2146a082e4a8a9a424ab94510911e29c4d8b319a988199621435343a8994dcb50b12823e88c8b8a62648a589523428298ab20f24b4d10794944241c4b9166214588b54740b18675658734226c42a8206624cb11a14dcc99730c392a3a85c8b10d410ac394552c494a5966067564a899a2624c89b959262494a289ba122a54d08e8e64c4d128450c1ccc1893324528b91834b4598a313664c8ca522865dca293914667c4896d1a25549288d2322ccc997303eb38df)))))))
(br 132
(br 110
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 140
(br 151
(br 40
(k 7 20 0x5cd5307757c5d4a08e959457d370b7362334598cf172294c08b152c4d4791654f49f84ad4153c4d44689da6286826a3a90d284b496514e1142a87910a07e5894119a2954d0a55442948a97a2ca6f4d387d29e2cc6785099a0ca5290d32a1e49fa4217a1e591)
(br 29
(k 7 24 0x26229a5941151f456a9a3a466b3231e434b3aea194a09c110d1142cd3f13f6b42045b94a4cca10a54f45b5510a094a33c8694d19a6549fa4214a5348a93f2623c8a69312f406f2dc9ba2a4f42e54b07333c998c714e1466b86ba7e2cd3518319e2f4c9)
(k 8 27 0xa51bc589910f261c998a72ea0fc5188a91a31e218c9046b363d8599371464cc5387b27c2f84f86f57c4dc232ca26ee385e9150de22c3d8a72dc0cccf1372664fc6787b1dc56c0be3799b1921ec71cb595b22a478cf64c5184d87760ca989895f2dcd9829a3398326ab393b2821dcba98f21a4846355b62c4549ba5615a2b6544959154dcc795311526e53d6758c2be5bae611529a585372561ec544cf2a63f8df05b8be9f85b8adabe9988a84d99e2cc378a531c2f4b98b912a1365cd0d49c9315b066452b421dc6b94226ea0921534504cf1414c45b4650cf12a648989a15a45948a91a4cc2549886517359418c8d4f49f8a696519e194e08a70b22f49faa23e84ac5290d2845e95f0f233c5946511a0572851527e4c54b)))
(br 157
(k 8 25 0xb196f2ea284c296915a26210a5085e936334b712a106938af98e16f5848d0c72ac534544b10af484af94b26253c284cd4fc23c458559422b45c8c90cd2343a55515e5d44a94e27e5a8bc85e493aa6d38b715359cb082dd795945bc8d1272c42c4b5050a9a5540d28204e2cabca4204e2cab3a6229a122b4a9e2aa1425543e96e3a8b88e919b2dc29d5529663cdb97f126c983d8a715a6387488517a2b4b997957c5345b9211552b53f29416e499270a61cc5cc56abe1ac5cd4b1d267874809ca529cdb99705724ca08b10930de294c714b0fc3258f19e5985d54d1634f44690d2be4d537)
(br 160
(k 8 26 0x23c4cd1527a55439849ac652c3a55b0b55b44dca894b2ca5bc529632c256c99b161be10a5b93d2965bc9f8c92c29888aa9e1552dd4d1ae1d24f4ba8b89310b22f4b716f35c5bd852422ead089893753416a5b8c912a23c578cd4fc2dd650b727a52c908951465285842c8bd0a2684c296e324c794d35e5fcb996514a4fc9bb0e27eadad60834c4908a796e35c5793f29c30a23ca89a52aa256b299122a62c5789f5ad27028d4f2dc544a6a4e31cad8a727e3d82bea6a622b4aa93514d24e8a89aae626264899ab6127555ab27e3a5530bd26e59850893a9629a518afa420f628cab15323c142669920b54cc8a94d24e9b85692111e31cb30a51422cc568a32be585730bd3a4cf)
(k 8 29 0x2dc13e1face31e6793d14621a5887718e146ce839a6e296c48a715f48430690a7e162b98b396f2d25d4a5acaa688d2562c633c5b8af1754dc5359b25613e4dc5b8b51461446b8cf52c52c6792b35a23458b1615eaa86b8a32c65586794b4fc45454cb72de5cc62c9309f2cc5587b2fe16e6782394b4fc52d2b15c2a65582d45587517a2b4308c92deb587b15e684c09bd24216a54d3108e5b85b8d227ed38b320c52cb796324219e5995b5940a2a99370a68ae244b8921306538831cc2a61445e8a319a2bca716217c52c8a8b119a5d4569732dc58cc924214e66d4d0b75bc54c8a9265549b82fa7e13e54ccf16531d5f4d42c654d3127e4ac9ba9e27e167454b793f1aea989f16619a4f49099e4dc52961262544a7a660b18a5849aca27d5319e29d311a36dd4d2d2454ad98b15e5cc2ad3727e4ad27))))
(br 100
(br 134
(k 7 19 0xa71562bd4d0c11944d95b0a70d65989f1535a41952719e1661669ba4227698833c60937514595310755345d49518d4852f0979822cc2657516e8b82288d19e4851d04791a6645384d88f254508ab17a3624884896209b2342c9820eac2a6a13123c4d81ac732cc8e88d1624fcb5)
(k 8 28 0xb12ca5987b09129c4854d2aa0b318e9e83ca9e29ec78910ab56c1ec430a70fc4f92b13b17c2b86713d49c4ed3f10a166978a5a2e09f22e214b34dcaf92a28a214510b325e4ac2f9212be5a4939371672148b8938a727e614af91716e4bcbe8452422152923a14453ca693f514bc895a6a5084289526c3345044885d1322047d2e24842a9351611d45a8ab33c4f45992f22e2422c22354b27a244b88bd102a29951555945544896129c939791621c49a9822e21d4244276aa8f62ac9517d2ca4dcbd1534ac29c9b95f0be33c5589116e3043ea8245c2dd45060895aca264b097a978ce94d2c40cf1bd65145614a594d4842aca08b106253c5e92122e514378a716e33c2892b2d45146696129a2ac1899516a28aa59a52aa2349084a8e29e82dc538b352c2553737a12a32883099594215692822962545b91714e27d5f0952ac1cc238cd29a27c4a93f28427c398590ca608af4d531))
(br 90
(br 155
(k 8 24 0x429a90690e25692a5542553b0ee57c4f46f16e1e42dca6a1a2c22e8b102f94d24e2342c511254218598de52c5b85889930a8682fa42988a088e873454ab05f05f12a19c3f8b335d3f13b29a2544f84aca699b2821d4732aa474b38d71628a86b9664fc939420c64cc4995527a4342823991e4c43589f09f1c43b8359660b32b43c8d26784991713133c5992727a4ec3488316e668978931ae2f49f88109b234938cf1665d49e82e826a7a4c84d8d211e5591114422210c9f11a1443345099e18ca584a95a2ea5584cc8f4f43353f09d92f23c679a11425997208a4c4b88b11022f4888ab27a528528ba85c93e2643f96623ce9)
(br 160
(k 6 26 0x5b95f2a64ccc197117a2ac4189b11e2556129a5549d94314d0b757c559270a333c9d97117a9885095a0a2538255314f449c4294a13d33d211214fc2845289313e598e9)
(k 8 22 0x14504a9665689aa7e15a958b91621668889e8a2142444a99272f2254ac8992ce4fca68b34541611cc5b8b14bca78979ae3225c5271352acb79512764f44bd3f2422e50d05096e17a4351524ea184c88529474829c2f5532dc3487f24e0ae4f85f0572a6284d7336294328b30a11666781c5b12569785b9631322cd3b2221464a8519729885c51d14d4c4c284745129aa990d15350c256389692a21148691d49c4ad3d1714fc4fc5c4d8ade4ccb4838aa229a938b895a3a5350a593121a4d5a510c53d3b02322a2769f91d052b381c498a2a538328e91025288e95f15a2844a8b8aa6306a68a293d27c588a70b92949d8e95e450c9d84aa624ac454d711133c4acb723a0710a22c4508b94c5350cf435631531af4ec8897329633cbb8a72cd55)))
(br 85
(br 160
(k 8 23 0x14b29a24cc885353160c31e9da7a23c142568419271be63c3b8f6b789e8be172588a58939422c4294950a524c47ad631e2625dcb294524ea692b2c66b8a593d12a37cb198356c28c508b91626082296e1315ad1509394631c5b8c10a32844793114b15c4c54d08f144cf0518df10a2dca594a15550d150a130417aa5a622bc4784a8609464749a93111e58c5793b2e41dcb157c9f84a8aa88f1ae284ad1624c46093f16e33d370b72be4fc678a54841829b9313a41375849e88a12a358830825a4b686085e35c5388f2c64d4554cf22a4fc4dce91be48559)
(br 155
(k 7 20 0x5f19e4ec5293106f1ac2341823995a43521046a966b860a22286a68cd8ad23c17d1d0cf15e2441dc731820cab08b18d60912844517a534484aa94aac8528ad24c264609891021ac9f88f10d244578bd14a9e8258a511e4849d8b89210a545c9daee0be9892a27a2bc8e951262534b91432424f45c93e23a092528bd12a4d44f9d20b94544d48b9222bc45d3128623a2aa98b224ec50cc114327cb1)
(k 8 24 0xa6a4e50c9099714a33ca295b25215a958c2a9e57c33caf89117a2945696532e515612221622aaa7a7614f285310a1a52444588af2a69e8539d22525549a91129a4ec579650fe29c588a50a7234b912b1214c449d0d29e1e42343a9721729e85c8e226a2a65c92119e6b82b8d72c429ce917a288af895ab22c2a196b12b53c4a4a794a24e9d8a7a7a14e9892a15e11a5c8679ae29a3c8991820ca5289495a2c45e9212760cf2d25e4ad4f42d2a18ac95129e4ed634342e49382e535434529212525849d9535c415c4a51514a0f65183b97227c9545c1ec6b98f1531ae18c2e96e2c41ed6517317ca18949355dc2559107b27cad8b98ad14a6086b8952f45dd591774fc2dc6b96513e57c4c93f2762849599e29a33c908bd45d6f)))
(k 8 30 0x6092f18f54c578df1dc1986f2e665c5989b27e14e252a9a9e33c41867857a9a938aa95f19c58429e9595525e18c5c99e20ca19ae29628c9f8b125e4549a96e14f2dd3b18f12a4cc9f8a316f28666c4995530a2bd350b72c458c8316637d310114cf28c6652f2b458ce908d015ab4a2a3056d362104b089f0d69793f0e995a3c84f9a759c5155118f5045059109f6144d5551352aa5881d48f27e18c428992544bc5c9612aa2cccf1752aa45c9d89929e27cbc99129a2944a8b12a2304b0ab216d1e458a3a28a534409551262dc9d95104f0ca1accf0794fc2ccb112a2aa8aa1a1022644a8a526a29a4299a28227c5294f2c25448e9d213558ccd8a0a2a51458d61296554664d710d614a1933135334584af93b2824a8a7a7e98a6e067a824bc4c95913eb693b1d25e433d610cf45c4bc35ccf1065cca197f18228c749661664a94d1612769886b8731d29a86b8b72863d86b4c489f584a514e59521)))))))
(br 134
(br 115
(k 1 0 0x0)
(br 140
(br 151
(k 7 19 0xf629a9d8b314d0a6a6e50a6226e6788ab0e254284a909d8a152d270d72f426a9889896e49cc904993b16e2f49b2a666cb98a327e454679270d70ccb50d74cc2d49391113e2dc428791221ec4688aab61220a211e499361f44288d27629ab2a6222a9f8498a107e2a4c08550f6244648a709e18c938da3786793116a2b4b487b27e5545983ca9a29a29e3b931284b915726649c6b9530c933ce1)
(k 8 30 0x15314d35c93a7227ec187d2c626c1ecaf2ca0be2ac3e8b291126c3d8c91222bc4aa6215e10a5889517249835d4d4dc998c28c589eaa64dc399634c4094b912a24d350b712214d20c2ad630be1144d45714d26c3d87d5ac2c4af2aa17254cb08912629c93315349c6447914d255151661722444a8d705e53f16a69ca7aa629a4a9310be12ab29732ac4d83d9260ae1acb313f11e2346f0b30f65689885ea965b8ba9312ca19c54955116114b18b70da25454cc926e1bc4c49314212aa68b514d06d24c9b1314cc2846b96612a5c9621ae2c4578a7296162458a1058a624d89513d2341c4911e53b05c85ca62a982995e5cc2f8b32664dc9f15324e156369c215129e4fd3d26e28c1ed1113e27a93899a62384cf04995e07d4c4578ab14e2843b87511a5b8ad14d1ec5183d96607b4ec412b612a678e131227d21))
(br 100
(k 8 19 0x24a26c4bc2449e8b14744f56907b1e55912a5c4b094b14511a2c21d49914b25e53c5989baca4884da4a1661e4b514b1ec2444d8ab2a65349d859a5e1e53d09b26e5889d9171564cc9b92a9884884ca6212f244a195516a9e83ca3a2842e2aa962122a583d93153d2714d098a5e4ed4513145c9e8195312665142ca6a30a368b4aca162aa98207516a1949b0da4fc654c124a2545394d1561ed210b711a27c8e96913b1ec538b30479668b82448f2961d4598612722044d8a12e6585350b722e0d6608ab11a4f48e84c43ca963686724e53c478472e6a983c8b7126aa83e85f22e1ec1eca10da2acb12bc264478a992f14227c678832e652c4da6a1f4a68b30ba1540f24c4991d492897899484e1)
(br 155
(br 90
(k 7 21 0x2661fc2f4b31720524a8b996e5342cd511432ac9382fa7e24c4684ca622842dc1e49312a4d89789527a4f81c94d2a22cc988a10cf1834bc9d95155c2ac18c9b19410c5c92a3689886d22e2545089f25e086499432c425e4d94f1322b4a6a2a0a25cc5c87517a2ac1cccf2862543591726649c77)
(k 8 23 0x2b4b181dc9316e0fa2e44299e53c495690792b43994223a23a679350f2444aa9392d2469731112e66084c45894223cb98ad20c4d498a962624a83b95509533c8b8d7272a68a6a7a14211e46835aca1cc5689f19e0a8a6a6088f15a5c89e9c213d23452d3135c2b2234cf1312bc4f89125430a9883699e49853caf28a33c88a423064845693d09935d1d0c115e22e98877172384b12ac1ac4c4a894b1e4468950af2c42dd732724845ccc1a22222484d74fc2b4b28b730659cc289b2e633ca68c289b29e50a2a24245d330589426146b9731362e49093922233c5a53d2cc3522645693b32e56ca59550ad2cc8a8aa93b53c4c47712123ab989529a29e5c8e1284bc93d2224e52f))
(br 165
(k 8 29 0x1728a96132e2ee6b96527a544ab14256c22e2bca19561dc45cd715954c35ca9a7214e4f85cc509632ac608a313e5c86b96e27e1c4b1a7a9a80e2938b92ad111454bc9085796313e59814629d3508256c4189e8e22bcab29e5bc3e895286153614a1883284908b325e5853104a8a70ae5dc369560ab2655313e1565781ccab12a5657309913e1e9430992dc598559310f61cc938c12de45c368a7166254830559aeb083a9632aa254429212843e92f53414521415d3109554c2f86f1726b8b895a1064c8254d72cc5091106d22a4f851a425a81b4b712a284568730b9af21641ec950e255c5b8c70de1fc359630834c43181d05e14d2626b94e2625089f93d194a781453f2b44c47312708a4e45b8af3040da6093f1424e49894f12a2b2578b12e4ab0bd2cc3ea7612f03696118d12a615954c42353b0ee10cbaaa609f1b573088a4eb182a85f20c54c98a8a0da5c96a05aaae379663049b)
(k 8 25 0xab8ae284cf15729e2ee498cf3225f43aaa62342c52104544451833cd72d228411a6bae62ccbb8a686ba6acd8c18fe19e66c7718328d2f0a699e2a697b0e2a626a4fc5195692837ace2de4f824d4d1314bd270a8a622ae9e92f2a62c62598b13d35c55c9ea9e262928684a349c2c698a868b8558b32d255c53428ccf26a0de9793335c565272da11e5084f4b9544444a88bd2da9c8b10538de0da6b92726c1425852f4555511725e49454d3f2224889a860a2e22e3c8ab29a5785593129e24c153384ab534144a10934442f88b8e65cc22d3b0c12441b4951362bc8e92120c3d81cc9988335c508a3139454b7))))))
(br 136
(br 91
(k 1 0 0x0)
(br 70
(k 5 15 0x591311c44c8c10fa2b4908989465548a8b11a22543d93b)
(k 8 31 0x5188ca5e514b688ca7a0f22c8a70e11f428cad2421751e49e8a30852b49c856a42c881c52125e15a51afa0f22329e94527231c539215cc384a29392ea11ca1852946b48a288ba5e126c18cf191484484572ea464638a757c5945a91513616aa29570ee29d4b0b92bc9384f48c8de2d41e4b92620cf58c6b0794bca19734dc4f48c8a311e45c464b307d16a3056522a5144892715e29c2d43c95328628c4897930a4f4498af2e4af9214b48e87b15f15e1e4c19753121ec8e8a7296464519562c49d85a9270b351498827c4996a5c86ad3f4744c49b0b54b43e8af3a4688594528711364543da622d23c8cf16645c9f92f242544a69392564f4a18d72542a6295190b92d4948b329a2e29b8b127226e2d53f2864bc95aaa27e4c42e4af29a454608b325a4bc6787d1ae24452a822ca6248c855a7a0e14f5531191e45a89b08a28caa94123a2c4688950f64ec83)))
(br 144
(k 8 39 0x1662ca568b531256c3b88516212c2f8258ad15e60898b0624a9f83c94a1142948d05295a948234ad5046454d0ab15a15a4c8931c42ac5985f2c60dd6b0a535c58c598ad9ae4fca694118c1dd191360ee1cca79931194cc9583bae62326b9374bc0b18de208498991945a85d2b44d87107111450d290ad2821e422a7a09e46845a6611e2643a8811164a4b30ad4d41c49a8b54c423d2f0ab95a8c99e29a4a49a92d19e2349e8b51564bc8c93e374738b72765843d8e91a228453895)
(br 89
(k 6 28 0x174508a313218c2ee23c97a2e25ecd89b0cca084c8ad29e4bd532d60a94f45699e0de8c83789e11e2386683314226c9886325e9b83190619a4a44d9261260ca8b9627084d8a32d422e7093e31c8a87b23a35c5393b)
(br 61
(k 1 1 0xe7)
(br 138
(k 3 5 0xdd1ce4bc668e9)
(br 110
(k 1 0 0x0)
(br 142
(k 1 0 0x0)
(br 157
(k 1 0 0x0)
(br 74
(k 1 0 0x0)
(br 83
(k 1 0 0x0)
(br 139
(k 7 26 0xa59771925a52519a4bc33c9495f2ce5142d4a525e0e12954b09355c3bb06151126708cd2b2c993916313d4c47314b25e1943889927a11e37c3795f1064bc38a5a19e64898ad219e9c8b515639d530a10851e433c8f2d2234418b119a2ac5a8e750c10a678a50c614c95ab611e2889294625a33cb9067a5aa78519352b428c94864a4a2c4429351ce2ac509824cc6894d)
(br 115
(k 1 0 0x0)
(br 91
(k 1 0 0x0)
(br 140
(k 7 23 0x5344fd31384a78732963a4ab1461bcaf95b14a19c2945193127e2a4a99634bc4bccf0a32c62bc4199a19ac3811e9898131659ca7847252708a324c4bc568e919a1565189b15e68cb9925252554a98cf14a93857ce127c63937)
(br 155
(k 6 26 0xcf0a119a6344d96361437dad15219acc8679ae1c44ccb112d59c5353f15a5545c8d114d2c6344b3a625c4041a625acba9c235cb48d115a4fd2525a50c24ccd0a25cc60a6a63c50d4b1414e47492f)
(k 8 30 0xe26b87910a4d4af86b92f13e11c4d8b90ce5184face156938e919a55d291410678558c62b4e10e63a4519421414c4651415f406799a509332520ce3c8a3384329352c6b78a08de15e9f80ae4c8a915e505570cf23c0ee499362b4688e9146af86788e1464ccb197327e4194f0ad17730a4fc67a829381c25695620c4c9350fa3444d8a13041624f4772ea58c998cf2d61745186719a3a4a78d12ae59c9f0388b115a5d49f94f0d6558a52ce1bc998a319a6b96949406693623c2393f24e17d5717a20c578a913d2acb4a4a27c3592f0cd59c5899224e22c518d725e57c578830ee2ad4b16a19e494978df0cf23c23c5099a15635c631061be33c9307727c26a708e229a29498ace2e4294a324e3a46895f4b463955)))))))))))))))))))),
(br 131
(br 115
(k 1 0 0x0)
(br 151
(br 95
(k 8 22 0x9b2924641824da1a2b4518972e631c49a4e22c9f9170c721a52c9695905754b5646e9832328a8a29191ba9497228a928b090d11658c9685726424c4352732424cb30dd25a4348b858a321aca193f033972465471322cc6495524a3d84b8a892522a9384cac62768b8c58e615b26c3709931c5953f3341412e59925a5fc6384b48ca2a5b5c114b2b449d3d12771c4654901051958c2da2e07345d9304aac2d685d4b089327acd9154342a28c94d22ad4896a8a3745042764a8a127e33d193245049f93b28a4346ea5210d59cb99492c2374b699751d09)
(br 110
(k 1 0 0x0)
(br 75
(k 7 20 0x48a523052705093d292b0856a1a8483249531c22e2983323c49ce91a211e4a44a50d2cc142968590751444786308f15c4948c96e0ec554638509923e8e912d2cc8b99a13b4648a85ba124e4a786394a2344a8b11093244094b21a1dc9393605b21a848cd2d412a2d88d1d25249396d0f64f49c8b121a45c2c48ba32232478a51365c82f6b0a2e3348a95524e52c4b4e927243545)
(br 45
(k 8 29 0x1361425c84096a2dd191150cf24e8c97317a244ac8b75041425c8b52962648d16311e232939455442e49488d1024f4a299a45c335250934fc60816a5956115a1448687d1422ca8aa3217b52d4d2b24f42d466d0d49c2e4b29755f45851714151451d294244a45f4b997528224c4c8bd2c63a4549ad2ba59c2845cab22dcb2955584a88d12924f49d8b08e917a1e4584cd13f4a4a88d1464584b1a2e514204a2a4a96814294892aa2204cd0cd52c8689327e19c5441750d49c4651711727a2824b5192524fc28527424c9)
(k 7 22 0x18715516713d6111967c9f86498e49c464791191422e4a394d2724fd811190e25a8428fa11e5b864919434424c115a29a2e4d112512511a5b4b295129a4e4810c75243c97d084ac28a88c88d2ca51c9c972232ae83c8b949c04f22cb914626c2049f2d40e69d96e16a5d48491524a8684b58b45d4b11725a0669c8911824f4688e92b254494925514424344b08b1a3223c584c9286534464b32aab98911634b541)))))
(br 160
(br 138
(k 8 24 0x5c8ac9371d4d0987272296a289894515c1f89891e4f84f9022c452cbd18e14427d2929a06328a154a19672624fcc19621d4ac8a32525b8b59262c662c9c9cb28a52cd39432b25ac4e4b885faaa2cc989372862b2b198b61c4242d8a52d65cc4894b1ba0b63c8338ea2b228cd39452d650cb98c1122294a58952845b9cf1364dd4712d31c11e98aae16669c2d8aab1e5149c82fa8e31d6705cb061e44f33c14b1e4c18c71ba3065f99e15a9b86793e534358771be174bf90f15e2c527)
(k 8 27 0x13718e3a45cd490cf1d2b78b59372a233d4d10915ea18b7a6227cab95d04258f33cb58878dd2622fd3b0cf14a4edbd0933a433c9f4a42e44f8cf2622f4ae8af52c3a5390b293d28652cad8772ba534bf961116254cf2ea2c4399b327243d2b04256d4a5471292dc05692267955544458672c227a554d39392a222c638852c2c38b715e51c9f9750488a931c98831c552945c88f16116c5fd6d0b92bc59cb2ae618e544c917a08e9f8df4ec2bc9f1750522ea12ab285fada51d6131e2b46bc56a7a0ea5b84790a34a748b69492b69ba120569d32553b28e28c49c989d294a322325c45b8cf1222bc24484a7635e5c82150926e3a56527e23298874ac25745254d13d4ac5945d16d2ba2dd391be16aa3ac621233c749611724e498ab20cf49c9d9471ba2d5450c5a122c227a87a7633cb193128a4ad2d))
(br 178
(br 163
(k 1 0 0x0)
(br 70
(k 7 28 0x4b44b42117e4c4528678ad17223c5b8aa6946f88caae51452429652509464ab95d1194e41d94312d4c43449ca8a0914348ca6e3751711916eb98b09173344b4a327e22e3755912d1634252b11726e13d21a8ba9621aa48a32aa4e42e5191323344d94f21e4f84a867a3234e8697128a4e4518d126227d2702c6a4a2ec38550bf4c42fd4308b2d45186eb4e55c9397f2ce53cad8993064fcb992d1871ba848c1b1e2b2b595521e46515)
(br 139
(k 7 19 0x19a4c4968b11222941f44b9311490aa294a899a2f4af30222aac84c5712842852b12d15e5c5090675fc7044c52d17a2c45194915a5a8b88bf0aa264518952b22145285894215c5a90628a2629694914656484898a1ab18849670b94c4ac9492724353b10d17221a988a512e21a58ca597a2764c45288f15a2c4b196a28452466d3b69c424ad9462ae58d6f26e8c8dd)
(k 8 33 0x52c9285707b69c67892a92316ad93d1a23756112d232a79021ba4b8b72621a726c6690f116344334b71092644b8848bf19a4c44bb26212588ad14a374c70cf1492bc59d092a2232bf93111915e5f95d1ba8688692523c2b652c16d4f464589591ba744b928a292191694a59712a22845c8c14242151927249527155232b184d8cf21a58cb48b904656133d4b10d49c4b8dd2ba5645788f55c2cc585252d29f8a593d37d3b26e63c9591513e10f3345f94b10253c8692717207b17a849491a25449c9611729d94526e4c42e29d9514b44f92b11526e52c9c9612a2292959251d23442d5311152769699e3754d))))
(br 88
(br 110
(k 1 0 0x0)
(br 147
(k 5 20 0xc715e2844b9262aa3d8638af254254a517e2d492a762765c88494d5649594504e5bc4f937)
(k 8 28 0x13b098a7621a1ecaf13e8c818c9da4a2b4b708d2142dc4f94a26ea684998f13b51cbf03b23266812aaaa1a5b4be8bd30a27c1e8cd0aa2950904c599302424a69392ea25452a8e25c408bf126b789d96a1091752aa86a3223c5a88c94a6044f94d0c92bd0f13b14a5c84dc28c1110d244a6a8e104b08a911e61c5a8a394a28e6697312e2045f82853716a464578a5102334548a691e2f45194f12e4f89ba1e2623d827c5f88d51cb91268a851c92a1e2fd5900b3245191ec468ad1ad25c2326696e294294930ce2a4a6a762e42e4bf2b24dc8a8928bf5ac1398e14717e69db92e663ca89592921ec9da8a042a328495b0d22444c5511852e46453927a142a68b1b2a52c139654c59754653b14b5642045c94a14a4242e4af2b24f49d94d3342768499214a5a8349590652bc2fcb917a2d43d93b1226dc66a8a8b85651714b26e4d9511375349c93d0f65cc6484ba4a43d2b)))
(br 196
(k 8 22 0x11529a4b49297d12d424b588497e0f6b6853d8f46443d5910f52c4a45fa6e10f1e4508971095acb71392d41a4c909699e4246954f30628c9f8af2344b56312723219e49d1525a58c60ca327a212a588ca9e5645ad250952945793e25a4dcb5a8a2a24249b9391094b44254f1255bc2bd2925619a2fd4508d09f0228c8ad1913a4608d12b22fc8784f8f64a5150bf155464cf0464bf27c928b721e86819a4f937454b88cf21a424a295114226e95887a5228aa792d2e42128688ca925343352509f4e43355109f2dc7484fab213ea282dc9f4b44642bd2525a24aa88b51d2514690a29614245855925a4685c90917e9589aa38968cd12a68c5c4609432a267ca2a1259c2549e88495a3454b12d28cc084bab228a2c2ac85ca124a4ed92d2a20ec2cca31153448697e11a5144b54958c13e164b914d252848cd1a25082bd612da3449e89517a67c868a31ec254868af0ea648a590946517)
(br 205
(br 70
(k 8 33 0x1552965f8793161ac4a833d494644245c9a133a5f4258a116a294ca87b05fb068c8b711952c9f95511e9888cb3e1baa795d0a5a8e324cf95d32a5548c94f4e42bca3a5a56433c565371094b43d84b1ba4652902fd4951c51d290dd28c4a4b8aaa4e4689195d445d3d14722e23c4289494742423cb90f6172578d127a18b4a433c570f652c5c9094641a24796e22aac84b5471a2a78c73342c24f92d0f614ca78c143c1ba214528af306948cd49c12a678bf24c2ea9690d272334639552e610d33cb98c713621435a324a49f9590cf49c8785084799a12a5c83e95a2aa57818c452947b08c8a645c2e96e12a4249e98f2c655c4e52724c15e3d82a8ce2b48b8751a2304429850554c4388aa9095641acb51474fcbf14b37d3b051cbf4c44c451d2927e8490f14745445451d1922e252ae8a3a1e16eb993f3343753d1295644a4a1a4e24d6b)
(br 147
(k 6 20 0x15e42474874a52212ac8a313b52c4ed830e924c4a5870c933c9896b0a32b252c9c97e3742b2678b512e43c33cbf27a4649c9250cf31e86867b0219e55d831292445646715e4f886ac619e608d1)
(br 79
(k 8 20 0x64937494a589ba2a67c454af13113728e66a321ac518a59192625a894937232868c396e4f415e4a88f1a22965c8c90ee55c2e44dc8f11929255c96a526693d45c19a1e4688c1142a393d30e67d0f0cd2964dc9e8a3172564971ba19a464465092d62ae9297114d4dc455872b267c19c6e9731466dc4245f33e2ae6791919f61c928cd03e9489709b21a8783e8b945cbf0878f22ae508b316a20417c50b0624c4a4a31194345b8dd15567c3593d12e52d4f)
(k 8 26 0x9ca12626690927a5ecaa93924a5aca386697e25ca58c914734e8c88486e434434434991192f5170cf91e28cac96e0966382fca193f2e60dc4bb162bc9492d21e5c83a4c19471a2969392625c4528df1834649288c98e212494639432ba2955921a4fc578b721e4f4a589753c18e8c8a113d43c5b89310925c548ad0812949c87495e2ae988464c91422644795b2e62124a89721e33d0d1595742fcac884850a7e4b4cd0992bc4b8c192615e5e8578f2212568a914a21e74a521422944b95d25a5d51708c94237c5788797e45c4b9729d8dd))))
(br 79
(br 158
(k 1 1 0x145)
(br 223
(k 8 27 0x5788783d8af2124a94b24a4ac8c8a5ace4c4a282e5596dc1422c90910f584a58b5a6e4c4a299aa385bb3e12a3384dc87ad64c45c8b32ce3358716b24c26e5b8cd60c1cc338b52fe4b4a793729609b61d8333c10f4a49b92b564599392fe53c5a92d21a59c669190ce2546b06728c2b24b54d25c6cc12a3382569690d01d4b2724c58b2ce51c514b08a512a5b4869392bc2bcbaa3228c6ea2e10d1314648a92b2f62d69285ac5f1ec878cd0bdb1616c7351cb980730e24ccf98318713629619cad8e66783983f45c4b97e37c5c4c797f29e29a3245a85324a0cc60ad659c8c8af12e43d27)
(k 8 26 0x4949ba623345188516a294478dd0bf58422a9b9b32c262c8c96719e2f4ba8af29e33857a1e2a449487ab226e2ccb194f2ce6bcc598111e2dc669510fa52c879592c284819d371322dc6694b18223cd987b14655d2d05fa2aa289ba5637d470a114b564b18a31592624a89b8ac8e65f8989a21594248f047a6e52c4c88508d25ccd1ba8b9270670950a124a6683397e4ac325312fe55c2bd73232a395b12e0854c484a2e25a518ac93767c4b54524e37529)))
(k 8 22 0x868cd21e2dc524285192ea5844b5a52ba37d3b1274e4989371271a24c55928a099262a3898a6e12c3d92715e334a289b90d2dc638934542dc9890f4ac21e2853b3a26ec6f9311924dcc289d8af2fc1754ec954341ed27095137334cf10919a8a8a394623212aa78af1224c4b692722a28c6493760c6e8669151464282b4bf51529149064a92a593d2521643496d23222a9885085095e4c41d8a90aa28d611712d4284a519d2326c42899a19a1c4868652da4e48513119a488a29a237517)))))))))
(br 132
(br 116
(k 8 30 0x14249ca796a50c9e8692421825893125e1ec4d4508711264841bc5091e254294b52622625e8509624dd191191192851d0a58f217b0e68c94223c609430ba4084b88c9425d45c9491194dc4dd2126a142b494d1692d42d53f121305410a112e4dc2851918226e5ea5a2e2604488992de2dc9d9472b2544a489eaa62f45688f28223a4287525a25459c9b94728223d192ca14a464b51654fc2dc9bac212e1949f98e11931c8e8a0a6e5349f83f56c2e4c143c45545)
(br 151
(br 110
(k 1 0 0x0)
(br 140
(k 8 26 0x2b628426c4899e33425cb917a2c219e16cb503a96a5985992614256d9b1610972d4a39635cc2d45e8aa2b62d44990a15b2d55f11719e244af87d0ea4f8598f647845c9390d56c909610be5044b9472540eeca8339ae24d3f13f1361365096e0fa254c7028ccf0b257ccaac218e5e8b73221c4c088521a2c4b6a2a0b696554c5f886a9656d1527a28e67824972092639490cd175454ad8e22b651ca79632ca4541492d2cc255211214fc48842a829a88e851a2a33c2c93f166284a50b3abe45c5e93b2922c22849719e294d285f98112e59850a3a11e2cc7b0a121a2d46686917a5b85aa7a64428c4297d17a362479622c2488519652be4ec398b72b64fc678a51724749eaa2b4823c48a6a0e4b1867966042b689717e2544699117a1c44d4b1048a1a6053d0d226a6397d24232ab08baa9226aa0886850a828a82cd3d294ad)
(k 8 28 0x2c659c6ba2a2652d276654a68ad16e51452d172a2594a39ad115336564c095109aa9e5fada1295b59117a17e59c968972c651c3e97d18e9085a84b4b52d25cc9f94d5845f9c50fa31c5c96526a166a29475242e450cb549c57c11e5a8b316e214ba92d5244852928aa085c95f2ce54c5b8d727e5cc568c72c69e83041f53b2964a4cf96d31658d1724231c9a96524e648af92d2428e8398324731360b724e4ec8b8bd0aacd96a2c2a396552c455451276a4515631274f445c910c12ea6544894711e2b4d48754a42cc234c12e46051d16135d0d)))
(br 161
(k 7 30 0x1412aaa396127e284a32fc62cb52de4f4b990d2ce43c5788311e52c649451ae31c9b8ad11523a4a4a290d26e5b8b305f88a91a2c45b95a51447859a6e29643c692be1442b4a513e4c45a445450a6e57c5289117a4ac478b72c243c2fd3d24260816219c528b71ec2dd152b443c2713e144988f227a4c4304a12c2648ad93747424e5646b89543d6508a9ae2ccb505149595f52c731ae58ca345c16e9593d262968e7)
(k 8 29 0x142a3851cbf07b5343054119a679350c154c4a4a69922a63253b0b490a454388652aa2c4528a6aa64d4468304bf2ca235472be254991412dc6e81d45b883116678c917a294b28b113e264b512b4b4738939532523345f90d22a1dcb089919239caf93125a4984a44ad15584a794927a23c4c89327639c638950fa35cb390d2d6ba8b32320af434a489526215e11a25c589829b83e8a14b45845696e15a3044b10d49c535630b135c9584f4488a52ea2845690d2a65ac58982bf86092b12a1829899212a5643b8c123c2dc1dc678e62945c8bf2d46e8e72328b91d09f16e4f412d1725a27a12730464a1a5645b4bf085282564a5975127284ad1492941ec948a524e3c8948e217eb08b905895aaa8434791d445cb519a4b54d13b25473a1e0a2a622e4b29532ea4acb693d2961ec9496b33e35c5a89696e8b94f073434aa856a4e15a4991d0a1182a08dd23239ca3))))
(br 135
(br 115
(k 1 0 0x0)
(br 139
(k 7 20 0x182544489652b55911549c5089493215a5b8b69a24f49d858493a6a5945a8b30c14544a899252276488939ae16625c4794317249d6d43452c564b10d64f44a94a1324a4cd12719a8c835c578b51722dc689871169c91514a5451d13b19a35c8ea5a1662c4254a523a49cdf)
(br 91
(k 8 21 0x7b27e294a695315353c1f426c970792843893f159535250af15314aa7a320d153d4711514215e1a4a087126e949d22b20f2a786baa62343d9352c25688c894a963a53b066a6e1ec9d9434f40f28a94312d25c6494d2762b24ece923c4548c8a7a8e18c4ec8f2c41aea993b4343349e96d33a2345494f14a244459412a24645690d2864e47498e1a224a2b67492e35c1b5150489d2494648d75a437ca50d10f2a889d86899a3d84fc54d15276504c7937286748a528450c9f8a52764644fd2519237c7496227e50d0d4741d2142a798913e948b127a27a9b88f2864acc1)
(br 73
(k 8 26 0x2c51d0d737c9398715e25c2549e8df2d615e5447b4e42b44f52525a4a54d13922ca184d95b05f25c2b4af3a463c65d3b09722c9693729a49c6f9432fc4b45789292d2b64a55316650c8c99a31e26e2bc529591222c4328bf21a6645c8aa25c938a125a22c708d745459c9b8bd91d26e4acada4e2c43d93518e434428e12da35c1ae5b458a9a4dd2508eaa64356b11d50c4755915357c5b48f276324790b693d19a56ca08e13025649d8bf25aa9a7e0df0e15355308e50c4ac7b1375acad92d17217c598971162bc9f)
(br 107
(k 1 0 0x0)
(br 112
(k 3 3 0x2be0c150cbf)
(br 79
(k 7 19 0x51c2bc532324343b87104d9324dd2712523c51c3354d29e25c578f228e9688b05089b17e9388f30425a2bccd584304a506b24e4f41022996b2fcb90470f61324b91514a8e80cc971361cc5984729e1dd5f09c99a26e8e95915e584968a51825045ca8617249cdf)
(k 8 33 0x37a6e1023045494b14212e13a4e03cb083793d2e4228136bd8de3b81388f2c42a6b3abe0922c43f05aa2a4948c92d26e4fd4709b1932be3ba9e28e49ca684592e15e5c87525a3045705491eb289691d4ec2b45898e23aa08a68c12765e88e9672ca1cc16c528951822c4ac96529e4ac9e93523a2fcad88f0e293874a8e434b584c89d8c7ab66ecb387716ca39150b91c5390b950c16d250294e963c5c88b2ce5844a874b4a4344189717e1c44688a0bf49ca992b24a4a4b5a9a2a26f8b30972726488e84a86f9725888d0b129a50c9293f16622ca50e94b437cc916922a22c9693f15c3b8c112759c5f88e0ee1acb394361c4ec528c9286494a991d31c7b0264af0a51e4b792d18e4dcad8564a525c2953f1720ae5a85297a504e907b4e4598c911a2c4cd))))))))
(br 134
(br 151
(k 8 23 0x2764d97e4748caaa2ea9a89dac65cc2768c9161366484d90a19225c8a9222529f8245390a31662145e87908126c284cf0cf4d449c478b71168a84753b4fd19127232474679452763245697e12e638cc9871155a5296042e41949a8b52ba172ba89d936272488bd29e8c893a9a454b117329ab08938ba83c926644b18bd0de27e5891711523a5b8489668c9ae05cab68c88c93b5d41e4b097e3254b0b3a4a4d40e6648a12ca494325491552e447a4e1728a85997a11a56894ac2214c10ada32454b184551919e6b83397e3048e93f4844a44fc598cf18229a908b3a929284b860a4a938c092755426c428e2182a78928971424fc1ccb328c1d4b904b9326b85857524e4849f9871165686b854ac2534b4a8a708dd)
(br 91
(k 5 19 0x4882da322b49b8a129a5cc3754b2aa2968a8a30be53c5a86e9152322bc9f8912ae6b88ba524944d921)
(k 8 35 0x2863043595b26a708772ce25c578b317255c9f29e51424a55cc18928ee2349b8b92fccf09724c29aa39621266b86795a2549e860a422d48a88f2321ec8e96b2724ec4dc58c324a9aaa4844887b2329c98530652c2b48c969296579311192aaa39151ba26ecc89a8ad6f426c554bf27a28c568b903e9361b45e8ad10a1eccf0914dc4848f1ba6081929c8dd27cb388311e13e4a859d3923a35c5c99e2aa568554bf2962c43109f2bc15aa6b4e1ba4e57f1394f58709f10a2444a88d14532447833cc14dc518dd23220c5a91d1263c828c9f2d635c479212961264d98515a5cc8a8b4a6e2964e53b0305952424d99e19e8ea4a1722bc8e8ad126a1a4e05697e4f5370ea4d4b59612fa49cab87b046937304589811922f54b12a2141f4b09325b426464a762a655c2a87510a1ecb289527648919025d272e4989460ad1929c8a3474464b51190b533c3c9ae37517)))
(k 8 38 0x1727096b28e61c5a49f0ad54c3685f99e1c24d828cc3a5e24c6794a2d225d2d1251e4a884bac62bc3d852a4e61466859a764746e9432564dca6895a6251473837d2d2a21be9a92f2861be1b5290a4a962bc7b046ab6388529321be428a304a9668c859a3a166614ad92912a28c978e716a1dca687b2b4375392d233c4b8792628b8c72420932fc8b8a1050a2e579690f62c68c8464df5046394b12e2d4c387927e374968cf1ce163464a19252c245c6394b12e2d4c387927e4b52f45425e569251ce4eca18e922c0af4b4489591d2494a1094a2a8c9410aa4746488b0f24fc5a89718e484b70ba8dd25a8a88c8b145cac96727a3245b8e919a474978cf1664fc4587912e2d49091e1ba39cc1)))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 105) (hq (106, 0) (by decide)))) (blueAt hb) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 101) (hq (102, 0) (by decide)))) (fact_or (blueAt hb) (blueAt (p := 105) (hq (106, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 93) (hq (94, 0) (by decide)))) (redAt (p := 137) (hq (138, 0) (by decide)))) (fact_or (fact_or (blueAt hb) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 93) (hq (94, 0) (by decide)))) (redAt (p := 133) (hq (134, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 93) (hq (94, 0) (by decide)))) (redAt (p := 141) (hq (142, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2.2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 118) (hq (119, 0) (by decide)))) (redAt (p := 93) (hq (94, 0) (by decide)))) (redAt (p := 153) (hq (154, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 105) (hq (106, 1) (by decide)))) (blueAt (p := 101) (hq (102, 1) (by decide)))) (blueAt (p := 137) (hq (138, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 141) (hq (142, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1.result
