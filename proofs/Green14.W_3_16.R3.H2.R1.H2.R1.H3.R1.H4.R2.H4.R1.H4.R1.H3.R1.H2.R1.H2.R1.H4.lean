import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H2.R1.H4`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 5 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4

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
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 174)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 48)) (Nat.shiftLeft 1 30))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 183)) (Nat.shiftLeft 1 57)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 174))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 183)) (Nat.shiftLeft 1 66)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 57))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 183)) (Nat.shiftLeft 1 30)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 66))) ∧
    ClosedState 109 238 ((Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 108) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 183)) (Nat.shiftLeft 1 39)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 147)) (Nat.shiftLeft 1 84)) (Nat.shiftLeft 1 156)) (Nat.shiftLeft 1 165)) (Nat.shiftLeft 1 75)) (Nat.shiftLeft 1 174)) (Nat.shiftLeft 1 57)) (Nat.shiftLeft 1 66)) (Nat.shiftLeft 1 30))) :=
⟨(br 153
(br 87
(br 115
(k 1 0 0x0)
(br 109
(k 5 12 0x22e1128290d1322b48c88d0c748c5e8929722cc234c3)
(br 133
(k 7 23 0x8688399e494ac95f1061666193b08d44c8e8688c944433c7b1563542565289b2262862be285452ae6785f0ab1ec11c8c9662ae829170a124a474d529a4ec33c5fd8f41c4ec83a5e0d526d4f08c94a1065994d2c253c8b8238ee618564812826289588f0f641cb732c19e838d123a9184484c8cb24650c5057323a23a9b99e3144682d49b2f4464a508b09b2ac8f044956a784c9626b828a65a3241ce9)
(br 113
(k 4 9 0xc516a2225b91326a4dc508dd0a10bd4f505)
(br 101
(k 8 27 0xf61ac928e929e2649585291e11e275311165b9af0760f6388388871421168291733c2ac4a4559554348c93635c57ca694f15629c5285093611c6b8de0de4148914317f4342751f14a494b313b1562864d426d1133c4ec8722e19e648b304730c529591ae4185b931112089474c924a5545998a156464988b314a31435555037a325546a9612b24ec4c986898b086aa625a4cb95b23227a4655720a5342c25b94a14ab5838913224565430b74bc5548ca4a0e2598988b33157311d1565ac355134dc4342951141c41c20c3d8c31c4bf)
(k 8 29 0x3448399e4dc8f94f14e4d46e8b908e2f45f833d1125e568991623549d91711a1072764c48b97e20e0f626c9da2218ccf0ab2644a55526e3751311920e9188398a25620cad84199e374559d2166132679ae22623a23a8991112f2846499e48c48cbf1111326b8888c926a4f85f8dd21a27c649234ec44cd516245c7102ce88a3250c8693729a4748b9295149789914e47cac94f1724ac468dd2763550505f11e3146e9232dc0b317e3d865444a495b24a1dc2389f14e2541a24a88723a1ec4c49d05993a2551313e434711252642c4ab0d14bc29ce918a2dcc3))))))
(br 78
(br 162
(br 115
(k 1 0 0x0)
(br 204
(k 8 34 0x57ca52263543d8cf2924f4988859d2224cb12a434288ad18a2e4588d106899e1725b90b25e47c8692518a598710b12841968592f0cf44c8f8a0a0e6b88591a2525f8598b90de2d45f8d722e57c9d88111d44c658c51423547d08e90e6485f8d111d35d231131ae718db0658b7051ccf2ce8892923e2f48e96621cc28a9a62196a088f9a28c95f29a5c49786daaa0bf2dd231564f4344990bf3244445f93d414444e302f1232fc719aa6186d84ec898b12fd1114a48c7187191919e8287b0bf47c44c9887b23e224858db32c1e4e915a17e48c8f91321643498a0e0b72fc14c7923e234508db23c232889071125346a9a12aa5c4589131194c4868db11a2854f12b2621dc629472262626185923a42c23c7b17248c448479661aa508d70d72c4718db2d442c5e90516236d370cb19e1965094d0cf204338b115a2cc32c7b1d25586788f1d22344495526e2b4928a121a6893625e3a4dd)
(br 213
(br 133
(k 5 16 0x8991d11311932c838bd11e21d110cb504978a08cb2949d88e9ae5c432ce90a51d2588dd)
(br 109
(k 2 2 0x8f937)
(br 90
(k 7 35 0x12f22e2321ecaf97d2762f43793524a2dc4791319288865ae22ac538a523e21c45cc51555041968e94222656897a0e1865c8b11a22227485c89b2269588e9ae3744452301f51109f17e618d74643188393623c5696d18a59858941142374e3)
(k 8 25 0x88827c5e8a715661a324ec44505111294568829723144c45c88d18a1bc9da0e2221868c9a2232aa86599220e9585595f3a46b88c8c8a224746aa2623a1d45088d1325345888727645c898b92aa4150d0e33743a438d5f28632cb6a6e14330c958ab23a21a5b8e322e5b49492326a344468c51ae3747489ba4a2463149d96d41c5551302ac644b72865acbf0ab5ccaf99b372505110d122692861a0a4f4474a10cf35c918898cb1ae415070b72b44c4e91728c8b62560c34450d262344718d726e37474888a4a26a918c515544c08b4446399623cbf85993e29c628d71722f4b589a8bd50c5b9611130e42628895a15674856a464f450a3223235c5c91341d69))))
(br 222
(k 8 25 0x445051110bf4c49b14a4a4748e31ae554928a18b518e47c839611424348ba261369b8659921d26e89b91f262918b6a6a23e3a48693547441c868c91ba554c502ee51ca09865a8a50a51ed1117d41c918868cb1728289293e28430cbd0bd23c32cc91412225b85f4929963146b8a12ac95811665973444838459662ac208a11072f4a196724a4ac64ac22b44445e9410e24c4e94644dc5c9b6232474928618cb0cf3a5111ae5c44450d2922c45c50511a14a649230a23142dc8e92520e3246a9423750b)
(k 7 32 0x891964f4ac9492d6584568cf26231430cbf2aa324528d125e222718ab10d4749b92910d1b6958dd1d217e9289a95f48c5049185ca0a8386e9ae13650c9a8c31ba555130b123a434435111d22946ea1605989f0c624c6386f0ce2f4be8a710e44cc320e29432c8f16e88883a8218e27c478bd18a35c5ba1620a508528c53244446595616622cb396b28e4945e93114a2e45088f20eb08628c71962ace91132b519)))))
(br 27
(br 115
(k 1 0 0x0)
(br 109
(k 3 6 0x29c4c46187b26c348b9)
(br 210
(k 8 26 0x6b8b926a45c959911c641c9e892ab21f44eca112521668892ada294415411d22be4d4599431d22b468a224645848c90b1194444693721a2e46ea262d22b45c894a1e344838a11ae38c9b8c52aa374444e92460f632c30d730fa26c5c91311235c478ad1d28c848c9b18a92a6223213665888a1a3a4ad88c8e221a469730cb5344650b0e94ac40826d413144143897206a5084c9ae20aac8a690d4942854710538c43d130cb21635474a6e1ae22241497a1a3a4508e32c454ca0a6a24a2248591f10b44c464a525e2e46b8e953d1d)
(br 135
(br 113
(k 1 0 0x0)
(br 216
(k 7 22 0x1d21ae989072c2284648dd11a29a33cc89651324bc409892c22c4b8a1a23a434c51295243a54127a50c4953513b20e4ac6ea0a26a434d10b71a23a4468a528654c838ad4444746893106f18614a989072e288898ac20723a5410469ae29898a7a23a4385b8d71923e8a12561362f45997244d19)
(k 8 31 0x658d7286554a493d081494ac8989a248c54d1f13165435c4c4c3192b6835cbf1a417d4f1aa23e9d86b8fa1ae9588fa0a15a4390712944c748dd0e91922c4448ab1ba528478a49862a68e94d1ae1ae978619aa2b45b89898a1ae3e892ab21ae8392b10b1569d88708eb225544c5193a44a5131ba20e37505124464988989a22dc568d72862849e867a5e47c6a94d13156c91898a0e1ae9588ca262169d85690e1a232c639d24146e8c55d435c35ccb14e2b44389b2c2324559051422c489a1a20a262618b3226344b90659261ec5e8cf16227c474629591ba1d2a7850a0e5b8ab2562cc4348ea2621a4392311d141286494af82e9a29894d246264439131253545c8a52b26186593b1868585889923a23c839ae1562f46491720a35c8585ba9a4bc838d50d110231ce91310714751106894a14a5c8d732c2fc6295529235c4c91321a564464c5a4a5ac5654310e4f49794d0c548c648a520a354c35d5bd)))
(br 180
(br 204
(k 7 21 0x6593114347c9a88d10d42c628d11422166e92326e23a718509ae222568d51d2246445251051722fd070ab2223546ea2617315342c378bf44426c711022b4449251256a454ca3ada14a6b85b8fa1ae9a8bd13558444cb920a28519)
(br 216
(k 7 24 0x434828a1a3e4bc9b95f246234718d118a42c38cdd10b35c444ad1aa3a442c918bf4942e4828c917e838839371c623c3d89922e314858cb18637513022d112fa4dccb11a2221c4c8aae2224788ea4a26c624a50a5344a192f0bf53c6b9071313a4444bd11d414444ad2c228519)
(k 8 35 0x2b465a622dc0e25b95325251c5c94d1328e8d511d49495961102222af8b12aa262a08469a24dc64888a464d4ac8c511d11d4350b2762327485ca0e23a7185689911a1025593b14e2e43555544c38c749ba0e248c688c31ba204d705b8cb4746b8b31623245c9422e219e5092326224a6a8839922c248d0b0ad344748689ba252a08a08dd41466c8392f22e5345b9472da53cb590b0d250c6a99527656448c5fabe1a2a08c91c61f4528e920a888688e31d2494b10678b70d20bd464a795f0d25fa2221ca695525e5049b897a0a172568d50b941c3e8619921a2528e908ea1641cd70e93744d4a1105222474e309b16e294859610fa1d44c8d50424dc415410e2554648c51a2284cb0ac4dca08e911d4446a88320e1365f87d0d72945091717222e898c91ba1568288c91d22645c5c90530c4645350d22e5046490720a658ac8a5226284e355dbd)))
(br 45
(br 204
(k 7 23 0x688c325642c6588d20e23ea092324a284748898a512a3142554115a26c448748e218a408d10c320c474c90c3125474bf11d2462ac409ae07b2cc7d0c92845ca3210d4750510d20e15685923142415370e9374414528dd1424c4e3)
(br 222
(k 7 20 0x8f91714f57c9b92314a3a442d052ee20a5c82dd5f28247c7488d18a4d51d0cb18642c8e9051d22e46b9175643549b9432162e4658c344c3a4dd04797e17e5b8810d23146b864ac241cd494314a14e688a10c30e24dc6b8d12c26a5250d71f4474b915a3a519)
(k 8 31 0x418658ab4744749b1d24ec918dd1c62f4628658b32fc4643549b10650c9a88d18a38c6ea2617e32cb911119642c8692528e4f4a19132b2264af90525e4ec719551aa48cc310b1562fc6e92335c0cb4453125635c3794d13141c978e30fa53c6a9371373a4465250c316244caaa1a262ca88313148c4353b09d96e3549b8ad11e1f46b9072fc48c6b9422322349a92b21653c839921868288c97217132c9885b8cb44411e88a4a2826b888a5e38c4955f11148c32cd51323a51d12320a57ca08d125e38c32d711623a448cd7564434749bad882cd0d1aa47c838dd27642c748d113116633c528b715a658658e344c4148c8cb2e441c26cb319650c588b913e4ecbf0cb21a29a5b93d25e17e558992763549292318a38c528b92b22466890b11944cc30dd20e48c658a135dab)))
(k 8 27 0x1130e94751911150c4c55532a1a43454f1aa564648a50c94ec7187d0ad0fa6b81c49b2be2b46b8d5196554bf11d2325085e8a12e44ec8e8991711c4588812228288e9071ae464ca87d14a4c5231411194c44c4c510249486852a0e3a4568919ae18632d131311ae388988411d249489881584434b11313443146593115a45c6b9252265086a892a2641c648ad0fa0ea65955119434bf11320a30c50972d882cd311364ec3551d1925249e95514238c8288f15a1665c8c51054ac7488287d196868d70d72762e5070ab16635c658c342c18623c5c91d0de2b51944dab067a2238c958618d214a8e8e920e4342cc7d1072326b8a10e30cb4148f82f94e2b45095b0cf35c5588f26c35d6d1a91424c447a262224c4aa8d51c6344588a153c222618cf09b32c6a868a462b46b889a0e5f844d1d20a5cb321d26e85c8e919626c648d51424148388ea260e2246b88811a2324829411422c59914338d37)))))))
(br 12
(br 210
(k 8 31 0x2dc9b2322048b8c7282226528bd18a3445885291d3a45c85b8cf1bc4448d09b1568686884da622e52b0cb08d44c4d9420b718a659923744f48e8b9414494898dd14a718888ab2a61446289f26a2c45b8bd28247c6490720a45c6e91923a2e4bf0c51ba47523034a624bc209351a21743a8511062844c9051621f417d1d1962f4414b918a598678a52864ac8988e9663749190718a50468a1615b27653c479366d84f8bf08c9966794d2be4d4318bd2b22942228c8f656c26d250bf13655865a5e48c50c99119324264c50711bc4448d0ad97e48c3247b166252ac8a51c65b83452523a464a791316e314a0a160694944a91d26a234858a51c64bcd530c286615190cf4949e8e326221e8991f13e2c48688d20e2f43788e90d26433c928994dc49462a463745f85895a6b8e7)
(br 135
(br 109
(k 2 2 0x30c414b9)
(br 201
(k 7 20 0x4ca166b8e92622fc35d2b20a3745c8838b344c23c89a1a2263a4828d519224c7b0ab48c7385b92f13b444858d530c30c8c9311724f4298a119233c6a85b91947485824c419862e8a78ee35c30c9d8d72ac4c46488131426c6aa26658e3)
(br 222
(k 8 26 0x8c9131663248291123a39c3545b8ab17229c4a94d1ae4bc4d9861862e4899262269d862a462223a55f0c316e50c888931d241c3d8c55ac4ec86828a6244c8e8a715a2e411c5b94a4dc4c8889561ae508c913531444cd532c7186b9612d650c979111aa2dc6293b1d23750b0cf1662dc838bd0d13a4509171aa44464898a46166828a188c96e4bc558d530c7385b96129e5b4ac8531ae50c5c82390626c8288ca224f42c28ca6a1329b84d8812ac45ca10b732450cd518a658e311924a5f4a98bd1564dc9587b1aa3a45b86b936314a69232763750b5d444c598b913641423911192136659231ce226136658d530c0f6618a527648c5692b0a52e4748dd2dc4c46891d31439c5591923a4145e865a223545b93b1d23750b08c9864ec8988e9ae24632c3e89b0de44d3117241431ce90b92daa485995a1624a8e238c67)
(k 7 23 0x2dc5c95b15620a44c5c96635c918e70b72860f6888d512a4bc6b98620e1aa89a560b91c4324b7136414558c511d284898619aa35ccb12925626c9a88d1ba498494d718653c9593b1d23750b0bf172434928b320a4a49791d2d64ac5588ea264d44948e98a39c26c4790735c2dc74a7623a4d453d1921a4dca494320a4f46295514244c44cd515935c5c99626a918658b12e25045b9112763a46ea16248e3))))
(br 115
(k 1 0 0x0)
(br 90
(br 92
(k 2 2 0x8e905)
(br 67
(k 5 17 0x838a11365848888f89b4c4cb11935c4c50d07729c32cd11621bc354ad0c348c748db)
(br 219
(k 7 25 0x32cc29ae41435d1d11a38c6d86b9861ba1ae8c93e13e35d3511d1ae47861a862c2374aa8ab44c32c8e92511d4446b90715a5f86191d1ba2466b8e956423c6893b0f63544c8db1ba3a4630c3136294748dd232584b70d12c21f46494123a6286194f11f474959131ba3a5950c31964946a88f0f6534588c51924dca09552762b46892b1ba186598d72462be7184da0e36d31)
(br 201
(k 7 31 0x32c6a97e2cc3551d162324858770c31bc4f88f1322325b937155155226678c91322c50d25e1aa264ab24629c16e8c9412945048e8a1314354ad0cf3446e85f89b41c748648c311a294e31251965048c88d2862fc5e8ad20e6b886949232828db)
(k 8 28 0x1950c51292dca18db4c48e86f19542c5387711223c30c8c8d11aa2168e91308e50c445051923146d8fa1869a898865a3a6b8478d516e474718db1d23186a9112342cc618d5216624839051314ec8988911e29c6b8db17a4d86a94123ab688990b22e4144c8d516238c9d8e927a374a509893630c4dd1314a3a46b8dd25eac853ccb2b24ac8593b1a22b4919370de47c718dd1d241c4c4b311e2aa294ac8dd13638d130ab1963b84487494a538db0712324ac918b30a61748b95911a24c30cd521a41c478ad18a2f45884d89d9965b97e2b25c4a08db14ab68da8b30ca4c4468a71c6284348c54744dc564cb11e4745f8ad35dbd12910b5646491f22e5c41a51911327688886b2a1a2529411c615a186888411a2224508512b223c8392528611a6a8b11ae38c628c94c4748719594141f4494bf0c30b2869131624c49d88d18a35c71a3a1592843553115a264588c914a524689072c23a4a0ada36dab)))))
(br 180
(br 201
(k 7 19 0x15620a9d8b318a2b4588c91a248c7182391f10546438cc91a22343792330c2ac5289b5b442d370832e4474928b92842222848b86f2b2234cf1aa38d130b318632c224469563144c49d96e0fa478ad1132e4bf0ab20e4dc918ad17e4c4d710b1d22b4dd)
(br 110
(k 2 3 0x4a4748ad)
(br 213
(k 7 22 0x23232d1d1d238c64955162504ac9611a220e8285ca6236c1232fc62a3a57ca08a1a0a564464314cb4c4294c90c538c38cd50cb5541bcb930c29e619311565f49a90b14a38c929361864345f9ae17235c688b14dc4d47188d1a242c74a7610b4748b9411aa38c6d8c91725088591922229c9d91711930c438c526a47c478b914a26513)
(k 8 24 0x21a464438c51a22325585594a2e448c830e3234aa883ab211d2225fa6221a648af84c51123a495192b25549193b1562645e9411051ec294c910538c38cd530c534928bf28641c4d8b94dc53c46525172508888510f65541ed0b18a1aa6188d0d64ec445071322945ca2618619e558bf246264a09ae074a3a2b43896118a34467a324146d8e317126226cb08d128641d3717226248cac97e18a6482f86b1262045283145d14a418688f617e918950c52345652f0c5264494b09311942fc6f095324718719aa618918bf2764dc1495f21646414462a62194568b91f44945c9422224ec5cada10e3544445f9864ec8395511a232ad8b914a2544ca2624620e8c8c317e2f45894135dbd))))
(k 8 21 0x858a1192474558e9065494495550c943441c8897e19230c6b8bf286a786aa262e44741965599e2f45f85f8fa1966485288330c32c5596e22e474649421425ca322824748c943222564719074140e323464a22474858e920e196868a10c54dc216919ae216aa841cbf192b684d8c317e2aca1a9e1aa898b9083b524c4b08bd1d220ebe8ad07d444475250bd17c4c4b70b71c42dc3e8c32fc2dc6494213635d2b12b2e5190c31111f44d8b914a56471907415bd0b71c63a4dd))))))
(br 222
(br 133
(k 6 23 0x2ac2cd1119227c528bd14f26e50c92a2614aaa95910f20a4c85ea9241c465410ab31424a8786ba326882ac8713617c4694210f21a4c9621ae32c8f1ce16613623a878c332c529072dc564d51ba24a33ce9)
(k 8 30 0x32c55a1e618bd14a44c86a222846e92319245c978e70a51ba4ad050a5226468529c61c62cc4449b1ce47826ca0abe2348b96112543ca68871922849b95527a4bc9592311338c2850514a6a8ac89d913444828e31ba9a85992317244d0715f3a44c44c4cb2b6434a689911a4bc528d717238c74a3a15619626c408710794351d0cf6a430d6d13e2844c4d10a135c4686599229e3e8679111a2234378a729e2ac8b8891925288e97a2e44450711148c32c8f11d4144946b8c94ac1a4ad1ce19674a3220a26a878ab1ce48c469b617e5b4b58a128656c9793b081142156889961868b8c927a5244390528223a1424149b0fa5842896d46421a9d95a24a918599b612532d5910d4ac17ce90469d2528284cb0a1464b08e91b65c89d9231192e5070e93744c46e91d38cb709b2b229a8e92517a284b08d71321866d8e711d4bc2651315a41c494e90e73443247d1312e4c5))
(br 133
(k 6 27 0x29e948b72ee14a2cd1d11a2544dd2516253444d5521e4eca082accb30a4344752535c30cc924628283886b2a282324588d5276434a11412da628d496d52430c6291320e4bc52ab2196748dd08eae2828e7)
(k 8 31 0x13111144cad8872762849e95526e4ac868889414d497861a2e1a2528c91724146e889a0e48c44c6a92f47426ce90bd1aa718e70870b926c469b60a5252879892fa36c288d516a4d4144c32aa2845650522e4bc4451d0db23aa093720e4ec6499611109b4c50d2864ac408b11422b4b08871052e49e8caab25f4aa8559b60f66488ea8238c9189792341c41ce90e91c62ac8e8c32462e4a50e31d26e96e23a50cd704999626c1c48e8cb4444792529e0be748659022824389b93118631c598c9112528a79422b4294619a216630cd711148c35c65a0e0c34a45997239c144918c3282828d18659862b43d86b08f2f4aa9071ce89a320b34747191f2462f44752f14235c4c91315a41c74861a4a1aeb08619723447385585136cc5))))))
(br 69
(br 115
(k 1 0 0x0)
(br 162
(br 213
(br 109
(k 2 2 0x9d8c3)
(br 60
(k 8 27 0x1ca2241c4151f18a1728b91d24a23c30cd52aa222898c926e1669188995618b444d70d50d733c5ba160ab444e91ba20e4446293523a35ce307493641c858d72865549b894a264d42dc7485ca0e42c898389ae2546588118a2b46893d1428c8859921862325c93b15642c4691d1c6535051ba24865832cc32f215d191a22b46a8e91562945092b2aa42c8388f17217e8985e90b1a22848f93b25e474d71072164953719211f32c344c3276234a691d2162ad051ba22226c9a94338c2b0ab20e4bc6492518a284588ad2765249892b2262e50d)
(br 90
(k 6 23 0x2cc6588591135c8693111d45c5c84da0a22225e65a9e1ae5589f0839962ac7496e4ec6e859a462168985c9132fc17e35c4f90d444528ab102264919552824bc2c8c516e1445c8d51d22c4c30a10c6314e3)
(br 36
(k 7 22 0x5282dcbf20a889411412e41c4951192344c92318a2b49b8568a511a2e5310e92c44448990534446482949434464718a5324162828ab22e4348995524638c32cb70bd1c42cc5c8b113e2b45597e23a2ac4c98a2264347191a262464529920086589b1ae48c89882966314a10b319227cc795f16e30ca69051625049192f1d2858dd)
(br 12
(k 8 25 0x19217a8c8a5444978c51d244c475372aa38ca085fa0e186464a49591c65050511318a35c748b142c30c688c514a918a18cb0872dc584a517223c5593711144c568889aa22244d250b92268388891925244c9b0b719e858839d221a44489a621a24444a93125e23456894aaa6b8588a517a504e30043a4dd0c326238c478bd15a4dc948a52564745c8d722637474888a4a20a38c9199741c16e13661a2223c5090722e27c919131563a5190479ae3750b10d20a2fc464b715a534978d51d24949586f09345c62861a261964bca107b1663a4ab246136314e31231ae44c7192b2344146592322638d070d742c3a4dd73c5b)
(k 8 22 0x1052946297121a14a7483b90d20e688689721669b88c8cb9195049b141156b08235052c4314e322611a08f464ab35c30c7188711e45c498d518a27c538b91629885e8b70de1ec9d89f1622ac6b9230b116e32cc30c3314bf0712224645894126223cb08a5324494858cf192264568d52843a4dd0e324a2f28e8e921a2e48389b1110b732c719231562349aa0a35c8986b8c315626c749612262e5190d742c2dcdd1431662325b89b1aa3a49292b0de45c62861a2622635c8d0b72263a4ab2461967183e84d15a5085992322638d070d742c3a4dd73c5b))))))
(br 204
(br 90
(k 7 26 0xd10cf13223c4d93713e6b8c9162414568828cf2dc4453115f45c628ab0cb2e42dce90d70cb1328e89b1628692322616e26c5997e142494e31b61aa1ec6b84d87132c8589918a2dc2882647121620cb312920a9185995638c588e930c434dd)
(br 60
(k 8 17 0x48d111b642c6b9551d223a8686199211f30c5c91d2164d5050d544c2245c87117a1ec30c9f09b23c5086b95611a568db1113a5190e93744142b51924a4c4948e91923744bc6a9c6262868978ad35c174868c515a354388c932c3446585fa3a2b4528e92161aa898e311915a6b8c944438c868d715a5089d8c336c2b10713157c6d8e310e4745c8a11d212b2dc8e93511a42d050db17e868afa260e9294659411724941448912a17a388d10a52842f4ad46430cc90e937449)
(br 18
(k 8 23 0x24a45c42ca122210633c3a50b20e19e508db4642850d1110fa294c90991aa1748e8b929a82841a2617a2e4888b320e35430d1326e186558d711e1ae5697e1d26e8648b71d24ac929072aa65c858d72da50c9a89b11d1c6918afa2614a234448951422aca18ad1b63a45ca322222641445d1aa474858b94143a4dd15f16e2945c90b1ae26c9a88e8e348c4d5131375b44454309514a324508ab15a36c748b9464324588a51a24745ca0a16e6e81a0a52ac4c88926220c8688d12a0442887111321a414d10ab2b4464828db2e4434748e32165886a90b1ae36ca111914a648749ba248b619e48caf8e91a24448688f23e55433c558a70ab23c8f8b923a2851911d4bc2945e8b91c682816e889562846da9e21a294c92261662ac8290d1362e46b8c520e44cbf0e937569)
(k 7 21 0x17217a2c49d97e232528749561d29a85f98a1d28584a8b91323282fc7d1623149e90d4c44346d8ab284464ad06298636c8d08c94a415370bf1372ac5092f35c14e8c8b120a5051d1612225c4688a126a898868a53243a4dd06790532c2acb727644c26c898b32765f8c911a3749186ea1616e14a6594d25e4944c8872462ac6a8e911a618528a738c6d8618cb2824dc6e8ad35c5b))))
(br 219
(br 109
(k 2 2 0x988b9)
(br 60
(k 8 22 0x1ae1ae67885a6e3a46a95517217282894a623244ac4d97e45c9d8dd0dd44c136868d526a4a4568bf0ba44c9b8c91ae6584d8ab48c414388cb11a1745c83f1561ec6a8559d22c4c30d50e25045e8b122271882882a82464929612622628686e9d20cf17a44c2f50b4644f93b13232482923444374b10b322635cd1065222204528b91561ec6a8559d22c4c30ab19630c6b9c615826d3110d2e46a9252aa4dc5f8c519247455865a2e2346b9130cf1ae85852a462324bc5b95520a2e46588c9d2354c310b3743749a8c538c49)
(br 90
(k 6 22 0x4f42dc65a321968e8c91aa314558b922e4ec32d1f16216e748a48c91562c50d12922e988dd0b348c4c5130cb19e2ccbf1190ca434648590424bc4644d9962644c4d716e504288b918a3a4589860c6314e3)
(br 36
(k 7 19 0x1d232c5f8b717a2244c858972222328c515a29220c5c9612323885f861a322dc62a6216e2fc588b914a6885e8b71562b48291a20a2cc85942132254628a53244748988ea0a4ec648528b917a264748d522621cc310748c2c46794218a3a492956186468558a538c858478cb25e2b4d716c3a4dd)
(br 12
(br 45
(k 7 16 0x832463a48b8e308341c9d90d0cb18a648919191ae988618cb44c32c5b89b2864d48397e2265c86594325e5349b9231aa41c558e3216828749ba1862ac748d714232c30c6b8a720c32c598d71d22accf0cb44c44c618ab2fc284898c51c623c6ba6223244cb9097a0a4c4a49554342dc38c658c530cc90e93740d)
(k 8 21 0x4c4444c311944cb092b2764bc7490d20e554a693711942c4646890748c3a5410c30994349d91d2822e46a907414434dd11d1866485894114271850888a0a2e4588d10b920c32d3b1194c43a5410ab48c468869ba16e6491311d2262ac5c9072465f8648bf1ae44c3d91917a24c4a8599962942fcb91563547498620a33c6b8bd0ab2dc9d93111a18a648869ba48c8985c89b1963144f97e22214a8c8c92622c49194117a3a4c319c1a4408529722643897111248c628950652b4355310e92c42c4528c51322b4d11050ab33c8594210d20a6190b234186868a5324434dd0ac294468bd38c01))
(k 8 24 0x26e15a2949e88714e2dc62a322c46a89b2461668386a94238c315170a12e44450d0c514a29e618e33241126590d20e354508bd17238d050ab44c30c9191324a3545c8ab1665846b8ad0d116e23c2cc7d1962b4898d544444d072fc3a4dd0cf24645c719372163a43a4718cb474868438a532432d1311916e3144d97e2265c83451125e4dc918d520e38c85a0a1d26e8888cb2161666490d26e48c71859a0e0e326ca10cb44c62c5887d15a26c6a93d1425f8869722763448e8e327a3545c90b4142dcdd0345b))))))
(br 222
(br 36
(k 8 23 0xab17a38c688a119631430c7d172186a188897e1422fc568e223a5b89184aa322fc9b1552328688891d252294568db2342e45089b26a33c528b117a42c5588d1c6475051292225c4508d144c1f44a8c514a648749ba18a2cc1f4b710e2fc46855a264ec918629c63246d8628b116e2fc7485f97a2e4464ab11a6188891317245c9492b21a36ccba6219e858749ba11e5549b92f1ba2b4d716c1666b90b0e92945c88ea0a2163193b0d723432c858e92dc918bf26238c6d85f88c9963145b8d51d238cc313114234442cd523e4d51310716e23c2b9230c32cc9b8619ae38c448db26c434dd2d4494719411b66245f8cf15f44457c85a465b4345351073a4444aaa1a0fa4443890b27a4d4558b1132534868bd23a235050e90b50a71f4658e912a50486a22284414d1161282988db46430cc90e937479)
(br 51
(k 8 27 0x2dc464ab13e33c5c90723e57c9793b226554b88b12822265f865a2e4342c4528b9414465311071a29188c84d24a194868c52e28e85299214e2cc568d717a1565b8db11a38c42d1309b15627cbf0a548c2645e941162294658e930c294c90643a4dd08d12f29e33c4095623241865a764c450820d4f26c284d70835fc42d370a1156478888ab28241491abe1ae36d1f22619644c3d89f26a172618c52fc264529921d26e8628b90cb30c2ad230e20fa50837936172aa86d95a2dc4748d21a1961ec4f8c526a30cbf05e9863545288d2161747191d41432c8ca2610e294c90e93741900420e8c92520a2c47482cc498ad464a19131d24d51111d19e508629c636c3544d4cf16e3a4918dd42c33c898b3344b5)
(br 21
(br 90
(k 6 21 0x9933c3d8d515a24c538b70d74ac749311ba2e44d84d8b91ae24c5b93732c2cd230dd44c24c5997e1320e21ed1116e1445c8d51d22c4c313518a718db)
(k 8 22 0x294508559ae41c4d9551624ec5c9132820cf4648b97e222868468b117a2e50516b2162949da461d24648288d0ca434629714741c66199216635c749071c62848b8379961965686aa2636c5885596e23a30c535172265f88990d1b65c86d93b14a32c8590d23a26505071986648321d26e8558bf12a2825c93d15a1729b8899361628685f8b921636c290bf35c35c870e90bd4447d07d15a50850898a464dc6a91a16e2646d88f1c62846a8cb1728289487d11a43482aaa21a1c64c48c8d530cc90b71052645c87d2462fc4a84184d3445c4558a52f42dca190b1d25882cc7d23a508508bf18a1946b95a10d20a618e325642c8d07d07b1c647cc3324190e93740110b17e44442c52a462224d8e911d43430cc91072462948890b21a4a48ea0a2be4dc85a2614a3a45689b26e434328811721c4628a10d7172688a0a6236d190e937479))
(k 8 23 0x1562949b9231663446589b0ab2b4588a12761429885097243430c719190fa294c90a52162ac599371b638c6791d41432d1305b92632c4d91326e2ac568d517241c30c6aa465f88890b11d5048f95f22e554868558889d22844690d08d41d190cb44c978354c30a144c838d721a5549b97e1c64645299228632cb592f20e2e4858a529a1748ea0a0c848d111b642c504d71d25544750d0c332441c38d1722242c8692923a8288885f9aa89892911196434478ab15a36c294569d28c8f21d26e8a095f21a4c4cb96d252414528d726a26a718889d216e8e8db10d1b6474c50b31ae504748dd42c1d26196d18a5c8658659ae30c53d290ca24692892a3a186898b91562b46d8e9464b5))))
(br 145
(k 4 8 0x17e2cc6a90b26e38ca0907)
(br 110
(k 1 1 0xe9)
(br 90
(k 8 28 0x7b112192598d527a524568c51725542885b9a25c4508b126e2ac858e91c65046d888844a166b8868d71a232ccf0869865549b8c92c236ca0a621860cf464cb2562ac628e92aa36c7186591328247c979660e28697929a22250c978a51c6828618873242328ea6e0c32cd0b04ca2223c508ad35c2b13b17244c32caa9ae838658871924bc5692518a434a690b1d24c4289370be29e598929c636c42cd709b1b6448598892fc3446b90d22e2c4cf11123238c828b941c67)
(k 8 23 0x354494bf0cf2ac888c317a1425889baaa1ae5686d9721d2284a5111324324a68db25e868618c918a4dc678ad1aa504858e32342fc8ca0e1a22642fcb12e25046a8db21641c71a0a23e2222b468a323146d8e31d228435d251114342fd130b94dc6485b888a4a284a092f1aa3a51d11116e434a19072823a4b68c51424946d9374c42948e8c5142232858db1d226c719550b117a4750526e4342646a8ad23446507129162505311074ec30cc90d544c30c6a90723a4dc8b9132fc2528c8c50e24dcb90ac79))))))))
(br 27
(br 109
(k 2 2 0x618b9)
(br 60
(k 7 24 0x2cc344cf1ae0d133d0b0e94ec3452310619e508dd11d1624a48f89513e1743d9231323745092f2223549d8ab414314c90b72fc2ad1307494a2cc439af1062845f88ca0a3549b8cf2263246b9962522ac5b8b919635457ce920a6185085098a26ce3)
(br 36
(br 135
(k 8 24 0x61861a325646b92b166414a7886a7616e4985f8c617e468ab0bd42c918dd11944c444259d2314474989132b2285250cb14a2cc6b89895618c469131351d28e867abe1d2629230a51ba4ed0b10d17e32c5c8ab226354c36f414a6186b96656c3d94d2b24ac32ce924641c6e86aa2620e2dc32d191d24944a5111a2222a195f10d26c35489039315310a50e2254588d118a3a46e8d20e2284558c31622cc689131ba5cb6219617e8e8a526e534958ab16617e6b8c910e44c6e89d91a48c2cc6e93b42c32c8e8d71561966a92f28656489986cc8e3)
(k 8 20 0xc3166284919050ad2fc434dd0dd3242ccc50d717e48c7d0c313e29c598ad1424d84d88714a30ccb1052264746b8dd38c2cc6191d14a2ac6e96e15635c6e8e919631427c710711ba2c4510d544c691051132fc618d7166374b9055a224a48988115a3548390511320e9d8559d20c33545ea4a13630c988d74344648e8d724a5c8dd08917a2b4e30bf0cb2dc678631562cc6b9131ba1d24688e98a48c3146b8b31aa8585589918a32c748931132546a8b914a618a19c6de8988869362948291d172276838618dd23a5b841d4335c2fca1a2621a62830c52a224dc89897a0e106688b91428c86b8dd27644c8e8d542dab0a117e27c588bd11a324a68cf15648c59913216216196679ae1662fc5b8812a632c5c8ab1aa3a4c31ba0dd1c4e36652d))
(br 12
(br 210
(k 8 20 0x1720e22fc629662244dca50be26c8385fa7648c26d0b0b944c17e869192764bc8f9432b23a4899862627185594126e32c509ae1d26e8538ab0cf2cc9d8c513620c508c917e17e3544da260752e4528cf19220c9b9132a63146b99616e4f855a461aa0de6590b1022ac8990e19e3545b88e9963a43d8a530c26c618d714a7185621a44416286a763a4558989c6276b694f2164645c85c8711862c48f86317a3a49a88d21638d1d0cb0de284558bf15a6b8829ba1864dc858ab2224646ea26ba85c86a9561ae8590710e4ec9191f13637474885a0a172126378831ae4dccb10b0ab2f5130812322e4558d51d2414c30c538d57)
(br 213
(k 6 16 0x196192414b314a17a5c8ab1ae3742ee558dd42c32c830b74ec41d230dd44c2ac598d70cf32caf89b13e2c49197e13232c5c8a50695dcac9432623547491330c4744d935186294e3)
(k 8 21 0x628e91ba2e433c5987135c2ccc90b71ae5f93b0ad13126c5293b1ae65852a4644c444ac9312c22c45c8a52823a4c307118a7182dccb22630c23d0b0f6294a6885a8241c748948ab44430c2cd1d172828494c316e3a55f10538c2328693721632447d410d541c748648bf4442cc8999b216af8e310d23253c9d8e34145b10718a38d2310b20a6e85b90d19e4bc858d50d544c918dd1ae20a83850ca52624bc3d8d522648c6e886a0e16e598a09715850f10d2b426c389c608d464659d21314a4ac93523247450a4a20e2a68e8d51c64344d8d72b211298913445c95d419e558559721bc468dd0b713629c559d216e6a85598a20c33ca10c53242ac6b97e17e2ad131311364ec8e93518a3244193722635ccb0b31622f4b089518a3542dccb172294749860fa20e6289b38dbd)))
(br 213
(k 6 14 0x14223a648829722ac6b8dd0cf1ba8586590616e9d86aa461ba8985c84da262dc5589f16248cbf0d121a32c5c8d51d22ac32cd70bf44cc310728626ce3)
(k 8 20 0x17e4dc8e8a529a216a09071173a432c838d12262fd1112923a2e4aca0a12530c5b8e957c504e30cb1ae30c858a522621a598e90bf192435110a141c44ccd90b57c7188e91914753c9d90b4145b10713138c62a4621a6e82acb71722166e8b31421562cc509ae1725f8c58c94c433c5590e1568985b8a523a4d4628c913721c898d732c132888d50992dc3d8cb14a3a4c30c526a32ce36f42dc6b8cf1423742e50524616e9d85990e3242e4bf1111ae3e859a6217e355130950b72e4284a51063144dc8719244c6b9961324945b87b17a3145c8d51960f6528af9d26189891d226374e36641943a46f1421125c95b1064ec468dd15648c474e30b30b932c55a5627c33c9da1644c44c5c8b113e2acbf0810b91aa4a88d18a2c4718bd1323a4c30bd196264568dd35db1))))))
(br 12
(k 8 40 0x1a2434264a496a144ca98516e858950b328442d590d753ca18a72561f44985e93647c3d8b115a3142cd310c53a4838749721726a843a2e09f35d3b11d48c898dd1920b72cd0508d0dd2ac6b8c52461c44d97e2762e48b9af21a2fc4750514254caf88e9aa1c4474cf11d1ec448b30a112926d310cf17c2944c51d5644154311d1aa9a8c50a532441d130a135c2044d8c920a9b99610d2645b8589a21ae4bc6893e324344c504c96665840ac22225586892a156254d50b31625c86585d27a2ac4c8d52b21ae8e91329454c6a97a22257ce930c5c4314ab1964bc6b86a986718494b9186464db)
(br 90
(k 6 20 0x19e1362dccb14a3747485098a14a5c9130b90b344cbf08d13e2545b89918a48c1c4651192046a8b914a18a55840a822c4718e930c6d89284a85597a888bf13e222988dd11925e32ccf0cb166838a11a22b4d7)
(br 60
(k 7 21 0x29e41c8c90d1ba344ac8a70ac91d2e49a9661724148b95932c2947489510647c508c91622ac929354ec2cd2313e23a718688c51ba8591304da262acbf1411aa32c5b8e914a33c4f838a3e232828b11a238cc30b91866d8678bd10b23c528a120e2b4718b9196374d7)
(br 18
(k 6 17 0x6f0529721324c4b732c33c8d1921725584d4cb4ec6e92311d38c314748dd42c38d1309b2261725586f2fc2e4db0b713232c6a8b9119294748ab0ab14a898e330c4bc5f8cf24a1c4838a71c632c5c8ad142374d7)
(k 8 23 0x14315a2c45e8c516e23421cab0c542c918b308d2b6898919b618a718c90992624948c8951312e4494ab14a47c74888a2614a7198611e2848395526e2e44c8ad35c3a4dd061a0a2268c8294c344444d5511a28444d3b0a55049182fc9192a2b4508b94c42946a8cf2d623c978bd2165649d9921963149a90b16e29474a3a1d26e8888cb2824dc6e8ad35c5b1590bf4749290d2525344f8cf17a2c4888959562cc2ad1324642c6d8e304d9322dc5c8b111f2944446a97a222468e91c66182ac8f21a4dc658e31722b4d710d3752d0990b32f426d3b14e2ac8984c9a21864f83e9121a25686b94223e4ecb10cb1d230c6e9131c6528a39591ba35c89972156374234ad142354628c9172988658b726a2ac74850a16314918e34750f))))))))
(br 90
(br 109
(k 1 0 0x0)
(br 51
(br 115
(k 1 0 0x0)
(br 113
(k 3 6 0x30d1323e4748293b)
(br 162
(br 213
(k 7 23 0x10712a3524996733c5c89b0b317c18d7d1292626fc898899564385ca761624c467a4a48c48c8c8dd35c20c6a89b28424c6191a1562cc6491f28e4bc6e91e1aa4f84d8d725e27c9d91329c42c6b8c924633c6185123e4bc3d8e91ba27c6f14f14a30c748dd2464acb710b24641c5988d16244c4fa6e1862cc418d5162224508952261dc568a711e1861ec8d2da314bf)
(br 204
(k 7 23 0x1ae2943d99e45c9b88111e29c588c51562dc6e8d11923545c8e920a1365f82fc898e22642fd0d0bf2dc6a8b91d2618238b706f10e2249b2864d42cd4f14224a33c50a1614357d17131314224294ab17e4c48f0cf41c2ad370d547ccb)
(k 8 24 0x41426c508d724a20a688b915a8c895a8248c8f8c51d20cf35d070ab2aa30d131ba21a648839231669b82249a88691a56c32a224acb09411063445088111e29c44c951625f8504b315a41c9b88111e29c588c51562dc6e8d1192354374e920a2e426cbf092a324c4a195f192504829552925349e86525e3148685f96e3545c8e930c5048c8bf0d541c358b91924742be828bf23a4948c85d07428282ada29a2fc5289a2b442d550d51569b88ea6a19262996de8374ab1d218a6b91f20e23c4f9310dd24c5388c89311e27c8f931286314528c9136599051722465f8a08d707b2fc628d51722227489330c18914ab4a325645094918a3249b8075114c41428cac219e6895532db7)))
(k 8 28 0x1662ac4d8a515a3444745dc5599e19e5e9ae22e538858a213635865ab255483865a761024341c9430c6344838e91ba498678ab2769884a89909299e5588f1aa1c45389b44c2ac8d0b33144f89885594a374918e92dc21c8c8ab41441426cd51665c84d84d9665f85549b21a27c408389320a2468c51250512fcb710d4bc32c899aa3a4c304a8a50fa658d11623546e8a115a08e4dc992860c932c6a8b123c9884c8c91c42ac3d9231a22cc5e9071322c49b09b1663188391a0e2538c513e1363445387d2e62ac528dd2465b89d9d219641c59a0a1363546b97216e11e598c511a2c4bf06b8e22649784696e354658931721725286b962262a08e930dbd))))
(br 45
(br 115
(k 1 0 0x0)
(br 162
(br 113
(k 2 3 0x44c83905)
(br 36
(k 8 36 0x1052162844c87724a144a18390c61c4629311923545688d1622f45c90d22633c4989f09e8e932c868ad18a3449896e20e5393b07d1362ccbf1ba1669185b92f24a12a658992823545c8b11d26183a4a519e2f43189f1261ec538b30cf44c2e68c9491723147498624a558b109a9861ec5c8b129a5cc8bac22be35494a621d2a093b0cb0cb26c598ab226958598a5324aa88894912a24c4f8b128230c62a163742cc61a46db88c89f09b32c678a510523c26c8714e23455430d191113a4b7177226958618cb19e186a193515a314b311d2261dc4a94d2e22c49d89318627c62a1637441c5ba46d588283e8bd11e8c86311a1264acb718a2268389915a186978b9141354649551193a4222898cb136434508992764bcac94d1aa5b4629314949b874a162f249467a3a3742cc61a46cc8658cf25e4946e9071662b4d7)
(k 7 24 0x16e26261867a4a41c979551d2186868889565e45054d11947455432ccf224294c926e2322e5051130c530c510b71d23d88291723e44d2b07b0cb294504c31d224d0b1ba1ba30d230651324348388f1963145696611d232434928aaa6244c9b83b90633ccb1132b47485b9ba27c314b30b74ec20e4d84795632cd711327626c5997e23a414b90b348c1c44d8cf29a18c97935216144498a511a264628528bf2dc6a89897217e588e930dcf)))
(br 222
(br 186
(k 6 17 0x354465111d26186a99e1a2468c50868be3a4b70bf16695874a1618a6485fa6e222156479ae374474679311922dc44ca51192e4475050ab35c26c4a98618633cbf0c9314cb0569ae3752304493630ce3)
(k 8 24 0x4c49484aa9a5045351d0814142059d12323a9281ab222824c85991d1c62548293b17235ca105b99635d2f0b70b7354ad1d22262346187513220430d3b2b235c32d0b0a24d44351d14a3a5111252222646a8e92c442c598cb16e3a4d10bf11e48c448d712a374598cf0991864192f0b72b45c815cc31aa2e49f09f29c1f4618f63882249888397235ccb09b44c4186599e27c3d8930cb19e5f82f8cb14a1ec7498637437461a4626a41ca189b11e3145696610526c9d9c61588e91315a5346890724627c3187b1ba196678e916609b2f423cab1966b9050e94ec26c5997219642c6b8cf14e418438b724c26c4f8b118a2dc5997e19e32c528750ba24c3d8210d52044c9350a242c468c50cb2dc5888b9d2618a093138c49))
(br 237
(br 186
(k 7 28 0x1724f45696127650c8f8a197e494aa92f20e4d48b8e928228232498a22111192764b693520e21cc29412a64dcb08623446b83902214a2086791211a26c6b9351c41d4a111d3524442098514a1423e9022e51909494116e8e91930a50c88907292344ac93b4146e8838dd48c2845288910230ce3)
(br 36
(k 8 24 0x17e14a4d88f1662ac6793511a4ec8588e8c32dc41c988b317e958a70ad0dd23c839ae13226c2f84a986144388a114e14e53cb720e1369886296614a2cc8f0b91ae53c859060de26cb09314dc30c6797e658598c31ae918888889664946a8c925e45c7490523a2e4538a79130f64c4678d716e6585ba461662dc9311916e2ccbf0d7166354294cb1322dc585410a22c474986d588c8a6a1a29a9495911e494b693523e53c9793b1d241414452a3a20a2ccb90ad89b30c598b919e5549b90523a5f8678bf20a3245b94f4ac33c6186596e858888618cf32c44931276554838ad35c6e8618dd1ae91b3215126c529431864d4e3)
(br 231
(k 8 25 0xaf8b322645c26c5c92912a1ec9798626241c9f2a616130d3b0d729c30cb594314e4984496b1ba41c599532fc2fc898b31625046aa561115cc5f95356c2dc678cb42c32c5f8b323c32c6188119e294205612562dc829411d22c46e9562262ac5f8cf16651d370b31869188585999e45c828c91aa2dc9d8b914e0332945c907216156898b719e20c598d732c9185b91d1664985b8b32a62c49d97e1665b4af943216314978b90a532c4c8b72b22c4a08e930dab0c323a4c49d9c626250cb68a0a3a54ca7925216282af8d52b25f44750527655453c624cf44c1362ccc32b644caa97e14a1aa899722e666c978d717e838858d719e2fd3710d37435c618dd48c24ac791f25e4ec619c6d287485b88ba1a988989724ec30d1307b10d2ccbf113224196619ae11d32d0b065a1618c3888d16e414cf0989192a68890b1924150710d3743a4679251662fd3711d18635d230b11ba47c9a8c338d99)
(k 8 25 0x528cf0a14643890d0cb2246289b08f17c5b865a0e1dca985293e4145dc89a5622630c498e942c2ac748f637424d2311124a2e43189b1325b4a18c515a5982cc629862dc5c90b1d216e83859a6216633d2b0ab166a78dd10b1662b4d70c2a262e498895112314444449362ce6b8858cf1dc30cb310b41ccb09316e30d236dc44c8290727671833d131291ae4ed3126a2229192f29e3748386ba162324956d123564748918bf08f35c4da3a23a26d0511d1867184693d2323442e8e91ba5285f90724a3a45697223e216658c31661c44a8dd1611aa4d8d11d22b47d6941566b8b70bf33c434dd0d72cc2646a8b709b32c8585fa76564918e930c56c5085f38c4c48c8a10ba3a46e94a159414898dd2e42cc6e8b90b22243d8930ba144688e909b1c4355610b72b423c6593b504468e30e320438ca10c9282344c51f599))))
(br 186
(k 8 26 0x26c32cbba1633c838630f627c33cb32762765b85299237432d0509b1665c8858cf16629c831191d24984d8b317227c588952fc35d2309b14a2344a8992463143154114135c588bd1d2618989c620e2948c8c514e56c6889f1622165e8cf0cf2cc5b93b1722768286a8b724c294c906923a2cc4f8b91625f8dd0b307135d2309b14a7185289307b2544c88d17a3a4c37245649891314e2344993b13e2f45f8d71623242b43884991a42ccf11d2dc6e86ba46136294e3131119444918c52c22dc5889da822f4718e930dab0a09aa3145395b1a227c588bd19e24c294b316e4ec64865a0a20a5c88e9132aa2c4629192fc6e86ba4614a718d7865a62444918c511150448cd71622f4718e930da5)
(br 36
(k 7 25 0x658ab1864c44792f276222ad9610cb33c26c32ca52dc918b30c514a30c7b10d156a68828b31864744a8b91c432c991132b46e84d8b71ae314648bf41c464e90d516630c588a717e584678b949426c6189512627c678b30c923c3d8a71a2414196618510f633c5893b2fc2f49911a2c26288995a23a5b859972374464828c918a2dd070c33a4474a4961222136988b11ba86b561022c4e3)
(br 231
(k 8 32 0xd72564948f86b0a245c3551321a5342f93120e20e5b8dd03333c3746313e19e598898a51ec32c6b8cf20c4448e9261ba35d3b0d72e44ed0503e89b32c598b112a5f859a461962944c8b711a3145e94116235c74986065a228e91324a26c32cd70dd222528749114ec165613525b432c629720cb47489942186464b30b709f30c9d87b13620c74894a92284710dd1d229c5096208d44c6b90517268823ccb16633c5886196e4ed316dc4ec9888123a718284d716e16e35ccb08919e2342885912a4dc6e8e918a2dcab11338c11e658d71ba4086e8e92c41365b8b30f6414659a219e38d310cb1aa2ccb909b1962dcbf09b14a2344a8bd13231432d4116238c74986d5833c3899624c4d89297a3a4628d12622c444cd50932dc2dd3b19221a6e9050e92e426c26cb312a204588b92fc2cd2308712626c3e88d12a2644c4c51115045e8529ae2c4749861364ec618a538da5)
(k 8 21 0x142858a711a26c318b727624c678dd0ab1ec4f86796611e156658ad35c35d23099222234528812e242c588bd2823a4c309b0d72ac5b90723e20c6786313e24c3d8678c51d26184d8c319e35cbf0c52325c8869ba1ba30d230ad11e32c8294318a59b6e2624749d8c338c32c314c313e2cc948ab26a35c918e923a1ae30d0b09933c2646a8e9276318628c323444c6b96d28226c828c914a2e48e8658ea8c86e8c32461ec4796e20a42c5b9422264ec8e8c338dab041a1629c4689b0c61ec4986596e4ec4f85599e37433cb308f0ab32c569ae1662dd2313123244c859050d714a2fd111623a4c31131362849d8c338da5))))))))
(br 162
(br 36
(k 8 26 0x10b0bd35c44cbf14e1ae5585d11e4ac2acb7113354464ad1370a142c8c8ad252204388c526a174cb0ab186748a09c611157c9b96126a504748888e919615a26d612624dc8e889a52524bc871111344d48a11728c8c910b55447c618b923a828dd11913e2c464a1a2e2504e36dc1ae32d192163149e8ad14a2328388ea6e3445c8889252524ecac91d1325f46aa2632442d550cb1862345e91d414444e90cb2262e50d0b118a718869bad582f5112be4740ca1c51128232c568a11a22e519192216aa8589c62227489e8d117230c8e8e341433c6b86596e868869bacc8e7)
(k 8 27 0x32c19a22414465a91055f48e8658c326258468a4a0ea4945c85f43433c858859563248283a2be42c6ea7621a354a10c314a4746e96e24a7484d8678a5192598bf1251aa6188f0c32dc41ce90cf08130c448c51364c4838b719214252996de82e8d538c1861365fa4a4148c88f111232344cb15a24a41c6896e374504619d20cf464a48c94341746a84114271b6e16635c558d517a2fc628c90651723146a9864144788596e1194443e8ad21a2dc648a532c32ce9125142374e36644448c89918a41c474d514e414688828d52e4444838bd35c32c8f0cf2b430c9d88f15a344b70a53a46e88b90523a7182dd1120a4eca48c92262e50d6ac738569111023449a917282374538b111e3244d92318a0fa5b8931aa156748bf1724141945c92f0bf2dc6a8e920a618464388ba26c26d0d262324464a515a1862944796e6588989894a3748e9c639dcf))
(br 222
(k 7 20 0xbf0cf2cc649051111d24149898617e9185f96e39c2dc4d9c60d74446a8ad1ce18a5b8e92ac1864d8889562645082e9aa434648a71192944d4bf15a07b44c6199e0694346a8ab1c6204478a52dc444d732c0b332ccf14a26c4987b1923545b888a760fa6186ba0e156898c510d3444ece91ba39d0b)
(br 201
(k 6 20 0x26c19e85a265048291d09ba16286658b1136314d70b74c432c6a8d72e426c5997e1ba9184a5311022f42885d0e22c45289f1324d49788d18a2dc7498618626a8990720a718e7)
(br 204
(k 8 19 0x16620c3588f13e29c6b8e71c61c69d87196e11e38c9a8c51d22dcab11326221a678c91aa41c9795916e4149d8d732c444444c30e258448cd5282344589371c62848293613630c918a51d225e294d71ba39d0b0cf0c32ccad8d72762dc7389d9c627638d230c326a3145b8e92ac464a795914e2945b93b1ae65832d1118627c388b30c335c5f8d11622847190526c25a474d714a3a4738c31ba85856186186ad8b720e23c5389da2638c23cb3093166959371ce16630d5f13b1c69185b85ba62444748b12ac30c9884094a2e48293b1ae6586a8a5132234088988e2504589371c62cc689051424d852925282284738b70a21c4588889a23a46a8dd42c49)
(br 210
(k 8 15 0x1862fcad861a2638c538ad8e72cc41489a5624a57c9a8b92323a45b9562264c49e90525e4ec888ad21a35ccb0b31aa414618e322637435d370c32225f93619e276658e91623446e8889ae39d0b0e91ae19e5995926211d2cd131720d65f9050ab14f294898c919e4bc6b99615617e6588123e54ca18b91aa3a4c309b18632c27ca525e4ece31ce1587483e9ae0fa294b320a1ec5c8bf22629e2529891325e35c9a8c932c4644c8b7172354749861862dc2f9c639d57)
(k 8 21 0x498c3166276719371ce0e71ecbf1ae1668c856cc316624c719061c624c59a4616639c89a561862cc588e326c38c928d5226444568e92ac19e222388c544c839371724bc829590e32dc8685ba762226b9960fa644a7841142232b688114a504ac91d18a344748dd1ce8586b92b14a26c4189322607b444b31255642cd311721725f90511124a2dc6a9051d26184f55f1aa53c6492f20a5645b85ba764dc858d70ad2ac564c532c4749893b38c73b9e10b35c749130990f644cb31135645c8bf26223e44c9891916e3a4c31372e2584948511d22b2295110cf3444a53132c45c8391314a4d49d9c639c2b02ea324c4929492c22c4689411250b3a6247492a3257c8f97d2a641c568d51a2888ac91d4147482b46b99e4146593118a3245b8b91ba868988c52b24148e9c639dab)))))))))
(br 60
(br 162
(br 115
(k 1 0 0x0)
(br 36
(k 8 19 0x1112fc42cc926e494aa9071252224a49893548c748688a51724a48ea0a1052e46b91d4344448695544c50c2dd1115b3a4838898c30e2658888bd42c2345288126c4c4c511d2825082f5112246da32111216928a09b6554648558c9162224e31d21a21869d8a69722345e91d4142e46b91d4344448695544c1562dd1114128432ce918a2b4204d11114c46da32de8928629c636c9b8c923a23a858e913743426c344c317a42c5588d1c64a48ea0a23a8985b9071d232c298a09720e4538951312b46293d105284444284813446da32d5850c92a222229190b15a4dc838a11d213630c318e30b72f4858b129a4d44691d4144f4c90d71724750d1112aa8986b8bd1962fc105311021ae468c51723444489895a17a388a094236d196643a4dd)
(br 51
(br 213
(k 7 21 0xe317e4dc2dd232be3246e8e90cb16648d1f082a22868829b618f2f48392b1963145c9bb111504444d126e3a434525093204bc93d10528451c1cac236d190a51ae27c438990ab4dc6a865986414b88a4a4619e748b11923750b)
(k 8 29 0xa510d35c46907382144d09712aa354388b910748c828859623449d9410a69726d89d9c60b92946d9371422c46ba622324446aa261562f46797e23a64832c46a323a46a955162264918e32822fc649861c63a4dd14122221a5f9432164dc959552523a44352520e22e42c9aa461361f44f4a523a30d0511d19e898a0861a222b4468952925e4be96735231450888a621ae30c5c9a236d190e9375bd0c91c64dc5688697e50caa9291d21b62fc88a4a17e8388593548c1724d88894a47461a0a1aa30d130e920e2225e8d118a2e495888a2e20e898618b718a858a094236d190e3216344dd6dc3249890d10d2fca19371d223a9285fa0e22e41caf93548c5b4859231112948e8c326a828858cf44c2946597d24a3a45b8bf18a2f4409411a22e42351d0ab15a6b832d1120a2b49b0bd1c4504a11b68c8718e937599))
(br 231
(br 110
(k 2 2 0x7190b)
(br 213
(k 6 16 0x1411b63249b92326a4747488ea1a35ca184d8c314a38c9192923a8288891d21a4ec748c342c475131bf18b21616e568cb444748530b950435d230e96a412688a4a4f4504a11132824d4469a236d19)
(k 8 23 0x13132e4746293719241c4750d11130c8b88b9722946b96d26a24a4dd1313550c2942ccbd1d232c8689518a204444d11722846da320e90fa49491a222845888d2828583894116234488a0a262474444bf20e24a57c8b93d2624d5231295547488ea1a186648a492322e4f49585d1724349491d414284558afa625551309b2c22ac2357d12a42c35d411962c25c92b14159cd48c514220a444d11114c46da32de88e88897e41c3449b90722e4f49893548c4a5551d223a8689a91d32445c4d8aa9862947192923a8289b9312aa8989885283e95a42d1110b1c4444811311ae4ac839053443a8629962e459d432f25244c5a90ab494504a10ad1112f4298a126ab08db465b70bf28238c8393d21647448c55a4a5547488ea1a186648a0861a2e2948894d21a4a48e90b26a8285595544c23c5b8b39612b4628cb1721d42dc4785595adf82b51116ebe85b9d26a415a88a4a0ad33c829a2282508db46599)))
(br 204
(k 7 22 0xc3444a09551b642c9b9071423a4475251112be4c49aa4622e246618a525238c9a90b23a8288895544c186888b721a2fc4489518a18a408dfa821d4658829721672f471065a222dd7d3520ad445250ad11a414d11052846da321c624cdd)
(br 213
(k 6 19 0x2fc6192322e4ac5c91d1b623a858e91111928688888f93630c719232524750511d44c2fc5b83298611e388c51021d2a08b919648c1ae88afa6a416688a4a4f4504a111326a09a4088d3446da321c63a4dd)
(k 8 33 0x30c8e89911e534978b117250caf852a26354838e92da554a093718a38c2948b9072dc2fc9aa7623295841d1926e474589411a24d871942324232888c9434464db13714a5249d91311930c589411923a50b0cb2822c44c8a51c634488a0a21638cdd0b92be4745697d26e47c509432aa4a474886a4a14a8386893720e45c9e93126a91830c7d14a16e5c88d1622f48692923a828a19111a241c9a9612165551305f16e294839612ce4dca18e912a1948684a9021c45c9a918a2842e4899a2222988db4643a4dd6f41ae5f8871724ac8591d10b4dc6d8858afa2245c9e93126a918e91114343146199216e26c47cc314a38c9491d41444494935216555130b316e294748cb12a22e5c865a0a2262e4d10e923a62874a1620a5085c9b68c8748ad375b7)))))))
(br 27
(k 8 28 0x23214333c35cbd09930c30cd11aa2dc64a220d2408a106ba4a588689252be47c649232aa3749e8a14ec2c4b6a92232a08345591424a5a915924a444e31d215a2dc2dce312a50c958cb11231438ca120e15a748c94c441c6ea0a02ea2241c2093b2aa4f43e8ad32c2ace908c9968b874a6e48c648d50b738c464a10e32c4828719ba0cb4455929432a8894915a3448b888a623743747d1114146a8a108d2262245090e31435d191928686b8b313e26c4c93707b4948b92b2620e2588c91424144c43241f4b729a59a1a0bf44450a26294494e30bf3551d13b36c4c42f8949d244c8389294f2623446299635c2dc8c91d2ae584928cb2cc2ccdb1ba5c8e7)
(br 222
(br 133
(k 6 24 0x1f4b68a52aa4dc38923292102b88c90d72c4a08a0942354838c5035ca1186928890fa324528c55642c4869a21074eca78c928248ca192b18a464b70b737441d050c33a4434434d7171314749411aa8e8e7)
(k 8 30 0x5e98633c32889902554af8d52a62e49b9290cf434508dd1924148e8e70b6a2241430cd529a4bcab0ab48c31ce914318e7185688797220a55898a1a21e6b84d9291562b48694e41c4c4878b944c43cb309b28426cbf22e324cb0cb4ac234988c336c44c445251aa294748dd0dd2f44484d91d22e1d48294232438a6a15a3a41f47491d4a42b8890ca4dc8688f17e1ae41c1c97a2264a92b0a520e35c810c31c413e67a621866888e9422e432d051ce36d1911916620a2e50d24a1ec2e4d117e564838dd13120a33c6489932c1664d8cb156564409051aa1d4648bd14a8884d90d20a41c8b8b117a3245f8a51ba9d859a461ba71849465a323a46a8e330c1369893f27630cdb2dc1363a48d1661044c92515a1c6509612da1a43e8d11b639c29cbd13110237450972254c5))
(br 133
(k 6 29 0x23a4944f87112a1f46190f2465244694f2825542cc86913344479191121325e8c91aa41c748dd0ab2826286293b1ba5b89d8d723a1f45b9420d7464619051d25648e8b11ba528e7)
(k 8 31 0x57c5c91714a898a11ba2c45e8c9282262286929862623548d1d2414444e3082ada2984c56d226ad826ce92268e92310d286958e70cf0bf50c8291d08e23c6592329e54c739661112fd3b0b911a6d873874abe97888831a4a2b4718e90991d28e84696b4bc44c5699623a38a6a0ab21e8895526e5246e92924641c719ae11a2543e88312656c27c9b22e30c4c4e925628422252941142658889a22228688b9721aea79051ce36d1908c97241423a678b943466d0706393645cb3abe1ec2e4d10b3564718dd0932b226c344ad192264cb0cb14f2cc888c917a294838ad11a26468ada0cb41d3b0d1156918598cb2fc2fc8c8e91aa38cc30ab0812e4db2dc0f67495908241c719132c21c65e8ad1962cc648538e22243a49912a262928869423447385c8c336cc5)))))
(br 115
(k 1 0 0x0)
(br 12
(k 8 26 0x4d8e321616e598718de2f4918d71621a433ca511921a3a4599862e43445c89b996106618d524623471a0a186294c90b319e3545e86911a1f432ca521635c898888b31aa42cc309b1062c4294c319e3a45688297223a30c7b24625e2c4b309321644c3551d285bd05c9961f4478690f620c2f88711a35c9d9131861864d92313b18685b4a1862949891f1d233c8384d90b2cc35d2b2461aa89b2632471a1e37426c6288114e1666b8204cb29443d2b10f44c4f8cf1863a46e95615a2cc6588f2fc414db)
(br 18
(br 162
(k 6 23 0x7c2c5051a22466b88fa8220aaa8a7a6e26c4788294227c2ac97a7629e284294ab11f4ec4188f6ac344cf14d19e48c32ca557c276558d22469887189796e2ac6a8e930c42c0f88f44c25e829721c6648324b32265f8dd)
(br 222
(k 8 22 0x47c6b871a0a4dc8c8868e918a22452a3a4c44c4a11590bd464aa94f2622849d8ac91d4141f097907414b911920e23ca7a2616e2b42dd5b09f48c678a50de14c4a898942262af86b91d4bc30d130d7226475190b71a457c444b313e48c679561425ca5a186648dd0b3196344478a717227cbf0bd132226558a11aa3242f4208db1aa568c517e1ae3486193e1c6588888dd0d74648994a1ba5b861861936192ad92b1b6988589111c62fc4d9411d28e8499131864ac598db2e50f)
(br 135
(k 7 16 0x13630c9d8919ae2fc5046913b27c588959192265289d96e28256c6a8b11865349d92b26e36d310c5262294868b11c63a51d105142374b908706f29432cd724a226538598fa2e42849b0b313632c4f8d71c42c44f8cf344718db0d530c29426c7d1ba1bc6189f10e5bb621ae374598b926219e899231861966a891a0e3a442c2fcab1863a5111c636d93)
(k 8 21 0x13229c464a518a2b44a88f9365546b88f29e1963a45694320e23d3726214a64852942246284294ab27620e8288319228638c6b8a530c2944750511d46448d5529e20a9b88ca6220e6486b942d888c88c956284649050cf25e294c30ab1b630c718c95059907c0e241d052e44648388f29e89832c599ae44c474cf0db26c9189f11347c47d5f11d2324446d9231ae988529924142f4648e91c64c45298613b2ac8e89f26233c8988e91e47c4755f0d720c294c920a09f2644d8bd14e294c36dc1566b867a2619e4188991e1b64d92313e2268f88fabe14a2346ba624146489d8d723a464648811c644c52986cc8558d713e48c9795f2760fa4c42098624642ca51134dc53cc920a0c946474887474294748d118a324696ac284b94b4434dd0b3196344478a717227cbf))))
(k 8 26 0x6b91309b10d35c47850a26444a6b2a1aea78d1089a223a45094917a414a08d71863243dada0d25884c89b2262b45092916223d591191863246e94a20a2cc418890ea4ec898b121a4946d97221a21e889431ba5549b92325257c508e915f494958898cb1362246ba322e46d8c54c426c618d7142294294b90d51c64489919e8e8628e316641c6897311e1f4b69231232325048889511e988d70a147c465550a153c4d53b068986828414a11065c88e861a32284529071ae1569788caaa156a793b17217a4745c8a51562350507c4648388f29e8984c8a116630c9189f25e1a42946191a186558a78e316627c5586f1d2166978cf21c38c559ae1422ad1309920a2848f0db14220d1f4b42ccc909b3742cc6597e2222cc558d51a22846486896d2b435cb10c357c56488913294374b707d31426c389192e42345b919192284af8db18a2e5310a524644c978c31c63a51d43dbd)))))))))
(br 69
(br 115
(k 1 0 0x0)
(br 135
(br 113
(k 1 0 0x0)
(br 183
(br 109
(k 2 3 0x2dca9923)
(br 12
(k 6 20 0x17a19e6891115a2dc474e91aa324464b923e3144950709b48c6e9310b344c1aa898ab2fc86817d1f11135c2ccc521a294898869aa414c313b21a414988599ae45c6a8c90cf14a444c318a44ccb)
(br 27
(br 60
(k 8 25 0x8888ea8217a6b8711023742f8528de1963b87490e284688b113e1d232c5599e2262cc6588d26c32c558d715a1c49a8b11362344f97e1ae47c5c91320a618599110b932c899191254ac30c5ba1628644c8f11120e6a8678b73a5bd1292164dc658ad11e4ac6a8a19723742848ca262224d8898b91ba294e972430c3189b23a44c468ab21637450c858a53a448c898a11026288592b2268cb1a1861866592316e20a95887129294568b92263546e865a0e19633c6e8a53a4491710712828c85ba623246e92b2c234432c61a0a0e24c44a8d1186678b2b221aa494a11621ae344478a70fa2b483a220d742c9588f2262b46a907276374658958dd20e8288c91d22274b7a1724ec898ab2163744a4e9113142204c525617a4745c9134658d55c2dc8593711e41c659131133542dcb91ba16e5048891f1a2494e909b15632467a56d888989b1664750d)
(br 90
(k 6 20 0x6ba0a41c9291910e4c4418859662e44d8ab2a644c2e4599d213644d0d10b474375231132fc196988512d633c868ab10626448cb31721ae33c63136314858b70f6294c3)
(br 78
(k 6 16 0x29433cd721a44c888d51111a2618598fa32430ccb0cb17e3746196e1961f46e8c618635cc50c321c33c898c31962cc4493625650c588a10b7414b9)
(k 8 23 0x2622948892313742c598ad18a1669289310d2462cc418a126c494ab12f3a44ad190d51d256c6ba2617e44c629071d28e8558b71d23143889f1261f435d1d1621864386ba263746911723a284828b31ba5c85986ba16474898d52764444c49d9131ae658678b31ba7485b9131ae8685b92f17232c6a87b14a618a184996e32c508dd1922fc2f51311354c41885a4627c474919132cc3a4ab11d44442c42cb319644cd70919664385b9111aa32c3d8a530c2b48585ea4a2e46a91124626c8e86aa2624a33c659d21ae44d0d0b91962645e85d1561ec6a93d30d756f42dc859370c332c478ad10744c294d50b72e46e8528b91ba748619134342e4558d51323246ba56d8865883192474898b91ba27c5886597e21c9188990d30c35c618b93142348592326c24c899421ae44c748c32ac4ec54cd72264c4a18c31924142c489a1a1968386a8c914a958dd0c548d7561c25))))
(br 222
(br 78
(k 6 12 0x3a42ccd71ba4644acb91074449891311d2262acbf21a16e35c988d5226324cb0bf11132c8290d2a62e48984ca1617e6a8c50c52dcc3)
(k 8 23 0xb31a21667492b2623246e8b92262262aca69112fc26c9891318a3246b99622635d0d0b11ae32c628bd1722cc5290530c35c8c8344d718a8591d2263549d9110b722e3244d93b32c374838b3196748898d74341c45c85e8ca20427d0d1aa2ac52986128858cb22227c5891719235462893172172748b722637444495a6213644d0d0b34743752306aa265f8989291aa54c528b915644c858c530cb50649964dc5589918a2dc6885991e23a5c88ea262b46a8dd0cb41c33c3d8dd14a7489292b2764748f95324634426c8f17244c444d51ba23a44d070b319e2dce90ac18a4650b3162e4898ad1aa374838cb1134ac9d8958dd20e82894911232374e955c2168895316e23c8290723244c44cd51ba16e584a08d124a7484a4e91a22c46a9720fa4646ba56d885c91343479))
(k 7 25 0x3a4a50b32e4958474b320a1bc318571022e49d88f0ad2acd713b1ec2566b91247c2dcc512b41c6e93122619e1725b8528c616e9d85b8e216e4c8ad063354628c9226658558b348c256989131565f8658cf1663248ea1a27650c5592f16e2cc5c8c521a1a2444cb10d354a98918d544c50ca514d414c3)))))
(br 171
(k 7 32 0x34452853d83282554a49732323144954335cb589314e2fc9e91f2a624a91891a624ac5c88591e1ae9d91315a3742f50711335433caf8c525e4ec858989732dc8b9432d647ce9105226868a19052763a441d0d24a47450d1315a31450cb314335c35459892a86414c3192658a98c318a41cdb)
(br 195
(br 109
(k 2 3 0x60ca98c3)
(br 186
(br 145
(k 2 2 0x6e8c5)
(br 192
(k 6 16 0xc914a35c4349b0d5172619531562cc95861a0a1aa888618d742c475131ba186256829431d21369295910535c3a51d22218a35d0b0949aa898dd0643545b8b328642c4c8ad2223a444498a4a1968e86aa26374b5)
(k 8 20 0x41486882a764a4558e912b494ad89aa3a1aa8895311d1ae30d0b0d511d30c6e8b344c56461919252474898d51293a45056d11723a928b694956c2cc6192f54c3a51118a1a24446a8e942c9d12b2b235c24d3b2522ac858afa222327488893149432d1d09a9aa3a4928bd44cb511920a1069d9291563a44ad250cb44432d1d12b56c30d5318a18a35c6ea1623a374ad9251662f5130944a48685292f4ec438ab18a35c8f8dd20e3a44ad250b72a64dc9288926a464528cf4744755b0e94443a46b8dd42c26a6a92b2b6375130643a44345cd1d29a414839962ac929292b61566b8618b744430d0b113216414890c32ee2e48387d1365f89491325642c6b96637442c50d17276434888bba5e6bc5594733c37)))
(br 36
(k 8 20 0x2b4688c51372cc4785f23e42c494d71314ac6e8b92261665f859a1a2223549194915644c6290b25e6182953b0be35c4348c98621aac92512b26c5ad1d13544c4ad0714356ccb0599d24c4494d725648c6e8b92261565f889a1a25242c9189913647c6a91325e618a195925635c8993b11347430cbea222568384193756ccb6f453c989431662226b92b2463745c9130b32fc2cd0d14710b50c6a89b25e6188e8e9143464529052564345cd0719256c59859853d435851132c371111d21d29d92b2463246e8b92261665f859a1a16e26c434d51322ac4a8c525e618988a52c253c2f8c50c335c444979052923144489515a2844786f1c416e828a52e44149b32c19)
(k 8 20 0x628859ae24c8f8dd20e2fc8988f1aa14a33c6a8dd22674889a1a0f63544c89518a4bcc30c31435848692b22624c8885b9aa2b4628c932c2dc748dd1664c45c9131252fc3250d14d232354979861422e4378a7126444568b71aa658958a720e2ac598831ae44c354bf21a232354979860832943789316e35418d1115a314649961b8958cf216474918c91ba44c494bf0c94344ec6a8b720a3249591332c32c8f898a3244c9190b30d81094314374e916644c558859ae226464c30c34342e48e85298635c8999616e2ac354c311e1ba748618d71366584d8d72cc32c959432e446465a220fa2ac648b111a20423cd11ba414a50dc32c678d70ca2dc5e88d0de1aa898dd1920dd2dc4692648c294ab0ab226868a19131565f9110a1a1a2c28f90b226354c30649d))))
(br 192
(br 90
(k 7 22 0xb92264948c89b0cb50cad8ab2163a444c35d0b2cc44d0710b22442ccf13d4146e861a460bd44cdd99b2fc32c6b9131729585584ca763545b88c94a41c749050a516e9591d0989aa8989b9360c542c7490e3742ac61a4622648c8891d2b65f8659131d2414ad92b2325c8561d2286619051364446788713b42c42c42d1125650c569ae2168e86aa2637444c6ea46ba8db)
(br 60
(k 7 18 0xab17230c6585ba7622268865a3e2868388eab61963a5131ba41434483a460d544c5597e2868685c8cb15635c6491320e958678e91252dc598b11922768889da3a1668296b2462465582acd71ba858328812a62e4558d530c2b1230b730cdb)
(k 8 22 0x2b25591d2624ec9191f1ba24c8391315a35429c838b33a42dd0d14f1363248e8d7226658658d5246314898992166185c8c336c35c5593b0a53a4918c91ba4c48689b17244c4acc195b28644ccb1170bd44c5597e1962dc858d51562943d9862466d85625632c4acd70ab434a18e91361368e861a2221c294264d11d23550b0d544c44d230b936c6eaea28630c3453b2a62b4918d520e125355131ba172234558dd282748899434344c44950b196324899074ac2e4989b6d8867874a16474629311aa41c64868a46374898958ab2fc44d0d0b929e18c4d8d7226658a18d519631489899216618558e911e3144986b972474919311ba3244f8a722625660cad943226658958cb22e2ac6b97e1022dc868ab1aa2e4529861585c8c312b35c4954310e3a44d874a222328e8678529a23a44d8d542c355131ba226375235d448c988c336c19)))
(br 12
(k 8 23 0x598ab18a48c4d9311923742acb913e1ae539130899665f889a1a21a4644a92521644c6a98617216ea18ad0a62fc958a11433546485c926186318c523a44ccb0529664ac5c88e99e3748689b23e0c542cd7306216478a70d144c42d4313e09b2dc9891d1ae44ccb04da262acbf0cf2222fc6a8b70cf32c2dcb914a6185626e4ac8c91f1262b44a4e90d74746a90726248c6e85997244c48c5597e43426288855a4a4649790b226354c3049a764acc196b22627633cc30c931435482a86286ad996248678859662c48b89315a3548e84d9d2324629312463742ccbf12b2e42cc6aa261568689191310d3548592f30c26c294c328620a5c91d2260fa2dc619aa19ead897a6e2865446491914330c23cb7136318c532d7511912330cdb)
(br 222
(br 36
(k 6 18 0x1664dc8c91f12641c8e8599d24c4918dd0d12e4898898ab2fc35d0d091a4a262869192163543451330c35c6191323a2e42266189b15a2e53106199eb5895a0e106ad9961862e4db)
(k 8 25 0x1111312dc9189915a41ca193b2263542dc6e8ab26e2cce91131ae868948d723a4ec899962222dc4c8c51722543d8ab21a354c313118622ea19131aa252749050d5226508619620e933cd10c31aa415530e944441c898dd48c434c50dd1ae30d0b274464294630cb1fc588bd0de1dc6b8cf21622655889872234324c50cf2264389f0cb26c315530e9262374b70c548c44cbf1310e22dc4357120a5048c8b122242cc32d454c5c9b61d229c6a8a996e4ac4d8b922628626c6b91319265859a4622e44c5597e226226558b91aa618619b61ae2ac9d8599d248c3e89b21a2e46e93119244c2846b91d27644ccb0cb2262acbf0991022e42e8d51562943d9862466d84a27635c98913256284a98cf2162225585c90219e3a49290d3445889f1532dc2cd231132fc1664c8cb14a33c3d8b7216618db2d42b))
(br 6
(k 7 18 0x949662226b89b1923744acb90b727c4989594e44c44c5597e1ae8684454316e2e46a9860d52e45b8a718a3245f8ad23a44ccb0931866d8478479ae2dc9189b19237435cb92262262acbf0d74341ec4d8991aa534c30d717216e528c31aa44ccb09b36c250c314332c919131d223244c528b315a3a5310e942c32c44ce91ae48c828dd5c42ac6e96219e2e42cce93443a4555251a24a49a894a3221c5590b15a888af94316644d0d09b36c9d)
(k 8 23 0x50c9d84694a33c3796b25e4ac5592311d42c8f8dd0ab43442c6789b1666b86ba262d61f44d8d72fc20a4454324a42c898d530c464a1861a2226c6b91d17e354898a120a4dc448c920e33cad89d8d72269599629a48c4d9b612535c5c91f226166748dd0cf4349886a8b730c2944ed3129e5ac4d88916641cad92b1ae186679130c3474cb1b65a8678b3136474468ab0b344c2cc898cb35c2cc870d73742cd230cb32418c2f51315635cbf0ab16e32c6a94d30c4dc6e91925644c7490d2622a635c978b71aa618d394316662c2b88911e4dc6495b19e6596a1366d868865a4a4148e96b2462ac2ad1911e3744ed0d17e35cad86a8b94ac32c32cc317a374ada260b7494748d11ba858619b63c85619e2ccb995918a4c4294949d21d28e8859261ae43859a463742ccb92262262acbf0d743450c35d2516642c8992f1aa618318a196e2624d8d71431aa6191d13b44c4ad0713b56c4acc932c4ec5589b36c49)))))))))
(br 150
(br 12
(k 8 32 0x1d22ac5092920a4349d85b9a22164d8869ba10d4bc42d2520e4c4569ae18aa78598af44c374c91aa09b494599352323145687d0b31c42ccb720a1666b97e15a2dcb912510655ca69352aa5843e91d29e54c3d93d23247c1ae88a264c444ce922e48ca18c918a204294b705f0f65f8989aa2e4c31430d51c4679310d523c2bc9512629c2bd190a126c50cb91661022644a88330c568988a51662e4379072dc33c6187515e2b4bf0b7314464829926584d9230c347c5893520a374e311f26e4c4db)
(br 90
(br 109
(k 1 0 0x0)
(br 87
(br 92
(k 1 1 0xd7)
(br 113
(k 1 1 0x8d)
(br 171
(k 6 21 0x9a88d1aa54ca186ba7653c42c9b2622b46288b96e24c559231ba44c2f4bf1311aa47cc30b33a4264448a10fa1c45e9611024dc8c8ab18a53525)
(br 201
(k 6 15 0xa19962cc4189319e44c6283d92929a4c4918811aa2dcc30d53a444d3715637442ca18cb2264c4d70d51862c4bf)
(k 8 20 0x898d70c333c9b9230c32fc30cb7089082658508510e22c46e8a523a56d6d0b722630c7487121a374414d11423e8618659ae53c749071ba2945b5190c34742845e8d51a2898618b348dc90cf1ae53c6e8b320e4dc8e8af9370d54d50b0c314235468a261862cd236f432c868dd23e2c44d9374c437442cd72ac19e6b8c31ba47c529292262268c88fa8223298892a461868e86e9561ba464e91131862ac9790b24647474a222489d8cf0b750c4986598644c7488990535c30cbf1ba1869189890d26e294678bf24659832ca509341c59874a521ec4488f08335c32d371ba16632ccf0c316256cbf0d524a475230ac2766594306342c8986298619e448829112be4dc6796614a2cc858d520c30cbf1ba24a47523089a2230c59a62248444d71d255b6e26256c448c31313548389326e4a4a68cf2162526b8858b726c315230e92ac6e8498bd13235c918cf136294b307116e3a46a881156144528dd1a587)))))
(br 27
(k 8 25 0x10e6592521a30c568e924637430cc508888f35c6890716e21c918ad1d2375990d721630c558ad1d248c6e86198ade8bf0d72cc1ba47443a161ae659312462fc4c48e8a51d26180f61c4d742c659312462fc4348f8e930dc906b8dd10e8586b9964c4918bf10d23e4a4528e930dbd0ac21c678cb1862b46a86b956374748ac93149447c988dd435ab06b99648c478ab10e2b4748dd17e1ae59b0e1ae47ca78d126e4ac8e8a520e3746a8e91a44a441ccb11e48c4090d2623747d0a516630c5893111248c9b0389965c85f8bd26a4a4ac8c517247430cd50c314426a6a99626a508811a28986589b13e16633c659ae1926295f0dd1365b86e91314a4386b97248c354658b72fc35c5b8cb1aa2c4748a530d5711d18626ce3)
(k 8 28 0x9b16641c8989329e4c46e8a715a45c588c918a32c6a88396e20e2328994a1ba748958cb414464898a50ca8e841c659ae1aa8e8b70cb4c48f89f1ba2166790e166918a19720bd44c5c97e226444a19472e215697889a460e28f888a0a102859411623a4c311d14a2624d88d38c4c432d3b10b35c948ab2a6166918dd0bd44c2cce90679ae374628c943450cb90b31aa32c5c97e2463549791712347c4bc8d26a3145b8a1a322768288ca162c4749860c326c5892f38ddb))))
(br 60
(br 109
(k 2 2 0x568b9)
(br 27
(k 8 25 0x3a46898621c508a715a4ac6e8b319620e2dc568dd2942946b8cb117216618538e915a46b7a14a35c6588b90b30c35c717242ac859231ba3a4688bf1311d22fcc30ac0ac6e9c61ae30cc50d71a24c42f8689863a4568a717e2864d4e315932c38c42cd71964746286296d2b24c4588d130c35c8e84194a2583d8991aa2b45b8e921a55871ab623e30c6e8cb21c2b0c9196a788e8d74ac464718a51ba3446590d11f35c3a48d18a246474618dd42c496ac30c988659ae23c5592524621c6e8e921a28671b0e1862cc4f88f20e2c4438a51ba348324e32162dc658d11f4344658c513e2c45f88598648c7193621a1268b8c32e42fc618c521a2e46a851102344658a11ba8984990b0b333c5b8a516220c509231ba32444c5597e16e5c9051052262e441ca532c2642ac9518a4c4648a51623445c90530c53c6e93538d57)
(k 7 21 0x15a3a46b8ab14a262898559421a2588d51ba1ba648898ab2fc2dc8e97221a1365c8d7226324cb0ab1325648e9490ca4f4628811d2196b891f2824c4588d1172414c312520e186a189b196354e30c515a09b35cb32463a4588dd09b3446a86299229c898898d52fc2cc5b9722862229d8d7226324cb11124a3a4a087d2621444a4711623445c90530c35c4689b38ddb)))
(br 18
(br 87
(br 201
(k 6 26 0x2ad1319623a2645e9352524448f92354c538ad1a2196a18b312633c9789a8b111a464688c516e618889d237432c8989f28e4bc5f92341c30d0b10b16623c958cb262474389ae1364d4e30b31965c8db)
(br 171
(k 8 23 0x4ec5b94332c55911186156748444c31d24dc6b8cb44c2e4b11ba222918829372c2434628b915a6888c913216264888b711930c4454310748c50c858c34146e8838b33a5b111928641c8589596e2e43548f10526454d370d520e2dc9b1562cc32d2f10748c568898d7246888dd0ab1ba5ace96645648c8c516e264988a14944c4e312336c3146b8cb11328432d2b16e32444cbf156216126378ab1423d8419131262b4890d148c6e8949111d2434b31b638d87)
(br 183
(k 8 22 0x43505232224558e920e2cc5c8db1c615689888831a0a38cbf13b1ae44c528e328422289a462225c51d0b91c623c6a8db16e9888c88d20a44c618c90c32fc324858c517a33c4d8bf2cc35c7495616641c98a4636c71b0e16e33c618e919619e508c91072fc44c9da4636c5c8659131b698865871136448528a1192474989232cc48ce36dc434dd1111d233c618b30e22c4688a119222630cbf0c91052848c91317e6588991d48c2ccb913b36c32c898c31622846da62136234e310d3742b12b21630c629130a14949188d26220e8e847a3225e558ad0ab2dc45ce905f95632c859051d28885990b246294c91ba1364d4e313b36c49)
(k 7 22 0x25664895a0a1125f89311a3145b85f9232ac32ccf15a26c44ce90cb41c6e85f8a1192598899ae17a30c6291d2a62dc838d542c4448390538c2cc6597211a344858c51072dc33cd711e2e433d0505691a3d8468e953424c4c4c32fc14a659921924148c90b284294ad8cf2ac32c558a51264485b8c348c6e85086599220c5f8b92cc1c4e361c4c4db))))
(br 27
(br 109
(k 3 3 0xa14ec44531)
(br 171
(k 6 15 0x42c678b322635c444ab1132846e8529921924386e9721728289a90d286464599072266589291f262354898b920a618e3)
(k 8 25 0xb71562fc5985e855a266b86790e2265c85ba621422fc3791918a4bc648d732c354988b31962dc7487b14a6189a89b38c30c5c8c917e48c588d116638c48d071252844648d0ab3a42fc64a1a1d26e8688c327a2e450a0a23e4ec988a115a3a4a79172563743e88714a1ae7190718a26c4c5190bf196354618a144c54c959232762c4748e3474474a192f2e42b6642042e4b11ba2844749915a282b08b0a4a23a2851908ea827488c91721a23462a6219614a3485919227c3889915a2c4748e34441625f88d11248c509a22162dc5c8dd20e4ac898839aa166568a99172264bccb0cf156374e90ab17e3144d9192c22852513538db10cb1364bc348d71722945889f0a12acaf8b710e2269184d5134ec35c388d51ba85846865156354988b91021ec5298613671856d5818a6ba1644c5c88319619e508c91ba1ae2e441d131ba5f859a462264348f8b91d21d25589325e6185089b38d87)))
(br 222
(k 6 19 0x20a17244cbf1424d4648dd11a2ac33c690cb21c2cd2311d38c44c5c98a1ba8588290b26244cd10bd1726d84a89b1323146a8cb1722948f8559d214a7198620a50c7191309930c658bf15a0ad444bd172314d7)
(br 195
(k 8 23 0x8585e9ae32c5c8859664c42351919237450cbf0bd136216598cb0e2345130b348c23447cbf15654c978c9246414c311f1627188389d99622e8891d0ba5344c92926e2ac97868a46156478558cb44c464ad09b1864d4439232166a85b8c31aa7482f4d7172928a996d38d930c31061ae8592f29a41ca989590b2cc2fc6aa2625642c899420c34ec8591a23a918dd1112ac1f46e9d21422fc55a4a0e226c4c48d1ba718921ae32c959312262cc2dc50a323246e86489b1562ccbf2461d247c5c8ab262354c31c6ab8db)
(br 201
(k 7 20 0x951662c45388929e26c6e8619922265084c8ab35c5685096d27644c6e8fa25632c618e31ba5285f8ab1862565997224a6285e8b91862fc5b8c94646d8839192222dc8688684fa229d8c525636d311072e2504888a8a923a49885994a0e25c8b113138d1d)
(k 8 20 0x28432d0511a2ac8591310b0cf344888ad2621c4d710748c648dd11d2262ac929111ae5f88593122647c9a8e930c41441d2322e474e313136c21c5584c9ae27c6e8c913628430d3b13b2c4324588c313e988598d72765386e88d2dc5e4b891129238c6a8e92622c51d0dd1424348b9131aa2ac6d95a2160fa618ad0722f4718b711a2c4648dd2942f49590528636c6e972db84151d156216529131411a22b43893135c648dd1432262c4648dd1665f85f8dd48c44c6789f23e3246e92321c4948c8e926250c5c90530c4d4e31b6ab85e87d0d7226348ac9ba354648a11132b435c6e9492be36d4f09b1864d45995f2862dc30c5129a564648dd0b444471861a762dc6e94a226628528c329e33cbb8db1928c86d882a564ec6e9722262fc6b83896632c4d8e31b63153113113b2e4559371d24a4588e3475ab))))))
(br 87
(k 8 30 0x1962b42fcc3156534948d118a19e74883a0a14a478b31791962cd0d0ab42c2b45596e22632c5690721a6b88e9132169b8db12323a7186b8509963144651311305f30cbf0ad2dc294b30bf23c4c46192321644c5988f1ae4185e89918a1665688919e16e688a12463285f8c51d2558919b6246474e36dc50c6b89b2564a46891311e24c468bd08d30c748a715a21a5886598a15a5b84d8499865f862a4617a2845f9661ae3a45b95636c26c919c6c386b91916611a5e8c50c52ac6a8d116220a6186b8cb4c42cd2308d38c4dcdb08391a5b8888d521a2cc628ad19641c8c97eb782fcab1aa32c828cf1d20bf44d071054342fcb30c542c2acb70bd10617a898cb35c48cdb1c6ab8869ba21a234a693725e414859231ba6485b8cb16636cb9)
(br 27
(br 109
(k 2 2 0x508b9)
(br 113
(k 3 6 0x928ad16226c9a8dd)
(br 183
(k 6 14 0x2cc35d0b1864c46e923087256828658c329474898a3217e2ac6a8c344c41c8b90521648d1d0a510e30c888d11aa3a46e8d21960e2828dd29a4bcb9)
(k 8 20 0xc31aa2dc5994f156186898dd11335c478ad0dd19e2cce90b91ae42d2512b20a50c8890722665844ccb2561965c8b71ba2621668997e4ec2e4ab11348c2f46498a19eaf85991d24644c6a8dd42c4a43a4ab1a24341683492a4c44c56114a2e46a986d58839132462ac6e88394a172598659ae16e8286e8d7166504838d542c42c32d172262e46490530c444618bf1964145b90715a2266a889850a3a958598cf3a41c46a94318a2b465a4a1ae44d0d061a262ccb91bad88a191314229c958ad135286658b3246226465290d72262e48c8b110e414ab1192dc6e8678ab1ba748678b11923750d6ac2ac628b3142324538bf16e226658ad05897e6a8678ab3a432c8991e22635d0d1050c344cb91bacc85090515635c419130e92cc2dc41a3232432c4d8ab1665f8dd2462224647491f216414c361d57))))
(k 8 22 0x408b115620c028c911213635c8c92a27635c448bd65430c6888f1562c4b71ba17e30c41cb71f422255a262263146b94e1ae508588d72b4232888cf1962dcac8ad1c6374a50d523230c898db2e42b4588ab1ba2846b8b918a465311531d230c2dd0b29a1865293b24638d1d0e918a0d2408a700a1041a4951a220c508c90c32c46e88915a2262cc8685ea0a1648585111220c3286b95a314508c91ba3e8918c3226284718dd2942f48b861a1633c41d7716e36c64a3220a29a8b8db1ba5c88888d15620e718e92a228444d0d0e347ccb864a3222e5c874a561726d8c54c430c9d8e90a22a667874a6e20e919050c542c948e3475db)))))))
(br 162
(br 109
(k 3 5 0x15e508839532e4988ab)
(br 171
(br 60
(k 7 20 0x8e9191d22328891f2624a48b8b90d71a24c5130b0a169284348c99e5082ccab2fc434c910b41445c898e9105434648d732c2645b91f13e4d4588c519245c828812162ac52a461aa2464c8b719625e44ce9055a32468d1192196828b130c42cdd1252224c45892f1ae17e4693518a374e3)
(br 90
(k 7 29 0x123604a68cf14a4f4bc8ab25e35c4a50b20e409491194c446591192286b09552e2161465411d22c4688274bf10e23430c9f19e2bc30c9512629409d30cbf1a42b8619022ac478991aa29c588ad1d22dc44cd11928884accb2862466190b41454c5590b0cb35c6051d2624ec889134346e84bd31162374e3)
(br 195
(k 8 31 0x44cc32b64d4a390d22e2dc5e841996354679070cf4dc5892f1374ec958679421964ad0509d97e4689b9052ac54cc9119504192598b748c48cdd12919e354868bd0b348c649051423750b0b111a3146e9c623a1062b632d1346433d3725e4ec9594124632432c95a0a20a5082649498633c2b93715a4ac978d52344448295625644d0d10d37419e748c5246284649051aa3750b16118a7184a17e17e618d52824bc9b8b1256414414e31131c69181265f9aa2cc918cf2845b85888c9051ae6191a20a30c6b9562268685288c986648528679d235d0b0e93749d0cf0a12cc8b8a71aa4142ccb725648c688c917244c232828c90b9354678b732c24c5c8ab1ba2ccbf10b222414918ab25e354464e91926186e8c538c19)
(br 36
(k 6 21 0x22e4749792b20a232858d51962b45c865a7a4ec9b89192b47c33d0710b20e5982cd112c2284858d114a23a6b937196898529d221644c8e8d7434434dd0b114a374e3)
(br 18
(k 8 26 0x1861045b87115a3a4658b31362e43253111944c3a4718b91922889190534438cb114d11f30c658c520e2cc7197e0fa2b44694216632c89a1a23242c929071724ac6a8618d744c6594d0c3144415551054f4464ad105156468c91192923151d0a5156748588a538c2b44694223a44c6ba1ade8749ba23a464388ad29226ab093124a2c46e889a1a11f2fc868e915a8886a9c626220a888991c62b49b8dd35c2326185f966414d10ad19220c8691d32c5846592513235456942d58464ab1372fc9185296e1aa5088d2823246e88690b41433c6a8b719235c8e9962322646a8cb1d232482986162374e36644645c84ca0a20ca0841a165f442c898c52ac33c6a905282aa84c511234464569423a432c898ad20a868629c61d26e8868dd1124d4628a10e2204718d532581)
(k 8 23 0x528c516629c478ad16e354254e9142232414cb1921ae2dd0d0b31964349a90511e2acbf0a11a22c49894d1862ccb91051072cc538bd1621665f840a22196898ad0ad2222dcab1131ae478618cb20a4d4d511920a5c8289d213620a6b91317286b7a21a6e85f9231722dc2fcb3105284478a69aa13632d070cb57c415372822226486a95613630d3b0b718a284648b142c444e91ba1661926591317286b5628215a888a12b24d4465290a1234b88679a22c4172a18ab216828529d232435c4d9132322e50d10d3744448b88898637489a62c685f8898b742c44d0722e2e4508b110b35474889a1a21a648dd10b4144648390d20a2b4cb0990cb2fc558d51d232482986c0865907222494e3))))))
(br 183
(br 60
(k 8 29 0x658445192f49b8c517225e4a541102344468a11133548f9311622aa444c31374ec8b86190b41419e6b88f14e2c52b0cf48c4ac9190b1d25b8c911122623c408d72322c45592b1725f8dd1070fa0c6528dd136718222858929d24f49d96d18a4d4b511148c4951d22e4dc588a106ba1644c598d10cf4c48b8b94642ac8c89da8620e858c3246828c911318647c838cb23233c958c926a5f8dd125222324829171ba71b9e2323a46b8749662e4568c5102216468a10d72265583d98623220e858c329a82862a462c44445687d34444d3111918a8b8c908f2323149b92b19e2dc5590715a32c6497e374224928c51ba7189213642c264d727644d0d)
(br 90
(k 8 26 0x246474618e91ba232868c522e2322328b91123e4c45990718a6582fd5f23243462937166222988a11a23751311910219e888a124644c588dd42c4bc468c538c56494840a0a504a6925186144b890b23a19633c858b318a508b109a9aa234629c62e2748748bf21633c6194122e17e9d8c920a15f2fd234442dc16e65a0a314468b119e68b9e19e2c2898e921a45c6487496e0d74444c4d51d26185c8cf1232fc688dd18c1c450c6325e2325b91711120a3a5350a52242249b0712cc8399620e434c51072b648c868cf282282598a118a3750b14138c4912f252474ad89b29e166958959062ac35d1328e45c8f886a763246e93710523c4f8a707b2264dc929190d733c4990d186314649961a2918748dd28e474568c51565b848cc3166136838c52fc32c508b138c67)
(br 180
(br 78
(k 6 18 0x838d70d7414658a122e4342886f0b92dc35c8d22615a918e3192105434928d11c644c6a98620e186898cb26a41430cb915638c6b8ad2fc3a4dd)
(br 12
(k 6 17 0x504bd0ab2dc5c8d51a22346289b0d7284314c922619e2846488c9ae2dccb0d148c2dc898b90ea3144689f17a2c4558d72fc344435111ae3145c9170bf32c47cc91aa3a4c313d142374e3)
(k 8 23 0x11f24620a6190b2824c49b9131aa0e27485c88311a3144ca0e3244f4e31192842c47495a23238d170c920a868749ba1560a532d050bf44c47d3722e20a868689362266e8a119231420e5b8d548c374589c610735c598b11aa3750b61c50c9a85ca3248c5b88d1362323a4ab22624a718749ba2464948e8e34dc2cc44cc325638c2b4cb1365f871919285ab1411054648594d1862329291d1d25c4948e322617e44c5590b1d238c64a22226988719421d232cad1191c68b88e90b2262b50d0e9375cf029232414918650fa2f48b90d09b246618988c32dc2dd411423246e88995611f22e4bcc32342dca18c32263746310d314504b8859a0e284748d51623750b0b111a284e30ac3448c93121a2f4648dd1622acb891d105504494e90bf20a2265585590e32485a221627187190d28467)))
(br 195
(br 36
(k 6 21 0xcb23e45c35d0b2b24c447c95a1a196888bf1364a42f51310b474a6889a4621a1945f8c930c474ab1ba20e374e90a10b32fca68ab2469288890720a374e3)
(k 8 22 0x414cb0cb444618e30c344c9488293223c38cd50c52325251d1d218a2c45092329a9282050b1624447497a2223a4ad0c51c62dc67a2e2221926592b226868af94124633c828e3186558749ba142166828b11c62344344698614e464bd08d1865b8718a5324172498b713e33c4d8c32fc33c718c31722dc749561d26e83225e2b46a91120e44c748619a208e6588286a9864acbf0a532426c629c61d26e8588c91562e46b9424e82988c90626264864a461aa8985f9262264148c92314e3185f9362262328292328433c4091a1d24448295621a6e85b867a0e2cc588e91aa3750b161136374589c6232434618344c3414898618ab106918869ba1866486a942186354bf08f1aa718629052322b45b8c932c1910522231430cbf15630a89889ae22e2468529921d26e8628c348c3a46e88d18635cd11112824dc978c92469885589597e928468c538c2cc898ad17235ca12740d))
(br 36
(k 6 17 0x134cf17a0c6658c51362b42e51d1861669183e96e20a4686b8c3232868619922461626189f1562dc648509962e4568c52fc434dd0c524a374e3)
(br 18
(k 8 18 0x19e5591120a2c468882a0e15a6583e94215a4148d0d71867187199211f444838cb0cb26c568e32fc44c35d1919e16e918a11c62222acc311932c2ac658a19ae38ca68c341432cc91131864a4888ab10735c568e32fdcf0c31921f4568b913628489a1a1d26e85050b10b4146189b0d148c35d130b14dc6588f992156444839132fc434dd12f22248c92a621627188687d24a2b4a119c464144b08cf16255891a22162468cb1921967188ca0e2322e50507d15a5086191323a126888ad1c65f85f9051423250d0e93740d)
(k 7 26 0x20c33ca11aa2ac2acbd1622325c85e98a0ca1725596e216469310d744c216838d722632c9890e19e2cc9b10530c33c558839a244d230b332432c4684d99e2f46b93513e2c42ccab18a3241ec5991f30cbf10d3742cc6188f1aa2c4538ad24a3a4629312264dc918748c324641462956166aa89b0c332c2b4679421864748d19217213e618ad1ae26c89a1a0fa30c5988f13e186558889ae2b4bf10d3742b0a511a354e3)))))))
(br 195
(br 36
(k 7 23 0x16648c3a4c32563145c8830c545c468a11924344ecbf15637430cd717722e2869a864a563a42951d1664bc449251aa22e4eccf26e2562cd0732c3a422298a3241cad8990d51c45e888a4a4348e8ab2e2232b99370c358456cd114248c6ea260f21d25a8d7112294b889921a2348285996e48c204c511132421a67942354588dd42c2f46488d16a41428941162374e3)
(br 6
(k 8 24 0x444c31aa5544c8b114a33c9786aa6e504465070b911f30d0511120a2ac8d10519e5084d48c9966486188396e3552310d37426433d0716e2c4748d51ba858b089b162374e30979322dc558ad0b941c479131aa166748869ba1866488ca4a166508618ad1aa41c5b97e0c626c629350e2264498ad0bf2dc649961622848e88d2227183218617e6592b1aa286829710cb2da4bc959351362349b9714ec4654116216e3790b0b128435cab0a532433ce90e937413644cbf1ae2ad2510719e9184c4d520e718598a724a4345c88997e374508d73449d)
(br 60
(k 7 24 0x711d2344628950fa2dc589311421025289b1192e446494a7a136468749112b448c829aa1d24148f1ba19644c678b94342e4354cb16e35d251131d22649b8b92e22c4508c920a48d1d0b70b33a4618b1142224678859ae414ab0cb18a50c928b1222374e3)
(k 8 28 0x14316230c44d5514a2cc5b8cf0a53244d90b11124a9188ba823a42e46784d97e4ac5b8c91428c830d1927642cac9292221a2918d5414434dd07d14a234588dd38c2dc475231c62ac958bc99626c9b891a1617e50935111434434858a5324748528e915a2f44687116e32450a321962c4528c32762645e93511a354558469c616285864a9a828749ba128618e91ba186868619ae2864649291d05d4d44453119e2869b88293622e6289da0e2b4cb0bd186354445552522e4478ab1424c49b90d2463446ea262222cc2cce912626c918b71422c46a8dd42c4945884120a7196a14a3a44d9192b6434438659722345e8ab0bf44ca68510cb14a618d70d742c17e44d112cc32ca10bf2c44bc655433423146b94116e4ac9aa6222242cc90bf37441d231430d548c9b92f23a7181bd0712f30c8b9472463747499e22648c959071d24945c8d73449d))))
(br 213
(br 60
(k 8 29 0x1961c45b92b18a0a6898659721ec444ad1133a49b88c92319644d0713512b1d2525192be9486592b1d26a8a191323c4447495623e44c748c94ec21cb88950fa5042884c8e22346a8a120a48c648b142c6e84d865986142528d71ba4148e9c60bf2268895f2924a48594126233c558949d22829a8748528ae1944089b11e1c45ca3214344c858992b24ac8e9ae0cb354a106ba3a5049e93526247d371921074ac2dd0b23e3449d8ab246828dd0af8fa35c6e8c513671856186354569712c24746888f102504748a51132ac5c8c527a234509351230bf44c9594120e32c9e8c515a284688b94644bc4650b2566b88e86ba1649458a6e0c332c444e91422c49b90727a2b53119219646461923216828dd1612824445891d1ba718922222dc9793119624ca193b2262e50d)
(br 90
(br 51
(k 6 16 0x10b53c6b91f25e27c35c8b859a16678c91ba25e32d370c319e9d8678c325e2ac6e89f1bc3452312b2163749196e11330c6a8b718a2c44f97e11a26ce3)
(br 36
(k 7 31 0x9592f24a2868f91d22e5341c888a2648c50d070ba1964789f1432645689a9aa2264d861882996af830d112e2504a489519e4ac5692f234628c91621a25b8598889ae284a08d516e8589290b4ec44c6a8cf16e558bb94d20e4d4e911919630c989112b64ec89a1a374504e3)
(k 8 24 0x464c30a1a1a9588e91f4d4a39170a3b5e89865a6e18691823d1907f48c9597e0c350c919471434dc4ad5b18c56ca789597e23291b123162cc61859a4651d5f08f986374a388926c30c8989b99633c6b89b1d2b5841461966504588c91aa45c679230e448c288b126e4146792f1325244a8d115a4ac8691a1866289196e16e3a4588cf2ac47c4451326a284688dd2563a53b09b1112045094911e504748d516218a5b8dd42c3745083911a504589c60b728e59ca78b930c8f886a7626c8392b1d23744ecd710521a2868b91f26210e9b90732c46430cbf22e5cc5088723e2229193711e354b68dd44c35c888c31aa186748b71022c46ea16112234588a138c2b)))
(br 180
(br 78
(k 6 21 0x1068886b8b929a49498ac24ecb89131131d25593728221664867a4619618a47cc31724ec898ab2fc5886185897e6886893b18a41c528d71364ac89862a16468629c609b2fc558b1166314648b92843a4dd)
(k 8 31 0x1351323148c8b715a2165e8a517226c9d91312316e3246a9865c46885684c90b1568891a2c4445411113a432c858c31563544c90d4144f4e30e93744644652323a4ac47c6313617e5b94f12b1bc949470c34ec978444cb45c30d411234dc2b50d1054d42fd131921262dc6a8ad20e4ac8d0e92465589198a102414919111052cc649411628589e9c61d26eb9e17a42c5894118a4c42f93719e21a648872762ac3252310526c8988d1ba24650c898ab2fc2c448c991724bc4bccb1aa3a4a08c930c2948c8ab20e374568bd35c2c4469c6158858c3162264988ad1192942fc5f0de14a468c91ba2164384450b35c2cc6193617e30d1312b0b72fc6488732c2c4e319c494719192842fc4750514a4dc35513162504628bd1922346e8ab11d14a91874a761561426795f1aa504588c922637474a1624a2225e8c51964c44a8c91622e46a8e930c4f4508dd38c19))
(br 0
(k 8 19 0x628a18b941430cc927623e468ab0c542c42ce912344c2cc4193620a524a112309b30c44cb315a23c2dcb90c32acbf11326e2228c9231929884789915a41c658d11074ac989ae21a6e8388c51ba494e312b24633c414c30b717229c4f8ad2fc45cc50b342c3a42fcc32825584c8a532448c658c921c30c6a8b715642c8d08914a718749ba172226838c523a494a689926e32c568dd1c66b8659232263549a8c91c65084a11910e474cb10530c2850b11a4ec558859d22322dc3e8d51962e4bf1191d241c86a621422fc4c4c311a4d88592f20e32c2952b35c246464bf11e47c9b8619a253c508cb44c434dd0d714a494618dd38c49)
(k 8 26 0x1ae45c464c31962c43d94d19e57c718719921c6a093720a246978b711312530c6b95529a48c7192f1364dd431373a450c8295b2621bc4692f2824dc50868a462b6898c947c0f68f9232263a53b1231c62dc6288d17e32d070c327633c83861a622cc89a1a25e4d4294b71d223a839311aa47c9d92324a4a450d170d544c46a5611135c828b119248c5ba161d26e88c86597e2be50d0516626289889a6e142628898d148c4acb70d717e4149790d196838919921d22f464a1622630c8d10d3742dc749170f633c6e8a71132fcab058aaa4146e8c938c49)))))
(br 60
(k 8 22 0x5b9071ae4c49d93720a1ec948d112b2e42dc8f0d71868986b95a22230c5b9aa1432cc6a8b925e4ec67898a6e748dd10b2e245c888dd17e47c9d96123250c989134343544087111114a3545b8c51022e8d107d284868c915a65861864a2241c6e8c502d09a659c60cf42c18a5b98634435d2b14a2e46e8598b941c30c4ca2617e44c8f0d72b430c5b9aa2be2dc67859a6e374e91110e20654446a93117468881125284868c915a6583e91d18635c6e8c512326ce30ac464658bd27a47c8b88ca224a435d2522614a504e90cf4342e4bf11717244c6ba623242ac749134742fc5ba460e2354409592923145c971282232748cf0e94c42dc748ca2c4689862166e8195310a52246e8c538c49)
(br 90
(br 51
(k 6 16 0x6b8cf0631ae658678be19e348559721964d859a4623232c6792321c4686498a27c29c658ab2dc44cbf11317e42c6794127628e9192f1623a4c30a11624bce3)
(k 8 30 0x1662b49d8b71562e46292b1d237430c5ba1a1866b888852a32232648e924a6145990d12b33c54d730cf2fc435552624dc4450732c32c7488397a2642bc57d23354465610bf284478ab1ae344a38dd26e43513111232282618e90c32dc49923292284588d51ba858288a11627185f8c323e4bc68953276314958e91ba1668695b13b35c256cd88fabe4c45988c99e19ead8a1a6e2fcb9888a0e6583887498626cd099129e47c9e93b1964ac9a9610bf224444a52b62329888f15635c5093721a3446ea2623224657c558cf0b31a46486b9128888f16e314408a11aa2c46ea160a22c4509c6158464a512621c4f92f26e494868cf16e41ca693117e286598c523a2ac9186591125e3549d8e930c2fc6b91a2224d45cd611d25648691d26e234628d5142345130439862fc4f8d71232dc449360e21d235c67a22144648b7162354a48a118a858dd04138c49))
(br 180
(br 78
(k 6 16 0x1052cc508d51562165e86f0ab2825b86b91a44c2b52311d2461368986f11a35c4f8b11565f85299216e32c314bf1064ec559131325046487b1aa618508c538c3a4dd)
(k 8 20 0x23a35438d11142464478ad0ab2dc8b88c9960de7490d131095444508c523235c5e90d11733c444e32fc42c888e314a6485286f186112328c917a2345590d21638d050d50e238c38cc31322b42cce90ab2dc8b88b996434314718a532448c8c92b2264346289b29250444cab11335c444e32fc2c45c8c91aa264858e321a8281a0c313233d232322b426ce917220e5b91711732c868a186a98632c958b70cb38cbf10d22238c5299216e0caa18c311a4345590b1c6828561191ae4189193e23c979410d52847185b8c311232c7188353c868478b9156434588bd1c6828c90d747c32c4d8d71862dc5691f2fc670e9374232618889564dc7488ca1a262a084acd717229c6a859a0e8286896221a508898559861426a8ad17217a8397e21a6e88f90d3244644d8529862cc2fcb718a2b46499618a374468a138c19))
(br 0
(br 36
(k 7 20 0x12f2e425e8298645c48d2912543427d370bf47448c7494a20a6b88709ba0a9d841a16232186748c52ac48c084ab23448c354cb21631456942232294c90c31d2354b88419a235c6593711a28486a2621a6e8388c524a374e3)
(br 18
(k 8 23 0x2fc8f8d118a4349b8d719611a838a111138c48d352c2192948888629c68b88391d5047483e8bd15a1864188919e25433ca11928c88685d1421c4408b92c22ac5654d1aa38d050c317a1866492315a5045584ca163a48985c8a713e504558ad2fc3a4b10a538c2e44c88915a6b8288711c6354828b11024684c90514a41c5c913344494868b11aa2344c8b915a508561d26e8618749562f4628cb1c6284568b70b7234648928811621c43e8cb13622446949474444898e32fc2fc5097217e4dc5ca1a0c92cc5f923156196618b92c2132a68d51c6828749ba3388e85994a2245889912a5344653d0891742e43285d20c464ad0ad5542c50d0b11d22dca48952aa26c9a87d5f41c6434c3324434569421862ac8e8d523432c508a51362345590b0a25844c8d529a38d050e93740d)
(k 8 20 0x42c918cf14f2dc9892b12929435d3b0529ae8385b972192478498c344c568a190b26a6a8dd0b71ba748618a19722cc5685996e314898c932c2cc2cd0515620e5e8b10a13148b8afa2619e918b70c323a4682cc61a0a868898c5a864dca788f19666cad92b1ae1865597e14d41444cab17e4c45097221a2fc4399221a6e85619633c9d85e8889666b850a861963785596e2343551310d37464883a4616644c6b97e17e3749191311a325310b70d148c8993b19635474986338388dd18a494e3)))
(br 36
(k 6 23 0x13509350c3289f21622e414c314e2b4588bd18a1bc4148d27618689861b5e186345230b916632cb70899862dc67956166314c914309344c8f93713e35c56cc32822acbf10d3744c4628891ba494e3)
(br 6
(k 7 20 0x106414414650c348c3786b95655441d130ab23c5393710532c45ca111924642c7491715667865992172156898d71865f85288d18a4d4e30e93741ae8890718a354355130a132c32d171113a441450a1a16e6e8658dd2326483889b20e27c498b718a1aa6197e19641c6a9c61288890715a32c508d50ad45c35d0b1d20c312682a1a32444c838cf29a324a090511235c558b92fc62ce30e93749d)
(k 8 23 0x495190bf4f49485fa6a4dca392f09b28446871a8223a828c91ba2329189a99e14a26c6b8dd192234918c54ac25655895a8e57c979171965b8918dd1924153b0d71ba4450b05f929204829590a22cca488c9431352fd112e25049d85991918664862a46222718918c31922347189b17298833d071d28585c8e91c6588749ba15a4642648d17e186899411ba68823d051aa11a7190b18a4d44c92528425038966136628d71d22b4314830e92c45088888d34464859882a8621c899961ae44c558c31c65049b97e0c3414b90e93749d))))))))))))
(br 168
(br 195
(br 90
(br 109
(k 1 0 0x0)
(br 186
(k 5 14 0x8c91121a2a6af89b15620e9b8c908e9968286b8e91aa858619111252f4294e920e89889a4615a718dd)
(br 201
(k 7 19 0x1192224345389b22627c858ab1ae414474cf1ba22624c599052fc91850d1326242c918b71aa3a4c310522641c529c621641c4ad0d2be45ca08c910b2628c8dd0c341430d230bf21632d1d0c32324c4838dd2462fd130c323a414529c6c08528b71d24348291321616632c6a8e930c30c6a97e1aa5c8ab26e20a6b86199e186918dd09b38caf)
(k 8 24 0x2dc618991ba2526b88f15a3542fe619d222635c6790b4942946b8b32e44bc8f886a765cc9b92b20e44ccb0dd15a224e30c317e2946e8619ae23c568d508c986748898d719e42d250c31665c88290d1924ac8391332c2624488138c371131862b49790716e3a43a4d51111115048c93720a2cc8999622e3748293728e35c8f0d72264dc6a92f20a5586a9721367195e10b4a49a96d27a4bc9d886a3e4c48b91d086a2650cbf107216958c910d414345231ba18a2b46e9c6c0844474a5223c8696d22e252ac9070e94bc98889a4a35442d1d11d2269585ba462a650c8990b1d235c30cbf10d0e2598c91052169b8828b70c92cc8f0c348caf08f20a4dc6a90d0be48c4493624a3a46295621a474b90a51174648990721635c598978cb33c64859868a164650513b32a3a452a221869186e3743144d8dd38c49))))
(br 36
(k 7 18 0xcf2763748b90523a2e48986e97e119444868b91aa3a4c30a117e44482907226324cb0c91564c46e91720a24c5c91d2261665f88c85f96e2e46a8e930c41c2b4bf20a2dc62911226324cb06447432ca115644c6b8c920a374918598d720e20c748d51928585f9112322e4658d51d26186e2624dc9d8b71ae2fc898748d530c50c858b341432cc90b319e9186b8e92ac44cdd2bc44c839051ba444e313b2462e4db)
(k 8 21 0xcb26a4c441d13117324a193d1564ac9b8d11b642c32c91a4a0fa508e91131115546da1a14a23c648c51122f45686797e19e868b914236d1913723254c599592464742350d1261aa71a0a1d26e89d84098615a6a88f1564dc5c93112b13742ca189b4342ac2f4bf44c4148594218a6488990719e9188892f20e32c529c61d26e88b94122638c558c925242c555111d216e2269ba1a1ae2fc679232625b4b88c928247450a3223a5048c93516648c48d37252354888ab1c6828749bae789b86893b42c2b49597e50c354659192922f483a0a17e4dd1313119e50889a463242b4e30e9375750b31194c4af83da822325288919e4dc35d0b13741c32c598951621bc5f8a5156828658cf2162c4a10c348c434dd088996374c90c51072b4888dd38d931230b9156578c336c19)))
(br 183
(br 109
(k 3 4 0x27648c988c3)
(br 12
(k 7 18 0x6b96632c618e92622764650d0ab19630c749310a1a0a86b6e1aa48c558e92324c435d3710532c4d86b8c5285930bd2468988c9723241868990720a32c4a8c91725f8989c61d26e88591311a45c658719925048886b8ab1724c489a320ad44c7197e2327489b919434434a791d18638d050e9375a5)
(br 87
(k 6 18 0x2aa2aa8894122e4646489da0a16691874a1629e4c48e96e1aa5c93715625e216829ae0b732c8593b24624c558c333c6e84488138cb5)
(br 90
(k 8 20 0x42ccf20e21c52917083474989131131ae6592317213144c828c92466185c9310b92cc6786ba3a32435d052be1365b9231132164149d8c924661b9e17a474988b71aa5049d8c913b414918b9086a7642c918e930d990d118a5dc8b8871964c4868b723a48c42c748a5246618a197223a48c8388926289b4a1962dc478ad1aa2e4bf1ba18a71842d1317a4446788ba622dc9d889a3a32435c9da0a22e5c8dd0b348c44cbf11121a414858e930c44c618dd38ddb)
(k 8 21 0x1232764c4479371563a4869190889562f45688d2626b88ca262464d85597224630c898e32fc1f48c9051925086b8889864746a92b15a45c6289b20e186988b91d220a42c61a1a15a4c4e308895621c6889198632c50a262162ac9290d0d74646593119215671891a2626c2acb90d718644c718b92fc43482942e786e1d26e82ac659ae2b261855a622e47488e8c32aa35d0d0d7142414619230ab2dc30cc90cb1865f86e23232c5f888a4641c98a261564446490538c3a4dd12401)))))
(br 12
(br 219
(br 109
(k 3 6 0x5c87d17a314988c3)
(br 45
(k 8 21 0x8d22e2468894126e1c6838599422226490b1d229e2228992b27a48ca19311725048ea3227642c918e34143a4dd04ad5b2ee4c45ca324d4a693b2824dc4ed05192226918869ba24644c65a0e1a2284748dd42c3146e88395a7189224617e50d131d24349b907125284858c90d1226474388a1192314568b94644ec859231c6828869baba82ad232163a44150d0ab38c9b8cb2621c66482cccf2842845592344c3a4dd0d70bd44c598c31c62b4bf1191ba254978a12e40d)
(k 8 27 0x8c8e911a434a185f1623446a87b29a4ec8386ba6e33c65955262172508dd11d4142ad230dd32424a898ab11135cbf1232324145e8ab1555045c8d51193a46498614a4c46e9c612345c8e871a0e42c2ad111422169b89ba1a3a450c32d1329e4c4838ad1d28c8838cb0cb2045f8ab2324446a8e34143a4dd091a223a48692b083942142828b71922fccb0bf2464dc988a144c3a4dd08f1862dc2ace9142354648dd42c162988c51ba7185617e32c38d07156444749370b74344449b0e9246858474d52846486488f1d248c5b8ad1728c88e93b14248c5e9591c6828869baba85f8d52623a49e92f2564ec86937216504838a094245c648528ab17a2b44a8b926228464a321ae30c658e34143a4dd19da5)))
(k 7 22 0x6593b26a4a4504ab14a224958d519e232979370bf41c33ca10d5226918558cf1d22850b0869864748c94f41421c6599214a20e989c61563a4dd1352621aea988ca5223cb08d52aa234a08e91194349b85f92341c2cc2351d284444c909326a50c91a0a1d26e8869250b341c5b8e91aa3246ea160b14c4628dd38da50a11062e4db))
(br 27
(k 1 0 0x0)
(br 219
(br 45
(k 8 20 0x898d719641c6a8e914e2b462862a461862acb71921561368997e22641c889c6232414204c31ae2345e8ab18a18a9184696e3244ac2ad132fc4145f9c65785f92f2e43a4dd1172225046490b1d22e49b89ba1a41c48ca111310d4c48e94f2ee15a91867a0e192508b946420e859231c6828749ba1a235c828e314232c44d311052324185b89b1aa414bf13b3242045b874956354688e330c44c618c523a868749ba1ba5cb020e930c6b894a0a4ec30d131aa6bc3152317215a5b8898d72ac648959132fc44cdd1071967195e1289d88ca9e4dcac90726219e8b91d192216828dd0c320e9186197e2322acaa9232864dc6e8e920e8984488114a7188888e9964bc6792b20e2b46a8b72762ac858e91131966b8dd107162144e32bc374749192e4b513118638c629191062e4db)
(br 87
(k 6 25 0x11319e5349e93125648c508a721a11e5f88690b41c648d118a3545c8ad1d22324149b88899e2766491317e3144d9960c624c618ab1d25b96a37441c6a871222718db)
(br 90
(k 7 24 0x26e678a518a354649052be5645b91723a4c4898528a19ae17c4d91332c35c898ab16e438b910d374345230bd2265f8b0889a461563b8bf232294988b71362e46a8e930c45c8990738c1aa528d711e26c9b865a6213635d0d22622633cab0859ae2aa9d89d96e4c4af89f10b33c870d148c24c5997e17e5c8435111252044a49916e314558b91aa3a4c31ba20e324558b320a2c4979c6c08db)
(k 8 25 0x14e4689d9563247188eb16186b68328be192aa8830c34c42ad1913153c48c9b11e4dc464b914f156898919130c32ac7197e2262e4a10ab11138c6592b2266b8619051a2324718ad0c94c44c4688c50824f45690643447861aaa08f20c648fa2464d852a6e2325c838cc3136172a197e172294a108326e2fc42d0517238c569ae15a3a4838e32aa32c50a26c08928a0a3a4dc6a8919b624a9489ba165f464892a223a444d0d059a22494324cb19e48c838db1d214256a32196194648a117e2ac6d8e3414490e937401))))
(k 8 28 0x33c8e8a1192414468ab1c648c3a50b1050d148c8c8b325e42c748e330c5cc618cb25638c569ae1d26e8a792317e38c658a11ba8988291121a3a48c8919562e66b8b310d4ac9b865a0e11a2ac50a162864ac86a9e156132618cb1d241d130c332441c8b90538c3a4dd124010bd09b9ae678cb27627c8f95929e26c588d516e1aa9886599226e8284d8b30f62ac5b89f19e438dd11316e1dc4f8cf57c4346b97248c44c498b32a648cbf15f1552cca090519e2268c8a1a6248cc311722641c529c621a41ca091915f4c457d1d1924dc33c5586b9862dc74a1623e4dc9491919e3444ec9316682868a4616632c6b93120e48c5fa26374204588a538d812d42261294455514d23242d0d1252626a8c9111504a986aa4619e55937088a8620c5691311e32c829ae3742c46a97e112204e30d52e4b52bc26c249191862bcdb))))))
(br 60
(br 109
(k 2 2 0x4142e4a1)
(br 192
(k 6 23 0xc91072863144d89314a3a45b95929e35464a1620e919170d744c6e8498ab2fc2fc749722228283a4b30e23145f8c920a35c688b91aa61845d1921a324828d715a41ccb08d186374a18c526a414e3)
(k 8 26 0x33c959551372866b89ba622e42cc688bd44c4c5250cf324475231ba13624c558b92fc216a9a0a16e17282907131434678c913b35ccb0e9246226948d717e32c1f4988e22c4688749721d26a8c910b414c311126a414898c520e718598c51a22045892f1aa09a8b874a2233c2d53b23e4942e50d0b32844c5231923742ccbf0b3156222679071722b45f92b1ba6b85c90b4144148694d16633c5b93118a4d46484d1ae65889859a5235c3e87117e2dc588d10e92e4174cb0e93546485ca0a618468cb08d2ac6293518b20ea19c6de86b94316e2b29593122e2e40a25ea2620c2dcc91421a2918dd1131565f885a0a22e414898c91ae658355131d235c658c5162344354b91921728298618635c898c538c37)))
(br 36
(br 90
(k 7 30 0x25653caf95916e2fca691d1174ec568d1136444918b315641c6e8949d218650c294e92344648e98a19e2dc5891123a35d0d030d19444478ab17254ca793b2b257c7496d23e6449594927a4744448e9194c4869371ba314688a144c19e41ca08d120a30cd71923542cce918a1aa50861a4618a5b8689623750b09898a718db)
(br 195
(k 7 22 0x22eaf94d16633c9597316e1368397e42ca08db1d2226888354c316e36d2313721645c6da1a24a22638cbf21a41c508db5544ac32d0d216294c905e8e942c478bf0c324632d1312a2466488915a1923a4a506b906196619a217e5c8a146442c8f8a1a5630c6d92316d38c55a0a16e3a4dd)
(br 12
(k 7 20 0x6b9561a29b9550cb0ab30d050e348c868ad18a2462b47d09514a6485596e162388619360e348c8291a1aa33c6d8b128416e558a119632487059a262c46488b91330c35d0515638cbf11f1d26e88c9312c2284448db1662c4b9)
(br 27
(k 6 19 0x14f2864ec6186aa265342fd2316234433c6a8ab4442ace91052866b85f8cb41c4a47496614a234204c51a2354588c91d28585c90b22627c588d7434434dd0b11022946e9c615a48cdb)
(br 222
(k 6 17 0x32c5691315642c538679662dc469230229262cc4f8b11565f85c9b6226718c90b117e18a558d51722dc468c91d214a71986166444618cb21a1568988397e14a718ad35c3a4dd)
(k 8 24 0x22618a30cbf26a45c859051062949794f10e2e4294899423245c4858e94743a4629561962cc5b859a6233d19083a32414a19371965cc569ae2322ac5e90523a2dc469230679962ccbf11d3246d8e311917e2cca394d0bf2ac4c4e3192618558bf24a4dc658a115a6baea22244c65895a0a2265586498a2dc33ce91432226b83a5292cc222598cb41c44d0d10722e414e31b60a62cc8993b23a3a50b0c32264dc8594d28236c82936d58919130db41c858e92821a2888475131c6444bf0cf2be868ac8859ae30c7191d414434c912311217a408409423244a8ad4658d04697e444718af9565f49794110e2cca693d32e4d448d0b0d52163a471a6e246948719920bf4dd0d0d110614a408559121565090d0c92544acb915a8c85c8db25e48c9b8b132a2ac30d0b1c682b262163a4dd))))))
(br 78
(k 8 42 0x44c0bf50d5526a474af94113245cad93b25e1ec6290b30c538ab26e246528ad14132c648b916e35c2fc899374347485988f22e27c538d714a4ac858ab0f64bc2fd071d232c5689196e222648b91428c84d8b918642d050bd0d12cc4ad311962e49d86594244c9184084d99e1bc4689f1ae2f4588ab2fc648264b32761bc588bd14a57c5c92f0f63146b8b7196216828ab1aa50464986b48869ba23e1362cd1311222e6588111a15c528771261ec4c86f11e4149b92f20e21c4bcd70c342c35c9f11329c26ca115a1865c89198a4ac4ecc91a22c41ecb70b73a42c50d1ba20e2568c8b321629488923162196688b71ba678618d716e3a4ab2d4226344a493d1364745c8c530c6a88596e2568385a9d22846490515617e928dd0dd16644d0d1431322b4d70d726e414a191f1d24944650721a324cb61c26e8988894a286619c624a48cdb)
(br 90
(k 7 31 0x2868893725e8594f12628498857a462944d85e91e44c6e8a722e1665f8b118a3245c84d9aa2b448c4d96e252464e910b13641c88a0a1ae2ac4c8b718a11a6a8b11d26184eca528635489898986256ad8b31d222e9294d19e16e286678b34344c4408c532444d5511d504354ad0cf2328399613144c83905186718db)
(br 12
(br 109
(k 3 3 0x18623e578b9)
(k 8 26 0x113123226888529c6504445070ab42c2e49294219e35c898bf4dc38cc91d214119e558950a53442ac811121c4508629921ae30cbf12b2e5190cb23a42c8984c9ae868658b721630c918e34142b4749ba17e4449a91f1662646589b16e33c8e8e921a4bc6490b11f24a43471a6e23a3252b0bf12542d070991aa2b42f46aa0e33c5b8c948c0fa5296d0ca1c46883290231433ca121a324285310c92542f4ad1728c88f9191aa5348393516e26c858c324627a719114143a4dd69443418689a4635ccb96d25e21a9b91d1174d4628618d742c5b831446a1a64898a823a42dc2951117e3144a885a0e32c898e90b72b450a322863445b8b122233c9d8ab18648d0510b3742b41c48d18a284e35a447c958ab1d223a9b9071112cc41d231193144149b1ba1964ed0d1190b32f44d88f18a4dc4c8a510d2ac509231ba89820cd109935c918b721a17a2dd050d7284648dd1aa8582b48d1ba324234c538d87))
(br 180
(br 109
(k 2 2 0x38d23)
(br 87
(k 6 16 0x1111924345090b1ae2dc838e914f0bd4a456867a6e434478b916e8c86790b1863a4ab0cb1d2a088c94309342c61a0a1a22265f8b7156355230c538c38cdd)
(br 192
(k 6 13 0x828cf15310742cd70d723a5989da861429886aa261664748997e1132fd2310d324444918992822c4749051a2324c30c538c3a4dd)
(k 8 25 0xcf10b35c9888316644c659230ad2262ac6b97e1ae508c9062a46464988b920a324c310b3742dc688bf14e4c442d131aa2b45c8b31d220a65865a2e1ae32c67a0e284648dd10b2263748289f1ae8682fd3b21632419e5f8c91ae9586aa262164449593b2823a4ab12528454c678bf1aa918859bad8b9e19e2cc5b93b28226c828cb24619e2c45e8ab1ae5f8869423242fc464ab17235474905192618859bacc8389c617a2fcaf92309930c9b8d116e45c464cb1172c442d410713a432c618b14146485b8cf1928688c9422166e89a9c6d58828539021865f8d52265043452311e246598a09052225589291917e9b8a119221633c6489f10e2ac6ba1a2166e8e361c32c204c313620e9b96111e35450cb90c31668988594232444cab1373a4414678c910e2ad0d13538c50c8888c98641c718ad196284d70e9375bd))))
(k 7 19 0x689130c33a4478d51c632433c5b996156232889ae1624d859a0e22230c898d515638cbf05ba325c83e8ad11a2e4a1058a3a44c5ca1a0d142c558b92b641c918e34143a4dd0ad18148cdb1171172fc9b92510b41c57ca18c510e5cc85955156898718c314a4746da46252324679370ad35c2f4b311e19e5f8b91428c8588659422fc42d1d1562e4898db4342e45252b18622e6d8ab24638d050e937587))))))))))))
(br 201
(br 33
(br 87
(br 115
(k 1 0 0x0)
(br 150
(k 8 24 0x16635c718db0b918a30cab1921d2678388c318a41c9b8e31b6264a18cf32c2ac748b91ae4dc719431b61c8598cb18638cad8870c5232234618b92ac24d4306336c4711313236c928e326c48c6d8c31c65b89290d1623545e8c5186186648a995648c4689342c284828b72462c4498c3344354748b3136444498bd1623445c853986276648dd0c31965f89da0a2a62ad230cb50c2e2294ada262c45e95318a48c478c311a2ac49a162863445f8b115a2e4388bd226314d70cb1d2294a98b91ba30c6896e2d656ce30ab36c1907b16620c6a8b92a624c1c90b2864dc2544c88727620c3d8ad07230ccf0cf23444c9597e48c48c9b0e9186558598cb22650c5c8c535c45cc79531865b8839c636cb5)
(k 8 28 0x57c15692a46504554b6961192505111262cc868e90c92464c44a94f28644c5ca322164eca78b32262353712313650c4188d23e2465f907166828a094f2be4dc648b727623a8293527a47c9784d8cf13e5989ba26234569421d26e8ac93b2563a483886aaa2be988378ab35c5f9130ab1aa918b90d11962cc628a517244d3710d374310cf0cf44c439532d627c4dc63172192988392b64ec20c7b0e924c55853ccb30c324c51ba2160f62accf1062f4628b135c35d231132464d88d0c31aa5f8658e91865b96a0d72ac6e8c3183216658838c317e444b30bf1962cd1307510b4646198a11a2ac9d9d218a56c5f8cb22622259a1a13618a4193713e42c468bf24641442c918c517e618be1ae2fc6591325e10e5994230642c918bd18a30c30d131352565f89191318a4c4a149442c8b91f23253c889131ba2fc918b350c30c479232dd5710524625e359531112ace30ab0e348cdb)))
(br 60
(br 115
(k 1 0 0x0)
(br 192
(k 8 35 0x23222e749231ae192b6865a6e37445cc520e2cc1969489dabe4dc628dd256898af9192924bc8889f1622dc4acb34342cd430b310d18a45c9d9134747488993b30c4792325e29418a28525091986434409821bc838cb0ab23ca19ae3750b0870d72acb590538c2cc748a517229c6b9051ba2fc4986a8ab48c5048c92317e3248298624a4c48b898a824dc8c833d11132898c91ae6584d96b31630c6b9c69f8869311862e4db11110630c4695f28e5ac6293d22e47ca793525247498888a7644c568c91aa2fca9889a562e432c9a95f222828dd06a9968389d90b2dc32c558b927642c689d215613250cd71ba41d2312b23250c4d9131a22c50d1c61c630c354b936d0f)
(br 222
(k 8 22 0x2324dc828cb0d14ac918bf1723743a4c50d741c598618cb2765b4629371ba89891aa61564eca992f2924445b8959668688992b26a48c59a862e64a4979170de54c498e9186464af89590728e26e628e922e8e8dd0d519e2dc6284a9562fe618dd48c30c5089b96689a161567184c4a0a76474438b92863748288897e54c6b86ba4619626c748dd2324c453a260661aa918ab2b65aca99052163a4c30cb2d671a7e09b33c5991d14a0b3156859ae2165b88590e1bc3555317e24a9185b97210b26c598a51022e4628a717a4c513071161204749411624c4a98d1172414c311d0cb26cb59c69686192d13b20c8b84d972464599b62461ae50d0b0c34bc838c915a24a6a8b70d72862e46e8c3414564838b71aa584948ad1ba44c98a761ae50c31d3b24654c3e9291023545f90744432c9d9191312ac858d13a426c8991d18a2dc8ca1a16630c5c9b638d0f)
(k 8 22 0xb908ea2e748dd17e48c444d70cb26c475071662924c49e92b27648c9b8dd44c13644d2b2924bc888b71192cd0d06a8cf32c8892b26a48c59a860c54dc9a89328e3a46891719650c9793b11929419c97833d371f4839ae37435c6e8c348c37491a268585589bab632ce3055a4619295897ada136a195313e29cb593b1262dc474748ab1268586b9131aa2cc858e930c14a30d13172534a08aa9114ec648d732c26cb58cb38d3f05ca8230cdb0afa16256598b713b32c2dc6b8b14c450cb917e24a918444cf232204628b914a56c5e8a71ae4ec98a262b2494948c50e25045893117e3445c90530c30c4d8d72d632ce30c336d2d))))
(br 99
(br 180
(k 7 25 0x4ec4d8419ae20a6191723e2325c9431922fc6e861a461ba30d130b32465b8e708c88d22e14cab17a2fc5c8c51432cc35ca70cb1f42849b0b11aa33c710e944442c659a230c2cc6589b44c1366596e1862166b90748d0f11338c1913136c67)
(k 8 31 0x12311e1a4198871122948c8538de3144a8ad0c31ae29c5295655435c830d72844653113744c5c8c90ab2fc6e86592b16650c6488724630c354678c344c2ac888cb1aa2dc6ea1638c6da1e128e734a034ed82944490b18647c678419664c4186558a1196276528829ae47cc10a150c648bf1ba18237461a4614a37461a261ae718db00473aae23a25e6b8b927a4ec98885a823a486882a0e47c41c3550b20a9b86ba862565f8c91ba1863745fa4614237461a261ae7188f90d11d46435d2b11f256a788d10b4dca19310ab48c414e3067a46898c90ab11135cbf0bf2e450cdd5442ac528dd1a22cc32c5988335c464870b320a4645e97230c32c4d8c344c30c42cd71ba41c49a4638d0f1b639c1904745590d23245c539051a21566186f19229420cb90a135c2e46b9132fc0155c434dd1ce6047f))
(br 192
(k 8 27 0x19e2326586b84d98654c748d11ba8588ca260c92cc6b98a1864ad350cb22633c618930cb26c4f8a709b35ca98859354ed3f11a1ae4ec8995926e47c47cd51721728b93108ca568e86199237427665a0aa88658899861729595b2a63a46890d11d41435d1126221635c5c8dd20e3a53b11a8784d8cb50c33c54cc348c32c26cc32fc42c688a71ba3a49796e39c42c324b310b35c679530cb1ae9588b8b350c4acb912b4c432cb712b2fc1966a8c344c2324dd131374eca096d129564294ab2622568e8629921ae32d050c32565f8b91baa88554cb1662e46b86b8e930c5f9530cf1362cc61a269f88e8d713627c588c915621c528b916e21a3148c8b722261865a0a186a98498b316e54c528d11d23750b43c374618ab48c738fe15630c6597929a2cc5290538cb504ec3a4c314a1426b9171aa2e4a185597e20e918e30c344c6e8675a473aae5448781a0fe6d819)
(br 135
(k 7 24 0x8e8479ae2ac439352260ee3d8830b310e388b90cb26c4f8859861863a4c511a1864acbf0c315a35483a46232374538e92dc738559131664bc8b8e92221728e8b711116e2ac59986256a989d8d716e54c528dd1d28585f8dd20e918e71fdbd1c636cb5)
(br 115
(k 1 0 0x0)
(br 150
(k 7 27 0x8e87b15654c4989b2622e41c835d0b30c35d3b1135cc33c830cb09930c7108998635cc511a12632d430ab186918658c32fc32c5f9232dc18c4d86e8d726e51d0b1135acad9530c348c44d4f10b1ae9d88ca6226e32d431432e41951d0cb186388618e9314468658c32fc32c5f9231a25bb7a13650ce30e911e29c658b911a26c4ecd70cf2fc32d430cb2dca9835c679965043d9530cb2cc558dd42c2fc6e90748c474619c63f96a36c06819)
(br 180
(k 1 0 0x0)
(br 63
(br 24
(k 8 20 0x6193b1d241c3e90d19626ca183a51d42c285130e337444c4d8ab2fc32c6197219e32c568b327629c828c90cf2945ca5618642c5985f9362e4a18a506197e45c9d90b11a898dd1131ba918619c69f89d8b319642c6e8e335c23a8292529e464aa93126e0766b8b92261961ae7192b2fc4645590514a3245c9061c642c5b8ab252918749ba22638c33ccb2a61c6a18ab29e14a9589b9724ec30c508e335c294e90c311357c2fd372469286b90b162234648b74341ae658c31c6828719050fa45cdd55da50c31664c48e837996196418619362e430c9597e17e30d2314318632c444b335c32c4d8ab1867196a1562e4db)
(k 8 22 0x55861a324c4aa88d14219e9b8419ae44c44cbf0a532442c61a4614a7184d87498650c5b88294a1865c86188335c898599132fc42c61a4618671aae374011431862cc33d1d26220c53c1f51332c0cc9b0c32e430c9597e16e2fd230859362cc5688113223c659ae19626c294ab186718354cb192256678c30cb4148b8bf16e166a195311318635c9b8bf9d24bc6ea1618635c528dd16e9189a92925e3a486917161464a09372864ac648dd20a54c26c618a51d23750b0d71ba91a7e2ae27eb59c6de96a00230cdb))
(br 109
(k 2 2 0x91905)
(br 90
(k 8 22 0x1312762166b91d22623244ccf0c33246e8978c310b35c8f8659aa1728686591e27c464cf0c33246eaae19633c434c316620d050630cb4649594f27626c6b88b89b10e30c8593b14e3886b8c331432c678de2353f09310b32d4309315637456a461961366197e1962fc9196e1962166b8b91361d26189f11318637885ad6126679530d719e9d88989b20c44c618b91ba2b44d8e211330c6b98a23426e65a8619e30d230cb1865f86592317e5b8c59132b64ac9b8b92d654c9d8a708f26cb99232860cb15a8c90735c136618d7314468658c32fc48c538bf2dd3f6f420e4d91f22632ce3)
(k 8 24 0x23a4ac32d3b19e5649895526e44c64861a4623a718598c31c66b85c8d72fc24cdd06450c858e920e434464a111e3545c88d0cb4dc475310a144c3446ba46196648959132fc35cdd1c611e57c8f90726e314a990b16e1925986590623420ca128623a4eccf226186918dd09b1562ccbf08f19630cd701938d5700418a8e882a7650c988659922e432d3711944c4acbf1ba15630d230dd16630cd70c30cf4649b89b11d4c4465130b92fc4dcc90bf3742ac61a4616630c988b91ba6b8320ab32c42cc31924148890d1722349d85396e1964d865a862764ac8e99e44c6e844c9b1965f86e90b1869185989b2462fc619aeab88e91338ddb))))))))))))
(br 150
(br 12
(k 8 29 0x344508c92a62ac44c6a97e48c6283596e276a19050b342c48c5f8c51d247c5398610e2945084d10b1f465c9517223c4486a93622e568c509b2dc284988a5045204449562321863889b2fccb10536c284888bd2622b4838b113e4bc919ae20a48c6d9c62261132ad192a65ac9e94329a2b474889a52232688b30b32e4196898bf2869b92f15347c2b52311f4146e84dccf13648c498e941c2166a8cb28623c5993717245c6291949419e65931192216618b117e2348c94f18a1665692f10b41c5c8b71ba868829b60ab32c888679662f44d92335c26c4092f1261744787511a7185639caf)
(br 90
(br 109
(k 1 0 0x0)
(br 21
(br 115
(k 1 0 0x0)
(br 87
(k 7 21 0x2cc618cb2c20d4869070b32fc4c45f91e166ad8ad90220e5c8899561662dc948931562646a94a11732c619131722f832cab17e2e45692f126448dd11913b32c5691d1262345b8c333c32c8c8d72c227c9892f20e47c6e89b17e9b8948d118a41c568dd48c56ce3)
(k 8 25 0xd70ab21c4bcb31261dca395323e27c83861936196a192b0c320433cd50c32e42ac8f0cb29c216658d511a26c6489f4dc37461a4625629cb70cb1865f8658948ab44c629352b654c504e90c341430d1906a98641c929472a64bc91a860de32c2cca11a22c4a08dd42c2cc50935246414858cf2823445c8d7162958f223a41c829c60cb18a898e916635cad8a4ada1868286b8c3464a98414c320e5249792350c24c618ab1664d4688b12823750b13b2823445c8d72622c52b0b321624c2ccab17223a3546289916e618619d223a41c8590516e3246188e99e1366b91f32c7f0d70c34ec7488699641c8f862a2e59c24c770b354c415432561864084d8cf35430cb90cf2164f89594313651c6e89915a41c9789f23c32c528d729c3545093111a4bc6889f4dc30d2312b1d23745396e1961026192312a2c4bf19c4949196b38dbd)))
(br 222
(k 8 34 0x35c21c658d744cdf96b0d74ec30c530d7166224470b34bc30c6307741c378889062764984ca2e186a391f0cb4ac21d530d750c4749f1131862cc4f93b23a67895889166478558d729c4ec988d74dc35d230cb09b4346e8e91a248c5396e1362cc26cc32fc7389d89b996294a18e709b30c6a8659722769491d0e72768692307d23a2e4509311a239d130cb0cb4ac918dd54c35c3e838a1a354959252da284a48258de314a08d116237473a163c8598bf16e48c3544c8b730c2ac6190616e74826cd515618a8e8b91922dc42c899531566185c9ae1aa9899639c7f0630f633c11c930de19661830c472525984488118a558dd0b7186988a18d114e3745988d18a26c831721962ac6288335c31461a4619623a6792f1569b8658b31862c4bf1ce5788e9250ab48ce3)
(k 7 17 0xab18632c5b8919131864d45b99e112a78dd13711144c6b94111e584688a12cc2cc898d720e354918631ba2088b8831262cc619131d2142928d11bab6844ccb102354618b31562246e94a04da868891926e35ca0a6220a718839371562fc6292925e38ca6a3a1965c8e7))))
(br 21
(br 87
(k 7 25 0x294226529562b45f88d1421568285f97a344588358ab0f62ccc30bf48c6e842d131862cc8e8e91ba2b44699e0a648c6189311e5b8509191362cc32d1121a4c4538d10e26b88292338c41c1ec838cb15a3151326a1567488f11754c6e8898cf43441d050cf46430c65a86196142678c92863145894d1269588688f192598378cf1862343d8b31268586590b09b932559ae1862ac748dd2dc414919c62489d9b61961ba558b31b65c8e7)
(br 18
(k 1 0 0x0)
(br 6
(k 1 0 0x0)
(br 60
(k 8 30 0xcb186af8e9166186a188ba1a4ac32c688a124654c959371ba5653511d1d294861a0a29e6d8e708d136718558e91b630c978e32464d4b70e31362cc659ae1ae33c32cc32563449795328639c508db4642644d8d124a434508db1ce6288c92522230c4f92b21a1ec8e9071aa23c4986196e37473a161862ac919612524d46b95b18a4645993711e60c8290d0658d52764f49290d1ae558ad0fa1c4474444a557ca486a942314689311ce898658d52e432c5c9312b64644ec9b1ae3145889f25e414738b765c29c354cb24a30c978b31ce2dd6d0a51725ac5992323a30c930829862cc8394928e4bc918e750c48d5309b186294a19c61ae284648b111e2944f8931ce2dc8e85598635435d292823750b0b70c526c988c91621a2598e915a29c928e74ac30c5c8e736dbd)
(k 6 15 0xa533c558a71622dc8584d8cf2cc5c88990b35c26c6284d1ae2b43e8b7172324cb0cb2d67185c9b61b632c5e8ab1d212a6a89910248c2cc4d8ab16e3d84c91d33c264a51c6618e7)))))
(k 8 29 0x1132cd0b0e229c7492b18a2dca093112613644cd10d74ec33cb10ad3546486a8b32fc35d5305596e5c85f88999e4186b89b0ab2946887d0e222e568bf18a2e44ecb7262324cb0889ae918748d5081584a0931192196528b11a22265c90530c7388e96b13635ce30c31726d8f218645c8591317a1926288f16e1bc838a715a234918478c32fc4986289b17e23c888b72ac33ce91ba0ca2845f96614215a8892521a3448e9311621c4d710513548ce30ab166374b913b36c32c44cc324a234a68659aa14a8b8a724624c32c8f0cb2649784995a41c33ce91ba11a1d26198a20a284648c52cc32c2ac6291144c6188d16624d0b09b1962265592335c2a6659432461f4858c32dc414919c62626d8598ab1b65c89239caf))))
(br 21
(br 115
(k 1 0 0x0)
(br 135
(br 63
(br 113
(k 1 0 0x0)
(br 109
(k 3 4 0x16e30c468b3)
(br 192
(k 6 15 0x18a32c598599725ac868659362ac4c4e90b32168e89892b2fc204988a11a229d130c31569186b9171ba186858889663a450d191562565c89d8869964ad3113b13b32d1d129262474508d144c30c55a465a80d)
(k 8 28 0x17305fa3a898c526a2dc4f9170ab48c32d190cf1dc48c678bd1625048894d17e56d670c319648c6312335c534919262cc4c49d91324645d4313b54c26c65a561962ac748dd42c33c6192521a444419732b64bc2ad3b11a3145b86192627c8b8d716618632d430cb0f641d050b34aca986b8c31ba8586b8dd20e2dd230c42cc5592521a44c5f8b91ae1022dc6a98622635c618c916e2e4449963c88c9291d22229d894a1a23e8292f0ee27c8b865a561968e9530c314a3750b0d71ba41d232d42b4958cb22629c2f4b31720cb4148b97e10d2ccd709348c32c4d96b17a31459853a262e4918ab2a62948c90b30c2cc5590d2262fc5c8d708116e354c30691ae30c648b7172658f21962cc3546590b30c294ab0d74745c8618a11a22f5130d71ba41d232d5bd))))
(br 60
(k 8 23 0xa70b92cc4d94311e5ac858cf24a1666b87485c88f2cd1d13718a5cca791f20e2e4b58a71364387b0b319629c6294717a4ec478d544c42c9f0b32225f92312f0873a45b8cf22220c4996b2a648c32cbf20a4ec869562761a23d888a6233c5991316e464a990b30c4c4678949d246441488966434928858679966b85c8b74742cd5317e0fa3445091d262899230e910e35ca992317e2265c8b12ac44c6b8bf15654c629191a22e45b986de84d8dd0f618c8f88328629c4c4b30e944c54cd71132862e48b8d54944652b21a1aa5f885a0a156918948bf1192ac5b8d530c2dc445432324ac64867a0a44c1122ea6a31446461a1622256996c08598c318a6d8e3)
(k 8 23 0x12322626c8c86591121aa185e98a1665b84d8b34ac186929191a23750b09b18648ca195b1961665b861a0a54c26c59a561ae32c6e93b18685b7a28648c9591312b49448c898c624a3446e89f11e8585598a20a48c9b1d218a44c918e94758110d0d130c598e923256c628cb0b32dc8285b8b34ac444928c516e30c9d8d11ba858320ab42c8996b13e286618dd19e51c4bc858e94ec2cd1f0cb19e8b842ce92864348286ba2227c8e88391123a3a53b0cb47c32c67a2ede861aa62264bca193720e54c8f93b0b33a4828dd0b318686b02186445310d716233d2b0e91ba30cb70cb08130cbf0ab18635d232d4718db)))
(br 180
(br 109
(k 2 2 0x1fd23)
(br 113
(k 3 5 0x45cab18635c44d6b)
(br 60
(k 6 16 0x748b0a2648c494d52b623265891a525049b8c91ba19644d070cb414868898b325e30c4994328e45c30c55a761ae918b116e8588c867a6e414988a716e3245f92524644d2b)
(k 8 21 0x8c91f2a6314a38d727a5242dd051ba22e9293712541c47d2913527641c989551924dc628d7246958b30d7262868989492823548691126e23e9190750c51c2fd5f2924f423a6a92b32e5ac599194dc3552314750c628dd44c2b24a4d72923248294126a2aa3453b0f62b2628931d21ae8688c84c98a35c6194d29218aa0911276156748b14746ea1608d44c9588e9d248c44cc326a226a1865a3e2cc2fc9198b29a4d48b94119247cb595b44450d0d12921a51c9791f24630d0506b8cb4dca494128e4ac35d2f0e91ba9d889a468584691d21614e8c8bd19e2e432d1728223282867a0e19e2fd2b1922565b8389d23743244d8ab43426c9794f23e4eca9882a564dc27c8c9421d2a085ea8616e35d231923742ac658b32fcc706467))))
(br 159
(br 192
(k 7 44 0x2c2898b32ac4c87d2ee2c45094d2da4f48b94929e5646494123e2b232c8b91f2c224a9aa764bcb588895925e688c52b62946b9372a62dc8390509b8cb4650b2522e46e832d134c4504a79d223a19e6590b1ae8688c91715b4c48594f2b23754309b1564dc6e96b20a7186b90d17e32c859232264952b12336c79)
(br 109
(k 3 3 0xf22325c8ab)
(br 60
(k 8 39 0x4c444c2fc919772da5cc5c95645c6b94f0e21ac6591f11e2dd192b223aa494d13b504354a111956cb592f1924dc9495320e3a46e891a0a18a32c838e91ba858678b318a42c6ba1a19619645cc32161aa91a8625e24a5591720e1ac659c61962cc9290b1131bc9b8a728633c6b92317e9589194926253c8f891aaa3a4948e314a4bc62886a6e2dc38d410e341c48cc91ba1a282844cc316e8c86591135c4c4929192824156d1232324989188e9c632c6e90d172a986b864996ad88c8559865986a9071d22c4868dd42c22e6189b26e3748290b09b48c71a86196192598e920a4745f9254adbd)
(k 8 26 0x29c8b95641c9796b2a650c478d52521561fd0b0c316e5ac6095321629cac94f1bc2855521a2329593b07f21641c95a0a0fe468378cf0fa35c5392517a41c82a6e26e1fd230c3196474c90e937413630c538fe2cc5689f11e2dc8b89320e4ac2844a9192862b48b9964d4bf06b8cb1fc619c619e30c2ad0529e4c432d3727626e648618e919626c5c9431532842f51308ba32414cf0cb19e42c52a6e3f830c7f1066b889a461823a4dd12322e564bf98b29e41c8c9370ab186444478a70ab45d131ae56c9583f9662464148ba864d4bf11720a14c5f9252d635c658c338ddb))))
(br 168
(br 90
(k 8 29 0x1ae32c6191322e1dc9591f0d718644ca18dd33c30c9f085a264786594e10630d2309b1ba30c9196e19630cbf08f99635c8586b91e51c979310ee50c45cc313e166186418ab33c2946189b1ba5b86e8c348c30c4a89b11e2848f8a744c32c6197ec08748b317e2e46b8869130b94ec858ab30c50c4651311e42c959371ae2e4cb0cb29e17e6b91d1432cc988c58bf2aa585130cb29a4a4ac88924a24c5b8cf2324c48395b2a64dc8591343444c8f061a264ecab0a51ae2044da562825c8dd06b9862ad236047f0a7a522268890d2fa534839592624bca985f90747c8b9411414744a428e94a2635c988bf11e2e51915327653cab10b28654c4d8ab1292cd0512b3242ac47d3b2862fc5e9134dc6e82ad110ab44c61a46578a0898a0e3748288394a718db)
(br 51
(k 7 31 0x15635c4691918626e4744dcd742c4748310550c42c67a26142958618d748c2ac8997e21632cc907d37401001136718a78a095641c5989f11e4bc8f88cb5e226af8a0aaa4349a88c96e5649893b1ae2342ac85919286828d2865a0a355371131a29186a90519e5f8858a3a264c46191f2d64ec4dc8c91726a4f48fa0a2e444c9b0cf50c4652b1132162ad230cb2265f98e19648cc90d718a4c4e310d374190c336c06831)
(br 18
(k 1 0 0x0)
(br 192
(k 1 0 0x0)
(br 99
(k 6 22 0x20e4344696b1861ec6b8b31361a22a66ba1626e8988ca5650c2ac61a4638c354588e32565f8db1920cb4a15e6e849)
(br 237
(k 8 24 0x12319262c859732fa464479410ab54c254689534a44a4b31172e42828ca6e3a428665911156354aca0a1062cca189d9864c4a7913434444829c62626d8a193711d2fc9d92b11a25e508c90cb1668588ea0a0d52fd2308d36c504619c60bf30c6588f1666b8fe2263a4dd01a16630c3a4ab2765544bca11922323250b0c31ae2dd2308ea1629491a0a136294e310b226444928b926e3a44dc8ea1a19e284648ab1862e51914323a48c528e3415a50b71d26e8a18a1192414558afa162bea9894a2615a3445fa462e444c858529669b8869ba28232c588a72227195e15e284db0c44748689320a50c59874986354a994725e57c859131172264bcab0cb1669b8618d748c48ce313136c32c719132fc6e844c9d8cb0c323a8292b14248c6a8db1c61425c84d8e319e9b8599430fa23ca78e335c38cc90b31c63248997e008dd1fcc1)
(k 7 27 0x8ba32252899231364dc4690514215644cd715a2e4414d111341c4986192b2cc4acb70d70d52845588d42c7488294314342c59913434414dd06f14e30ce311d14a564928c51a23a4839551724c42ac9597e17e285130bf18a918659051662e4d70cb19e2e4528859669b8869ba0a630c538b122271862232284db2bc06849)))))))
(br 90
(k 7 18 0x16617a6b8dd0cf48ca191729e232899051724c42ccbf05997e3a48b90b25e534a98b5a3e2166b88ca0a1ae6798623a23a8593b0d7434504b32c253c74841a4a24a2e4d113b26a988c323e09b354b08a11a2898679192624354332c50c2b68b91f1ba9893520a718db)
(br 60
(k 8 27 0xd727a2c4a089197e32c6795b2a65b449488a7622e30d350e92dc44d3711925e598659423246e9051310d544c6e9070c348ca9a8622686835d2510d264618868de186828c9246374688b116e8586b8c30d632ce313114a35c59868a1648c89a56232222918a698a4dc6790715b2cc6586592327694898ada1d29a8659421d2444b719254c6e9050cb071246618cf20e2cc6ea862268686584f9862048286594231435d23192344588b71ba8585296b1ae7184d51914a2c46492320a95b7a246172829b627a4bc94874a824dc838a1192374a99050b5a324dcd99472626ed2332e3169a871a8620a44c30cab1d29d90d1170a5464868d720e414cb1112824d49d88120a284688c51622dc649231ba8588c8b91ae2c49290524644d2b0c336d81)
(br 109
(k 3 6 0x2e49895b0015049d94f)
(br 0
(k 8 28 0xa08cb10633c8891727a554a394f1374148391f25620a9d87d0c326c2dcb911d27647c494d72842ad3128621635461a261a226c5590748c648869ba15632c5997e12927a899372864ec958c9093156918a110732c30d050619562346492342c2fc8c8c519632430d0514a2e447885a5e22632cd516e2b43151710b16683832d0717249835d0b226958588a53a5bd09b17244c6ba1a21a6e85f8749561665c8a526e32c8395510728446895a0a3241d28e91342c30c83a4620a1f467a1a19e6e8284b31966b8626047f0c308d35ce3)
(br 78
(k 8 26 0xab22647c9791722220c9186891a2166488596e22647cb593d0fa4dc9a91723a41c3595b1965f88ea0a1864154f1132e43548290b16633d2b0b92522dc829112465048582541911a53c9793d20a61a7614a444a09071724ec6785f3a426c5c91343418a619c6119192658989860e2919372b61964d8890c51125587b0e92b26786796620e2cc6794215657c9196e38caf02fd1130c4c4cb16e4bc858c51022c444cd1113234495371192846486a9110fa29c68a0e23295832d134a423aa4a0a2265c84ad193a44ec8591343444ce36f432c388d11624c45f8bd11e38c569ae15a3a4dd)
(k 8 20 0x17a1aa858c30f62265595b0cb2944986196623a30c6899e3a4324678d116286865832c992ac599ae15626c4796e2266e85f82cce92ac6590710b2844689da0a1d25b8c90811362e52b05597e9185b88997233d0d10537417e598c335c7f0c30f61ace30ce21a17742d1923e15332c618d12b647c49a0a1964752b0af11a8389792b2cc41c42caf8b72bc8c857a4a4bc5691f2845649891122e30c8ca861564c442ca144c30c9d8ad25642c35cab48c2766592b24630c589110c32ccc905ea2630c2bccb20e2cc678b72fc434dd06b38c19)))))))))))
(br 115
(k 1 0 0x0)
(br 87
(br 168
(k 8 28 0x25e4ac9d868a4638c8688d1230db21a9da0a22621661aaa2265cc4148353c44cb913b156988af9232566488b84da2641c559232565f88988fa0a43492895a3226a434929192844ac6d90753c55446a622e432ca090547445c898e30cb4acbf050a7648c558a73258710b15511e23285a265cc6a88922e2568394d0b31964d4cf10b5dc50d311725b4a095912b25e3149d8c34744acc914321623c53a0a186918829c622641c9192b2fc6d96a23a4949892f11948c628710ab26c2464ca562fc444b10ab38cd70ab22630e749ba21a42c42d4323e44c71882a462e537)
(br 110
(k 2 2 0x868e3)
(br 180
(k 8 26 0x2fc32d052262529d9230b92ac4754116e3142ac62a1618a6488e9134341325588317e2b4d70bf15632444a620d72ac498e923447c749622a642c8994325e354568b30cb41c8892311d33c30c8d1d209532d0d08895632c4787135c256a994318648cb70944645586484a2b45f8830ab14a1f44a9aa48ca08a19665088286b38c48c829b624618682832d352ac2c4bf1660de858c90e92346284d96e2324944649b196504a110738c6d98221a33c949311864bc468b7192444568b918a0cb18c46a16216a09230b924c464e916217e688889662b24c46494115a2cca10ab38c414db08599e2f4918ad1c64c45888f35c9d)
(k 8 24 0x2262b26589b1174ac498b325e232858ad90b5044acc912b2228f89190b41c21ce909a9434ac8892f23e2f449923186828898d71d24684a55323260ca191129e2cc89a1a1964acb998310b24c61841a861ae919130d520e48c5697e17e48c448e22466884d9660d150c4755330647cad9130e22b4599424e88589d21a1ae9186aa2656c9890717a03933cb313e2c53704720e45c8e9112e6564988831261965f8ab0a73a42b261a2617e44d2516625642c89a6e20a42cc90ab0cb20c4ac5329e44c59a1a19242c95865a3241cc191f16644ca108598691b0e1962ace303320a48cdb))))
(br 192
(br 78
(k 8 32 0x464ad8ad23e344a79551aa232888e91191a25294d065a16448cf2b210e9b88c947256564a791341c4953b0c3324504b90c32768288891f1174748c86b15a2dc959051725f8dd0d111f30d231071294ec9891122637464a1a0cb30c839251422346e88308d48c5f8ad28623cd70b738c33c6589929a47c588ad1aa5045296b25e54c30c5595b18a464a68931662b44797e156919291722dc6b9071d2434958619923744ad050b7117226658d719e564979371ba4aca492350c2dc899231ba45c44cc342c47432c6a8bf19e265132d654c5b92b10b324a094f14a10724c5592f22e42c74a7611d4644d8a523e1325992f2164a46494130c5c8a09ae37435c85a0a1869196a1ba1f435ca10a271a7e2462e4db)
(br 12
(k 7 18 0x1372323a41bd0721a1864191f28623e89883a463246e8658b32fc23285861a0a1669b88311950c445130d748c6484d97e1ae26c558c3434414b91ba008315131964d45b9532be48c6189b0c3196a18499132463a461a7623a50c9d92318624d0b43cc70cb38c26cdb)
(br 6
(k 7 24 0x1051262cc418598e928230cab11944c474c90cb2fc2b5230528a11122649d937282558651062344749d99e1661f4d70a150c32cc90c920a192658ad11a5048f8b126a35cbf0d748d6911338c2e4db11310b132558c3142504918db0c329e828719920ab32c71a3a20a234508bf2566baa23749f867)
(br 171
(k 7 26 0x8e9562f4678b923e2fc498b726245c749552221962167492b2265b49891143c2263a4ab16e33c468bf57c26c2dd3117e54c2cc839ae32c29c5089b44c4187486912a344a192616e5ca3214a648dd13b0cb54c8e8b91ba56cc1a0a1ae1f4e310b1ba5ac688e348c2e4db09b12a3445388593232c8b8c50bd2fc6a8b911722642ce911941448cdb0cb38c649863c825)
(br 109
(k 4 9 0x878c31e45c9892865448c8c1)
(br 60
(k 8 26 0x7490d22260cad8cf216166898899ae4943189ba86226af9172761bca982e52b24c14a6790629c0cf44c9b2fc9183d8d51322dc4c5531d2584948d11721a2829862aa4647496d29a2aa5253b28256444c2ad114c4648d732c32c178a51ae718498ab19e29e4c4b32a62a66b96d17e50c2768889924a2acc31191aa23c569532e656c8e90720c35c55a4615633c204b515a166509311a229d1314313144c30c3a5314ecad90d1924ac2ccb9a0a252414d732c222474448a135c9189f14a4ac6a8cb2763a45b89314330c6ea1638d0f)
(br 180
(k 1 0 0x0)
(br 99
(k 6 20 0x6b9492261c49a90d29a2b258882ae258435d110c3232a08898c34c448c888dd0fa41c89a763a42cc659231923a45c8dd4a424a859231d22dd1d2a2338e3)
(br 90
(br 63
(k 8 26 0x4d51323e4dcb594315530c979290ab4648b8c90d15045289b9134ac5c8dd0cf414a982accb19e27c4a4871862dc378d12762946ea1619630c949ae2263749490514a718558cf14a35c5888e9aa1bc649171132fc35c9da0a4c42fcb709b17e494978e918a4c48b91330c5c8dd07d136294e354430c4a49b22e2ac4786b1292e438ca50ab25644c6e85994a4141d8449c6a88658be4186582dd3b30c59893256464ad94325e45c494e90b71868288e8e9444475530c31662dca98a51a23a46ea1638d0f10b1c62ad23)
(k 7 24 0x8c96144c8b90721a256828618e90ab2cd0b0ab27c648dd09f48c232a19231ba42c930cb0d72cd370de2262cc8f11d10e27c378c30cf2cc4acd713b54c47c830c350cac8659922769b864a6219e30c9ba263741ae558a99869188691d166324c554405f30c26ccb35c6a87720e374448ad14224c30c9f0de22627c618b333c2ad2312b2262348e95323d0f0cb1ae5388e8c31d23446e8a72465b84d8b309b30cbf09b2e22ace3))
(k 1 0 0x0))))))))))
(br 168
(k 8 29 0x42c748cf21a32cab23e41c4194d27a4d4a195511a5649b93b10d23247d051374c435c55a462e427c9197e20e6485b9ba1861aa9b8bd22245ca08e909312a2845fa321ae30c9d8bf1968288399216e6eb4a19626ce308336c50c44c858e921a558a12b24dc9d88d11d4144646aa622e642c9b9ae1ae41d2310b3241f44d8b92fc434dd1c636c20c6b95521a5649a91f17a26c8893b11a57c6a93717e324828dd0d148c2ac618dd23e23c53a2612b4748993b1ae3750b0c538c464db694c1)
(br 12
(br 171
(k 8 33 0x2944089915a558b117a354679591ae4ec468658cf16e30d050ab1969b85b8ab48c32cc91ba1962acbf0ab23215a5094323e23c6b9550ca2349b8b30c320c23d130ab48c4ecc91ba1962acbf69424c6190520e57c8f8a9a6e14cb988c96619641855a26226a1883a4632444cdd0ab1665f98e226718919b643c276928c7119294899310ca2641c8712464bc5986f11a3445886795a23c20c598cf4445e8c906598633c5988f15a35cbf14315a5c832ca0a3a3445c88d17e27c5e88f3146e82cd0b22648d0705c91d4646e86598648c8596e11a43c658dd166748a984fa76524a793122e3248891d17244d0d0ab16e718618b936c9d)
(k 8 23 0x4649d91323a3542cc588413a42dd051314441c462a461863a49309b0a12043a8890f61dc4c8830892ac2ac6909b35c4aca50a716e388508b735430cc519265821cd71360de618dd42c7184d8c336d0f061a32232959730de5542e5050c350c5048d17335c32d371414ec42cc924637432c8997e089a323145b88d13553445d4320e4bc32c599d21964d8558b71ba41c59a0a19611a74a221d2a9889a4610e2466b8439863750b43c9d11908d4ac6195f246186a18b90e23144746b0c311c5b88893627644c5f8d7286658558cb1864ec6a8dd1268598e186718878c318e464db19c32c4c4c325224c8392f1aa4944948ca26136599530b73a432c838e944444d1d1252321c44f89b1a22dc888e942c35c55a46166166678b70d750c988b92a629c318831262fc2fc978b71aa6189a94106926c464a51d22266286a94219e6887121a0e233c4455516e504c317223a6b9969f84d9c636cb5))
(br 96
(k 7 26 0x11713215a3a48e8c52a641c6b86b99e32c50cb94644456d2b215642d050b92162c46aa4a1a29d89291920a50849a4632444c658b92fc4148c93119235d0d0d7156718749ba20a6d8f210e4c45c8c516e30c6e895a462fca18979ae256838b30c3286888478cb26250c9593d1aa2645088d2761aa9b92318a375131492865b4ac83f95648c6b98f25e5042853b0a11563549192f4dc648dd42c2ace312336c01)
(br 135
(br 78
(k 7 30 0xe911d32c5893116e196b99831ae23a33cb312650c45c928689ae858830e91ae9d9530d74ac474898c92a68688691d27a216b893516237505131065a624753b2a688862a460c90e2658ab1322044a8d73222c2b8941136414b58b319e2948c923216344588a1868a7642d112a614e9789d90b2dcc30b112f4ac898c31a254cb913b1726d8e3)
(k 8 27 0x42c4a511141264d72264c435c8d0a2156408b12562b4508930c327c3788589496624c4f91d2766789591311a54c8e91e19635ca70c31ba3a4a98a72dc2cc6197e15691844d2911335c8e8c31430d723a92a1617e374509721662ad3723e186a989591318698849a4619650c35d0b23a30c4f42ad472b64c49b94344c8f861aa616682849a462485584ca2632c3e8e91869d98e16b10d22e9d9864bc44cb313b3a44ed0511324a4152b0cb2e432c619ae1363a51111d54c30c55a4618626c528d12a637474a163f8e306736c33c5b8c71134acaf96b13124c2ad3b1062fc3553524635c2ac59ada1aea99430529294ec8998615622e5b95f0b74a46b9192623244ecc32263141753532c494948a516e464495111262866191d1d23146ea162a630c599b638c79))
(br 171
(br 18
(k 6 23 0x30cbe8e328236c8592b20e26c474d711164444555192294509291d21ae57c42d372aa1a48e91149444c64a1a2e433c5287b1ae2b45c88920e23a658b31062846492346432c5c95b19e30c3d8ab1c648c6ba0a1d242cdd)
(k 8 36 0x55852895262194388894643e959113262354a112f1c641c8689f1363453717215630c5ca0a26e414918c31263a53b0e332444c918e31725f8dd0b703e9aa2f8898f6224838b314a17e5e8b10b7414444cf1132323a4a090542c918529c61726d8c909b11a3542f4bf18a264919051a216e588828db2e4678529c6324c310b20a474415112da2fc2951918a23c5685ea0e38cd71051c66e8f222650ca493d3224bc8f92511e554988992224ac6a8cf28241c468c92462b45888c8cb2da4ac8394f26e33cd10cf166294e911d43444ce30954144ac829722466d88293722648c838bd1622b474a7621626c5887d1a247c6484d9b62b4719230e344ca112b0cb3548f89f22e2dc4792315a1125c865a0e256598e32fc26461885ac2494508d116223c569311c66b8718e93749d))
(k 8 28 0x928afa22262475410c34644ecd70c327c50d231ba41430c345131ae48c6e99e13e378858cb19241491a6e29c30c958dd20a48c5396e16630cbf1111d2434a09171923748288ba3218a9186189b2565f8b91230c3314d707b54c32c95917246a183551d1863a46e92342c7f0a191326e6a89913e2dc474a51622f4628d109b2cc7490d11d32442c1c5111922c4a086f30c828dd0cb2266b8618dd48c22626cc322e414918d71661acbf11d20a5c93a0d61366596b38cb505fa22474204ab11d504528d716223a5093122e4a4494a18cb4643148691d1d2858c91ba19e35d0508c9ae91862d1923a48c3168c91d0e24a46a96b2a65049189892350c85a224bcaf94918a29e5b8c91323a4829860fa2ac949411ae5ac9192f38c7913b1592e4db))))))))))))
(br 33
(k 1 0 0x0)
(br 45
(br 195
(br 186
(k 8 23 0x5048c91d27656c4484da621965f86599e19e6b89596623233d1311327650d3712926e2ac9791d1aa918a090538c414dd12336c738868c923a464598afa624dc2163e9ae2842345093522e474aa9111ae38c5e8c344c56c598cb1364ac7197e25e5c88f9ba2522ac9b91d2864bc6a8e31ba918db1ce3f89d90b2565648e8bf1662be988cf12b23a4c4bb9962325c8a192b10b4dc868b9262a78a49470cf4ec9593528641c8e95b27a4c5131ba39c414839172165f49791d1aa375231132aa3146e9c636cb55446389d)
(br 237
(br 96
(k 8 24 0x10518642c468ab0b34dc8b830d1944c35cdd089a3242c678cb20c2ccc908c91744cbf08ca2632c55a4a11144c858c50c32cc9d9291562324a4a09073a42ad251194346483e8cb1925f8899ba3c8e71131964bc9488c99e4ec958c52163a46e88997e17e17e4d89f1322c45e8b916692842cc31666b8e72d4344648979864148b90b1563146e8e71c72dd230d713b30c6588f1422acbb8d51725649891d1191aa958564cb15a8b87491d2222ac4ad5511e4351319237435426c65a265f86790b1962e5250d71ba44c6291728641c9b8d548c73aa227a4a44756d38c1c6a795924645cdb)
(br 36
(br 135
(k 8 21 0x1ec4d865a321869d87491a1869a8c51292ccc58ab0e71569587496114e264928bd18632c688e744c24c619531d23146ea16286494889072a62b46aa4613e2cc618cb22e50c30d052a62ac858dd1294ac2cc6591315a33c8ba1a19e41c95931172928478ad20e4ecd70c51ae2dc6ea4639c7f13b1262223444ed1f1ae51cc313619692861b161d255859a561d2494618d11322045096121a39d130c30d71a25294d1d23146ea1615a2dc6e8d710541c888d548c9d05ca766d8e3)
(br 150
(k 8 21 0x11f25632ca1895a1620a42cc31ba2565986e90b26c45c9db062764c4a78e71ba86853ce90ab32c53867986156528b91ae2cc41c6a97e3446e8e744c4ec8988d1ae204a98ab1ba3148e8e7252918a79b622247c929c60e244c6d86191a24c5584723a1964d8e90e94a4234e30cb45c4ec8e9291ba2e4b71114943a4738db31432c958db43426a26e6791744c9791d21a4ac5c9771ce36d190cb0cb33c6192f2523750b1e442c558e922224ab088f96654c50c9ba322e44ed2912f19642d0d0cb33c47441c810cf2848891f2c24d4599291a239d1310d37439c5b8d120e2b46aa460ad234a19c636cb5)
(br 168
(k 7 19 0xc911d464828bf16617ea78949055845c8929562166b86190b11a8988993b2869b8929371563552310d37447c8991127671830d1926e414598558c311a8986193b2565f8858cb15a23c9594335c494a99372864bc6aa4622e414a091138c5c8749ba3f86794f1726d8e712b21635c5589311d30c4acb32b2252988b90cb2168686599e19e444ad93120e898e710d37430c5691116e3552311718a2b46e9c636cb5)
(k 8 30 0xb718647c659171422329594125e4ec5588ea6e2aa4a45f936282468558cb4142c50d11936c648dd1ce25e222618b71ba39c6aa462462625b8dd18a718618c51ae24c588e71ba858838a98cf17e1d29491d1194dc50a262348692f13b414a08b722e0892cc8ba5619e858598c335c42cc90cf16e354978ab48c434dd12514a3742948938c23cdb1ce3f85f8831d26448392b21a1292228ca624ec9793710b2ac4687199222292888a3a16e38c40a461866b8aa83e8c34644d96126e17a9188d1c442c868e92c44d448d1d23236c598d7284464b90c92642cc658c322236c71a0a25e6e8e7111041464b092929a23c6a85c9d24744c8db1c6a088c9131d2434958a125e374739a24e88e88ba325644d51127a4bcc28c28e94a4d0865aee0ab4453113b1ae32d251132762dd0d11926e678678c318a35d0b1ce21a6e8568889863745b8e71aa918989c636cb5))))
(br 6
(br 99
(k 7 19 0xab18a1c4414b310624a4d8ad9c616e6187b06b083a2245c8f93121e5348d4ec44c71996222a98558e348c48cdb0c31d247c6d8bf196af8748832b62fc9590d1722944d8e322636c73a8622236c919292262228e8e911d4953511d1364148b8829962b6619110f636d1910728624c3d8d519630d0b)
(br 24
(k 8 25 0x30c3a4619564c42cca11262c228461a260b150c479292764ac858a52aa4186b91a14a648749ba39c11c294c31ba2243d8b30e74ac32c61a262629a87492614a5586190b2ee2c49d8e91ba1bc438c61ae46844d1d1ce42ca48dd31442c749072864da1e11d41c6e8e71ae9182891917e554508b918a39c6e88d34450ce30b936c30c1aa6197e1869d8b911a2aca6861a0a294a085289b4ac64865a1637430c659ae16630c528c9156354978dd48c314a19c61862766b91d25638c295550c94c432d3708d156898598ab1c691842ca11c64d8658a71422ac4989b2fc5c8749baa88958599d24144689b18a26e859172864d444c5ca32196888978cf13b47c8990b30c2dc1f4bf2562e5250c319e2b49d9ae2523746a8ab48c71a1e2766d8e71fc968af)
(k 8 23 0x4944a4b322e1ec45ce31434ecaf85ad5f28626c5c8a726e3146e8d71ce38d130e719e2dd970b317e374738c920a9a86a9111ce38c24d3b48c2cc739170b72fc9184ca260fe6a88d1ae38c6289b1d26181fc468dd1d223d1325e3143a46a92f11a958879532dc35c6e92f48c204e32ac2464149d2c229c9791708893a6188296b4dc48d29172434478748c94ad1909d11f26e418ab0a54ac449770ab2cc8388b94226e678c90a293a474ac87b20e828e332c2bc6b8e918a2f4648749561d2a986ba4637444cd10d727c374931ce25e50c7492330d0b12b15e30c8b92319e6d951)))
(br 150
(br 90
(k 6 17 0x858749864c459886917216958dd19e292544a191f27a4c48b89aa5653c6ea2639c30c8596e1863a4978dd1ce33c85aa624a2dc838ad1aa9188396d286718db)
(k 8 25 0x19689889a3e33c978d51362cc5c8888cb216839051134dcbb85990723e53c9ba561362cc858b720e4ad0d0ab11342c6587110639c891133744ac5b911276324a68c30c350c598e74c42cc618e922e2946e90b54c5249291d2a62ac628dd1aa39c5ba461666d84c5232767186a8859321743e86795a36c264c307d34436cb90751c626cb110b2aa4f45691126a528c91ce19e1c46da321d26e8898dd1b62ac858c92f418c8590e2564749893b2323246e8e72dc564568b112a24c1d43e8d212a208c90741c43a8319322845b83b9362046d8e314e1c8648a115a2546198a1362ac658711ce4448903d9d248c8290d15630c4090b234190618d544c6d91f06f38c4bccb1354a44d89d9d22229284692b1b68684d93547457d170db27632cc595b2da4accb9352dc3a48890721a2e4979431ce36d190e924a434738a11b66282c4d11ba39c658c342c79))
(br 168
(k 8 21 0x444868e720a2ac53cdb1114ec8e9170cb60c39cc1a16085a528c95f17216a558bf21a474ad8dd1ce8982cd1319e42c6e9051b639d5312f0b32dc839431b61ec6aa4626a2229d8e916e32c6d89da1623e978978d548cc313122e44c2b51123a718af888a323248e8aca8223a528c2a0a1d23254d14f5dc2846590517e3250709b26e2ac6aa4621a6e85e8b11aa2b48893b38c30c468c91c62ac9293126e26c50855a2616e30c588ab12626cbf0b7192958b90e93744dc6a8ab1c6375231fc5aca79b639c46444ccf2b6414858a519219ea08e70cf2624eca1a6e2623a4958e7534bb8558d716e918869ba16632c33d131ae8383e91d14a718db2d431)
(br 99
(k 7 26 0x10548c618ab1d232caa9370c544c41c8897e32444d0d1b63747387489b21a414888cb1b68c844cab12630d0b1e44ec598a72ce50c50461a5e27c414b915f2168c8870874dc4adaf0c310ebf8918be0be21c8f0cb11e6b86a8cb1b68f88c8bd15623491a262324742cd051c636d4f0b31d26784f9172fc648dd1ce4e819)
(br 90
(k 6 19 0xe925624c4f4c31662b68f92525e6843a4738d75345048895619667865a622322f4aa8d51d2434b99370cb474688e744c4a4dd0d719e2cc828cb2568382cccf26e57c9791725647c6a8dd1ce91898891a86718db)
(k 8 27 0xbd18a2dc5890d1d23742ccc91a21929590b14e1c66b8498b3136344538c91622dc5597e16e5c8558a725e2cc5b9050b72e4718c91ae658658989aa3144c8c92825f45b90b1c63a4c30c336c738af92514324a918e31135544753711d32494888a6a192958e912b19638c8ea0a256868719ba2566d8e70cf1862dc5c92b1ce41441cdb0a515a9190d46432c284a51ce2c46b8dd42c790bf11930c6b93b1662ac508cf25e5049b865a0a1aabb8658a542c35c82a9a07d44c858c517a26ca18b313e2646b8a094a16e53a0e20e468659921d26e8898d725645c6a92f1ba918a196d38c48c618bf29e4bc958dd142688839b639c9d12318a4944695528238c9b8929423a49488e937434434c91114d432c525431c6534889354143a4dd11318632c9e8872462825091f11a325190c51d250c9189313e20c588d71ba858db1ce12819))))))))
(br 162
(br 115
(k 1 0 0x0)
(br 96
(k 8 27 0x10518642c468ab10d1868986b9ba23244c30ccf20c374c90c345c26c6597e2264645ea4a166232618ab18a3752313d24a718618cf252196858e924a5646a91721a4ec55859a6e186418a988cafe50c8b88f0d23548691f44c30c5591a32426c6597e2266e8618d71263548b90b23a314558dd48c314509c63c8619b6216186658619064ec434ab0e9186435130d72344bcc91133749286597e1a2192598c52163746ba46222718db2bc5548c92915642c868a19115aca69611aa41ca492f23a564a08e90b7494648dd06599e35c599054dc264598b722e24d2b1132fc30c558811a23148b8d51ba918839c636cb5)
(br 36
(k 8 29 0xc34648b9352225346291d17e4c435d2927a1865e83da762346488b95618a1c4e30b118a858ad11311930ce90e337417a8c90516e2768392f11332c64882a561628583c9d245c558dd13118a374e31fc27a5991d13530c438959721aa98889a524ec3150b10535c5586187d18a718629323745683e9d22323a4d127432c4bcc3262324898dd43419e8c8c52164bc8b95f156286918b09c621d2517f1866d83a4c32524bc9594120a2829d85f98a2269b88296e1d25586191a3242565292f1862dc748c529a24d0b1051862dc858d51922ad2310d3744bc4bd5f38c6d95e20e26e6594d12b3a49798514d4a4d0895aee156988898cb49444c95a1a2a667863ccb29e4bc4f8ab1863a4a692918a24d0b1ba1322b4959410f62dc6a8dd48c22e989c636cb5)
(br 12
(k 1 0 0x0)
(br 63
(k 7 20 0x8891d14a7190d11e2b45c8d111132c21a9ba2637456c30ccb22e23c5b8ad136325191134ac30c6ea162767485f86a8fa464628a716e1a4438ab1729285f8c31624a4558b725e2328b855a0a1ae4694114222e958c91071ae85861913126324558d5216295231412224c4b0943136718749ba188db)
(k 8 25 0x4dc4946d93a2cc5b4e322e624a19111864a44c415d131c62ac6291717a4aca090b48c4dd3504193a18a3a4c314e2dc50833c832cc29c9f21a23c32d171721365e8db46444c4c4c327a4dc678b12824a4958e312b2dcbf097a564ec599231c664850c7b17e2e483861966284d084d86a216558958a2256498599b6216678e3071a0e918d141416e978e9374504599312264447198914e50c688c327a4a42bc6195f18a5049590b48c50488ada15e8b85091d43448d350659863a4538b711e45c508ad17a2e46da32186584a19371aa2c4a08e32522dc9597e14d4ac918e33244741ecc324624c8390b19e2ac6d88e9c615e284a54143a4dd0c424ca091316630c2748d1494ac2ad551594f4989351b622271888a523a442d0d10b1863a4888cb1b68c855513256464bf11127638c6894d2c22fca991911a5b4558db2168285f992374c7))))))
(k 8 24 0x1251d24bc838a711e2e49b9172562fc7386b95923a6586a96122223c469310bf50c628d11ce898988b138c1a2888d72525046e8931ce858db14312f42c419612223a456d191112cc2f9311311668686599e1aa4446893128623c73a2625e6e89d93123a4346b8b941c494889292a6355230b738c26c898931863a46791a36c4442351323e23e7188293620a958ad14349474888a521d28e846a2e23a3745c96e1d239cc51112562345ba1a36c51ca99432562e4868db1ce4bc94a320ab4445b8d51964bc948dd42c791111c626c539052563448c90d11926a53c479072a650c628d71ce8984d8ab26424c55a161665c86290b23a2e4648d732c6d84d4a18cf44ca392f29a286828899662dc6d85ba1630a918e330c7f6f406837))))
(br 213
(br 115
(k 1 0 0x0)
(br 150
(br 109
(k 2 2 0x48cc3)
(br 90
(br 36
(k 8 27 0xd710b30c8f8ab2b633c499732a629c5994f0d716642d2b0cb2e435c599314dc30cbf111252474ac8a1a621665088d18a345130c32523545694d28e4948f96d22e1ec9795f18a226a18898cf18685861a0a2765b8dd0cf2cc33c498b316e9584a88d3a43545b8c319e224598c91ba1ed0d0643a46191723e286a79310c34746e8a717e2cc32c6b8b34ac4acb91432165246a8b92b226a5093111147433c8d18a345136f42cca98d51ba918618839362dce3)
(br 216
(k 8 20 0x7493520a2344bccb1c64c4af8b709b11a4d45b98621a628354a147430c6593516e3a4710ab23a4ec619292e254ca08931ba858898d114247498a3216e18a6186a83d986659310cb35c41c692be29450d050c54744d4cf0a11352864ed112922c4a08d11ba8588286aa163a53706a8bd1428997e24a54c6a8dd48c3748e8a114a71b7a2865c8469050b150c5f8cf1c657c5b84a8e930c434c509d9428e84c4c31963a4b88e218650d19052a223444994123a3750b0ad13241c6a8e917e2dc690d52e43710d23241433cd723a2e52b)
(br 21
(k 8 24 0xd544ca187b2be27c9195911a2a68594f27624c5b8e311125e4ec7194d4743746b8b71a41f4bf1192e448c9d94d14a33c858e330c2ac898b323e27c718c326c354988e311e264b090d0d725e5c49894156417240a521428c8588b734430c658e223238c5b95a2327484d5132164bc6b86894a475110643a4659310cb4746e8bf1661963a49288f1ae9589597223a6448893118a50c68a2624a374a98d548c474528c338dbd06ba262948588f94f22e2dc979962e4af84d8cb2fc26c598cf14a618628b720e355230b738c37)
(k 8 27 0x23e4bc6e9071261865f8b32a659c508390f627c538ab1ae1ae2ac61a16196678318bf20e9d8988c325e1a46e87d1722b4508a71c454c618e914e4689d96e1ae2dc83a4627626c5b9c61ae18c598c30a2314b09410c34c46786197e1ae2fc67a762225048d1112165b8558dd48c374749622764146e9c61862e43e8c51ba2348113b2262e4d10b717e2cc6192f14e2b4918e20c8444a18811a2898558c342c67833ccb2fc2fc67a760d730c5391a09f30c5f92f1961d4568a71c444ca110b1073a44796e1ae2dd230b738c371911315648c8b71d25052b))))
(br 12
(k 1 0 0x0)
(br 18
(k 1 0 0x0)
(br 6
(k 1 0 0x0)
(br 60
(br 27
(k 8 20 0x61861a162ac498dd20e2cc444ac91d142344a18dd2628988e9310fa374e90ab0d742c5c92b26232458a1a20e2cc9a95318a3746aa460b741c8291738c4749d8e926245ca994f1ba2fc5988c8cb2169586ba1a2e41564d88115a21c508d10fa29c5c943216375131131ae374838d148c26c5b8c322e718561ae26ca195f143262618e326a314374b70d714283888a521ba2dc8594a1ae38c5e87d14a828e90e31d24c452a3a23a50c4a8c52c22846893129e8c86184c8e915a23cab14a21c6e87d1131ba498d21aa5c8ac8b321a45c8289514e324858690f632c6b8b94adb1)
(k 8 24 0x3d89b1962e4498c32762ac4649a94324a4f49b9491d256430d311022e4628d11ba28494a261ae44c9f90718a474a98dd42c25289882972374989174344d4688ad1562046e8c516e3552308d16e3749a91f1367181694d0b14945291d2324a4525610d219233c61a622c24c47d1d21c63a54117d2324ec9195f26a162858750812945b84d9c64744ece944444cb09a21112642dcd118a4c4928e30c92246b8d50cf1aa2349285114e1c448cd122e3145b9712b44448c91d1d2314389491ba38cbd1315842048c94a286294718d524a508b093123aa086e859a4a434b16c44746a97216647c8c92311d42c898d522e3a442d254ac142354618a544c688b920a4dc978dd11341c19e899664a419e898c520e504498d11ba8583e91d37e4f46a8873a442c89a1a16e41c409532522b46a93523a37462a461252c4888812824d4e3125bd))
(k 6 18 0x33c5ea26276749232164148e8b71ba1666b8588c517a92889972166538898ad22e1ec5b8d52fc2fc8c8b71564145c8d719265829d13216264528b925e14a8288996632435d2330c234528ad2464d4e3)))))))
(br 109
(k 4 8 0x95a8a444469171c648c54cc3)
(br 162
(br 90
(br 36
(k 7 24 0x16ea18e924a1668692910e4c45c8bf1ae4ec2be8f97317e61832cc345c8e8ab051d29256474c896526a4dca7888a7e24a838d126250c8b8a127a8c8c51ba898479432e6196839532be24a41c830ee27c5b8b11132ac304c52e25042dce90e91ec498dd42c2628893d2565349d8a124a24c839411a2264568d516e37523107107314448dd20a2dce3)
(br 96
(k 7 39 0x4648b8cf444439a9312284b89652fa2dc9e92b2760ea928b129a584a495904da2645d292be50444ce925e23c5c846a1a2322ad1d1aa24a18a3a4c7b3657cbe8932764bc86a162a645c4650b2762dd0510d3246e85988299633c6aa6e1662862843e9ae57c9b8b7156344629171aa375231132fc41ce3)
(k 8 36 0x83464b995f25e17a4650b1d24351109347432c4108f14a27c4c87b20e47c979352a64344a93d18a2e46a9591264086191f2fc465610c31ae33d3b1134dc42cb108d16268826d194c442cc91ba1ba3a54111d0c347c5250b41445c829252c24bc4d9432762c4a110b2e65b857d1113245c3d9071aa3745ba4626244c5094138c0be658991ae3746890d23248c4d4cf166324838b71d22c498a5608c996286868b14ac9d83d9862568b96b15611d17e8c92b2a622245c6295926a4745fb362844797329e47cbe9371aa3751312525e50cb594d20e144748c50f624c264dd42c24c4c82f98620e3d8dd1aa2dd231312262465094138c2b)))
(br 87
(br 70
(k 3 7 0x42c498991ba2ac538c3)
(br 110
(k 2 2 0x86905)
(br 36
(k 7 22 0x18619e30c8f9061142989928e29c8b8af99220a9d9af13b2fc42c5f8d544c314748992ac2ac5f8d52c2564988b12561aa50c85aaa9286151917e4c45b83899241c6f1430f62164188ca262cca111310b2564bc829962cca1a6e1a244c629071422ac64a4620a504e3)
(k 8 21 0x21617ea18b31864ec465130b757c32cab2623a43244a8b915a8688b92b17e355250828fa222648990cb45c688419864949d9af0de2765f86b8e92ac3a44c88f20e3546890b2861c442c8344c9d0b3043a0a4ec8317e9b88986aa164345b88ca4a2a644d0709d4ec97882a862cca110518644c4c8a126a4bc588b72163246a8ab48c16ead93b156718829352be4448b8c30831622f46a9852b66bd4312b2fcb593b15625219e5591d44c4acc908322641c9d8b7126534628e942c2cc355134942268c8b32869b8618ab1aa325230b718a7186211942c6b8b32863a48686588314e4ec2984c9862e4598ab4142adaf17e2a60fa858c311e1a44389917a355130cb156156678bf1669b8598899862ad2311138c4ac618bf324c1))))
(br 78
(k 7 31 0x45ce324a24a6290719620e2868ba320c345d0d1071962950b15a23a29492a560fa7488c84d9171c624c5289915632c478e923e4ec86a2235419e88aaa232b084d9195b466c918ad4d432d0b1614dc26d71131314584870c5235130812622b4718b111330cd70b72325c8868e93742cc2accb1623247188f26244c474718c910648c589aa1665c8ad2840f62b44f899444af92b26e234838b11d24345c92f1ba284d1)
(br 60
(k 8 26 0x2522864651117a2c49a91d14220e32d051472e6b58a1a5e196af889a761d2a085f86aa269b85b91a22e57caa94125e414749561962dc32ca51d224c4188d1628588988894335caf8c516e41c6aa463246e8988989124946e8c50d5284e31412322b45285f9ae17eb888ca7a23c6a8b910e1969b84d8a541c33c6590b4142945389b13223c438d51f42ac344c32344148593128435c498c30f62ac6288122e42c6aa4623e648dd0a715626c26ccb186718560ab4446b8cf1c62c438d1715a232659371aa1ae2dc8b93b1c65e8618e323441d2b14118a2f45889f1268585c89b3a41945289517a2345091d41432cc908ba2638c4f8c92fc6e98222e44ca0867a6e3a41f45689b107196528950812845c93d46430c8d09b12b2cc47cc3156828688d70d750c4c88715a45c8595f18a2dc838d548c474c9125112314e310537449092a3a4ec438d72262e50d)
(k 8 24 0x888538ab1422e51944c8b95f1371869d88d28223a2fd2b13b16612695a0a3241ec498ab1aa9186a84697a324529c6142136658c9246858828e937414a8891d2be41c5e8cf26e35450861a0a2dc97889a2e5044688e9410b34145b8a718a2348b859972958c90ab1863545ba4619e30c74a1621a6e852871192718920ab44c30d051421862ac528c548c284e30e345c46444cc31963a47184190516e264688e34448b88ca1a00832d1911d284558889c63a42852522e43445c9da0a1889190522e2952b0c307d32d0b0cb1c6648829ba2324ac508ab0c31d2858558a11865548f91744c30c8d06b9862ac62a46324234e31ba24895840a2645c718b92fcc1)))))
(br 90
(k 8 26 0x45c4643e88d17e26d11286286af8b72d61d29d88ca164a4ac874a8219650cd710b3246e841c8699653c2f8d723e2fd370d72768286a8992761ec5ba461261aa558bf16248c32cc316e718538d719e2cc9189317e4152b0cb2164dc4c8c51723a4ac92923a26ea095f0b71ae24d071252768b8859923742cd050dd1ae2dd2311d22e47c588c320a7182dcc31134ec498b32824a47197e1962c2898e920a2cc5c8d74adb106ba6252444d1919e5644dd1d12b504435291432768b89599219644c8393b14a34474a163744bc3d90b22e3545b8dd48c30c47cb320e2dd050b1192314658c320a2dce312312b33c5b90b23a11944c6b8cf16e658559261564bce30cb2262cc9187b1aa5049d8c516e38c74986de88690510e24c9d95f2325c845cc32764ac828e318a5f8922562228991721a3542ad050a99963a447a16196648869ba1ae33d3706b9862dc6ea461965f86190738cc1)
(br 78
(k 6 26 0x4dc98850c8f89f1562951125e42c478ad16e41d1911d186af86590e226ac94127611f4ecc90b12e44ecd710b4142cc649312264dc829431ae20a5ca561d26e8345111aa2b45ba4625e4949191f0ab474e3)
(br 60
(k 8 24 0x6944c8ea3257ca991f11348c9d94126e2e48392b08f11932d0b107324748dd0b925642d050c50a54d4a18c313671830d1922e1869d8b71924ac829290d142c6e86b8dd1a2918559d211d41c9297f24650c619c61962328e92510b5546a9292b257ca0889a762cc2cc68a463243445ca0a2827486189b14a718719ba2484651325e45c44d5513742c9d9411924149488c92526e3252b0d71a2918e910720a718829bad8b7a1864ec748d711950c5c86b8cb2865645c8d544c30c465130b74749b9292565f889a4620e14a8b90538c414dd6041968c91d2524bc8f862a464eca093717241c95865a16324748dd0b323a1566190b4142b4508c91267186e0cf2cc6a9172223243d90b0bf2acaf8898d732d0d)
(k 7 22 0x2322ac5295f25e4a4ac90b08ea265ad3710e2e46b9412762766488f9434142cc899431ae2e52b0d737437489a4623a44c6e9af26e48ce31430bd1868c874a1621c5c8d72822269d86b93b41464835d0d26e29c5ca56226584a09c61ae38ca08b148c3a4dd6f41568c8a111e4344650b086956495371aa2e44ad0515f4ec2ccc90b950c324e30d722650c958cf16e42d230b31c632c5589b20a35c5897e37581))))))))
(br 159
(br 109
(k 4 9 0x47d0521e4448b9351c648c47d3b)
(br 192
(br 115
(k 1 0 0x0)
(br 60
(k 8 37 0x928659170de2544f97728e54c4d8930a65c45296b11e8c93d16e47c9d89891f232344a38b914a2c44685718a35ca190d2922dd5513b196839290c34bc32ca12824ac2b295a0a32418a658529863a50b11337432c8c8d723e4945fa6e11333c6b8dd48c44c8b88b9964ece315328e35cb68d118a4f45b94d2d65c46790725e4ec749591555248b9371351868c88ea825849490d19213544c8ea161d25c833cb70cb42c64a5637429a95a0a2b244c6ea462c22046e8b124a71b6223a4a4958e921a3744ad0515f62c314d70ab4649a83da8612630d0b1112563248290b56c33c6a93725e56c9590b1022fc5b9291425042aca51723a4ac8c921a35ccb0c31aa474a08b116e4ac949051ba4d847cb315a35c6ea461ba45ca090538c2b11915523226c5ba222ac718a11723549488ca2e43424d2b0e332438c6ba46256828658c316e3a491a1616e6e8898e313e2cc648b92fcc1)
(k 8 31 0x4448c85353c3748791f23251c9b2d65dc8285a97220c3d8658ee286c586f13e20a2e4a711121c3249311114a67983143156858678cb0ab3a51d0dd1069d85baa606a90b2ac6791732c2f88d1062f4498b317243c6ea260ab0cb33c3d94344c588c922e414bf0ab48c44c56d1127620ca18cb35c2628b97d24a57cb297729a51c6b95923a2ac2322fcb29590de658d117a56c4649b0b51ec4186a91a2e429cc117d1aa4a893132899291554ec4652f14950444d231195ac45c6b97f27a5ad051233248788c8c526a48c748d142cc309b1ae474528c31ba4149b94311732ce3)))
(br 186
(k 8 30 0x4dcaa8e92222228c92f2524eca090b10b4146488690b20a50c9e8b94ac6e86ea4616630c659ae20a48ca09c62222268e93b11d464a0855a1627642d0519219e42c8294318a3245c93d4ac918598c31966b8a090520e718719ba18833c6190d44c4ad0528229e8588e91914e284cb061a0a9d8599921961aa899172fc4ac9d9ae1ae918839c620a2ac8588b8cf44c4a483276166648a19ae1ae918a09c607d44c718d72fc011ba608a18474889968c9372d62346891f2aa4bc94888ab618a8592b2822269d8c91d22264948ca0e19642c2fd1311330caaa1a2e44a4d70b5a565dc5593b216828dd0d718a9189295b38c9d0899662262ccd719223c5b9592863548b9290c94342cd0513e23a8589b95f4c4474599262e4538af94125250c8b9051622dcbf1112fe18caf89b23250c4451322e2645b8c52163a4c308ba261568c90b1a74acbb94f12f5544c5410cf35c42cc932c4ec658bf156136619c65a8e7)
(br 216
(br 115
(k 1 0 0x0)
(br 90
(k 7 20 0x48c748c92762b46a9171ba31448cb712327c4750b067a26988b914e1664984f93b282584b592928645c828b116e5f89188894344c8b8949d23545c88997e2dc3a52f2166188c8558bf26e47c9291914a899290c32228e8b3a565ac4755b0c35dc44c98a9e2e444d070cf35ccb14122e3748f8bf186414e3)
(k 8 28 0x21e44c8f88f32226ca198b2b6252598898ad9d255889a322528586a9421132ac43d0b10e50ccb085a3a29d3705fa3a5c81f4619d2a088e9923744ec8f90b41420a8e8b923e41c9d90b2269586ea4626e3745390538c2cc414c322241c9d8e311e32cd70ab19e4dc5f8d710f2cc4c4cb2864ac4ad0d12b284648dd23225a4645c9312b24eca989da0e50c678e911d524475372c24346ea2612b29e47467966374af95326a828b09191861428e93b1ba8584a4d71ba345230dd28262444ccb2464ece31e41285b8c333625ea19292765049b8a11ba3248296b11348c44474a161a23a49893b16e30c649051ba2fccf0979254746a8e915a2e4898990bf3442dca74ac23cd7044d252fc86855a324a48593710620e4651d11323a329410b74ac44c8711328430cb90cf35c42cc932c5048293b38c9d)))
(br 219
(br 115
(k 1 0 0x0)
(br 90
(k 8 29 0x23ca19471832ac44d5b11120c499732d64dc5988ca3e54ca692f2822dc30d3b1413a444c4652547445d290a18b31922dd0d28247d2b061a1a8285b86b98644d230b3196838528890f62aca99071d224c9193b1a23750b11f15b45c9d92b20e2226b8cf17247435c8394319620c4989b11e29c26cbf0d54ac54cb344c4bd050c509b35c5b8ad48c26c5b8931863a50b1242aa898d526e186678b72822328b8959923742cd051191d23446ea1625e44c659ae0d730c5b8dd48c32cbf30441c4d93b1964bce3)
(br 78
(k 7 35 0x32d452ca534aa90728e5f4bb94f2b221c2fc2f5191253551325e4dc20e5fa3a1bc43c8d11d0cb464ab0c316e41ca1aa62268688e942286b592911d25e958929722526b8ada8218644d3b12b3246e8838dd1ae4d48f8a1a328284744996e30c2c4d142c1a2618c51ae2dc6aa4620a4ece3)
(br 60
(k 8 30 0x32c7491f2565549793520e2269b94119237482889a3221a4645389f162415430d748c3a42dccb1ba50c49a1628a16e8c8ab1aa42cac9291d2504988b9192414c30ada0e22e659292465049d9c62465ac658ab26a2e49b959292504b6889a3a4ec6492b11a41c6292916e42c6e8858950e2284688c5172494838ad4642e48391f1ba4ec6889498642d0514121e42c6e9d219642c89a1a20e32c5593b282718921563a4a092f25229482889a321568e86b2ee62ca18b694330657cbb8c90fa414979661ec4ac93067936b586590e4ec44c659ae16ea98444d748c14a65a161aa26426d432d62dc9d93125242c4ece9172414c31230d756c4d9412767185626e32471891a262e46b9310c311e4dc5596122e32c948b94642ac64a1a16648c859174146e8898e313e2cc648b92fcc1)
(k 8 23 0xa70ab2fc598b70652326188794a1564685091911a9885590b5545c9410c34ec64885a0a19e41485913192958dd0dd48c2cc658c59866b84d8ab1967183e90b0ab0cb30cbf10b11e41889972216aa86f11a54c5b9410c34ec648dd10b4142dc748cb15a29c5ca561ba918598c31966b85b89b15632ce30ac22e2fd1314a2e46e8d718616e82889aa65049d8c90d716e4ed230cb25e41c929c61ba32c8ca16e78438c326215a8c8659422f43788d0e92dc44c6a9172fca0867a7626e5c8c91ba23e4ed0510516e24c5f8cb14e47489a561ba9183d94319623c8393b35c2f46484494a7189214a474748cb17219e9d9310b33243a4870c31968982e5132fc30cd71ba1862dd2310738cc1)))))
(br 36
(br 90
(k 7 24 0x74986374a089b2524dc8f88ba764ac838a51561864ad191262e48e8be95f11d6442892b276594ac8e92922222aa6aa6223a478dd26e2b2508679a289889889a76a988c9131ba918e710d1ae48d050a52864ece311d18654c499232762c4748d11ba39d0b)
(k 8 27 0x2cccb1ce4dc5b8879d23745592b0e746430d0508126e2ac6a93b48c48c6892623e48d530cb41c26d0d0bd14a3544448118a524988ad1721aa444712764ac508d121a8984d9431964ece30cf1863a44791d1ba39d0b0b31d22ac258cb10e2f4344b718a2349d8c917237410726d132fc42d05089a322d68793b20a45ca08c9216234749861ba9182e4c317e27c5388f20e4ecd713b316718e71fc494948a297d2ee4bc439412d656446a224742dd3b192374738ab0b34ac35d0513b1ce3746ba46196838889592524c49da1a08f4ac9192621e1254749aa3245c9b9231ba28486a2612f30c6793b246a986285b9963a4828dd1ce8583758b38c9d))
(br 90
(k 7 27 0x48c495131ba3246a90711e314858b713616674874a822565385992f27654d311722765f88e9112464f462850d114947492911f4148c86ba5e2dc85986088a266a87522e5846291d26e33c4c8a510b564444e92924ac6894115f4a417c95a32216648a094241c5b99639c50c6183fa76414e3)
(br 12
(k 1 0 0x0)
(br 21
(k 7 27 0x1565b9231620cf2646888f17a5982dd252e4a98918fa50c9d8898ab35c3791711329c648888d522e5f849a1614a594349192523445b94109b4c45c92f2ee21c508c91ae6581c58b28615ca69231aa1ec9793b16e54cb5868a164a46b90517216e749861564ec97943196718250cb19e0cb44c678ad46430d1725e42c9b9072a62dca0889a764a464889a563a442c4d9134345c8899ae25642d050e93745ac628dd15a42c5b8d748c26c6a9c64e8e7)
(k 8 31 0x1110bf44c678a119237444d1920a1d2a0889a2e2266886a8cf60c44d0b0bf54ca186ea461a26b89291329c204748d523a5649494119242c828d7232618464a511e354b695921a4dca08bf26214a3e89497219e6b8c932c2ac9d94126e50c659c639c790ab1432fc9b88f2d63a49492f2824ec9589da0e19e35483a0a20a2ac6196e32441c74a1620a6e842cd115a44c5b92f1ba918479ae15f4949a93d2ca5c4ac98934e584bb8e921a5acad91f26e5249492f2824ac83861a162642fcb710b324cb0dd26e504a19c639c9d))))))))))
(br 219
(br 135
(br 113
(k 1 0 0x0)
(br 109
(k 2 2 0x5c93b)
(br 78
(k 8 27 0x4c48f9370d74ec4f8891562cc738af9435ac5ac85b161ce44d6713b45c5ac9da5e2164ec379171866788e8c30f6a389890b226a785290b0cb2d642cc323a53c55830c9b2cc42d8b07b2d64eca78b32b650c73a2622644b6213130aa18bf26e19e4d84d9122865989da3e286c5885913276ad88993b2ac4746187b51c44ca190b1ae4ec41a9e06888905252474a68d727647c44d6b2b621c858ab34233c4ed4760c3a4898a1986a9865aee1ce2cc648d51364145ca5637416e4d8b324a4ac65a0e22630c5ac9b21620e41485a56226559261662ac898d713620a83859a2235523)
(k 8 24 0x4d88bab650c6193b0ab2765b86193b60c2cd530cb62c56c659352fc8288988297226c52a561ba3a50b0dd1869184d8b314330cd7065a2630cb58ab0c34ec30c6793e2863b8a1913196c191711354c32d8b0b32525f9050cb23229c928c922e2952b0dd13b3a50b0cb1866b8598c31ae9189239c35c858ab1964c4499532b6196a7885b16186438528e92624d865aee126448479664342e435d732a63552b09b1968388e8d517a314538c326a50c688e744c42cdd0b720e2aca98ad1074446aa4616632c4bcb71ae2ac8e93b0cb1d24448c9311ae678658de1ba44d530cb1ae858598ab48c42c658992264ec919a209b1a2918a519e4c4c31ce15818e618b91ce37447a863549490d26e56cc58ab0b323250d2b137474276a18ab48c56c9d8bf1424ad531250ad4c46189914e34473a262a632c618931d23750b12479))))
(br 115
(k 1 0 0x0)
(br 150
(br 109
(k 2 2 0x30c38d3b)
(br 90
(k 6 15 0x4ec4ad171d24446e865a0e16694861a3a2a62cc679311aa41c5c93721a232948dd44c26c5588318624ca98dd42c35c838c318a9189285ba0e414e3)
(br 60
(k 7 28 0x444b318a3451320a45ca391f0de1ec9788f2864ec4f86790e2dc33d0b10d3742ccd71132e444ca71132162e4988c932c4ac598b113e1ec558d72fc41c898dd1ae2b4a99291aa9182ad1322e51c6291f1aa2fc5c90530c4ec9b8c309b50c8f8cb26a414e3)
(k 8 27 0x25645ce924626ca198b2c2354948d126e20e828dd1721232ccd70418329d8bf21a29c4eca187484a5ac558bf30c1ec599432524448398332c41c868ab26a48c688e917231431cbd0e904a3148691113648c50937156468559ae15b20cb30bd0bd0646a89b25641cbf1ba898919132564349498b2b2286bf889a6e22626c928d50f6b588ea8e4ec414932a6858032839492346e8a117e494559051865fc6593726a47c9491d38c41c8c91714e344829112862fc6b93b11717e61812a1a20a45c8398332c41c234e910629c918d71662f4618b90cb20430c7113531430cd111126a354bf1ba8985251324a35c6194712350c498b70d14eca9a162da0649a9c606849850996314588b914e1265b8d10cb35c5986f07b30c50c9d8c341442cc9059d13186638d548c196928b12824148892f2765346b8b91d2558dd0c31ba45c8397e102444928ad38c49))))
(br 109
(k 4 11 0x3f8c32324f48888ca6a49443871a461429889d)
(br 168
(k 8 22 0x45c928559d24348889597e262a18afa3e23a9785fa0e26a828829c6196648718c94ec4348593b2265088993b28638d3710d374374618b310738c2ad0b22e355230cf2b24ec464ab0b3414528c911941c719551194c431471a4611e2cd371411862849b09b0cf2cc618e335c50c30d1d1aa45c828e31ae5f8b910b1d26e883883a0a5049b94f1661193a46595521a47d1310748c22e30d1326e414bf12326e23ca793b2866b891905222504e31721d26e8920d71569d91929e1669b886a621d2474889552c2284ac90d26a47d130d7186918c907d1965f88893d38c474b91ba608fe0a7a528c8595194c49b8d52da5dcac8b91ae5042cc498c322e8e888a762b66a45c96d29e4dc5b93120e4ac598cb5544ecc91ba23a828898e920e4dca191d1aa54c6ea160592cc4d8c31aa3145b8dd48c3748390538cb5)
(br 90
(k 7 20 0x6190d28625e3a5110a545c9b86199e1566e856cc34c444465a0e1668e8aa8b32a632ca19351534c4b98aaa3e4f433d2b27635c9b89ba1a375130b31ae50c5ba4619e30c528619ae1967495316e1ae918931ba858a189b2464bc9d8cb0cb30ce3)
(br 78
(k 7 22 0x50c8c90b1563248b92f2525c48694d06aa3a4652513215621683959246196509022327486788ba3241ca98ab16747c2cd230e942c9793b19223471a2224a22e8cac222e42c528b91323a4b10b30b156c2cccf29a4442cd2313538d050991d26e8838c32163a46e8839c6a082fd1111e3a48692f1ba284d1)
(br 60
(k 7 21 0x898cf12557c41d370cf42cb0861a824f44453114145c444cb26a3244dc919c63a42dc7484da0e2cc498889a24a4478a710b2ac6588ea2e2fc30d1f10b4ac1f445c89102314658ad12a1a49888391a156858409a2222b088e942898b946450c2cd231864d47188ca3a1ae8595f414414dd0415194ac898dd11d3250d)
(k 8 22 0x838e318a0de65871a2e142858e90c3434474b90cb18642c6a91724682850cc319638ca79ae19638cc9068a262ac588c922e35c7197e1d26e8689070a138c62871a2e3a4658b921643432c6190b2b645c91a0a09b33c6197f29e6b8658e332433ca190522e38c6b97e1d26e81a1231a2898c51c62269b85b9d24348584d9960c35ac5299211a2847188f0c347ca79ae0b130c558b7256324a09171c635cbf0bf2e432ca188c98623a7195f0d748c2ad0b4143a4718d713e6e8621562525f8cf28e4ac9b8d50de2345092f22e22ea093b0b314a30d051920cb44c61a162166e84d8c3276374d709b99e57c8b8991aa324628b725e375230a7156224224a538c49)))))))))
(k 1 0 0x0)))))
(br 115
(k 1 0 0x0)
(br 150
(br 12
(k 6 17 0xc32462cc559191725b4958b718a26c294a1996083a9e6a84399e5fc4791f24650c5c8dd17e315130b318644c9d82accb0f64dc838de3246ea162da50c5b91d196718db)
(br 63
(k 8 23 0x4d8cb10e27c568b31722dc5283a48d1662644c495172294c30619962b44787b2466b85c9b6374294568dd38c2ac494c31662c48585099638c748749595043a441ce321a494589234c438c618cb13e6b86a87d10b5645b91d262324588a512538d110b726e2e4d10b936c790a519e2cc8985991d32c32c9b0cf1966b85b8b31ae348b907d1365f8409291321ec5b8d51d22e4528e330c6d96a26a226888e921a3246e8b32521baaf8348b926253c64a3215652905113166918688dd42c1c4659ae2262cc8f91724642c6a85996e0e2658b914a618a09111ba718989b623a2468394120a354948e92c249429c4c87d1c6584929421ba588b88859625848c9311928682fc678c314a8989916e196858c925e136719231628885b9371726885c9b63c821c8589b32c9d8b714a19e32cd71721665f8a791f0b35ac5585f1361ec8b92f2762dc749861364146e9c636cb56f406831)
(br 99
(k 7 22 0x4185f9663a486919131494a79170be1ae298a70fa2dc5c89b1132be53c448bf23e50ccb0d738c6d850cb31ae324718b91366184c844a3a4649892b0b33445b86b0f626ca08a722e2263e8e907d13635c979174945c81bd130b753caf88928647c5f9961ae718db0991ae29c648e317a2945c89b30dbd)
(br 109
(k 2 2 0x9d8b9)
(br 60
(k 8 23 0x20e32c9d92522645cb893125226a4a48b91d29e49468a32196a085586185595a899231aa41c42c812b22328e8d1252888ca91d262374e90d70d22e4959311ba8684690726a2dc6e89b38c50c8588e942494588d10d7162828ad1253549488cac223aa084a852a322b43e91d2622629188590234494a22222474619130fa32ce90cf14326c6b8b11061ae208c52321a45c92b2623250d0a50bd35c618dd13671b7a19649489895ac21442e4d122e5c49892911318632c92a32196a088988f1362dc62c419862948e9312be48c408d1252888a088ba3a4c4e911325e3545686b0f641c5b8bf29e56c4d8c527650c988b9256464afa1a09b41c8291738c37)
(k 7 22 0x166196529050c547432c7d24a53c4d8b72761624c4b692b28641c388d114e434478859963144d8a135c2cc5093b1a227d371192e42ccbf0b306533c5b89f17e26cc309b1867188594319e41caf8a1a5e53c42d470cb47c35c67a5619e9d86791d15a3745c8c31d24946291913e378598c348c33c074d5162508658a72dc4c46889f4dc32c618951625f88e8c338dbd))))))
(br 162
(br 90
(k 8 30 0x21635ccf18d44cb093d2565048f9351aa5b453867a0a3144d8b717224a749171923740af2cc6b99e2dc5089b25629c2ccd10b32267486b98a2e48f9171928c85694320a216928e91369b8859371ae2aa89a1a1aa1ae9197e09942c48cbfa262aca690d26226c5f87b1aa2768f8b922e4bc6285f96e11944ce930c23a858aca5e4f49495314345c749310c32fc2cd1f20e0692ae8c8ab1d2684c18992ce434be9591aa4449295544c45d5b28232445cb7085a0a4dc899550a146424d2516e16e5f8679ae26d2b32c1046291326a29a4eca0a0e474589051ba718db)
(br 60
(k 8 32 0x6888890b4952310b5249791f27a5849499717245c5b96d10b474af885a824d444531044cbf4448392526c48d2b0cf4dc444cb1373a44742f47d15a29c348cb26213f11144c9d07b1825e8c51d2618a10cb20e5b85ea3e0c532d1707b1d22ac6597d1232dc108948e93049b8a12821964094a16e44d2b0c32e5190d70d729432d0714e4ac478990c34f4a48a11aa2c448cb71a218647cb90b94ec35cab4146482dd0b1964c4a19131728684d91922e2a6619b6286414508b111a35c6292913618a8e8b711d4d4274468be186a0888992262529c620a38cdd)
(br 0
(k 8 23 0x2e44688c94219641c9d87b11a828619c636c2cc9187b19e1d2619561b6284c50b716633c4692f13e24c2ccc342c28424d051861d248cab0d7234718559b6172284c50a51ae30c9188d28231474a166086090d324166919131c633c6197e22620c3e9291c63a4dd05f8a144c33cc30a72325592f20a45c35d2311a17e2345093b19e26c6b0bf1662ac1d88f1ec6481f4b311a29474a162263a45e9551aa44450d052820d6919171134342222869da2632c5b97e23411a2acc31ec48cc90d70cb30ca091d14a3a446a16248829ba08926c528dd38c24a8994120e286828a10b3186919171194341865994114a232748bd11a858659920b944cbf0b7374494e33041624d87d0a52cc9291714e1d22cc8b8b114e32cc71432fc5c8659ae9588c8b936c7f)
(br 110
(k 3 3 0x1c622686905)
(br 78
(k 7 27 0x21a4ac978d52fa4949b8928c344c8393b0d548c48cb717a0812acc50c55041aa9294220e378829722c44944dcab3a44dcdb0cb2566489a91d222494629c61c636c314c314a468468c324a2c4509a20cf44c7189dada57c6288f26e26e8691f07d4ac30c1f4b726e598ad123226838899725f8b09192465c4988b115a344d7)
(br 12
(k 6 16 0x22247c959131d245c6288ca1a4dc26c82a0e1aa508919c636c1bc6788f11a3149789318627d0b19216626c6495f17232cbf)
(br 18
(k 6 21 0x5d17a3143895515a29e468468fa1565c8919325c458898a8229c4948c8db23e5088c8a134432d1711943432cc91491a226c5b88d17a4345c85ea0e2c46a8db1c6828558c31964ac508c918a38cbf)
(k 8 31 0x16b30c9d8ab16e32c9b8839aa1868b9411d220a868475132fc648294cf20e504919051921f48ba563142f4508a538c414db0ab16e2264746b89f2cc588a51d25045e88d42c2168282e88314e2951924a264aa86f26e50429d350a22324d437905474b685c96e16616888a1a26c2acc504d21a5082e9aa1b638ca18c51861c47d0ab2f422265992106568659192865f81bce32162ac4c8c3234af0af0fa29c304b31322c4508c929a5ac468bd0ab2262223897e216978598f6222568469373442ac8f0c30bf44cd51052dc15e8c9252622b45894145c32c8988999e42c2ccb741c44c8c907314204a09250e274885882a562dc468ab0a716e618bf13744d0d0cf1562dc9d8688cb30c748bf19c45c619b623a4446191724a142528b138c414414cb17e2ac5088b9b644c6297225642c4d8a126e2345f861a2620a7183289a9c6918ab35c31))))))))
(br 171
(br 87
(br 90
(k 6 25 0x1234444c8ad25e45ca791f1aa29c5c8dd18a2865f91313623c2cce909ba465cc5c88f25e4ec5891335c8286a88f1d226cab14f2dc3444bd7122656c74889a6225eb088ca0e262a0864881434cb0cb156718db)
(br 180
(k 8 25 0x42c2cca1913464889832d64dc474a111356c50d5f282324444928b71aa2b5230d529e4c48989b172838949312224145baa61052ac61a763a42cc8590729e50c4ad312b626c9d820d0b44c26c8d0cb10b314ab0cb1566b8e927435c6788596660c3554312644d0d11928647cb592320e4acac85f9ae2869895b1362168986b89e996444a08b92ac2ac61a7623a748858d728644c8fa1a128898c30bf2cc658a513b4c448cd51425049b90719226c2ac8c907192414cf1132222945c8d52be3244c91720a2c4a0a3a2327485f8cb28644c5ba1a18865871162284e312336c38cdd)
(k 8 22 0x53c9891d11d3249d84190b2842cd231ae2324d8619231d255855a2614142c9793b14e2b4918d10a12cc5c8c517a9b8558c32342cc618cb2562c4ad97e2762ace312336c42c41c568d548c5f89b1115544695f16e3242fd0d0c545ca08e90a520e344629131d235c5f8ad1411925e8b946429e504ac9070a659ccb1868284788d14229ce31b60c8a68568b748c9889ba5628444c5f1124444d95b16621635c8b8ab33c32c8990541c30c858b920e9d8899d2166262659131628689d9c62466d93a20a434dd)))
(br 78
(br 90
(k 7 23 0x26c898b319e23c538d116e37474885a1a22642c7491d23e324a090520e56ccb09316609b4c4cb1192943d90716e2c4688e91ba2268688e9052e430c6e99e0c88990b0de27caf8899861ec9d8b71ba48c30c6599e0d62526597e1b850cc311e2649793515a29c5590b18a33c688b71d237442d0d14123a44c6893132dbd08e99653c858b32269583893111e2b44c8d11626b86189a94a718db)
(br 180
(k 8 24 0xcb25644c5050b0b92cc4c89d9a232441d231b638c196898d118a5645c91711f264af87b16e354a09051b638c649861112fc529372162cc658c91362e48691920a36c7d06909b226988410c30fa2dd191192942626188d1944349191365430d4110726e438b90c3414648628bf1195c4a08e914a2e4828b14744645289b26a2c4438b95b430c5f92b26e2946490521a26c2fd1356419053a262326889b20e57c9b8872823248688c8fa196828989721861368993b1565f8899c620a6d86e13232c838e31626b8898a715a4f4988bf13623a838c923e4bc869411c636c5c9422263a4dd)
(br 60
(k 8 20 0x15614a2e53123a2345888596e172828c92464ec6e8898ab1725f85287d38c2fc32c8ea3238ca090529a47c678388cb4c438cc925e61861861a3a3744791f0e32fc30d6b11f2cc30d310b356c41c9b1720a542d2b0c920a41c8695314a4accb0c3196262919371a2284868e31ba8988292b2164dc4d84da263744dd2f0b1324a0ab2de88c8bf14a2e4508b120a1a245ccf1923743445fa460fa718659232be3143d88f9321965b90519238c6a9861b8988589322b47188f35c2e4db)
(k 8 26 0x42c8994f28e4d49e92f26e47c6b885a0e1132ac8d1922269d8839362c24c52b07d3a4474a093b2b2828558a78c342c5c88ca2615b20c5f1921965f8899362dc35498a5621630c83a760fa748321132ac8288f13235456883a222325b93b05f3a42ac9ba4a166276888ad26e41c6b8b920a2765597e1b8b583a95650c445052ce1a2234449410cb4643e86f18a23c838a4a0a858949363245b89b8d720e9d8899314ac474e96f426c4c4cb22686850cc314a2dce310510742c8983e9c6504688b9284414749ba28248cdb))))
(br 63
(br 27
(k 7 21 0x5983d9863546792b16e32c9b8e912341c2dc5f91a186294c90b32842ac618b11728285f91920a2dc5c8b12be868919b61566e86b8dd38c4ac9191317219e658d7162226508c920a14a35d0b08f9622f4528e918a3445c8c920a618469b61ae30ce31ba3c85983e97e2dc8e8cf1ae28626c6b99611d44c1c51916e1ec9d8e31ae564748a530c2b45293715635c5989f1a44a4b90d716642c5c88122648d2b1b65a80d)
(br 222
(k 7 21 0x988a1216524588d12c221694850aaa5041c4e90ab23430cc90588bd2fc558c944426c32cc31568286590b22623464a1a14a7183e8e3106344dd12336c3549494126e2ac658e90bd1ae294a0931196314508d11728c8659921862ac91a0a19242c89a1a1866d8618a538c42cdd1e434426cbf1ae23c558b71ba23e216a18c916e56c979961ba464e90b3226868618dd38c32cb90d71362e489a5636cb5)
(k 8 24 0x50444d232564dc9792926a45c8588d09b2ac5b888992282748344a505fa265e85292a2b46b8a10bd32442c5ba9e2e51905b97e45c9d8b111a3243da1a1ae718db0c31b632c5c8a515638d0510d1c6264dd10b10b32c598b922624a9b8a093623a558b71d217e2dc568a11562e48294f1928c8618cb26e54c9484790623a5c86891a45c4c4ab1193a42ac61a0ad28a190b22245c4693b2261ec558871928684d9b620a6e84f8a71b62dc55917186374e30c44ec8986b13641c9586b8d142c41ccb1191294c4e90cb32430c559234144ac859134342e4db0bf1ae30ce310b3747906b19642c5992b2321664d8a510635c35c8f0c32e48b89d8c32ac2fa559d219630c55a0a25644c858d7192868829ba14a374509c62466d81a25e45c9888919e41c659051ba16e9184d8f643435c6191322e50cc29231ba8589a8c31ba718478b91ae26c89a5636cb5)))
(br 99
(k 8 22 0xa71663a46294f1c632c6d861a2620a4d86b913284414b90d70f633c4d92316655829c618e34145e8ad2261864691918a26c26c899422164bc629412b64ec74923166558829721c664b7a22638c658b92fc6e86851d10b4649891110b44c619412862267491f11123a2e498a4a16630c9d8b715a28455a4618648c82a2e1623545e97e20e648dd09793b42c618b90cb44c6a88919e4c4a09170ab3a435467a0e19644cbf192375690d71362e46e8b7192868899c636c19)
(br 12
(k 1 0 0x0)
(br 60
(k 8 25 0x558a19ae3445c91f2be32c5093d25650432d0726e33c444e911325235244d310ca2846888e9022624d8748fa17a3893717741cb689891e156a785b9728c86599237435c658b920e375050d714e2945b8c338c4ac858dd17244d0d09b36c2dc48cd71665dc4389b0ab33ca78b925626235ccb0cb1ae8688b8e3166375131232262ac1ad112761ba7197e26a252658e90cb204588b72823446ea1636c0fa948b71aa32c6888e9d22e426d051b61d24d48c89b17a5586a9191363448d19238cc36f417e35c478871364dd25192294829351ba0fa9e8899723a435c899a91722dd190ad1191f4a10b936c1ae858cb1b616689a1a136a08868e90e2204588d517e2e42e5131424ad1d08c9862d4718bf19e41c41c899362c4508c91ba4343a52b15b156918db4c437)
(k 7 19 0xd71864ac6a8cb17d3a44448b97d24630d130cb0d742c61a0a25644d0d1612225646793126e928659421869d86589b2dc44c6193b2fc44ce310710b4645692f1aa3a44ac89a1a13630c89a222224646893149433c6a9421869d8898d715651c9793b0f648c618dd0c333c4f8de2e630c6e9232dc53cb38d72462f4928a10be1ac4d8c927627d371131865f83e9c6de8db)))))))
(br 78
(k 8 36 0x6189597e4dc50c46483156928618ea186be842cc317c474b710e50430cc90b59869185f9722168284d891a222c47493520aac8829ba22621a4389b172508559131d29d8598c30c332c8587529e1f4438b71624ec47d410e92945c885a0a216648a093114e2e468a5619e354a11ba16e16e9292f0e2355230dc0ab464b295914241c6aa2654cc487b21a306aa95b2d657c45c8996b50c5b92f13742c32d292821369588894a256648b91ba41444c8ea461d22ac89a76c0832cab1d2344568b11663145c8bd08742c1569b93b294648dd12b4142952308ba26554a096b23e48c85891932234a990516e4ec44cd525e324c36f420c4c88f20e2c4689ae26a4948e8c314a71832d191563545686197e1ac5887b1a2232b595b0b729430d2f23e4aca0889a7624643833d1926c9b84393b41c1f4a11194a4648e920a3742ac858cb4342fc618d11ba284b90ad11e32cd70c917e2dc8e8c338c7909b23e45cdb)
(br 60
(k 8 22 0x1232321626b8b921a57c57d3b1294dca088ca0e226508c91234143a465a1624a4a4a093538c26ea087d172324af8a11ae9885b8bf1964a46b8d51a22e4af88ca0a3a42dce3111324c312b12544caf93715542c42d4110b1d24686b9131622e50d2762168286b8b748c45c8289b16e718c9111071464a08d51a22e45b9050b138c648e930dbd07d1c62ccdb1230d741435ce319641c749191054ac30d0b0c50b738c9590b1323545c8e947420a8e89b17286832c8888f4648e8b926e41c748e321a8985c9b61b82e5191963a432d071132849b889a1a2da958919921072cd050b71d2858658bf25235c6a8d11192e4af8e9192414c30a522e414619c61726db021c635cdd)
(br 18
(k 1 0 0x0)
(br 180
(k 7 24 0x858e92a62fc918c514e2161f46499614aa18b91372322846a93b14e45c918b944c26ce311322e4bc8f9532d61bc468cb2b25046493b1d248c7198620a6d8b58cb1364aca393b1c66b85590b16e30c4688f1723548b8c92525049d8a197e41432c479132b25049b8b94ac44c5f8d514a9185c9b609617c6b8c329a294649c6c085b9ba0c4de867)
(br 63
(k 8 26 0x17e09b2fd131d21d25988997229c44cd70a121a47c9792915a464598b91ae6585f8a125e2ac3e91727621c918b94944747495922635c9d85f8ae2d6a989b30c48c4448b9232324a49b97e2ac468871d22945c89d9ae23a4444c8b121686844cd528416e5fa0e27642c529921ae2dc4795b26e2e4838b325642d051ba1b8658ad18a2f44687b16642c588b714a35c5c9410bf1429593b0b74146489b8ab48c464918bf1361ec3253b11a4bc5b8e909da1a8298621a6eb7a2623246e94138c44c618b92b21bcaa88d20a53c5b8d71054ec294c90b322650c6b8b94ac35d230cb2265f89191738c1565048b8e930c5b8d70fa234508c90cb1ae9589b8ab16e4ec748c933c3152312322632cbf11738c370b7374c109b1d2374538bf17235c21c5591925e35c5c8c932c2fc5089911e29c5b8b910e45c9da4a2864ec528e911935c8989b30c2846b89b2822b46e8b724a2fce30c44c4db)
(k 7 28 0x20e8e90d24a47cb589b2b6142958652be55441d3b2865643e855a6235c35c8d11915621c8f8d72764186593525e5ccad93d23e4c4c911948c23c678871362346b9611724346aa262162f46b8a11aa324828a713627c91a6e3b66d84d9c624644c678e32fc2dcdd))))))))))))))),
(br 135
(br 109
(k 7 23 0x25615f18a4453111b2b6a7ac622c0ca23517256b98564b922e91953022d1f60c22d732a64dc9192b25e2242f8bd4ec294cf08b96e3888f93e24641c9593638c4c4b30cb0b726c6793223e20c264c5222194294cb0de31c719862a653c678c31c6b5919)
(br 113
(k 1 0 0x0)
(br 133
(k 8 29 0xa1a0a5dcad92318a2f4b925251c9b8991aa4bca68cf26a4446181325996e1865e8b109d3442b85e91e58c4985591227c3b8618be172638a199e1aa30c4f92b1bc30d2314239c32cad4945045e93725e2349696526a4446489f18e33c56a32053d412dc3692926e2242ccc316239d2519e3551d0d9ab21a2196474b324a31e33cab4dcb58619732225652f092b064a49a92125a524c597323a26c3b90657c49849a8619eb1859a3223c4dc6188da3a50c499212be4bcb19122b6534498895dc33d530d39932a6344a18792cd2b06d0872f4bb8c312658cb59532b6504a192b53cd709591d2be464d71412f4aa85dd2f2d6444af91b60c1254bcd72561bcb5a9206bab6598c753432d43126236a991728e3546489f2462dc528f61361eca495312621c4f8c32865a4679374ec5249292f26e1ec448ab2321962f44399e748dd)
(br 101
(k 8 29 0x8f24a2e53126e2ac4c52f1ae2cc6490520e47c53d5b12f434c79bb3365dc949170979ae2dcaf861a3e434928b925221abb86bab651c66c98a9e25e8b8a199216e83a362364345293126e41ccb95126a35d5906b9725656b0414a52e4838ab2ca1ec9289911a4d46a8a1a6226d2b1292224d43793725e116b98869a20a53552b05b9225f89911211629d050a68a541463d112520ec4c51730c186539262c6244ab0539861bc889511564d4c912d26c63c6199e2524846792f25a31ce94ec1d25b88d0be2844c8891662ac9590d24a35c5c8c93141a2a18a0a5e141445632e64344c56d11b5e44c55b25645cb59251ae8c85653517e29c959372925449693b136464648528d11d249498a522e4868c516641d13)
(br 97
(k 8 26 0x4ed1126e33c4a95329a246414888272c22f448c244538da628889a22543145f11211a52a3e20a444990b596348d25098a86258b1847cb91316d42f89526e9db3605b97e8f8f61ce59812c9f35429e39c629312862253b13233c9b8b343450d2f11127a4a4ac8a72623245c91d1ce45c314992ee24a9183c9aa1ec498cf14a07b25218d3129e1c45b8a71232b2928e722e0bf2cd053444c414c448b324a8f9370a5234494b923a24c9125e1531ce45cc592525e4b4b726218a3444a91a224af8cf28686a3605fa46564aa87b1724bcaf9512d61aca798b494539562625ac18c9e92d31e5ac6286b2a29b97729e57ccd82753554c2751d21a4a44a5251265ccd7)
(br 115
(k 1 0 0x0)
(br 137
(k 7 28 0x4aca3a4a54ca894f11b2765ac354c9286484932b6464838a72fc528830de264868871ba20e464949d217e5c8748bf3142c4d112320e4d85e96657c2ccd70d12364a4748ab1aa28e56d250ab1bc4d4870ab24c648cd8ab1475ac4695b28654c9b93b2fccf)
(k 8 39 0x29e5b8a68c74ec8892d0be59c448c50639d20e947c3b8892e6564a792d28e4bc929172e4494b12925451d26e1ec0a724a4bcb7106524508b91624dca39514750712914a4695f26a0d6498a992f16262cb292d222a185292334431d191252fc828d519220e4dca196d26a4648b96b17e678a7937166558679ba434345310ab4ac14326c9287b33cbf95b0ca2444c8a70de284828d511e2f42fd1f21a47462856a0e20e498772ce21c26cdd04f9364182224590721a4a4bb86f1264d96753c5c95325632424a8390d141324a788320a20a5c92b25247c9796645c558888c5106284928a717e5ac978ab192524a395317a19e59a328d84742cd3546ca9897a3225e5cd110ab3148395111b50c4188f2be24cd7))))))))
(br 141
(br 115
(k 1 0 0x0)
(br 140
(k 8 26 0x65854d4f2622dd2918a27c2dc6585ba82434b3865ac64dc29cc508999e5f8a99561a23148692d26e2fc4491651c3446289b15629c5f8c126e51c67877282a796b20a888c38c54bc83865a162225e816e4ac9893d25a4a4b591f53cb925e4d48996604297a598812526142f85999e19e658678f60f642c4d9375ac2b4d114620a2ccc105199e5ac3793e2ee53c5088329c2f56326243433d1320e6b9230b30be1bc678659131422cd3113e29e8684694a4bc61d4120e48c8290b32444c5088318a156598892b657c5b8949692ee5c8c497e48c83a4a17a4f4db)
(br 133
(k 8 32 0x49432c25a51cb741c4fa824449493526e196678aaaa61726888e85c8c3564929612228692f14f234494a094f05c96630c1a2428bd33c4d8868c51724f84aa5a172658ad14111d4b5110cf1862f88291e30292a6e29e418b9a5e1ec4dcc10b1284a99072526b89291d0ab18a434d72be2b427cb90f621a609070b12845b9770c34bd8310524a24cd792916e57cbb90d0d741d4308ba8230c29a558bd2ce54c8892925e5ccd721ab18678c514225a86865a0a9d85b94f11a554af93719e5282849b8cf2be929632224a49788d2862ad2314f2824dc37917324748dd)
(br 98
(k 8 31 0x1410fa4842f9472b253c96898a6e23cbf1c61862fcd70c62641814dc4c9ae55896a2611218632d3117a5044f8519c62acc90b730511172131324bb859a2626c2dce325a26e5e889a563a44c4d72823051d0ab16632c6b87d1865047909f0f63045691f2be44c718790ab20c658b311329c2ad2f0ab3244d8b727a4ac748b955430cdb0459925089895b1ae22417e619354b4408630ea26cb995f09f4dc4c8c11222cc899a202154d0e22243e92d2ea5946089115a98a22284598ab1322f4648e91c64749a93d2be2e5230c1099142559672622d63e8871221dc5e8e922629e4bcd737444d250b713738c6b8db0b948d07)
(br 91
(k 8 24 0x7b09d0ad244bf4448b93d25636c9284949aa625089891f252494888da0529b6a092d1622f46192529a4a4b908897e608b308d33c12958c379861a29d92f12117236c6595f43421a619295643052b0a48a147d3519e828538c322e4bc9a92508d294829c60bf34445c929c6918af8b311e65c4b56d23e50cb190d2a6494958a7a6233d0712d2464a4a784351130c4c88296641c434a126a4acc909686897e2648f95b34638c53a2241c4d5411722cc95898a5218c508bd26c20e828ad9662a6b9851abe4ec6192f2520b941c5393b4c464d2d24620e9286790d2ce53c9689f10618c4c8b317a5cc9d936292718a7a221928b93547415f2449292926a474648bf0da988c10f648c22e6595b2be554919350c222c379292424748884714e5289b166558d195b09b33a2fcb39314acaa820d1d4d44c58f12b4b4a988e9161064151711757ca184ca3e344dd)
(br 154
(k 8 30 0x29208b2fc14e56c528adac64b4c313a26d1f12620c56d13344444bd1492ac648d505fa268e86891323e304978a511d3549093d192988988829aea085f8538632c24dcab14a2c4a389925e3446b89f2849188985e97e6e814e5fa2214e6b8a527a524ac9290bf4c4688a1246374ad0554b5850b02829ae324ca9290d7142488a51362b4919310cf474b322e20a1826e8cb15a344968a51aa4a48ba561861929891338c156619d218f14226c9588f2fc5986313e21c8f8d11863a4718d726e48d25)
(k 8 29 0x4a5130bf47432ca51ba17e718519321a26b87193e1ae19e8e9111123a4ab1411c6648458dd19eb586b8e31ba5e8989b61d213217e688d717a62474a2247c7192b0cf41c9186b9ba4d8af8dd29c35caf94725a10e988db19e25a6a9971922ac97923252474749862269e84d861abe154c48630e213268851a0a20c438c12564f430c26d6d1064143187113221d3b06791a4f8a79aa149234cb14217e648a715a4bc6d8b91668681628986d1822f45684fa3e1864189921a294a0a220bf444448a511e2645e94115f344568d719e468b9061a3e4dc679292fa5245e93d2be11a529471472e464893256828a106ba0a4ac9896604fa225f84c52d2925945e93d28e434db8a34ec3197714a2b4284cb2562e4598d726c18d0705c9414c5230cf3742226194915a41ce350c41c6792313e4b4748a710e264568b31ae38c6592917a2ac474a394344c61a4a2622c47198917a10a619231d237517)))))))
(br 144
(br 109
(k 6 26 0x12b2dc468c51362b51f142564b19532fe1724b56b2aa4f4a38829564dc2d69d92b4bc53d1916118651cb58ab2be4f4b188f45c5352326224638cd50a9a9e838e7)
(br 115
(k 1 0 0x0)
(br 133
(br 110
(k 1 0 0x0)
(br 130
(k 7 24 0xcb41d730cb4acb58a79a231c344b30499626b8cf13e1723446b94f16d6148c895a925dc6a8cf29a3781328395b232a08b34bc29a31cb913e264598d51ae458a788c88e5359b05ca8235c4ad4f26a354a69062864bd5f0cb2b63053b1861072e4a28a198621c50c9f096a8e6b87b0cb534978890c332441cd50a198667a1a12b1495045095b1aa5b9292be54c51cd711233c6193b4742bc5c88d25a4744f8d529a30c679562d626441d1948c23d17)
(k 8 26 0xb70b92cc2821ec4192b4944acb315e224a991712553c609564742ad130c998523a2e4a122e2aaa094a1412522f48ea56468659aa2264ec4699e2d62aaa79922261a2a1a460b10d532c9925e2e416ebc9672aa5b4659432be254a4a8216e5986599e149474c90b91552dc58a4a1426882ccb694d5054f0c71472ccd741c2dc64907182534679792d62e48e8d729e8683b8979252cca18bd19e19e6b8d112d234528892466182851d3a4234a78bd0cb35c678c914a20e57d6b21a1ae968a79a25b428a65a2e16533c8b94f0bd4942acd716b4ad1317d2ca9185e8cf4bd19)))
(br 113
(k 6 19 0x27a2d632d370af14283891a562263d85096e50c4f91f1234bc14283891a228e85ba622266b91711117e618a1861aaa8285e8d7226928dd)
(br 137
(br 110
(k 1 0 0x0)
(k 8 36 0x48c48d3b26e56c3d8d716617e474968ad95a2949b9290bf4445985fa46246748d74d404597e2a9954d4bd12333c4d42fc6599e68828e29c931a22246095b2565f84f0be47c29ccb11e35c598b699e21c48d371322be5cc5688310e47c578a32da4dca88b3196508e22223542accf1925cc83a9e06a90d10648c458e915e60d3b20e5558f2a251ca19b723e4dcb389914a23c3a43199e53c3b92b055a46638659422cc29cbd26c0cf2868888b31e5f87923e4ac17e889b721a21c498c71d22e4659674ec369850ab1aa6085f8de17e4193120e5cc59a4a1061d29a8c945c19e2fd292221a29193115541cb691d0d545c9582da56a5a45ce90688bf48cac8cb23a444b98b10fa354a79551324dcc108b1d2434b69172624dc8e8b11325082b4cf2f445c5554f32448c74956468658688a53a49287d11653c539071661d245cbd17235c5f8c94641565f9250be47c4786f13231c609071960ab1328890748cc5))
(k 8 33 0x2c616b2b62cc9a94114aa191147c9295928e29a3a45b8a717a5244dd0d19e4f4928d51512e4568c51269d862a5e25e6493110d47456d070419662fd2b02dd0517e24d2b284354889361668c84144d4468bf16e354518c530d1f0834dc508a699214e4488f96620a1bd4f08291a5545094a2224d88f9725649e8ad8b925e3049b8c915e9585799e3a418233cbf49416e82a0e28a8c886a626588c8b92aa2c45e8c92924dc5692511a314618d52be33c9a94d27a4a49891d1363a4ab09d88296e30c9e96b2b25cccb19e4b49888f2be3248c91d45c6e84bc418bf28228d070b94ac6491d17a354888474a331441ce90e94ec559311ba45c61a4622224c4f92f25233c9e8c517e4949889b1ba474869072322ccd7))))))
(br 150
(br 81
(k 8 29 0x1963443d865a2e35c9a92b0bf4945589b1d247450c6b92924a43498a3e19652865a0e39c3a4dd020d31167494a89a23a4cd93d2522e45091f20a5ac559352561d28b88719225e2fcdd1ce9187490719650d1910d29a2524948ca8632cb30c9143234444d50cf2fc0c9444948cf2fc8b8f60cf1bcab03da2e4aca51ba48c1ec6e93219e324b11192223e8bd0529961aaa1afe24626a679d22866b891a0e0e217e918a12322ac6291749414e7493124641c8b8a519e3746ba3a0834a48e96639d130509074942850d05096268857a82226948c91132cc224689174145e86598a20a5c8265072941532b4c49612aa324cf17a2aca494524a8c8868d12a650c5993b18a4a48891915627c6796e03e9724650747432cc31ba39d0b11713b474929c60e70dea693725e32c8392b21a464db)
(br 87
(br 36
(k 8 28 0x1aa0d14452311a45c478ad1724747490712626c958a11922ac33cdd11120e8c8d709dab62766788b9d214a9587117228659888a6235c8399612350c468b926a3148c8a110656c1b43d95624a6589929e23252864a0e374464568990fa3a44999e0d51328890d2324a48e9350cf53c458a716b3749b04c99e9b8a99ae222688b344c21a899250a2a4a6a8b71662f45c85ca0a24a4353b13b24a52467a8221a588a0a22196628899a211a2b44194121a464928a135c5344c8d522235d1d10d16661a1608d4446e9c639c47c918e711e4acdb)
(br 201
(k 7 26 0x6a85592344447a263a44bd0713e47c4950d2e654ca18d720a2cc474344a69ae4dc898b3276282678ab0ab49464a161d28b8688aca465ac858ab23a3a4c310d13545c98855a4a30ca688c9d219e324aa94121a30cad9472a65fc3b84728620cb3861a6e42d1111341c5f88594f276828959ae6586452324a374959c62466d8e7)
(br 231
(br 48
(k 7 22 0x1922222568c8d124a284cb17e2569886195639c499050e95344d8749ba222919070cb2cc33c32d171ba3a45c8bf14e162688b31ae39d1315b1254dca392f07750cbb8d127627c8b8b5aa65342dd23099474284b311324c618e742c32c888dd24a7188f91927648cdb)
(br 109
(k 3 4 0x23e4649d923)
(br 18
(k 7 25 0x47c32c92a5623a74861a1a14a30d311ba0f647d2312b2cc4d8ad8cb41c444a18b31ce345190cb19e3248390d18a48c5c8dd0c94c45f820d1729c32cd711d2cc688e744c4949b8b11662f46789325235c1f4b91923149190d12544c8e9110c9464468a9a2e19261850445c8318654ccb172558e742c4ac53888986494e3)
(br 54
(k 7 25 0x26223c9a8bf1ce4a4b592b20a4944991d1363a46b8ab1ba2568f888a4615a286659661968386892b46445c20432d4f234928a11ba17e41846a6222232c9b9561966b8b31a239d13089a4a2248b94d0a1344615231662f4498869112343e84c9922768286894a22e8e88698639d0b0a7186494e3)
(br 42
(k 7 22 0x5b882a0e30c4ac6b91320e33ccb0679968c8ad0ad3542cc65a621ba718a09d21412ac6a8c515a928658c917e17e6189312f29c7484c8c517e30cab0ab35c224e320a888254e310b41c678a50f63742ace92c430c528c512a27c5891315a4948889b2322fc739a20d542c8b90509929498852a264d44f8dd1052cc919411622ac325191d21d28e8bf1ae38ca1)
(k 8 23 0x23482865a3e4ac30cbf1d235c928e71252ac2224498a1d28e888a4626c47cdd095a1a598958cb41c34495a3224c58452844ab61626790724637445d3117e09b355250b13446b8b31ce89832d0510524c9d89b1421aa9291322221a284c910513255852a3247420c55a2e21a2ccc31ce8584d51120e718618e90469122dc5293132c3a4930e9474434c511148c4d88f9ba14332cb315b1968386889aa568c8294cb19e2b49290d20e48c5c8dd1232fc26c46a6229e6288b94e35c598d11ce898958a7186494e30cf19231483911232142928d712620e5c8b311348ca091d0cb2222e4629562b2618e742c19))))))
(br 115
(k 1 0 0x0)
(br 48
(k 7 23 0x33c95865a62474558e912b3748388696635c4d44990d1964a4a491914e4c48b8b914a374838d71d222e8e8d116689856d7316133c4bd0728e4d4bb9530cf50c22d230a12cc33c5bad61165888292630d0b11120e374929c62464dc8c96b11e4acdb)
(br 42
(k 7 29 0x162222679351722fc508888cb35422d1d065a4a4c8888722225e87d08b0f624c9a88d14a2f52b14e0c548d410993442fcc323e0a52ad17111324474b31114a441c89844a162cc4d8c325233d0d1ba28a35c868a710748c8b94d1aa24c8f88f9862a68e91129e4ec55a0a2261bc508dd3a430c37498a464ac929c608d32c648b3156284858d124a2fd1913b2464acdb)
(br 30
(k 7 20 0x6796620a434c322e26c5588f9ba24c8c8d70cf0894ac4353b1722946b93114241ccb0991111d2659432d620c838a72e648c5f88387b0d2928559ae19e9b8b31a28984150d26e44c6496b1421068891d22e1928c89da4a2a64dcab0cb30d0b11120a7189894f1864acdb)
(br 12
(k 7 20 0x2d63a4918a520e2465992b2b645c6e9191262ac1f44a53b13b4c4598a517241ccb0839962cc9d93635c2ac6e9191d214a6590717235c20445c8d33c33c749071ba4c43e8b926c2f45598a2cc68a26196172588bd0a135c67919192504285250cb132354ab0cf23a9188396e19661a1611a24a8890538c284db)
(k 8 27 0x234448839962644d91908d2b4539051621625c82f5432e66b89b8d519695892a462565285c505186464d1037a0a718688cb4c441c6287b0a626c558a512533c65865932344235310fa29d130e31566d85e9192cc2ac688c59864ac718cb11e5f82354327629c9597318614aa08b11114144dc41ae220a9181950534430d311051ae2ac9310726c444e30e31566d8528cf0ad35c5e8b918a262658a71a28984c9192cc1c44dcc315a41c6588f2fdbd09891a53c4d8b91664ac8f91d18617242c4188d414948ab1d215635d2514e20a8b861a1a11742c438712622cc6da3217235c659071621c45993124689830c83246264d107111144c558cb16623c839192fd99098a224344c4d529a4bc5b9072826487190d3744348991f246166928ab18a464a79311ae26c48ce31d236ca1)))))))))
(br 99
(br 109
(k 3 4 0x1c64bc95923)
(br 51
(k 7 19 0x9791110d4ac7492519e48c598dd20e20e48c631071968c86598a1664d89191747c222558589d229c9b8508e250c9290d2322e46488e9663144d8e744c2cc378ab0b330c8989f19e48c414a51133242dd1d2322568b8dd1ce85888907196494e3)
(br 36
(k 7 19 0x18611a869051ae3146e91f20e4644d8828a1a6235ccb0e90be2fc4788b0ab48c499311ba294838d50931622944c9371ce23c4195b50c49417ea19aa41c6888f1ce4d89196620e65a260a524a5c8bd2524446791d0a11666b91909ba0e26c658b344c234c30979ae44c4d95623a35c528c327c648dd1ce858448ad17e414e3)
(k 8 28 0x18647c538a51364ac354cb1192ac91905172284648bf16637426c8e8cb41c6b8568379232c233ce911e41c4d867a4a17e6a891891926a185293120e6584790732433cb344c44c44d0729a48ca18b310d57c978869aa2f41bcd719e226559190ab172928828ab30c41cc90d727c6ea1623e48c8b90524a718e708315612b4c4cb14a4146b89b1ba47c414b30b3196838598cb46448c538d517a17cb08c91624c48f8a519e2e44d85397e37448d0709b2326886ea1a14a2ac9499623a32c6e90731433cb312349473a2624a33c3784ecab444828a52a648c8384ed252a61f49a8a517a4a433d1144c27c3790d26e5c889a3a186648dd12546444c55a2e39d0b098a2248ca192538dcf))))
(br 69
(br 51
(k 7 21 0x25e30c1ed1111d4148f86f13e33c2e46ba0e22241cbf059a2630d2312b18633ca5153226988658b91868b8dd10b11a4c4898d71ba8688891723a41ce303551317a1444fa221968692325233c5290523a3a46e92f4ec294989b60d52fc7192f13248c678b71ba648e7)
(br 115
(k 1 0 0x0)
(br 201
(k 7 22 0x11113511e50c9da261d26e85fa0e19e8691714a216688b90d121a2fd050b94944ac9290d20a50c5294e11d42cb3037a2233c6e91f20e44cd71131a235d3112521a42c2acd723a4d48b8e930c26c7495321a47c444a1a622e421d0529a4dc618b319e41c6b99626e0e28b92f24a414839c611f53cdb)
(k 8 36 0x958b92624745e8e918a47c4a8ad06f26c9d84d91a15c498c305e0b932c872be50c0e921ccb44c23ca70be1263b88593e172508234bd0cb414d70d71d230ccf0c311f2645e4cb2261867488ca4a4ad370c309b56ce313b2a66d8749ba1862cc898e91b65583586792518a4c50711130c414b30ee324718a11b62ac89a462762ac9289b13e3746b90d19e4148f8cb16e21a6193711e16632d2b089a223145b93725647c5c907166494ad11138c44d192fc3a4628bd0c5234568a71ba2ac5988f10b4643a486a562843449591d13b435051191a24349b91729e4c48f8651052cc538ab24a284b90559864dc9597e13b444599250ae1bc3149a956344568a513223c8b90b10e898928ad22229c898dd17e2e429c7120e23cd70b719e4c445ca5226314888a717e2b444c9b1ae41ccb044a224948e90520e718678b936c49))))
(br 60
(k 8 26 0x1311ae256828588bd15a4949892b47c5c91d15346445ce90cf2fc4d8dd20e0cb414528ad17a284a388713e564988ab19233c7389b24a4649196620e628648b31aa33c4d8d74342c46e8d519e284a48b918a41c6b888a32156929230b134474832d534345984648699e374918e94a43a48c8b117a2e5171ce8982e52508f32ca992b2222246887d11a44c434cf0a148c2ccc914a3742e46ba0a26e44d290b74644944ed132568b811e5ba0e33c6a91147448c5998639d0b091a622d68b91f23a414a493516b3749589b24a7185b93514148ca396b1ce4dc978ab19e4ec4dd1121a464db)
(br 51
(k 7 27 0x2accf1ba22224a9597e3445b8e90b74342fc8990d16e35cb312b21634455a0a1d28b8648bf14e2e46a8d127a53ca39530f64c49d937246474559171d2294c30a51aa494988ad1721c44d943119284468b717e20c495371295242dcc50ab3a42952b23e1862dd0d10d2cc4ad0732c7384155111a2dca1882a92494839c618a30c5e90521a464db)
(k 8 23 0x30c8692f1564ac5c92323a186828a5136374738d71232cc2cc65a0e1ba2fc508b910e20ea793509b29c494711660bf1c4c90cf18c2ccc512535c2ac8d0cb0e22345ca2e17e688e744c1bc588ad09b354688c517a32435ca111e0d132ca50c32e42cc6589b1865b8678b396e9d883a3a21a4f8dd1ce8589b92327a29a8292528647c8389b1ba7188391f21a276918e736c444495130bf464838c917224c5b8c51a23748f86e8a13a444d0d11d1ae4acb309916e2ad050e945c21a5b844a224946a91d1563a452986053a26888a12762268b9192a63a44c464a5647c16e98a1a23259889a0e2ce5f99625e50c918dd24a718e71232764bc4c8e736d93)))))))
(br 115
(k 1 0 0x0)
(br 168
(br 110
(k 5 13 0x11d0c15848f94127a4bc988a70a729253c899560bd4bce326a146828e9)
(br 130
(k 8 32 0xc19532864dc5f8c92923553b19e1dcca94732c8386890748c5589ea325642826d98317e2cd4f1194444ec6d9192a6b68468db2442bce30e32f42fc8ca3a4a44dc9a96d2768589486d9968689181945fa7a0f65e8b32aa06f3452313d38c4685bada16b50ca2a8227a5344a8b317e4dd0d143182294a0935246888379b68f95909ba862fd291561668591d30c654a09292225848b8bd26a38c16671a3a2345590b2329788590d2da54cac91d11f38cd7)
(br 100
(k 6 17 0x14f5f459853a6e38c9894d0cf4f44453511d4bc4ac8e94d1aa4bc94a7648c32c558b325e38ca09592624ec9594d1aa4588888c88b53c9d8bd42c22671a2e19e42c659292644ecc3)
(br 95
(k 7 30 0x1134456b26222233ca79430d622cb693d2b24c48398f29a47cb3889ab69288999629c48d3b13b4dc4f89196e2866a848ca7a3e4ec599532be4f4988d730c226919a20c14449d96b12a2c4558cf1aa23ca396329e5b4a18d7166644aa8a11723449e971252a08a393b23e2dca08a11a2524a993d26235448d1d4d446459a562862229193d26230ce3)
(br 134
(k 5 17 0x67a224c48e92b1ae564af94d1324ec898b11aa30c928db)
(br 140
(k 7 24 0x89a8645cb1a4620455b3a2fa9b8748c70899a28586796627c558a714545d2910712926e749616b445c9497222eb692f0b6a2e50d310ad35c22e46860a462148f8e925e4ad4104ad4f2a6b28a713e47cb893125e35c28ab293125e8b91328444d250cf0a10b915648cbb95f19e928c52dc97a3a2469e8978c722650c294e90fa314538748c11bc6797a28e22653d372d647ca192314147497897aa615653917444594db)
(k 8 28 0x11148cdb11f5ac5ad2f2c25542854f097a2e48d2b0ab33ca182aa6a51147cc32924f45388ba4a4a448c8b9d22cc30c748a52522f4be8ad0fa23c599432924ec50a1626e2844d93b196688e312527a28a50a0e11748c30c3a4ab2ee52452a162466d885aaa15aa793b1255b45e972246256858cf22e52441cb347429a2b49487b25e4ac628892924f4a99566b8474515112864dc31d3525245c68a4653c4789291d0c651ca49532d653c8b8bd16b234cf0cf4f4444e30cf1662e46293b23e5545388b2a645d5f1ae5b465a2614d36c8e95514e53d31)))))))
(br 110
(k 5 26 0x609631921bc3b9c12269592f1ae65ca693b2865b4af8bf0c729c8b851a0a584858aca1a38c988d1)
(br 140
(br 109
(k 2 2 0x4dc32d2b)
(k 8 27 0x344749469193726a22c5e86891a41450ccb14226e559492ce196958558cf17a50cbf088a3a9289197212b4148f95b14e2aca391d2824d4b08a09962b49289b2cc48c888870fa648a9a622566b8a794933662c2fc7b31e2342356b2be342a995b16750c2f5370bf16629cb2a563429a8598cb32429464916222342b2ac24c45086781bc838c11928e97e918608c516b4a43a8d71662e45386f15e1465f92527a22c5092b345130b2a262348887d15a59cad91f20a58c639231232e48e8bd45c4c48891d23e868658b08e92e657c868ad17a27cc10b94a49b887286224598ad94726e4586298e1162acd7086ad65047491d33c58cb98772b633c9b8b32860de94b1619622d1314f41c19e4454148c1723a51d13e35c5785997a11e3d85b8de0a6448a390e41c2accf18548c20c608ab524275611071811ae8e942156b685e92319e1bc50949106568b38559ae3a5114942565c85291332c6795345d0b))
(br 130
(k 7 25 0x4ac4d4a529a2fc5995f2864dc29a43430c8b95f2ce54c9a96928288a760f62dc9b9b62cc36d2b27a8f8a68b32565052f0c31a22cc5096b1564ac9792219629507107222222aaa462864349d8599b65645e92326e5c8a992b24659c9d9492d62ac679354a447c8894d27a51c4f8ab35c4ac5e94d2924d46b8af38c20e48c718ab2dd1d0a4a3a10716ea083e89d32c869833163046aa5630ca19352464a50b)
(br 100
(k 6 21 0x21a0a74bc9b8ab4c4678b30c348c4c935062a268e97913753c44d590cb42c315412922269e89a8e345c4745650d4ac44529)
(br 134
(k 4 12 0x13719e56c4c94920e2cc9592f22e2d6858db)
(br 139
(k 5 19 0x508659c6674a98a74c4c48891721c49290b2522f45693d23a24668913)
(br 95
(k 7 28 0x2464dc3789f1ae41c67a2251c9e91d1254c4598ab14332cc498f2b25043545ad1d1251622f468ca315533c4f8ab23a35d111854c42269d94e50461abe11d41c6196e0a347c5396b0be53c899311663049e90724a62832e61a3e53cac9292d62ac6b8cb12341c5993d19ea9861ace13b475490c52da44c4697d1262c4b093129e504aa8a718228c6a88f27a2dc659c611361ca39632a6564b59a329e5e4a48a123a4a4a09234d43552b)
(k 8 37 0x3551d02dcab19626ea68c316122421d0716233c26e559ae1323e88895a13e5e89b9075550b1aa57d250a0a4a4752f11d2344ad3510b3a4a48d127a38c6d8614af9561f4569552c24f468a2625698857d070c715b24a628ad1aa294c79712aa2f50b13e24a2d663a22256988cf0cf1112dcd110b2265982dd252ac344c326a3a52309796727654cb594f292858e91a24d488a521b64ec898e917a30c4951147c28228235c37a3a32c7194715a4ec3151313e30c67a4a3a4948bd2fa594a68d12be44444c88883a823a4628d71c610b56c5ea56c282852558448c74a5e256a78898a11d28f895a7a27ab8888aa616e41c678d71c64ac6a8cb25e53c8d1694d4a4b120658932e62dc628992561f50b17a2cc5c8d125e3a4988d51c647c8391349447cdb5b4344748b92d668c6192f11e54c8f8bd1661a2468468c517a28459a264f4345071ae38c6592b2ce584a493514e53d43)))))))))))))),
(br 141
(br 115
(k 1 0 0x0)
(br 81
(br 30
(br 144
(k 7 25 0x8d26a3246286b9322dc4d8a71132842fc7d0bf344475070a1504928a0a2e13230c8ba4629e18692a1626e33d0d14f1ae8c85f8d113e4ec3d90d2464dc4a8891562344384698636c6784699626e6b90b1c61ae8c93522e828dd)
(br 192
(k 7 42 0x2fd1130c378cb2b221c628d525e2c4558b34dc41861abe5ac5e92b15a5245093d13753c4c8db1d229c9288ea0e156a085989b42c2dc5f8fa222528b914123a8b88ea520b34745c8db08d34474a4619e1bc4187b2b641c658ad1722cc9593d2c2524a992f22e36c5b90b16226eafa1a14a2e46ba3226a30c3e8b924641caf8598d7434858e312a1ae2dd1923a82882864a823a4dd)
(k 8 38 0x41d052be5c87723e23c2dd3b15632c718cf2622fc2fc8693621a4143894326a4a446aaa14aa788694212533d1314f2268c88c8cf26a26c508c524a6b85299223a17e888b0a0a4a44d54124a42c919171923a4c3131081414dd0445131021ec958a72744c8a124a3545e8b115a21c5992f14a32c748e31b620c5c8b728214a4750b061a6e6b8468b75cc50485a0e132648504cb1a238cb98e945c494888889a242c8ba461314dd0d0b31ae4c5190c308d27a6b90d12b0e22ac5f8892be4dc9185baca35c8697226a3a9290b74747190b0d716e8ca0a20a3a420499375a5)))
(br 42
(br 144
(k 6 20 0x4dd131134749a84595a14a9e85fa9a226539311a2494285071131f447488a462468b8838c942c33d0d1311ae8c89b89a9865dc9d92320e2848e8cf1c626a6b8a0a32828dd)
(br 192
(k 7 25 0x26ea6844a62284528b30c941c718cb11133c284d51a24bc7492517236c50474a2e4a4494748d122e918494c51d28582fd371aa868889311ae8c83d8db10d2dc598cf23a38c918afa0e4a4858950db465050c926244c8594312a3a4dd)
(br 210
(k 7 22 0x186888a699238c4dd0711133c5053d111354978e91a24945c8db0e945c948928db1d245d23091a3a32c83a1622230d0d11126235d190a096e2241066b949344508712fa11a86852a220ba4a85090e1421725b8fa1725e8b5a3a19e9490b0cb46505050a924a4dd)
(k 8 25 0x30d1d15632426c990c34143457332a20aaa8b92521f49288ea462222fcd71234c424a83862a2220e6892313b42c6d9291d2a08ad8bf1864dc8393129c20e47505226494859492624a4748db192a78678c91314446d9231a23a4285252522ac28483a161b6868528a0a3e41cb694f0e244430c8d1c636caf8bd2164348ea0a0f8648cb1ae4c51917129a5b4be93d0de584aa89494e192829ba2464149d8a71c630caf8c945c444988d11c636c7492924a1963a50b0c945c4750d1314642869b93523241cd717127a30c26e618cb4d48c9532562568b8aca1a4750511d2924c4749bac388e9310e344ca78d11ae30c858e917224644d251234a435c445134644653d13b0ba2326b8c31c64750513117e4650d0813742f28290d2623146492345c79))))
(br 36
(br 144
(br 110
(k 1 0 0x0)
(br 177
(k 6 15 0x1130de494688c314d2fc8394122e16e3250b1071a23a5230b71864ec8588d19e4d45091d1c6828829134641869a91135c53c678c315636c598e309b35c284c52620db53d191352328988697e32479)
(br 27
(k 8 22 0x5f88ea6225e2350d2822946490713122291889a6a2468b864a161ae44d190b92d6474679351c614a618d70db2d68c9174143445f90523a2946486493229c414528fa21626c628db17e5c874a4626244d191051a2186919552d6234508ab19253c92868a322325388e8d723e4948ca82cc86d86f26a42c5b9410d141453d190cf35c33cab0ab294475230cf4c4648648bf11a26c91986c685694314235c9a8c52262e4a78688e226c4448297e2224147d14129c9287492542c53c98a32e4871a2e0f86d8bf15621c888c322e1862ac67a261b62fd550b3294294c90c942c44d1911135c2e44351d1ae38c53d194158711d0c32fc558630fa284a78b32aa29e2da8e97229e30d431174c417c5f98a26230c67a2610550cd712342c53c89a3232479)
(br 237
(k 8 25 0x35e8985fa624449186da0e1426494f24a45c45d4115535c4bc46a1a1928586b9314642e49d8d711a4749a90b14f2828c9174144749894d13b11a919371415b42e46f11321c2fd5526a18a2e4ab083294294c912519285889a322866b88593b21a4746b9351c629e5dd194158710d1134dc6488ea0e45c4950b0d11d2918989134642e4a78a518635c1bd1922e8283e17e30c468d129e554a68db25e434888b911148c558871134d48b88ba8224652861886a3a828a196d35c41c92a1611353c98a3232479)
(br 195
(k 6 12 0xab30c474b918a26c8986aa620f617a628cf11a2cc4d97e18a6488e9231928586d8bf19249489a32143414d7)
(k 8 22 0x20e35c6295f2b21bc4188d2ee2842fc9b0d1294988aca4629e8c8c90cf17e4651309497e2dc6b8e32168e8838c319e5dc5088294a17e4d85fabe48c2fd31082a9e8c8c90c917e4651310d13544c8b90516e38c85a3adb8628a510535c4d868a6255421c4da26324494679312822f4528e92466188ea161562fc628db112354b90b92268cb1a0be44c628a0905246618829ae324528918c91a22ac4692518c4ec8ea1617e4d84154f2268cb5610e1a25c94311d234929350c911a6187d0c535c2f4710d744c48c9b10d20a48c8e97e1ae47462913246295890b91562348b91314a26d6d10d1d28584154f2628c84d4d7136314468a521657c9185fa622164c51919226a3248ca2618a2dc718d726a42d1d6dc33c658b116e2cc61861a0a2ac3a4a51051945685fa263244945049b2848c882943136464d710516e2848c8db1aa2fcb96341f))))))
(br 186
(k 7 22 0x952fd5f1561114c56d20e4f4c494326a45c918e914220e92892a161b62350d064a2635d1913b15930c509292321c4464d717a2348ea0a2aa3245e9651b64745693d2524d4918e9117284a1883a4a1928585f91d43435c89a320c35048591126a2349491917a4750507c4d4628e924a20ca18a10bf26c3e91714a2e48385f94343485898a3226e2acd715929e35c9a8a52324ac9491d4143a48c8db48d871890a5414dd)
(br 198
(br 60
(k 8 21 0xe920a3445f90d0fa50ca78c918a2224d84394217eaa8688a11b62fcb90b34642225f8a720e1869894f1a22849291944c20aa18c52326b8989ba1863448590514a2b48684693613130d550bf1f42c4a107114236c5f9722628c83e8c30bd46464a2620a3148c9ae2626e86e0bf47442d23156294649050cb1d2494c30a0a0a36c508bf2625c8414b94644146291935c6eb3e1b630c7491d1c6172688c918a21a4d8a70b71f48989d9252fc414d70bf1ae4c491a3237563)
(k 8 25 0x30c44486907137284d726248c4744693620e24a509720db2e5190d744c4c46296d2b24744a8ad1424946a867a1a414838b91122cc495232fc5049b88916641c928cea5248cbe85d23245c6d90b1323e8559230d126c5f8db20c474628e33242ac3450511a324a50e91426e88e9492624a4658e922236c7182c4b94342fc628a735c26e53a261ae234444c513642c7492330c44c6ba322da4a48890d2326888390b15627c6190d232928918cb1c63251707c2fc978314c3444c495f2521134454326a3a4928a0a2e1663a50b1371b686889a3210618a5f9ae1422e45e95f17e1bc8b94f13530c8e9590a52dc9488711a42c2e5194144749890537587))
(k 8 25 0x888bf13147423d070c544c9a8a0a2e42caa8c91420d12fd0d0c91ae4c5190b9276276a189e9ae2f49487d23a23a85935232828829ba1562825f89ba2645c8586f0c53246b8a110b4343246b9314642b25c88698635c8e935216465051053741f09e9722ac2ad1d0d120c3e94f26220e5f84a8e2172628889361625082951d44c414629ae26244d190cb1052e45585990e234619250b1284b694f1ae11a4d87126a314434bf06f2528986b9134659f10515620a8e8d129e4c42dcbf0951c42e4c511126c4c4a10bf18a898828c535c35c89a321b85b92319638c5988326e29c3e8a12861726b87118a26c4c51911d44c434bf10545d631923747908f98614141c3b8cb14e23c8f9252e44ed4326a20a50cd729e24662855a621c42f430cc515a2e45997e21a3544694217e4d82ad1d44c314c91111ae4c51910537587))))
(br 27
(k 8 32 0x1371862645f8d717215f44d6527a53430d552e650ca792f2525045284dc37a6244c6d8cf14a3a471a222863e85f8c329c324b71110cf4c4d124a262474618e345c2fc619362820bf5046488311a51c6895514a2e46d96e35ccb94341c18624443a2233cd687d33a2f4be9752ca2ac948a11664d49e8b924a24a8e8db22e918658c942c2222626284b08e1c4318cb14e2b45c95b10241c5988728e2649790b1b69b8b71623550d0b10c32869b92b08e21c86861a3a36c1ecab1922f43e8a796e1ae5984f4b72564bc948891ae5c83795f2b22ac9a88d23abb84a8b942c2ac52844a6e9d9231c6828505072260a519298a2243492894a1636c6ba3216e22c679532be04e314b38811422648d28618c8f88eae24bc4387712a2ac898d72163a4dd)
(k 6 24 0xa510723e5ba0a3546293525226c9890b24a1a28b9111d20512dc6ba1a1ae8c867a2638c2f46a91907627c3b8571565f8c90b926247450d0524a45c858e930c3a498905374314db)))))
(br 69
(br 60
(br 192
(br 134
(k 4 13 0x10525e1443d93b26233c658d71362fc8c8db)
(br 140
(k 4 11 0x21641c4d8d11722e65b93119648c6d8bf)
(br 48
(k 6 20 0x91a2e3448588ea0e26c2ad13055a166b88e907068a16929130cf4c4958d519232c8b91123e36c718e91131d294a1e0c32dc4c8e326a47450895414414dd13124633c6a8ad1ba314bf)
(k 8 23 0x26d3b0cf4c48b90b13d5649485ca5615641d252fa216568bd1d238c4c4718b320e8982acb71d2314858ba17e2168292535c226628a125223443d0b1d2294988b10c332442d2322e44471905474414dd05d14a2e43248d15a2ac628db17a3a471898a0e1c62cc8395b44c29461a161561728292535c42c45cc51d22845f874abe2c49a92320a3245b8e34743a4829ba15821e8597a2345f8c920a3444a8a10a526c30cb10bd1560b4b909b11a2689a8919369e8599231922ac6196e24a4c46b83d95636c508bf3142f45b92507b30c4c8a5162284678d5089324958e910b2629191722238c82a3a22238c918d717e2dcad11d3744f10724620c444bf16e42c444ab25215648d2509898a89889a6a19e9e9171251a21a2988c51964ac8f9071aa36c719131d224a1f4448a51622846a92f2223a49893511a38d1d11f1d294a1e16e30c9a8ab1c6474468a112a82871855a266484c52937455))))
(br 144
(br 110
(k 1 0 0x0)
(br 140
(k 4 9 0x35c5b8838b3414468cb21a2fc918db)
(br 27
(k 6 18 0x24c4145e8cf2cc26ccb1422ac749130b92fc2dd231174c4474c913b0834744a8ab2264d4468d21367185c9b623a21e45d3124a33c4a8e314a3a4c30c30c333c559050de2fcd7)
(br 42
(k 6 16 0x7b20e20a8e84499e3a48985c97e13d41d231174c4474c91c636c47cb89050d248c4692f24a3a4c30c91324a8628e92ac2f442d41136314d7)
(br 207
(k 7 26 0x10f14a36c658950c638c6185e871986475050c52845586789f35c0be8392542c2b44693527a4349193617235c8397e21e35c478bf44c1f44f99219e45d3108e97e1312dc6196d25e28e4ed6b14f4f45094343c2dcab0e332ac487496b20e4355f0bf14ebe84d94316e18c234a51862ac4509b18a2ac4a8a511a4c8889a249438d170e318a9a85b89b11a45c83a821d28588e9311c63a5230ab18635c7191d2162350507d32449)
(br 48
(k 7 20 0x83865a0a36c718c317e35c3a50b1361724ed231174c417250c9aa0a4dc4687115a314294a11595544d94f26221a5fb3226243d130b723a35c62862a6e1c69a88d12311a4d48594a2464d88697e22e9886a88d44d9306d8c31c6828b314220e8589b9061ae504acaaa2464d855a6214a2cc988c31ae1862dd1d1b642c71a1e1ae4a471a2621a5f84c5131a23a53561c314c9)
(k 8 22 0xbf24650c979292821a28886da9a2269e92531225e8693522e1d285841d1d1c644c4eca711368c989430e34d4444d113145c92862943136a788391f1d25286891321a26c8f8e919618c629171c636d870c535c4950b43c2ac6d8c317a38c8e8d74141f4c907d0a74f4468ab0d2174528528c61365c89d8c32dc32c898e319e4c54f0b91863a44688719e294bd0e942c294898bf2b416e829134342cc838cf1423a442d23192414978ab1c68e885905136314d70ac30c4148e96611e8592326e20c468e919238c2945b8e914e32c7190d15a4d8618e344c354679421d2558919b612633c9892320e2e4bf10f10b5044d8c535c4f)))))))
(br 198
(br 27
(k 7 19 0x8b9865b48889b0c323429cbd19e2b43e8a51d236c718859191424c4a48c525e494d70e9232344928b91364f46a90744c2c46b90b11a26430cc514224674874a52262649171c61ae829114742dc6288893642c8c8db43442cdd)
(br 42
(k 6 18 0x12512530c898bf1922e46b84aa0a20a5e8619354f4948e91ba09a19e509310fa3543888d20a3745f83897a324588e32228e82e4b71b68685f85e9ae4c519)
(k 8 29 0x888889862e45292914d414504949112f44c46b88ba4a9d87492523241d130b11aa868dd1130b935c628dd1024a4888e91c68e88390d20a45c658db2224a49a8e3216ac8829250e920aa797d15a2344c452a761b68c8bd1112164949894918a464d71112524948c90744c2fc829131ae868dd0879662fc678d51861c48889aa623248288110718a5b8989ba21a44cb11c68e8562da4d4a692527a4144146d8c926238c5fa9e2262948d111216494d7067a0e2ac9b96726a4ac504bf2e23a4289130a1524988988e23248b9052522c4719114742cc8993146436c719251a22c45f8b72b4314858cb1b644c6ba1a20a6e89e232534498db24a38c234c31594d49489494a1aa898e90db2623a5110d726a3145ba3a1b62cc6b91323226d0d1053759f)))
(br 210
(k 8 25 0x55a3a3245289b0ab2e43157d0ba254689291d20d742d250fa22234433d0b22e4a471a460c54749a9421b6568838e94f44c50d0b31434dc8f92f22211a6193b2464a471935414414dd0dc2e49d85c882a76008ab10535c474a10c543492874a6a0d7414748ab42c11e5c8c30be41891aaa23e648918c326c285130d737430c6b8c920e374a092324a5f8c20c344c919171562e49286894142c44d071d20cf41c858bf28448d291174f4868a08b91862245291d21a444948e326a8288e929374550a19ae32c888c517e48c35d0b1b643519)
(k 8 25 0x2ccc31065044d8a117e1b6868558c30ab35c8e93511a8284da2618a648949ba2462949885f29e23a5c89b1ae1343e93d226226444bf1421b65686a868a22b690d0c323a35c7194326a828829ba1586290513135c688bf22614a648829111c642c7498616e2946294315a1c4b90d126c434828bf1ae4948594220a6e89e11a474618e31661c45690d0a550c20e8ea1621a4756d0a553c4f4a09ae4c43146b94221a4d9131053744448697e308828b11722cc3a4ab26a31438cc90c91c447cb724a4c43146b9420a52849b0aca0a284648c526a4a5550c944c35cdd04da2230cbf0ab11f10d35c8e8e34144687115a2849a8c513621a5f888a2618a648949ba24b3e29e474648cb1a241c988269061724d8d70fa5b48982ad132225f86d95a24a508899174f48686b91d1922f4448a117250c7192926a828829ba1b82acd720a4c4899231b643519)))))
(br 135
(br 192
(k 7 24 0x6288d1024c45889347433ca522e3546491f2263a43a5110b94146d8e3032a264348285f9121ec5289a9a233c9289da464bc719860c344c749561d2344b092f26a4148892911a2b43d9232b22949da161728c830d0b2621566790511e1f45089b1352fc8987111a4444a85e98a11aa1882996216568b921a2168c9ae216414dd)
(br 144
(k 7 30 0x2fc5990d1962b47490715644c8e8871c636c2849791d15a6b85983a97e2b45e9361864c4529130bf26c508fa20a21cb911d2761ecb291122e5849493515a5549785127a4c44686f10e136958c30ad47c928db1565b85b8bf1c6254c90830ab30c504d724638c659171b6628dd14f29a234ce97d15a6a44492925e48c678a52ee4744956d1ba4d49da1613542d19)
(br 186
(br 140
(k 2 3 0x3246d8b7)
(br 207
(k 8 23 0xe91052cc659111b638c8989299d30c2345c84e24a505430c917e4a846a5e2269a90b1310d2254c5059a3a3a4869111b6298ab11d2224949e93121a6b888894a0a4945c892a16434899a223a1365f8ad21a38c6d8ab0c623a5885f8d73144948e90d30c314b914f2d63446e91f14a414978ab2dc4dc988d11d2888af9352169484690b22226c8f8e921a38c6d84d99621638c4d88e1c62c4658c61ba648b913124a4742cc98a1a33c918dd2dc444928bf27a41c868a13140d19c2b282892a624ec89892a3a2e430c8e8a51922ac4696e2b46e93d08d136868898d72626286b8e942c33c5f8e9196948c22522ac3751d11a26c888e90b328626d0d1c636c2e44a89b24a5dc688b319e57c919131c6618718b91b6324618d73144946b91d1d28586e13b4349891313638c7491123e2da5e53710d4ac4753d24a4a42225e8b3246354648b74d430c6b9131d24f4868b931441420d2542c49)
(br 27
(k 7 21 0xbd0c31ae48c648bd15a46886a8645c6584da4a1864145e93d15a21c5992b24a26c8985653147491a6a3a42b44689b4a4718db06912330c56c9b2221726886594a1bc978ad1923746d8ab2dc2aa9887d19244c5c9170c3494748db21a6288292511e18a559111922b4948b71d23750b)
(k 8 24 0x32c568e91b638c5988314220a688588c611a558b916d2fc6e87199220a30c345110c32fc8e8c91ba2acb7064a224349298a282344888e91ba858468988e22845687196218c30ca511121a17a9a92535c4d49ea3a3742944d88711c2f47d1432e438cc90c31964344c8d115a3246e8db1565b85551121a494c5061a6e23c5b892a863a46ea161585f8989862946b8cb0d118c508af9560e25885f8e347430c4d9663245c82cd1d27630cb70d70952cc74a163744744d9172c257ca1a1a186444898d727a4345c98a27838cc32222226b92910d564af86ba6a1ae528418b321a33c529362229d84dd0b17e1c49aa3a44c2dc30cab0d52e41bc6908e1662f86b8e224c2cc870fa17a8985591e254538ad13632886a862b2474978ab1ae42c9aa0a14a38c318ab18a36ca108318642cca95920a1a2528cf28641c8e91324624c568e31d24687199237419))))
(k 8 29 0x14f15519e68830d1147cb293d25643447c95a0a216414a510541c6e85b9b63a48c8e310529a68c33d112865cca997711147c50d2b1ba41c1a25299710e5e44789513a53c388a71422e4659731664bd312924948c9ae23243492a2612318654c499ad504104a511e18c898bd1aa234828c90b6b22388a08a214a5250b1ba204948a09d21863a48696244471a3a0b32e4494c323e2ee988a11621666793b18329a33cad9472a61f45c9192fc9e86299224c6585ca2e222978d5068a629192b21a374838469492be4d48f93b0b1282a689593d56447d2922241c918dd4142cce913b36c7188c90d24a8988389b2164145e95919e156a08a70a22044bc30d8309b6ccb991311a18a5087120a204a99ae18a6450d1132c44c4dd0bf4a426e598c53a4888e3475a5))))
(br 210
(k 8 31 0x928cf05f0c516e2f4718e92fa47cc3444508b927a09b9865f8889368683d90e5dc1252acc512626c6b868a6a1c4b98b72be5dc989292cc35485a0e2568b816288a6251cbe8629665dc838e31962626aa260bf2346b86f12657c3189915a186858870cf2845b8a206912aaf92f1a245c859411b63e86d9070ab1b62f461a6e282859112522dca50b714d13e564688d71aa4bcc30fa5dcad8a516632c5c92b14242c505251c62267493d20e4346daaa2261312228997e38c6594d27a45cc912527a4dc529291564c46188399e4446d8e91c63248ba4614a14a858c921a36d1911f2b21265289f20e29c43485a3a4bc9a865a561421725fa762ac41cdb11d33c2862850b0689668c91f17e186388cb0de1564690d10b41c2f46189f19e434838cb18cd710748c71a0a2623a4dd)
(br 195
(br 192
(k 8 29 0x274c313e2b4508ab20a13e8685690e2cc2385f96e1f45c85f8ab1422ccc514a1968b90710748c2f45b8ab22650c6492318c2dcdd0b318635c6ea162164c46ba3222648c8c93616626ce312336c2ac2165591135c6d8e30b32fc3e8a098620e5b88585f986af85f8b721632c7199217e2e452929222a188590726c41c718e948c35c434c32a62a69a8b712648c71a0a1363a4dd0b717e32c4f8db1ae8c89e06894a9d8e920e38c599311052e4284d70b9162194c31921ae62850a26222186829352fc2fc8390b2464d89790b19e19e5f9291924145b9172465584d8ab2163a4dd0cb1b617e6ba322a8558d70e3284868cb0d718623c4a8e317a828868619aeaa86ba861423e8c90d731435c629432525c8618d71922b4831551c6898919361aa4c44c5131962cc8392516e2e44d9292fc42c678e9374414898d746461)
(br 144
(br 110
(k 1 0 0x0)
(br 140
(k 3 5 0x828db17e20a6b913)
(br 42
(k 6 14 0x509b60de5c8e31051c66188ba621f44acc90e344c32c5988f19e328679361426b8618b326a444bf0e918a444859172462dcab)
(k 8 18 0x172658cf2762625b85891a474718918e330c47cc90492be8988684349b474839352225f85f89b8924448588335c1244c4d724a3a485956276474718b31862fc6b874a1621a2ac6d90b1c6828618a117e2dcacaaa17e48c9b0b344c32c8f8e33244345fa623088e8b916e35c918c30b727636c6191d1ae4d471a0a0de42c5590711a4dd5526214a648919361c68984c51d16633c889072fc4f19111a20c2cca11961ae5c8468ab2dc56450cd75541f4c50ab4c42e46b93120e5f81c4bf18a898438a523a6482ad0514a35c8588d24620e38c9a8e94742ac5fa621c62cc888ab44c32c7199230859871a0a106618659921c49b93515931457d1307d23a5f89295617e48c9596d1a2988558c52166b8da21a42c9b0642e46d91d1c630c6b95f14f27635c8589324638d0514321624a53cab11aaa847a6223a648648e344c4c48f8d711d44c948470fa2e48391118a5f88992326c37))))
(br 186
(br 110
(k 1 1 0x123)
(br 140
(k 2 3 0x44c988d7)
(br 77
(k 2 2 0x86923)
(br 27
(k 6 14 0xab18a11c718b30c342c444d70e22dc5f85fa1a1861129d92b17242c8e89320e48c8b8e341450c62a2622638cc9)
(br 12
(k 7 16 0x15635c5dc8ea0a1ae5c89ba9e5b453d432621725085b8c32fc17a618b91c42fcc511144c4acc911d0a12e46b8c321a1f42825c91126a4747192941430c444d7262aa8618ab1ae418c922615632c89907166494bf1842ac9d8d70a49ae4348ea0a4c435c678db1665088e9292fc2fd130e33246d)
(k 8 21 0x1110b94149191d26a20a52811c4935c124918e311a3185c98a23a14a468c528435c83a161662e46b8a121c20a6b8b72163a4929172be55841d0b12f3148687d28618a508508e220e8e8b711d1ae30c3491a1862ac6b90622235c8397e3086b8db22e38c659070be1f43146d94230c5f843a1a286474a793b18648c71a0a2789b86ba3a8987192b32426e688cb1c6254494d715a1869193111d28430c52a861f442c42cab2e436c558859ae41830d23314434888a09ae2cc839252fc5249293523a4f4948658b711aa08832620e22dcbf0d71f44bc5597226e858748e348c4dc5f8b93144908e97230c6b8bf21a1ae4d45b93b186474918e34144f137222898898e3325bd))))))
(br 204
(br 140
(k 2 3 0x444988d7)
(br 27
(k 6 16 0xa511f21a6187d0ab2e43894329e4c42e4a10c344c30c4349f1562e4bf111143414d71ba1ae21a829072463246ea1621a48c9b)
(br 222
(k 7 19 0x414468ab04735c35ca10a14d43889198a2464d898a9e44c38c6599219e6e89b88d15635c415431375b442ca11114d43889198a2464d86baaa2566491310b19e6e8021861c4628b7172374838b3136494bf0c31052166b91d17216ea1855a9e4c43e85c97e1c42845f98a17230c8e8e348c48c9b032a3a8987191d324414dd1242ac474c924a2e45086193635c3251315a5b45048397e4345b4ac93b22248c949351c6828988e93744f)
(k 8 20 0xa120a30c718d71664c4414bf0c517ea7913113142294c910b374414858b71661942e4a10e24c432cbf0a131448c9b10b53c50d1311d1c6648859ba2486191d2ee564948932462cc98862a264945c8dd1232dcaf8e92ac50c3251d26226c508b90ab35cb69290c944c5048397e17e868a191d1864ec918e341442cdd13c2345b8a71062b45994f0e92ac3e8a49ae1aeaa9310ad1ae5088f9922464d864a262166e89a8ab32218a46898942b689a90520e2cc4d9252fc61))))
(k 8 21 0x2f44d4c328632c5987d1921c68981c5112fc5c88393617a6e85c93b2622ac6e8c92dc35c41d0521a444918c91ba8583e8c917e628618d70831ae50c9894a474508c51251ae5588691118a5f8688cb1b64747491a0b32fc55a2623e38cc90b737433c928e921a8588692326c3713b23a48c888c32621865f85fa5245c36c4da1a1ae41c678a51864348e8932464a471a0a1aa898898629c6648a08e93744f10521a474508d717a1f4988829112fc4f45f8ad2524c4b90c344c1d2859112624a49195f16e45cab0b30c538cc90b72163a4dd15448ca793b23a2fc3e8c915a14a898529ae21a4d8b90cb1c635c5f9051b6508af90b20a6e8468c50dd42c6d8b72ac6d0b722635d19)))))
(br 140
(k 5 22 0x1662922dc2b95617caf89513e26c988831422b4628bf1964448985e992434918db)
(br 110
(k 4 8 0x2825246895328642cb08e9)
(br 144
(k 7 18 0x2da5f48b855a76156a089197e1422169d90d25e5b4348ab22e46850aee0ab5054f11724623c6892f2c24a4a19252224359111f32426e599851c65dcada26216434d70b91662946892519e4348390b28235c91aaa28628661852a762ac42cd710748c719354142be8e8e322e48c6b8d125e43531)
(br 186
(k 6 19 0xb348c444bf18611c378a0a6a18c57cb731250c2fcab0e91ae2dc6895528641ca4a1623e94891a2e10630d0d0ab1422c45f8710a14ec598b71722924d50b20e4a44a51d24638d0506a97e444bea2618a32cc9)
(br 192
(k 7 33 0xab314c34c45b8cf28223c538ad2162cc444d710b4942551f14a4ac9e90711126c5c8a49422226a8cb09f38c978db22e3a43252905e8c32fc5c8e314236ca193b1922ac949351d242c8ba4626e2e2285311aa868345352164346d8bb9662dcaf91d12621683883a4638d05)
(br 204
(br 100
(k 2 2 0x7191d)
(br 137
(k 2 2 0x8e911)
(br 27
(k 6 18 0x141534a48651d24749a97d1724942226b855a4a8593d2aa17e838a114145c2fd0d0d723a2e4449231421429a87d1c650d05)
(br 207
(k 7 17 0x20a474468ab1ae4c45f87118a2224d86b9421ae21a1f44aa0a2b4508559721c46289b10d156414bf0341bc444bf53c4149190d14230cb591726a4a4558e957c2768291d15626a6b868ada50c9886b9421c448cc512926c30c869052fc2fc8594353c4c46d8d7554490a5186234438529561866b874a9e4c44f48688d28428682aaa2624d8499051062b4868b32fc61)
(k 8 24 0x55a3a35c868d10fa30c30c5988d1564d5050d75542ad310e21c635ca10c326c2dc8e8c309b2cc5c94f2761c4bf1051724ec558c513e47c478918be18ac588390626e9887d1052844155511d53c23a829110e26b88291120e5f8918d1256434949371424d8561ae10d30c9a887156828950fa20c568a10b72e4388c50a126c30c829072fc670618de4d4478e32861c46286514e2cc568619251d24a4ab0d753c2cd310d75543e8869252625088e8d720c2f48393620a444868ad2fc610d11862166b83288d1564a49a8e30fa82852aaa316a194f2621ae508710c331430c9b10d0b7414bf1241c43448d0ca5042ac4351d12a35ca19354144ed8b0d74c443448d1120e5f8988af90d41c9b13120a35c4a8ad316aa8bc8bca0a1728b9255b42ac8589b53c494988d7285bd)))))
(k 7 26 0x48c5f91f16e33c6b92b25e3545c94927a41c6d89193115b44c5285c95638d1d1135f42ad290ab53c7492505295628274a1619e3a4928db1a250853a2e2164750d0b321636c2544494330c2990722224c86883a3a48c948e341418a8890522e504c9)))))))))))
(br 51
(br 97
(k 8 32 0x18a166346988b10ee262644a3a4a1bca788944c27ccf14a11aa689a95f50443c3785f0ee33c5887d1124d4528a72c227d1116e50c2acad9472ee27c678a55544952909b19e2dc6b96b2ee53cce97d28e57ca48b324a44cd105989f11224c4189b1a292a1609b2628796112218aa08810de11343c651a21c4a18b72aa9e83c8a516e5c8498b13246a890887a166582e4d714e4f52f08d28629d050551721a2879111924151705895f4745995b20a26e688cf216224a184ea2226c6a8828d126435c5f98a2e50d10b0e245c88a46166718e9)
(k 8 45 0x2e41225b9352ce1c4409370ca24d2514223c3b85314e1bc3e87b1622351d27647c6a88e97e4ac989110bf4346484da32224918889a210f2e4b991f1a212c2f98325e27ca98510f62249193b21682824d410de1f42990b2461dcc191f2863a4b58d13748388c93116b374a50d518a3751304151d1d21328996637449491956166a193b33c13542d0f2764f49791f10f4dc378dd17e414c197311e4c45048d14e41c3890d10b4648885e98a19ea185e8ab10e4d86290620a42c2b84b1023144691926e23cb988314e1bc889a2132898599726b85b8a718a54c918d121a42d1712523e33c6b8958ab4146293720e43426e52a162fc2166b95f24a4c5190bf26c64864a26658658aa96e7188f87713e23c9b86d0e22245e85318a41c6788724638c504b311a50cdb))
(br 27
(br 97
(br 139
(k 2 2 0x65905)
(br 135
(k 8 27 0x23a26a6b92f2ee5344a89f2a62e46591f2b2354828b721a50c27c5b91f4442342cd1f1313449292911d276898b90d12dc29a8faa61a2af8829962be4150d69447c8990d0c60b74c5a525e32459977314494d189310e59c4f8d142c5b49d83da9a5249e8b919650c8990b2a61134c51d1532ccbb90d1924142548288d17e57ca190b33c2b282898a224749289b21632489143216b3aea156444588a72762dca191f0c527c63cd515942c978b925232c444d10b143447c86a0a149435531572a651c9894359c32c59aeec084f91f1ae2c4538bd14318c658b309b57c26cb910d2dc6148998a28eb390b02d4942345faa6166bba42131444449051962cc2251d2944d417eac9a2918e3)
(k 7 25 0x12a31410d535832d657cc8888afa4f4444cf12656c475531312264dd551354a4a097e18a3188999217e20c3b86329a51ca08ab2cc44d8906797e504a98772be4349e87b0c62945992924aa185f96e0de35c748d12864350b092a9a4d4b293d23a918a483453526e4454d2520e45c9a12165643050d10d5dc53458d1f2dc4dd1d09f21a6783b88690619e5f8c12ee2ac8d24638d05)))
(br 107
(k 7 28 0x21e42c2cc33c5e90b2ac9885f58c504830ab2e447d1910b53c1f4bf11e1665382e4b350c33cc88de14209942cab14e234cb0cf1968988293529e1ac2b84b0f641c8f92b15a2e46288f14e1bc468bf30644c9893b222464d10d389a99e1bd0b18a4f49587928e4348388f2324c44f93b14e50c508bf22692827d411622f45c8d10f69784753522650c858dd23244553)
(br 92
(k 7 26 0x16e106859311ba14c8985f9562828c83e892a3a4ac5890726244c8691f14214cb30b717729c9b92f23e374a985324682820a494b72cc869190962c46a8dd1192ac949310a64bc9b84d9190a096626c8c95f5242993721a48c978dd42c8990e23e3186f12329e6d8958db45c54c414b30c6374329130de45cd10a19b63b88592b0934644a51f26e4bc988a79b643442d2517e44ccb)
(k 8 29 0x13d20cdb19e47c8887711e1c49a8bf1054ac6288893641c6890d24a1a2314ce93d15a2226786910e2448f94f2524ac9290d25e54c58917192375311292cc4ed0b13138c1623145f89f2cc298632a624c4150d0538cf41c8689f20a3c8539aa1bc1f4c909b1924185b94a444468314b342c2fcab0bf37427a6787d0de4446e84c95620c538599824ace91412564453510538c374678c920a21c4f90d1c68ba3a22e294a988720e29e6d95526e324828e306792b156504a54d4628b32166580a526ca987d4449199d2dc9e90725e32d190558928a11822f437a3a554a788f33c4744d97e14e3e867a2207d2fc589aa17ea185998a46453cc912532c315071ba38d13))))
(br 72
(br 186
(k 8 21 0x8e97e44c9493512345c8588e9922628c8508c92323e8748e32346b83a4ab18a3245291923a8888ca1a16630c5593511a2948c91d1b638d051130c33146592f19238c6d9291d234492864a2e42c45c8e8e9276918528d72268c85fa1a1ae284284b914f30c559231b638d0507c4446d85b9c62225f871a0e226a18a092526c3250b1314644650d1192222cc658a124a41c859231b64189a9ae2162be618ab2224648e9231b638d0561c41c61892a1a21a988db1c63a430d111253143a50b08d17a2e43e97d13642c2f52518a32ca18ad27a434d71311ae8c86a8e926e50c6293b21a8982e51326a3a48b94122243471a3a878dd)
(br 192
(k 8 21 0x5f8ab18627a649552462469294f1a22468b889a5223a445411371d2858889ae17e868888d72628c8a78a515633c618a6a7648c8e8e34142fc8990b113474718e90bf494504ab1a24a48b8838db1c63a52321a2224c46b90d1b68c82dc6191d2cc558db1c68283e16e43444d191b6494678c30c325624c5b8e91c63251d13726430d23083246838919a22468b888a821564ec748c342c4d48c9ae0a52cc35cc32762ac54cdb24647471a0ac385690d23e21a658a525641c748db1c616e41cb91251d24349b0c93144ed0b061a0a2345692518a434d70d74644448c8db22e4a4718c92f4464748c52864ec86a262a641c30cc51072dc4c50d0c52344dd59141624859292223a471a3a878dd)
(br 135
(k 1 0 0x0)
(br 110
(k 1 0 0x0)
(br 204
(k 8 22 0x4ec8e8e31ae3a4325111196444744d1a21c6a68559194941f49bada16e4646887118a1f465125222464bf08317eaa83e9421b62fcad0e323a35c748d12342fd0d08596621a9b91f20e4a4889191b638d05137282284285071b642c504858c92ac36c64a2e20e42c8ba46434324988d74641566b96d1861ec47d3b12636c8e8e34141f04f97e1c4918719921723a4ab0e315636c8d1112beb688e93626e3a50b0bf43444498a321566b82cc559ae4446d91916e4748b8e341587)
(k 8 21 0x175051352fc42cab22614420a8e8829323446509931426e8992320a3455f09bafa5684a4ad46419456aaa13d4148ca1a14e33c3781d1a22b4a11310e31bcc910b1b62ac26cd72263a47191a15a2e4448c32f4222504bf14148c508991a24947d0db13129c7192b45c2e4718c922634444cbf071a4683892a8624a24a8394220e31474a1635c2fd0d11126235c868db4643442acdb18624c8890d23247471a0a0f88891304da2661891a4a20e85889942192a78d10bf43444d1922e13632c6d9190db294888bf186a088c9ae19e2949d89a9862ac2e4db2464748b8e341587))))))
(br 192
(br 97
(k 7 25 0x15f44c21e88a621ae9d889afa2dca18d113121eaa89892a12a6485f9314a45c8cb09d95f4c51f0cb19e2e4d525e21e4ed0d0b726a57cad87b19e325170ab10f3046798312657ca188d1a28584353b26a82843d1f20a528aca4618a718e9)
(k 8 38 0x4c50718a42cc5a3a56c979352ce4ac468c90de50c918ad2dc418b910b32c5592911d45c9d91109e8a7276879d247c26cdd2321667182823051d23e5986f25645c9490d1964d49888399e50c9d8831c6465250ad937256678cb1062e46e8b318a464d114314e6d8252598b10bd2ac748d12765c91f27a43421d051aa1725386f26e4ac468830ee1968b9110c536c6486aa6237471a9e21e56c9890d12a274418710de23c83955286234888d51923745e8ad29e29c628d119626e718b92328981845c9592ac8896b0dd3149288715a27c539130dd2f458849451d412e62950b2a64ac8f94f2625543e83b2862e48390d25e4644dd0510529cb31052862e43288d0de23c5393b30644c889a26b84187d19e2cc5391305ea3a92855aa6222688cb1721365b83e9111ba2ac8ca4626a3782f5250be2b4539351a227c869111111aa2f49a92915632c5696e2c4828839722268c8c924cbf))
(br 42
(br 144
(k 7 32 0x4f4d72d6444ac93b29a48c3788d12a2c4508a51410a1474b599e2b4868b907d0bd26c5c97e4c426cd51ba1ba6486b8990d726cc504da1a14141cb3256374989230f62ac3796e1362dc5f86511e216598d718a2e4828b134433c6890b0d54343e8ad1926586793b20e2845f8ad26244c86a4a18a6d865a2e2267185f467837a1a87887a8221e8f85f8d14142c48d0ab294648e31d248cc3)
(k 8 32 0x10b1ae04d966a095926a1bca188d33c648d50d74144191f15a32c5c929067966688dd22620a8c84d889a4a4645c97e0fa42c568951ba4944c91916249892842d4111a3751d3a454c8985397e2dc74a220b932d170b099e444aa90512a2b462919434494e313b36c474a085250f35cac88eabe5548f91121a4145288d1c63a46492330c10b3151d1924ac4194325e4a4688a51aa20e8293512544c8f93b06519e234949d216e4949d92f27a2b45c8d14c42f5192223741354dd0b0859668c859a862228993119614133c68955102314659194942ac831ba6b8414d72322e46e853a26344928cb2fc32d1711120a22e67a1a14a2ccdb11738c2922cc978d1252879110f647c8690511a222ac8a51c63a46492330da5))
(br 222
(br 186
(k 7 27 0x8282c52512641d0b1aa4f44142cccf47494887a2623a3882c4cf4c4468c51924442ac41d052a61bc468c92225b892a461727489894937442c5c9311928c85c88299e35d0d14f20a7188c9b60b94345594320a32c8c8b31191052ccd7107494465232fc2d635cc88ca2dc4693b28253c628a4aaa54c9794d15521e889430c523a8688eabe0bf4451f2b61728288f94a38c474c92463a4c3)
(br 198
(br 135
(k 7 21 0x4ec8895f23a44c32d2914165418646ab2286989171552521a2a09712921aeac882a5621c898e34d450c26d251f4374b90cba3a4ec6d892986374b70c31321f4b095514d4948895328e57ca196d2560294c53511d2e46453d1a26285252514129223c94911474474e91ba8585b9311b6314a1a1a17235d19)
(k 8 23 0x4f4949252161325051d0e34c450465a2e24a24a7485f23e344448e320e4c4a1a9e186aa86199235c47513061a263546491f16632c9e92b29e2e4839252fc4750d08397a1869e86891a2847191d12a27a86a0a17236c6ba3223a3a4dd11d24a23a24c74a8229c3e9312261aea79291861d232c898a72ac8884dd132fc26e5f9a21723a51708ba6220e8e8e31d29182851d4341bc5c8d74640c69e93b0d710e254948711b45e88d186474868e3033465051411d26e83e2224dc18a889862766d8e311d41c6890b1d20c2a16a0a4a2828b89d8c31c63a5230a12168683d86b89b93259893246474618e3414504749ba17236c898d746587))
(br 210
(k 8 22 0x6bada1a54112f4444ed3d2be2b2524958958d24d83493b4a41b6a4a1a222898918a120a1bc48cbf1ba324628fa10518626d59226445350d746429a35d11117434378a1088925534b29714d46493d1ba4653113112530c86861a0a4ac838e323223cb70599ae2c46a91719224c9195f25238c619132163a442c82a322dc6e94a137414558db2563a46185ea4a45c534959191d22f52910b23286913262374b905e9361669a89e98a324838e916b48c718618e318c2fc690bf23c314b9135186444d709b5048289b8504ab4941bca120a324918c52228584389b0bf30c5ac9322238c21cc911e2acb71314a44d47494a3751d)
(k 7 26 0x5fa26af8a493119232c6b92929a4acab26a494839170cb1d28587d0bf2b4508ac8db2623a53d125192c48a693750c3448390b22e918445375b416e5f90b1aa868888bb8bd35c988ad21a48c6da3223a42c42cb91a2654be8a0a86216aa89eada29a888284d71869a868a524650511d282414dd))))
(br 186
(k 8 24 0x2cc30cb71922545686594214eaa96d17e1c632c4195511a3888b98a1862947d28614aa78918bf21a4d8828ab17e20e4d8c52e43244689b44c26c26d1d11d4348288d22236d370e913b41491a161b644d190a1a0a4f48e91f18a41c4450b24a434415192266b842d1d374294898ab1862225f87d1722266b82fd3126ca1871a0e25e86855a1609947461a4617735c89a3226a53c53d0b23a2343d85c95624c6d8c311d38c9186ba328288e9ba0f84c49e92930c344a50bf26ca791d24a1423e8adb122dc4ad1717250c4bd0d11135c838554679568586191d48c35c89a3229e24c5f8b72b236c294c319e1268e9231c682853d1d37587)
(br 144
(k 8 27 0x1292564bca08b309ba26b69970c342ca18b6a9e2c44f88f09621e4ac9e9730c31bc9b9432262fcd70631622f46e8e315a2fd3b13b1c424a898d713e23c3a50b11a11a8294f11307935d4309b07135cbf2463246e8d21865380b4c322e36c6e92326e324c50599ae44c648a11aa41c9193b1c636c6e8fa1928c86e86a92325e57cc30c345ca792521a22eb69191ae98886882986494b991925641c7194f11e5b8688948d526c585192624ec468db16e45c43c988ab20a234c319229e41d0b1ba5285b90b1563a46d9370ab3146b86f1411828c86b95941c4f44e91724a2c46b892a1a5086197e44c988dd2e41361665f986112678d516e5cc83853a6e1aea786b94244433cc925620e8290b10f3a430d2310b19e35c5f92b186a09171c63751d)
(k 8 35 0x12503a525474898b71325644949b0791f4529712cc8b8d10de2829488e91a32441d0523e16e6e8414b925e4dc3d91f0fa1c46289b226b08832761262cc899960dd2dc928a719650cb6a6217242c89a321a288824a878c12e21c4aa9664143788d15360cb999118a584a191314e4c48c844cab444414d135c474a49111064646ba1a14e2dce309b21a0a63e8cb1061c4648c50de48ca98ab23214e8288e96610d26d252fc11a9d9b617e554af90b141414559171d23247185f92544c5244ec8e8cb19224c5989b2ee47d311aa4bc86862a2e24a9188889b4a435d0b16e222828e343cc30ad0bf29e898b725647c718cb1b6282648a0a0e25e5088ea164a4aa8d11d228230c678b70e25ccc893120e344a18a149415692a2e24a2168e8c326a45d2309b26e8688693716626e9793d31248c95895a8647c435112522b29a8e341426c898d122e3a4dd0559ae1a28291125224c898c916e4c4918db46599))))))))))))
(br 135
(br 69
(k 8 38 0xc31ae344b597306b986b28952a6284539492aa2b49e8b9061a3e8e8e722e4bc30d290a624c47ccb0e92cc14d30c59a3e2dc67a0a18633d250474c32dc478d714229c4492515a39c598d543454c50cb341c32d190d71265589290d1622dc948d518a6148b8c28b32948c90719226d2b1ba22e2cc869072324944d8e723a44497897a86ad85f82c4d118a2052528626290867a0e414315111252524c85986198e4d4a188113e5ad2f15a354748932762ac958dd48c30c30d3d27650c4ecac9d24dc2aaa1929354355310919869a874a324ac2f55b15a1aa6590d1ba232648d71ce8989782aa5984c9066b8b70fa2b4508b12e61ae5c8810559ae49862a8648d252761ae4dc35cc547449529061a4a48c8e95b44435c9ba0a0b75049598326a4dca98ad1ce444979430932866ba323545dc679d23750b13b19e282919171966d8e3)
(br 177
(br 109
(k 3 5 0x82a824ec3194f)
(br 113
(k 1 0 0x0)
(br 139
(k 2 2 0x53c2ad2b)
(br 27
(k 8 29 0x23a748b11924149b96624c4187b23e294a9935286374868bf1194ac41c9284dd1d156678e921a354a182fcbd464464c91060cf0ee29cb31ec23c6f44c2ac9586f2c23549491125e29ca796b1ba50c8c96e2266b93b049a4a2b65591d29e2565b89f27633c918dd1d28588987493635c8890b2764bcd112511a2849893d2864dc8391f17e2cc898b70b34a4648d52322267482952b23e2dc6892920e8285b895a16494899191aa4c4b91254344c4a732c7384a88ea3e32467921336554a994927a2fc739052522e4868a1a5e1cec585fa4617e6a9a312349450c4b1372acb38a1a1610b18ccb19b2ccc3)
(br 48
(k 8 21 0x12521656c9b91f0e948c50d1111f4ec988b59414a424c6f08d29ca788ca564144ec988d714a65895a1a25e35c9190b30c464898e913b29c8f929256414868858ab1ae47ca69312462fd2510b1d22dc6e8f6256a78558de19e2565995b20a6886b913262294cb0d724642cc369442c7492920a56498885a4620a42d7914d5ac42d3b12523e4c5491054ac4ec95905216a9842cd72265348ea6a1ce2cd0d14325e4446a8b324642cc35d424a8990b1132949894d1ba20e918598e720a374d10b31f42ac6f10753c44c9890d15a224598d732c5b4868d730d21)
(br 42
(br 168
(k 7 22 0x48c7491117235c6590527639c4750b29a1d242c959235ac18a8e8d726442c7492323442c748b923239cd11131d25e8aa87d11a2f48e8c930c6e86191343432c44ce926a39c8890523a1d29190b11321632d250b320a42c6e8e73445aca190b30d9f089a3a2866193b1d21ce8c8cb20a06f4950b2563744ac33d13435a510b252474888859864c44753b20a216a996b0c312548c8594f17a9a88e92920a2ccada924ac6e89591343581)
(k 8 18 0x1863445994311942c8994f1074ac2dccb1d20fa42c888d7186928958cb4344348e83d9d232c9894116e39c828a0a464442650b149216564a78a10b135c988b910647c5fa4a16632c9889b1ce688558d110d5ac738c930da511d07b49444d23196414889410d742c958928cb25642d1911320a39c6e8cb2326886886ba7642cc312b19686b0222632c9292f2a61bc3e94f28242c5ac5389b19e4952b0e948c2cc44c9b1962646b89f1ce2c4d10739a235c8592330d21))
(br 36
(k 8 17 0x65882a563a4868992464442650b0b32264c45f8d74942cc6590b10b26c739a213b2dc6a92521648cc31232222766b90718b44cad8c520a286858cb0d14ac2e4e90c52868686590b2568cb1a1d241488889a464ac85848d1d1ae53498a4a19642c4d8e71ba6888590d1a26189d8a724a2e442d1d125464988898e22468885c8d71ba4c4739a213650c95a9e21a50c85986cfaa21aa494888c91ce33c4c8ada160a74aca529a374989230b319642c4d8e7222688ad8cb53c5ac688e70de2f4598ab2a62349190b30d21)
(br 30
(k 8 21 0x44c9289aa463a44ed0d2b64ac65846a0a21a948598c31965b88992b1968c8928b92464ec6e91d1868585b8cb10641c598e72626288985b9963a44d8e723a2269188ca164444444386ba161bc5c91f1062fd250b319642c4d8e73442ac688a723a39c64986d286591323a2e48585ca4a4c43a52309b16e4ec6590b1ce688958cb53c48c738c924a2cc5590b1ae6186586aa5648c4d51308d13639c6291134435cc30c31ce44c65a864644ad0b0b90bd1866b93149439ca1a9ec98898cb0de4ac8588989b4942e4528a111a444a79311ae2c4739a21323a52309b2164646289f24a39c7d10d24642cc367c66cb593b11d5341c48931268435d7714a41c6e84dab654c9192b12b19630cb72321364950b0e719642cc560521)
(k 7 16 0x15b2262ac9590b0ab1bc4349293132c20a598cb21639cd111320e42c659251f41069286295620a6584da861ec47d3b14323a858e71252cc5846e90d1d24c85989b19642c739a21ce4149190b1964947d0342da689431ce2ac858c930c6d)))))))))
(br 51
(br 109
(k 2 3 0x1369d899)
(br 113
(k 1 0 0x0)
(br 189
(br 144
(k 8 30 0x5990b1963246791d1432944389f07b2fc42d5f26a2ac44c4391a2168c85998a2224d88596e2a64ec4d90b13e2ac6492330c136658919863145591924a42c8e8dd5ac2dc598d712b42c42c65a4a1ae4c93123a2fc5e51309948c264cf0cb20a23c4f90b136444d10659262ac8ead614a2cc1d8ab13648c9290b13e6183209b32c35d0b1923749293123a2fc5e5131790c66789f0ab48c2dc5990d11e27c4d911162688929131364746ead60de18c9b90b192314598ab24a27cc3154132858a526a41ca395f11a3145b9592523548994313644464852a76474988dd0d733c44d230cb11e4dc4c89b2226884d8b923a3756b12f1aa4449290b30d810a72768b8e7)
(br 168
(k 6 16 0x22642c648a099e27688831c88a4a6b91714e2dc5f855a56414868e713127635c6490528644c4d99621a4948290b15639c649171aa444c3)
(br 192
(k 7 28 0x494cb16620a9588ba1a5aca1895a6a196988b592f28661850cc326e3549488f15a47c8395b1568885993b54c2dc4d92913130c559171ba9188b92b46426c619252524d48c8e744c1ae31d2523a5ac4f8c919e2dca3911306314504c32b245c9593b1a232c6a8b0a0a54c949231d23750b)
(br 210
(k 7 24 0x2cc8e8919562b2618a09ae5841a2928558b935c568a722e23c838c91aa56c8f8dd4c430d051054ac0cf4ecc324a45c738d5252868a6895a0a47ca18b319241c7492532c4a49792b4642644d84d9864d4a18c523239d130b31a253c528d513e17a9b8b71ce33c314a68b712627c678a52ee51cac88930c24d7314f32c8b93b1254ac1666ba0a4a4a99231d23750b)
(br 42
(k 6 17 0x1ae166558cf0d529c3e8829964c44ac9b12548c35c8e93220a528e707d13212665ad626a4647392544c35c898dd23239cd106295624c7387b0de2fc474a711a594648a520a4444f98614a172958e91ba48d17)
(br 12
(k 6 17 0x15b32c8394923e256868a0a864c4928949d21ae2cd1d07b4444ed530b31ce2fc748ab48c4ad1909aa3a33c749191ce8982ac928cb35c94895a760fa3446598633c919531d23750b)
(br 222
(k 8 21 0x4ec978a0882966958e924a18a8e84ecd74442cc8e8689862ad2312b464a986289b23239c6aa261194ad170d723a464828d525e45c959110f65649d8cf2a648c748dd42c1ae558b717e17a2e4678b721a4ac5f9052464c4b306a97235c4d9961968b8e70869a239c6a84b25e35c3586891a276628ab19609d13292a16262b28c90b94144c49f0cb45cc307c42c31d131563143186b1063243e89599e3444d8b717e1a249424a8e9d251ca191f21a4ac8292326259895a2e39c20a6b9251d23248c89b32c4ec495131a254c868e709342c6a8cb22e3242e50530c2b)
(k 8 24 0x9591f20e56c5996129226c32d4326249474861a22474af9530b323a3a455a462561966190d3144ad190cb24a3a48c8e744c2cc495371963548b947276534949112b24ac3d8cf24654c748dd42c4d44d85e8cf35c5b9312862fc35ccb0cb1ae33d130ab10532d3b0ab0b74145e8d52325c85392b45c738a189291348c658659534ec35d2f15627c35d0b22e6183e18e2e4354678c52323251315335c5f96b22e23248cab12b0d7156598b719e60ca99232b23a46ea161569d8e70ab1a229c5690d14a35c4d9960a518c5c8a711a314888b10c52ac5b892a1645c4f9861588c8cb1d23748692b0d749432d3112b1d252824ccb5ac504cf12544c3a49291116e42c6b91934433c5b8de1968b8e71232621ae9d9650f654c86892a263248b8d530c07))))))))
(br 213
(br 144
(k 8 24 0x2564a49891d126494979351132ac9188ea8239c378b70ab4ec1bc5589b16e2fc65a9e1ceb591912512b5645299524651ca696b28221c7493b23a858358ab1721c45b8b313632c5e90b30c3149d92b2861f49186597257c4d89d96e286b591912f2863a443977276534918d11ba858e71431434ec888cb2462dc859861b850d3b17918639c94a261d2a0889a4a286b582714348c4749d8e72462f5350ab1963b89f0e712612c5996b156a9835cab1963184d8869863d88998a1965b85b8cb4ac8c88e925246534ac96b1a230c6ea162a8558cf1ba32c26cb91232fc6b8c51ce2dc32d2b0ab5ac8c8a691d1a248c6ea1624a354888cb17a42cc360423d17)
(k 8 20 0x1232861869d86193647c949052d64348c8cb12526a5b4869191ce4a5130cb45c1ac6596e16e2cd2b0e70ab35c3d8890fa33c5291719648c688e92524ec618dd42c2ac56d4308ba1a344928889ae619730609864d9191961ae958a19235ac30c7493725648c6a9612864348c9291ce898598cf16e294949231ce32c748689863750b69422e35c9198632c4152b12b464474949191ce8985b8e71d232c918c31ba8584ecd716648cad8c516e4646586ba56246b589291d25246473a260d72cc558c528232c948d11d248c618dd42dbd12b11d44c918e92864344ecb72be3144d919222276474a69231ba858e712b12b32c898d10fa21c6e8cf20e48c3d8e716e27c6f11328632c4d8b718a4449190b30c23d170dc2466191913632c474949191ce8986596e16e2cd2b05291d19e6b929276534918559863750b60575))
(br 237
(k 7 20 0x48c9a8919361c427d4318b5cc26cb313b56c3a4cb1294348b891aa6226b58888e924a4347398a1968c8558529962cc8b92318c48ca19262465b86592522e20abc93724625e59a5624a26e8e93b2a64acb5917252344ac8e91ba48d0b)
(br 42
(k 8 25 0x10b26e41c8f92910653c4d91314e3444952b21a1b31943d894a1a5fc8590511a59464986276252869961324a48587d1a27488e92511d2cc898e70c748c4bd051022e46a95320e584948dd23e18a33ce912920a658528b34ac32c8ea1ad28495132569884ec4345c98668c65895166b69230b31ce32d430ab09c2fc68ad633651c9796b27650491abe1961f4929431dc5ad5309b196ad89f0619962ac6314331448cb712542c2cc3750b22695a4212632c2f50b25639d190cb25642c6191d24639d17)
(br 222
(k 8 23 0xcb15630cdd89a892a8e28ec591f28639d1319b72c2ac9f0ab48c4d56b04d98631465a761252ac918ee21a32c8996b23256c918c61968b89196e1aea98294cb16e20abc9372462cd2b13b11d50488905252344ac9231ba3a50b12518b30c4d42cc27a8e47ca18e744c2ccc1943126138cdb96226c789f13548c5b4af8c5129504c78e74ec23e898c5246b5844cab136252658ee1968b86553b2d6464d195b24645c630cb16656c8f96e276a9820cb719e2cd2b09b9ae30c499532ee4a4659172764ac918e91ba85b4a13b4d4c29430cf5244657919563c5857111368c31689ace23e4f8bca4626acd8a192350444c9aad615626c918ee1968b86398f1663449289db36464d195b2d648c8b8c618632cb70c354c3548b9231052cd2b0a09251a26b8c323a48c748dd42d75)
(k 8 25 0x1ce4a4dd98307626a2348c89b23e50c73a261561389f0ab48c8b9530c55ac172618cb13e45ca9a7618627ca18b32b654c8b92318c434b71431364948c9372462cd2b1251861ae978932864ec9586ba0a45c9495324637474a161861ce53cc799523e4a49aa7632c8b8ab13b54c53d6b0cb56c3b8b32320de1569d8cb14f68c2cc990f629c1ecd111959cc789dab6156b588e98a8986589f16654c4659b2b6126b592322e3185f95b2a62cc8f96e16e33c59a561ae30c35d2f2ee4a46587b13e24ca994322e4ec959231d23750b69435c959132d61ae2ac8ca162164ec8994a4c442d1d2461665646589b2224d4b589f2626885b8c90ab3548895353c7385c8cb1362ac628e715f4144ecb719242cc30e911e8ba421562dc5f88e8b922629c4d90d26223cb322e31e11318d3b28645c4989b246618688b91ae2426187d24a5345690d0ee45c4d99639d75))))))))
(br 225
(k 1 0 0x0)
(br 15
(k 1 0 0x0)
(br 99
(br 109
(k 1 1 0x12f)
(br 113
(k 1 0 0x0)
(br 213
(k 8 25 0x89923256294414b91ae1322ce559592823750b05f4ec35c3d92b29c8b88993b156a783d90b34456c44d2b2765348893515635c8311d1ce4449d94326c50c899292221ae978d516e2cc9190b30c48c21d131232324dd0b16e41c9d8bf13e23c8f94f0b31ac3145594e45c172598d71132952b13b2264ac8893515635c8313122639c4f96b34444c8e8e726c20c24a8894e2ac4f8b916e2cc9190b1aa61b4a22639c918e9135474829290ab2dc8c84d9294ac494a089f0be282478c30ee8581bca0a1644c33d2b12b0ab44ca71192942cc859a21ce4d8a18d516e57c918b321661855a9e45c370c326a50c6e9071662b2ad8471132864d85996e3148c85e9054ac234738c9156374918c30ee85b02ba89a88f20e4bc3e87b2825ac39d4311a12695855a162164c859abe2dc2acc511318c9185990b3444747393617d11a9d9232162ac738c930c8ba4214a44c6b89b32c2b)
(br 27
(k 1 0 0x0)
(br 3
(br 189
(br 168
(k 8 21 0x5289b17239c4694d1561bc53865a2e2268e83d89b16e35488986374494869351ce35435d050cb45c88889a3a2ee33ca68a19ae61b3e0872cc4c95b19623c538898de27c4acab0b31569188c9250b335c5291d1ec2cc658d517e314558d71722989589315632c828d720c32c838d124a4d88587b11a1c44d83796e354c30c51d2888da0ac2ccdf8832d653ca193b1563a45392b21a24a3a473a261d23791709b1ae294cb11321635c5b9111aa618dd6041ec48c68a1644c4d8bd29e29c95889a1a1364147d0de2ee48c898e90de499170d726226c8999616e1669292319e4446a98637455)
(br 192
(k 8 16 0x4944ecd71ba414658e921a3148c864a5624a50c7491925632d1302996668c5c91d2a630c918dd42c2b0b324a2766b92b1d2374868c523213635c5299624a50c7491925632d131252564dc8b93b2e654c619231ba8587a1864ec4c52b1d24a46e861a1a23a358c52321ae354cb10724a3a48c92b1968986592b45c474a08d13065ac8b93b2a630c918dd42c550a7a623a4869192b64ac4ec6b93132c32c4d9530d63248c8e71868986b91d3065ac8b93b2a648c6e8c342c61)
(br 210
(k 8 21 0x42c4c46b9964ac4ad1307d1263591708d29c24c710a715a2e45f8a631433c7393123a35c8310b1d2918739361aa3243448d1ce61885a221861ae9d923196558688d723e474958e91294348c85c8a532c494264831621bc5389318632d1312524624a4c8d122e32c618dd42c3d0631861864d86b1564ac8c8828d532c20c6786f17e374649191ce30d1304c91d196534b324630c6ea1610d246618ab18a4ac8c8414b9262658358cb19e26c738c344c494558cb126534918c31ba858323084bd0b26e47c2cd2b2a650c9d94f14e26c464749251ce898898ab1bc8b86b89b14a6586b90b21a39c649532262dc6a986158559251433a4959311ba4348c86b88ba626586a8e924a39c618cb44c2e46b8a52a648c618dd42c55)
(br 42
(k 6 15 0x52424cd711d30c958dd2264a4658e909943441d191254c4414568e91294344a9310fa3748c9a210d3548289b13e3749894e0834ad17)
(k 8 23 0x9184d98639c8292925e54c3552b050966858c910b1ec1a2504c34ec8b85992b2465588691932c48c4dd1123a44ca484b252314af8ab1d2286868cb20a1865b88b9134ac2cc958c32461ecc18dd2a6858599314642b0f22761ae858c519637474882a1a46453d131231d230c898de2324952b12922232ca48e92326891714320e4c46e94d166538922464446b9071963a432d0513b4342cc86a560c34c45292322e31895a3254c41ca18e92323151308296648c6e9592a68585992b073a4a858d51d244435c7495614a26ccb0cb166988868b906b4445b8d530c4c459a3213742ca1861a2617a958cb0c32e4530e724a3e8958cb45c2b6f444441c6b24a2342cd0b1254ac32473a3218635c858f621624a619131aa166838e90c31d24c47b0e9444474618e95046d097a160fc3d8b72a62fc628e924655895a2e2162dc6a8a532c19)))))
(br 139
(k 1 1 0x12b)
(br 42
(k 7 19 0xb30e744c4952b11350c345230b31f453c991134ec14a2f440a264d86b9431a2286899232166184c51310757c949351a272cdd9431432cc4c55b0c32dc50d1911d1ae2ac9d9231868585c9134ac3a49291922253b4a26a2342990717e2cc9188f11356c4985fad64ac5b91911942c39cc513b21648c749569086b89b226354cb)
(br 144
(k 5 14 0x1430ab23450c9b15f5ac44cc516e2ccad882a5620a6591921626244c73a4a16e32d4f)
(k 8 23 0xde659130c626c3e87b1662641f5232220de858858d716229c5c87d29e4c473a4a17235c989192224ec858e734462c4ec7b0a6494a99231aa5ac5b90b30c24a8586f25629c2951312b53c294cb0a71ae39c5311323e2647490e26226c658e72326887491923a49473972153344a192317a2e4859861ce4947d13728e47c9d94125e1ec49892a5654c47d232be2345b8628fa226a18889051255649a92923a4ec6e92342c44ca193b17242cc31191d247c4d93124a65b4a28653c598cb1d21d29491110542c5b442cb92261f4988e749432c859131ce6888991f1ae50c8592330d756f41d2464bc96b29a47c8e92f2822164c8a0a461ce9288e91319635c5310d20a474928e72e450c4d88d216618739132464ad3112521a3e8899430a74ec3595b12653c598e920a4644dca18c32b237491a1620e47d5314343419e59a5620a42c928d532ddb635b1)))))
(br 21
(br 189
(k 8 23 0x4746b86b09b11150c5b9551ce5ac948d522e2cc929232a6618c510556c33d2b23213635c5299606b256b58619063148c95b16619e50c7390726c65a2625614d5b4d726e26e8e91727654c6e92342c44c928e72462628891720a57c628cb16e2765584753742c4a492a562267485c9131ae39c68a321134ac48c7393635c989530994ec378630f64448b8ab12b15923a414a69292ee598dd22e8585c89b14a6589a94322227c9195315610e4950b16e354c3695bd1232222866b9051963a4474a1a1a3148c85ca5623a4947491911e39d1312f1864dc32c9325654c918dd42d81)
(br 186
(k 6 12 0x6589aa564c48e95324616e4bc928ab1662da6b986196a1874ab62868c88e8e92924a48ca2620a29aac91d27654c889432463750b)
(br 144
(k 7 19 0x2d6256859250bd31444d3516e226a187393648c2cc8587393668855a9e21650c6a9960f61a24d90b16635c558e71926186292b12542cb998326a50c73863246344344ac91317e324988e72cc2dc55a9e1ae126858d52864c44d9962163d8689231362e46b8e719242cc376c27689861a6a48c106324c350c4449785315623c6a907346dd8b32b620a6586598a2465b91912542c20c42cd722632d2b15423d17)
(k 8 25 0x1ae186a18ad17e3548b89aad6226918dd2b641c44cb318a3a45650d19611a828599134a44449196e20a2cd2b08ea4a20a688c522e32c918dd42c35c8989b1ce345190b593b1d25851313530c4186b1261ec4156d3765cc30c73a8628659898ab62b68c861aa62dc48c82a5620a45ccb1591374749d93522e4a465865a0a4446e92342c26a898c30e254c359292e66ec49888a862cc44d5b0b35b456d190c32dc43482a561d24148b9961ae26e9784b17232c2f94327624a619231ba858321ae4ec91853d2544c569071aa186888a4a8611f30d5313b2864188592625e4dd5b0b93a49885ba1a20a958898d71a22e44d8e74642e4528d723e26c9899614a3748e86324630d17155a5))))
(k 1 0 0x0)))))))
(br 168
(k 1 0 0x0)
(br 213
(br 21
(br 113
(k 1 0 0x0)
(br 109
(k 1 1 0x123)
(br 27
(k 8 32 0xb32863743e91925e23c628b913e29c6886799635c8f92b22e48ca78d51924144acb71134ec2ac598cb1365f9110d720a444bb95923a4dc6788713e3a49d9231ba858b697f2864bc6a8b719642cc30e92323148686799635c9594f19223c6a91713e4142cd2316e1d29d85583e96632c4d97e444166628929961ec678d124617cbb88713e3a49d8dd42c4949193b286434828d512f32c5b84aa1645cc36942262cc9b11332c5c8b115627c5392312b2dc4753b1131562cc4d91d2fc156899ae44416ec195f22e51c9796b2e654ca188729a27c7493b2463750b0c51ae1aa9897118f444a489f2ce54c869431234148b986ba85982cc9b44c958d711324a35c98996196a7889ad62862cc6597e4642dc9593b1d24746ea161962d68990d2da314888b724a42cc322e908e7)
(k 8 25 0x3741bce91ae32c42d0511d43433c6593124644c3e8bd16e9284d84aa1648ca993b20a618a189b12330c9a93b21a23c949051051d26586ba322465b8478d72322f4a988d2763a4918d11ba858aa23a4ec9189f20e23c4988993533c5b9192161563b8a1192b5865a2e1a242ca189f16e4c49d9232822823a51d10d1962264d8c911a3149190b16e618a991353c4d4a18d70b91d29d865a9e10eb987713e2b6a99412462264686598a2dc8c8658d71d2858aa1968b826cd121a3a48c90713e2dc8588f5ad2113b0e919635d0b2463744a51310b3144c54315f12550d0d14f28644d195d42cc838e913e3144386891a26c888659ae1964788b97224a94865a0a0f633c748a52a648c61a161965b86b9ba16e50d0d1131ae4c51960449426d132464a45b9192ce32cbf0a510542c9193b2262344d8dd232958e7))))
(k 1 0 0x0))
(br 192
(k 1 0 0x0)
(br 21
(br 12
(k 1 0 0x0)
(br 109
(k 1 1 0x193)
(br 113
(k 1 0 0x0)
(br 201
(br 115
(k 1 0 0x0)
(br 42
(k 7 20 0x344919862ee85891a26564838931ba252748b710532c32d310cb1ae2e498a321022265593711e3545c8931ba1928c8929962dc2ac659d222632d3115324642d0569426c57d3b2a65ad0d041a2630c9d86a97e48c6287490e54c32cb311e35c26a6593b11ea189293e1ae859191232dd2112f0dd42c898bf26a494919194ac2e46e8c323a48d17)
(k 8 24 0x28242c41d590e9474929310d544c2dd6b24613616e9d8b92222c46b9313445ac4d53b0cb50c5b9232166186595353c53d1711d10b35ca18b11aa5ac4992b19228e50c95859a1624c3799e4c42ad3b22e1664789f10b1965b8858ab48c2ac5997e2465ac319431434ec5991710d54c5b90b30d8d0d723a32c6a8c913e1d2679432a62168287491a23a62867a6a4c442cb70cb4ec4745b8c52328691110b156918558b32fc48c9d91334659c658b397245c5b8a516654c8598618a42c42cd72be53c8f94722e50ca992b16e4ec24c598ab41435d310b71668691110b1569183d8919562ccbf0ab0d74ec898b397245c598b72a642c52986d2845cb595b4344d52b24a24a85861a2248c4dcab12344c444e90b92268c89a8e916642c378dd1ae45d1d5d5bd)))
(k 1 0 0x0)))))
(k 1 0 0x0)))))))))))
(br 115
(k 1 0 0x0)
(br 144
(br 110
(k 1 0 0x0)
(br 81
(k 8 24 0x22253c558a52b22cc508b923a35498822cbf0c54d422cad0bd264538888fa4c43553d098a6a508b58e91aa8e85f9a218692a2616e354aa9294ac4ad2f13b45c14e439c636c41c6286929a2f43e8d114a30c648cb42c4d49495923a14a2ac74a7a5545acb916e0e9474aa89b27a4d5411110b93a53b0cf45c45d3109936c274408c713e2dc8892f1aa2e4c31315352311d18635c3551116e2644389f1624bc6d90b43431c5e90b19215a658b711353ca082f4b71422249e9312465c91f25e27c5f8db21a35d1903e90d50c5b8bd11a21c528a106b9865c95910d47432d0b10b2cc8b8a791d16647c5f8cf26e4bc6ba0e13f2dc6a91f17e4bc658cf1ae2352b0d14d4559230b936c42c6d93511a48cbea3238d05)
(br 69
(br 60
(k 7 22 0xe95049d8d11c644c3445c8e92864ec4f8db22e38c61a46156b6925064a2619246aaa20e44d4f1134c42268391124a2b48f97e17e6b83547494148cad92b19e494718cb18a47c475072da1b6196528b913e344589430fa494b694214a649311ae9b867a1a0b721a4bc6789f0b93446aa1632c61861a6e20e9188d15636c7193541444c53d0b1434149e89b13e25e6b8bf21a36d19)
(br 195
(br 42
(k 7 24 0x2162e45989b9b64448b8cb15638caa8c31ae0de43435c6511a36c718ab23a8289190b1265dc2785328626c538892be23caa91f2b632c3d8e3166898918e34c4314658cf16e234c91131962b4929112fc234649311b635d19)
(br 27
(k 6 16 0x14115922627d231b632c618e30a14c4475170e31662dcc91ae1564ac6597e0bf4750d11319253c6d8d746430c858d70a71945989d94248c2e4db19223441d1d15638d05)
(br 192
(k 7 20 0x12630c5c92323a38c42cd71234dc4f491a861662e49b14d166628afa2619644cbf12f196294828b723a6489b91317e988869311ae8c88f88d0fa42c838b329e0ca224419372e48e8e310b35c48c6194f50c2ccc50b921a5049b1174c438d130cb1c633c5b9922223549494d19e32cbf0bd2262fc6d8d74644f)
(br 12
(k 8 20 0x4ec57d1323a234888c31ae2225f89791d4348b8618c51d243446a161ae32c6193511a48c558db1c6828618ab17e9884688714a474c90b923a44c718b70d22fc2fc7d09b17244c8890620e3154f0e917e434c30ab0c348d0b0ab17e6b8618ada2641c8690b25eaa86590d2164ac918ab1b638d0506598a2945b91d3243548b8bf4c4610b31c627c5b93113616667871a3a1425c8919b62166b8618cb15a5f86b9251c6504468b72ac6d0bf0cb4145b8db1924c519)
(k 8 22 0x1c431d0b2e45b8c50b901c46885a3a38c48c8f8cf26c11a91a261231253108f8926189b94f26244d550b318a2dc2cca132433c5e8c31066b88e8b320e4a4569252225f82488591d35c8292f11a36c314e31d22dcab05289217e8989f1924c4868db46436c7192318635c32c678859ae36c4692323a30c71a0a23a4d891a621c6898628cb19e2dcc90ab1862cc9292919e32cbf1772622fc6d8d74644f11d22653c9296d1134d45b91f17e1136445f97d44447cc311d4348b90b0e916630c559235042ac5f9ae2b242c56d1329a41d5514326a42c41c932a648c558db1c68281f4c514a2dc8e99215a45c868bf4c44346b93146461)))))
(br 210
(k 7 20 0x314b32b62846a94111341ca685599e324658bc9c619e8b8db0b91252ac748ad1a25cd0b0639d21625f8b71564bc4f8cf1b630c4f4e313d3248ba4624a45c508e30b3325310c322236c97a1a22629e858c913e4bc868bf1b620e6ba320b950ca78b317e186388b710b41cac8528c94ac9a8bd11a18625659a3a48c2da83a321ae558539b638d05)
(k 8 22 0x4ad0505ba0a24c6da761725589b0db48c53424d072468e826c82942254928ab33c41cad973216898559c613b4347191327a4dc3452330c2e4414b311330c559252fc1568991116e5b48290d24a4bca088990521a38c888e9474a1b2210b41456d1311a614a68cf23e41c23455a4617297aaa17e414a18829421564150b1c66b82fd130c348c8f9174c43146590b25e294598b732420c528829ae17a8993d11a324659172624dc5f92313e4346da321231a238d131861425f55922e2924f4c910b5b441d4129a49444c7494113e38c978c922e8e832d3722241d4f0cf43453438d1135c35444d071962b45592523e35c9d9110c34d4bf0c92222fc6794d20e13630c5ca462268f85cada11a859411ae43497aaa20e2c4618c910e2dc1bca51175649a85091a2568e883a4636c558619c68287192f15657c6892b0e348c649174c41ae4dd050d72ac5691724627c4d93119620c9e8bf1313246d90d46401))))
(br 189
(k 8 23 0x5f8a985fa468994f05c9865344391f5544756d1075645b9170e950430d0511724634467a6219644d0d10d226858618e92ac5049589b26e48c558c31d2528295134644ec919b61430c342d052222fc5589b1c647cd7135222324444c522e2dc2e49ba8222e2dce325636c47489a1617e27a688e90d142c6d8e320e5048ba462262fcd71131664bc8e90b1b6868a78d72628c86b87d10b2f48694d11a4749189f17e21a618e31b682832186324899552b22268389b2622fc17abc8899865048e93122e9188e93735c44c6ba32232868598cb10d30c5285b97254c4f88ba3e48c55852a3238c6da0a2a8888c9252186628a69c64745b92f2822828b92b1374346d89290723a858438a527630c9891d28245d230b916610d4ecc323a41d0511346409342c629372b6978c30c34ec4195328644c718bf35d81)
(br 27
(br 177
(k 7 34 0x8e9232b2584b686f2862b45895517223aa08b717a3142e4ab12342c142749a225e988898b74444dd2505599e24d4f2762166191723e0c12864c48f966166658c3324226559ae17248c41d1d2fc2cd0d1170a542c9793d1922166593113e2fc6b90d464444314c938c4dc868688bd14a8586199629a5b97714233c30cbf29e11a558ada320b9162859371422fd070cb25659883a462168e9171c68285c90513653cdb)
(k 8 28 0x10514a32c8395526219218655a2620a30cd113b262a78558cb1862842f97212344c859064942e48e8b310530c55a822164acd70cb0a52348292b18a38c6d8b94dc38c6d9362464ac658c32fc19e898d111d284978a525641c5b89da8230c3a55f1c645c6d841d4142c2346884f98642ca090722e918888bf35c25e6b93516e5dc4392311a30c35d3b15636c584e3415a504d86f0be24c348bf0fa2acb98d124a8992b17220ea08b718638c8b95f1b61d2858be8629862e44d4d127a5349894120e45d230ab17e6b8418b70de57c9193711a4d450cc30c34ec558e31b68287a1d22fc838b92be3148b8b71134ac4a48b99619686832cc938c2e4db1592761f464a161963a46d8c322e5285f9ae0cb4ac4acd710e4bc8b91f26e2349d8e315648c6d8c326a828f21ae256a78b711a27c6493113636d19))
(br 225
(k 1 0 0x0)
(br 15
(k 1 0 0x0)
(br 213
(br 195
(k 1 0 0x0)
(br 21
(br 140
(k 5 16 0x5c9961f4828b69ae234a08c92c627c988bf16e4344d8db)
(br 99
(k 6 17 0x5c821cb3284558829072942465c8a121a36c718ab0ab4dc650468db5648391f18a4dca18ab55421c30cab055a6e5989323e23d130cb12330c5090615625689a621c629e839921aa36c889361071bcd70bd20a354bf)
(br 39
(k 8 19 0xdb2b21c68e8cb13718a8990d1051f444d430e918644d0b08755434461a621662ac509372e44dc9a9ae2564d88992312330c6597e17230c508ab19219689865a6e50c504c513636c494e31432262269197e2fa1568292535d8112b19230c558db1c645c324679892865f4b99712b64948b90b2628988b9411a242d230bf35c4345b8c323a36c388e326a255050a710d32c689171c62dc4754118636c30cbf0b3156354588e312a27c56917262918558bf2e44ec6193524641c8f8e31b62ad050cb17e30c7192535c55694246898a51d22be5c8899424dc62ccb10b16ea788e8c32263a4658d511e20e2cc659372e4550c34c430ca18c538c2ccdb10b23a53c8992319e2b25293127628248c82986286718db6044ac9b9ae1134747193622648c928c32fc79)
(k 8 23 0xab2649895517220c6b855a6e29c468a192b1c6a791710530c30c7199249441c74a822826285593624644c838cf22230cbf0cb0c544c718c322e36c4750b08d0c34d45b917216918d70cb15638c6d8c3415a50b30e930c7185f23e4dc47d13113554478629051b65c88693613630cbf0ab1422fcd70b910d30c898e926e32c6d8e309b1865f895882a862fcd70f438c8999226e32471a622a8790d51862869190d2be1928b9070cb3145b90510519e9584d9c62da6d8558c924685865867a2638c619171b611e8588991720e42d231ae2762e46191d415a515f26a444718c928245c6d864a1622636c8390b48c6b84a8b923a30d050f42468992f1c64ac8291d14a3a46b8c5137434315071b622e344a09231864950b1e581))))
(k 1 0 0x0)))
(br 21
(br 201
(br 177
(k 1 0 0x0)
(br 60
(k 7 21 0xab10b414a186ba6e26c8888d2462dc42d0d1c64c48c871a9e23a6488897e17e2642852322e1dc6b8a7117464444d121a2169285fa9e17e47a2612344c2acbf19247ca9865a0e23c6a85597219642ca10c945c30c8588d1568285f8d746486885891a7630cb726224645c929c62a8199db36c4f)
(br 99
(k 8 29 0x3549194f1c6344978b70e94448f9072e657c8695524a35c859412324c44751710b2e41568998606f42c558b718636c918e326a465050991c6648898b32fc32c2fc344cf18a494c494344c618c91c636c3250b22e2162266191718a38c6d8ab1922fd230c926235d1912b26a1268592315636c71a0a1e82acc31361a2196b686944c30c509060a144d550a50de284d71074c426c344d74644148588313636cb90c31c6648918ab13e5f8888b30bf23a2ac92a26324718db12542c8b8618e920e42c6d8e319245d230cf434294988d746443433c932322cc4dcab26a38c6da0ad28321360e92ac2649b44c618d721a14234486a0a14213e9b8c515a2f4aa9231f45049b9232e448c8997e13610e898c30cb2ac44d2510545c2cc5090628241555055a0a6b89b92320a3e8b68b706f2ac6d94353c2941f5052e42f46a97e1e8a68e317e6486a9171c69885588b97a3244d8db46455)
(br 12
(k 7 18 0xb919635c9288897e17e918b71233442ace91234ac26d1f0c941c38c5f8c916e5085fa1a2564dc6890710b35c8f8ab1c68282fd130bd35d191230c32fc748b320e42c42c6288923e6489596e246718858bf35c3248e91315a2dc718bf2842fd0d052a2635d19046a5642c6892314f30c4f91723e38d056942acdb)
(k 8 27 0x8986785f9aa508932a650c628b725e4a4718c313b17e1561ea2236c13d0d0314a10be3387d0b32fc21ddb0c511e4aca18931c62385f8e214a5b8a21568584f44ca824945690d0c5282ed87d0cb2fc98871941222538719db53c282509a232832cab0712fc2addb18a24c8692b16e54c7190b1bc11313c4dc3d154658618e907618c688b91964fceda7654c6286aa862dc5052b0e94a48304f1563a4718db21618a6194d0a14342ac870d54c48d09aa260ce9b9432564bc948d51722b2859311c636d550e945c11a11a53c4f11e8993110b41c57d171c6648619db22e2ac13ce921613e628619c60ce5b8db48c13c859231365045e8d717e36d190b314a2766186193b0f410665ab622eed86b91e26a4f87b0c35ac2be33aa61ae43861a3a1ae4ec5b8c313e858b99a510b19c9d93718635c8b95326aac9231192ac2e4db06738d05)))))
(k 1 0 0x0))
(k 8 27 0x2f49d91d1562166b8829c626e988db0ab1c632c8b89321647c4786f44c3a4345132764c48ba4611348c558db23241842cab30c14a495372861f4b996d2be55445d312822dc8593b23235c718db0db16624c5e9372e4444c30d71962cc618ab26a464468db22e38d050f44c45296d27a4349295f29a554a0874a3a35c718db0cb4ec4754f1192346186b8c323a32d050ab22636c6a94317a30c8e8e31d22346910722642c9d90d20a1366b8710d734444d1714e156928a0aaa18aa788e96e50c44d192622466187a18a50c989250a141c5291728235c858ad13d464a6850a1a232468c30c323a828c215613650d1323242c92883a824c44693b1ae38c6d8c30e31ae36c558cb4145510b0b72945e89b16230c6d9723c8a08509c6648918cb15635cbf))))))))))
(br 159
(br 81
(br 109
(k 3 5 0x13b1064dc91959)
(br 168
(br 110
(k 3 4 0x286534a78e9)
(br 30
(k 8 27 0x12526e888a72c25346892b11d35c6592f2623549491719238c858919d241c3249194212b2dd1915f26e2168ca1a24642c718bd41447c9289288f2568e8d11964bc6a90b1c617e868b920e45c9485f90b1c62f5050c33244dd310d74645513b24a1ae29e5fa2650c5991925641c6a8e91194a444474a1632c57c2fd372328689190b414324e30c92462264d943256222858b0a763542ace912532c57c9b91943430c91a0a19271b861b8554bf0d548c858cb1a24c48b8c91c641c42c9194216e8c89b91943448c858e341581)
(br 15
(k 8 25 0x414919131962844d8e91294943788290620aa093113146448c829192ac1bc558cb29430cc90d718632c7490e1562fcb9056d112fc83919262284828959ae20a9d8619921ae30c598a7262464658c917a4382fd1d21a5cb6e2b224a9196d0c34145289da523248c86b93b2168e8918a110635c7d0b717e4a4558d72e44ed3113720e44c648d74ac2b09ba462ac8c8a52624ac8b90b1724a46a8cb14241c2cce90c323286891a0a0de22661992c089108897e41426d3721a3449792b20e42c2dcb311d23c6a8b92624a4494e90c932c4f45e8d7464551131074748c8d72864ec9892922e3542ace90bf32c4748ca1a27648d0512323226ca192b0c342c5093b1aa156748859962264650d0d721682b860ab26e8991720e42c2ccc92322165b892996172474a511135c48d051134c4434a09234edb111118a35c8390b2b253c4753b26245c5c9291aa186748469962224650d10b415810dc414e3)
(br 225
(k 7 22 0x47c618b7113494a192f25642c6a90725232c718e91072842dc858c91a235d1911922e9889b9112328688f88fa4638ca1a0a1b81dd231252fc838c90c9246508928d114e8c88c9174c44448ca1a21638c91a0a22624a5f8d120e4a4659371ae38c7488394213642c648d11ae8c88c9174c44748ca1a1c642c918b32862ad050dc190bf1862465b891a4a50c6a8cb25e4ac8390b25238c748859132842f51911922e9885fa1a21648c7194341455)
(br 42
(k 5 24 0x23a919491424bc9a93d15a2269288fa0a45c5c8d116641c8592b1964c4948e31293a421682a1a20a2f519)
(k 8 24 0x1131862fc9e8d132241c50885a1a55430c6ba0a24a4756d2621362f5190ab11a4447494a105284558cb24a4385f8ab1425c8918554bf444a08629560fa8b874a164c48383ea3227630d0511d28417e898e3196464d708e92548c948ab2324146b8cb21c464558d717a30c5f8892e42b1132462228e8d519634448d171c641c38d0517226e4150d1052468588ea6211342c5ea32c085f9110c3314658e33244889d923192504bb8ad29a2264351d2b25b4a78cb1135549b8869052226b88591346442c8988d2322848388f26c4dc8ca62286464aa94111d42c97892a461a2ac9171aa3a42565fa1a23a52864a521ae82889a62192718a09372b26588b9412aa4156d0c920a48d3b73c47c869131c641c7492529e4c46b85f5112164f48295620a508899111ae8c86192325641c8290b1c68eb0210d42c528d7226106599072e437))))))
(br 186
(br 36
(k 7 18 0x4ec9190b19645c32d192aa38c156889192765f85f9a222e464a111941c294c911309ba222229197e324a18e320e0c944ca10b91568c88c91135dc31250aaa225f8c928638c749071132843251907c4448ca1a29e504dd06897241c598c317e35c889231ba38d05)
(k 8 26 0x26e5f8aaa464f45692f2da5342dcd51424a4444e922e2768292b10541c44cc919638c44d4311114255435d0543441464a3205c8de8288d24630c558c91963a50b14114e6e8445231ae3743752b1d21ba86917286282659191074142cc374cf15632d0b053a76226928e9286434828b7216618649c60f85590b18a2cc44d3119e24a7486894a414444d711932c4745990b434414e3155111504919051133446590b1923a4c31111230cf4448397e464859360d54145f9232d635c598a1162106528cb1252ac629722464c4a09ba17e30c8292b1662dc9182fc8694f3128898a24694848d1320a9a868889986374568e942c4944152950c45ccb0b721632c6ba321ba7183e22e2468f8e91ba4acb690d20e32c8c943095a0a59853cd522e554918e9286374a491944c414e312925e4ec8c8ab13632c619231d23750b70c37))
(br 192
(br 60
(k 8 28 0x2324749291f2a650caa9732be4dc918ab29e4c4898e914e35c354cb19216e6e8868d517a324838b92fc47c98889a4a4bc829291963a4c312538c2dc748a725232c869191ba2568285985299e3246e8cb42c4446a89f1563245c97e23e23a898d70bf4948290b1963a4c313524a718562261372fc50d2323e888d72922cc959072164a4658e30c53a44dd0d12b1c635c42d0d4143a4dd068a1648c4d8d71968c86e1234445f90b17221683885a2e14a648a09352f44bc928d52c2b682fc91a225b45caaa4f494822e8997a8c8838c319e5346a8d74142845f91918a868dd15444c8591114a4a43a48d1114648385c90723a828c919616e2168ca1a38c464559ae13524626d1123241cbf0e93743d)
(br 30
(k 6 17 0x13714142c30cc92462fc9484dd1312548c6b85f9a24ec6494126241c858e94442845f8c94644748895525e45c859194344ec4ecc312b2cc918952322ac6b8e34143a4dd)
(br 110
(k 2 2 0xa18e9)
(br 15
(k 8 27 0x2f48991d27a4bcac8d522e2e45994913b434355051232ac858a120e20a47492a561567489ba62246948cb0bd464718658e31664a4c91052b633c508e91ae3148c826d1323e1ec9b8d51ae23c948a11664745550d20a56c50d2b2322e48397e1663a461a16232658e311324642c5b8e91c65584388988730c838e32566485608997e4ed111561a291847a2e46444d0b25e3545c8b320e24a9588b9424a42ace911932c7185f8c323286897895a0e354888e341437)
(k 8 29 0x19e4ec8390b192354978ab2b215674889a2e23a528325111aa9892911932c4dc8ca1a14e828659ae20a7188e8b5a6e5042fd23192414858e930c25e828e92324c46b8cb156314b90445132765f8b12822dc6a93d2b24bc598a12924ac658e31113a45c8315114344352912345c83889a3226a48c2cd2b1c68288891d0b92dc748cf27630d0b11322238c315193242b0d117a4f4504d7142564a488898a17a8c91725e226858d51722cc4bd0710b4ac658e31233a43a5291191aa41c88895107345050bf25e45c40929222464628d143455)))))
(br 60
(br 42
(k 5 15 0x4948b90b20a25e42d0726232c494e312329448ce92522262fd0d055a8235c8993117e5c8899072168c8dd)
(k 8 21 0x1665b97322648c748a71ae32c6485b9ba172294919562463449297e25e2929290525232c7498624a718898e91964348c8dd0b741437459943196858538919a2494bf05f9a235c2fd25216414658e930c494e30ac2462f455a223a44ad0b25232c718d71114342e51720e17230d050b907d2dc6b89b46430cc90ad1d2528989ba248598cf1ba2e4379312262ac5f8a71ae21a6592522e28623e8290b30c494e31050e21f45b8c5216464464919364a44150d1ba2465f8a08c5216204948711c64c42fd190e32c488a3a20a0de508b32263149b9191022ac528dd2e42b1130b7444648e3286284838bf0bf4344ad191ba1c630c6b94326a2350514123248c748dd18685892b18358d120a0fa9284d9ae2e4558c529224a718b3252226748a0a0e32c868dd105464286829131ba4652b0558a5414649231ba30c888e942c37))
(br 15
(k 7 35 0x9d87b44455861a462642acb7162204478cf25253cb589506297e688a50bf2b46a848d1345c5c92f11335c5990b256246748cb14238c50442cc926e8382853743448c8586499635d1910b25e21661911286464a78ab19e35c71a0a14e53cdd)
(br 0
(k 8 40 0x2b457d3b1aa5249e8b92c20c63149ba4a2625b92925e2cc47d052b632c748e325622226289a86222222919550ca35c9b0d124a508888c520a868828c91964dd071232568c86784c96632421cc31963a50b10509107d26cbf14a29c2c4d719232c2ad1911911d48cb715525698865a2e19271848d1323e524af96d27a4746450d20a18a2554d089324434d525e45c6590b1d2618a190b26245c62898a322acb90dc13b444a69590f64f44f97e2f48e8b711e3549a929256254508b11564bc5690b1d22cc658e313735c3550d12345c5050705b9368c868a0a1424148c8ab21c314c907d15a3a4a50a10b74645f8ab2e4491232265c4b696120a2846a8b927a2cc978a0a2e38c44d592924c447d2b1254a4858cb0ab3a44dc4a5052aa868718c917e838898cb4645509914e324dd)
(k 8 31 0x474555252c23548289515a2e45992f1964ac9e8e31d252448d29089a22868c91134c449482942192a08649050fa43498a2e22638c9b8cb41c264868889a23a465a162824c4dd03e97a4c4648d746441c749252aa324415231ba50c5f892a264c46b8a719621634453a3223e464958cb1d24c4928dd53c2ac6490516e48d1713522e494e311116e4d48690517245c6590b1d26186e0c544c408b11aa4bc9e88d1422cc9590521624a868a51a252442d412522467488299232c7188684da226b88292924a2acb91414c438c6492345c3a44ad051c632c8692517e8388b8c94643a45391337455))))))))
(br 186
(br 201
(br 99
(k 7 19 0x898ab1d232c9285b98a226868e312350c8c895923232858828a0a464ac948cb11d3a4719431054348c8918c31564650b6f441c5f99215862891a263a45b8d119638ca19190659568588ca0e2328685986f1862ac509231c68286588997a414bf05fa2638cc901c414dd00458cdb)
(k 8 34 0xcb1ae2268593b28654c4449b24637432ce91371ba86859a0a16632c9311726e42caa85ca463246890530c0bf44d110b9474a68ad25e2266b8932a632c688e90bf4348b92928641c648dd0c34145b96b0cb1d24152b0b74644146e8e923248d0b0642cc3251323a33c5f85fa4617a5c8979ae16e6e86ba0a25642c93137216434918c91a2414c36f42ac5ad2338c226918e91264a4538e321a414838b30d61668589295b14e53d5519621648d3711346429c889191925046894f2d624c82889a6e47c599071965f8718cb216a188c8b717e4145cc4192f2cc928a71ae38d2b0c524624a5f90720a17e868b719628430d3111332426cdd113464464d712338c4c49491950c3a44a50d23a29c719254adbd13cb1856008db))
(k 8 22 0x11320e4345b91123242c6185c8b317e828889ae232648dd0899564ec918c31a24f4838b91425348685ca0a2226b82e5131862ac74a3a2fc648a09ba308649c611148c948a117e4641a2618ab1ae8284c51932457c41d4111a46464905474474dd13b24a156a08bf232186648d70c326e2ad05092a264ec6191720a43485a3a21a6eb7a25e2828e92511d4a4918a52764c441d111ae2826e8859234144ec8290d30c30d17634196648b928230c5f88c90b2568e8d71174ec3a45fa463744bc24d0b1563750560444c6e9c617e156889072164342dc5f907414648829ba17e8c85f91335c4348c8d7276658898dd38c1f0c323e3a4a795b2324ac5990721a50c658929112b650c6e9192928986e8ab23233c658c31d2858828dd38dc30dc48cdb))
(br 168
(br 27
(k 1 0 0x0)
(br 51
(k 8 27 0x88888a3a2228690b25e3a4949171924142cd0716e276988979ae166958679ba21630c9312932c44c6590b1ae8c8618dd256718584ab1d24bc6a8b71a24c4948dd21a32c8b90719224c44d191132cc8287491923a4450b09b1ba718320bf48c4453723a54c5b88f1aa344658a1216216948b911f45c8388399217e86861a0a1424149b9ae16e35d190c91aa9886b9c622642c749ba1e84ec6ba0a3748991d25e246928ad1aa2268385f996216748a191324642c74a2220e44c6e9c612b4749291723e48c4951310538c4dc8f15a35430ce90d741c324cb1252fc18a618ab1d28883e14f2c221a8e8e33046a92f20e32c5f941117494748899232163a5110f442c919134657b13723e464db)
(k 8 31 0x18648c8f92b2aa20c5089b1ae4dc48d1310b2268c8618ab1d232c4a8ad18a5545089b1ae4dc48d1310b2268cb0220a4748690b20e4acaa88314235c9b855a262268cb260a1604b92620fa648918b31965f98e2564948e9131c6554479190e34c453d3711920a6b8509372265c830d1120a5f88293718686bb61588692f1d2414718a73742a83d08991130a3a4b08d12924f4c896d1374944ad551132842fd0726217e2cc658a132494888a1618686831cbd21636d190c318e42c718db4143a44c9ba159d536e24823e91888a325dc6b9431c61428995526e20aa79311112fc4bc5f9923757b17b36c07004e181f)))
(br 201
(br 189
(k 8 23 0x2562a82aa1630ca99432463a428507088a468988997e22e988599923742ac98a3224a718db01c0686d12206435c6e874a164448394311144c30d0d1962925f85fa6215648c5fa4a17e414830899c641c979291ba648a086ea0a4bc44d1129a50ca493119629a71891a4a2265f85fa0e2be3744da1a008859232562468994f26250d370ac913444829491c632c859071d24a42fd0d0e337422e899231c641c8588899e32c749290bf43438cdd0ac7912b1073251913b36c67)
(k 8 25 0x26e619351d241c659290bf4346e8b70cb4648296b0898d72cc659314ac4d4e30cb19e4645b8e345c32c598c311e858749190cb24a35c748a72ac6488596637432d0d0d74144ac8592617e44444d23192414c313538dbd0b719e35c5f8ab1961562643d8de1d233c6e89f45c4aca724a24a276888b72d642c8298626a718f215444c2b511153314719052562dc4ed3120e35cb686293b43441491a8620a2dc918ab42c3a4dd11319642c6ba3222248c8b90725642c5989599e3a46e8858c31ae828929961d2375290cb0cb42c889134342943489b1ae718f223a4c4629171c64145b89316650c83871a56222858689ba32c374e90e94a43745fa1a1968c8aa2789d92336c2b08e8aa2e4828d1131444468d71233a465929105434a18a097e166648dd055222494839431062dc598cb464414e31b6639c3))
(br 192
(br 177
(k 8 28 0x44c958cf2be5549b8c30d148c8294d2862846a89ba3a2168388296611a749290b126e868749963246e8919052fc2ac918b322650c948e91134644eca526220a6182a9ae1d2658c91ba1aa5f8f2117464558b31d2276828689862be4650d10535c648dd0c923a5f87a20a7189b91713b2fc648dd13548c5b90712341444c5fa3228644d2b10732c3744d8ab19e32c618e942c4d4828dd38c30ca18a4a2642c44cab19241c284e90a73744ad190c335c2168c9252766586e9351367183e0b347432d132622329b907276434474bf11d32432c748c916645ca51ae0fa20e85a0a2862768290b30c6e89a92538c790b91d244c9892921a53c2dd1909da16418629923748b86e95610742c6f14e35c3a4cb083a82465250cf1aa4146497e25e48c748cb2166188e92526a7187a1b8db)
(br 213
(br 21
(br 109
(k 1 1 0x117)
(br 60
(k 7 17 0x9a85fa468890b20e3a4508ac8d7414948cb1ba20a45c6e9c625e5347494324a16e8892919635c3a4718d74dc48cbf0c5216838ce113344629071662946588ea164a442ce917235c42c838d7414344dd13c42c9b8499ba8688390b11335c6594326226d19)
(k 8 20 0xd148c718dd1d22cc658d71114dc48cbf0bf41c4dd0d0ab1c630c6e90741430c5b96b10b2ccad8ab13538c5c8dd25216630ce919622648c8b907142928aa8dd26e868869111424d86e26e16e8890d14a30c82882a5616e838c915b1ae7185f9362764750b1ba6385f8619aa1d25588f2622e4948dd19623a7189e96e28222691a4a1362f28994f286294988d74dc42c6e95518a4dd0d13c0fa8e8cb26235c4da3221630c748ab13650c899310b34dc2fccb0cb21a9485f90535c44cc90d737432c5ba321ae374829c616e48c6785c9d24c4948dd0bf4642ccd714e45c464cb0b319644c6ea1a18a44ca18cb2163a4c30c524a4d4e30dc1669594f1863a4a18cb10d44c414e31364c46b882a3222e6485c89b2fc414dd31c3d)))
(k 6 17 0x2468988e9922ac718d714d3749e8264d71ba82882a0e246414bf0e91ba4bd2910b1ba4449ba1a17a2ad190042fc44523282246748c92523744ac61a0a32c414618dd4344d4928d738c2945ea321e8db))
(br 99
(k 8 26 0x42c9b889a462fc558e90bf4c43a52910538c4145ea3225e38cc90b73744144150b11348ca08c51563a4948e317e12a648dd10517a8c8f22862464d8dd20a1f48c8688d61ec2cca50b31563750b1ae0b74146498614a35ce30f44645f88c956658a79b620a474aa97929e45c3d9412521bc748829c64941725991120c44cbf0bf32c38c89986246558828ab35c44c354bf4c441485a3220e2fcc9143374564db0ac20a30c8b90d20e42caa858a2646430c30d1d2944eca18d713644cb91194c4648918ab13e5f85b9ba0088990518648c5f86b95632c7488f8e94a444cdd0dd324415191372467187a36c67)
(k 7 23 0x628ab1ae3445c8ad1ba3a4584b329a4f41ae55a4a24a948cb11120a26ca1882a5615a918b915637430ce929a4f42ac91a4a22e948859960f88592319638c83a6e24616e888c92164a4718719ba41c41c6b8dd414790a6a2242c6b93710b284648e314d3749e835d11554838618e31ae375050f4186889132fc4146191326e868898cb464464db))))
(br 39
(k 1 0 0x0)
(br 177
(k 8 21 0x9290711d4648893b11135c29cdd0dd43448c8697e1568288588fa4623e8290d30c30d1711720a374e30cf1864dc648bf0bf43434483a0a3742fc59a321866b86a8b914a30c6b93b32c45c828dd38c1f088a46374868e926224a9591720e46466c9586793656d1312b50c41ccb10722626c918cb1863a50b11318a26c6e9c6e186e27a15442d071422ac7491713744c988cb25220a869430d52fc2ccc91ba1962dc4d8d7464414e30e918645c649071ba2fc868cb11911129c8b92544c13e4186295632c748dd186858828dd38c371e42e4db)
(k 8 24 0x2acd71362b4538d12aa1ae5087d232232988828de26e48d131052e42e4448ad2c24a4888ab2946486497e2224147190721a32c8c8db10727630d0b12344c5f84a9922a8dd386034368191231d230c859130b349442ca1a6e1ba44ce312532c48c8997e10e42d070bf26e4446ea1a21648c889371a244c32cc91c64146b8919132fc2fd070b72168689193750c414a09372842dc5585fa1a38c8393619e38cdd07c156748bf192414584e30bf41c4750d1411922fca12621d26e8829232162cca48a11962ac7493110d374718598ad98644c649071ae284658ab1d24c46e8e307c9112320a35c648dd1564c42852510724a5f8cb0c31434150d1051ba718322822828e90520e534a193d11d524948889d218642d0d26214e45c689ba2a88992313e50c98a6ee186a8e324a44485885a0e32c749291232fc4dd0d0e33747910b25632d1913536c67))))))))
(br 168
(br 81
(br 109
(k 3 4 0x8c93b0a517291905)
(br 30
(k 6 18 0xbf48c50a4a15a8591715632c6a8e91314dc718d715515a2464dcc520e3247190b1d28885f8d52228689185fa264c4658d74644ec528c923a2fc345231c62cc5590710e42c8c8bd41448c719050de3a4dd)
(br 42
(k 7 23 0x41cb32823445c8c30b3324948cb11738c6b8ad2aa24a9b8bd11a2fc74823e9b98a282928a0a0e234528469ae29c30ce921638d110bf4342fc648e9196344475311724346ba3227632c3d8b31c61924a8a114348c9490721623a8ca0a11650c4754129e3a4dd)
(br 36
(br 195
(k 8 19 0x22623e74891a0e45c5f8c90c32aa35c74a222aa4750d0cb23a4c46ba3223e27a7190b16648d050e93744ec444d71724644151d29a2ccaa88e9c64c4294c911926c2626197e1724ec888c31563a523091a4a5942048d26a5b42fd5527a2848c8508a532486a2614e3a4dd06421c8b91111330c4acd7216344658e30cf3a444ca10a12228684d8b926235d190d723a41ca690b1c6284599234142fc749ba1b86285b97233c4f4d116630c64892996434718688d5192504bf1ae18632c6b8e323a828538e937563)
(k 8 28 0xc52fc568a121a2542894125e2226b8888e92ac4750b22e21a2c45e8a141444d1912311d2848291917a4385e850a3a2cc6888713242c8289b1ae3e8868ab2e4494474a12224645c8b11564188e8c51c66488291d1c6324568d11d24444d88d29420a5b91329e3a4dd05e97e2245691717242c688831aa294958ab0bf33c838b316e35c658e31233a43a4a10b719e86852864a2632c4490d26235d19068a4638c33ccb0d6284859071562f459a0a25e53c749ba0f8444c316e33c9e93125641c30c88a4a504598d522e42c688cb1c63a423a839412842fcd70b30bf4dd0d0b31562fc988cb19235d190d714a50c41d0b17e48c59a0a1562dca78e9375c3))
(br 21
(br 210
(k 8 26 0x5f986226524b895b25e6290714a4ac3e8d50ad42c23d170bf35c2accb1a238c1f4e91132842fc88a1a14a2ac5f8a119232c6ba3219642c9195920e38d0512923a4c4828e937423c8b92911a444629371aa25e558cb19238c48c949d22266b8859132842fc88a1a29e324558bf13632c988d746430c8592323238d0512f15644c988e93741904d97e314418c9276354858b922e3446588d1c6156748899ae216324569420c34450d0bf17a2e44d8a526232c6ba322321a2858e341450c898e937581098ab62465589b2a650c3a53b21a35c3b8b30a532c46486a5619e50c749111ae32c8ba261927185c91d22630c7489f1928585b8e937563)
(br 15
(k 8 24 0x4945c88f08e8c3444bf22e3446a8ab1233a4658e31ae21650867a1a19616e42d1d26235d1913b18635c2cd4329e2ad0506a91d2fc978c516635c9d9171a24ac948cb11a3a444ca1137222868648bf1962e4988d746430c6ba0a20a71b0212f4748693120a1bcdd1131d216e8e8c32a64ec8290d1ae50c4eccb1170cb44c64a5620a7188c91d18650c568e92268589794f1d26eac62523248c8bf081444828749561566b8749aa2164650d0a50c34348c8b92624953711738c29c7194f2626e85f511125284559351aa15685865a2e14264931111246aa84dcbf4342fc648a517226c6ba3218635d0510538c2ac749bac08898e929a4448293b23a3743549d8ab2dc2c4d70bf11a26c6a8c91ba3a52b09b1ba2dc58a1a22e23e829111d24344f98615645ce36dc19)
(k 7 22 0x44c48cc323a192838a714a2cc5c8d522e34448c679d21063245b8b94644748ca6219e6b8cb111434464868c91aa5084d4bf14a41c538b311d35c4eccb41426ce30ab23a4145291105596e8c88c9d23250b0e320a42c8691329e3a4dd)))
(k 7 33 0x186558d70ad20c2ad1d1134dc4750726223464848cbd1565cc538d11ae4c4b296d15a24c4f9492a6534be88d16e324a094f2aa4dca193b1aa5f848d3711e123314bf19e324838d715a2947190b1d28884a488a6e8682f5130b741c2dcb313e3245288ba621926590d1ae8c88f86323a2344ed0d10623ca78a71422ac8c8b313b32c859071c68288e85ad1d21a4c8a72823a4dd))))))
(br 69
(br 109
(k 3 3 0x10748c4d51f)
(br 195
(br 42
(k 6 13 0x5091913b4146793116e4743a42ccd719e414ab0b71ae2ac74986196648444ab11a4c44d9c61374ec9a9052fc3a4dd)
(k 8 21 0x5591f11f35c928b92464644653113138c464c90c31ae4a4868e317e898898d720e42c71a3a1d26e8464a12822fc8284c50d30c6486ba3a2163a4ab074a764c52310720a7182acc71ae29ca795514223c41cbf232325130e9374190b719e2326b8cb20a2268e88298620a718658e314233c9493b216234c911125632cbf0b73744948292323223298862a3a246898829c624638c588a119e42c9d8d532430c958cb2fc3a4dd6044f0cb2762fc56489bb62dc538828e929420a8f92f2564456d1051c66489a93621a508a19112166b848ddb4c4434b9050a1635c5e8cf2224c52506bbb63548389911e444978a710738d1d0c923a4c4828d70bf196444828d776d191130c338c92929166504678bf20a3545b9563746d13117e284678c31114ec294c90bf1968288885fa0a6b89790b47449489917192414ab067a4a4ec6a9111d24152311120a4c4e30e937437))
(br 210
(br 42
(k 6 23 0x44c688c50c3444568b90fa16e5e86ba5e23a8b867a62354648cb0ab0de7188ea522464688e9422527485fa1a20e3a4688cb172434988559ae8c85293716642c8c92320e56471a0a2563a4dd)
(br 27
(k 6 27 0x14f2262925f8c52a650c2fd1122e216958ad1ae216a68cf14d324475310ab4bc1bd0711323422688a76354464cb1292327489d91328e45c85a1a21a464a111f16642c8c9232b241d050c922e15a559c62163a4dd)
(br 39
(k 6 22 0x8c90b0e22c46a93119e3a4838d129e4348293b16e26c474a10529662b4cb125246414588b71a23a4869862325c861855a462dc6a907196414958b92fc3a4dd)
(br 21
(k 7 25 0x444a09251663549590b22e2e4294e925233c688cb11d0c3444bf11d41c44c5e96d25e5049eaaa17e6b8898b917e26c888c919625e6ba3222638c688c34c430c8ea1a10b494868c90c94747489b1aa5089b91923e48cac9071c6828749ba22638c679291233a45293b1962268c88c9ae123494bf0b717e4d88597224a38d310bf23a8385f9114342fc8c8c90fa2946a94221630c42d3b19638d050e937581)
(k 8 20 0x8391322e31446a4619e508d520a186868dd0dd3a44146e9c620a658898cb1ba648508dd222494d7092a2630c2ad051963145697e16e25e558559ae2fc64931196415191432262acac8679ae4ec6189d9131869184ed1d18645d050d54c430c8999226e414e30cb22223e829230ab3a448d1914241c435310a6a2e5c86190b44c30c8999223a444e36043a4dd10b0bf44c918e31922dc9892910b3446a8cb0bf41c474a10a13a430c9ba1a21644c748cb25e41c9885e9ae8c88688f9ae30c718954143a4dd06467)))))
(k 8 30 0x17e23a508cf1aa4a4658e90bf2268692f0a54141a291891a0a32c978e930c444c914920a7185f8cb20a2cc648a60c930c5c8ad1424a85f9051924bc47c648bf2dc6589f4642848e90d232988918c724a2266189f17e18688931276534678e320a5586290512a16e648d525233c538a11a232c7489ba1a2e4234988a11928c874913276414ab21c23e8291d22244c30cbf262434838e335c4ac749ba0ab38c8993d0a2224528b115a524989291722cc47426d11494958cf16e3446a85fa0e32c44c88a1624644ce910b226508445374343445985f1125b48885598e26c4f8c917e172838cb10b35c8688ba628c89b90d12a2844990716642c9191122e464538ab1c6828958e937401))))
(br 189
(br 51
(br 109
(k 2 2 0xa08ab)
(br 30
(k 6 13 0xcb14248c7493717e17e868c90c946423e6ba0a2761a22fd231563a4649860d74144689f11e718898e920a38cdd)
(k 8 20 0x8e91326255446907142166648b59ba2266b86ba6e4342acbf0d74142fc44d2322231435cab1923a4c31232aa414478dd38c35c4a50b24a45c898c932c42c829231724348993146444c7485b9ba4345091910741441cc926e1ae44cbf0a745c4a48293717e41c898c932c45c9d85fa462ac748c930c23aa789f25645c478dd38c1f11d1424348c8748d72ac2ac8c99223a5048c83797a1968b88e96e17e86865a6e0cf474c976c2dc749ba11d2cc658ab41444c465232564bc9a89914f26a949310cf4742ac8e931172928a18b92763756b0cf21a4148e8e945d81125136142a08bf0e92ac31c74a2e2266493710b2dc6e88ca1a1668289d8c926e2fc829960c84acd72622e483891a2618e648b70ab2fc869371131d26e859a0a1354145f93732c550dd1ae3a435d1921a4dc2ccbf0869668291713b1924dc5f9051ae6583e276324899231d261864864a6e4148e8dd38dc3)))
(k 8 23 0xe34144451326246438d1d0ab13e50c8994f11e284d7119276474828829ae49448cc311123a4948c8e95059f19f2e441438cc32da1569b87d0b323e38cd712320c3449b10d2842ad3111e55448d1310b1424151910553c5c8aa1362766a97e20e2fc719921362948e8ab27623a468918d223a8b95529e504828828ab30c4649b92b2264c4a18e335c474618db1c644c44c838c31c636c748ab48c4648291f26250c719aec08285812e42ac8297e17e38cc90ac44c559ba0086d))
(br 27
(k 7 23 0x62a4a5e8e926e50444cb91061725b88ea0e35444c74a2229a6e88c9ae1628693b0569063a4918dd42c44c504b327642cc90d741420a9d89b2be48c6794123a5246a9251114345c93122e42c749861ae33c959291724944651310542c4654109da0aa6882a0e1aa988c932c26a8294f22e29c6e89b38c48cdb)
(br 225
(k 1 0 0x0)
(br 15
(k 1 0 0x0)
(br 195
(k 1 0 0x0)
(br 30
(k 7 23 0x494899232563548f8b719623a7193114e344748888c94a4868434c30c338c438a51568285f8ab11e354748cb2521f45c8c921a186829311c625e4948f9132624ac5f9ae2a8558618aa3248283e9c68b86486ba0a2f45c8b746438c558e93742b02b36d93)
(br 237
(k 7 22 0x1351134946b861a0a17a5c8568d717a2dd1926211944c5990b47430ce3061a462dc8c8b309b38c53d371195044dcb911941432c74a7611e32c898e32566b882867a3a494a10d515630c4088f1725f89e20a42c47d231925f471a9a23e4949593723a44c988b91364650d1412165aca79ba1726d85615593)
(br 21
(k 8 28 0x2ac6785997e374869050ab48c42cb709ea2648c8690530c30d170d50d7414558cf23e3245f996246414958dd38c2ac495191922dc5f89b0fa29c408d50cb4a43a5231a22e419265a2e26e86854cd74143253112528248c6490530c30c478d738c156a79bad2855868a262cc7490d0d7414988749052466186b89b23e658b91232265f85f9921366e8649c611130c444bf1aa42c2ccc92aa4c4948cb1c61727488594243421c658a51723444d8d7464464839231c68284d9bad298e24642c8996b25e4ec4954913b61447d531134d4414d10ab24c4ece91961862ace3089a3a958658d14a44ec6490545c495310e92e42fc50c6ba0a8681bd1329e414988bf19232c86a3214e6e8aa2d62e4db2c6c9981)
(k 7 19 0x41889956234658af9ae5049d86ba0a18a8e8b91132fc26c559052cc7188284a956618a09191c6648898ab2765046b90510718a8e8e308d0d72acc31192e4414bf1411c6464c910510d44c50859a3a4c47182cc71a0a6189b9722266485588ea265f8dad28368a73746d80d)))))))))))
(br 81
(br 109
(k 2 2 0x88905)
(br 186
(br 36
(k 8 30 0x44c9d91d282294958cb28616e6291911142c718e90e3234568919322324484197224620c678d71724748c8e21d248d1708d1432fd071412c4464529920bf444d111924a5089b9194342842acd7276474868e3414222cb91d252704d990b19662448cab2824d4a195f22e324718e90e92842fd0d0c923a4c4928d74642ac6194d20e48c71a0a0f89294d2522dca18cf1ae54c6592b25e4f49a9172164744ac92956524a08c91c6246748889a22265089ba1a19216e8e8b924a35d190a512b2ac918c31c682b8629e414dd)
(br 21
(k 8 22 0x1d22fc3153b19e2b457d070bf414688b319650c50cd71c6222594ac92529e55457d47312524465292868988c91d262344928d51865c889a1a1414148e8cf1863a420d1916e2cc64a1622648c8591719217e48c748c91c68885fa1a1662fc658d74644749d92b24638d0507c4ec9e93120a6e8749072c2286a08a11923445f89891d2fa5b48b9531a24d471a2226e868898a51724c45696d1ae8c86b91d2224d4718c327682891868a263a4628cb0cb0fa8c8b70c9226859051c61a231444d1d1d2414c31131c650c8c9ae2463a49293d18a464b960447c445131d24f49584ed5f26e8e90d1964a4444b713b4d4a185594142c8b8659920ab4c4898bf1ae8c8ac8d727630d051c61b87493b2262326590508fa465348e90514a3a4c311343450c899ae38c0de5293122617e838b32e41911d375a5)
(k 8 34 0x155444b294d2924f4c49530b94744493520a4ac30d1714a33c838a09ba3a4324b321a23a30c748dd42c45c869962564a498a8629e2cc898cb13d4c45690d1ae8c8829c615b4dcaf8494c548c868cb2562565b8832822268b935286282858659921d26e85c85ca3a35c618dd41448c598cb17e2ac928a713e35d1910538dc31412b25c49494925e5949e9352a653444d1d14a56c678d12562cc41891a0e226858cb12345c32cc928638c7488992528444d0d13123a44c5f8d74644ac35ccb24630c71a0a2626eb4a24624644cbf20e284958e91964a42fd0d09b4d4a18a0a163242ac5f8cb1ae8c8558c329a41c91a0a192718475413741f)))
(br 192
(br 30
(k 7 21 0xab1372468e8c516e2f44688ea2e534474c92da1074746797e22e9a8a1a7a5544ec30d231aa264438a516218a5b8899562266b8ad28242c4ecc91d238d1111343442c5b9232863442fd1319232c988d746420eac93b1ae30c71a0a099474dd)
(k 8 42 0x30c44cd125e4ac5c91716642c438c512341c2e4ab1d22825085599619e868558cb17e8c8658ab2942ccc90b9186475051c620a2fc8c9ae1132fc4f91f2a65249a92933a56c554d51322f45886796e21c4ecc925e2948393d15a276226919292a64bc478cf474538b317245c85831cc525e20c5b8cf14a5585f9961566b8aca5638c48ce910b1134945c93d1d24d4a1095a6e868558e917e23a5e89b14a344988b919635d190ab29e4ec6b91118638d050ac3a4868e320a6e88f9130fa344528ad08897e2268ea4623a598b9106216558559ae0ab2fd291d219223a8394243453cdd11732c42c919071ba8288391111332c5b8b90cb45c86891a0a35d1913738c370ab1d21d28e8c516e2348b8629922465f883a7a16eaa94326a22623a5f92317a234538619a23a435ce34444dd0d0e918a2e4b592f10627c558c90c92fc928cb26a4c4688d746448c9593b1ae30c71a0a11d22c568e937455))
(br 198
(br 60
(br 110
(k 2 2 0x45899)
(br 42
(k 6 16 0x18638c7490514a3444949195a2525c841487284444858fa20a6b8474a114a4d81f4bd17232c21cab1ae8c892864a225f829c8b95a3445891a20a3550d)
(br 27
(k 6 27 0xd11322543d92b162314928b719e32c5685fa0e45c32d191d228486867a1619644cab1072e42e48689b22659861a0a38c414a189b1c6464d70e3186648658e31363a4a5)
(k 8 20 0x2fc86a3a4449d91722632c4747492530c3a4ab20a38c4145f91935c2ac2e87517a2c4408d517e5c86284f97e2cc2fd2511f2dc659171374342fc5ba32186828e310517e464d76f44645b8e921a44c48cc30c32ac828e30ab1363148c9ae20e4c45f972cf84a99220a2345b89b29407d3446ba22284838e919646448d0516e17e33c6ba5620a3a4a521a19e434b30d738c2dc474cf19644c648c342c48c2fcc325645c528b90c33a4868444bf2da45c688cb21a2c46491944c2465b8cf19230d0b0d738dbd0ac344355131722cc2e4e9196494558e30cb11f2fcc30b941426c6291935c30cc90b1102528474c30bf4eca78d71314ac42d490cb564948638c33a433d0d0d72cc3a48894a38c4a4b885123e204508b1089444688858de4351376c4c49286195624a4d8d710728448d170cf434475050892622ac5f97217e48c898cb26235c4da3218a6485c86316e26ca567c49))))
(br 210
(k 8 23 0x2223a45288e99e26c474b709b2fc26d3b0c932c8288f888a2617e928cb14e414528e930c44d0d1c6222256828e321a26c8c9ae17e2242f8b314a204b91130b748c748a119238c494bf0c31a242c4788716e246a68a714a41c568cf1ae3a471a222228685985fa2632c988870fa2846ba320d142c9191129a38c468c341437091a3a494858679d218a5b9291a22944750d20a50c3153b10732c6b8558d71d2618829c62862329b93b14a4f4988e31aa196948478b12cc86a2620e4c42950b1665c8aa11316632cbf2161869190d2324bc33c9192f2322945e88d1c630c451232ac4dc918cf29e2845390d232298348509aa2f4528fa23a4c8918bf232838234b745c2465b8c31bc2dc919190ab4c4bb8bf19650cac93b13b35d4111f1962545090719e264528b31c66488f91d19e35c718c34141f1231c642cdd)
(br 110
(k 3 6 0x53d1d26242ca0905)
(br 15
(k 6 18 0xb708348c748d7226226558c91c61925f89285fa4617e8989a95523e6890714a23c344cf25e2b45385f9ae3a471a2219e8686488696e32c448d746429c528d71c630d05)
(br 42
(k 6 20 0x4444dc1f4bf1aa918d719638c5593512345c2dd290c543442c5ea3214219e8e8e321c26a9293d2b25248b8cb1d24a4aa90b30c32ca50c311d3145e9921ae4ec8e8e321a2f5050c32463a4508c91c6468509191562fcb9)
(k 8 38 0x53447d1d1622dc928ad1122945c97d1ae55441898a321868b8cf13b414958e90cf41c44ca119213516e4ecbf25e29448cab1722246790722e186828a123220a9585f9923a5bd0c91d259844cbf1ae23c4089913e4945589514e2c45e8ad25e56c4ecb71423541a88919e2268b90514a464958e90c92cc44c6b90511e838898e9166464b906433c8c996226868e31231232cc678c922630d0b14f1ae47c65891a2645c9495516641c2dcc91d22842dce3089a3a2229294d26a35c4f8cf1662468392b1965f888a1a05ea265992312b4c46ba3219e474538d71c644461a0a1b835c8298644c8c9231c62cc5b8888c32324d8509052e427633d110a14748c90517241c868cb1665f8434bf1363142e91922e42c4c8fa1ae48c4acbf19644c559060cb30c7199220a4443e86316e204648d129449))))))
(br 210
(k 7 29 0x6382c51d48c3a4cf2ca5849791714a2865c9311aa5542acc31a24f448d2926a2826589196e3244d4e31ae092a0e30c9d94316e3449a92948c6a97e1864dc2fc6a8b723e30a5e95519e29a68a461a28584a95a4bc18a48cc316e33cab123294538899ae3a445ce34442fc89a1a0bd226524858b323e62c4d94731c48cb72562843a4ab11d2fc44d430a53249793d11332c9a865a624346ba3225e48c53d292b247c4acd727643471a0a29e42cdd)
(br 72
(k 6 19 0x2ac6a8bd26e30c6785599623e5f9070e9234aa846a1a284464c90c3276828889ae0b7314838ab1d23245090d0bf22632c86931464444d70c327635c5090d4141f10d3741c4e3)
(br 27
(k 8 33 0x48c5c8b32863448f8a191323a5f891a1632c2ad1712541c9585b992554718e914216632c5b9311ae8c891891a3e32c9590b1d2468444bf4344ec6b8c326a46471a0a11353cdd12522650c9a9712c25249e93123e194e69912822e4598cb22e2468592b2aa41c648e31d22842dd0d14117232c988d74643449d8d718638d0510b3743d046a224343e885a323a4658a1117226558918892e42fd0705fa3a26cb311720e3a46594a32430c2e51d414718829111c6464d71ba3c85b895a3a33c988dd1561dc49426d1120a53c5597e29c26d130a545c6b864828a0a494cb0bf2861ae8285fa26324858e930c49445cc538c1f)
(br 222
(br 30
(k 6 27 0x23a85886ab24f49a929222354a18ad11a3144153b1d2232508a710d33c474bf0b94c4648ab13132c6b888923135414858c91d26186b9c623a17a8c83d9062c4474c9119192858918bf2ac86a2629e504dd)
(br 36
(k 7 21 0xe930c8e89b0cb294a086a8c32fc828828e32226b85f9051834c4d111923a32c6b8c33225c45f9131aa434829311a25c8918d12c44148c94214a44c5b85b90616e598ab11d33c658e30cb30c464d711311d4446a8cb2fc3145f91a24a5088891943430c6b93b1a238d0500411f30cbf23a222559172aa42c204a11c63a48685b89597e32c6ba3218635c9d8d11c68283e23a294c904ca82584dd)
(k 8 22 0x24623a858e922244c658ab0b7196528c911d414444d70a0955494859051d2618dd12538c324328bf232584a493d12364498898aaa4142fc6786ba0a2b4989a226a5889190710750c649195041ae8292528430c6b8c915632cad92b0d1414748e323444d0d1432ee2563451311a33c9d8c31d24350b0bf282172688a520e2ac41cc91ae32c508e921a1922fc5b9311ae8c85c8d71864448ca0a1ae7183e262132a09ba171464688b12c24d4888889ae1968b89da824942fd311112dc1965c85296e33d0b0d11412aa9290b20a3a4c30d738c4c4dd1e42b)))
(k 8 27 0x48c8997e4c4598b72164ac749070e933c6588ca1a232508979ae32430c9d8d74146e88b9c6262444718889192fc5c8989a214f464838cb186a086aa1a172475050e32266b8868d71c62b455962232494a10bf2ca4d49e92b23e45ca08cb1c63a43448320e2da928838a50cb53c4f8bf26235d190c517e4688caaa28433c5ba1a16247438cd722230d050042ac48cbf20e42c868a10bf1562dd1911d1ae38d0507c314529922826e89203424a9185fa3a26a6492b1ae5548b8ab19638c7489294226e8689d91d2862dc719351128285c86894a53c6589b1ae4c5191413743d)))))))))
(br 69
(br 109
(k 2 3 0x2e4a791f)
(br 210
(k 7 25 0x91a4a4c45093b0fa45c30cab196414529071d21314ad1912b28e4d49192f17e33c6491f1865982f4b90e933c5b94725245c979310b91d25591111a47c314c320a29c6488397e0ab4453b4744ec2c4b34344d4e30166a0a4a24ca98ad135464c89562345093d20a41c414cb2622228f89597e434719ae11a2aa5f898a3a23a62888ada17e4c44695624ab0892a9e216a48859424f42ac2aa8897a4f498a3226e478628cb3242fd0d44c3a4dd)
(br 60
(br 192
(br 39
(k 6 17 0x829191d2494988ad2222c44684750b2dc414c30d11d29188899215a2f4e30b737415a495132562e48c8cb26a5f8598d72263750d)
(k 8 26 0x35c8988997e1728c823d1d2cc2e471262156588889aa10b464b70cf45c6586a9420cf42c61a0a22642c6ba1a20a648899ba38c4ac5b8d110b2e49d8d51363a4494c323e232a19131112fc3a5290ab186a687491927644caa93520a918889134c433d1712520a658898b31ae868899921d26e8468c538c2b0ab0b914a17a6ba1630c9893b19650c7188fa261422f5230ab5344649b1232324686299222635c3e8b714e47c83889a2e4142e5190e9444688950ab2c44d84f51911a5285985589a50862992008829070b33a48c8b70c32e46a88ca521369288c996196648e30ac192898d52325f8859191d25688285f9aa868749ba3088386b8ad444748ab18a2dc86917192156828929c61c66e89b92f141494959612464a4888e91923750b10523a20e6b8c517e32c6889b2628c88891917a2cc8589b4d455))
(br 204
(br 27
(k 6 23 0x1252c2344838d526244435d1919e4a4314928ad2325f8a0a7a1d29a85c8bf1565b867a2e32c508859374344648691f25e4d46baaa1ae32c61a0a196648899ba1ba4d4e3)
(br 222
(k 8 27 0x12f1c45b88120a38c6a8cb27a2247490d12a26426cc50c5344345310a52b4294b110b162414689722321d2888b11321a4a0905234464929311ae5084a9921d26e88c86aa461ae858b719e45c8291f20e29c948899364ac7484151932c4150d0bd23242c478ab2cc32cc90c31ae7189290521a508749ba1586b9192c238c38923322444748d10954c433c9b1621d22268c925216134b91312b446456942226464bf0d54343a4dd18442c5b92320e444569171923a4508cf0c34141dc570ad20e2dd5311323c3a4d51131d29483e8c917e41c5699622635ce30d72262cd0d0e93744f)
(k 7 22 0x2764ac919592622262dc6a93b474719351d21a24c511105554949250b0a7a6485c93d1563a413e8ea3226c2245c94a246898678fa2464192924a20aaa89e8c53240110b18632c5593b5344645b95a232494a1111186464bf1051aa868749ba2c2216a091126238c29d07252222464bf0b92c44dd0d0ab232aa8719111968285f90518a2b4409a221626286925284254c916b37449)))
(k 8 28 0x9f1c632c6a8ab18a30c284990d218c4d8b707d3442ad310d5254284b10b12b42249b91916e5c89191115a32cbf0b319633c6ba1a2322b46291a18a38cc90d71c6444658e92943a4dd0d123e4942cce92224c49d892a263548b90d09b0fa2ccbf10d374374c90b941445c8294d15a41c928c932c4449290b19245c828cb1d26186293538c2b04d0cf18a2829193116e44464a3a50c9a850aaa1254756d11a16235c5295a15a494bf0ab1d22e4bd11326e9e88e8838b32f51911d18635c889231c68282ccb74343a4dd154464919171a21025c855986354748cf16241c35ca11961ae30c659112468285093538c1968999216e6e833cb319630c9a97e1ae2cc889131ba8689e0d747441d052222b4748598b746441c5697e22658861a6219e8b889942232494cb0d721647489a1a3242dcdd13538c37)))
(br 0
(br 186
(k 7 29 0x2324444d8a718a2b4a494d27a4a498898a26354a189b9d25548f9070599562c46a8b719e4d4444c348c689171961966489a9c619238c29519284186889492524ac9a98916e2b4234d528632c8c97e19e2850d0b911932c29cd714d2ac618e34143a4dd)
(br 192
(k 7 37 0x22233c4c89f2b22f4bb99135c3e8a71362945893d2aa354a191f1a241c7491315918a50885874a3a30d230c315698898a2e2dc648649962224d48b92538c5044c4ab2e43a42ac74a324444687b19e32c9a94d1929482751123a4ac6788f1423246a91914e27c568ab11f4d45b8b91965f86a8b3232868859231961ae618e34143a4dd)
(br 204
(br 27
(k 6 21 0x42cab11a2165b8a708f2cc959171aa3a445ccf19232c294e320e226444648889864d4bf0e924aaa89294223a4650d0b11722ac618e34143a4dd)
(br 222
(k 8 21 0x558dd11948c749112761ba82891a62324898378e923e5349a90724a23c678d732c2cc4d8d72fc4d4e30bf20a2ac628c911a3a4c30b71563144ac8d19232c30d0510541c7184688995620c988e30e26b90d08323a2dc7492521a5c8618c920a3e8a790d2624949a942172286618d720a32c30d352fc1669190d2262849b0e93742b1231052fc4750b1564d44087116e314415551553244448d1d228444c9ba1a08306f2ac82907294648bf13548c4495b464282888b927a2848e90d2329885b8e93744907719e1942ccc920a2e4a088f14e2dc8688299611332d190b726c41444cab186434719ae15a4349291928426c558c32da414568cb26a5f8749ba27855868a0a584c893d0ab504aa88e99217a4d86293120e26c4a96d14a8c85c9051f44948c942222568948cb2262cc569252fc2c50d0e937461)
(k 8 22 0x5991327626e619251d24a4868711922265f8b09ba232494529421424152b0ad21a3a4b10ab256988679132625345990732c50ce30509662ac898b91aa324434b71ba2168291710521a2cc8392519e35c9b8bf32c35ce30c915648cc301c2da6190516e2e4988dd3442828e9050b748c498b31364a49d9310cf494204c31c623a588859ba1627486b91919242c588b91423747110b19e2cd0d17d232644a09251924151107d172204529051ba6889222235c38d0522626c8590715a13e2ac5693d4647488c9a22263a529082a3250867a1a1d26e8918c31962ccbf08349461)))
(k 7 21 0x619132ac4791914e2162cc898891c650c3895535c5b8cf196232749071071aa186888ad15632c5b9352fc1252fd1326a2345b9620ca44c7489511342caa90729e2e46b85ba32688a493126a4f4c89611a24948c94219e4650d05c96e2ac618e34143a4dd))))
(br 192
(k 8 27 0xb31d22e46293120e47c4d9132521ae3445ca3227c35ca70b31a25b850a1a16e414cb08589f464749072262c46a8d10d54c43a5291722dc3a51711932c282559862b28688392b24647d05064414e30e937438c38c1923a50c5e8a51ba6485b8d719e32c474a50cb24c4ed3128626c898c30cb324474598c3192918a69c61d26e88588596633c658a98b31966b88ca864c44651313630c23442d1d24a4d45e90529a9186599226a534e30e9374191844c48c855a5648c648dd14e47c7490712520e6586ba1a15b30d130a11922acb30c538c371191ae2f49d85295644c6194d1252322ad2322e2e435c61a0a256988829194a44d4829c62dc3a4dd0dd22664882882a322b4cb0dd26e868aa16e1ae558c50bd4649b9130a795623a8c96619e5085b9ba18a718978b732433c828c915a30ccb13c0ca8891929e554a694928623c9e8cf15a3549a9052561aa8390d13532cbf)
(k 6 18 0xa791723e4bd191134aca68ada764c467865867a0a3145e92f4dc2628c93611314a47c5c90531c598b748c4143152330c48c989c614a30c598b723a648749ba2261668691922230c828cb1114d4bf))))))
(br 213
(br 201
(k 8 27 0x859131d24dc8b9051ba2dc3a482a56222156898c335c35c928bf262658618dd38c494918899232fc508c91133545690525e4d4ad92b20e22e658688cb4a441c4ad1d276678619d231644ce314f374374b713c42c659131ba8688285c9562f43d83f0ab2824446295b23a26c4087b1262cc4f23e4bc474b71072fc294c924619698a320a51968994d0f626c598cf16e4d4464919411a285888a622468b8c310b15630d051073246e86b8dd25644d0d1c663b4a34a6d9b1)
(br 51
(br 109
(k 1 1 0x123)
(br 216
(k 7 26 0x4dc5f8c924627c9a8cb1d2434508dd10b4142cc658bf464494678c32ce5ac4687b1021982cccf0de1384f8ea23a5b821d1323e1ec4fa2e2821f44189914e47c9791713e48c4d8ee21648c5389f25e4d45b91f2d666d5311304e48c8ba7618a71835d0b19e4c4618752462dc9d8e318c26c6b8cf21648c8ea5667c79)
(br 21
(k 8 26 0x55892a26554948d11963a453c5ba3224a5085591945c1428c99223a2ac61a0a2626e88593b22626c5c8d51d24bc6189f19e4c45f88999247c23426c749562465f89f26a246a98618c6325110b924632462a2e37432c618dd41447474891a2626c6a93519e4ec584d7262246618bf10732429a9b85ba4630c5f8c94446e8658c31ba82b7a26e2cc918b92263744ed4113619e7491720a24644c8b90530c414859372263a4cb0dc4dc4452316e4bc8f92b27a4d453491a1641c4dc898c516e5545693d2845c85ca2e4a447cc90c3414414dd1291d26588e93d17e5045c8d124a27c9887d1368c8aad286190b28644c33d552761866b8e91132223449889b4dc508859ba15630c6ea0acc88b90b1ba44d0d0dd11330ce3)
(k 8 26 0x44c8889d97e17e8c88e9922ac42cd721a37432c618dd41448c899c620e2dc718831563a4888dd262324b096d26a246aa9251255045049b12531435c8993124a26d1918456c958bf2da50cac8c326229e8985fa762266e8e30ab1d238c6191348c1911f1863a48c8a11922fc6b90d1c621638c8f90741438c689ba23247c4792517e658aa25e48c9d91f57c48c7192b21653c378859964bd3769441c3251922226c42d4126e45c5586b93132c4f4e90b143442d0511d3740c244c8f9171ae2ac648a10b94644d85f99623274861a0a16e868869ba00b3238c91))))
(br 216
(k 6 18 0x928e31ae23e8e8b31d219283898a5223e5088897e16653cad93146432c9b04ca16868aa91d1365b4c48a78bf46486a261c66e86e2766d8c7)
(br 109
(k 2 2 0x2e42b)
(br 21
(br 60
(k 7 20 0x13712638c648b313532c4d8c516e4a430ce906b95615691a4a16e6e88992318a374838cb2fc2cc89a1a14132c568b32522f44092317e4448b89f1363445b931465a51111232ac9b8e90b319644c4da322da475310e933c44d0d10d2844f4c913b41447c899c619e2c48c8bd18638c5f9ae1c66e82fd1324613e35d0b14a41c679351963a453c3a51d2224c44da3228457c8ca1a226465170c532448c618ab4146e8478c9142374e369437)
(br 210
(k 8 21 0x9292b07748c98847a2632444c5f1132844d8b727637430c558a538c2cc898ad1963749290735c4150d06488ba9e658b72628c8658e91ba2cc7186e96e28248d251052aa30c6e8e324a6b86ea1a262216658c94645508c91134626d131134ac3b89f2ce414868829965f8538c926e26c8981ad8f0ee2e4b397e3448393510b35c958e912517e6585f89196e32c6b931464494a11ba20e32c959231864ec6ea0a10632c89a1a20a324508dd38c3711314a44424cd725220c3e8919862e48688386b9962ac868cf4142ac5c97e2224d8c912338c4c433c48c872aca08690fa20c5f88893613264868a0a1ae166858b732c44ce30d71a23a4c3065a0a2fc619232625cb7a1562cc748cb0fa142718b912b22641c83136434648919112fc504689051ae26ca792546455113374c7)
(k 8 25 0x898748bd42c6288d16e16e7189b1ba18637489a3a1920e2658e918a23a5b85b9c626e4d8829bade8929111ba6b84451318a57ca197e13642c89a1a17235c898c92628caea1563744c4c320e4148f8e91c623e5b8b3a4a23e658659231c63b85093618635c898dd1a224c8387709c44c828e318c474648e32cc4148ea5620a4446e8e926a9486e92313e57c71a2e2be4146ea1a17248c528d72b64c5190c512544caa91720e3a4648988c91068c8649c624a508898a143432c9d91d1868288594f3743d14124644c958a097e47cc895f2aa1ae83855a2e284648618ab4142dc829c62626e8af9371ba8686888597244c3d8d71368caea1b81664ac91885a26222628c91ba50c658e91051ba8685c9130b33244d931465750a538c01032154c7)))
(k 1 0 0x0))))))
(br 27
(k 1 0 0x0)
(br 186
(k 1 0 0x0)
(br 51
(br 109
(k 1 1 0x123)
(br 189
(br 192
(k 6 16 0x1262ac5e8cf17e226928c916e35c6e90d0b70d72cc748d119e48c898dd42c42c8c8e932c32c24d2b24682842cd722e3445f898a4644c648e930c3244d5231ba414e3)
(br 198
(br 60
(k 8 16 0x494c322238c6b8e90c323a35d050d716e47c658e32343a5290c32fc2fd0d0bf16e6e85f8d74644ec5cd2b2462fc4648689b2cc32d430cb22e494538d744c44448d2520a3a4c313538c1f1130bf156889171924142cd0714932c2fd291d21ae7185fa1a17e2dcdd0d720a2f5190ac2ac8885ca82344918e91c644c38c889921865f85fa1a1a24c4dd0bf1ae8c8598b712b35c98865a762e432d430cb22e494538d744c2e42fd2520a3a4c313538c1f11d11148c30d05142186928889563a435ce31111565f85fa1a17e2dcdd0d720a2f5190adbd)
(k 8 22 0x2226b84fa161a25b8cb22638c478719921968f842d23156598cf14f3a441491a0e186186898cb20e5245997e20a8687187d2d6344dd13123a35d190d72761ae959372462fc4bc6493129e54c6590723e4ac91966196a188691123a4946ba2624a2fc495230c53247490530c2ac9a92538c1f08e9ae444748d12622e4898479961966a8b719e23a6490d0cb1565f83448310b24d051c61132fc918c920a38c7498613638cdd09316620c4d8b719248c2c5131aa1ae678cb1413a48686b97e23a828e30bf24635c828e31d26189490d24a464b90e31a26e8aa24a5045f8a123241435c30d112ac42c8c99627a7485ba1a23a6e8e3245a5))
(br 210
(k 8 20 0x2e45585f9662dc678d71ba434284688a39170fa8c8c924644c6ea160c9464929961a21ae6593b28244491a0a26223a89897a0a1ae558c922e32c74986156374479c60d144c928a719e32c8388e95628471842cab19e6b89d9132fc234e90d70d71665ac6491742c5c931226345190bf434126958ab2a64348392318638d0509b1c66e8321864948b9410b3324558cb1c622238c679ae1565f8b91133a435c6489e97a2e51912b15654c918d118638d0511319e868718d13745510b16633c6b9112822fc8c835d1122e558a09961424ece90d54342ad05061a3a41432cc53244c4dd12538c91)
(br 72
(k 6 18 0xad1725592320a41c598949a22848f8e910b1728c8628e94742fa9188897e4651311322e444829920bf2dd0d11d37448ce3)
(k 8 22 0xd714a41c918b31364446e8e90cb1668684acd74644ad31123216a986b8cb50c32c929191ae8986e9c629a6745e9652da4f49a92f19635c8b91d2be17e558c920a38c7498616e32c6b8b326e38c9288997e1baa789e87d32423c678b71bc414a710b50426a5f8c919e4bc468d71c6414749860bd35c3251313e4c51911124a3a48e865a6e45c648568bd24a345190cb0ad44c6b8bf0fa2e48387b1bc4dca70cb1baa08498ab23241c88a0a17e22244d231924147498620a374e30ac344564c50cb4c46e8ad27a132a48689d258450855a4a226186828dd1665f8598dd26e8688290b2268c89e91723a374a6a823080223232c9d8cf21647442cd710b2621566b9661aea9865a8626e4349291123a2c46ba2611348c649051d26185b9131ba494e307c2ac6e93713e1f44d8d519e324538b717e1a22329290d17e4c4b310b166a085c9191d26585c86b9968285f888956324828e930c414898dd38c3d)))))
(br 204
(k 6 25 0x29a594a493d2b633c9a91f2563a4aa8cb25245c8386ba3228432cc91ba25630d0521a27630cb711319241cb31412324948b9130cf14cb58d10ab30c294c91ba1a291a162264ace3)
(br 216
(k 7 26 0x8e90b1ae30cb389f1ba2325f85fa462dc63c65a76196d188f93154c14a658dd45c4f4cf09b2268688994f19e29c9291726295844d4f28618c3b9470be23c5f89f23e4bc6e85fa462dc4d53b10754c44c919191d23751713d33c26c89a1a26a494539172624dd2b6f44d4e36347909ba3a35ca392f18648c9d883a7a47c5c49b93d2ce8988f919246a18829ba2263753109b2268684d56b38c3444d8d719e4948b9134ac55)
(br 210
(k 8 19 0x31c52885a2626c5b9231a22f448ccf17e1662846591335c44c529921568285f9132463247490530c44ce309b1d238cdd089a3241c748891ba4c430d2521a2ccb912317a354a1863a1633c648bf1ba4345b84a50b2263245b92f21a4d4989661ae3249290d17e6586593b15648c88a0a15642c42d231923a482986186374e36f42b65f85ba4647c958e914241449811e9ba165985f90524a8388f9922923a4989961562545289b1721f4568bd4642e45ba1a186718718d137455)
(k 8 20 0x7492525626c91892a26344a7931172232868749ba196196558cf45c1564991141442c495132463447490530c42c8c87494a11e83892a2653c6885ba622e44650d0e937432c44cab19e8b8464ab222828628d717e3447490530dbd0c338c29c5f89b1661a28c87516e20a4752b276232444d71292325b4a68ad2621f4cb04da4642c8c899142928678b343430ce30641f4559131d229c829171192824dc298d126a4c43e8bf1926586ba4a14a2fc88868a463247490519e6189a9c63c855))))))
(br 225
(k 1 0 0x0)
(br 15
(k 1 0 0x0)
(br 198
(br 21
(br 109
(k 2 2 0x5cc4f)
(br 201
(k 8 27 0x21624a8988f1aa45c8389312f2cc9592916e17e6589894238c48ce91311c66e8858e31d2aa8618ab1c62dc88a0a1663749ba1a16645c6892514e35d190c30d72ac918e310b3144a49b12344c32c719921c65b830d052225f88290b37444c599374342f48e93124a35d196f435c5591314e3a48291714d22e44c6b9352621f45f8c932c42d2512f24645c6590b20a33c749862be4d4e306ba4a41c42cb320a24c6792b26a32c948559d213648c49a324c45b8689ba2622cc89a1a18644c6b8b338c551e442c898b91aa47c508b32925649590727a4d4948c920a24c414cb262186748689ba1965b88b9c620a3750d0cb1ae4ac8ba32d288f8829ae2ac2acc510b41c294cb1d211a71848c5544c216829721c66485c97e23a444619362222fd0d0931924c4688b713635d19113374c7)
(k 7 19 0x8b8ab10b464748e311326e618509724342ac618e3414216599131aa32c8b87d14a3a47188993730c284b921a15630c71a0ac0842d370c548c959832a650c8391f10732c748e312344c4450d0509564145ea322a88399219235c5c9252fc44cdd)))
(k 7 24 0x12542c9494320e3a49890d0bf32c8f8db1c64ac504be95f5cc132558e3186469131111b630c859132eeaa892a2e1c6648618e32aa494a095b2564d4978db1563a4264749251868ea4617a2ac6493116626c5c8d146448c8e8bf17254c838c31c636d0509916e6e80d))
(br 237
(k 7 26 0x216599131aa4a46582f9d238c34485986434444bf0cb1c630c8e9074142cc618ad2863a48689b2e438c5b9922266e842cd71a254c9594320e4f46a94f23e32c8b9131c620e649291112fc7485fa1a17e3251909315630c71a0a3743d1b625648c748c52a62cc8389b13750c6e865a3e2768688c92328626c58953186375130b330666c49859a462ac618d72a627c6e95f42c494919c636c07)
(br 189
(br 109
(k 1 1 0x123)
(br 3
(br 210
(k 8 24 0x1ae2466185596650c838e923e2766588c93620a868e308344c2ac82931282508558b31963a4868e322620c618719071a2828509052323e8c21424148c88f13620a5e9721c6648899ba20a4948897e2a60ac4992b24647c2acb328623a7489b05ea3283882a1a38c20d131370a54748c9051c626ca10cb1252ac889191d2434718c30ab18638d0518438cc90c91ae5f88690523223c4d8bf2e46eb022324148e8c31193a4414e30a12e4465130b73244648297e4346e92215635c8291f2863a47190721a4644348c9421428986a97e24620a6585f11233c6191f2863a48389b21a2322acb310538c465130d52fc610b91c64c48990b136216598899861ae558bf1b4504719921566e83221632c888e914244c648bf0bd156156858c91a28c86185299641c718cf4141426aa1a37455)
(br 222
(br 204
(k 8 27 0x14a4145c8859ae284988a0966554898828bd4dc7188990530c24c658e323a3a48691a53c414bf0e332444cdd0e9166434838830fa26c8f93713e1a2828c31c6186295231421368988f0e915a6788291913623cb911953c5f8c91ba2320f6829231c641c599590fa20caa8a128247c4148c8932e44d91311e1d2434cf11953c5f8c9093374611e43684d882a2247c5991d28641c8c8e921a38c5088ca2620a5f88c8bf53c38cc910b20a30c508e921a4c4b91133743d)
(k 8 20 0x14105623a859531374ec9885598650c4448590722e2ac8fa4620a7188c92344c5249491924a5349e9410954143a45694d2342b44148d5543a446ada2323e8749052f42c50d184444bf1411c6648528d7156156929170fa1bc5f891a2619635c8310538c2fcc91051ae38c7498620a30c4a50b11226c989721e8dd0a19ae4c49491d1363147490d22617a8c84ed0b14e53c949172263547490d1c630c30c718cb12a828aa14135c9b92328644c418e313630c2ac618e34146110523247c4789b2e45f85f99237479))
(k 8 21 0x4691d20e4f4418e92322e430c7188d4148994f08d2844147d1192b4414bf0b31c664882a1a3744ac858858b335ca789ba764c42acc328622242c8391715647d2310538c46491a2622e1568c9051861d22ac6191748c8f8509c644c4dc8ca9e23c611112fc44c71992156414918e921a17a8c8bf12344c35c89919162418829c61c644cc91051ae38c749860c342c629191364c4b90f46e8718509ae4747494320e262628559364a4869130bd4642ac658a729e4a48b9131aa3a4868e318618638c65895414550889ae44c6a8e921a38c4d8c30cb18638d051845f87199221a4148c89b17e5c8dd1e581)))
(k 8 17 0x659ae26c5988313744c7184d86b956618509051f4414bf0b31c6648899ba24a44485898a6e2848691917e1862ac71a0a1c6648899ba1e8ac91d24a504a192f2624346e97210b2ac918b30ab3a47188991130c8685591918647483a0a1ae5f84d8d11ae2848391321a4645f8558c31c68287a2164148b8892864c46189b2e40d6718b732444cdd604d888588c96644c6a892996156748b91c61362ac6b9864342944dd4d1062345091f0f638c6a8cf20e8288399222626cbf113375a5)))
(br 109
(k 2 2 0x9d94f)
(br 216
(k 8 28 0x1232be5548c8cb1112f4948b313e2645292f15a41c588d50cb3a42ad3714232432c61a0a2325b86b99e21646489a1a2166e8c59c629e45c929352524c47191326e3252b0c31ae38c468ad1aa2e45b9351a24a4658919d217a2cd1911316632c6197e1ae2fc658e329e838858ab27630c71a0a1561568988ea324149194d1c620a6592b11326c2c4ad0ad1d29d871a62232234bd0d520a2f47d1191422f4b90e33242cc8997e6386b8899aa868a78e9375a5)
(br 210
(k 8 22 0x6ed1314d314838a126a45c648dd21a41432d1916e2cc7189daa624a28265ab618638c91a8631635c8994328e2b297892ada4d49d9772a645d0b1611a235c8e93122e48c92a5622e33c33cd7186414a98b9a86186918b71c628648d310859ae4c4b911720e50d4f13728248d3b11319b48c6597e1c6344dd10521a294949191924752b1542ac858b31063a43e8b91421d26790d0bd2fc6588e91135444c9188345c3a48998613b42c558c341441cc911337430c44d1920a56c918e90c320a5c85597e1564d8cf11919e598499231362fc588cf41c2cd0d0b732426cdd0642ac42d1312f2846a91726a4a4828930bd4643448d1131727488591932c2cc8997e19e8685f9923745512338cc7)
(k 8 27 0x4ec4dc749792fe5ccb38b917e9195514256c658c920a4644152b11743448cdd11d41c48c63a8621a598a49611964ecad92b2624f426cd5083554588629921aa5090d1ba898559231964ac529c611d276559072a635c619432e61a23a48d2aa48c5f51311924a508509922826ea1621635c8992b29e45c539291d241420a9593726a4a45f8c92626582fcbd49448c688af97e324828cf1d26189893524a44ce31e4444918e91ba41c869431662863148c8d11623246ea2610524c558b328630c919130a53246ea1638c3d))))))))))))))))))))),
(br 81
(k 1 0 0x0)
(br 201
(br 177
(k 8 34 0x2ac2845ca8218a418a71a24948b94f21a464469311862322e44f8e30b13450511d30a2249186f13b2ac528d723236c988c30b913e1866b8e31a2828262fc524c91ce375211e4e49a50da2f25046895920e5549e94724a53cc584bcc350c8b96b16656ca98829174ac899231c636c15a689253324ac598ab1b62fc6e8e34d42766594311f30c5592b1ba1726d96e19239c6da3218235c8b8dd1b64c4598e71c66289792b2b25346593527648c6e91d18685a1e2bcc716a6f48d82b)
(br 9
(br 21
(k 1 0 0x0)
(br 99
(br 60
(br 171
(k 8 25 0x4d885a2624c948b921a4c4528859ae30c648bf19620e4ed051ba17a33d190b586f4848b8829a229c928b11ae4c52b1250d730c35d4109341c568d511e32c5b891913464464828d74ac42c5b91920a33d490b91ba2ad290b93a42e48991719686b7a1967188292336c35cac91d23e41c474c50fa4345c94f2862822828e92326a434a10c316e2b48891d11a49455ada156aa8928ab26c485130d52fc295190db14a474748b30d72ac568b918a1c4a1891a322328989b12b276474748ad16616632cab1721c46294323226c4651369428255aaa19e2ad4f13523a49486919284354bf6f42ac618db4c4524c91ba308e7)
(k 8 23 0x2643752b196444918e907d4644445b8e713e2c4d10d1222618a70a51ba474918c345c42c8c94d19e57c91a52196868e30c336c35c598cb2463a4628b7216324738738cf4644645c90b1ae9588c8d723a8286794f24a29d0d0b317229c688d70de49507262374718568d51326da422a84d8ab21632c3787d28221632c930712cc58873a6219e2c45b8e734432d170c920a539530e948c3548898638c30cdb6640ab1662228e92318636c3e93d24a196718558cf256324738a71868986d8b108a1f4618e21962fc439aa1b62fc918ab534748748c52f46ea42724de8aa66461))
(k 8 23 0x44c8594124629441cd71863a42ac61a0a3246e85589b1ae11a8c90514a2e4618d29a20fa5049194220a444bf192375bd0931362cd0d06594221655898a261ec828859262cc618c91132fc6e86e8c348caf06b38c1864189b36c7386588316650c978530b320a4652b12542c8b895aa61bc32c9d8dd24c24d2311316e354c30ab2b64eca192f11920a3252b0cb42c2ad6b22e256a986f0cb276374930e948c44c6a8b730da51c61866d84985fa4650c58488a162829584da26186988c508317e39c6e8e228259835cc322e5883552514e508678b11ce30cd10cb22626c9592505b99626c71143276618658c311c2dc918c31ba3183788319239d1914d1aa32c888619ae85b4a38c30cdb6f50f13c9093f))
(br 39
(br 115
(k 1 0 0x0)
(br 87
(k 8 25 0xcf1ae2fc6e90528245c499230991aa3a48298628219e828e921a658558cb1ba23cb70a724a718af885a6e5044c85314e344648dd20a45c499230991aa3a4829862823248389da0a2fccb12b24623cb70a724a71b4a0b335c558bf1ba4145391712648c3445f9051aa3a4c3129172294b69311d2464cb0ab1963744796e14e494e35a42f44dccf14a2c42d4b71aa2562984f8d618c6e9171922fc494ab0ab20ca990512616e918558c51d229c5998611116e4ed6d11143482892a524d44ed4d0c94c44dcad0c32fccb10522632c958dd14e71aa20d62ac479b623a3a46e8419ae2e435cab26253c494bf0a53442acb710b54c5389311348c3a5170ab0932fc5992f14e47cc309911120ab68a716e354224c90fa192528ad1724645f84a98621a5089da624dccb0a7186494e312336d2d)
(br 42
(br 109
(k 3 7 0x2e49d931246464628cf)
(br 60
(k 8 28 0x618d71964a4aa89b222474494ab2463a4718678c32fc648689ba0a15250d1111ae42c2c4b326a294918dd1c630c8e88e9d22c242c50a4a14235c618bf24668a5a1a21d232d0b21a28471874a6a2fca787489b14a5b830cbf564648689ba1d2918838d721624a618dd14932c294e924638d0f08296e434858dd1ae5c86589b18648c6e8b71263a53b5a42e4598b70b317c9b8690fa21c35ca79372845295f09b20c47cc30cf4d4648e90d72fc918e31ba21a35c748bd1ba45c718c34752109b23a45c5ca621662ac8e8830de38c528bf14e35c294c32462f45c8dd0a7325130cb17e344918b720e42c678e30bf474142658bf1722f4d7262374630ab1c63547487498624c8691a1a232c5c8a12622fd190ab16e324538d71861a4264bd2324345c851262344c5)
(k 7 21 0x5b8629863a4869071662844a5130b3226689310d72922846891126265a1e38ce48418b32263a48690514e2e4499232622fc314868aa9ae2cc528b91d2618b68c92564649293513d2945c9372626584747d18671aa21961968894d20e1945c8711d220e5b8898e91a29485b91e1354f4918e92b2474469aa1aa2e46b95a2f430c4c89b14227c5688f2560f66a88596e196ad84699e224838a7172868dd0d51929886191d38d21)))
(br 168
(k 1 0 0x0)
(br 180
(k 7 27 0xa73141c4bf1c62b4828b911e2dc8c8e91ba20a4644493132c4148c96619e4bc5c8dd18627d0b11310b4948c8d126223c719ae2464745b9191a24bc9891141c2c4888a115a4c4449231a2374678e345c47c3d9250d656c838a51722226588e9ae24c5989b0d72b285859a322169d8b71ba1962cce90d51ae958a18b726a37485a0a38d0f0b72222849892b11e27c64a1a0a12dc539b64e92d)
(br 159
(k 7 25 0x11d1ba5b8e92222269a9310a131432d430e91c635d410e317a315250cf46433c918dd42c4741f5112da2dc719052166185f91124a4146b92326230cd103211e354588bd14e2e49492f1ae344598cf1d22dc9591d20a16632c6b8c543444c65a0e2be276a091d20a48d0b1ba26235d190c3286234e32d41e48c95f24645cdb)
(br 204
(k 8 27 0x11323e4f444c88a6a41c7492b10f25a928afb224bc445892aa5246b88b8d74641042cc58953246224438dd19224c61a163149a84e9d21ba5b9051c61366d88d56435c42cc329e45c2dd2b2a648c449792e238c388e92320f28884e8ad1d22246b9234ec6905b8bf1aa4d8dd18648c598e30a70f22cd130d131438c8d0c336c44d191f449422245d0f30c71923256186868b308f36c8ca62117246618d71ba41c858d125244c8886e9d219e2cd1929a528828b721a1a230c898b11749294d15a2b26a8711363a43548bac225e6d93118a5c8898b923241c8793b1d23745e4cf1ae26259861aa65044dc88941112374628e942c5052b1c68e91b)
(br 210
(br 12
(k 8 25 0xa1892a164c4538b911e4a44852b10b22e314888a126e898d110b2cc43ce92461aa5f842cd74745b8dd10b19e3145ba0e292828418b31364a4629114342e426cd7262475190712b223432c9b2da1f46286aa3a2945c8a19ae2625984dcd7286314898b942c136679312522e4648a51569586791141c474b714927a828dd0ad0b953c9891d22632491a3219e1c45387d1a2748a1913236464858b315a2c488a1a4e846c6322623caa8a51ae48435c6b196718878a11566d92d)
(k 8 26 0x3c90f25a46c8c9252224dc5249d89b1b620826c469ae374569111c636c194c30dd314104b71d2ac8b894113635c688b121a2823452923218619e4d91b4446905a9862dc5f8dd226594504a10714b4469491d2324869291a20b3265050ad4647d04d93a56c958ab14e4bc9491714223c568871ba186658e312d1112fc839231ba16a71853a361c6588c61a230cd716615a6d88888899236cc52329886d89196e42c838d71c637430ce90b34644b48c8b544ca510b1d235c6e90721a16e8c88ca26232988a19b6314b909d17a314b88b113e48c5c8872163a45296b2822825b84d9ae16a5992d0869ae4a4888c51d248c6e93216e8b8989853225e46b9591722dc9493d2823a4c312538d1d))
(k 8 23 0x2825c8a789da2e888530821c42f52518a2cc1f4928e32845885584d96e2f45282b9662c426cdd0ea24c919321c6988899232fc08a898d729c4ec989b60bf50cb687b2a61c49191711a1bc5892f18a2dc719351d2618678bf11e2cc6b92326230cd10320cb4ec4d4c319e4bc918d70c31d232c4fa162168b898a3218632cc50c32dc4d48c89b18a9b820ccb166a786590b10229c478b72624ec30c9f246a18618cb12a2844789929a27c978b7246374630c328642c918ab17ea98989071ba464930d717e48c9e91d11a314648cf16e3752b0c3286234e31b65a91b)))))))))
(k 1 0 0x0))))
(br 168
(k 1 0 0x0)
(br 144
(br 12
(k 1 0 0x0)
(br 21
(k 7 26 0x1c44348ea222642e93d156494748b093d35c4947491d534294d52622b45e8db1c637415626d1325635c6294312641424c6e8ab42c48c8fa2e2262944da9e22635c4d99638c6d8868d11d2504918e31ce3245898627a2b51931c31c30ca712a2645e8e323a374749021422344f89b12a35c6e8ad1f430c5b85f13e374598db15617a4d8c52e46715436879)
(br 99
(k 1 0 0x0)
(br 90
(k 8 28 0x22650ca789323a23a35d2b0c35649d874a9a2264d861a462dc6e9311ce17230c6b90723a23a62874a6a4c46e8e710d1a282891a2e12922e658ad23a33c6b8b31ba39d1311314a30c6e89f42c4f486a322a83e9c636c2ccad8ad2fa434678bd23a14a4686198a2168388fa761963454d10748c5b8dd26239c30ce309b1864f4a092f20e48c749310cf2ac5b8e723a35c6e8e309b2cc9288e8a518637471a6a2223747398a24a41c74a1626235d191546d8538cb1c64949a90b45d1b18467)
(br 141
(br 42
(k 7 31 0x6586b9862e4928d11d224c869070b142c44c97966186ac882a9e1d24351d0a523a1c4419131aa509231924c46e86192514e2ccbf0e909b1865f91a14a2ac8390b29a4d4ac91319e4f48e92321a3245e85d1aa234988dd18c30ce30cb19e344469352462fc89a3239c24c3e88e9662ac439231c63746196e24a3444c8a7314790c31326d8618e719e54c5b9231ba3a4858e345c4f)
(k 8 26 0x2da3a4c320e39c718db041a6e5949594d27a5e4b38a725248ca39360bf1ce444959415b46e96b2ce584a3b2a2a6445a31a32821c4919792ce4f49db2e0c319e6b8a111a51c48d3b1c636c898e750c9288f8d526248ca091d1260f2748b324a374738e320a9a81e4d70d741c9d9231ba3a50b0e353c2cc9894f22639c6da320b341c6883328636c3d8ab1962649d8c31ce4646e8618de1ba918e32dc56c65953246474718b91ba3a485a2e0c32cc324bf16e45c538e71b61866594f1ae3741e43e92b13e4c49b0bd1ba5c98a16618a618d728611a3e86b8c32165285289913e2ac748d22465c86190b24641c6e93619e8c9311ce196464b70c338c6d8a78e345c26c6b8e749467))
(k 7 20 0x659131362dc598e91ba4c421ce314f35c739230b71963a48890530c1369a9112b232c8292b12a3143d9a2186524a68e926a8584c8e91aa42c8894d50433c73a322d66d86591126236cac94129a3a497a2e1c635c5f93b26239d25))))))
(br 39
(br 210
(br 54
(k 6 20 0xde30c6b94326e4d49190510732429497a321aa35c6d9194c42848c97219e35c5c97e16e6e8e70c31365b46e9561a217a6b8b71b638c7491a608234828c926a48c6e8e715632c9d9821dca991742c304c5)
(k 8 26 0xb732a464949712c244444d6b1ba4ec418cb0a79965c89d9131ba3a4ab26211d20e48cd517a204589052c25c48c9112fc4f4b893514a3749192d2c255433d5924a162749192620ab53c9a9232225c46797ebc82dd1d2624449d91f1323a541113162414b58bf29e27ca98524ac92f21a859192cc419310794441e46f35c738e307d36c36c7190b1ce33d170d717e32c32cd519245c838989c618a6d8e729c4c46b9131664645390517224c658c516e39cd10928d743c9e8879313146a82cd0f23a38d3528623e968a1a460712745889b1665645e8b927a3143d97e17e4445e8b11322942747b0aa13a6b92d24638c67028956858b70ab3a443d0d1820f638c918a51661c49a90b1826485b91f11a2fc8e9592164d471a0a39cc3))
(br 222
(k 7 23 0x4348899e50435cc31c6284648dd20a19e558e7055a22658db135136598a188d2462846e8db2644d465a2e23a2cc618e32dc4948898a0d133c9792316e24c6d9411ce4c5190b91ae2cc508c91ba2ac738cb27654c8ba16cc855)
(br 54
(k 8 26 0x1351714a4b093d29229e45d310e75e438c8393129aa08a0a4a0fa2b44d8953145c4a0931464464739251b65082accb1c63245b8c31d2888538539362043786196e2e4585790711f45e4a1129654325310d71c62b4b5a221961ba29cb71b61bd4f0c326a1bc738dd16235c6a8b919e2f46314313217c5c87d2d653c4788d14c57c9a90d45c2f4c513b172474468c5504315250b724a39d194b44c46193b2b244c5f8b91ce314d10a105a2945e87d16e41c8891914d4c450c690b753c32c48cc31d24d89e9721661864d9ae19e1c46d8e72b4414dd0db2228685b8e345c30c4dd6d26a39c828dd24a22e38a3a2226286b91921a3a46d8e3156469820d72cc6e8e9232494498e712530c33c6b8c324a0fc498ab1ce608cb1974ec8ba16ed969)
(k 8 23 0x1724eccb50433c6e90d2ce4d8830bd2fc1f56b0cb44c4f8a19132d66b8e70858d723e27c5690d2264c4792cc718969b61ae2dcab0c522642c83867a3a3a44d4968e915620c628c91965989693b2dc2cc498b71aa20c628cb19253d0d1b64c85e83a46596644cab0fa19e6a9230794647188305c8f25f8a090b19e38c6b82997a1f4810bf1ae33c8c8bd15a2746f0e31c42753110b58473a4a1c632c7390b19e8b8828cb21a2fc898c91aa45c8393111338c2e4db0d526c7394e13b1ae88867a26222418e90cf49432d050b11ae24c8c8a51064d45f9312cc739a20468e32262ad2d24645c33ccb0ab3a4790320d71d2468ab2da19c598b918a13a2e4bf5a45b892a16304868898a7166434718c1246648274689552be988c124a38c8992f25211a3151d1132b22228f8d11c69a8a1a16262868b743c0c68f8c12460aa9691d1c642c9aa0a39cc3))))
(br 42
(br 159
(k 1 0 0x0)
(br 228
(k 8 27 0x15f2265245988898a38c6d88f20e25eb6883ac222e9585b8b9354444949d22be4447109b49414a6589f25636c598e750c3a4888e320a36d350b319224c6d8e74642ac6595314a41c95883926534918b323a46473a160a11a24449288d2325545250d0d111d7156d1254c435d610fa0ca388869aa1ae568528c353436c6a9723a45e8dd1ce8d8898ab24624c628b320e30c718e921a374295190e3222988e70c51563748f90713621a6592b10d41442c4d9a23a4434b30cf1ce325190d72222fc738b3494494e34b439cdb1592763147487d23a374988db1ce38d170e91aa414838b317a2245897215b4a3043c8c7)
(br 51
(br 210
(br 150
(k 1 0 0x0)
(br 141
(k 6 20 0x33c618a522220c5e88fa9a24c91865a0e3747490d0a51268c8658d74c42ac6193e38c1866b9131d22f45c9312cc6d8658c31b62e47392321638d17)
(k 8 25 0x51cc194123e50c9b92f186156919530c318a24d6b1130a73a45590d1969d83d91315647c59953246318739434644f859a560b135c6589295648c6194d1d23750b0cb14a30c8e8dd24621d170cb17244c304c31662524c89b1052dc478ad2b23548e94d0cb41c4a48e9d24c426c858c34444c49595621639d2512b21627c888d712b24c4d88990d30c35c8989b32c32d3110b25648c6195663af638c39c30cc70ab33c5290515a24c464cb1131869e865a6221632c6488741c2b44f50724a2e4739312cc3a54d0b91d25e8989ba13e33c73a1a186718558c3222414414cb2aa5349a8949ba16a5f864a322324989b966232988598cf43435d251ce1564645f8cf28632c5b9071aa444749230c52f45694d10b4943250d2622266e8e731c304899c6bdaae11a2dc598a70b320cdb)))
(k 1 0 0x0))
(br 141
(k 1 0 0x0)
(br 171
(k 8 26 0x15325644c4990b0992cc47d411192fc918a78b325e3745093113e868414cb3443a4659132628b89190b1aa47cc30d51962fd2513111a718978e913644c5f89318620e6587492914a5053b0d1196928688c341432c7495637454c658931666b8558b14c44441dcab2567186b89590b474869951a24c4888ab13b1d28b8bf1ba2a6828888b724c2cd4111348c50d250e930c5ac958ab38d7b69450c2852336c7395e1e449442d1d2a63a4aa8e322230c8992907926244c8ea464348c8464cb1b638c558bf4141e4c91ba39c07)
(k 8 35 0x858e71aa41c9590512948c3552507b3a4988a6a2224a55895a2e20a658e31b61ae216284cb18a11e838b921a46432cc917e374a19231262223a4869861d2504b30c323a17e4d45b919106889412042dc509a21d22fc509191ba1f45cac218641ca691d1568284453538c32c6288d232988e70e736c3248291f21645c444c317e39ca9840906106bb8931665049792317223c5b865a5626e558919b6534718868b93542cc56d173a429cdd0599363445390517e48c71a0e18a2fc8c8e71a29289294118a45c68a62bda5a11f30c4b4e921a56c839191ae23259848d2d0c94a4a49310a54441389d9562f63b874a2e1368c873966286a3843896898bd926162234e3074a5a3245f8932862dc598e34ac276222899072561ec50d191c63a459a5a2325c88287d524494d70d54c4cb091a5a14cbd9131663246e8e712326e4acab15345c4ecd117b30c4da1625a39cdb01c5a879))))))
(br 60
(br 135
(k 8 22 0xb318e0ba6b86b14a0b319c930b32e424d43064966a7874a7648c988e717e23a18e928b92764c4ab0e9232162598e72868986b8b71072948c8b32264c4cb0858ce26465833a0a4445b91f30c7185c8c336c47467cdb17227c5886f1d24347390b30e0ce0ce8e91113e47cc310b494444969a229c9b0cf18e39c5283396e35c33d190ab234172338d7156a98cfad60ab19d3b0b34ac2fd2328616e498629052222dc8f9860b719c19c52a7630c59913262658e312d1866d85589692535cbb895a7645c6887d17248c618dd1d2858588b71864649293b1d2434738db26dc9)
(br 237
(k 8 23 0x16e2cc3450b1863a473861a0a2263a4ab0d538c264db0e922236c7192921639d410ab1863a4718e745c42c738d517246462a4a0c342c918b71ba47c6d8e30cb44c264a7a0e1866a8e90991864c43e91147442c888e95042ac618e91c653473a2e17e39c6da3221639c6a8b9232315255ed2d12511d4145f9191a2232898c927617e4ed230d71b69891709b1531bc5f89f19e3a4a69862e64748293720e17c5089f2465349a8c92944c4dd1ce11134427cc30d742c828b714e5049591f1ba41c718599d21ba628538d11ce8685b8d14646d8858ab1d238d170d717239c688d54952d46c67)
(br 210
(k 8 28 0x52ada444648b117a314444ad1a22f63483491e0565c95917b1f48e8659131c68b85388f4bc4446894f41c33c618db1ba4449902b23a584a19112dc554868e3354a68a09113a426c558c311135c898831622846490d1723442e44c93521a345051ba1665f8e70ad14a26c918dd16e38c6f08ea82344348e915a3e88294146438d170ab1d24348c86194a36c4d8d729d1b1111b64d4688c31ce46531062b7a2fc5e8d1262474509191ce928ce067a3238c4dd132461ec9889b11330c534db2761ae314ab10d3243546497e3747385583e9c6204478d51722b44d8cb1ba2227485c88146447435d411c6344ce89b0e24d46e9550cf464c89311aa232b08ad29a3a444c618e31d288af622e44c7489f11a2c4648bd2624446e8994a4704949711a24c48889b4343540b2159564d48c89b49448c829b639c676f557)
(br 228
(k 7 24 0x99136a7873a163143156b2be2226193512f2225b888a2e17230ca09aa1b6a68889d21662944d8bf1961f4a19411ae2e444c889411d26186194142c38d170e321a35c629131363a4a70b90d730c8e9135b45c4a49793223a4888e28d87391b23a45d190b117e30c628e72329884d8b318639c748a13444445e8d51a292a5a5ec67)
(br 171
(k 7 22 0x18635c5295526228448d130cf4644654f1132fc434c90bf142464b91ba36c738619131362cc5b8dd17e39c44cab0811aa445251113a430ce310b15644c619411ce32c4453110d1ce44455a52142748839c6bd8678e74644c4db0e311130c8291d23e2cc898c502b26c658dd0b719e8c88e86ba229d86b9192229488c8b93a435c5c8b113e26d0d0d517a38c9a89b232928469b639d9919dbd)
(k 8 26 0x2daa78631315046889a8e91a22f45898620e2cc5b8dd1c636c7113516e8b88690742c30ca19ae107414b90e723a3a4c510b21a39c5b93619630c628db16611c7387709920c5f87193e14a5386ba8614e1ec6e8b128641c4c8bd0ab314630b122250c83a9e2e436c6e9111d242cb716d08d1f45251d1c6354948dd1723885b8e91b639c9b1111c698af611d33c738db46438c6a8e74942fc4d8b313e2f48e8c31ce2dc97889a464ac29d071132ac6d85b907222285410db38c2e4619aa282444e90e3216354739191a29285f8c316619e2b50d1ce2168294d0e736c4acab0db38c30c5c91d2826a8509d217a38c6a9311ce345250bf1ce36d195edbd4b467))))))
(br 159
(k 1 0 0x0)
(br 189
(br 135
(k 8 24 0xe919e2326b92b27a48c9a89f11d2dc738bf0cb1ae8885aa0a2164a4ac98621635473a4a1ae44c9596b0cb24c3a53b136444a9865a861369189491130cc71111aa98835cb50954acab19c7189893b36c2162266191924a3a4738858b714d2b4928d520e3a4c719c4bc5990b2c24946a9071d209b1722dc629291ba8e96121a4ac748598931368c8ce60863a0a13130d1113127635c61852a524944d91332c4945a93d0934ac9a8b713654c918e92ac718a993b36d991432164ac9191314e414558db1c621a3545b9862625046da3e1d2948888d51ce928558cb1c68b8a78cb2561ce585252e2444b591728254c3d92312519637491a16166988a995636c7186b90b14e38cc309b21a23c8c8e71b65c8a18cb2764bc2cd2b12645ca99230d72ac2dc4c98636c7186b9532b248c618dd42c0766444474949262464929a23692d)
(br 96
(k 8 23 0x4dc33d191d24c4888c32b226a30d0511f5045f8dd0c348c374ab1131aa928899c621a2268c8931d25549a93122230c32c6ba0a2fc6e861a461ba558898d54944d4e36946d8a49a32f25545553110b494ac889a9e2768b88e8e350444c5e91d48c2ac5f8b737433c82a3228230c64898a325b4ac8aa9ae29e9d861a0a2564ec9a94123e36ca194a28630c898d51c69b88997e2764c48e94d48c3a4dd11723e4c4b695f21a26c629252325cb4a338e755ced99f)
(br 150
(k 6 21 0x464538b71a22ca868d520a2c4498ab15930ca094d1291562848c9d21869185e8d52329284690d252534928cf246464828c91aa1d2558859268888b85f9862ac918d71664948ca6226a1ba5b9c62766d8e7)
(br 222
(br 141
(k 7 19 0x5345550d1c64943e8d120e2e45290517a27a444929ae1ae8c88896d21a8985c89b2b46e854c629ae27c5b8e32528e8675051d25f4a69251364444c45c9134345e89e87d2c22f49892535c3548895a3742a6314d713e2dc71a3ad28e7)
(k 8 22 0x11920a30c5f8cf16641c2ac9b0c348c5b8dd1193a42cc6a89b43444ce31b613630c4754117e44c648a10cf46446464a1a2da4749da0a2266e98e39c670c30bf44c6b86b942252a79411234c44c5190a09065c8918c947435cab113374738da226344928a12c211a988c31d2226414598e946420e2652323232482a22216494888c350448c9591338c6d8e72bc13b32c3552522248c4993517e26c414c316e374444e911316626d0d0c31925048c8e90c3414a99430e923a2b45594d48c246468c9156948648b14346e98e226718db1ce338a091909b48c5f8c90d130c38c8ea0a1426d8658c31d29d86b956374738da21620a9e8ab10b24c618e92b65346e9310d51268687496610742c898d72764ac61a3a16626a6aa4a06b48c959c62466d8e72bda5))
(k 7 29 0x859664ac918e90e94a42fd591ba1ba988919195042ad050e930c4a4325191d22dc6190532c4ac5591338c44c9590d20e42cac93526248c8e89a966444498ab10b4bc2ac8f08d1566a88f96e30c2ac8c8dd3a42cc2acd54942629192b2b671b4a2466d8e72bc03aae0b90cf44c618ab1ba3a430d1d1134642c28291123259cac92535c3753116e38c6d8e769467)))))
(br 207
(k 6 18 0xcb13630c8689f2b22ac74864a322cc8e8e707d38c35c678b328e24c618e715645d0b0dd1c6464b71111c639c8ca622c24c46e8bf16e39c68919222628db)
(br 96
(k 7 26 0x4348f94f2b626ca192b22648c6a90711d3a42cd2510b4446587495638c50c9a8ab1961aa89863a4659c3b87398a2d68c8b70930f62ac4f8c62468b8a1966156a98a191356c2cd2b0d714a37465923186858e319c30cdb0ad0f66457957)
(br 90
(br 171
(k 7 21 0x16644c5f87d24624c5c89b10530c6e88c9d21962cc64a1a2567188589b1862ac5b8b31d244447d4d12b4a432c6199e186988618ab1d2918dd0cb1663250d0c338da51ce2622fc6791116e4ac498b318638c748a684b1322349a8e3112828a18679ae44c5f9231724c5190e337444c59a1a19635c8892315644c988bf0cb30c748b913520a3a48e9aa20a718719ba19642c59a1ad28e72bc6d9db)
(k 8 21 0xcb18639c598618b31964ec94a262dc4eca98932462ac6312345c2dc59a561124745289324637461a1638c6d89d91326a374558b31d2474718e71b625647c688dd2aa38c5096e292444d70e72e4474988bf27635c888b91ba41c688db1ce628a7864a2635d190c316627cac8931ce2dc6593b22e8582fcc31ba3a4718a51b620a6b871a3a2e47389591f1a2374aa9351c6284b711114236c8b8d12aa39c6e98a0c944c6ba3209b32c7392f16e30c9a8e91ba4650b6f44146b9291362949d91129a22286889a3248c6e86190d1c635c6d9194c44a48c90524a5c8678599ae2dc71a3a39da546c67))
(br 237
(k 8 30 0x6594324626c5986aa565ac3a46589b19239c6a8c344c2ac628d1196374918c342c26a22e859772d654c42d432563a44d59516d504948558b356461923092ab619e868e920a9d874a9a37444c508dd2462dc3d8d71862ac5994a1362246e8b32e426c558d712648c599711868e86188d18a53ca088f32e474599191ae988e74b4af065a5a30c5389924a45c898c5286718a19231ce6d91b0ac0618cb16638c958ad1b64d4444719aa3a44bd070cb45c4d51d0ab0a138c9496122236cb70a12469282ccc91862dc7498a14236c5b8bf1928c844ccb20e54c5c95923a1ec5b8559ae24c598c342d2d1ce5791b0adbd0444898b329a3a48b95b21a4ac434cb10b4143545f8e749435c8995638c2acdb43c96b326f46d)
(k 8 24 0x10b19644c618b31052ac92874a822e4464a119220a5f88e9ba22632c4fa1a222232828c923e41c5f8829371269586199e1869888591d5044d85fa862b2344a0955262106a6a462266e8498829962cc74885a224c44651313630c6488897e2264ec8e89948c32458a1a375a519c7388989b1965548c9071262cc74865a1a1868286b95322650c598a124630d0b1130992ac928b320e464658e91ba196868958c341445c1bd411564dcaa9252464d4688c342da51ce19654c8f8859264344d8b317e4d48e88e98620e5b83250b1668c844ccf1862cce910b0c630c5f85f8ee2dc59ccb0cb54c44d174441aa658d11ae2cc929194c473a5a5782ad230ee23c62897ab64ac3d9430ce44ce312d24639cdb2361590f))))))))))))))
(br 168
(k 1 0 0x0)
(br 141
(br 180
(br 42
(k 8 33 0x7490d20a3246e9170de60c8989a99626aa983da8626a4f868a462fc738a496e2867185989b14a2545b943172618598c314d42c8b8e921a1665b8dd1ce1663a5231c6c5842cb328626ccb8829ae4346e8bf1ce41833d0b1ce2fc3883892a4446a8bd1d22dc6e8cb6244d4748bf1ce4345b94e1111566b91f1a22fc568b117a2e4828dd1ce23a5b85b8b3434254e35b439c3b874a3a33c9489f222504828e313723e38c658de26a5384da1a2dc30c598e31961dc898a750c30c4c94154c32d1757c1864951322e4448290b21a39c434b71c62c45e8dd282498508c913d3049889f12a35c3786594a1743e8659aa0de26cb90c31668f84a90d16e3247b0e31a2588bd1ba318538d11ae30c738b71d238c8d0829a239c6592546429c619b62162f48c90519e35c658db1c64c489a0e23a434988e71b63245e8891ba2e46889531479)
(br 192
(k 8 27 0x4948e92922239c3787d11f1622f4648a512a2e4748e720a6188f12624a658e31b618635cab061a3a3a4718bf1ce41c6d94e4340c130c6ba2223e8290d1d239c718db234354b694927a2344e92b1422cc2ce618d5474688b90cf41c30ca09712924ac508d52c44452317a3a43550d1ba4d84990d20a30c558cb20e38c599971b6a78538d12222e4919311ce36d1902ccd7494619432e25944953511a554689112a619e8c9231924144950d1ba1ae838e742c30c414a799633c649231d2374738e345c30c9294f2562568e93b09b3744ac9290b246344c586f2c232c6d91928653d071c65b85089d18254c979612aa324a19111c62268f92b12b41c30d4f27a222869190ab4c46d8b91ba39cc5)
(br 98
(k 6 26 0x418771c644c9888915632c3049b23236c2dc9f1ba13a5e86191a39c2acd70da2542f4bf15a2842cc608a12321b46d8e729c30c4c8b71ce6883c91117e2b4899191ae36c738dd0ea3e83a51d0e2584608a11b639cb9)
(br 91
(k 6 25 0x4152d22e5c92525e4d43d88588395325e4d4b395b2565cc5f9668e9432522946e842d4f46424d8315632c88849a762769185c9b61963448891d21a618e3)
(k 8 27 0xc322647c9b8a11923549192923a0d530cbf1d241c738529b638c434748678e91868e8cb1311322846e95529a1e4b09411624b4688cb09da622c45e937444434898d128e598675b40c8a0a564a49b04093b614a49672564a5250618d7444959071ba4343584722639c67858907132504539052564988f16638c18ccb10f17e25a588672822846e9492562cc5e92326c4352550c24a6a9291ce38c5e8c3162344748748d1444a084f88892533c478a71262ac948bd2a64ac8f9231923547388899637471a1e1ba8283051d2d62f44088f0835246a9611ba34430d110c13a42844e93232c44ce316d414714d44c435cb311144c5c8e71b68c8304a188d2321bc828830372c432d0735ca992312637433ce918f1234d4a392f25a474468c920a444b89861724643ca1a2863a53b1ce85832d4f14e4ac30d352463a46e8db1ce38d17)))))
(br 192
(br 39
(br 42
(k 8 30 0x928ab1d236c6a8e31a21666586189b25223c8890b09a35465a6a23a5f8952aa27a47485a464147385299227a5c86d8e7192868888a521a8c82851d192434c50a51724342e4d51022e8379070b22948f8a71322544349b17e48c389351b639c64a9a0e25884d94f23227c558bf14e494628e72b47908790518a3442e4cb2464ec4150d1e44ac8391d0d63780b49b17230cbf0cb2ac474c90a138c568e72dc53cdd0a72322648e8e91ba26c8b97a0f2264539051920f26190b0ae524738b71d238c30cdb14220c8d)
(br 98
(k 6 20 0x324879663046b93121a41c8b8cb22238c6d8618b321e304a19552dc26c6b9421ae222619072fc4c5190892e46e8e7)
(k 8 31 0x5f8d10d7304c326e48c478a11d20f2829071ba2b42fc618e92ac50c44c9d26e324918690fa21c318dd15a2844786b1c444c619252461f48f8e920e434b310f0e241c8694f1ae3248299620e414e31720cf44ca68992b25249e92914e50430d1f1133549586aa4a2cc29d1d17a2e42cce90ab35c48d070cf43417e2f455a223a49590d24a41d6d1ba4d8469b639c20c4d8ad226444a783ca62494918a099214a5c8e71b68c826a23d251825cca988935c6888d20a20a868c916d4649184e87929474833c609664a4498c320a48c64a3a0cb19e599470de3249189341c49420d371d29d8dd1ce858a09312562ce4ad352be324749231ba39c71a2e11114f10e54c91a1615c9314e2949586f22e26448c3045e89d17e4bc9a8a52cd1d1ba1ba5585c9b60f24eccb04ea1a3447398638cb7)))
(br 21
(k 8 29 0x1130ce2765b9052160792dd1d08897e448324858830dc6a94f20a44d070b737435433a6206e464a50a115a194a789911e1bc5890b0c654c348b716619c528c920a2fc558dd33c2ac5c88891d33c44cbd0ab4949e887a6a43453cbf25e4a426d191ba414d70b72162329891127615629cd70d726433c9b12944c1728f90b534294899a24343052532c738988a520a5345e9c618219cdb0c11c614a8e8dd1b648c73a2e05f86e888cb25e4a45c8db11135c9193d23a38c748608bd1723a48889944c5dcc50659124bc6296129a53caf8d52464a45c8e92ac35c3a511504314c908d45c86833a0a1ae30486a160b347c6896e39cc3)
(br 97
(k 6 21 0x918c11311828e8d52c20f2475411413a4182b6a2218a19c468ba11a27a91a862c230474aaa1231e4718ab534534bf0c51f40dcc921a0fa828608d10ce38cb708e9ae4350b0791d25e8e7)
(br 139
(k 4 10 0xb93044f8c919e06e24ca51c6374918e7)
(br 104
(k 5 15 0x16e48c8691927a4d4988dd058a22414bf14a136284588b70d2374828a533c304d70672cc928e7)
(br 146
(k 5 18 0x87a0e8e92313e4dc948e90b344c2e4bf1c622667860a761aa988558a10ce6b81ba1a27a8c8e7)
(br 160
(k 6 14 0xb1444338bd2164ac3042dcc917a5346aa0e2e42542dcb94142426590b4a41ae608b946427c339d20f2718dd)
(br 55
(k 5 18 0xcb0931824649888ca26a786e8264d45389f10635c0dc631ce1325b823a4636c0dce3)
(br 202
(k 5 16 0x5846095520a51c9592325e5acac8b2a5215a9a84c8671cea683397a13129c9a87d474264dd)
(k 8 23 0x1d20f65386b13e61c608dd2764c4528bf0b716642c6799621e29c608cf1322c49a84c9ba48c4f85397e498e70c12463245f9c6172172a79b613123a3c8e9172558598670b329c6e93513e2fcd705999e32c7491926a2e45b8bf11d304aa9312464f4868bd14e374739361362162ca6094d2424ed4f2be16e8e88791935c47c9d92f1ae2e494985216464b28b2ac2216a6894a7ab5853a621d26e88e8671ba324869195e429d551ce48dcd0bf13623239c8294f10523426d0d29c5e91d09b264264538db1ce6288e8af982464a79292465b87489942c29c738d71c633c85a6a136304dd053a0e38c868dd535bf1290a4ad68e8888c15545c8e724623abc88e8c1614b08b09296b435c5b8e71c633d3520a19e23a26ca194e8680dc9a8f25e8749ba2f22f26094f1724c4304dd2e65f497ada16e2fc53ccb1364c4738db4f5a3))))))))))
(br 39
(br 144
(br 12
(k 1 0 0x0)
(br 51
(k 1 0 0x0)
(br 237
(k 8 25 0x9a8e91ba2b48c87d22638c739431b62cc26cbf11957c2fc710bf5ac468498a79961c43d8dd15636c5996e3142769b8ab25641c648932b226a24d1d11d44c629232d618a5b8679d236c9912f053d1d2cc4d96e3246a9311964a44ecbf13b38c2fcc18e35ac2e4db1ce538598cb20e33c9b9310b9354719132322fc73a4a19639c679231c68b86b86b99e48c3787720a20c4f88d29e19e989590fa294478a718a2dc5c93b05b97244c1b4a524c2dccb1ce6883153d1675349195325e2825b8e32261a233c44d5f2ee6bccb9232823a45c92527a5846b8e31969d94713b21a4c47192522639d4310f1ae4bc6488d1261bc8689d19e2949191d0ee858988cb25e3548b8e32224b42ace91ce48c859054d4c3)
(br 97
(k 7 26 0xb31aa898e31d245c8681e42dc6d2d65653b25e1dcaa8b32b65049a94f1c633c55a0a143414d705531443496a3a25a988538bf10e2e4598b69ae5644d91d09b5dc0dc4da2613a1e44f92527a2fc5599e53c2ccc516e38d0f1430da2b28788d23a1dca78a542c3149a90b16e38ca095b29e1f4c91311a2918e7)
(br 104
(k 6 22 0x19e598168b31422fc388890821543e8b70d23749b0b72941547711e0aa5c8a707932c44c509171ba4145c86914a4985f8d7196418e7)
(br 139
(k 3 4 0x16e36c678cb)
(br 146
(k 4 9 0x13b42ca78b31c60f22f4d717e26a988e7)
(br 98
(k 4 10 0x48c0f28e89b2cc5f88319638c738db)
(br 83
(k 5 19 0x21e4343793525e4a46a9432765b8899962fc21ce30b936c8c8718db4c450cd70bd1aa4d8e7)
(br 181
(k 5 17 0x474b31822549e932132529350b35049591f2321665c85b97e39c6d8e3)
(br 41
(k 5 20 0x1ae53c559663a43e8831ba324378cb0898d723a1b43e9321bc3a8bd5b450cb911a4c4718db1ce06e8c8bf)
(br 34
(k 5 14 0x35c9b13b0aa658e9083474988dd09933c41d230cb44c2dca197e39c6d8e3)
(br 202
(k 6 19 0xa0a163c966234648e717e166659830b9276434468e7136a182944c86e2fc6a8e720c1bcab246166899311ba36c53ce3)
(br 195
(k 6 18 0x47426d4129e464a190b09b48c2c4830cf2ac32c8f13e20e3742e5412dc988558419366b8264d71724c4b31ce36c44ce3)
(k 8 24 0x15a2f22b4371562941e453ccb44c4189da3e1130dd072320fa284418ab0aa44cb9246282748dd2621321561b8b115a2e45e9190791bc899ae2a63748c8b32fc73844ccb03ea3a5989f156464748dd11316623cb92621666b8e708f2fc1b1b62267184d8b923e2243d8832261bc558e91ba1dc53ccb1c639c6d832c59959504cf14f0cb264719131ba22455032c5f86e2347d16238c6d8be4c42828584ea6a50c899ae148d983708586e29ebc93d08d4dc97ae64ac474a7a2629e44d5b2460b30fa5ccaa94d24659c3762c7198314f1aea1885b5231e504b38b717e4347190b1b69d833c9328644c53ce313e39c5f8db04c86e5981b9ae0d8264c11c636c5f8bd1961c46a85d1922c453c4c8aa07d2644114d6a444c3e97226a1bcd70a498b9a09b0b31551d11a47c9a8ab0992946e91910632ca18274b328e3745593726a2e48c86f35c9882b267932898e717e36da3)))))))))))))))
(br 42
(k 8 29 0x53c5b9022fc56840a4a1324946d942132388a08a216e5384c8db24aa185b8c917e225110711aa3a4648bd17242cc30b72be8b8568e91ba2248ba6a1ae2e4508dd2c41f4478890f626c4a9a226a26c688b719e2226485d0b72e432cd523a3742e4689622f463028a222c4719411123447491a24a32c679171a218c64a62028a3a324991722b45e89531436c33cd117a4951908ea0e4a47490d1b6294719430ab35c20d110b71c4688c326a48c35c9b8db15641c41d0b17a4348e9351c6828419434c430cc91311422629a8c91a28985089b12a44c4793117247c6b98a186434748db1263247191a136494538bd17230cbf1053747385386f1ce36c3a8d124a8cb4a3c9bd)
(br 12
(k 7 22 0x2cc2fccf1ae374649051962642fc688b913e29c711561723188986a97e2e45ea4a39c294e31b62224949498927a5043192f23a2222b268a6a2ac648e730c2c4598990fa444688d51922945c8e91ba39d0b07b13629495919172474838e31ba5b85b87b1c6324739231ba4d51708ea6248c3883e82e1644d84c912112a784d966136838b91ae374c5275a5)
(br 98
(k 6 14 0x2c292860a82464274559722269e83c9921866b90d2220c12cc299131061566b8711413a4738e32220d7504c347416d274c327a3248c8dd21a4b4568db1a239d31)
(br 91
(k 7 33 0x18c8e9662fc7385fa461bc6d84db0615926c8e94f5cc20e2e46326a4b4d998b29e42cb392b30650c7388111a15c5f89f0de19c1b27654c2cc4094321645ca78752a636c468d60928869328e96650c4649f08e8992cc6489f5042cc670de45c3309623a20e9293b1b62344786f14a60ca99171ec294cb0b32ac0fa57c9292f1ba274948e72e42b9170da26449486a764445dc868b893619c919352524446ea3a498658d10da4748890d30c494e3)
(br 133
(k 6 16 0x8713e34441c2ad251a250c5c89297a54c869ae0559554dc9795335c50929294564a092325e444a794330c6e82cd0f3a42f4678cb46432c688691922f43e8a517224c618e91ba9d8e7)
(k 8 23 0x8795520a618bd15a45c749070c3434718db17307923a9d91f2b62f29b9a329e262a08c2a7a28295886ac21372654909d19c474bd11d3a49b02f4371428ea4a39c1865f8a511d2222225f92926c30cab105504738cb1c62823a4b318f142534ad93728227c749071492cc86923196928db15b45d5f14106b94a0c6588991124dc868d515a17e678bd4444a482996282599251ce38c234db06b9071ba4ac9b1724348288f16639ca48e319636c538e2a182644d92d2e2584748d10d14a435d371ba39d132821d234464a2209b4744a45f98639c6a92d0d115a888dd09b0c6658e343c29c65a2e1868283449892d30c508d71ce38c8d4d42745e96d22220c5095325e504539050a12825994f246324344598bf0da29ca78d74c4294b91ce36d19)))))))
(br 90
(br 27
(k 8 29 0x4449492521a33c4d4b31a21365f8b91aa1aaaa94119248c8385ca0a3745b4e91c639c28e4ad4319e2e4598871564bccb1110dd2ac718c32dc38c65a2e0e3474898a12623744750d0c335c5c8d11ce628b68679ae2e5191b61ce14a6b8c31961c45890525e2b4949711a21868688ea223747486ba328589a8229564445e8a7192284af8d50c32fc498b91a248c838dd1052221566799611d33c4d966222748325130cf35d191ce26a7188293b1ba4448c8c32dc38c65a2e28230c4d90d2223448c9311ae2e46e8e73146d84d88e9562cc618cb1a2554568d50c341488868a6a24a948bd29a5c49790d1d23748ca16d285c84d96d32c5990b09b564628b71ce38c6d86595b19e48c8698310d53445d311231ec314e30b9504748bd30c4ec2dc9b2b444d19087a6a414aa9612ca6148990728e6744097d105434889292621742acad2821f49e9ae1ae4ac83861a263145b92319e38c73a3a37521)
(br 144
(k 8 31 0x10d30c8f92517220e6b93b1ce48c679310de2c48c84d14a4d43448d0ba4f44748690b3542e46b95a2762e455941186a68e908d2fa6549d9ad14a2d6a688594d53c2dc828db29c9586da7a3a453541026a9a2b43e93d1b62765bada0b92b4a6ab227a33c6494914e2dc738d5475a513d0594342e8b909a5843e88d10d444235310e749447485935354748838b916648ca091d1c6a686b8b91b656b562c24443e871a9a42c9285d26a1b69e84da5627a1f4b713d46438ca091a0ea194710db29c4d48e91317242cd50cf1b62dcad1d2e48979231323a4718c523241c5690b1ae36c738aca220fa828988b9186a68828cb17244c4d8e7434434678e716e38d1d67c29c658e31728b8449251d25e8dd)
(br 210
(k 8 26 0xfa1ae888d514a1ae828b91062ac19e9aa3a27644cc31d213e325191ce38c6d85f90b20a444688dd1b6464b711d26236c738ad1ba4648898a1ae30c9a8691112942356b24a11aa789aa3a16230c748949ae4d88e972374738325131ae8c8a98b32463a48389313e474618dd1ce8588593545c324888a11a236c738dd3142946191d18a38c688dd2325bb7a29a474b88c326a28438cb11356244c5910ad584444d11ce2f46e9051d215a8c88e91917a9488290d29a4a5490d126239c6da7a13630c498a70ee2cc748bd1baa78618e916e2f46d94d1c6a08ad89b126534839231ba2cc24d191c636d6b08999e3545b90b1ae344b08e7494294618db17239c918e345c55)
(k 8 22 0x10d30c7395517a4a4b29411ba1b69e861a0a1ce8e8a49ae1ce9286b9111d241471a6a186474718d11ba5b8739722222cc988b91ba41c688db1ce628a7864a2635d1911d162344b89292223a48c8dd42c50c619351ba2fc738e31b62cc5c8888c31ae222868dd20e39c9b12b23e3446e95526a38c509252dc444508db22e344aa8e71ba628ac8b11a25c4949111d23750b064a2635d196f42344349b1d22866b8dd19e39c59846a3a504718db0d719e30c8e8ab16648c738dd132354718c61c633c528d11ba36cb70d721a14a9d9532463a46190723a3750b17219e27c6d90d16e8c86b93b226444988db172374738d13159f))))
(br 21
(br 144
(k 8 32 0xc28d120e41461861a9a4c4598a7942226648dd0dd48c276658c319e3a48c8a15042cc7490b20a4346ead61aa928e71252623a429cb313e558829c619e35c658e90cf44c988dd14f2fc2cc6589b3442dc74a322323a465a1613b33c5fad62623a4c310b226314ab0d5494738829c6d586b8e91ba39c65848c9b2cc3a8598c66a432cc514241c71848cc559c4345c93114a39d4316b1963b84c83b9363786196e1ae958618e96248584d8750ca2244a8ad142314d10d116e3e84d8a520e4c46e8b31c6a7882a3214a2e48e9190d2565410b91ae26c73a4acc84c49b1ae30c648c517a1043486b93216e4387514217933d3b14a22616e4d8b353c42c688c32464c46e9721aa344568fa24623282911142a08e709a8c544cab0cf1192dc6e8bf11f30c27d3b1ceb58858e7132928829c6d28619b61b81b8a514e23d17)
(br 42
(k 8 25 0x16636c5b8bf0ea3a4588dd1a21f44488585697e4a8568e924a508d508912a2c4c30ad11e1565b8db1365c8868dd3242e4568db1923744a84a9661f47109911d2843e8ad0ad294444d70d742c494898e9136558588954142ac29c55a0a4c45f8a11625c8c91ba39da506d9722cd190dd1d25e826c990c3474868dd2324c45c8d131426c6b9230c62dc538b32162ac2cce920a14e344cb0d513692865a2e39c718db0b314e2c45b8ab2463247398614a3548290d1ba5c98219c37)
(br 204
(br 237
(br 133
(k 5 19 0x474608e912a284569432324346885f12d2864dcb91964ec166878ab35c32c598d71b432d171ce21a3a4c3)
(br 140
(k 5 17 0xa11ae294418870fa48ca08a718a2cc828b71922e4738db)
(br 98
(k 5 15 0xe905ba824c4618c94745692d0da434689111b639c474bd)
(br 91
(k 5 13 0x618918a09825c8a525226c6e9070839823751d0db182b68a0a6a1a2888e3)
(br 154
(k 4 11 0x30c738e911a5046b96122238c82917)
(br 139
(k 2 2 0xb68c3)
(br 109
(k 3 5 0x5686196b29e2e437)
(br 56
(k 6 15 0x12d2460e730433a625949e86d2aa6247494903c936b5888a5212d5b4af88ea1a2fc6486d142374aaaf21ce30525)
(k 8 30 0x4f88e91a186186b38468748ce4f82727a14203a338c619254c7d1e4948a186b93ea086082717a504899bf63c27c229732463745f8a111e2ac414a70c34dc648e310ed1811a6086e2384d8c153c344608ee13625260a5618248cb306f09b344a78632821f4538471b44746088d14238c748631ba4c8538608b326d6b0021ce18619ca7a22346828a78da1f430c60a52182234a709b4f419caf8d70de2e49e9596fca48889322922e488a822da5051d0375ac390c11ce48ca1873a6220a94896a82e0854c4b48d28e5647921a2be1e465a9a4a49e86889e98241c570c347434460a920c654c6d0d71d2374718cb0721423193213d1e45c8a150417a1b8ee136b594f0749231e4b30c111db314318248c9798f27606eaf8e31ce2fc2ccc30b3182a789dace5ac304b694f1ba47cd18eecb86588f9862ac5991327a53c3051d22218274b120cf0dd25)))))))))
(k 8 26 0xe31ae39c828b71962646e90715a17e8890b09b4345088889b21a39c628b3344748295311d2375290d11ce8c8528d52224c47d1111114c48c8e910b43471a9e10742caf9292562cc4d89926a4c46291123228471a8229e2fc9d91314235c9889b1ce345250c325638d170b926230cdb16b20a38c889791a241c9e8619d21f48686ba3223a344aa87d1ba31473a622f223ab59054ac38c9892b19e26cb38bf1ae1dc6ea9e20a1668e94d1ba2ac5ea8217235c6789b1ce928619b619638d1730437))
(br 27
(br 96
(k 7 19 0x13d2d62e294865a0a5e46291926226286898a22172464538ad1422fc5b8e71ba2ccd110d1c6a68718e921a464b69311325e473a9214e2dc4d9311f44448e8d718a2dc24d0b0b126c558b31d2a782e5190b94749891114231443ce91565345e8e350435448cb917a35c6789b1ce928a79b619638d17)
(k 8 28 0x11114a14e689070bf23c7485295a6246a8c90c35ac3e864a821862ac5f8b3136658a097a1865050b0db17ea785fa3226a42d1711d1ba41cac9192dc50c4141d1424745690d0e24c46d89b2325c864858936254508db1322ac3e86a97e5b4568b316d0fa4c4710d10ab30c4d99614a26c6da9e2825e86a9052e439c67a3223a4ec6e96e16e8b8658c322e5050b72430c6590521a57c5f9351d239c474b31c620e4747196e19630ca0a161a28c88c9b611e38d176ac2f4689311423552512511d504689191b62846e98a08f32c8c88713e48c418931d229c474b318a1665e8d51921ae32cb90b31f453cbf0b112333cd10b909b4744c8ab2dc42c2f51d13635d2511338c2e4db0ad17248c4fa2e11a34433d052462dc718bf1922f4628e921645cc31ba39da5))
(k 7 18 0x20c5992315642c4d8e921a216928898b934429c65a2e39c718db1111722c4558c517a27c4c8b71aa3a48598619e30ca08ab1663a46d8e311f1ba444b709b49450c50cc335c4d461a2e1724744d8d718620c5f98a1ba32c528c342c738678db16e8cb6e1321868894925229ca08cb9d22dc4152b0e714e86867a321ce35489a4a1964dc628c910e4645b8b353c32c739231868b8e313b36dab)))))
(br 204
(br 98
(k 6 25 0xcb0991824ec8f9112325b8a10ee242618339c62549886d1b627c738bf09f1f4264bd09b2b416e3c9171ba39c6d8950da538559ae0b73048692d2aa464739610e21b44f8a112a1f41368ea825c8d1)
(br 91
(k 6 22 0x6092319e24c478b329e25e9592903c9b632d050da4d485868a4a2fc3049b0c14444150705296642c5889f13253c9588d22e414888ab1868e8a7a322166e8e3)
(br 77
(k 7 22 0x13106e30433cad4448593d1721ae42c679114742945c8ad0da47cb31420f291842ccf41c5e8858cf49430ce90968a10dc8ea1a0b31722847906586e494ab0da1d45e8ee3743049290b1664d43492314e5045ca3223a3048390d162958e7)
(br 70
(k 5 16 0xc308f30435cab2161ae8c8830c347443885a0e43430ce91ce1965f82b4a536c718a1)
(br 133
(k 6 21 0x679ae60c6890d2a641c8c8dd19258ca193b1720c61ae599961662ac6e8da48c2cc659060b935c86986172498e7)
(br 85
(k 1 0 0x0)
(br 109
(k 2 2 0x31919)
(br 35
(k 5 13 0xcb0952cc32cb917a1825f8d70da20c7389a8c130c0e29a9c61862f4608cf2b247425932132304ad)
(br 175
(k 5 16 0x13511d1d22e4529070fa1b88728237429cbf0c14647389d99613e71917)
(k 8 24 0x498498c30b927d430c319c4382594e1822e46ba3239c32c6192b2fc304498cb0da29c098e717e1d806d2325e474a19660933045c8bf1662f48e859a6a35c478831ce27c6b1350e2374568930934645f8f600446444cc126a37430cd72e648c30c6d11e39c0f0c11662640dd350931ae2e4588992844484b0791663540f93e1824783888f04c12c8e8e70de374ac8b329c444748ad11e0c66086d2324740980f0ec4c4ac8e723a3544a89f1ac1d02fcc114a2e45e87b13e2266189a8bf35c599590714747383186499635c738bf1863386ed285dc2cd351e4649732461668c8338dd1622044a89926e678608c321c50ca992f22e6589a8de286478e70c909311e39c6187b1063897ecb86b819ccb19e2f4508b124627c6ba862cc9a85c98614a30c348b91b43051d2b2c488c8cb12630cac8e75ec50c389c626a2222f49a8e31e43788897e2e46e860a3206713238a9e14329c618d129e3688ea4a45d6d))))))))))
(br 210
(br 97
(k 6 30 0xcb11a1b89916226c0dcd11aa194369230fa06e5c8bd166564a78988b927a47cd70794748b887a263141e45c89518a43cab1c6166304e921a06e648e70370e232cbf0671824350b)
(br 104
(k 5 12 0x2fc3703718241ccf1961f43688294a31432c4d96e06e598e7)
(br 139
(k 5 14 0x1823143d8cf2622347489594a0f2718dd24657c9a8e7)
(br 146
(k 5 17 0xdd0b15643c8f94d26a4a4b70932fc354cb11d33c355310bf2f47182fcc11566b8e7)
(br 160
(k 6 20 0x2dccb1611828588d14223a6783393216e6285ca9a1725e88e8da166648b1a7620e8f88ea621966a8608c5444304e90372626d8e3)
(br 55
(k 6 29 0x3046e82166091121a4746a8c917a498bf09604c198b10ab44d4f10e1ec5389f0c614e304d70cb2323686590639c0dcb704748c6d8e3)
(br 202
(k 6 17 0xdc60886a22354be971312242ac8f22628f8449312b25e4739115843689691d4a429d550795340dcdd0a715a554988e317937535)
(br 152
(k 3 4 0x3f0db29c73911)
(br 209
(k 7 16 0x594aa88e8dd51c370fa0f226e96a9e26a8c80dc7954c3a5230418f294832cc920a39c6da7a03729c718cb1664646b90b2da9784d45386e39c828dd1215b426c7d0d732c6d8e31d216d1e46b8dd58429c838752e227c869051960e4a39191ce42cb95241e49a83ea32414888e71b648d43)
(k 8 22 0x5b8f2464868dd27644c44c5c8d52166582cc991963749d89f33c32cbf0c116e2cc8e90d13e33c4c8b12464d45f88e9ba498e703714a7182e4372466d8439351d22fc6785296e42c348dd0da444ab06588991d33c3723e4647486d1ba2f45c8e717e29c9b094a9e5e4b581b8ab474369352320f282852a226b8bc83249a8e31792646ea3a39d491aa06e748528c1464182a4a5206e4a46ea9a09b52460929232435850792e638c7491912135cbc84ca26435610b90fa294a798529a2f46d1290d51ce53aaa1ba19c4d4c10b70ec3048921a1324683751d1c46cd4f2f606ea185e9361b40dcb92164657108e86e57cbb92f28e5e4c893d1b63a4369195b5cd0b3060a5241436c8725e53853a7614e6284696242c29cdd26a1263486e93210b2ccd70484995645393607935c8c8e317239c918dd2265284d4371823741662acb886e5b929149252748e714938c43511475bf))))))))))
(br 54
(k 1 0 0x0)
(br 222
(k 1 0 0x0)
(br 60
(br 150
(br 27
(k 7 25 0x55889996106618868cb17e48c749071724a49b0c31722fc83abe0b926c770bf4ac2da8e96628230c59a6a21a3a46b8bf5ac10e468ab1364ad4f0b3464738a49c61a247c6e8e32325b89d9b61964d46ea2e17220e6b90d1ce30a619171ba4650b09b0bd2e46b8e71423552511d26a4bc2f91f17e3247490d232344738db262374c5)
(k 8 25 0x7195310530c628770cf264958db10d2cc30c688bd1ce0fc5c8c50d74bc4f8d50de33c630a71724c4711612f2b688e8dd1a25e4b72322da2dc598c521a38d4f0b71868587186592a2847493518a42d410e321a4f495a2e1ce26c89a4a17a38c688bf19617a2c4558a530c568b311d1865b88ea9e17e2ac61a261862c4568d71b62cc5b8dd1c432c61a621663744490711e5c88893516e8c85c9131ce4746e98a16e1d26188ca164ac5c8dd20e43473936db8858ab1b62cc6a8cb17e44c50c589351d242cc316b35c44c8ea9e13e1b64c88e94e45cb89311c430c6d9721ce4747498a1622b4839490f6314508d7166688b09312829288892946442c6191310b2c46e90d20e39c9b6ac29c474b729e166a190b11d5046884689917a2c4c30ab1866b85b8db2e441c6e91d1d26286e8e921a39c9b0b71a28c84c8bd1ae355250cb1c636c5f89b18a39c929194c59f))
(k 8 28 0x8c94f2264742fc658e31b65385993221a8588c8ab35c2dc858e726c4dc6a89916e2f4719412223a4859861ae2e4738bd49436c73a6229e38c8295f216475171250b34dc4dca11922225f93518a216444b71134644ed2326238c6d86b91317e27c888e9216618e711d14a32c44c718e930c2dc6f0c350c30c690c34c444c62a9e2263e8589a223a23aa78c52e46b883a1621e1d28892929e42c5f93620a8c8e70e314f2e42cd1d5042e44d8e7495ab1432163144695f26a47c918e92323245f8d10e94ec41c8e96e1264756b10b49435c838cf44c988e71c619e44c598c91ce414918e3216618619b6cf8a78e345c56c6585589b44c598b924641c4f53112b294718629b620a3144d9ae39c39c828db17e8c85e90718638cb708998633c748e31ce8eb0e1b8dd))
(k 1 0 0x0)))))))))))
(br 78
(k 1 0 0x0)
(br 9
(br 87
(k 1 0 0x0)
(br 6
(k 1 0 0x0)
(br 99
(k 1 0 0x0)
(br 225
(k 7 24 0x1d2888ab19616a8292b0b54742d50d0cb41c58d170b54644348288f13e57c418931ce48d430b52cc2d4598cb22e33c9d8e71868985a8ad22632c2f8dd24616a6785a98639c509611668582dcb519e4ac9190512616a44c869052b64dc8385f19e45c1995f32c2d4bf13b2164948691330c2d4b31ced585a9c636d4524224957)
(br 42
(k 8 30 0x831564f49b91d18a2cc538a094211a3e8ad17e1b68c8c90bf1b6868509baa28e721e11314a658b312330c444d717e32432d051c611a2b4db13b18627c8e8d742c7386d8e74642e4598e717e868499bac09a504d8f635c2cc871061665b83f17e1641646f09b1dc14a4d88d1a24086187125420c3790754c3548f0331864f8898c610611a4d8d61868b8858c324c534679070a218c628b314a464538a11a24c4cb1ce17226c619b617e2dc6287d1ba71b560932e4568c52f444ca78930e250c4f87b2a610e1945e86f0f65047490716e37452a160f648d5b0ab1263a45f91a1963743d8c62464c48395b1ba628a18d60ab44c5987b2861ac498e75ac50c5f8b318a4746789912a35d2b1131d2344739172561ac5f8934ec2946191311e71844cd716e23c5386b17e16e18ca98bf26e65885a5639c3148e88ea6a5985b9c6b18678c94640ee888e711e4ac9b1b65a8563081f)
(br 36
(k 7 29 0x4ec898932324ac4d8d11ba41c598e90c3414738898d720a4445b99611e8b8559590d22e442c9b14a5344391d13e2dc6e92317e2cc7384f95319642c9198645d6312308294130c5e8874446a8ad14a41c5b92b0a146427c9b1193a46e8b30d7142344988cf2c2928e711129a19e869171924a4919191d22dc528b90b74745f8559ba14a30c558bd23a828b31ceb1a8a18a718db184b503255c96921)
(br 15
(k 1 0 0x0)
(br 48
(br 21
(br 90
(k 8 24 0x1431863a46e90d17e17a598b693528626c6e91944c44c528b92e22c4618811ba858618e91664746b8899962568286195f43432c4d8389664ac62a6e16e156678c316627d0b0d717226d191ba908558b30ab33c498bf12f16e61861a0a26244c418b716626ccb0c312544c9188f2564644990d1a2374599071d2186828989131062dc5989b32da50dd16610e6789317e23e44c599862264c4cb0c3216b5a4219e30c4d86193e4ac6e893166256918748f61d25589a89b18a2dc95a4a196a786792329a27c438e91863750b08998648c748dd5ad8108f45d0f1ce11335c5b88f14e56c358bf0bf0ee18ccb10b4ac474b30559ae30c2f86b20e20c498b711e29c5f92b12f0be2fc4193716665a421ae1966189f2462fc5b8dd1662168e8658d744c32c618dd20e2cc4399e878988a511e2cc959131724749b1ceb1823cb7196718db)
(br 213
(k 7 20 0xc312b32c82861a1648c29c7b0ad23a598dd0cb1862cce90bf1362cd0d13113642c318cf0f6504599232be4d45b90514a558508a71661328e87b1364ec6b9314941725b8b314e415191ce2461325991718629ca79b60fa4ac359071663546d8cb226294e3)
(k 8 29 0x748cb19e294618d7262434345051362fc6e85ba3238c45cdb1ce2621ec4389b12b33c538bf2322dc2ad5316639c4ecc30ab2164f8598ab1d2919171c618645cdb43c35c628cb15a29c508c91663747482acc538c5f865a1a17e4d85c90546426c619b61662ac618d723e4a4688cb2224c4568e91234945f865a1a17e4d85290546426c619b6e48e751435c39d130cf3a48c90b0a520e4c4618b332c4952b1a22162ad05113196868a78c336c8b8dd1c6cc8838cf17a2c4628bf2461565b874a9a2cc2dd1d26245c738a79b638c2dc6a9231c645c6d9111d242cc31ba1d230c8e90727a54c57d130cf5b45e8b71422fc91889a6a2268b8c91433148c8e720a1962b52b125166868a791736c718528931ae4344f8c342c6eb02909a5)))
(k 1 0 0x0))
(k 1 0 0x0)))))))))
(br 48
(br 159
(br 54
(k 1 0 0x0)
(br 144
(k 8 29 0x23a27a898c323e494868c91c65ccaa8cb1724c45f8d70ab1c682864a321864d8dd1ce20e434598ab1ba3247391911148c4ecc313b45c8281e468a221ece191d22e5e4538d52c241cb68e924a37513096a26464838c320a48c4d8e91ba8583c91320a41c6b9c6a28bd8889d22ac6b8c916641c41d2b23239c6e9050aaaf63a426d372565b4928ab18a4646ea261921d24654124634448cc320a3744da160fa30c6b94338d810c913619ea19232561963a48e91a23e5b8c51234ec8b861a822ac8288e84998685882a32374738618d538cb51171235ecdb19cb1835c5092322650c648bf0bd31432d190c338c4d8dd0ab12b48c5f8c91864c4528d70d741435ce30c30fa2b45b8e914e26c5f91d0bf41c2ac5f9724c4528629ae19e50855a0a226414e312f21657c62a1ad58dd105464790d58f245cdb1ce159c316a1b849)
(br 15
(k 8 23 0x2222949b94923a414718dd0993a432c3451123a4bc5994d1d228692a8a25a26c92a621ba17274a521d2494c50d717e29c82a0e0d532c6ba1a2226d8f207916667a3239c2aaf60b719630c748ab25216e5c8afa1a1868288394a156414d70a11ae718918bf1564d8719ba10b33c65a322da6d8e75ec06b022163a4838a52563745590524a35c688a72262fc4449b91917e658629c62cc7384d90d1564142946e8b924c918bf09b1ae6186e8c33a42828e96624a48c858a0a3a4a4649071ba1363750d09b2fc42c6190d4dc42d0560433c284cb20a8c89b8c338c738ce36cb5)
(br 225
(k 7 30 0x10b14a658ab1ae374918e91724145f89190d262618b31c639c42c6192520a2ac4c4cb25217e26c59a1a0fa284e910d25e26c9e94923a2226491f11148c2d5370b55c4a08dd26a4a4444918dd3a48287495611144d3104d96e2cc6ba4aa28828ad46432c6b8c338c738ce0ce444ce96d0675acdb1051c641caa91f24644c648b89ba4c4354a11292fc6889b8c920a8686b9231369286d8cf46473b92034608c7)
(br 162
(k 8 29 0x8890b24a414af92312b26c619291432fc26ce91114c46e8a18b099241c928c338c33c5f95f20a868598cb4642ccdb1ce1bb563c838d2320a4ac8391f17e2cc48d130cf46426cdb11920e85858a1a1c6648499ba39c0701a12432c688b30b135c3e8b717e16e5c89b1133748289890d30c2ac2cd233a442c6589b46430c8387d286718599b639c2946b8b918a4f45092b1922cca491d11d33c828c31114c4948e91ba1962fc9b9054340ad44ca18a526242d1116647464897a1a1568288590541c434dd0c31ae9b96a22630ca18d738c474648d746445c4d9b639c42c5f923226282508c91ba1ba47d291254c474864a3216e30ce311736c7398ebd8ce0d124616a7490b26216a838a725644c2d4869492526586594216a648899ba20a5f88991738c32d19088a2642c9a8a11724aca493d22e474619310b5434494e91174a457cc917e186828899ba16e4d4629c61968cb560f248cb311736c738c70dd63)
(br 60
(br 189
(k 7 19 0x26e32419c74a9e2fc3a4dd23229c828e710b2ac1d2a791932c4443a4a7a16a08504e948c32c4d94d12d4347390534444c6b9c61ce2dc6a8e320e4348ca4a2624ecdb10b08c94a6586395627c44ca712538c6d8e745c4c46b8988e917e899051c642cc3)
(k 8 31 0x10b19644c44cc323e5b49a8dd17138c5992511319e3749b0dd4a4284e90c31d262850d130f627c598c54344ac65a321d226c918bf0fa44caa93d26a564a78cb25212a3a4c31254c45285f9721866b883a0a2be4150d10b37444c6585696e8c89b8dd20a71b0206e4c4db1ce22e4d48e94127a41c8594321a2fc434c91ae46435d051ba39c494345111414ec5c8d71864c448d1f11d41c444ad2861b6b6855a520568b8c927a2fc4dd0d0b74642e44f89923e33c4a93b1c630c868d741438cdd1ce1bac60a1a263548b8b92561ae828b720e5049a91f14132c6e8e324a314444619361ba948859660ce534a49911a2584e91132161ec4f8b318a8685ba3223a2ac5c89198616e5f888936294444d714341c64883a0a2be4150d0e93742dc339054643746494320a71b021726d8e711115f4dc9590520e324868a126a2fc7185f98a3744dd4323222e6d8e758c2b39e31dbd))
(k 8 25 0x8593b1d230c8990d286584648bf12b24a2fc8f8cb5242fd310e917e48c8f91d1924d5290cf1968c83e9c636c36c5b936374738468ab2625b49e91d22e4348c8c920e374739051131ba30c73a162aa4dc9892916e474a0905156374838b30b749430c889d221632c82a3239cb5137186718db5ec672c603406e20e1668593514a8e88ea2618ea7863aaa216828638a6a0a5c8d71052fc24689a8621a36c5c88d17e62891891a2641c9490d26c1928e88e99e2dc6da321aa1665f8ab1b6988e710b3742b00e0e34748290722650c6b8bf0db2e42fcc50bf26c38c898a53242acdd0a519626c6da3239c434558cb16144c674e92da4f49a898aaa226928749252cc3149ba0e0bf33d191ce216828619c636d7b19c18a55923276246898c321a2fc2fd052861b68c8829ae26e465310bf1c6294c91ba39c44c658c521648c45ce913b35c494bf11d4644d4dd1ce18642d0513538c4c4db0dd6330581)))))))
(br 177
(br 144
(k 8 28 0x2a66b86799630c2e54d2322948383b94e5dc989170c919e6bc1986b26e1ec419134ac9186597e1565b8b311347435c5b9231664748c8bf0ee4d8dd07d38c738db0cb1864c46d91729e21a8e8e305f8cb26d1313d21a6b88394323a628e70e720a2dd190d10b93a48394113130c7391920a1ae44ccb067936a7865a1a1866d85291316626d2b0d549444d170d738dab0569962ac898c924630d0b0cf12b26c42d0729a474618b90d72944a4bf2622cc30c2e50b3124d498a46464738558c31ae2650513538c53cdb0e32262948ea2ec08dd1e42b18e1b81f)
(br 87
(br 36
(k 7 24 0x41895a3ea18bf12641c55888a262cc9a89b09b3a4a08e323a36c8b8dd1ce22239d230e91ba344568a11b639cb71232b24c45f979292284c496124a2b4748dd1ce628598db1d24c4928e723a8c8828ab11d5048c8659925342dd230d724c8b8c31d239d0b)
(br 21
(k 8 24 0x22216e5a90711f4148e889a1a256c48b31422fc6485f91d276628959ba2224dc6e9051424c5431b618a57d1709b48c4ac718db25248c8e9491d22fd350a0996474629492e2284b093524629a558c31d28586595b166474918e92624345fa3227650c5f525252474a089d96e37429a618b347c284659361868b859943136958509b6136918888d515a3a4598db4d45049495322e4d48e92315630c74a1616e3246d9231d24345f931465c915513744ca090517e374234e322e1362fc9ba561426d84a4cb186648afa462622dc6a8bf252524568e91b69a83792320a2ac618e942c32c838b32463a4868bf2628cb6e106196958a3abe5acad89b14254ccd93b192276558bf1ba16a5f48f94717e324ad91d2864d46ea262cc504af97338c6d8598e313e4ac8c8db4dc2ad170b322647c61a46d58e7)
(k 6 17 0x226434718c916e36cc48bf0b91b6828749ba252106888e916636d4308ba829288884d96e918628dd2463445f90516636d351ce16e4146d90726245c73a3211d48c495111234146490d0c94648b8c31d239d0b)))
(br 3
(k 8 28 0x2825ac9785316e54c6a98645cc592309666c9295b0e72cc5589a98a4ac4146a9a532c32d1909898a4d426c94ad632ca1a2625650c658ab1ba30d0b1c617230cdb43c32c2d6879d250c9a9052224c439c65a321823784d8fa252958a2a1638c26c44ca71662164c9310c126220a6392b16654ccb06f38d4f12948c3048e9073222cc2cd3719e38c33cd7276444988629112323a52305c98235c65919284514bf4945145c9b61ce4a48e91118a56c3054303948c7190b1d26182dd0f24a5249493d29a4346e9191ce216828b334442c6d86da32324738b6a0a30c59c3ea224d43a52914548c42c9192929a464588a714236c7491a05ca1e928e32524146497a29e2e69193726233c738c32764ad1d0b91ae474988c31ce38c6da7a375410db22638c8fa2e1b81f)
(br 6
(k 1 0 0x0)
(br 27
(br 90
(k 8 28 0x1965388322657c9a8ab0cb42c6795310e2dc8e92313e2fc598e70c526242c919862321566b9131ba48c3d84997e33ca989f10e2dc5991d1ce16e21c4989f16654cc30cb1864745b8e726c2b09b1724eca988714e14e6b8b723a48c4f86b9861965f8e70e723a2acb33044146795f18a4d4a98ab1d220c4391108595644c869ae1d24d9231052fc4f9191112dc5988ca3a39c2fc6b90d16654c91986d286b8829721c46295f26a1964d9132a61ae374cf23221c2acb724627c8e8678889ae6188c8cb2fc7388e8e72cd810cf0931425285f14e21644cd70cb2fc4f92316e4744dc8f8e930c26e9d84fa464ac8e9361d2598e70618c917a535111aa4d4949232323a430cb71722942dc61a3a2fc504dd1ce19635c618ab23a8287396624a8a1861d2558b913e39d1713126a718db)
(k 8 27 0x2cc4a4e918635ca285ba324345f8e706a8a299e8990522e2fc3a4c3106358e306796b43c418b725e45ca986f1ae14e498a510f30c57ce31ec304738cf1ae24cad94517e38c9292322e12c304b38a117e39c9b4ec44c7194523220c6a94325e95848c5e8d543ca988d2524d49793117e33c649172564ec528c322235c2dce31174146e95619e3a49585ca4a2fc64895a0a4f44948295347c4ad0714544c415191114345145ba526585888c94a47424a5c96e5dc9d855a8a534918589a244c304cf0c13a46e847a0e434618e742c4d461847a2e1c46289b28a1828894314e464db))
(k 1 0 0x0))))))
(br 87
(br 189
(br 150
(k 7 19 0x2cc33cad1ba3549288897e2ac2fd230ab2dc20c3d88f1662ace90d511333c85a1a2164ad1720a19e464464a12c2504928b91455344ad071662821426494a34435ca6867a868286aa62658658255112fc8e9052823a45b8ab30c4d4374b724a718e711f24639cdb)
(k 8 23 0x13728227a5cd2922e4446d9531863a47190708699e8c88b8db47c30c7197d48c4448691944c2fc6d8e32aa504959232329886b8649662ac618e94743a4719ba19650c6b92b10d2cca99591362327489ba22252618db1c622e36d1f0b3282464618ac9c6918958ad2da4f4a091723236d311251292daaa90d27a45c6491944c24c5986b95633c9e8b71a13a442d051868e8718e9375a513b19e24a5588e98632c9791723e50c748499c623e838db0e34ac29a928e323a5052312515a2fc4952328294833d0b10b324658bf22648c4f8b926249519065aa6256498c31c6828718e9375811ce19e4748895b29a2568b8931364c46e86ea4641c474b30ad97e294988cf25645c598a1192474839251d21362845296124a2fc9e8c94643a4dd1ce8989b94123a166295191922a65586591a232325291534344985aa9a1aa2e5051ce20e2ac73a462523a4c342c44c4ad2326a3748290738c2cca18e736d45))
(k 8 29 0x49433d2923e23e8292f22e5dc6489dabe22291852a8216648c9d8c32a63a47191356444c2cccf0a535d1915526e45c6d92b2464653106ba1620e598c31d28e87193537442ca093123e44c54d111d24f432d0d1862225f8839c62825b8689554d43a5170cb3244348e88326e2fd1914d15630c838e34146d88990b1864ecad8ab13238c6da4615a3a4dd6942a6658d517a344498b725648c2d50723e1ec4749b0b728423a67966196618949232fc4955f12545c32cc90bf2aa86833d0b26a5ac538bf0d61ec9d86324635c42cc3156828899ba166374e914d26244c6e93d20e5b4928b7166718559b619e32c498b314225264867ada216af93d11345c868bba0a2fc6da32a28e7))
(br 54
(br 150
(k 1 0 0x0)
(br 225
(k 1 0 0x0)
(br 15
(k 1 0 0x0)
(br 207
(k 5 16 0x4a48594d16e48c8b8d51863a430d110b9504988898d71726586595638c63cdb)
(br 96
(k 7 27 0x4743750b18639c6a9072b648c45ce920a444658ab1c61726d88e90b18639c918d520e3a48291115636c718988d722665af6136434948a198639c658e90c34148886a91d1ce928ab0c336c32d171c611e2e4528cb1563a46e8c342c16626d1d1ae4d4349592623545f90d14a39c464cb20a444222a186891a2dc9190b30c558e30c336c4ac71a2e0d544c658b31ce92b4a1b85601d0f)
(br 135
(k 8 23 0x18e0d66187393627c478638f62263743da6a57c5b88e9661ae55889a3223231d2b0991d22ac6e8c342c53c9891332c4ad171c61866d86e158496ac2cc9286a9863a488919256186858a18a6a1648c6a8e91134c482911111132344c30ac4ad170b718aa086b86b856558a79b638c4c46b8b321a5249294d17226c899960618d60d65b84b2be62c35c7b18a5ecad81b96616606e8e8e72b64d831d1f2623546290d12623ca793720e56c8d04da26558738c946444c838b74ac48c344b31ba2dca68d51063a4478c342c31c31cd7226658e30c336c2b6ad99)
(br 237
(k 6 23 0x30c678d717221c5289b18a2dc2345ba3a1568289189319630c55a1637473a422264148388f14a7186b93123a8c96a36c373aa6f5ab)
(br 36
(k 6 18 0x4445290524623e4c45f8bd29a618c90cb46442c918a5142464afa261ae8e8dd1ce0cf4948e8e31ba5586391d1625c85614a4c4618d70c341426cbf0d72ac2f4b91712225051d1ba39c0766557)
(br 204
(k 8 20 0x48c1d4c309198e45d3b0c724c4d463a2618e444e30e318e4ec88ab61c643489a5618e658234c72ac6d82d48892b24633c4785616a558bf1b639c6e93618e32c688a11722fc749431ba2cc8396e11131c838db22e39c648c31ba192868b931426c324c721a2344f8b71414745c8e726236d190c71262c45b8830822546acb904c98e528e716628435c2ad131ce47821c89853276204468cb0c610e3d8561ac5088300e678298be28631cc30931663a4ad93e26d0b)
(k 8 30 0x9182fd211ce57c3a8d70dc31c6b8b915a2fc31c6e9269d86387111a7182cc638e32be30dab56c38c868b9226958234c72ac2264456d1ae0bf26e33c97b56a19961ce6d82d48888f6ac679230c72ac5f8db1ce3749b0c71962ac5c8bf1ba11d0ace32862cc8396e24a16e36c618d71ce4f46e90d192d58bd172628638899924145b8b91ce4c46da320d72ac528d120e32c258530d74bc3192116e1aca786391e18e3e8e70c72cc5082cc9088111a32c3193b2f610e3d8561ac5087d33c1ae2cdab27c2641bc9313e2aca091701c0ac5f0b3196418678b313e5349193b16e37452b9215639c6e97b2e416a3a4a0b566180d71bc7383f19e23c6e84f9662942d4cb6ac2b14217c03b9e26d0b))))))))))
(br 135
(br 21
(br 213
(br 51
(br 109
(k 3 3 0x26226c2ccc3)
(br 113
(k 1 0 0x0)
(br 99
(k 7 27 0x62a260d6618ab0cb18c259230c31ec32cb709198632c8b94f13544c2cc748cb1c4370371ce4d850cc316b2b6898bf11e4dc8f92924a57c5983b11126c659050cb18c4ec7b0e92dc30d231251963a4ab0cb22662b4a1262cc5c8c313622e658631ba1863d8b70e948c44c74956315210899861864d8cb22e196928630c31ec5b874a462463a4ab06b19662b021968c8678b34ac35c558dd19630d0b)
(br 149
(k 4 9 0x52899216498b716623c5f89b)
(k 8 23 0x11321639c6190d13632c42c918b91ba948e910b18682867a320ee50c4f8b32464ec7389791130c5b8618b3156a98748f626e3a447a1616e33c52a321b8658d72d647ca18b31ce54c9789f0f630c5b855a461ae54c748dd1868584f8e91569d8858c317e39c44ccb16e26c74885a0a2868684d8931d29d8678b74643766444ca18cb2462dc4f95f06313e2ccc30e71966291911942c32d4f0ab08733c538bf10b23a5989f0b330c7387491f1ba5b8aa9085f85599e30c6b8e70b332c32c630c31ec23c738b71624ec748c31ba85b020372cc4d8c31ce2dc30c59a4622642c618e711335d810b332c2a68990b4ec1968587b166318495131d2558f216e08744cc324a20a6b86b8b342c4785997e39c24c618ab286678618b3bb62cc5592510535c2dc61a1623c2ccbf1ce17e41ca199ecc89d9131d23148c8678c626e8588f11335c2ccbf1cec084d8b31dc44c599312221dccb30432d17)))))
(br 96
(k 7 20 0x9b1ac21aa1986494af8b72b645c598ab18a2869186189da0a252868e922256c5985b9561ce33d2522e1b85288e8b331c558bf09b3a46e8f61261362e46b8a50dd1909311a3149794316e1ec4da5615a2cc9b9232762f48e8c519e2aca68d11d237461a1629e2ac33d31226658e309b22e264db)
(k 8 23 0x7713635c26c8f14e21c5b86b8cb3061f4648762161389f17e196444858b730c7385c90d15639c479661864bc6792926a35c738b704ca26318748f64644dc598d11d237447a160c61dc5990b32c2e4658b714a4144da56d2819e9599626c5388716e22632c678c90ec2e42713e2fc4bc6590b16e618e713711e23a5590d2cd810b91ae26c5f88716e1964445b986374738858b926e47447966908db12327644c858e921a1969588991d1ae4d4988e749439c989131ae8c82892b0fa56c6e8ab166294631230f642c9b93b1ba4349a89b5ac30c6b9132161727494f25616e35c9a931494868e714726244ccb60453c4c9b625e24c4d8cb22242c4152b1d2222345191132ac53cdb1311ae39d254b42269d89b0c32cc4f8748f61d25592511332ca78a79b619644c6da561ae47461a16375211e432d171c631c37)))
(br 51
(br 109
(k 2 3 0x56cbb93b)
(br 113
(k 1 0 0x0)
(br 192
(k 8 20 0xcb2762f46b8c31ba4343151d0ee4d432c598c31d239d1312345c2cd2b0cb0d72ac6e8e91868588588e96643447861956262658658ee166b684d4b344c26c4f8e717aa18648bd12a264c50ab07614c8d08f45c2cc529072461ec558c620a26d2b0cb17230c738b71ba498f219e294648e746432c6789f2161d25b8c31ce21a2e4b30e723c42d0509b18633c5fa223545598228648c8b8cb1293a43a51120a24644d350cb46457ca987b286504888b75ac3442dccb20e23c4f8bd18c3a4ab11331444d2b0d72a648c6e8c342cc7)
(k 8 18 0x126608859ae1666788f13e2fc30426d0d30c2dd251ce1ae1ac3d89192644c42d3b2d626c35c86986638748859ae558648a51a22dc6a85f24a30c44ccf20e4c459996d286590b2464ad1706a9251ce2dc958cb0ad4644a4e90cb414354858c320a39c494cb1d219e35c73a3260835c8e96a30d110d72ac35c1ecc323e48c4d873a261ba2cd350cb4642dc38ad62261ec630e92ac44cc50711669588e8d71ba30d0b31d9910b18623ca18e717e44426ccb11d4a435d2b0c3414494ab0cf3a426c59a1a14a39d191e5db))))
(k 5 15 0x11324a534738d51d21368690522245c6589295636c7183d9432462dc558db1c642cc3)))
(br 36
(k 7 24 0x48c4ad2f2163548386099623a74852ac217a39d2511326268865a0a19630d110b524a3a4ab06b956344359530ab4ec2ad6b22e166858858f61aa2948893132c4c4888d516e42cc331c4f45e91d29a48d4111717e48c5985999e2269a8c513e26246859ab2166858608cf4ec374b70c14747386290d1a2618598e721632c7484da224148e88892930cc712b2ad9f19c718619b6cc92d)
(br 51
(br 109
(k 3 4 0x1724c4618e3)
(br 113
(k 1 0 0x0)
(br 99
(k 8 15 0x12642ca085c8d714a39cb30a522642c97a7614944d6b0e726c32d1712b2ac35c8990d30c4ec658e920a43430c6b26a3148c859a5625626c658d518a39d1312b11960c918dd18685bb612642c918438d714a39cb31132164bd3b09309344d6b0e726c32d1712b2ac4a48898625642c6b89192644c9d96b1361ae434c311314d4ec9889b32c30c85a2e2164ac918c32ac55694444a189d99611a7490d18a4642cd2b11d1d2494738cb1aa8989291d2a648c6e8c342d81)
(br 96
(k 7 22 0x149252464e095527a344bc9712c25049a93124a354828e71312526184d8989868889490b1ae2cc8b88f1964349582aa6a2fc989251aa196828e70552526186593118688b4a16642c618e712532c43461a76196464e910b41430c498bf445811250cb3a4ab)
(br 60
(k 7 16 0x8596633c4f93517e39c374b70bf12644c4ca76166918659111ce4d8928a79d24ac9195611e32d17131226618858d719e16e35c4d8a5172598e70e92224c46890d20a658888d513261855861a4641c528dd5ac2ac658c345c2cc929111aa1a45c8b71ba49b0217e39d19)
(k 8 24 0x12f21a39c6188b996584434d509b41c42c61a222227486190d172345050811928c89293b22641ca18cb0c34444a4e90b14ac3a4ab0c321a3445ca0a19e8cb3e19650c9592318644c8c85c9d243442ca795923a3744c88f1d294859a622565588991121616e929592323a47388590d2324f47499615630d05155a511324a3a4958cb0c31668690b07106a3e8838e953426c5c95a15a3553117a37429c5b8b112a2644395323a27c6b86496633c2e474956196b585c8b724c738868b930c37459907315c30cf17e30c598e716e3742cd230c31663d91913e2328586589b4ac3a4ab6ac192598cf12621a61861ad639c5346b91320e4c4cb12b2ad9f0cb0c353d1748420a5c93116639c5e8d718613650d0d1ba1668e86b8cf18632c73a2619e24c659291aa3a46e8c342d81))))))
(k 1 0 0x0))))
(br 21
(br 96
(k 1 0 0x0)
(br 213
(br 51
(br 99
(k 8 25 0x10b26a2dca093715a2cc35c6595617c3e891a2650c5c8bf099314434718d52842fc9b0e33242b4dd5142269185990e29421ca11ae11d4dd0b11134448cc308fa468b84c8ab4a44f4c90c943424c4accb1c636c5f8ab41444cdd6940c652889a6a1322cc8721645c3455f24a1d2a08b70c91566186d8d54c43885097220e6b8bf0bf3142fc9b1ba908898b31362e45f8db1ae8c81066188d1563a46591317235c9b8ad0e22fc6286b8c521a5085f93626235d190a52762b4688a122650c928b929e4c46b87117e17e6285f93626235d19605211bacc8e7)
(k 8 26 0xab8ad24a4f4af8bd23e45c7494123a1ae8c8899aa1865f8479362325c88c99217e1ae678cb41c474dd0c32264646e8b34342e45291d1ae26d3710b1ae30c4c91f15641d050c31ba718db11723a38c6b86aa163745f88ea262b426c5b8c317e3245ea2213630cd10a120e374b08d13a44c44c8899863748b8e92829485f89b16627c6da1a17250c3e8b72624d44da4a15621c5b88994a2e42e4db08f11c4d47125638c6b8598c31d24c4958e320e4354308d1562fc3b89f26e4d86d8e31862cc5f98a14a2825088d19248c5b8c342c6ea4214a33c6da323c8e7))
(br 27
(br 99
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 60
(k 8 23 0x599051c636c55862a2618a6b88392b1a24d474a1626c48cbf1054344748694217e6e8658899562cc44cc31424d4748dd14338c23aa098a1963153112f196868529b620e2225f936a28618ab20a3249e91f14236c918bf22e222719350d7196898dd0cb1b62cd0d0db3142cc678c3344474889d2968a69290cb4145b92f2be474bc8e90c92d657c6da0e1b69189197e1d232d4104f95a8888996b4343a4898b920a36c918cf14a8b89a8b120a30cd10b315645c4f8e9186858dd4842647187d1aa1c4a18b709948c509351369284f8a50d133c6b8a720a36d19)
(k 8 17 0x1d20c6718b32322dc6e90d23a33c6b84dd1320e4bc6b90532c4448e92f12648c5b93b22637461a1622635c648e316e26c8e9234ac42c5589496732c598e90d519e928a116e1ae3a48ba7637444c6e9c62162cc4da1ad28659171863a46e90d17e17a5988c8c51363a45e90d2da3751313516e23c4f90538c5046b8b926a1c4b88c321a5dc35cb11ba2050b5142626192b22e48c8388e96626a48c6b8c52565b44da2616e30c478cf1ae2944fa161ae2e44da323743746a9c6908db))))
(k 1 0 0x0)))
(br 51
(br 109
(k 3 5 0x16b11a414618e7)
(br 99
(k 8 21 0x1ae23e918cb20e44c8c8c90d52fc2ac61a0a19e869990c315632c7491919224a59874a9a33c49465a0e14a1ec67a5217235d0d0c326d8111317e3248c9050d532c294ab1d21d241485a8210b4746190514a4647488c9722323248919e24a32d0711326d810bf117464828cb24a284294ab1d20cb465416642b45294d1d21ec678c9132948898d713686b7a2266e8619c620e284928989563a4868bf23237432c5f8d71ba41d050dd3242dc619c6a28e7)
(br 140
(k 4 9 0x4a89f15a294474c920a2e44d8e7)
(k 8 24 0x42c598899861ae558dd1d209342c4d8dd18a868928b721a50c828c31964c426c6194d14a4745e8ab4442226590515630c8e8dd4a430c889d2a2842d3b14a35c5c8989861ae5e889a7a1868b91d11f32426c55581434132618d713e2ad370b91862ad050c319e434b69371aa4d48e8aa92542c6494118a2ac5b85c8c31568286591318a8ba8a3752107d1aa7181726594926235c9b88f11126c6e86496619e558618d738c444e94b44b47492531447c6e8e94a42fc4d8b3434e488892317e24671892a2623a5089e9921366e8658c312f524989251aa2ac35c619c622642d614b42545c8a119248d4111322247529085a822e4e90dd09333c6aa1ade9211250cb1372cd130c94444d8b922e11135cab11d3a449441cd738c48c5f8c94a42545ca0a26e3250d0e9375810c31964bc5691d1562dc9288b98a2264d8dd0ab3a432d1f0cb1c633d070c914259865a1a142504648dd1564dc9189f18685a8a3c8e7))))
(k 1 0 0x0))))
(br 51
(br 150
(k 6 18 0x5c8b313530c4d8e90e9314355250c32dc6e8e712b24a558738cb1aa868558c34142cc898529264ec8e89f16e39c618dd42c16e5989b1863a41a8d52524c46e8e21424946a9c617e39d19061ae64d48c8b734e314db)
(br 144
(k 8 24 0x29424cc31ae4ac5051d0bf1aa2cc678ad21a4746ba262ac6e8e710d17a5348e90716e8285590d15a2f4a689f23a2dc618dd42c3746a9c636c5ac618c920a434688b913b50c5f8d70bf31448c9b082a9e54c8b8bf1b6b69250e924641464a821c626e61aaa2c2554678d714223cb693744c27a618d124a2fc6285ca82186aa96d11353c2e5050c91b6528829ae1422fc9b0cb18635c4d8db4dd811234c432c29d1320e26c32ca124a504444ab14145c2fcc50c532432d0d13736c2ac9190542d450b918a2fd191ce37479)
(br 162
(k 8 23 0x9b24641c35cc31ba434474b30ad21a45c4451923a41c6a8dd1d2495131ce1a22e461907232475050599ae284618b11d239c5b89f1ba858828c31aa718db13125648c8e8b32163a436d1f15a20a838bf0b314e8985051d28434441cbf26c4c45f8c31a22e49289b1b69b85588d20e2fcc50c532417e678db4343a4859ba39c14a599051b639c62a323c88e8d71621364c9310992945394f065a163a43e91f142a085f9721568b85598617e6485fa1a1b634486935216828658db1d22845f8c924a8c8569ba39cc7)
(br 192
(k 8 19 0x1ae2ac8b907172374868cb1d239c30d050bb9961bc9a8b11ba24c618e942c41c41d051aa2e46e93124a32c748658e91ba445290ab2fc2845f8dd434738f214a19e598c920a39d1908599620c6a91116e30c4448c92b44c558619d220a276b293129a2648e9351ba9486590b226928e730441c898dd20a7188f92336c4dc749111c636c4dd1318620e226928d11c636c55a461d29486488e99e8c88989b43430c6d97210630c558db1c6828899ba39cc7)
(br 237
(k 1 0 0x0)
(br 42
(k 6 16 0x928e916e1d28e8cf0b530c304aa9252326b8599114c435c498c31aa828829ba16616664a1a39c2ac6188fa4644c65907232324464bf0cb126828e710b37433c73a1a6386091338c414db)
(k 8 24 0x24a4144d5712c25648e8a10c31aa988618989ae41c52a22196a08e90c51ae2dc8f8a124a4d45f89b2c23a4a08b899623a6e88991d2223a5291612624444da1a39c790659ae324828e74641867491320a2fc5586b99619241440a320c944cb30bf19e35d0d0cb16e2cd251ce6088889198644ce30e720a6d88c8c920a38c4d8db18615a2f44694d20e4ec598e31929184d97e1d2558888989562fc8391f2326b8559ba39cc712522248c828d523e19e838afac224aa0898996374748678d7192415190dd2265346189923a3a5290931863a4839110c344c33c8f1aa284648dd17e1d25585588f2cc35455a4a6085990b1962e46a89b434738829131ba718739b62262848c93719238c6d86798623a8287495626230c4d911216475411110ad2ac8c90d17e41c8f9ae2266e8e731d99)))))))
(k 8 28 0x11d22248c5ad1320e282bc8928de29c354bf0bf53c444d112323a44d170bf4a42850d0b31b68c8899861ae294499231c633c6aa0a17e6489a90b23a36c7488ea222fc4751316d6444c5732aa1d29485fa1a1a244cc30cf4640d45891129a41c6aa0a26a48c4688b9564f4888e91c61a26192922619e8c90d13d17a5348687d19e35483a0a1aa5fb4a26e48c828db25250c748e320e47c36d3111d28456488ada262aa895a9e0b7414b92261aa5f86da1a19e8c8aa76c22255874a464c45393d2261365f8d10bf53c505171252e43448998643433d1913b0a535c6191d19e41c71a0ac0838d1117e44c8b94f1410fa2b49889b19e36ca11864348c89194d21a38c678d520e82a8a21a64aae2166e8e7))))))))
(k 1 0 0x0)))))))),
(br 141
(br 96
(br 72
(br 180
(k 7 20 0x4ac6186ea8244c2dd4f111264434d10cb1b6628828db1c632c38a76059a1a5b8d11b62ac658e923e35c89a7a19e2fc7494d22237462955111434689364a42ac6794d2764346292924639d2513b20a20a94923292284718db22637473a8616e38d170bf23a374648b7166112828ad18a39c65829cad444374bd13d3a5351110cf44c989231ce36d1909da4a23a4ec649592e254c4fa821928690522239c6e8e914946454d2913545d0b)
(k 8 29 0x27c9b2222ac5b9551114d45285f97216e9889290621a6490b13753c4c8d122e2162fc494ab5046288e8e31d244c6891a10d324af98626230c689291d24d48ba4617e6b8618bf1262ac868db41414e899111724345e8d71b68c8dd1ce18632c718a120a36c4d4b313544c234ab29e2e45f91d0a11c623a5f9231d2444869361966488e9290c34348882f9b621a648ab1c64d4b70db31417a3189896e26c2fd1d156444718c5504474dd1ce2264446b8e720e36c868b920a8c8928c31061866b91121a2ac749191ba39c2aca699626a8ba16cc83e8b324a2b4294d120a2f4718db0cb35c4d45e8831924143e9861ae2f50b10b2328683e93211326c598e91c68e82fc9f15a284478c91a2389170888fa4348b8991a256426d1d1674ec5e8a51c65b85b8db3147384d9ba2160d74648e9363a46d8ad22638c559172342565b92913644ca19111d21365f93515629445ccb15a1427188c9ae16e628e729d81))
(br 60
(br 192
(k 7 26 0x15a44c284e315f3a45c81f49b2fc738db13520a39c8e89b30c474738c342c36c738a731426c598b117e314d71412163249195525e45c828a529a4d4949110f62ac61931135314689191c65b8a692523a1d435d0b18a44c2e8a10b71f4649191724145b48c9171929e86197a2685591d2262946b8c31d236c8d0d737444c3151d22e4148c8db17235d0d)
(br 42
(k 8 25 0x82a3a5b8cb2763448f8a51d238c6e86892544c33d1913e0fa19e4d8ab196494598e31725f8e71b61064649291d17a44c2f4b335c2da9291d2b244c5e88d1132ac7492319238c7398617e4c48c8db1ae8688e8cf27636c718c319224aaa91308d434295191292325c8d710706194a9e90d11a2f48ea0a3742dc5885f2a635c3b88f12a27c418ad23229c688ab1962cc718b92fc73b4a186262928e318a41c8988997e196948679ae324748e70d14145e8538bd0fa34492a322822b4b910722e2dc8c94926239c628e94f42cc448e71d227c6b8a51862c45e88d1024a46aa3a22e6e85392f22245c5c9051b64650d5a421a314858dd2dc898cb0f61a4528498de1966b8770d727c2ac898b30fa32cbf0b91922fc5591927644c52ad613235ccf05f91126c6593d10635cd10b9494474e31ce36c35c345252261dc5e91d20a324469231c63a4739861b616e61953246374748e345d21)
(br 27
(k 7 30 0x88a2626c8e8879d2434919071c62346e844c9b19e234118b31c61a4bf09b53c6d85e8b91424946a93525e50c988cf2524449d87b15630c918db14a38c468dd2dc444619131d2434929a22862cc6e8879362fcd71ce26235c528b91ce36c92a3215657d1706ba4a2e474867a32234688b710541c4150d19248c6e8e742c2cc2dcab12a2b4538d71ce36cc5)
(k 8 22 0x1964ec7186e8e32dc38c7b0931c632c871061c64785b8ab2e42dc9f105107474719312cc26c888cf19620cd1135232344928a718a2dc388c90462cc7197e39c6d826d4324a4745e9131666b835ca189f43c8588d16e3443b89295648c828e91c639cc310510f222414c30e23a4868e319237426c7495623c3449294f2762e4bf1b639c444868c32524ec6d8e326a2ac6e96e1861864d9ae1c62ac738db31435c5291317239c6d92546441c5c90522243464953246294748dd23239c61a16cc84d8a70c92cc989130f627c378770cb35c26426ca75ac35d2522e1ae264cf0b913e33c418d734429c688ab1964945997e39c44ce309936c50cb692326a3245b90b11a3a4718e730d21))))
(br 48
(br 210
(k 7 22 0xe30b31c68e8cb23223a5c85c9d21722dd050bf434474919352524448990522e2fc7490d276b586593221645c8ea4a23a2dc9f09f2323a4528ad22e29aa091d33c234528b717242c6e88320a688e709b1ba2fc8e9131666b84c9b609b21a47482a1e50c2892f26a1623a48d2462cc5590b19239cc3)
(br 192
(k 8 22 0x26230c8e93528632c6289b0c31d24ed0b11120a3456d10d2e438c4d8b920a36d371075542e4828c953c434bf0b31368c86491917e33c6892544c2fc829ae14231446883a0a26c8695517e136898678db4dc6485f8c34d42e45f91350c4ec7490d42c23467867a62295190cf16630cd761c7385f8e71ae6e8558c326a2648e89b12a23a30c8d1232862344d8e329438c738b931485898a321d230cbd09b17239cad0b737426c8ea1a1d2464a790d19e264688e744c26c5f8e716632c5ea4a0b930cb390b18a4645f92b2e654c898b335d0f)
(k 8 19 0x41c8e8ab192284474b921a5b42e4bf2aa192898679134644348c9ae23e4746b9194141a24d9411922845c96d1112fc2fd0d2aa18a3251313111144d190bf2326b8b68d723a465056f42fcdd1ce14a474619132aa434434c904ca4a434a11352268c8509ae1262ac6d9194145548e93b17e44c8688699227644ca11115b43251911123a2dc618b34c4464d70619ae475056f444c9b92323a30c6485f9174d457d6d0ab42c5dc98a321426b88e8d72328286e17e6e8e761c2349a911262286a7853cb74744c45c8a150420aa193516e6189a93123a5e46e8d11c42fc5b92b22236ca68e35ac26d0d0d523a20c5e8e74944d51708896e38c6b8e71b6628988e71b64345ca321ce2345e94d09b1666b8c31ba8589a867a3a3747490d20a39c718db10d26a38c5e8b730c2b48e8c52322ac748db2341aea08c342c414889a219638d1710b0de20c509171aa39d250dd0f)))
(br 27
(br 180
(k 7 19 0x11119e2769290719232c7490d20a1ae528e71c636c34448d250d14146490d1d238c898ab1ce6186e8db1ce5c8838c92ee1bc528bd19e2c46b85fa6a3a4738dd20a44471a3a18619e8e905276434748dd23239c94a162164d517)
(br 135
(k 8 27 0x7d2dc8c89b1d233c888d710532c738db1c615629c3e9191ce2984d8831924d43888130c4d5171191d232d0b0752226285c8d722647473a4a12632c5b91123235c738438e714e54c5b89f30c7182dd1d1d235c869432325983e8d717e16e538cb53c2dc8c9351ce35c71ad624a4647488f17a2dc558c91ce3750b1113146d86b8b91ba26d2b08f1b638d1769444caa8cf276504ac8379ae1728e86a97e24a2885e8fa1ae4c8a1a0a1d28589a99245c474b71ce21a324739051b6508858e921a4c4899431c636d4f081222628dd11326244473a32c68839430cb26c9a91918a42c748db1c6136284d708f14e2ac5b9312822e46509b2fc4d5250db1c68b8dd1ce908528b711e2cc5c9130c320c5f8ad1ba434739a216e36c688c31ba2fc8d)
(k 6 17 0x344599231d238c568418cb2842849b0c32ac628418b335c36cb90a52628c85389b24a1f46b94318a1924451944c6e8a08b72462265589f1ae2cc718cb20a5f8e7)))
(br 42
(k 7 22 0x1ae1064d4c323a324324b711d1ae5086da62106325130a11aa36cb9085a1e4348893712648c9891316e0a530c831aa38c599361964948595611d2464d88f1a2324828b92fc738738d122e6e85b8a51862f4588679d238c4f8db156468a09113142f46b8cf0de494738db2824c519)
(br 222
(br 180
(k 7 21 0x1355b49e9491a24941f5291d224a41473a3221a464979231a230c598cb1ce36d31088a261a25b95f192ac85b8db1ce6280a45b8e31bc9a8d720a18c468c517e324738dd1a44a4b9050abe2dc618c91ce4144694f1ba8e89892920a4746e8e31d2a08a491d25e4ec649051a241c868a51ba3a48c8c799e35a5ac9f2a648c7388ca528585b9231c642d17)
(br 210
(k 7 22 0x29c5853d15a3743e88d29e50c858d11d23144c48ea225b435c5b50523a38d4d2f20bf19e3a471a3a5b43e8e71a25e54910b192444828db43435c3254f1725e49193146426c8e8b917a3a471a8217e17e6a8ab106314919191ae2cc5e91710b32c718e749414e2c4498b314a47c71a1e4149a9130ea1c44f87728614142c3b93519248c8313221a3a48d15639cc3)
(k 8 28 0x4d45b861992234748950ca2166b8a0ada16e21a85a9e26a988ad0a50d123498a8616e3e88893620a1a2a08e326236ca10a52e4494ab13544c48cc509b37430e4d51d0d52829288d20a2cc628cb1c65f8e709b05241421c8317e474898d71054d41c4829351942dcab0e332441474a1639c39c718db20a42c6b9422226286b9ba1ae30c6d8e317e46a1e25250468874a762dc388538fa194a189dada4d44d92510d2844155515553c285310c32ac628598c31366b86d972142898989ba2be4348393729a324828b318a32c7197e39c172859292226248691d0ab2dc648a0a6a1365b4711351363446497e39c1ae9a8c921a294a10c32164750511131435cdd0869863446d8e91c62fc5591a87b3219229c988d124a2f4bc8d720a50519)))
(br 144
(k 7 18 0x26a1c423c59a164c442cc90c92dc4d5130292e444cab1311064749b14f2268c8898d719248c828ca16e6283e8b923235c688c920a5f8e71ba1ae33c4d9171c639c6d8528e720a32471a6a1562cc7196e14e504b90e2314a10d122e33c344a51b630c8d)
(k 8 29 0xc388d13e2b41c4a711e21a5b841a86194325310c914e554988652861bc5696d1f41b65294211a2dd4f074b0e4d8929563142ac6d9721866b86795f44c414dd09499e2526a907262324658e3166414bf1ce2621069a94f21a4ecc48b923a144c8888a862da8286196e1365584198a23a6486ba1639c35cdd0d114e2e4a09051ae53c3890b24a314a10d71b612a618e91c62fc8d43c42c7488d1c62b4478a70d12dc345410ca27a3e83ea8611a4d9252aa53c558c3a6214a508c50db2e430cd70a144c414dd092a2641c9b8cb19238c599052fc7384d4c327635c35d3108e0a28e85cb1243482827c8350c344b70b9314204710cf1ae414bf10d3247386b9ba226294739051ae5246e90b28435c5b8c31c62fc5591a87b3231a1ce8985ca9e4945e8d720a50519))))))))
(br 78
(br 180
(br 139
(k 5 18 0x2b4958b929e5cca991d1252dc869051b6234748e3192374918e7)
(k 8 27 0x838d523e5846793d24638c73ad63a423a35c6e9168285349aad6888898db2da35c73a1a21a445550e746416626c6d8e35acca8fa1ae465292621562dc44ccb1132ee599191b635c7394e2324448692913638c6da86232444748dd20e17e8985f8b71bc868e313736d4f14f09935c838e924639c67a162164ec2fc678ab4746592923e26c888e310b3a46ea8215a314409431263a45f8e30ab32c3788796e232474b910f1c43a4b111941c4748306b99e44c474b72840d742cb316e44d6109b2162dcd508e92943c83a6221630a838e348c33d0d0cf2469d8e74944348990525e5846d88990f18a88829ccb324ad86b8f626221a5b9431b69e8879111aa4d8599051622f44699e0c626ca512548c414e312920a474ab0cf049a4a26cb3276234528c9246858e730c2fc7489aa2210f444a49865348588c9ae10b494a120e29a868b91ba39cd1))
(br 135
(br 144
(k 7 19 0x9916e2ac6b83e8b926235cb318325e6591914f42c2f4589351aa9285c84996e48d6b1ce1a226c928cb2863145b8e72221966a90b246618e30b31866d8344cf14e27c4c8ab1ae141474979311ae5986b8b926229ca799646453d0b10b26a3552505299e48d6b1ce1326d8e311d1314d4738c911a3145b92522224a6a8a1a1648c71986ed8a78cb1b638d17)
(br 186
(br 72
(k 6 17 0x9d858a6286886a3a02eac8618de276c489191d4f46e85e90d26c5653525242c7488e95910b35cad8b91494c448ca12aa39d250cf0cf44c6b8e746436c658e31d246511)
(k 8 26 0x13523a142af96d1d24146e85f95614a5c897a32186648e71c636c46429c9b0e22e46d99624a50c495352f430c9d911156474749191ce324918dd42c4a4718991b632c6a8e72b426c50cc329e4ac5c8988c32cc4353b1ba5b8af92b0c332c7193545c30c928e31ce36c598bd21a35c5c98a21a474918bf11e5b46a8e91ba4142fcab1ce38c6d8618889366586e9721c6648598bf46424a589291aa5684d8e92864d4bd041a4a2ac749191ce324918dd42c2cc32cc325e46421a4bcc312c2354d0f633c8392310721c4bd3b1ba5b87485b9964ac71a2e098a22618e7226494688d70fa2e4c56f42cc444c3132344858e91ba25e8683894e2ac2cd191130ab2cc4f51d20e434479432326b85c9050e226ccb0509662944f87d0de21c6e8c639c718db082a0e4346d84595632c3789914e4ec618dd2dc32c8593545c39c618db1962cc4188f0be26c3e861a224346b8b931437))
(br 210
(br 27
(k 7 26 0x3d9ae4d8bf11e24c6a8ad1d22e45090d1ba3248289a89b2cc658438929ae3745ea161ae44c5ca3223215a4d91d10e48c829112be3a4ab0a10fa294418d513227c3793b10e374631ce23a2e48393b10e444529231ba30cb71c61726d8a08e92aa344b09192220cb30c8fa622e46b8e7226374c5)
(k 8 24 0x166679051a2374478b90a132c7490d222354648e71c636c324598cb13e38c538ab1aa5f86b90514e434598929322fc6a8e31962e43283295639c6498619e2ac5e905276474468c91ce30c6a9111d23750b10d232444ad092a6233c5292315b41c41d190f618626c558a52cc6e96e0c32dc4987b2464d4958dd1c68b88e91122e23a9e8889322628c898a4a2e43e92b1a26286888e9051565986799627c478e921a4446a8c90c916632c5389f156354bf1ce38c6d858852a2238c5984693232c264651ce2f45c8ab192618ac96d29e474738c320a354749111ba858928d513239c8895a19626c679230ab29c8392b0c32e46487b0ab14a30cb31ba5b853cb725638c9aa2e1862ac5f90d02e4645091f13644c6896117239c6b8dd31419))
(br 27
(k 7 19 0xe725219e858b71ba44c2944950b32c294a4a8623a30d310cf25648c8f8bf1962dc4750726c4a4d113b24624c5e8ab16e54cac91d15a888599d218650c65a1a2264d46492f22242c73a3238c2dc988e336c53c9588d26a8b85e8c31b639c648e31d22628c873a264346886194323251d110692e4c5)
(br 222
(k 7 21 0x4085bac2284589410b72e441cb6a9e14c4a47d28623a505310a544465c899432da53c5c8d51ce9285b8559962349a89b0f638cc309aa22434658e734430c9d9130a72349790d09b4745c8e709b1725085ca0a3884d9052866b8a691124a344b08b917a36c738e93143249892f22239d190c511a4ac918dd1c68b83d96d1435346797714a54c9192f276564829111d23750b)
(k 8 25 0x5f8d731232c6884fa3e4ac6e84749b49491888a863a44750d20a25244519065986318e71c636c26c8c89aa3a30cb387126e47c9594f2a64bc919051b650cb30cb1421ec9195922233c689191d239c6ea1623a24ab99933465acc195313248c438dd0b32949d85994e1bc434c32dc36c6590b1d2374918e345c36c6188e9662fc658bd232204508e915a29c35d6121a344344719472a621ca1919444504b931444c6b91d14a3747484d9724344c474911464738e31b623a1c44349b11a26a989590e3444a798624a4745c8cb2323a4738dd42c26c8c96d1aa50c4c9112b42ac4d9230cb30c4f88711e286538c90f615629461966374b70649964ac7193545c4744c86b91e41c5689b35a554868e923244c738d114326a888b931419))))))
(br 115
(k 1 0 0x0)
(br 110
(k 1 1 0x105)
(br 60
(br 192
(k 7 23 0x30c30d1f1aa4dc6d92923a3a48389b93217e918444c3344868a111d21a4dd2522e19230c8f8e327645c558a12523a5410bf25236c4187113630c9ba9e16e30d0b17217e284d70b317233c6b8c311d21a8591f26a828889130de1f45b8a50d7504414b910b49519)
(br 210
(k 6 20 0x6188724a4747489521a2b46894318a1f44ac8e9361566b85ba3214a4749b8d75b42ac33d1944c0dea79171b64744d8832264c45897221a1ae828e31b6464a111116e26c838d7172434bf)
(br 198
(k 8 22 0xa518638c3893511d31430d3113155421d371a220aa7861972246a18a091d26c186829ae16e354678c51c62ac6d9421864746bada1052e433d314643248c9071c64946ba2613630c678d121a21a9d94f17235cbf0a50632246190d12a2b468882a865b43889198a2764c49b1311f4414d713744c1aea08d124a43448cc32fc2dc858b311244c9896d136314b909b0cf44c5c8c51b63446b9422622e49186b9a2495190dc5045392f2763449b85fa2245c648db08d38ca1883867a265088ea16286528e9113142868b91ae0db2dc618e311a4d50511317a2e43e92546491)
(k 7 21 0x13d1d2434388c50fa18638c52a3a192989550cb4dc4754f2862824d8829ae2aab6898a3220a1a43a8b10de30c6d91724a26c629312e44c45c8db1ae508538b9232315130b30cf44c4f90d2322e46197e16e314568e924a3443894f2864341c4b90b9186858a093620a6b86b8b90fa38c6d8d528424a85ada0cb53c98a321aa1d28e91125289833d1320e4645c8c32fddb))))
(br 210
(br 95
(k 6 18 0x4944dd1d2c2534948a98cf4446489f10748c4444787d50441cb729e24a324a08b72469d88ea1a4646b85b91d41430cb9)
(k 8 23 0x13108335c35c5ba3a1ae6590d22e1063e8d10d129433d190d544c35c899192f419655986156314444e30bd44c8c8cf14a648509721421125c8d714a5644350b11a4d41c5191aa445051410e347459871a4623e5dd550c553c29492ae618a899431411d2434448710ca4d8418db1369b861ada1923e88991d28433d1910b0cb14a55855a326b8509720ba57c23430cb71c44c93523235488a0ade88e86198a48c688ab0c926a5285bae6262aa89aa6e14ea18710c342c50d4f0c91f40ca2244788d28641d0b14a3449890d35c0a46b93126c325191191865cc4493b1194dc478711623443e8d75b45c88c8829ae2e46d94220e2cc718d718657d130dc216928959c648c688e9142192285070494ab2e62349488942cd711743428486850a164d44aa0a156315131052e4314899052224c45c8b746581))
(br 144
(k 6 19 0x38c529921c68294326a186858718ca1d2b689eaaa14e435310db4dc434d70e31ae4d8328b72e42c46a84d9662165c93b22e38c919311b6324a10829ae8c8599191c632d130b726a44c9b96d18a4a4a091123241cbf)
(k 8 23 0x2262223147188f16624c5b97e4944d867a0e19685862935132584918cf3124f4948b720e42c4a99221638c6d9421865c88e93b26e6b8988a3a222166b8b925e48d190c945c162648bf4342dc47d3b07135c8695f23a2349a824d4f464918e341444c44d252d65644c8d113530c8391712548c4f4a515325e4f49592915f38c918ab1d28e85548723ab984690d2463245b9174ec30d0b1372daa7871911186474948e95045c82829aa16584949ae19e29e504cb14a2e4838d74642cc859072a629e8c8aca6a48c71a0ac086492b1d24746192923e34450d070c52fc4ed0d2aa24a3546488d1c630ca1a261924dc85a9e1865c8678c321a6b8434cf1ae42c5ca321ae256a793b22e21a6192f25248c7191d41575))))))))
(br 72
(br 140
(k 6 16 0x1ae29459886a6229e858829a222218cb70828a516e32cd110f4c4cf0c51312fc688cb50433c31468a62ad88989497a9282cd0b2e453d0714148c738db)
(br 115
(k 1 0 0x0)
(br 133
(k 6 26 0x2926b8a12be33d250de20c468c92464d423c83a3a54c30d0d14f50c97847a6e21a9d83d9560b935d290c31362245c907252324cb0bd4444d4a510f172748dd)
(br 154
(k 6 29 0x12502a88ea625f9772b61ec388871114b44788d17a26433cb344ca08888b313e29c419411426b8b116e1962226198a12b4c4889921ae978658c525e8f856a2e29a688e912522e9186192b276828dd)
(k 8 26 0x6a855a222b48388e97a294434b90bf4a4434b30b33a4979230c63441662c450a3a4ac9d92f2223447499e0c34445c8a120e434cb0c345c6e8c920a16d234899c636c23a4986d92f19e598e30e323424d3b15513d414c308292f2cc6186d8c31962fc6913105c8889b43c54c388de0e34c45c89b25e1c69588b9a22ce54d3b2460e31bcdb12532c474ada0ecb8ad88b9c63445992520a17e494ab8b92828e90724610ea98869075dc38c919364a4196b9a76186a3abe24a4acab0d124a48c8b8498b89668e8a52a624a7192f14f4ec88b125b80da618869963a49294e4dc449071112fc2dcb31b618636c5393216e4446d97a21e8989895a17a5c8dd0c9284c50b10e233c8388f17e2b45c8cb0c526c599252522f4d712d27a4c414e17e71a628884da6e1ae598599722629486199e17250898a4649461c6194f36c14a88a2637543)))))
(br 60
(br 192
(k 8 25 0x5d0174ab1d43288594a2fcb911126c285350d544c2e45091227abe8991ce324264898bf1924c49a96d1362844498a21e3145c91325414a82a320d130c388cf1ce36c5b8e314a17e6a8e92342345b88ba7a464598889a22847389e86ba3282859a1624235c9e9192264c4888bf5b42dcc90c911a628449131ce35c988a1172928fa18a23c5c8e92263545f9072463248b8e30d720e38c46a0a17258882a225e8598cb0b33a46a8bf172494628b71c641c294db0a548c7395a113314648cf0a741c9b86293622650892a462266a8e30e34448b8619d239c285050b31ae41cb892322e59ca3953222292909292ee4d49da168e84d8e937424c20c9b23a192538cb22639c929171b635d0d)
(br 42
(br 180
(k 8 22 0x33c4a4b30952fc494b11114c4444619ae09b2649e90d474132618cb21c1d24d888996528598a519e34491868962318a18b341418cbd0bf3747385586b99e32ca10e912d32c598bf1c64146e8e74d4234738e332439c8697220e4743450d2624449493b24a2ac6d89194a30c718dd2dc48c30d1d2622e4868db1ce6285c8cf2264c4919251ce36d190b323a54c5c8b72b23749a92f2520d12cc6ba4a1ae4186594f252444648bd13e2ac8c94324c35d3b2462942cce922e39c25a688d717a33c5288d1924148894330d0b)
(br 198
(k 8 24 0x6787118609343c234c32644485995a166438599061ae5586aa261d24f4988db1c6224a194a2aa2fc569961b629446a0a37418c8e8559aa38c6d8cb2840faa18dd2f422e658899863a45e8e320a9a8e707117a2946a9921aa5c89890d11e53c25e8797254c264930fa21c2cd1d12f30c718988d123411a4d8b92fc4c4c915f2ac6e96e22e474474e919638c5b8ad1ae2e4868a11b639cc50950872f45c93124a314738db4641726587d0c52cc5291d17a344828cf1054dcac91121a1252cc4990d20a5b86891a3242351911d48c33ce91ba39d0b)
(br 144
(k 7 23 0x9b33c344c316638c38d0521a48c4ece920e27a3a461a3a4c46d88296d0d14443792f1566b8888509aa35c538c317a2b4bf1052e46e8e70c332445c82813a764bc4391d1c630c38c6891a0cf26c5c97e12630c719070ca48c8e8d2262648ab1ba5b88e89b17236cb091f1ce374c50d70d72945c9311ce8c85b8929ae33c2cd0714a2b26588d23a4349792926a24a9d9231d23750b)
(k 8 25 0x889251b61b652905107474738e3131196598d511f11a294c30cb1662fd130af9664dc3892a16630cc917a1612cc388dd17e20c8992926e39cb914124a36c7398a2a6222619ae13633c35d0518644c9490d24a39c718b6882a9e44cb350c3a4295111c64148b8dd4d435c32ccf1b639d190ab20e434504d723a39c678d510d4449486ba323750b0b725627aa789d9c61b6988832223446290b25226c2852509915a2f46a8cf222294ab0d12fc648e90db46423c414cb0cb33c688832762b42b511162494618bf11a4c4629ae1d219e8c88d262494628d12fa2846493d44c42c9185fa4a4f4958a5226192989291c645c74871a224151d1ce1d245cdd0ad1662dcaa90517235c8c8db435a5))))
(br 27
(k 8 26 0xbf2ac0d142cd717a599130e220e1c4a7142166374ad10b0e92ac838d71064a44490d1aa1aa5092317e204469361ae28443a322b214e618d71b6628598599ae26c508cb20a354648e31b63e8558c316d26c718631ba354389621ae254898d10b14845694f18a45c3250d20e192479250b34646da620934c46e84121a23c4087d14241c568e325e2ac8c94f0d22f4b710d0c32fc2cc8890d35c41cc90a144c2853512538c6e8679d219e44844858a4a3a46e8e32f426cd509918635c988e31423747498a8e8618254cb2be319351121f45688d12648c8391d11d38c5e8c91d220e858569314646e94a15635c57c8c96e4bc9596b03154f4649b8532f43891f15a3a41664650b1ae32d2510529c8691311320a6a85b9a245c54cdb262282414c30a78d12cc4f85f0a64a486842cb324a8e91f11220c24ccb13630c42cd722616ea1861a624646da1e21a50cbf1ba5c8e7)
(br 144
(k 7 22 0x2f430cb110e26430ca71562b444ccb0cb286528e91ba20e2be8996d1962f4a790d25e324829662867183551314a30c74874a3a38c828dd4d43a46596d2e4234db1ce21e4149d8c311a48c71886a3a136838988b9186474918d217241c888e32fc1f4c90b92ac6e96e0cf50c8884d9866b8618e321a45c558cb1ae36c7398a20e282a791326239d190b31414944f8cf1a24348c9470b714aa792f2524d441ca4a3a24a9d9231ba3a50b)
(br 150
(k 7 21 0x11463cbd0dd2c4a682f1311c45584696d26e2f48390d24a6b88690e2522ac8299639c50ce31b614a50c18d050e948c6d96619e4447190522e375350d52e44d4c912b21a14a6d85c96630c929291c61c68e8a79ba4d4b711d11d4c47490d1b639cc508999e36c73a320e728e45c9a8cf14aac90728241441d1d1ae54c35d0d2e24ec888dd2524650b)
(k 8 25 0x6b913234598710874745f95926217e11a5e8fa1c69186b94209530c598bd1d22c45694a1aa33ca492b16641ca79590bf474748e310735c869360c357cb91ba10e30cc91ce25e48c494c323a38c4bc5c4cb1c634461a8217230c6f08693630c8e94f1c634894abe1864153b09b1865f89195617a648499ba5b84c441c9b474b090d142344748db1ce628a7888a6251c9a9a90835b497907246494738db46435c6e84c9663246588e94a5dc8b94725e4ec4749308e9665b95326a23a91891ab239c35cc342c10550d4d2ca17a4c5412262be8e88897e374aa93d1434a450d251251c62fc918e91ba9a8af97239c584c912522e444828e30e30d28e8929563246e96e13147448cab142584688e91b639cc509b19644c738db1ae868688a726248ca094f18a2e4928e71b68c8a1893252564bb8510be68ca78a10b71ae598c90d71ec6786ba321ae52864a0e54c918e91ce1d2618dd42d99))))))
(br 115
(k 1 0 0x0)
(br 36
(br 150
(br 27
(k 6 16 0x166679ae474648dd22620c7485984d99e24c898ab2fc44c6b91732c4c4898ab3142cc9293117a2c45291f1d2618558d728620c658a117e3748c972136718db)
(br 222
(k 7 19 0x1864c44487b20e44c53892a162ac678dd1d216e4c48989b2cc324e31b61362ac26c6ea3a2cc828b915a2264ed0d24a5f8888b92164951910b20a2948c88d0e2374314a12e62e48385299629c20c5993623c46423cb919629c30cc51ba31888a262b4d7)
(br 237
(k 7 23 0x628bd1312844d89893e5ac9d8d51a2166588c92b232c718db16e45c2cc7493b15b44c4c4d705127c7198618a26c3151318642c718e947438c599071b62ac6b94e1ba2cc718db1ae5685e85599e354648a709b32c1bcb715a2348e8469c6374a509b13742c508bf15644c629191b6374b9)
(br 195
(k 6 19 0x2c4748e314e2b49a8d70c332c2c4418a118c6e86e8e92ac234c91722622e5190d71868586b8cf2b24c4898ab2cc6d8618b320a3245588c94a4746e96e1ae1026192311226c2f90717236cc5)
(k 8 23 0x13226c468ad35c35cbd0b92dc6e9132223a4718db04d96e658374898a126c5c8d724a5f8528d715a44cd109b11a18c649250de2f4558d726a3a43550b30c1864ec4188926c5c90b25e35c4a90514236c6e8e214a35c989072168c83d85b986112a68b324641c6d8b931444c558b3125222314688b919e474898ad35c4453b13b1ba474b71231669891713122620c928d732c718db09b0bf234318c90b33144c4b71561bc9a8e921661b6e09b2cc35cbd1962c44986b97244c44c8d23a1565b858a622266486b90648c2dcdd0d719644c6e8b32fc718db03897e4143d8c91312dc314ab1131bc47d3509b42c74986c9842cb3085966678b727623a988831ba324898418b324644c538d11265f91709b22641c4c8d732c35c89931494718db07d2b244c5c8a51c653c8e93130d8d)))))
(br 135
(br 144
(k 8 24 0x988a523a2348993510e3a46d8e316616e5584d9ae0725c8af8a1a6244cb68d726a388a7a161ae4c5190bf11a57c9e87d23a5b4558b911d11a5b88e89b43426c5b8e926a234bd21626244d1963430c898d71562e4c513b26230c6b9130ba1ae30c631131864689a8d720e38d1d0bd0c52344486d9422c43a8951c435c5f8e31722dc62851192a68468c51364750d14342c44c98a32c387189b17235cad1ba17a2ac2acd72263546286512a17a56c918fa14a2e48319229a9885c9131ae4646da7a27a354a11131862947491a14a4ec5c8d72b44ac899071c642d590c31b6868dd0b72263a42acc31c642d1d76c1ae5e8d520e3a443931226314718db196324588b709530c30c528e92341c44d8d72b44150d1ba13644c858c31d237471a3a18a2cc85885912464838dd2e437)
(br 134
(k 3 7 0x1865b89b16636ca1919)
(br 110
(k 1 1 0xe9)
(br 86
(k 3 5 0xe31b62dc8c8d7)
(br 186
(k 8 22 0x2162165e88d20e36ca68c91c62fc6586896e4f45c8234a71423888892526a628be94d1722fcb686524a4f49b0a52da8c86889518a45cca94f1054ec748b0a4a24a898839721728c8aaa6222653c8b93b4f42fc9a8b7475b70c308d414719131d23449e92513516e8e846a861114c46ba32c68ad8b719e47c42cd11d224a6590724636c7183e93119244cb30b911a474c311f20e26c988e312aa6b0e14a4446197723e2be9894f2561728c8a7a7a4ec719131d20bf2f5250e32162dd1d6f41966182e4d7414688932464ac838e31d211a8c874a260fa285251312263546493b0c92953d12917e41c718e947437)
(k 8 18 0x1569893d11a29a9d86188d24a6b85b9722628c85c9311b641c71a9e27a898a094f2762fc928b119244cbd10b18a41c748e347429c314d714a4ec344992b232435ca11112c4354b917d44c1c4348b91321d2528b12da3248997a17e314838e91c62dd1d6f450c6294d10b30c468658659661c4628a114e6b83e96e23236c5891320e314b908d16e3a4388c547433c468d714220c6185f1c62cc9b0dc47c35d2518a36c6a83e9962dc35c9b2b220a958829a224a838e32263a4444444bf123314838b116e3a471a3a22641c325314658d))))))
(br 195
(br 144
(k 8 23 0x21a2b43e88326a20a5093718a2fc4d88d18617e8995f0bf4c42dc6d8cf26244d1911317e30c9d99220e918858c31c64c4468a52264a49aab2186504919172564148390d2163a471a3a192196618ab26244c30cc50ab35c32c6b9362e44948e90721a5f89891321a8c8a0849ada4a49d93715648caf95926a474468e3414190e90e3474538bf1664c45655526e53c4d846a262b432c898a52842dc529564646445f8a12322b4539ae0e22fc508c523245c6d9721b8dd)
(k 8 20 0x2343a4c31961b6a18828e210e9189dabe1428e88e96e1422acb911d26c474a1a2626a6485b9ba0ab35c618e91923750b0c313226c508b915635cc50b72264c4648cf4642ac5f89aa2626c2ad0b22e41c86846a322264649d99213644c6b9420c64746191f27648c7191941448c829ba2464749a8652aa44c4d855a1645c8390d08d46444c8c93b32448c9d9131ae508ac943216554b69112524d48ca0a282414dd6f4314564b927648c989190b953c1f44694244c44c6b8b92fc4ecc90bf2b450c618c922686867913186434748e347444c829ba2322845f90d26c376642225f90d09b286509371564d48581f4b90bf2f42850d2222348e92941430c5f98a2aa50d1310d18a2dc8599217e35c5c8db16e2b51912337575))
(br 144
(k 6 14 0x2cc234c31722dc5589a90b35c32cc9123192628839361c68983e88911a2846488992a20e44cc51562b450cd70c32e4bf14f0b7414679231b63249890d15a8c8dd)
(br 186
(k 6 19 0x598ad0889ae558cb08d1f448d4307d4c4aa89297220c32ca10d70d14147110726c1628890516e2b45c8ab2fc28430d233142fcaa8b32868983e8c516e42cc910709344c9190b1ae36c558ad46448cdd)
(k 8 25 0xd708d0ca2ad05106172509130b726c2e45090546426c418b72cc38cc911123223a8390d0b7414568b92fc474af9053742f4618b92464744dca51d23246ea1616e2265f8c911230c6b8b90ad17a8c8468ea186828918ad25471061a464648e9130b32ac508b93142ac464cb19e2c426c898ab1ae50c9d97e36c4d4829661562fc8e96e156a688999217e434828631922acc30b720a6e8828d70952ac8c88d1423246ea1619248c8e8839132fc6e8e209b4c46b91d172628444978db20a8c8ad2be4d4a69591194c49d88d2464742fc8e96e1562945b8d10c63a48992526a584719861422225f88711a4349b14120a6e835cab1422dc4691d1d23246ea1617e464649131a22b45088c9723747111d08335c618c917262b7a1a21c6648c515a44c325190b31866b88c9721721945588126a1f4469194142e46b94211a254559190c335c5c97e20a6e8444cf11341c8c8a116642c9b0dd99))))))
(br 42
(k 7 23 0x56c7490d20e2e45388326c598cb20a3245586598a196898e31b616e37418ccb1262cc7191350c1925b9071d23750b08d17a1f45089f21a2543d8c915a54c44c9318a20c828b31c62e4374ab2fc2345f859a2633c5c85991f1c64d5050991064943d83d97e23e5292319e38d0f0c52acc30ab19636c2accf4642543d8a50bd2ac6585984ca4a618418b326c5c84192f23c23c658c52623743d8c6186445131112b4d7)
(br 48
(br 222
(br 150
(k 6 14 0x4446793516e294949050a7474748529c636c2fc468c51723549a90b16e3a4559862268c854d1123e1968990b20e374868b324a464d7)
(br 210
(k 7 17 0x216314284d711a2dc919190c32a632c5b94313d41c9b9231c68285c91926230d550e344c2dc658239864ec559190de48cc91111c64d84d86b8f61626188f1962dc568d520e2e4bf08d09b2265f90719636c6b90622e414dd)
(k 8 22 0x4ec6b91d2622e45991313742c3449b2aa3a45f4a115a1ae6e84393113b2946e8d71962865c88f8cb16648c6498616e23a6e9361ae444c56042e4234d714248c2acc318a1864d8c913744c33cdd5d4474748619ae4186b8b322633c918e31723748397e136186828bf434216558bf22616e43a4a1863248e9072262b43e93d26a26c2ad251252e430c899ae1861f44d8b92fc505290a117e8682dca521624c918e341433c749ba22242c33c649412ac6b88393650c4d4a115a5b45048397e2222fd0d13b2162dc5589324638c9aa0a19e3a4dd6642ac8991d2163a49288311d35c3a4b90cb26c30c8397e1662fc85a1a26e32c6d8e315648d0509b3757561c35c42cb92263245588895a36d19)))
(br 192
(k 8 22 0x4dc629113124d4858889ae16e4d8918c541c2ad1312529a4f4bf09b17e86835cbf1723545287113633c44474a1641c6d9175b435c234c32164dc918e326a828434bf22636c918b92b642ca79551ae16e52a861ae414dd0ab0b72e4898ad19236d190c327629c328b32da53c568a110535c89856a3218a465311431b630c599722262cc6789318648c7495618638c9b09b1ae284478cb1aa2b4628b717241cbf0a717e2848c89f15636c6b9061d26eb4a222474688b30cb44c3a55520e20c2854310742c44c9b10b2825c85590b35c24c234679862e44d97e19e2fd0d0b70f642c499231c6828678e93742e48992327a36d1961c1a2989071b62ac958e31d244c2dd290c516e5c90b10b2628c8468c327a6b88391325238c7497a26241c679231ae92835d2520e44c748c91c68e8588bf1668685b8db1ae2ccad1053750f)
(br 237
(br 150
(br 219
(k 7 18 0x348dd0a144c9d8c90a11f45e88d0d727c5889d91356435ca70c318a1866b8dd4743746196e0e32c4628db0cb30c898d54c42dc475071aa38c6588f1921665089917a374a509196e36c6b8b32b41568288314236c9891917e374b9)
(k 8 26 0x2cc4d96d32a23c3a56b27644c2e4898cf18c26c5f16b29e38c8726a1baa08468db1c64ec6e913294414749a216650c829ae0f626c9a8e91662dcc313545c3a4ac90d0d7474838db31435c9ba160a62b6a78c304e2b48b86192a26442d6b25e1ba444989ae388989131ae8c85f8b916e48c8f8dd0c5474748a18b30cf166558832266b89d92f0a535ccb1b638c4746e88745c222988d7226688988b9166294648ab26a2268e8b721661b3220e374888e921a464828d519245c658e31b617e3748c96e1ba3a4869134ec35c6d9172765386e8db1c62fcaa8b322635d310b922635cd10b120a2e4528b31922ac3a53522e2dc85986c98679131ae928898889863a48f85b9663246592521a45c6e861a0a1d2558559231ba4bc498c909b32c631c636c30c6593124629c598a120e36cc517721a41c9d91d1ba858898d746587))
(br 144
(k 8 23 0x1722f49191d1c61566185caaa1864d8618ab35c3453127a20a1c68897e1565551313b0e34746b8b91661721723e9424f438c8397e26e988498d544d870c30ab48c658bf20a41862889ab21a4bb92b29e2dc8591d32453c898db46426c2c4c31562fc5988e8d7186628b914d0db5b4710b918617426d1d2dc2fc598c31622e42fc679051aa38c658db1c4348629ae11e558588a71c632c6313511a5285c8c30ba474b76c44950b0c927a8c84449b0c5324328ab17e1448285f8bd23a5b8378e227a508618db1563a47191a42c23519664226b68c32762269a883abe56444c719072342e4b72621ae262618e316e8e86d8e316e4949aa9a24a8586493d4658743c36c5b8d72462ccad09f1ae33c6d8bf232868dd)
(k 8 21 0x11d17230c558c53221f45f830d0535c48c9b11d2765088294f5542fc869231b653471a621261ae559371662225f89b11d48c7189893d23a2cc918ab30d930bf15635c830d52aa8987190d3242ac445371924f49291d17226c858859ae2928385b9072fc50c5f95f43454c618db1c62ac91a0ac3889886a6235c568c91568c8988d717e6e859846986314a789b9724c44ecbf0bf44c4148992350c30c74a1615648c8313721632c599ae23a4349b10527644c6b94223a2dcdd0c323a186558a11722166b93120e55435d1315a2225f8898bf4344dc658db15648c7193541435c749bac386790519244c918ab1b68c82da6ba0a4c4948b31c644c748898d7494494839131d232471a3a172324bea321b62dc598d72b435c829ba22e4c4979191b62cd0d43d99)))
(br 150
(k 8 28 0xb5a265049192b23a53c8f8dd16e414748858c919e8c8db22e38c44c6b92f18a36c5c88322e6589d93122635cd1111132194648d50de4d4558e916e42cc30ab12632c32c830a648c8e8649661968988c9131ba949171d21ae44d0d1b6262718658b914a2ac6a8b126a3a45b90b30db710b23a2e49a88d1261265b91911d1ae3186bb1660c4d89d97750c35ca690714aa785c91d65435c4490648c474aaa6221a8b8e31111ae32d130d7226688658b91622944f8cf1ae2dc378d51d24d485986375a509914a2b45090720a42c2fcb11b6186718859661622fcb90bd0de2cc510a71b63a44789915a2cc6511323a64842cd71d2558618b31922acb714320e918618b923a2cc6b90637444c6ba32c985c9131ae92838cc319e2646b8ab1d23745684d9663245c8cb0c320e4444391d14a374b71b60b935c618dd42c2cc5b90d1924745088d0be2fc838db3144c4898c946587)
(br 110
(k 2 2 0x898e9)
(br 144
(k 8 21 0x1c6618b318a2e42e54316d4c4414d71591ae5f89d9360c33551313b23a6489190717e126355131134d48b88b9922862f49a91d11a82b4a17e30c588a515632438c749072345c89d96e27a988468d7226628468e316e8e89a8b905c8de2545f93620c2f4650ba2ac6485e96e2264c4c514d0b726c748e314a4686293516e8eb4a87882850a4a858529052462fc98871a262625c85ba3a16e2cc6d8cb11e254651131d242cab1350992f4d708d23a4188e89924a1c4a10b71422fc5e8b31369e8898cb1c664b0e11a4f5190bf1b641c598d72b44ec9891323a35d0d)
(k 8 19 0x324c30ca2b44a8a10c344c44d310c52e430cd70ad20a8c88e8d727630c8988f29a464ab13618635c8291927a4345c8ad2fc2244d8c320e48c6b906126126559371665545f89b11d48c7189889312a48c5598611245c838b320c2ad130c521623ca78b73242fc9e90d1922b51964c4dc988e32564a45c91927644c9e8e90bd49436c8b8b343430c7190b16e8e85c9131ae568aa8bea0a5242f52522611a94874a7a4c44d45ba3a11a41d4d0bd11a2e49d8a129a4f49b1431362cd0d1131ae8c86d91713635cad6dd0f0d718652492846a5229ea68b69252e45353127a18a42c649131362cd0d12924a568618e316e8e86d9131ae8cb0e196444629352162cc719131d217a35d2511111a4f5310ab1863a46790714238c8288396e3251d06511a2e49e8831d22849b0b908d4c44c8db1668685c9131b62ad190bf1b641c6b8b32b5a5)))))))
(br 12
(k 7 22 0x1bc254ab0e92945093526216e4d85b91a20c648dd11d38c8986289b26244ccb09b22641c868932222e4828b323a2ac628e32fc2dc1ecb114a3a47186516644c3a4bd17213247c718934142dc4f8cf1aa16e658b91262948992f1c6878888e92acc30cb1922ac988bf13e4bc8892319e36d19061a161c45087d14a2346290d1ba2fc989190a117e30c6290d11144c378f623242d0710d1863749b06f32c538619722164448f1112b4d7)
(br 27
(k 6 15 0x3249d8cf0bd1bc5b867a0a2e433cab0b72344185291923e6d8468c920a3449d91d1d2166898649c62acc31ba20e2ac298ad11f30c41c898ab354718678b732c4797e0b32646588f136314468a10e22fc6e85ea0e2b4d7)
(br 192
(k 8 23 0x474468ab13735c3e86d9061c45c8c528617a20d191595542cc24c83a32314468e3286a788ca6244c29e618a53244d8628b70812c22246497a354688b113d0fa4349515a2e4bf0b91562c46287d11a264648ad1c644ca114120a6e817a6197e2cc5384c8e344c5685b94a42c226619562166b85f97221a4d85b8c917e8c88c8d71724348994216642ca98c314d4d4c188d0c333c9191d1c6828a08e9375870b726a314869310ab44c29a5f9051d24345e9231c6618748a542c2245f9722462e46d90b226a1841d2315a3a48693624a36c8594220a44d1915318614a1ed0517e26c8690715a284899ae306414dd5a4186528ab1424642fc8d2fa0fa648618ba11a4c8b69432e430c5c8c92dc234b114d27a234c51190b32ac628e317e324378b11d25e8194810cf504288592221323893111a324528b11d238d1d05c96e26c8c94343435c528b718a26cad1053750f)
(br 222
(br 150
(k 7 17 0x13632c599051c636c5b8b3859a9e564859351d22acb691330c2ccc52321112f4618cb1662b4389ae2224ec898d51c6374a511920a35c6d9131ba5c8868db18a324888c31a244c8c8d74c41c446858a6a18a5b86ea162951d)
(br 180
(k 6 17 0x32c598c514a2c45b85891111147c949051c63a4c30b6a4a4f49493618a8c8b909b10235c6187d11a2cc4c8b11925e888a6219638c5b8bf1ae48cad0b913644d0d1ba2821867491121a3149885f99214a5885b9ba38d1d)
(br 186
(k 8 21 0xa09ae1a229458a0a20a3e882a86554344589721c42ac830b9222434bf0b9314554479374c430d130c51c642ca092b324254648a51562b438d1310d50c48cc50c52e44dc859ae2da3444490d23a82b0e113004748d121a4d8988d715644c648ad464434898b91a245c928d72844f4899ba18620a6b89f16626c4a4829a211a4c88c89b28438cb113b18a3a48997a2322f4b908d0b741c748e34745644a53124645ca692527635cad11d37436c8b91d4350f)
(k 8 22 0x13b0b711a618599ae1ae3886b8fa50c35cc515a14ab688297214a4f5552262da415191412da2b68c8b728641d4f1234c448c9b09b0bd44c288d7282464828c915a2e4bf0b922642c6b94223a264749ba1864ec254bf26e494919311362168c88ca2617e5c88c93b0891326b8a52265e8314c3324444a693d20e4946a9171ae5689b9192223246b91343424c898ab1d248c648e318a8e85b8e9375870c31562fc29c8d1252dc30cc908d1ae628bea261c6588829720d2494618c51d22c45c8c92265e8988d71b64948b8b92b42dc8c94313644d0d1ba08d4c4a08e9312314888e34750f))))
(br 150
(br 195
(k 6 20 0x30c628d711217c7187d1962765386192a1d238c438bd1565888f99217e898989ba13244c6b96622626c5888d0e25089887d1ae568898d74642cc8993122e30c8f8c91b638c8e8dd29420c2dcb315645c448bf262374b9)
(k 8 21 0x13635c678d51922da2ac991a25aca089f16e2c4ac9170990d24ec6b8ab22638cc30891863a49193110e3246e8e316e8e8b68d720a36c6495928435c6192321645c828c925641c898d51c64746e94a16e20c508bf0b74748c8ad1b6374b90a19ae4742f94f1ba41c538889121326883492a44c344b30c323a5884d8dd21a444658d11ae36c554c3226465310d72da44cac94222635c928db1aa45cad0b32264c46d8c31aa26c7191d1ba528388c523226c858b324a374b96dc2166b92316e374234b1123564828c90990e92ac5889b13e48c7198620e2e2448dd2621f449a3a22635ca10319962ac5989b216464839131aa45c7191d1ba5285088397e36c568ab18a4c48c8dd2e593))
(br 144
(k 8 22 0x418c31563246295526e62ca789b9721c68993113735c4d88291318a254469111a2494bf13d2842f43254f22636d190ab18635c46855a3a09aaa85b8fa4f448c8326244c3146b9051725f8898cb1c645c8599226c35ca793127a8c85c86aa7a50b0e1562dc508711322c4898b909b1c63a46497a1ae44cc51131a236c718a11d24683e8b90b3314748e347435d0b1132628c8be8a4ada22635d3d24a2fad4861b3a2da5c86baaa16eac885a0a2344f5310cf2263a47193147447cbe88d20a32471a9acc89e9132b641c45d3120a4942f49e91918a41c989ae14a2ac6488d2161c4588e353430cb71251d2354b913120e38c74a3ac3a1e172294468bf23236c6b95a1862e4a189b18a1ae858db232868dd)
(br 204
(k 8 21 0x83246618ab15a2e46288293735ca1835ca50d11956d105554898b69054641568c8890cb3247194320ea7891a622464d8204bd1922cc869311a22c448c9515a2e4bf0e30fa4ec6b8832463248994222642c749ba18a1ae619232622fc4d86ba320e23547497223289829c5290229a348991662c49197a18638cc90b917e35cad11129e4ec6b91343435c828c321a324749231c68e8988b71d26eb0e0a530c598d117e3245086b9362c427a829722fa8986b925232166a78bf11a5b4588c92265e86292520e44c748c91c68e85b89b1ae36c5c95a216414dd0c3136314a19194350f)
(k 8 26 0x2f4678b71b638c65891986434468d111f2564dc344b30ab4ec9a8e318623491a0a17230d5512326c30d3113744c21a619130bd26c6b8b320a464568b92fc1f461961282464528bd16238cc91131b638c6b8cf1a24948b9420de4744189514e3245986511d2fc5689aa6217aa1882a9e0c32fd131052e42356d0e92ac23c898d13144348e9362265088390d17242c82a321422cc4d90b2221bc6193124a4348988335dd510529e2ac2cc619ae3244a51314217a92861a460fa4d889a322462fc92a6217244c838d74f44ec9b9191ae5688c8a11ae3244d9134344149a8d727a4dc4c8a50892ac918c91c63a51d6dc1d28e9ba2aa3242cd1315a16e528619555b4858b911d2265346793b2ac24a859ae2164a49a8d121a47446a0a11a2fc8693617244c6d8d746435c9d88d15636c9293522e44ca110537587))))))))))))))))
(br 69
(br 115
(k 1 0 0x0)
(br 135
(k 8 40 0x10b28256c9092d28e4d464a9e4bc918928e925e2d49a8c9314b30b35644485f2ce27c3b88326e1ec42ccf15a2b253cb59532b62950712344c3a54310534428648cb74ec2cc8c907226958859ba4348f82325999e9888992b11a2049a8c92764dc474d513e4a45591911e1aa56905172444bf01664a450a161f4378814949890d232234cf04618c8f93b29e5aca984c97a41c538b918a2fc42c8f15a44cd70274c59ae9292327613a9884c95654c5c8b7129434475130b7286494859aa6184c49b8811aa24d4329e2445f99b2b6434af8ad1722dc9489b31e5ac8b9772b216e1ae8292912616e61861a1a1ae3288294219e5f8ad17221a6a898a2e9d90713114a598c51311ae8c84c4a51724644154f166132564bb96b2766b8c5136958528c33243551332c3066595320e56c9191918a6d8e3)
(br 144
(br 109
(k 4 12 0x4bc8388326253c8b86f13554c61856a46246558e3)
(br 113
(k 5 17 0x9b9132462cc508b529a18a838a89aa22664889a2e1aa6186199624695898a8637423505)
(k 8 29 0x8c96630c928d50e92bc5b91d14e2b4628a12b22fca78d727617e8f8c90c32224ac5ba0a1865c88ea6222255891a2e374256a19071ba57c3788324a534568d52221668f93b43444430d0513b33c434b30a553c5686b94220a6a838a562fc6495910d2dc294b911126c6284150d46498897a0e1868b9960bd48c598ad1962e44389914a22226248c50c7d1723a45690d354138bd08f2cc21d371072228e8658a62464a96a18655832d3528432cc915515626c959312925b4438a723a4345e89914a3a42f5072340f68898a2468c891861a628b82645f9863255b111107554d71ba8985280ccb333c8889b0d71075ccbd162314498598a7a321c4408510f62c44c85594a27c678d10de2bc9d89b16a5b85991d48c2d4869860c52bc868b90be53c6889b24624caf8b344c41c6191a20e6a88c82fa824ece90b31ae2ac4091311e3545c8c52844bc679923750b)))
(br 150
(k 8 28 0x5f88f1d254c8c9112b64ec648c314a1d2408ab26e35494844a2e2325c8749ba186868619ae1174148c90d10550c5f8d726e26c4649b96d0be53c4889310626c538ad29a3542d51714a1ae828c917e8888c972186286869662565946194123e4953120e6583144c4d511e18a55a221864ec958a14942fd0d2522325688722e2e44c8d11252cc3446188f3a42cc511ba1aa838a50d529c262a19350a54646ec5c8c922445ca10472cc9b90732c2f4528c524a4dc4791d2322cc839ae8985cc629ae27c33caf0b330c588a50f608e5b86f11310d4ecd112518a91953052a2232483a6e12a33c4bcb32ac41c4746196e408a28ab1923148c87123a4343d9421661668397210735c18d43142344418b119211c5991e1366e8d542c1625e8710713245f8c307132c30c9b1114d4958dd24a718194af1862869893b1c648cdb)
(br 162
(br 109
(k 3 5 0x8289ea3245c618e3)
(br 113
(k 5 16 0x4445052327a2845a888a2e32c5e86aa9a26c3150720a20e4451d11150c444444bf286928dd)
(br 133
(k 7 28 0x1721664d8e94643a456d1915e4ec52a8244c419370ee57c3789f0e930c264979ae18a30d110bd17c4443a4b32241664a4b987d2aa464a98c335c4a99e2321ae929111622dd0711126e8689592f10735d050c50d741c8d1aa16e4946789526a4a4828891aa44d2306b87133ca10b332426cdd)
(k 8 34 0xc548c749864ec9795f2da23c648bf12629c56a224f4a48b719e1a255462a4a4c48c8b91122cc0ca4949882d09215c1997328653c5788f10647cb317235cada0e0e9444ab04d9662fc55a6e1d24942a24c4949662ad232329589da2e20a6e84652b20a2b48893b22e86828630c538531068294d47c5c89319e46450d370a54ac928a192b4344449b18a2fc414b715a25e6a88c9112be2b486a2e21a14a959921371922dd1923e598929534c44150732c2225f85f8f6224558a711e2b45c8d114a2aa6589296617a838619d21d223a6aa6e1110bf48cbd1a28c88c8c515a264438a714a3448d1112b62ac9e9552325c53114226224662919166648648c315a475171314342ac619ae37513))))
(br 168
(k 7 23 0x504c321616a38d4f0b524a8389292328453cbf12943442c8393d1c647c6190d19e36c978a117e48cadaaa2be444c911f2868286d9052924f45c88fa1a4a4988931a22ac8592b1d29d86d94325642d1912f24a17a32d1111f30c5f90d0cf4ac98867a0e2b4719ae2224a49a8e91292cc658ce85a9865b5250c53249893d20e22e444e321a8988590d12b41c9d911246314444e30bf0324c54d51144c6aa3a2163a4dd)
(k 8 26 0xb99530e94ecad865a862565f8a7a3e21a6b89b1ba41c8e8958bf10d32cb31051ae5587498623e8888f9172564c4464ab1aa3a49d8dd48c17a918a51d22642fcb30bf1ec2fcc511e29c4dc8712632c8b82fc9314a8c8748bd2ac5089891d232468468a127a2645988f196648619ae3742fd0d44c49414935cb533c5c88f12b2865b88caa624c4686ba5e57c33c5598618a91830d1144c35c5ba1a19e508869922468286793741c6a82ccc315e16a5b8cf3a46ea160d720e9895924647cb589a98632c9e9171ba414a792b032cc54c51338c45c2852318a41c9793d2da434db)))))))
(br 201
(br 159
(br 115
(k 1 0 0x0)
(br 168
(k 8 24 0x2acd713b32c5b8d12523a4478b320e41432c40a162520e944c9d9564d8749721966a88ca1a186294e30e9374564988d74dc48c4eccb1262cc988e31725f853d1116144ca993b11e4a4749371074c42349ba1a2326b891a0a0ad44c478e914e8b8559232c242c5c8d511d5649d93111e4a442c9d92345c74865a1a1868288993124620c82a6ee188b90538c3a4dd24448c464b936c131431410d242ccb16e30c4ed051194ac918e311736c414d71251231f45c97e374c1)
(br 186
(br 109
(k 1 1 0xb9)
(br 0
(k 8 25 0x19630c558e924a2162ad370cf4642e51d0de18626c5396e3749186190526a48cbf0c338c44c9195529e56445d25252464988d70bd4445654d0d74746e84dd132a650c9d8dd20a2fd0d0a51ba718898cf2622e46a91d11d35c6e9231113a432c4f8b1192869050c51964bc748b730c2946e9c6de8c21564dc8c95b16e4a4979532864ac91891a16186b58859a24ec3554111924633d170a1192838d710b1ae30c91a0a20a6e88991d24a719220988990b0b7414a18c51362268c88291a2be6788588f0ee33c4710528430cd70cb4dc6e92311319633cbf0c338cc1)
(k 8 25 0x15623e61883085a3230c6ba2648c6e86189b19635c599072fc2ac47cc310610b464618d744c2dd231ba18632c918b72565b45c8d720e5fb7a2164ec8388354c4648292350c286859231664985b86b13671848d3b21a374828b312b46483893056a3230c6e8989252325f8d716652513111246a98658c31d248c6ea1622632c85a862824f4929c64885551310b41c3151122e23e9a92915a4f4504b6a6225274888a4a10b32c888b746430d231ba22630c27cc90de37482a1a1662226b8dd47442c5c91d18635c4451308c996649231ba20a2cc4d8b91ba8693a2b253c4d96b2624746ba6e14130c9189311d2ccbf0c3136234529c618622e65883a163a44ad1315f49432c898b946430ce311d37444c928c316e54c588899c635c749051ba558718c319e918a190b2d657c91a6e11330c444cb24638c5997ede96a098c1)))
(br 21
(br 12
(k 5 19 0x42c6491328626c32d1926e26e6b9231ba13632cbf0c338cc10ab36ce49bd19c3086d)
(br 60
(br 109
(k 2 2 0x48d3b)
(br 144
(k 7 28 0x179256314a193123235c4dcd12a65048593b0fa24c4789f29e24a7187194e15653c988e314e4bc3d89f1bc26d230ab1ae2cc7197e1c6b585591919e8b89286ba223a471905216344c310b20a4646e8bf2e422630c85996276649411a247442cb30ab3a48690724641430ce326218a6b8dd0d746447450d11246504598c31724648397e2a874859a5642c719231ba30cb7)
(k 8 24 0x32c678b70cb45c988b11232be2dcc329254ca09291422cc8392b11142c48ce90c53246e8838d71ba828859371923745fa1a2624949a89b38c44430d2520a354838b725219e7486b9ba4c435c618b738c444cb11119630c719072fc2dc5c8d71ba86829d1324a4c4a7a322a83e84d9962e45886594a2266b8b72a650c8587494f28229c828bf24a59865a622762fc648cf23a4bca99231ba4989191d1d25ac9d90b20a6189a8618e24dc4d9c618644c5692524632c24a65865a322fc204d11ae1f5110d71ba9483e9d22262cc6b9191724c50d09b2d64ace36f426a889052b638cb58b91ae5b444d3b10749465d2b1071d26289492b43430c47ccb2564bc83a864642cc558c313e3750b1552d)))
(k 1 0 0x0)))
(br 78
(k 8 32 0x18638c5b8b3282414bb8b92761d26e84d8b72fca78a9a6235c4356d0c921648d1912b2464ec569131d23446e84d99e20c9b85096620e6b8a78d74642be899231c65f83216e156598a70f62e44188f9864c44bc88a7635c3148c9071ae9288592616e719221322b46a90511e4bc5b8e34d4232325131064ec529371722846b9961962622dd1120e3a43250d1315b4828959c623a30c528b920a5b4a693542c6b8dd10b2468c8584bf14e5046494d2d624c32d0b25654c9192f166234838d120a3746b88c98a24641cb71191ae9486e9d225627c58a1a24a234e3244790c319e534a99052be1a28592f2e64ac918dd50c4948e8e311d24a345132522946b8dd1d22aa3750d10d4142c2898d720a2f491a32186414b908393635c5c97e19630c718444cb1c634513252294748aaa1a2e46b8989ba4144c444ccf1ae8c832cc320a35cb68e31725fb7a5a89d93136d8d)
(br 90
(br 109
(k 1 0 0x0)
(br 144
(k 8 29 0x4d8618ee2e4298a112a20c59a2619e30c8fa761728c89d93e226478a70de1865b864a6216e8e84451335c1b5051ba226918558b32265847492520e32ccb94314f1bc41a5618a0932dd3b1ae2cc8c88328627c379235cc32c6ba6e2b626c598cb2fc1b444ccb1aa2b4e31131564a4a989f24a226748d111e4bc498a72822da6b8b32462dc9593123a41450caf88341c32c5350b25e4145c93123a35d0d1ba19633c6ba6e12532d1904d9aa1ac2b8650a2224508a71624dc478ad20e33c9592316e19e658931662e4bf0479564149791d38c55)
(br 150
(k 8 25 0xe924a464b58cf11a35c9d8932a650c5b92b20a47419e888b742c2948f8b113e29c4990520e4ac831252e43792311311132cbf11326a4c4a08b92a64a42e5171262dc1bd0b20a4bc919862464ace30688d7444718b925e37450d250c316e6286590b2268386ea5222274832cc325e35c5f8b343432c6b90727a54c7496d29223c8f929172414858dd19e4ac598508dd38c44ca1a4a0d530c978d7166868c219e2ac6b8c916e8c8320748cf1ae8991d444a0889a7664495888a162cc41d711424144445b9a125e29c6b8b0ada2e50d0889969888e8c316e718648cf15a8c8234c324624c718b32fc2e46b91334455)
(k 7 22 0x1928993129241c9e91d16635c9594325242c6e8859113a4345051551ae3145c9311ba8688e93520a41c5b89b2fc19653d131ae4c5370ad1ae32c5b93117248d1911719e4ec9585ba1637432ce906596e27c588c91668685ca0a1bc918444cb2fc554a19411d22fc9190530c2946189b38dbd0e325632c8694316624a41d1314148c284a0a16216b88ac9d213126e8990b24629474a2219233c2f4d71724c51909b11e2e44f9191ae2cc8292334455))))
(br 72
(k 8 25 0x8c9231422b4494bf25e17e6a95311e2dc598d120e3a430c2dd1943416e8c8bf2e44ecd709b38c20c558c31c6828719ba2164348993129e38c829234dc52416292a2233c979192164ac5b8b31a235c345050cb1ae838858d719248d291ba1ba7489d9132168688288d38c79119192374918439564143a49f0d1a4a5f86892514c3468994f1bc42c749432463445296e256988659ae2565386794120a48c8fa2e136444628919322dc858e930c1865b9c60085c93136c53c749252322fc9792923e434ca8d111342ca996b282414474a08d11ae4c4b310b24c3a52311329c44c6290b1d227c9191f45c2228990b2464d48f91d1d26186191720e7189d93136d2d)
(k 8 22 0x55892a262cca490b1072dc499310bf32c32d290c33a435cdd1370e260c9a9c61924146b8dd43433c6b9311a24951911321630c6592512518642c918d712654c6aa22232375291d222642c598b920a35d0d1251aa71a5a10d474345132761f45f85fa4a4c42acd729e45c538748b6a4a314978b720a344c312510d4748b98b29e50c539310cf44c6b8d610e156af8a712b53caa95304192a618b91112fc349311ae4dc8c9961962ac6b89b38d2113b0666d88e888a264bc598d718648ca993111e22642c91a6e24a95862992216948619d23744646b8dd41429e8c8c91ba2fd0d10512f2349a89b38c2fc619131962b4929231252322fc688d70fa8888c8dd4a41f4e910b1964646289f1732dc378bf43448c959c6968a193136dbd))))))))
(br 21
(br 135
(br 90
(br 109
(k 1 0 0x0)
(br 113
(k 1 0 0x0)
(br 115
(k 1 0 0x0)
(br 42
(k 7 18 0x2162266b8559862fc4d86b8c35ac5651127619e4f953062986918b70b33a44a4919374143145b89b1968684d4cf28648c4d4919862dc30c748b91ba53c9194312621d3b12327c8c8a1a1627642cd748432ca7a2e0b932c9196b292494838c511a3246a8b11362dd2b)
(br 222
(k 8 20 0xab35c44cc319e32c44c85a8625286849ad647c63c868e94ec30d172a61aa2c42cccf4ac918a991d24630cb70c31665f88984da4a464a19112a6156918b590b24c5b85b9d22a62628ea7629e8b88ca561424f468a0a11a2168e91116e24c4d96b12915691849a762468b885aa627a95868a0a22674b1a1724ec8991d1561962e48e8dd186858858ab48c1f4e94b444c4da1a3c86b8cb22650c8f9472764d4b584996e45ca989f11333c918859132462944989f16e6189d8cb434324499132462c44689b4ac2cc659192fc6d)
(k 8 20 0x1362fc6592f14e23c5b85592318ca78658ee1968b855aa62266b86ba3219e598a98d71962cd430931362dc918b34ac474ac8932a627c749231868585992321632c54d4f2622166b88992321653c7489f2829d86590b276a186b8b71662e4479a21263a49d91d2a650c918c310741426c65a1a29e2cc6b8858ab30c42c898b727665b4a1663a46b88998621659ccb1134352d0cb1864d48c8c513e54c4650b11e48c32cb713b53c32c599a2908c218a42c9b90714e2dca787719e24d6b0d50b932c9197e27629d170b711e4c43d8a71ae2fc2945c96644c9189b4ac19))))))
(br 96
(br 109
(k 3 4 0x1c62e48b899)
(br 113
(k 1 0 0x0)
(br 149
(k 4 9 0x19e528a70933245c8b70b72cc588d5)
(br 139
(k 2 2 0x8588f)
(br 54
(k 6 19 0x6b93614c3186898623c41c931ce2fc558cb0ab31448cb709b1962ac7392f56c41c9a8ab54c33c73a3224a59865868a7627c5995b1cea18659372324749d8dd1d248d0b)
(br 60
(k 8 24 0xb324a42ca093b1a227ca990524639c42cb711329c1aaa188d21627c5b98643456cb5897a76584828cb1d243488873a321962cc73a8611e1ae5992f24685b1a24644c4c94123a2946b90b1134947381f4cb1ae344c329e90851cb59590f68997319656c26c65a8623a9d882a1a186a9835cb318648ca99591ba3a50b1290d51ce9293123e4bc24d4113e1bc42d230d74ecb888291115a6884eccb29c4150d2a60fa50c8589f11a2dc828d530d996f4b48c792924a56c9b8d511e50c5dda331611e858a193728e39c3d96624a30d2f0c3126b588593e48c44c918e91964ec4f9560d72cc8988996b30c1bc619562164dccb1411869d89d91329d8d21a1561a2678b713e35c3446b92530c7388989b19639c619669084d8ab53c32c559231dc53c918c354c55)
(br 48
(k 6 30 0x27c46871126374a390726e4f4ba99b2d62dc6287731e59c474e920a56c8c9352464942fc928c3196899530cb42c3a48e9232164ecab0d715f44c8f93128630c7396613632d0d)
(br 42
(k 6 18 0x31cc78b318a59c41a2642c44d370d6226ad86baa61668f8a70e72b6a185f8c31ce2dcb989313650d4f1410a70f64c51324642c4ca76216216a193711e47ccb)
(br 12
(k 7 16 0x44c748cb13644492873a323142226591350c35c528c317a37474a1612544c749110e7464628658b31cea188e8d718648c6ea16d288986ba7642ca19190b347c97894a4623a44c6b8c314eb38b3a9e1ce2cc918ee16642c61aa619239c74a92ba84d8cb4342dc558c31ce35c444cb1664646283d8cb226a192511942d21)
(k 8 20 0x56c5e50b28621665865a9e216a083ea761bc50d2309b0831bc5b89f17e9a844cab2161ac3d8b359c48d53055a3ab58929232764988994e0e226ca395311a2dc8598627632d0d061a865ac4d9231262ac42ce90e918639d491252824a442ce92c241488888a862b6988898934ec010cf21639c6ba321434448590532c50d0d63449442cc327626c2e4ab18a32c74891a221ae23a8991f15a8c862a1a216a98618cb17239c5990550c2ac8989914e494a191126217a9a9232e2246a096b0e919629c932a627653c3889b11a4146a92328e54cc31134344d4b58b69362dc5995b1963148c8ad8cb50ca98598d71868584751343575095bd))))))))))
(br 109
(k 4 9 0x196619050c32cc3183c956464468e3)
(br 113
(k 1 0 0x0)
(br 60
(br 115
(k 1 0 0x0)
(br 42
(k 6 16 0xc51361a2618cb17229c478918cb1665f88f93e35c26c60ccb216a1865a6221644ca98889863a53b13d2a64c4868dd2dc1ae5989b2d648c5f91324a4652b0dd17227c3d91d18648d17)
(k 8 22 0x374599190ab48c898e91412e44a52b0d14ec42cb69591ba8285f8d71ba41c5994f22645d1d13119645d0d0b719648c89889a9e4d46b85b98619698885aa62629586aa861ae9d89d96224a6889a8c32162ad050ab11942c919592a641c74a2216632c8ba1ac688e8c324617a8c8d52a64ac5b92912923e41d0511d4ec584e91251a2464838e944444c8ba1a968898b321635c26d2b26229433d6b29e45c494889862b24ec8b90729e4c4cb13b2624746787b1ba48c6196e90859d250ab48c4951329217274885a2e54c9593b10b12935c888dd41442c7490716644c8ba3a26232c8ba1a1965049191311353c9a8859862c46888ca622166b891a862629595327619635c838dd4142ac9b89f2e250c408d52b245ca9a2216632c8ba1ac684150b24a53c9d9110cb4c4919131d2226868858e917e8e8658d520a444678a52a62dcc34b5bd)))
(br 51
(br 42
(k 6 16 0x2ac65859a1627c42c930e71966886ba8254c3d885a46226b58888d130c5b8619131964d8858cf1aa2c52b0dd1724744387b24630d17)
(br 12
(k 8 21 0x26442c9313e21c1dcab0cb262898a191329c42c659a225632c8287d1aa4d4739065ac54c49a761d29186a9862224d89589b1ba48cb708693611a899191d223c8384dab6246b58c50d532c30d5312318c2349d89b246258598e91ec2ccb705b9969585591d22e4ac9d8c32463750b6941421ad130ee48c3d91f17e23c598928c32223550b16e2169585c8d728665891936b483d92b2464d465892abe2226196b12542c4449b0ab1666289589b246374b708f45d21)
(k 8 25 0x11921650c358bf11e2169592313e2342e4438dd14e498748f61aa6188692b2dc4749b09596632c558659ae1ce5c96b0f6216918889862162cc658e22565b86191126c6109513227c4986914a2c4a991729e50432cd110b2343d885a465ac32d2b1721963886a91130c2f49b12b13648c6196e3684dd0b2263a45ac858ab49442c7b1354144d86a9862868684d96e22632c4d91114e35c68a3218632d311131261265292313695b1a1964d4a189f2161964988d2a61569186b8b321c3a47b1725ac354c30cb4c44ecb711d26c56c9d9431865ac24a598c342c32d170e91eca985f8e948c4ecb711d26d7509b2162ac659051411d22fd3b0935ac44ca706aa262e4498e71369286a91130c50d0d08f45c6d0b72323144689b4adbd)))
(k 6 13 0x494658930f62ac32c6889342c50c8589b504a985590b48c47c6b899226354c30b716632d0d08f45c35c8989324626d2b)))))))
(br 115
(k 1 0 0x0)
(br 144
(br 99
(k 7 21 0xc91564746b9411b61929d88e93b48c4755f0ab30c5c88e8d71c630d0508d2261aa9b855a3226e5088ca9e30c504719922e420c558b31b638c61a0ad28658db0ca38c599550d72aca18c513644c98898a322e433c858d72262b47194218638cc9154156898cb1662e4bf19c6e89d)
(br 60
(k 8 29 0xc319e48c26d672b6898e922e434a990525613e858dd13717e598858c328618cd70c3286718b694353c26c710d71866285393b1ae4145f9071ba256918fa17e53d191131864348c8b314d35d310dd2dc6d8858ad15f5549e91925e2dc6191720e4c430cdb2461134d4e91ba5284ec8991742c959431061c49b8db10d26c2f4c51174c46e8bf2e42cc5f8c32223a45b94f22e4d44c4e31ba8e826e67a261f442ca9889a866b89ba4a5aca791d26247c2ace909b38c649231ba1ba468558b319638c5c97e26e23c5c94f2626882ac5c8c911a1f5131d2504a990525e3447192330c33c4c8c913e86833ccb1d2474988dd1c68b85e8c918629cc513119e35c5e90529e434468bf46432c598e915638c918c31ba5b8918c336c55)
(br 109
(k 3 5 0x19c8d142608ab)
(br 90
(br 95
(k 6 29 0x89a625348c8dd19e5fca7937112304838ad14262cad96725650c6589312b38c24c8f14e1dc5c88693e35c38cb3)
(br 42
(k 7 20 0x6b8c329e13544c30d054ec474b312641c978358cf1963a45c91342c44c6a8a712656ca791f1963b8658a51863a51713b13b57d430d70cf32d3711323c4ec8593e48c3748396e1ae1dc6494f1ba2348e8b119e23a5b9234ac22e65a622462ac61943166414e3)
(k 8 21 0x83864a26222618e91aa14a478a724614e5b94f10b22e5649888f29e4eccb0d51962dc619c61170a533c4da2650c498b325e54c4f42ac9f14a24c4689b216619230dd2dc32d4f0cb246988838b31ba8e8918ab1867184d8cb24638c9da6e368678b30cb2dc8c90518a50c859231c6958444c30ad35c35d3714e48c4785396e53c2868993b1ae4dc4794f32c33c4d8a716e48d2b1171ba50c9590511e7193a28635c598ab1263743546589333c3751d0b323a1f45298648c29c8396e0dd4ed4f08b99648c59a6212326ca18c311a7188588f1362b44a8891a2284b911110b33c33cc31d23549188f14f2dc538a19172262265293720e4c4cb0918fa3543789f096254619c63086b8cf16e2524d85b94e0de719234ac19)))
(k 7 26 0xc930c2a9231a22b4628cb23e50c3254f11328430d050552e42cd3705ca9e8c8918c34c41962a8b90e226c9b88d23e48c5b8e94ec20c20d051866b8dd0559aa324588cf16e27c5997e14e45ca08bf1ae719823382dc4f8a7216608931ae374648508c913633cb315618235c5c89b0d24c45b9371aa504cb064a1a4949e89b1562e4918c51d24c4c3053a2632c928c32fc30ca08a726253ce33b636861)))))
(br 150
(br 90
(k 7 19 0x33c44cd716e26e19e59a161aea19312462765f86b9720d74942fcd521a2cc978b71d2618678a18ab494828509725c44ec5b9434344449b0fa41c23e619ae2225289da6219e42ca19311ae24c8391f1362e5191a32565f85650b2569b99611a47426d0720a718db)
(k 8 24 0x23c598a9a164ac3e8931aa1ba648ac9a24c45c8858b31ae29c5691f29e24a628b710b464989960cb44c598d726c33c6b93b14e27d43113156918918889962cc6b97e13b45c3152317e3248590530c4746e94926e35c9289b38c4ac919b61965348c8bf19e29e8e92316e4a46a93b2862164742ccd718648c55a0a2e242c659231aa4a49a8b713e45ca9a220fa474659d20d142c978d51375ac8b92529e1bca994317e8689596b1ae5046a9251367185992336dbd14d0c34448e92f28624c658929662224f8b09d254c4ec355251d28b8b70b74c46e89291947c8288e8bf1724c4658d741c2cc4d94f1ae8685b92f20e45c599051aa718378b317e33c5287714e1c633cd72329589d9b62a8374cf1a2494a088596e2ac9885991335c5385997e1aa2b45ba4645c29c9d8991d22dcc31170cf44cbb89e94a30c59850a8621a8294d15f47c355310b741c2cc92a6e2fccb12320a41ce312336caf))
(br 168
(br 87
(br 180
(k 6 19 0x8321635c8988e9921ae8288990b1926187491a226a18749131a29d86197e27644ca10c548c50c918b71aa2c45e9360cf32c48d0b4dc41444c8d38c48cdb0e337423a4f5132a648c4753b2624146d88e9c6374ab)
(br 90
(k 6 17 0x57d0b10b33c53cb726241433d3b1922269b89ba86374918bf0b31d26184dd1322e4ac5586aa4a4d44354d0cf35c9889ea322224dc82919174cb10720a718db)
(br 110
(k 2 3 0x44c748d1)
(br 0
(k 8 19 0x12313213b52486a0a20caa8619132fc4ed4f1234dc48cd1056a46928569051b65088588ea464ec828949a223a648e9172a084d8cb1424145f87495648c988db46427a65865a222dc618d529a4c4958e90ab106474a6a4a2322fc498b32b420c59913186868918c32567188c9b60c88290d23a26c598ab2624ac748a183e8bd15a9491f25e48c98a3222648c5f92b20e2cc8594d21a9289590b24644d3714114e718508ab36c49032a762345f9370654944dd4f1051d22fc4a88d504aa87d0bf4c44c45f8834642cc658db28441c6594d17e234919922322fcb90bf20a6b98225223a4ec6d8e341418a8ea46554434558c344c2ad3117219656c559311664948397e282414c908ea2650c85923075344988db46431)
(k 7 21 0x23e48c5f8b119242c898a7a0e2b44c9291d234444d2511d4345c8478a70a71c42985d0ea3444a8db15a8c8649191262ac8e90715f2cc9d8e91b611a858a09c643447432d3b1b62ad0513117e5c88c9051c620cd70644ec95892a4636c444ab1052f41690b226106aa84492320a4681688ea46328989920ca4146488d2aa36c538e91345689491d43432c4989b17e2e42f4ab21a3446da322a82cd0b14344c6d94225650c91886a2638d37)))))
(br 90
(k 8 26 0x32c4dd0b28e30ca9889a761924ed1713b4346e8b98c34144dd432461365b88e889ad671833c61a26216599531131667492316e4c46e89190b1968388c9352468284189d99644d0d10b2e648d4317326e48c529c6368719232265f8478b717e33c8591d10b24c33cb319238d2b030d1f2529d9592aa24c5992f13b42c838a512914a4745ea262269186a97226a5585c9293a49888e99226a26c619c61c63a4dd16d16d44c838bd27a41486a6e11126e8994312648c868b92628c88e8cf14e26c5f8d70cf2cc71a562a8db)
(br 96
(k 8 20 0x47461a464dc8c8d70d72265082851d0ba30c868650a12b45e8918fa15648c688e9234551194c430c9589b20e35c8c91d1c6378838cb1c630cc91192e444c5c8d719e5f87491d2262cc6b8e30b31a26188c8a11f436c509361962cca788f1ae4188c92320a276498db1c623a5595511d3243546da62192414c30642ac8c9721aa1963e8b91c65f802156694498553744744d8a516633c658bf0fa4c45e889992414718508bf35c324918d11c6618689ba36d69036d3b15644c4951923a106234d70d71b6414559421023e89891d1866488c9722a82a9413742ac658e32fc6d)
(k 8 23 0x22942acd719657c9189326226c504c30c341448ca08e94ec2845591d24624c988c30c341442c868e94ec30c9b6945c8c91232265f8dd09b196718859131d248c48cc320a12626c41a0e232868c91ba1665f89b91920a6584d8c338c5504a4ab44c4690510d30c2f47d113324af8649194c4216829234ec32482942276a08418d74742b435cab20a1f46a8b70d72f45885694f22e1f4690d72262cca50d730c49474a8220e64861a62434494a1105232324af923475691721326e8659251a241cbf1b4284db))))
(br 180
(k 8 24 0x10b19641c8f93713648c3551310530c6488997e3741b46a8b713654c8b89299630c6e9052463a4ab06b8cb16e858dd226196414889862262ccbf1d25a848ca198645c748cb0cb4a45c8a111d2263547489f42c648b709935c445051ba1322dc749662262464d8c920a54c988cb41c9d11d29e1d29d864a2620a6b9311369588e88e888a6e9289b9d2464a3874a92594a9885a5e23a9a889a2e4f46e891a0a2863a4828dd2322cd1f0d519698832d0523a35c3e88c96626d2b0d70b342c6591341c550b317226c4f9110b90b932c4d91129e44c5543448cad92b2267189891f11348c659172321967488c99e54c6e865a0e41433c828c917e48c498b14ac26cd70e92cc44d0d0b310530d4312b2465b8a18b596623a435130f6166498a0a2e196828a18b33443a4c3246858959232267195e24630cdb)
(br 210
(br 109
(k 2 3 0x56498941)
(br 87
(k 6 21 0x1292accd95b2a632c6a889a763a46b8cf1ba2468390513119e4bc5f87b24624d2b0e92cc32d0d0cb166a18959232dc534af94725e4eca08898cb2ac9a847a6e48d0b1130d64ace3)
(br 42
(k 7 22 0x2cd0b1866b8829c64c442d11246166748929372e424685a261863885999224644c9b11f0648f2899052fc474889311c64ac8b83c9063245c8a13143a4dd11311732c32cc323e48c6886ba0a23a958b710538c6e86e90b3a4b510b0d7414898dd50c44c5f8cf17232cad8d720a53c71a0e10b2cc20d1317e2da6585e8fa2e48294f1924c5190b313b32c4d94f22244d0d)
(br 12
(k 8 25 0x10e2ac8994f08720c1b53b06d23435d312be0da9188992317c2cc7d11326c5c86b91330c3446b8c320e8285999223a6e8858cb43448ce30cb1ae2dc9892915544c7493519238c6e86b8b747432d0d05c9964c45b92319e8c82f4559352cc4f88f13648c988e34dc4dc8f92522e534499110ab4746192f26229a9d93511a2324d8dd0c333c918859232dc2946e9c61724746b8e3136958c25a87182d52544c8390d11332c32d191662268e8839725f8354cb192276558589d227c5b90d1ba1ec12ce30dd3443748e99e0b726c658e32fc474898ab13633c9a91f25e4c4b310b1962344d92f35c44ca193b21632c8b8c91c6414c30a112638c4d931246204528d14ac9d)
(k 8 23 0x10b1ae54c918b726a30c98865a862e432d050559ae3a461a762264d8dd12306aa2648c9e9412ac508c926a2265f8e90c341444c74a763746d0b927617e898dd19e35cad8cb0cb41c504b320a54c32c91a862b226e8e91727644c618c92462dc6ea163c81b4c70cb44c8888993654d0d0ab2a616e4d4c59175ace305f87b2ac748d114a2e4588c919e2dc54cd70b1282598dd0e924a44465a0e2464ec8b92f1ba4986e90b41444c2fd1118a35c828b730c35c9d91343444ce3274232898d71ba2fc1aa61a462465b8cf16638c4ed530cb56c30c7192350c2cc5c8c322e44c9d8dd42cb51371134649a9312e62fc6491d2464152b)))))
(br 204
(k 8 31 0x1ae2cc6594f2be4c44186ba763a48f94325641c3e9550d72fc508c924624c45cb90ab4143a48998616e4d88e9ba22642c6ba1a38c282928b0a6e2dc918b09d22e23885113b284688bf162324988dd0ab1868289a90525247498a562262946e9c62624dc648dd2262fd0d05fa4644c718c320a325111e43a4898a69962fc8690520e37444cd719e2cc7189daa6226ad8618e3246a186191311335c8e9252ee4d46ea1620a252528d723a4c4719351369596a2624bc9e93528250c5f93b1174ac0c6658c34144ac89a6e13253ca11ba0d52fc838b713291844cab2567184189b226374498b33442ac598d72262fc3147498620a464aa87d2264344653117e4dc8399626a2dce32d4af08d1231e4db)
(k 8 23 0x1962225f90520e24c324b31ba3a432c67a320c932d0d091a5653cb70832264bca990535c30ce312336c444444ab14142c838cf2563a45b8cb0ab45c2dc32d131ae33c98a32226648dd0cb15630d050b317e33c6b8dd43448c4c4c526a718919171d22dc8c8dd2b622665865a0e2cc8295315b19648d430d118a24a659231862dc748dd42c414918bf19e9585f8c91ba44c53d194344ac6293538dbd0c51c635ca18cb0a744c3891f0e3414688588b923a5f88f92341c494a08e3262508528c3324344dd1551ae2e46ea1a1ae33c89911262345191544ec619b63c8c705ba1635c898dd1aa3242cc4199e48c2ccbf20a0e22646a8b71d2414c31290cf4347491922641c989962ca4149a9c636cb5)))))))))
(br 135
(br 42
(br 113
(k 1 0 0x0)
(br 90
(k 7 21 0x23a598c91aa2dc2ad3b14e4c45c89f10648c5f88592323e44cc308113b444508e923244c2dcd1262658498859662dc24d1d0cf20c5393117227c918bf0d721a44cc3125252284888d11434c44c51922614a9a84da6e65b4a1ae33c42cb31264c48e8b92462fc4348f98629a256ac92523244c749112ce4c4cb4b444c444d713629c648d518a45ca78b72624744f92317e13642c559860c530d6b08ba7635c859591364c4cb484738db)
(br 60
(k 8 22 0x494b0885a325c474835d1d5044a45126224a958a090b414374b10e91ae88874a461ae4c4898e71ba688a1892a224bc6a8b730c26c65a1a24a24a3a50b2e229c2e4cb0de24a898859412b229ca10a124a1c45e8fa1d22b46599122628865a621ba588858e94442ad2312b24a4648f89f1ce44c919a221632c888b730d8d11321632c42cd70cb23c378598ee226b596711d33c4c4899a22269d874aa627c20d230931962ccbf1ce24a32c6a91116e61a5a226226b68e917235ca195b2562566289a8c51ac8c8e71352864646299613228e9291942c32c749232623746196e908a789923a39c2f85310630c5389f10e48c47a2e1661365c91909b30cdb)
(k 7 24 0x29d1322232c3e941246196688990ab30c35c9b8cb42c4ac65a6215630c65a762263a4a992323e41c5f8b918a186538a113e50c4792b0b32dc2ac5b9961d242c6585ca4a264538c324da512322650c9a8c32d6232858858ab18c4acb70b33142e4899969084d52315f4ec359432561862386a9960f632c5895324641c630871862cc4fa1625632cb75a435c42d1d2263744490726c32c6190b45c20cdb))))
(br 12
(br 113
(k 1 0 0x0)
(br 109
(k 3 3 0x2762e431cc3)
(br 90
(k 7 17 0x4eccb2261265f89f2a609b2fc6298635c3144d966192475190d19964ed431372861ae8e93b13e3545b8dd1d28584eccb45c35ca186b94a3545c94f15a1c48988d20e314294b70b326d2b0d512942c8990716e474a99112461723749312b2465f8569134ec2e46190b24644455a0a22e2dce90c317227c4da1a4e8e7)
(k 8 23 0x20e898cb2d6264a9859a162169d8858ae0ea32489a9247432d5f0d530c9186b8c32263547491a1962ac39cb33145b49a89311e14c3d846b2e4643892b20e50c3586188e1aa658889361ae32c9d9372563750b6942cc858cb1262ac6188593637426d070c34749185288995a354478e923432c5587396662ad22161c44d93123a39c6e84d9062166586195648c3a4568bf13642c6e91a1562ccc514f45d2106195627c5891714e24ca992318c42c9589b2a648c6e96e1362ac65867a4613619630c4fa6a9d89196e23a598658e74644444eccb50c2cc659051ce4bd5b09b24a3a48886f2d64746192342c53d170c32d648c85aa62161ae5993119244c838ad1aa2dca99234ac20a9594323a54c5892313b1ba858c324c9d))))
(br 78
(k 8 24 0x6593b20a35c739830cf2cc468b728250c4646492520a9586584c8a2498b1222156919530a19962ac598c51362dcc311d2765dc474d720a23a889172a64ac6e92342c24c868929d250c6a93b1ce2e282858a3a1d29186589b18a2dcc31352865cca795b444465531232563a48987498a54c6bad61ae4eca189da5e45ca992b1ba48d0b66426c65943292196264889231566185596646450c8c9252463552b10d54c32c648d517a30c748e744c4dc658d72a630c6a9111d237491a16c689a889a321369594126260cb595f0c548c354c316219626d4312b19630c9196e444a9830cb72223a482a7627620e8988d18a48c7395311c20a658a510e26c6e9072b65cc499112a648c6314928644c6e89f246464738b31c450c9d9772562a66b8c31ba48d0b5d42e42ccc31366d8e3)
(br 18
(k 7 21 0x35c4d8b723a41c6e89f2461566786290d30c5f861a2639c5c4b310521644c6e9231ce5083d8cb25642c5984196214a8885fa4630c30c658e215630c85a761962ac6309919630cb70a126cc711309b2cc859432225048b8533065ac3188710648c61937344368ce38c4c4db)
(br 60
(k 8 26 0x50c949863545b8931ba41c3595b1293a495898a3220e464748e71a28984453b256324829372866582cc61ab24ec978bd23a54c5b8d51d237491a1619645c7389f11a2c449a1a172166619b61114d42467496e59c62865a86222b68ad96620a2cd2b12b464a98988658b32842888d2e2345130d719654c498d50d730c528e91ba48d0b06799645c6889916254c6ba1a1865b45591918a264db63432c5694f2624ac5f88f20e4d46491319e474918859aa2469489586ba1630d0510b54c9d868ccb186888659173a432c6aa1a39c2e4989b6968e3)
(k 8 26 0xcf0c530c738bf3362dcc589f29e226b38771665ccad8899962628c86593b50ca985586ba6e2e45b91924654c6a8e91ba858859232b24450509b18a23c8391916e32d0d0a745c1964790b14e2fc5889316e26d2b14309942c749050834449a86aa1a1263b95322e1aa9586b91e29c2e48993b1ae50c618cf32c50c8992b19e23c4c8d51ba3192312b13e54c9792310e4648e8a72dc30c5997e39c21c5f8a70de1ec4c89f12630c558508ad19641c9b24612630c7491a17a2ac6b8e731450c2ad2b19626c2cd0b2d654c9d885a462164c86a98621620ca99231868bb1a0c544caf8cb0e230c4d9112a62869186589942d7509322632c314ab246318658b3186264918dd2dcc719c718db))))))
(br 115
(k 1 0 0x0)
(br 144
(br 78
(k 1 0 0x0)
(br 109
(k 4 9 0x1e49aa0a1869186525e23455919)
(br 42
(k 8 23 0x1ae44c8387d14a1568c92312620c6595517230c464658a719e41c688c311a4dc91a0a22698841c95a1650c45d192461568988c9234dc98b86216464464a510647cb995f2aa44c449372460cf285070d54c5a51921962ccbf1ba17220a6b91d17e286838c524645c748658d74346e9190cb4c42ac749231a22849b8869aa1365f8c91ae2e448cc513b246a18dd44c3a4324cf21a50c8389796610e198890ab26c2845f0d123445d1913b24c3152313e3750b1e41bc5592b16e45c8291d20e1ae359c61662222b49d88733c5b94f14e24c6e93117227c9188997e23e294a69171662e4858529aa2dc7492f246618678d52224143a51723223256cb917e11f4ed4d0c342c839371174c4cb09b28630c8291d38cb5)
(k 8 24 0x21a508599ae50c8c85097220c4685997e4c4649230ab246618569370b33248f93b24650c6b8c517230c5fa2637432ce309f09b30c8b89325e35c59953098986a184d8d62265592323a2342b4cf08998645c5592f12648c6e8c611130cc50e9156464b70dd18633c598cb13e48d0b04fa163146e9192e42dc6b88d29e4c46e8b319233c2ac478b91aa3a4a51413152b0931361dc4788d15a7188584c9563a46a94f16e3745393117220c918bf05598a354748b730c50c6b93b13642cac93132c174658d50b730ce3184b5))))
(br 150
(br 87
(k 7 35 0xb328e4ac9a93b2862945388f2223548288d1d23743186b9563145c8c90d73442349306b216444a196e1ae2ac9f0b726eb385ba2e126a982b46ba26298678b320c2acbf11348c17e315132a647c5992f1aa3a45b8a730c434ac8679423249896b16e29483935143444748b8a0a46420d4f0cf35c42c888a9a0a3a48c9312925585597e2169b99611a2468290738c48cdb)
(br 90
(k 8 24 0xd70cf2cc4d88596e3a42ad050c91aa42c5b8932564149d93132c44c2ccd720c414b9059a265f8988d7226324a78b34344ac8f8bf54c2fd2310522245c35cab12642c5292f2466184d8c314a718a18c324642cb692b1422269d8b311e2fc71898a3a3744a4e91722824dca39232861c4a694f2c24c48f8b3a2241c8ba4a26244cc504a9862fc6e8d71663145ca1a22635c688a11262dc988bf1728c86b86592626c8f8bf13e20e5b8b323a30c26a318c511a1c45e89b21630c68a2605932c8f8c354c30d23065a2630ce90859862cc9792515a23c6a9194344146e9c63083219e4746e94f18a22221cd713623a5b8811aa16e4784993e19ea98444cf20c539312462265f8b9088a1a4949791f1d224c8b90b172294c30a7a264ac5288f09b2e44190723e136748a7a322769889a97e2169b99623a30c529c62a8db)
(k 8 21 0x2fc8c86e9194749792924654c474d51134ec3554309933c42c8f885ae218668923414584e90e918624ca794320e3445b97114f584948d522e26268ccb2a68889d9131ae53c4f88c8c92cc378bf43445c958cb2823549289b38c48c30d3b36c32c539070d545c256829ae474678a1a524c45f847a322b4474b70cb13650c4950b24630c68a22156344b08dd3a432c8992529e2fc6ba1a2824dc23c88a2e41c828d538c23c30d4f36c550e919e226688b924a29c988599072266b8899251a224c8f89f2a6414bf12f24aa089291113641874a4616e8b886891a4a14e6a8b71d247c52986125444325191252e47485991e2268f8830b343422e6aa621669b88897e41ccb13114f45c618d71ba4944d9c619d4c49791936c91)))
(br 168
(br 87
(k 7 20 0x2acb70b7234678a992f35c9d8c920a1323a43893123e23c8687b20a5984d892966508859134dc44cdd0ab2fc4444d9061ba44c62a461132fca492929e4f45992f1aa3a4988d116e29cc30a9a7626e85886a5641c2e49da2e26a4f51314d324988a093d20a2dc9485d2628c85a9192b4414bf32c16a89905256374e3061a462acdb)
(k 8 28 0xab0b335c9d8c30d72768293110b4dc2944451926c41cc917222648cbf1ba15635ca089198657ca79051134dc41474a764c441cc909b2fc4dc5fa1a2e46e8aa07d1ace31190ab11a2b49ea262844451d11941c142859435049d855a4622e98891986434718898cb11138c869071aa23c6897e1c6222618a71aa2648b94d2164d4949921661aa618e34143a4dd24433c216559ae41c8f87d14221c4d88f14e50c4993111d2dc44c630b74ec8b84993e0d74ad530d720c918bf0d711144c7492f27a4348291730c2b4869171434148389aa161369b9961022c4618a538cb511722230c45d3121a464db))
(br 180
(br 87
(k 6 16 0x26a2ac6589b18a374464e90c535c32d071192cc32d0d0919862cd431252aa4349b8c922221a598e923220a6892342c3a4649411ba48c688c32dc4443152538c48cdb)
(k 8 25 0x14a1926191d15a3a4868e31b615a3253b0ab4dc44c9b0e319626c6d9422e436c838e32464450509920a4649890d1c62345688f35c44c3e8b91365f8859ba4e89590b24630c7491f0ad44c44cbf1114dc2226a91233c5988c93120a47c3294314220c9188997e1969b85f91233c33cb31542ccc911d37433c54cb913683829ccb22e444618d11d244c20d230ab19635c478b32fc32cc91ba17226c6b8a729e8393a19642c31d132a635d0d1131ae30c659c62466d8ce14142c9b913246344588679422825b8cb23e20c648418ab186829310cb22648c7491d1928b89a88993624c598cb2fc42cdd1232164ac6590524a53d0713524a718928cb1ae444a7913434414919b63c8888859562dc4aca71072fcca90d1921ae44c990c548c6e85591150453d0514f36c494e3085996324678db24638c464e91ba8b8658b31d26888992318a45c5b8db216414718e930c91))
(br 60
(br 198
(k 8 21 0x5dcb695910b50c9d91311332444cbf14a1d26e9050ab20c2ad5326223a2fc828a54ac24c294ab48c35c8992538c414db091a2238c828db2163a4c30b8a0a276a09191371f4538b12224c4414db1c623a918c909b24653d130a72fc2ac888b11c69285f90524644cd10ab0e34144d8cf1662fc648e930c3a4dd154494869130ab53c648c310b1922ad410bf16e24c4d88d1f43a4991a21c68b8558e31d24a49a8db216345230c31b638d051110bd44c5f8d719e4c5190e937491)
(k 8 23 0x44c868a120a226b891d16250443474a7616e988899c62824bc9587d0bd494718a72d653cd71191ae2fc9191334444c3251116e38c828e930c414db10b37448ca09111132fc838c526a45c444c921a1662265e90b1ae34467931464354a110b186828639c620a6d8859ba4883e87194a344a0889a62192444749861c62950721a18644cb993629e27c5891f20e434a18d51865ccac972216508444a0a3a38c98855a9e9b8db12b23a38d050cf1b61bc9791123a48c74a7621a48c9a9112fc4dc50482956464898bf0ab38c38c67a566b8748e337426c8985fa222dc948cb19e38c44c859ae196325070c929450442d2528445cb91233a44ac91837a1633c689314644bc8b91123e3448e92318638d050cb26232489a1a13b414db0e9374550d717e234445431c62dc688a1906136628559d22268689592526e508748bf2469a8a788997a42c6b8cf2628c8db12b1b64dc918e34143a4dd245a5))
(br 78
(k 6 15 0x8584d9d232c50c95a9e21a9d8db17217229e5291d19e48d051232fc2ac3452317e324c30ab2565ac479c628e28eaf94f2862629193b14f4dc6890d44c2cc4191311a2fc618e315a6b8568e9375a5)
(br 54
(k 7 20 0x65aa65cc8992312630c748e306f29c41432c9929e2cd371a218648c71a4a18629a6590716644c6b8b920c344dd0899aa23c8397e2622cc898dd434196649230e933c6188997e41444c44ccb29a35c82911246234ab0b738c4ac829412463a53b0e93749110536da5)
(br 216
(k 8 26 0x20aa18b30a509a558828ba19e3548318638c4dd130b095e2642d0b14444f55513b2164dd4d0af2b420c55a461025e8919051d238c8d10718a38cc90e30cb30c539412b633c5b9071a25f84ec89a1648c749050b715a534cb26238c3a4c3184444648b71262fd0d10536c550553742dc44cab17e41c44485936246a08ada862829d88b9962224689b9193a450ce31432323146488d0e94d46511d172464889231a2828aa9194346d88e91917e21a6490516638c14cdb2843a4dd245a5)
(br 72
(k 8 25 0x7b444498b31862644452f1133545b891a0e22e9e88ea5624a5688591932c468919d227a5085b8b1166868a19c636c41c558559ae38c8ea0a1d26e8559291aa41c5988f15a232958b710732c2dc8e91145c4c46b91a156464e90bf23217e5ba1a38c6d8618db1c6828749bac680227a24a9b8afa762dc868e919647c234e311150c9a89b8ab4ac4dc4955f28294871a2e1314448394327642d230a115626e898d72862fc41d2316d4c44193d11332c53d0d4646d8958c31b638d050e9375a5)
(br 109
(k 2 2 0x2bc4ed23)
(br 87
(k 8 24 0x504918559aa246528d1172252aa8b1132232474c91352842ac618e34145642053d23a224689311622dc5d12323e4f4748c953438c74917234568658bd15648c71a6e1122cc89a1a1366e8658989564dc8290711d33c5989893528430d231ba19633d190c31363744796e22632c829ae18671b1a0084bcab2864d4629190bd23c5b8ad1291426585691f234748dd0d12322aca691f24630c6ea0a14e494e30cb033324598b12222345f8dd43444c6190b11e354568b30b341c8b8b70bf43448c9310b32c74832cc915633c68a321062aca693b23e444918c34146e8619c62ab4a2462fc6490d11141435c8d1d220aa48658c317e2cc74a821062ac5f9230711bc988a746420ca19132462cc98942222474a692528248c498b30cf4345b8e90cb19e8c858a621562cc419ae2a8899ba24a30ce338606825)
(k 7 22 0x46485885a6e2fc649231d21968287498623a6e86b9131968689d90524635c898c328250c30c8c8e220a9b8c91132cc284688cb1668585c8d74346e8920085506b8f62946594317e47c858350c327c4785c8c324c42c9b065a6248c618c917c192899121d2598cf085a2653c678d7136838dd0cb2262c46ba1ad28e3))))))))))))))))
(br 135
(br 113
(k 1 0 0x0)
(br 90
(k 7 25 0x6b8b70c513661859a461563a47b23223c35c9488d2763543d8a513e24c688b911e4645b8e91ba8585b92318623c6b22e29e564bb90d23e19e6191313641cad8b732c172618b729e1ec8b90b0eeb584d8931962ccbf049a0a2866791314e4ec468bf18a2dc5889b4ac738db)
(br 96
(br 54
(k 8 23 0xa70e71ac688a198b1622ac5b97313e48cb3986156598adb4618639c91a4a13b30d4109da6e2a66ba1624a50c8291129a41c6b8b316ea78a193b2261869a90b10b1ce5995b1d21a2888ab18a11a42c5995b1563144d882a86584a48e91434357506496644c4d93146435c9d91112622647c38ad62ac4d4c50ab2348290707b56c50c9b1d224a53c9e9314644a50d5a5bd10b24a14a6196b0d61dc558e719e4dc5f907136136ad8508ab11e3545c9431ce31468a260b930c35d131922cc508ab29e2fc7394e1b84d92526a3144f87b16e282918d121635c7385891314a2ac9190b12627cc30c312627c5387b2623448989b21a1acb30a72464946b8e720a4455b0b30b326c4f87b24656c498ab2645522e23242d2b0b926244ccb1a322e53cdb)
(k 8 21 0x32ca792f12648c9d89911319626c5e87b1ae599112d62ac2ac8994e13634424c4689f4c4c312927686865a2e16632c4da561866d8a191322241c738b718a2cc858475413a421a61a0a18a42c899961d25592b0b32466d8c211716e42d1d0a532c5c8e71ae36d1907d1964745982698626c172859131864f4328d52ac33cad17a39d25067a262dc5395324635c20e5b8d72625985c8cb1ae2dcc314f18635d6b13b1ba354478ab16e3d8678cb15a3752b0cb4344ac658b32fc738a78c336c79))
(br 60
(br 140
(k 4 8 0x6b8bf10b32c6792b1a223a5b8db)
(br 149
(k 4 8 0x184a52cc898c51361366d8a7)
(k 8 25 0x156928ad222354678931ba39c5b90520e0f6ad88993612942c4d51132c294889d222623a9d8e92be26c94874a222524d5531131cea18748f641423c6b8e91ba8585c8e92266586e18a35c8f9132524146e90708f56c44c9b2621a250c8990532c474889d22a865a2e1232866187716626cb38cb29e1d239c94a2623a35c919371d23750b1132824c4478ad19616644d251d2584b69431423443748fa0a2622b48e8e9444370e914e8bb3217e2a66b8d11ba44c8f8d520e11ead89b252166748284204991aa9299626e82a5a2868685f86b95639c5989b19653c2ac9a8cb11e5b473a260d730c658a1a26226928898c316223c919a253c8b85591326ab584dabe19650cc50ab1d23d86e2223545689b1d223c53c8999639c4ecb70c31ec550c51ae85a4224635c30d6b0c34ec2cce91ba31426c678949863a4738cb44c2dc6b8cb1264ec4f8a511d3a46ea1616686b022462ccdb)))
(k 6 20 0x898598c6166858b72b6234284d114e45ca787118a1ac4444a8991666188986b9563a4478b91ba47c5f88996641c50d5b18a1ae4dd0b14f2dc671130c350c9b0d520e42d2b15b25642c6ba3220a35c9891332c30cdb)))))
(br 115
(k 1 0 0x0)
(br 144
(br 90
(k 7 23 0x19e4ecaf10723a4ed2307b2dc558c51ba2e48f842d1335c25667a6e2264ec9597e45c25e8591314a05e918cf20a0d65f87b16e2764d889a6245cc315f2e666c559111864d49b8d725e54c2cd1f10b41cac9a122e4c4182d0837a0e6149891f26e50d13117286ad8bf32c5b49a89b16e45c4f8bf2864ec619051ba718db)
(br 210
(br 87
(k 8 24 0x599422ac6d8e318623430c68a4620a8b898a4a27a4ec8ea8216632cc911920a5c8829ae23250c6297e26e24a2ad1316e5cc868c92be36c41c3555542c6885f8859a236c71a4624a50453a32232325170cb16e4746193b15636c9a85591a38d050642fa47c9a91d286828a6a4626c9b8c505a18a5e8629920a73250d0bd282495191194f42ac6590d1b64949e8e32841c65095a2564ec918c32fc434838ad1d238c8d1542fc4dd6d18a20ea089d9922dcb995f1b61922cd0b071986918919a221a4f5190cb1928b8958c315638c6d923232828c210b5042acc90fa264be95f1b614e71885ae6434618d111311a13e6889948c2fd251351ae4c5191191928b88591d16630c4dd4327636c919191192ac71a0a188dd)
(br 99
(k 6 23 0x2c4558658d12865289b16e57c295230d54c426c5598629ea09050e94ec41442cab35c5c8a791346448cc91ba2462cc6597e2465cc5f90519635ce319c6d837)
(br 51
(k 7 21 0x10d2563a48391f2864ec6b88f1232ac3053112d0cf1a291a26182154b90d715f32d3713726c6e844c9b16e57c659431865f86b89b246154a08c338c294a7881192414a08b71362f5191171864c4db086982204629131aa23c5c8ab19629e8c931082982284d71ba1969b8558cb1865f86194113e29c989c636c6d)
(k 8 25 0xc319e3a46d94316e2347187d0a528444c9b18a23c988379ae2e430c29505142324568d121a22e5c861aaa44c235370e24c42e461a862e22ac9d9361132167489b99641c8f8a11a22265c88590741444d3b0953243445b8cb43433d310c336c44c64905142718aa12d24a54ca794321a8592b1c64dc4d9ae1564348393123e26c8b8db05544c71937246628f20f253ca194122232c948e314323e618b920a5f8dd09a8f253c8290d26e4bc918bf11733c4f8b7102504988c913636d190748f211a2acb70ab38c8b8d129e0f265859906136988db1230792acc30db25a48c7d11d1c644c6193b3241e4859ae0fa35c5588718636c918e31a2828a18c308e1bc5b95f22e194aa93d26247c6291326e1c44d88294236cb907929e2045b89f19226c6d9232628c8dd0608c544c8297323257c918d10ab30c6597e1b819))))
(br 54
(k 7 22 0x1c63242ad6d11328446886a3a1c648cb711d414af9311b611a344918c930c414d70c322e36cc50c314a4aca795519257ca091d2462dc9d86ba4a3a50b1e444c7492f23e4ec959071ae1425b90d1b60e44e93718a1c4a19723741e44d8b32be30c71925196414bf10517a17a6b87d2462fc6788d16e5044d8c91b68c819)
(br 51
(k 8 30 0x21632c508ab23a2b45b93b1d21565c8c50ad1722f5190c336c718a29ae26c32c598e321a3144689f1b69b982374032898cb2322dc919431c630cbf30221a38c234c320e26a899311173143889191314a8585294216e5c852a862e66b89b12312344c838b918a5f8598c92464dca08b117a2e46a92f16e24a988e323a35c38d052be47c74865a561968686289b41c45c619b60d72cc468c91262dc4f8c31d248d0b5146e86b86b9172263a4a517236c4d93117e8c8f215446430c4b15621c8f94f12315689855a6220a9d8559ae26c35c8290d2269b8618ad90626c628ab1ae32c29519055a26928b91132164746b90d1362e4a112517211a74a76968858b7282648dd12316632cbf0c31367186192d36cc7)
(k 8 24 0x276282b684d9c65cc3894310755444c719422aa86855b122dcaf8a0a1636c4f42850716e4c4558db1c69189e8c90a72f4868bf15a8c8898cb1233243da2e286172498e31b62aa918469861865f8ab0978fa8ca0a374af0aa274414434b914a3249588312b32c10e8584094a508968cb2e68983151326c12b414b335c32ca78d726233c4da3213632c35c439663144688f13e9b84658518216625a65a1654cbb94d2d656c3a4b70f62266788ba6229e6b8aba0a4bc35d3b2ac324558c320a7189d8a51866d8629411d246430cd126245d231ba23a276898b31132ac2e5072be19e659192fc79)))))
(br 159
(k 8 26 0x12318644c7491f20e35c9b8c91ba2742868895929257c3a54126e23a858a120e18a64885a5221648c55a0a1ae6e85b90b434216598d7464791251363445394f2762e4af96b16b30cbf08c91122ea288ca262269295909d4c4534c91111d2274c30c94346b8bf32c35445d2f20e4ac5f94d1824dcaf92328617e929c624626e5c9b610b2266183594e2ac528649964dc32ccf0a523444cad2763a46285b942286284b913726c41c9291738c30cd706899e2e42dd1d26235c9187d1662f51909b37429e8992319638cbf0d11963a444474a6a2dc9792b14211a8b874a1617e948c916138c6b8719ba08d35c6ea0a20a2fc658e31ae8388e90b2c24c46b8dd43420e5b8b91ae16e658cf46479089a3e48c9d96d23a57c978b317235c5b50d22e2dc44d2b09b3a44ad050bf20a8382e4cb1d230d0b13520a718828e33742945588e99e35c5ea324e85c91736d69)
(br 150
(br 90
(k 7 28 0x12508f314979432be48c5089f12647c5c8ad1aa29c598e922e2dc6e86b8cf41c30d050899ae2dca78b946433ca08899562266187d172354355311362dc8f9072b63a48299620a33c8c8b71ae2c474a5616632c57c6e89f26e8589ba564645ba1a16626c47c8998632c478b116e5f88e91720a718db)
(br 95
(k 4 10 0xf249513246504659050d738c688c3)
(br 60
(k 7 19 0x32c5387498616e678a50f635c59882ab60fa2945b8d74ac1bce30619961ec41ca557c38c4a51321a4d88b9ba19625e5b8cf10653d190bd1661966892529e38d3711316e56c56d112323a497889a7622e719052ac2cc719b616e41c629291ba3a42dcd10ee36d23)
(k 8 25 0x688e92462845990d123414474e313614a26d070bd31428455a3236c314658c316633c5b89f42c4146188f2461c4598650be1f42ac9b0a51362aca116e1aa3a51d055a263a46d95f16e53c9d91d21c26c9a906142628558558c314a468b3105106388898de14a26c6b88e16632d0b09b2dc5251d0a1315450d72628c86220e38cc90e9113344538d714f2ac47d4113636c718858e321a9d86b94f1a233c6d8c54c435c5095f19e2dd2510d246414988c91c6618618a51928b83226215a898a519642c6b88991d284628619362623a46195622648d250db24a53d190a51868b8719922a86b8ab0b344c6484a8d1294568b713147429464a3216e3e8c50e31864d86886b9624d4568c520c2326b95924a33c5b90d0a544c8e942368859052e444cdd))))
(br 171
(br 90
(k 8 23 0x10b2cc5b94f1361ae898599724c42ccbf20a24647c5b5552be3a48298628642cc291310d4c4505a111756c56886a9a2828399627647ca193520a7181ecc31aa2225f8cf20e20e598ad10b113554cb0cb2dc2acdd0d13a43745b9c616653c4d9112464745b93146426c599134344748888399e3747490d11335c8286195611e5b86b94310b53c9891320e504cb10520e7195ecc8509711714749895b1562c4619612a622e2168ca822324d892a862169d835ca794d32c61a0a21674842cc317e3444d8e94442349290538c50c33cb322627c58a1aba89a861a8656ca991f28e45c9784ca462b444cd50cb26c5b85888b99e2dc4da562269d8e90d718644c2dcbf1668e8678cb1ae838ac8aca562ac61a0a226414e35a442c888e91112dc8b8dd21a1ba898899232fc8285991f28257c748cf20a618a18b8a1645c89885a0e56ca099622e4149a9c6a28db)
(br 60
(br 95
(k 4 8 0xc31a344c5992b232434838cb)
(br 110
(k 1 1 0xd7)
(br 204
(k 6 13 0xcb0ab35c505190b348c9889d9c632438c649051663a4c30e3232a7895936159414db105232494919420d532c649231c630d13)
(k 8 22 0x10b0a132c838619d243430cdb0e94ec2dce314329e48d130b3226284a19ae1b64d8a78b71ae33c989234641d25589ba26196648e321a1f48c88696e1194dcb911929e56cd714f50c2ac718c341449468a562224d8718d721a26d3b12336c35ca193127644c6d8e3285bd13b23a4343e88f1721d2558619c615342cd71951c432d3112344c48c648a101723c8698a1c64146ba861b64d86590519e4c5191541924150b26220e918a51b6286a7874a761867188390b35c41c9b0d729e50c918cf2628c86491910228471a261412ac474e91924348c8619ae1868288696e1ae9d88f9131ae718828ab16e30c599312e446488936246464464cf1c6508919b6de8284d710732c8b89196e30c2dcc90b7232868869b618636c5592341435c529c62aad22165048391f26245c8994f12f20a6b89191338c48c6b8e349435cd11251113248f9051363a4c31292324145b8d122e26c869131864c4b90e336d45))))
(br 180
(k 7 24 0x1562d6618d720a4ac45ccb13641c464b31434342ce889431963a48b90d23289822292a6e23aa09652aa196a7853d196744dd6b0e92348b8509413442dc7d0ab2f435d4d0c748c48c899864342dc6599217235ca08ab1864749da0a3750b12324a2b261917226718918b8a0a26cdb)
(br 216
(k 1 0 0x0)
(br 95
(k 6 19 0x35426cc31ba5ac6295b0932b44ed5f19e1aa558638f62da4746d21a2268c844cab23c494b312325659d070c332c374b7)
(br 210
(k 7 21 0x1a23a49b9191072cc418ab1193148685299638c4d885889a3a5088c8658ce6b8658c34140ce6b8e94ec2848297225e6e8a18a1a1644cd48929114dc6490d11d11144d1911359c4acb718b38c41cd708f986828618e921a9d89d9361865c8568e93742ac2dd2514e2cc719411725093a2321965588599e2dc8888d1d238c38cc321a18a282658b326a564c91190992acd70ab14f32c718c34142ac918c319250474a761a26e95e1c648cdb)
(k 8 23 0x8988d19238c868b718a0662dd1913619221c4d94226e6b8b911d1868286b90d1c69d85b9ba226314749191724345088e923414648e31b626c35c71a762266e86b8538b330c285132863145c89b0a51ae2e44da322266e8c2deaea06442c4ecc91323442ad051b638c38cc30d148c20c618a11aa38d250d10ab4149193145c2ac20d192aa2326899511a48c38cc3098a328b8264d723a82841923132355251242848c855a4a38c469952be4146d87198618691865865a0a32517125105284d118416e8e94d27a50c9d8919c6a086a8cb22e41ca09191d228457ce321a24638c5591d186828858ab1262cc9d9921366daea1c63a4dd2bc4646382c4528894745695615e8386aaaa1f40b74750b28423257ada4f419cbd088a264689198619630ca687b20e82882857a3248d170af26e868899ba11e4145b9111aa4ec6e9922464948b9c636d45)))))))
(br 90
(k 7 24 0x949412be20e918b123e4bc648d522e42c2ad1116e26c42c899073a42dd3b1ba13644d0d0d720a3246a93b15616667a6e226354bf1251ae444628ab1aa1ec4d91725e2dc749862864a48f92f09a5348392b27a4143a56d0c545c5353109b14a4f482a32232285351112b430cb70aca564c48f8bf26e29abc917434cb037a624d4314c1162284b089518626ca19051ba718db)
(br 60
(k 7 20 0x9b92311d11f48d131924ec7186196e16e4688993634433ca10cf282838858ab26e5c88e91135c4dc85853a2645c2166b8b349433ca10b748c2ad4f46425e9590728647c9d8ab1c64449183e9864d5050e31ae6e85b91913629c6884d99650459c4454330c5c97e23a125474b328626c3751322e4ed0d10522e464db)
(br 0
(k 7 19 0x630c74643886794222246863923414284c50c12dc44d3b0cf0c735c5b8cb1d230d0b1131234144791f45c31cdd10b11a4649ba1a18232cc90c338c234db19c4644dcab0cb3244749911941c4355f0869928b88ba4619246865986142688a79c610b4dca18931864ec918ab1c68289593707d46442d0522e4ec468e3192a088e8d122e6e8619b657829d1316641c4f89589348c678d111f30c30ccb0e32dcbf)
(br 110
(k 3 5 0xe91c642c86917)
(br 87
(k 8 23 0x48c59885a0a30caf91f26256c558829ae26c7484190515634453a3217a42c979072864ac33cb34dc4448f9921728b8929131868688292b27a2566492513614e8c91315a2fccb11310d42c6593d17e3248f93515a15a46523284414324cb17e24c5b897942234ad89b0991ae55888a620fa29c888d146441488a761a28b88c9d2132324619174349d10b0b310520d2b246216b5865a264dc4686597e17e4ad2505ba4a434a12b62269d89a93629e264b094d27a4bca09052ac7485591714e4945f8a10bd1f4988d14643115514e494618a138c30cdb)
(k 8 21 0x1a23a48391318a1969b8b921a11d294568bd11a495192761062f87d13726c6d8e30cf1866b8678d71c647ca109a9051c6494a18b911d2848388393643453c6787d1ae26d191b62a89a9051c6494a19071362e438ca121a2221f44d9311ae285191b60c84693520a38c5092512341c41c9b21a17235d1910536c311131426288e8cf21a2f45b88d1262948b8c313e8598e196434718c532438c4d9131ae41c678c32fc4a4919311d222647cc495f292615250899368c88ea0a2e45b865a2e24a50d0d11335c4948291738c4ac6590510e4bc7192318a235071b620e4946b90521a4647491742c2be1721f50b494648e323e4346d8ad2849d)))))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H4 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 174) (hq (175, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) (blueAt (p := 48) (hq (49, 1) (by decide)))) (blueAt (p := 30) (hq (31, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 183) (hq (184, 0) (by decide)))) (redAt (p := 57) (hq (58, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 183) (hq (184, 0) (by decide)))) (redAt (p := 66) (hq (67, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.1 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 183) (hq (184, 0) (by decide)))) (redAt (p := 30) (hq (31, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2 (fact_or (fact_or (fact_or (redAt hr) (redAt (p := 114) (hq (115, 0) (by decide)))) (redAt (p := 183) (hq (184, 0) (by decide)))) (redAt (p := 39) (hq (40, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 112) (hq (113, 1) (by decide)))) (blueAt (p := 147) (hq (148, 1) (by decide)))) (blueAt (p := 84) (hq (85, 1) (by decide)))) (blueAt (p := 156) (hq (157, 1) (by decide)))) (blueAt (p := 165) (hq (166, 1) (by decide)))) (blueAt (p := 75) (hq (76, 1) (by decide)))) (blueAt (p := 174) (hq (175, 1) (by decide)))) (blueAt (p := 57) (hq (58, 1) (by decide)))) (blueAt (p := 66) (hq (67, 1) (by decide)))) (blueAt (p := 30) (hq (31, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4.result
