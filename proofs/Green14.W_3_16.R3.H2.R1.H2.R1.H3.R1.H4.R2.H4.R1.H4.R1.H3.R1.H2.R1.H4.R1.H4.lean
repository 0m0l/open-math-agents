import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R2.H4.R1.H4.R1.H3.R1.H2.R1.H4.R1.H4`: the innermost unequal reflection pair
is p = 109, the pairs inside p are folded, and the colouring extends one of 1 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4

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
    ClosedState 109 238 ((Nat.shiftLeft 1 108), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 129) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 114)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 110)) (Nat.shiftLeft 1 132)) (Nat.shiftLeft 1 104)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 140)) (Nat.shiftLeft 1 115)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 113)) (Nat.shiftLeft 1 144))) :=
(br 90
(br 112
(br 148
(k 1 0 0x0)
(br 152
(k 1 0 0x0)
(br 135
(k 1 0 0x0)
(br 94
(k 1 0 0x0)
(br 86
(k 1 0 0x0)
(br 130
(br 109
(k 1 0 0x0)
(br 156
(br 139
(br 146
(br 96
(k 5 15 0x2de54ca38c926e704ac96114a4b41698516109a1a64fc9eaa60b49b9595746a8b9)
(br 102
(k 6 14 0x19e19e3f8bf07f4acb985f95e1666189b98a17e8d859a0e29c2fc5d8d51322bc618c526a348549920b22fc3d)
(br 150
(k 7 17 0xf61162048999e29c2c4bf0b92a41723f966176294a30d730e9183e8d22466286b8811c423c2c95718a2ec55c2e99e1a46d08724e176d787b2c66cc348d31664dd3f085a920da0da5f8c3296564c499d28469869152294629320812844c86d31a2a4d5)
(k 8 30 0x618a755c30c53a7e2ae5f89f9af2de6b8ab8cf2b268cbab062cc2146ba4e17e5482fc2194219c648c51652e4544d526e5bc1025187f35c0f69f93e62cac83da4e2942c23d96629c2fc5395733d5d16f13f5746b90726e28c4d045a0ea585bd612bc33c9f96f29265ca3a3615209748c204b309e61c35ccf16355c42cb92363e83e88f1461348d9ad13e2cc3f8a9137236369423144c97617d0259722a4d6a0e17e6a86b94a1047d0b91c44c854a364d4d31a524649c355852c295848c4b9a11464dc7d1722925750723620e548d0902292d18beb0a2cc35d4b26ace89b89ba8e5ac11ed68b2a92b0835c5fa7e33c579bf20423d511a62868d83d89f2944dd0716157c4dd230d714e62c5faa62921646983d07d44c208c324e27eaf883316184204691322a4d5161166aca7a2a655ccf96724e57cc58d52c20c317e9f92330a204678bb356164698b79721526a9072a2ae8c52ea46d8d))))
(br 158
(br 88
(k 5 19 0x11e20c9196920e3044c81ec591c4438a326e2bc4dcc313e2364e85fa562ec48c9391b35c34ca5)
(br 198
(k 6 15 0x2fc1ecd31c42094f18620c5d8d709a2a689889a9617114514f46cbf0824a8af9462a634647a0e3464195d15344c548a5164b08d5)
(k 8 28 0x55c698812361020d51f49695115e5645944f9671aa1a94e264d686d0978fa2d69f97d0d548cb794752427ea486d0e227e6791b1535c53703e90252441182182524c50b7a924b46991b20e346b48c12e25658b58415e9b949614ae847952171584d588b1522754529e25e07d3540814fd494bc4fc6d0d23244183553f48c55c99584628c144c1661762645f942b08d31ae2682fd2b0d3324950d314a27c6b93f24e18647820cc30da294c594946c52450976236628a893f4dc23434c8144c61449cbf23630c614d3152514d508f2ae4ac699cf1061ec1f4d533c2365144786d09a4a8d50a56149b96111633c6b98210244d4f16454c35d2b18625c28d3f18133c28c3f0c33142ed6b0c3514a1864aae1ec33d1b13741c28a9598f2d62949f8d5226698838c18cf4dd4f02eca144c53c7d4b54b)))
(br 105
(k 5 15 0x5290758428d2d216564a3840a362a49a85195d2364a8990a72ca608a393524ebe951)
(br 164
(k 8 26 0x29e5c89792e2bc598a297630c5f9470ae9372852326a58c5f466a3617e58c898b915e62ca79452de33497aae2de52c1dc2050727420e3e83d1ae2bdad0da334284bb17e2463549bac646d830b7a9e59455d0723411b5959d0da55cc28c08bf2a63345d89f15e5c49d96f29e1c4b291b5f42c8351232c446b6a0b7942678bb17d2fca88678bb3343b89a1760f69193f186142678a732a27e9798b0a135c44d4b0e21aa60c97a9e09a9a82856351d2d16525a2e4c09450b35745bd073663249a9692469589f92f2e62cc6b94b13225e838284af4ad0b02ed371dc5f83da362e45bd2b13f1b4c50618f655cb98bf1512369182155d4bc2c4a59234ac4bd3511a26495)
(k 8 21 0x20c2e44dc7714f57460cc50b91ec4bc6284d5449a84fa8eb084d4b90f61b44193711b0e61749189d146509ae44c68d570bf92712e0498ba6797d28e5c84f98a19e3e9135842e4731464082de959d958433d071b555c4b87722c256b782099e5449a94720e1dca70b887d30a678a8a6a1b449d5d10768c8989f94e28cb306292f284528990c51f4082968c52e425cd50c5234bb0b333446c2e4a78b8a5a574575071a351c9aac20a123c6aa263348597e2a449c2743ea362ba1924e94619c28d3526e26495)))))
(br 149
(br 146
(k 8 21 0x15e2d65fa7e674a993b0b18a14f4538bf3028388107d2945589397656449d9326a17e9186089f9591722c55d0c642c5d8ab15927a2642e86d236584bc8ab142529812d627a9193535c35c838ab172214e699d1aa46c4f435d6533a2ba34d072b2152ab84297e2ca5cac64d4cf16114a20eae8a5a7e26e918b9161296598a9ace13e5f84aaae19e55ca4989604575271654ec9ab5a1ad4f46256b2f260ca190b2ca46ca595326a33d8d15d19e2ae859531575acce8b0ab227e919494b41162bd070cf4fc9a87313f4ec4995914649c618ab13629c6289b9272eccd)
(k 8 26 0x6a829d3d2fc346ae94d2e44197f083ac6a48a48cf2cc9b8254af1574fcc315331428ca90cf2ec9388f05c9864f84dd2335c6982be5149798b19e654459ad2e4a9af258c9f8c2ac21793159d16156418a5999a2be564b1ade2b2968a91370ae41c4f95325e2945d89b95933c41c834f4514c195f29a4b46293518361c97a9206b8b5a6ea69955e4b398d14d3146487d19a5849695953d1b052a0e99826cd714d1ae618478d72145d8919072fc354838c133cdc86b84d2c41a655c5293f2b25cb1a14228c698cf0c52e49d06b8bf62cac9450da574315371626746a89d49c20e4a92f18a2846a9271f452493a5a3350b))
(br 89
(k 8 27 0x2949788396f24e5142c94f25e4cc2549386713e8d843a2642cbf10b2e44b893b0624aa589f94d4d44ec0e261a4a24a8595e12f0af30c9d8a510227c6a8f625c4e98307b44c1ec4991310e25ca285d1aa60c9913528c5c90b28423630c9393513e28ca593322642c5c89d1ec41d8331451427cb08590c65f91326a1b46689d25a236978a10bf42c49897306216938c5156a383148996726654c5785710e41ca497e0872fc9f9360872fd2513f51c2049717291820d2729c0931f44384f2169f95326a3144c8b92ec2ed3713d17614c5f9452c60d52ec9fa4a27e494d331a53c4949ea5a26e4a8a10f64cc5785254727e2963d85735e1dc9ba3624a10e8d8e214929e21c61aa62e44f4a7b3a334a684ab1a2bcc5997161514ae9673024dc278a72463029992f41c5250b11b22653c4bd474d4cf)
(k 8 33 0x9791b30a2bc538770da27c4ed5712f12353492a9224a5344fa4e53c6692d06988391b24e6b98d07b1b41263d9422ac5788d13a534ac93527c13e8d98609e1a63d8ab26a254a195922c5d8cf29e0d734cac8ab4f42ac3926e1a635ca195919e28ca715344c4f52f2ae42c91a7e28e08b23c19c43851a4623496a7e42ca28992fc33d4f14f236bc84a85f91b2e52f0a397e10e8d9450954bc4c8d515620c528ee19e17e9f90b1324b89a94727c4fc5c88f26c2264787b08746c529231322ac6aa7a1a62fca70d314753c3d89331629c51d8127627e618c0a165144693303748c97a0e29246c5d8ab4dc29c2ba9297e4dc6a8a528a2ad272a40408f6564bf1921471f4d311a3541f4b91562bc5d8c315933c4ed351272741c52d4fc0f68da5e4dc34c9d88d13a50c9794e25ec1ac20ab12f46c7b027d1b56ca394324a25c49caf29e9a88d9822faab93713f29c8586ba262ecc5))))
(br 141
(br 164
(br 107
(k 6 22 0x12b33c408a313260cb294d12f1841e9512ce51c5b48512f64c51d4f15956c4f4a2a7e2de514a1a0e1564fc4697648c0d327c67a9622c5f812aad8f63993f20e48c33c918a32ec494b126a04634c4a8ee21517)
(br 103
(k 8 28 0x54c16f2852d2d25152b09a52c3984097621c3089d11a1d424c1249283511a2748f27c51c4790a1862153707a22e334b681025d94217c39aae4dc1d91329e2ac9f8b217e51cd5066a8a3886a89f14b4ac9b89d2cc27c21cb093f2965d87b16f24a594d6a560d79aa968ce2c221d4d0bb0f651d3516d1c44ac9d12b29a5bcb08af0e655c4ea6e0fa4297228a22eb687d41c11e2a49583f2ae2847d0320ac534b08da27455c730bb6941e86aad222e4ac7b08f2345a50709f1c42ed454f427a5f4a90e226aa683d885256c988d28a2744f56f05928aa592a0d34f4959690e2514c9)
(k 8 33 0x11e6983e83d19a2a43a85d0e22644a967266b68648c6594b32265ac24a4f94a53c47d3f15f4dc2cc932ae13e534548231921dc4d49ba5634cc195730c558b192b1ecad92309e89e9666194d19a495070851672ec5086112a18c3d9372ae53c2ed3f10752c66823d072a4b58ab15e24c919360a91764dc9f11f2e4508ab16f30cad9232269783d8369766282a507092a0e4bc9f2de0e6b382a53f26a41d471632b65b496a2e25a5b475039a2e51cb312d22e4fc9a9452b66689ea26125081314b309f2842589313d4fc21d130b35144fd571725d824c439762a4339352e230c4a94f0f641c2ed3f48cbf)))
(br 176
(br 139
(k 8 29 0x3992b04f97e07b1dcd714a9686bada33c64893a8e26e0e633caba5a1dc35d4733a4bc4e94f27eb78968af2341f42e467a5a5145f8c9a6a264a39510ac2e4a393f25e2644694513a2049a9a60bf15e33c5292327e41c15ae23041ecd30a1754ab839b6266cd295138251c4ad6931a2d2648a89772b2324a3a4a4d53d052d9914a264c69572fa9297113a5a45788d28a13e5c9350f4614a584f52735c4f53531426e4f49687d2842844d2d248c33c6711a2e44189198a28c529760284388da9298d2d25156d11a2e485)
(k 8 26 0x12616328452d3d28a5a45789311a24a3e89d33c4d8c50c52ac35c8f8bb4b44189f81b495861b469f97b042a7e2ed531775cc565b914747c21c7b5b44ad672c6186939452e229649c5d91a274ce97d030d716344acbf18a2565d83daa22c65dcac87354c1c5454f411f1354d17e074389250a39423697d2a24f41e83698a2bc6b8a6a4e9a8a98cf26a53c5187b25e9693e035a42a7e3698519256496935494409a61714f4838a397e4dcb194526a12f52ccf0d32e449cc507b30c51ccd1351a6418494a285d0ae1dc27d3d26a28c8f0872fc529232ce49c628a109f264bb0371861cc9b86195e1fce19891725cc5592f2a620e6796f3262be51c9393752c62c2b86328a20c2e8c51422fc4c97613e494d34acb3))
(br 162
(k 6 22 0x1520bf28eac97112b27c49cc92543085493612a2c85659335d3d0c6ab2274d692d05a26c2c91a1523542c88d2eccc88526a52c51c678a5a3e0f54d038ab22145d94b2a64d496ad2182b68cd)
(br 168
(k 8 25 0x52d4d08222e6b99136224e26a4c97906996d27c83a9a1565988bb2255c34c679921a62e92a26a5e4919132b6644609371ae60d6313f10655c8b84f97e50827ca108bada598832465d83e8a10c9174d89631024d4a90a10a12c62fc812f2134228a93541650db97ea39370ee63452cd75b4af8a3a4e1522e9231929f841a5a26e28e19e5f9932ee56ca589310241c5dd375b42fd5917f5cc4fdad24e324c6a2e5e41a6bc9832f662cbb8830b2326599731922eca5a6a1172fc4d4c32a624c5591f11733c6486496611717e3da7e23e4fc9f0a9b3635d6d09507d54cd34f433c5d8ad94266a4a26a35c419372261521aeb686ba0e152246284bb32641cbf4944f52d0bf2bc1f4cd26c2fc0ab4d449c9f1ecb69ae51c35d5711620427c7319a2ec324a38bb2ccc5)
(k 8 28 0xad96d0d309f0c347c308a105c51cbf2a604949d3519e2d22189b04d2ec49cd54f44294b1522da5c83d8c5296cc86654d0b43157509f28e4ac9b8bf1ae2641347117129e8b86d0a105d2053d24e96827c30d2b2a633c315172264d44d8a9092354528bb4f43d1711020c119eb6a5a1d4c29752342fccd17707b4ac4b49999e48c1ed531464fc27a95a9a27a629992ea354c28851f407f4dc57a5619e4b4618ab1726b97d2be5d44b44b54b1825d4be95b0cf14a48c6087750c52d3745c08f2844ca561ec618c12b64cc598ab1aa5f4578bf1342fcc50b31ae5f49514b5cc9391f08f8da4cd3517324e204284bf33409f35d470bb47c5c8a926c092ba8e23529ea4a1274aca68d710a334af95729e52c9193319e4dc5c8a918d24630c959534d579)))))
(br 147
(br 176
(k 8 25 0x12b029cb327c578d72c610e13e3e89917e24c6b9a63149b815d61c9f1825f8519ae2ee578389a69580da5f8a715e4f89316234d351563341c45088312e18325628c9fa6a24c6487d27c2c9570f6304c349413e2fd251a65c96901b4388539665948f0d31262c9594944c84995913a509671853046a859ae231422827d3b2e220c578ab1a6409354b42cc61a8a25e9182e54744ca183d89725624a3069685d09e4ac2055728aae89f8bf1342949694e30a4c8538bf28c2e4c10aea8e32461859a562e4b894f1466747d2860a12865d92b11361c1ecc31066341f4c92a23053d0a117e578528b915e4685d8af26a28c6198a25a4d46493a0c11029285f8af1825c93527a09f28cc5176176618a1a466b85447d28a27e9289926a69a2e2be16629d3f2b65dc669570b89862fcbe95d14a9e89289f986b589daa209f4ac6ba8a13e978871a648d07)
(k 7 22 0xaf8a38a145cbf81768baa22ac3d8c315e58d6b2ae23ea686aa560aca2e9e9822a296869a0e14b45cd708f98b152a889e847a7e214b39592566348fade2ac5bdc111f15635ca38771a6214b38c120e2c895b4e2de388aeaf20d7564564a74dc35c5f8d52e44f57d49422e1825894b4f46a94d20e334ae92d10ab488b85f93e26e9598a0da2566192f1513145645d19a34c5f92d13a514389692e25f535))
(br 98
(k 5 16 0x12526a8f8af035ca3494b592326a4bc8991f176176598bf02c82bc4f982b097e40a5a1824a907)
(br 150
(br 92
(br 161
(k 5 16 0x2a495891ad2574b88c31a62166b8a4a8a58c9d93729e3049a913)
(br 96
(k 6 17 0x25692830ab89161262ac9d92f1a64948114625c35c8f92b4fc4ad2308b44d6104f9592265aca69535bc9990b62423eb68831ae48c8989d16f614cead2126618b3)
(k 8 30 0x33c5f8d72ce534a381a66791e534a387117e1aec5a5629a9793302f8975745acbb2ca9f89b4945851f09f06792b1364ec8f494468ab16f29e6b8bf23e24c388b213ec88b08458a316345cad8c315621c298a3a5e2b6c18b792b2a44da4a4dc4951f13a28e46828ca91749984bccf13e5349993727e52c8f89b42c2562f8e21592c68b9672664dca394f23e59a9213e2a4698a31aeb489789b17e4cc9f96929e1c43a8d744c45c9595948c4fc4acd712f27c5255b14914c2b93329e48c8991f1065a47b117146b88a4833c46a921d449ada17620c2844994d524d6999312102b88531362fcb48610f21a64686a23e23c8591329e1d4ae89b10e25c5f969564256468790ea2fc4d05d87f47c9b8872d242c8988312e2468b89b2a423e4089309a4f845c8115237a3a89b494d508b93e44d35)))
(br 180
(k 1 0 0x0)
(br 80
(k 8 22 0x4bc2564589312e679350b192b45c9d94d2464bc4f89b1332cc05d25cbf125334a59891525c433d614fc4fd0b354398419860b199e42c2598b06d30d2516220c288970e617c9a8a72ec23c618a49473549994f13a4dca1859a5e20c43946047a2e584bb1aa30d130b32bc33c4bcb097648c4194d0e227e5984f98613e3d93326a2bc95a3e11715e28c8f13e48c4b93735c09f08f2fc6d26e28c578d7312176618598204bf13e28d175252528a4d41028b91f22642c918a310e4dc9987b2ae23ea58730bb35c5784f986978cd09735499)
(k 8 28 0x35c8f1029781c4c319a33c2c29f8959571c4ac9672fc27d1f040ac29788f91725e29267a8e17ea8816624c8119e34cab83911625c2cca313d29c8f0d22c4bb08b8c316224c529764ac678994dc608264bf1021d44b84f9866a8ab07d09f256369360ea0e24f8d531a5449b8af10619e53822cbf4ac608ab1041b417e3882783a3a83099e13ea88731560845398d1340bb33c1f4d323c66813e25c298770f628cb323c3487f2044d8d51822ac59027e4f9a64784c8ee28c564c126e2eca892312e2acd749445c51ae216f33c438b10f60a54949f04fcbf495431064acb88a31361252ec61a6e54935))))
(k 8 31 0x2e45f8731362cc4c87b32653c8f8af14633624ab190b2fe51c51c9b29e2fe51cbf1724ad5312b5144948f87b2861475442c87135448ca31a62bc839630bb3249590b4fc47c9f89919a5b4c093d0cf2acbe94513a4bd3506a8c12de4dc9f2c657c559a72fe2a4ce9a533255cba94514a324919472566445190b5c425e9fa26246545690a6a3e0a997e33c539661dcab93512a2a427c8515634d2513d20ca78aba6e2465184f95e13e0b327c4999e838b188314e8985183ea4a648a694313727e2e45fa0eb886cc979a934a5d4de97d0e648c2fccf0ee13e8388512f2a49aa4a54cb888393514a24c54c8399ece88d0d5334494a989f254494ab2da2749b94f51c13e1345da4a264a187b0cf3029f94f15e1cc4e8ab1464dcb493528a958528838a533c558bb2261451562bc4faba5344ea5e4dc4bd3f42d49)))))))
(k 1 0 0x0)))))))
(k 1 0 0x0))
(br 111
(br 137
(br 139
(br 130
(br 98
(br 160
(k 8 29 0xd71965dc418b333a23a289372924ccc595b051ae641cbd04e4a541ca58cd31e17a6b9a132620cadaf206542c28c8f21c28c5993226e56cbf09309b9730f235c4a92541c4e58308b64c0e84743088124a8389723c4e47f10b28c32d771b556c5988e8a2528cd29221c418bf31c4ec6396e16e2ccd5063a0e20c3d85117e2bc5486d11225c598d526e9e8102a894b2e255caf9332944896724a524ac86f0659162253d1062bcad88708118ea987b11e2fc2bcd516e5d89f95b1aa20e9294927a2ec418a10d52fcd098f08b2dcc3)
(br 168
(k 8 27 0x17b0b34e4b9ade664b1828c912f43a847a3a0966b8cb17322c4744a8bd22413ab999214a14a5990214a5085185197a22c4093d2bc5d86184f56f2cc2ecc9116838bf1390c3474419630a335c4b8af12d6142f2a5a4624a5e49e9432d68388e9250b6bd830cd756c12e4e8792765b4a497711e4f46b99617a28cc90a50a5204a10590ce56c2997327a264418c91ae0ca4884888f85903a5298613b20e25cc1902274498b312a30ccb089142518c28891c42cd8922c27252812a96b0a21cad97906f49449851246448c91462849793d1865d85d8c32fd530cb083aa65988f27a25c4e822ca51025089e95e27ad689cb361921443f99b1762cca305192a2044192d1a45f82ec572f42f46b86659417e5e88a27a2ed890a319b2cd2f4dc2fe9c8bf0f66548e8a12da4949e96e03ea0e64ccd88707f614a516625a2893d27e47c1d52312e0cc294a31391a42289da3a624b28b8a5e20c4f4b717e1c4c7)
(br 156
(k 8 34 0x2953d2ca2deb882a64085911642c619371321a4a5342104b29590bb2965950712e6044998b0619224e8409922558515d2ca5e84896e0325495c5852ee564d48712ca6057d0b7b229282ec813020651925187b12625c5791e10461820c9d1c4918b714c26e27e859222ecbf0d4b0a4f4c09aa102354c705512e1bc338af224063aa652ca18c91062bc9f9572943d8914f4be9a11526244c96726e16f5f49f89d524274c30976049984eaca2dc6a9420a541cb988312e28c548af17e22431d230f66243488393a14264864b022ccc28b71aa2f579)
(k 7 28 0x27553192023a7e2cc5d89e93f4dcb29b56441689d30226649cb594b0f6574c08975dc2755b13d41c2cd7d2f626e9192220e1948109127a54c9fa4a11e3249b8bf2844f45c4a531c4f4b891d5e427ab89aa27a56cc285cc53171194a515b56423d072465952d02ee4586d3926f4b7b2258c389752b64ccab8612966c4a9a922645489997a322929790c94b44a86b90227489))))
(br 146
(br 107
(k 8 24 0xa0986599072744382cc9d1ec584244b30a60952de5990b2b68388708331c5b97a2de584319530de1a443a7a0692745099b16e42c3d97e13d2dc7305e9590ba1cc3d93a2048f07932c2dcbb0ad94231c838cb28c2926144a95317e1bc9d19641c2e8bb11e31c4083c8750de205591f454438ad20bd4fc598bb17e4f43a87d14632cb495e2a66686185793b41ca584e9465a4ac8b70e632cc908f15b2a66386849ab362766e55313b5644ec9a95b27e348419862be56ccdaeeb0818e408c94e4654a13422a6b08a59535241bd8310666cac95f2b62969a85785e98e9685d8c747ca192f5445e433881059102564ba95f0de2dc579272d220d0b1611462cc9f8ee2b6478a9a3a60c31d5150452c5d8412de144af8af0d21ec418911922dc2964788330d3d0c70fa0a25e8b713530a6843b86f17a584b32b21b4a4881274a5)
(br 101
(k 8 25 0xc70d22ccbb1461164a8378ee1423984a90e0b323e28c5087354c9195e2c2d486382c8d28e83492e2722bc8f0f25283e8a1246214d487912e544408cd24c2a6116408510af16cb994a4743c92312e12cd499b10e29842ca51025481e4a52745f841ca10bb98e2ccb295d11e10e23c458b312a334a990708119c31c591bd393524745f89d0f258852842d6128228c6684710e47c35859057a7231c4b9662144990218414b5849395d2ae5443794310a529950d21f48e848c812924f4beaa624c3988f2ec2bc510f22fc3d04093a23c2725789d2249a85894a072509c933a102298ce8e60d25499228212a4e9510fa334428531392a45887909d324c3)
(k 8 32 0x42cbd18e2743e8a917612650824cbd21c2847508b1232ec648712c4162398f612232450afa20e2f69c9862165f49f8a098e8e83996e14241c322504498c354c2f5611429c89c8e61860ee4893a17aad84e8ea2dc274478730b6678af96514a2c6a088b186107255531522845b9062765857f0479222842549d84b10a1cc4484ec3f94b2da564428cf0e6b08911ec458af126594a088f0662a42a46f1621265085093b33648d070890a5195a920497976176504ad88f126116618b74f42c25d97e050a820423292f294669852b21e44b8511412fc2eccf1061425b8c30e26382c4a8a7250c488a8a824fc4492f16e5f4c58bf474b3)))
(br 158
(br 106
(k 5 17 0x1230af2cd6b0d62a46194b2f64ecad8bb19e1c4292619925fc83941)
(br 107
(k 8 32 0x9baba6049394b504b497128a28a4e85bab2594195392cc3983e8b7063942225410d2a88459220ee438514651ec2248311a26e18e0a51bc368924b43e9811460cca12ca1a42848d12224c295850ee21c56d451515a42647b07d41c282529121ccbb09796654cb493f20e1ccaf09d1265f82ed370e62644487920e4fc5f9812823088f0b30595148f8c098e2c2309b30915649384e8a15041425291e0bf5ed3513b2c28398611e31c9b86f11224ca996b26a1124dc358690de28c3986111a23c504bb10ebb8b495e112c28a5a0e658458af0d652c5b87719608b4fcbb86b10e23c3b9692b628c5f98641cc9)
(br 160
(k 5 16 0x8f0cf20e1ec329b32a65644484b4979661775fc659612f69b863ae255c93933286528c316e5d89d)
(br 101
(k 8 37 0xb88bb0499764688726e23c31c4dc3998f24e4ccbb8a32e65aca594307255d3926a14a4796211e41c2c5371444b81bcb11a41625d99e1624e43d0639624282893a246618ab85e166258790b12a41710caa995f276214a596b2da12eab9931395148b0a56a4838288ee33cc91a92e2b48649892242bc4389307d324398c31c42ec4789d2da12c388c3192c684e4b105997128631cabaa25d88724625c31cbf1521666186493961c3cafe0c3912289570a9325590595872a625aaba72564b686484794a2c4398b698eb889dafe1e461)
(k 8 28 0xb58a2a4616cbf0d62bc5289914519ca89331460e6bd96f26e09d2fcb708352c1eccf0c5861a0e1ed392a22645b832a9629420c528a933c22d8d04993abd85f8e6488998a4aa6ad8079254b31164891e16b14a28c2cd0716e5cc8b09e55cbd88f29663827262d3f0a89269191f22c838831466493b0979772a628c418992b62bca10f61712946f26a2144e49a9532fc2c45798b28a5b4af9652c24bc634bf4dc2fc8f1513246184a99e05dca1294294511260cc229892cc4387b11a594308c35249d8b72ec17eb597b01f44188f27259aa26cc398850da2e2838870d25944698f18748c618c916e5dafe17e1ec4c8a908b3246785f97623462ca5276ac833c6517e20c369610d222c1f4c90b32142cd0711a25489)))))
(br 164
(br 80
(k 8 35 0x1225f87b0ce0932041ecb32a623c639ae10e458a91375044dd390a35dc5789519a0f64eca988715e2544b88b0c223cb988d2163246394a1664186b87711e14c23c5984693a1ecbf30c1534e4a09333526ac4895b276214419350c211ca528a31c4688f0e65942e9af3261024489313228c5f89796e324bb04694a224548af3426ac518c910e2725f89332c35c2cd3712250ca994121656c9f9330d72fc30c5994b26654d711334ecb2a0e2b617e5849694516e5990b10641cd5)
(br 101
(k 6 25 0x5d811a5da5a164358a32864ec1ecd711e4dc811262cc3c8cd12e14aa08a92660af0af23e328470af1bc6b84698e1845494a14a4988b3022664ed4112e2823c89d25425c4e88514a23a288d70c6648bf11d1c435cc3)
(k 8 27 0x2cc510458b30b312cbd2442743799e234084cd1022645489d98b2942cc5288d1262646488728c0a51943995903ea5a4dd6117e5988f10e14a4c83e9922dc4697616e308475372a6a0828a504bb0c624ca50e21142e8cd0da1663c84091a244428bf0af23c39822ca53242eca093217a268648b7176214a310b282234b093a09d0f65b96b0da18c438cd0b728c498b32da5642b88f19216e488fa6b826481152146489aa02cc8b126b19a912e66c6188d2f4174c70c205f922b1946186188585632764dd071520812cc6383897e2241665e8c317e2c8611322a5390bf1630f64e4358632cc858e61ae3382d235d3908e174a295918e24ca52821024c8528d741c294af1522fc618610e65d8cd8a51351742446b0bb1cc54d390de5ac548790e2678176328792cc378cf15e22c8589312e1143888711a2a4294c30a62fd710bb2724ec2f8a910e22c618a32fa0f64888935495)))
(k 8 26 0x6587b11624c5794a32427e9a88d11f0ee234a985d89327ebf88f15e6a44d5a31920956852d294369ae1654fd710b349c14a5d89348c1665d8a327e2fcc59750dab180412943e9412ca214c586d2cc5786b18623cbb0a5282658648a625c9f96217641815119620cbb0f652b4263c378872d6324618a59ae594be95d32a6044892341c26aca811a5fd8326ea8859aa652c21c49aae23c4b88315e12e858c329419666d232ca42d451452ca5f483b0218648885945504648b99072826b848a7e19648cbd96b1223242448b0fe4fc8597e9c89d91f24e52c9c90b15e20c1dcc30d624e5d89c8da0ee6485f8e64dc918c72dc3062fcbba72244858c923e56cd5)))))
(br 100
(br 107
(br 131
(k 6 17 0x2a4a50a118e2745787d12261423cc3494448548ad0fa2842596b21620c578ee24a3985499610a1f48115112550475057ade2fcbe9511466289286515a314bd)
(k 8 26 0x21a2145444f417d8b2bc408c713a1124ecb726613717e318aca7a57ca599b28c224a112d5c42b26292528a2344083f09621a4399b2be4dca98af32c0c55c4a48af17a4988d23a5a4b08da1261b4834fc2156b086a8a958a0828aa09261269392b12b22c3152f2241252556c4345a58b1225442986d12d2848e9770933150b05494518e2f8459452fc47865946434c310d2a20ce21aac8c30a22044bd514fc368a0ae23a8658a0ac24b49b8512be52cb893d06d5645650d4d42b4519711522bc6188313a16428822447831d495c49b8a26542caa208b544b898a0c30c323c8b26e508314bc9615c4d08a917a224928ca1421222846191e20c28537065aa24e42892f30aa284713a18e4dc612b29a8b4856977256a48c526a8e819431450916618ad09a95a24c4798e0ca314b08892164cc9b8ad32c2b4bd0bd2bc314a9504a5))
(br 101
(br 162
(k 8 24 0x292489512c25c49a8228a532a58492850a6a2a2c48a99121048e8630711dc4d4b10b15642b4a88772fe5c49b96d50462ca193d36d690a082caa25c5692f24745a53518ad784e52b4344ac1f45d9612821d44e9122c25485498628c428b12045245095124a5048e81dcaf146448408a93142845895a23a4dc4955f1694f4651b6179284c187723e9a84dd594353f09d116a58ac89710e2bc388b10b25445182053928452caca4a3124485490a2b25286250d0ca4944e9531612c45295a2a22244b937102434c510d11f2b5350928a92723149aaf2a0a4608f434928850e624c2049d1120e2568a894a0fa23cb110d28c2054111d36ccf)
(br 52
(k 7 22 0x1411224744b861162565252fa09123a5f4aca4ac28baae2234448928e614a369370a09224dcc095110e144c507d272388589512da13a9291f18a5683a8504a515a1ac9d95711241c29485274b491d18a62cdb0411614942a8650e20fa314388630da1543989322451935122234810a58d4a7e9a89aa723150d)
(br 41
(k 8 24 0x871231f44b8a5a6a13ac284b92215abe89aa1a1b64348395e246434498ca15e678891332a29b822cc509120e47c9da4a2ae30aa9a4624aa48aca7a13a9593509d2a622c5d8ad59c12eaba1a49c26a91a9612d4d5371230fa4dc4890a1264dc568a893a3285790d2a624ccf09d2258709d06526a458c5051494548a11b65287309a92e25a4d44e53d48c54c40aa208525c86a9212ea084099e19e2fc3e8a11cc2957d1351532956920eb8852d3d08398a96927159494274cf09d27a9185653d312cc892a3a1423154117514ab084ea6a1b62057d0b08ee1f85693d26a5b48ea6e04b887714bb91633c6d93520e20473137246274678ca2b221c4b8c54359d)
(k 8 25 0x24cb08a99852b2544469692c2282545754dc2947717e11a295350a528c2f8870b0916618a995e36c5249e93514633d0d10d15e244a891d04591e11e678bb2a2a990b4940af5445850b494c290d1865f49a85798a21a46937146408ac98523a1b4229371374d4b11591251f40c612c6794a3153723a504ad07d07708f18a11e468c32d22753d2462c48389695a5f4a50c52445a462a7213a2284e8aa20e408478ea09ea4662a1a27a23c6290d614434ac82a8e21942948f162504c08869229a84e87d19e48c839852ae5a4a598b2fa2445046283e94a41c919694f4855c41f41b50d0aa1cc469692c227292848a6a0ad1dc8597d171184a5062ada26e52a822c4434a09b61622449c88d352408628a5052873126a98fa1c46d88d0da6149a8b14743d))))
(br 95
(br 131
(k 5 19 0x488870c617a498b08fa4cc9b86d0b250cb882b65eaa6628428e65441c4488b16142f49d1b6152618d5)
(br 145
(k 7 26 0x18e0855ecd598b12252c9c86d13a504328c48852969a8285354948b1412f4564228bd3142f245a1a4984990635455c5715910a5843684398a18a868d50435044f4869120e65849aab60a91f49aa4a5d81355444d462af2434ab91618ad581a58921ac18429352c4545771510f4932b620c2b8d55ac2ec8686347c4342eca34ac21a5444b8b105f0a24e886ab2458868da2b25485708b354c3)
(k 8 28 0x8b21a057a164594224412c4d49327a15a318478a130c5e84507917a628499120935a50d25c1434945453525c8694933e58c8e92726626a9c94134600c1b84b97a3984990d06e1cc618c720c614284772ec2d252c5a50b25cad8550ca4746d13d26a06ea09b6087284d50bb17a2a45889110e4d46184792612e6d90a059282a294b272282a49592861d48693515226abb91f3261b4998d518a2453710b2b60ea1a44687315a2f46290d25c6149115e142458bb1525182d2a0885ac24b93310e52c25d5b08b54439825c8694256c4787916e2745792615ac28b10371c41848315b28c28cbb4b41240548ba6192d26a5855b16266c638bd0ee11c418864343782f8ae18c1784d46d0ae0be4943a8a20c6628970fa23c1f4c71793228688524c1462bc4b9264345088313a3542b99b22409716162c8b26a61a3e126998c88508c5224314a0a72292288c48a12928688510d4d50b14526a1aa2bd4136d3f)))
(br 88
(k 3 4 0x19e42c36925)
(br 98
(k 8 34 0x2e29694110a5dca5856c6048f2821bc35840a462164e95e102a597f09615e4b85ba6e0d69e84b93f27a8683287121a1bc409950965fc25c9d2ee2148b142498a585288710a5dca4a821ac4185f13f544ad8970b227ea29232fa14b2f49f9514dc2458525a1840ae5e8e2354448839424f4194244478750b23196715a4ac18c8913f1c46a8850d642c59d5b0152848b0d528a20e9cb021124e49fa1a06348caf97d28230a9586b26642c2895b12e41cb78d50714b486ae251868ca592320e23c509261228f86b10a5dc388da08148c30a9c8ca2829e86d123284518529aa2465497705341c41c2852d1164dc8f139434bb15f06548c4b8504a924652c544b71769e8478834ac25c25a548a64fca898511ebb84352328c1e44787d1065285bc9d1aa83986173504db)
(k 8 33 0x27e9a8b4b72216d195e24cbb88302850b22c3283899e14318e20ccf11625c508228fa1b431c5787d12e52863aae0e6af89d0508b48faa49b52861d4ca8b3b0a4484bd69434282ada666d82949a9b649c26a6da8a66c36d911335f4b8852abe5cca592d0a5504504830db1941526790a28436c6392d2e64dc379612a252c4187512e2153f14123a2148923c2bd250c726e9c89f96128cad0a095f2764cca526e5dc4790d2ec55d2301843497108ea8637e4f48f5444387528c548519421b44fc959b6568a89765846aa0e2a25049a92f30c19eb0848c6128c9b8a515323c2895118e5e8505452045b891))))))
(br 95
(br 109
(k 8 26 0x551371aa31cca832a8a9a96d21a21aac8adafa18a34823d3726611ead8b29663145092b25c3548920e18a8e89b91d26a2ccbe8c521a4cc438c35241aa9e9372b24752f09d0b747569165266ab86a8aca7e9c8ad81ec5110a624be91a1cc36895a0e5dc26e26e509570da634beaf25d49e8ad12a4884e49956427599112112254b335e163514c992f27e2bcba9952ae274b48b32b6c596d18b14916e9ba3a1226286248f5845c40e621c458af56d452721b4514892ee256b480cd715b44ac99b3e4dc274aba3a0ae56c9113741c5d9aa31d410274972b21b4958b0a7e9a849a3a2d29c88ea0e55c75)
(br 106
(k 8 23 0x2cc42c4e49688d2462c86693210a5b8873425082e4591840a14e43892a2145e8b91321e82f09ca7a2648313903c8b25095f30c06eb08ea0b89492c25b4a130a9cb020a22e4bb04c8a3266274b293530205f48c4590b112524a14e4b895f2b64884fc5c9228e82852d3021121225087f18e9e8bb135254524411894e44e461a8a27a6684acb1a6a18ca592310e2dc3a9391762b6a499558452c45a3aa0822d390b92ec3e91d16e42cb112d26a4dc959712be48d0d)
(br 93
(k 2 2 0xb6925)
(br 94
(br 160
(k 7 20 0xb18bd92632285a4a4d4314c70e64dc21663a92126274a49770962645b9371524d4399ae11d274578b10b22549a89730c0a24993312542c398ac9862c53909b9aeb082c85885123c6389126e15e5182255b1ccad04495725a4e48b153107514ad8c352c8e9511614cc9b9660ada4a448c51524d4588624b32541cc8514528c7b05996e1ecbc8b086f4946293720e54c638c3316958ad96109118a4e4bd83d9514ac56a4a31d23)
(k 8 19 0x4dc5650d11d25c9995b172086ab24952d1721863486b9222969984aa1650d611072c256c968248712be56cbe8c8a4a4744bab212285a8a17225c35c7b4d420eb0a5624a2c647cc6ac2918a58970a9a968e84743992e488c30a31ecb584754b2ccb181ca561635f55b1d74b42fa2353529656c8f8c53222969293f2864b461a46a884682e57717d2b2838b71070e5610b354407b52d7d31660cc892f1652342dd0b23a4d53f165151494a28a21914944b432925584494b30913144685c8f624a28a469c84685926e5b43985b0ea42c24cad03995a5996226a166928c521a1668e859b42166c28154c512a1cc5c89713a4d4116bbafa42cb092212b4349296b059112254931395844ad8348c494b117d56d81))
(br 97
(k 8 19 0x4d5410b0a82315392b61161ec5848f27254c8684c9666b82441664891e4c9351525855908516114b4944294927a9a8510489424693a2b22a64ca0e0c52c24e84ba1a4943da460a881eca12356156c3e8c521a4bc24a9aabe62c839572a6958274a09352cc3e84e49927e41c96845a82628770da26a5488d4741e42749a8914f41f5592ca5b44289ca4a4749684792b08a5b44687902a3a96213523aa58a12d2494968950590912469a8a8a3a4953912320cbf8a59ae25a48d2b0911624955b11d09123a589591062a4868469aeaf858a0e28a474510b11a4b9)
(k 8 35 0x2da9c99121cad24a4ac5789111e2e412a508751262da644ad15214d0708e9722444752510a3d815f05e12c3087925a4e48e87f12e4594b092194ad0ba08b2c47d2cc448a107d11d0a22c43995a224668a124c2c47b06920c2828e8a128c2564887d52422c3987d1464748d0a12464945844e82d10e18c4187b0fa564750925b49e8b12a42ccc514909191642c2f9330c6104be8cd1661ec9683b942a8a1a1495048f8612c24f4a890d0ad2824ad350ad2c45088684d4b32b43e8a12563143f8964cd3704689716218cab92b52caf937142224919725b831d3f0f62d82e456a7e24a4999609d0ea12b2b53511a1228583a8fa28a4492d139474104a4a8204b1164898a26a308329422c4b70ae2546385b11e1ec99))))))
(br 145
(br 156
(br 80
(k 8 30 0x16b16b32a9a9432ee55c1666aaba4b41dd3d2fa0eabc89e9352fa2883faa60b91023db12054af24d46586d2a2674b90b926a30cce93d0dab08cd15eb28204c349430d7110e0b928a31cab9861dc15d2b1121fc66cd53221445bc4887f16e47ca88954f4a51790a5594c50c3166196b0a821964683553d2645ec3543a8af4aca195107747cb99352761664ac57ac2166928b18a616c104958a332c1aa3aaae196a096205bac64dca193f2ae1aa9d8cd196598992e6494a88c560c58416d6f2824ed0709a96e1aa3d9432ae1aa619512e2504928811160ea0fa1aa5c97d2042188912222c2f8af5846689707b32c30c870598b930c6a89719a1aa57962162468a0a0e2646b04a89d18a5fc205570b15bc3e89111a2645298631c83858a7a1cc9b9260a89622bcc314a31c2c5071122649e8932c64dca08b31965d8ad)
(br 106
(k 5 17 0xb7152b08378b322c9e92b15e08120ccab224ec28ca52e44e89928207f244c509111a2044c8a098a5d8b1)
(k 8 32 0x8d32c1dc25c48996494438a32e49587b1161351b4c596619e4c8658b61663284c98a1574941223d9452a64f42b92b2ae1712944a9b72de1449d94524a58835aca5c9510b9684494af03e91a4f4a1a0e2ae1fcb0966264564c50929223145d9db16cc302749d91f24a4b4329865c8891261665685caa2264194b298a18a518bb2f414a204c515a166b099719e2c2494cb176a085841ec1dcc32e4a18a91164dc3983d946166838ad2f42b86907f54c6385c90e17a5d85c9612d247ccf0fa17233c4944a98624422cad29447c2cd2512b25c578a915a2ecb70958652f4c531226a14ab2ae21660d6b08c550417218e1cd410a25e8cf0fa172314a50bb1743157131212a1d4b494112234af215a33c2b452cc52f4638b5a6a1f4930b093a2546785f0ea184408b70fa224498a32822948d0488ca4c8294914f483)))
(br 106
(k 5 15 0xb10d6031ac614a9e94327e55cb319e418b1a0e334c089109698a5d88d)
(br 160
(k 7 25 0x4f40833025e8cd61ccf89298665c52cc52ba1422c44b86b0e628d3d2f6146b9862a764dc1fd074ac4fcabb060af2b63344c8a5142598572b41612f4ad24c4ac4ac6296513a9297d2e641c9a96118e4dc668b158c28456cb29791421dcb08409669293d08130c2b8493021cc9b9351625d850d250215612a2a28c735e5ccce89927a2c44e9372b42c2598b224abc859b161612b46b0b326e1ccbc8931e46197b2766788d12b24a4f4cb)
(br 146
(k 7 22 0x336a18704c3a56434564ca99f2ea5dd2d33a314a198b2f2a595b27a4ed650a51062e4bb8c318a2457f1615f40cf17a62cbcacaa59452fa5dc5898158c65859b12095942434418951221d42b4bd23ea889331a16e2cac397714b5bc5e8bb2cc9d94327e32c679a52fa5fd35)
(k 8 36 0x51429425654cab9633326a4bd96b434a18972fa5a483a8a244b99711961f450aca1720bd2e41c42cc8130c2546911a9584b99a02f9429594a08d2e4b885ca1a5d850a7a03d97a8693224c1792c2274b914231c9bb36624498cd0ae57c4c97711ab18a28b3172568144b927a2041762f4b9ac68699e0cd27a59b1a1864acb087714a31c4ac469722b49b98d32d350b308d0b893d2e4d3a5650cab98632c67865b1a2563a85cac6081234c89221421969e95a2f4b105299e05ca6a54cbe8570e62742f89314620c5490714a1f4638952ea1d496ae258c254638b12b44484f2ae46856b1a2c64c84c90d26a59830cb31964345c8f205c9862ccc192d5c48388918e55c970b90910b958cb31862ec294892dc51425a26a4697d0bc5fc97434bc85cb0221abb8b10434ad26e50d612a25e47920e30cbd5640832b25ccb2a5a50c9b93d5443097731227a2b252922284c5)))))
(br 106
(br 142
(k 1 0 0x0)
(br 93
(k 1 1 0x81)
(br 80
(br 72
(k 4 9 0x22c6d98a1b6ad8cd21a2e451961)
(br 58
(k 5 25 0x12b33641ca193f2ee54c3d97d27652cd499505a435612d62c4c0816ad257c9b8868fa598db)
(br 131
(k 5 14 0xdb099a5a2e45894b26e292e29b32d623c628a09b69590b)
(k 8 29 0x1354f4b494536c3282dc7307b06b2dc10ca50cd15c31cb10b096311a4f4a596e99a822a42dcaf11e0419ab0f652d5b11e5ecd3a826187d4ac58d3f0c35dc4fd730c70964f46d8410aa1b6bb94b3022c2a29730fa335391911714e49f84d14920420cc32e42e44ac572e65b49e8610b6504294b693527a6687d0a60f436c8513a1fc2e4529061065489911a2c452c3596e23d370810358529b6a093f2dc16e3998e2822f87d0db1fc4f48b0668e60b2458531064fd3910e2a44791212b18625a9c9770b92569b96623c4385983583b1721f49397356cbd93b2dc13722c418a08961dc56cb708b30c4b53b2cca50a0a729f8ce2724fcd49932ee224c09712e657c2c95b2c236d0d21612b2962c4bb9332cc4fc4ad352ca54c5ac95ad22d6bb93b2b60e62e5710b343446a920574ac66a8242c438174329721f47b1865186197725a18685887146224c5))))
(k 1 1 0x139))))
(br 150
(br 60
(k 8 34 0x6153542c9f86d2b22bc4e8671492b42dd6511e20c448508ca102599725b42953d13224c6949a895aca6185b8ea1728682e4972922948e8712f423a5888915a2f50704b98624ccb056a1a67841c6394a23c3495919e2f48e88d0b120e1425995aa08598cb292504504a120e24c6191d5d4282144c30ca1d42c86d0e24345e9ae0c214125c528b92f4b89630e224c4c8a118635c95020ea08952845b87d21a2e45ea5635cd498d12658caca4a0810511022e443823a3a184bd0e2284970a524c0d841c471414ac1f80102e5dc8f98635c1890d19658cc5)
(br 164
(k 8 25 0xc312b2f4a590d196a29a52c2184166529771962f4b99850bd11a30cc48b32e432c5999e0a5104ad1692568ea6a19e3e8474c333a694c29b1322584d096b27a2245686f2da1543e8e214a2f5750cf0b0942624839a730cb687d1964a817a22c578c716e2ec5995a35d6123aac8294639422243996308d2b45b84b97a34a8ea8219e4e45d8d717a9282f54116e5bc8693728a1f45c96b2b26142f5510e26282a662a3a504ba8a0a4a1dcb090726a17725ccb21a0c5504a105283e92ea28bd36a16ec498d1963629c93512a23a628612fa26ab09252e432ccf1355643156306791a3145e8b72ec81)
(br 142
(k 6 23 0x14112b30a5dc839590ea1cc2e8a3204659750a22da3894526a4b9691621672a24fc8f92b294328830e2314448a097a4dd790bd35c2c4cf0c72a220e5896917632c6794526a2e4ad)
(br 80
(k 8 31 0x19c812ee4fc358710ea28cbc8a912a24c2a8528958aa5c44b96620cc3176234b187310e26a0cf89aab674d4518eb0895216134a8a821442e9370c74e4d71711f40a894a4bd6530cb90b924a0b22ec8392a12515e5fc5988b20e658772c62a25c9992e22dc2ec7d26e528a89253220749a9415942943b8ea5885885981dcb12ea6242cc812d2b098622454ada0670c30b719c6d26e024a8859294549450b1254b5a7a2a2868598a52642942ec9c92b30cc50499ae2ec1f4c721a32cad)
(k 8 30 0xde398692f4858870bd2243e8c30c34f414656856a7219c4e49a8af0da2a43e89518e2b483058a7259858b2226a16261ae25c8a8856c958591265dd510b94e49f88715e5ea1a15a2c421cc726aa085699e15130c9a9962562b45c8e21165e49a84d4cb1861ec1830f61b44386f12eb88b72165284d029463aa2c2a6a21633cad0ad0a502333cbb03926a63c2c86f0ee1cc4b8f62a29585d8ce4a9721d4b10b91a433ca90b095a308a893d35c4484ea1a1624c85c8ad1c42763893f19e12e5c8b11461ae309072f416135cad5048d0bd2ee5444986f2d65f4b895921a224439390e21f45c98a21a0ce5895910624c518892822f41125996b21632cd98b087513abe8692b21f4196928a098a1cca50b31864a83385921c2f4930a52825b88d0a8a564c8ac8b95c42f50d1590b0a565ca6a12a2e4b10a31726792e58c2e49d9511122dc5e9412ec81)))))
(br 88
(k 7 28 0x3353d2da1dc478a515e16c6787113904ea7220e9283d1071e4428752e228c3b852a7a14a4789fa1611e398870cb2b41ec6197658c2943d96e1661558110b2bc30ccd26ea094212b2cc508951222ec5e97226a8e842c67a725445b9592be52cc287d23a4f48d)
(br 92
(k 6 23 0x11d14a714d294521a2743ca962bc4752b276234658cf27a2a214535065a7e5a4610e228423a5e91617a234489590ce5a46b96327ac08bb)
(br 103
(k 6 18 0x3581c4ad0c265856a1a2825184a93a26a36ca90af1f432d1d0730cb2bc911021b66388f0af33452c8306321a5b8bd)
(br 101
(k 6 21 0x8113a125514204468a513f4942cc4b8812744950758417c4d445ac295841cbbaa2a993d30c3989595a26a63937285410d22ecac91d)
(br 70
(k 7 28 0x9a9b650813536ca58431221b4bb2ee2249c97311e26e8386d93a28ca110705657c3686b95e272ca8409061344e4950ae1cc47832912524ba8db5845e5530528529b62dca14f43498150430c5b99a0d72943887d1126395923a2f44fd0d)
(br 165
(k 7 24 0x18a5e8910f24d49e81661614fcd595130d2526628a9a861ae609aab63d93f0aa21c6385f106244a31321669e816e429ae4f4294952ee1b44797626a4b8619773144fc929120d64cc4997d2e64fccd5042649a8bb2b4839423422ca959390fa58c6b8bb4342949a8cd2a64ec999071324e50b)
(br 107
(k 7 24 0x528928959860c44589315e2a65d83d8e64cc9c90223c494c72e64dc27e40810a5b95f2ca959430b74fd3526e4ec4fd390a51864ecc98af42c14a9289fb268389f87914621c9d92b20e23c5ba66b0865c8526a1bc3988f272256639732664dc5d0bb2b44c8a98da94a9e841ca49026284291233541)
(k 8 29 0x4fc398650ea284408c71326c418a5eb020b597a31d91564b489517d58425ca52a212e9e82b4bd23a9a8474b71262a44e88ead2224334b30ee2842dd2f13f2642953d0a6254295351331a41a4af36c25e2bcdb2ec4d44acdb2c22942944acc32ee0855a49f88715e6b44a895b2a314be840aee4d4514ad27a24426e1544988b13d5dc3f9572ec5784b98e3145153b0c730c4787b294db0c31d4a10638b2a6a6443da565f49f97328655c9d92f0c527431d4936a69cc5861ac218a9e8752a6ad8408959661861ac4893d15a28c598732d25b96349436c6392b47410a1dcda9a518a5fcdd97332a19a31499b325f4db26a0c74ac9f97d25e314d398b1464ed5b13a1d4a996124a858494a493d10e244578ad14a24c9b8295370459b6638930f642ca495715e494bb0a2a4a4f4a990b18e28cc512b5844ac628ea18e379424cc8ea0e12b2cc9d97aa084ad512c654c9c9692b24fc25cdb0d22ed0d))))))))))))))
(br 109
(br 133
(br 100
(k 7 24 0x2820754bcafa8a1674ac63a7e54ca18b3a66614bb89f9334d48384b831cabaca1cca4941097514af855062568568310971cc4185d13530c4e94a14ab489a8f65542b4a90310e6434af967314063674a509b15e4d43b89d15a3a84b8ae15a1f85332c5d82f8c70aa1b45d8ad0ee2bcbf14316f4fcb0a0e96863828263a5e568890f620ca790d14f2bc838bb33c41cab89f99e4ac998bb17e53d1d)
(br 95
(k 7 20 0x5549893a584c293315312e08725c26cb72753f14569c274988ae142b485549d0ee8e8968a7a6abb85687523c12ea0abe26a8684484fc871312dc999422ec3692b3544b426cd510a2564696d0ea2748e8e19862823489c9225944b42f95a23aac8bb41c0652348e8a0a6257c8692e23c6a95e14213228298865a3a0d4498610ba5a4ac8d54fc3552f2562ecc712d14f434e1)
(br 160
(k 8 21 0x1960a53145c4bb12233421ccb0c32749c89685b2e21328399519a6384fc994d41dd5f284514631c22868e9330c71454bccd8cb2665f44e95f1c2988a98b718e678568c3116224aa88512a20c668c71762dd6115325657c97866ae21a42dc3f11a4d48e88395f4c42be32c459070ee2b45089526a9693a18a4ac6326653c708384ad0639362b44293329e4ac9789929421c7095218e3188f11a334af8af4fc385610cb15e50c9788910a334a788133c97)
(k 8 36 0x9789a86ad3f1670d255c478733264ac3b9512864cc14a9f877266a28b2ade0facaa3a2844a854dab4d49713f2342948e8ab91a1dcb59312bc2ca54c9711e5543c89312a584578a116c1bc2b4cb0ae23c3d84712a204cf1455cc18a5b87712a24cb090d13a23c8311d30c5d85d8a9161142b2a0e1352a21fca290d2e233d650a52b49901429a98e24c4e95711a5686f1865a4408bb18a9784e9c29694f030ca532c6688518a2544c9892e24aca792f2664344e95557cac8d5))))
(br 142
(br 100
(br 103
(k 7 24 0x2a40f24fd4920e08c43aca06c5152f0fa11e4496d25a11e50d4f1375644dd7d04484495e2a436a6e11e9d847a5a2ce5154129ca883185b0ca51423c348fa19c3588509710a4d883167224514a912d21c3798e28a4bc3e86d29e1a47309fa6e4bc4d84790e5ccc589fa82a986149310e4b49a8194af23555032a8a658bb)
(k 8 28 0x10a26e5e4c397d17e5cc9a92d282348af2da2a44b41ea860d2a889b9430c2a485dd3714c544dfa0e25ac7844aaa2a29586fcaa95714a9fa8a0be4fcc59512ae41c8d04783e98e9b85d11a1ccaa88926614a548448c511c9585396951469d6717741c34e53ae630c69caf0a716c6589b97e138b48c51372fc569432ee224838cb2562145a4c715c13625c398433144dcc70432fc998cb1bc4cc478931872b4c59551521bcb384d8ce1524dc5285b1aa5cc3994912e8388909732c16725cad2865785297602987e4bc9d12b32a63c1395e1b4524ad1762a409c8f035b1250d350695dc514cc97720e314568578da4d45485a27e23c6a8b653a760a2a7e25d3b30a66c4185288113a14a4b8c74b45144baaa25a3d8549852fa18a968d21dc2ec89197136ce89f92d2fc4ec969432aa2989fa2a29e5553309d41c87))
(br 106
(k 5 19 0x428892a64d44785f28230c838c70ee1a44388b122166578bb06929c1d537)
(br 99
(k 7 22 0x9b0478a50fe5142a43e9651a42b49d25c2385d0b22042e2124978bf0f24b8ad0d2628934b43155518615a2a4aa96e27e378bb0458bf0b69f88515a1f4a792f1064ac4495529c152564448a712d0a799e24d3f29429c8b13a2fc970a72041cc6f06b2dc0f22dc9720cb592f1769b8498891022a43186f2aa29ccb)
(br 64
(k 6 23 0x5c45393730623c54cb4a8a0fea099510732c3484d9861523784e90e2444488d0cb2bc4dcb7183214971372ec0b74b49720c60ccd)
(br 95
(k 7 24 0x21c21c60c25c5b8aa966214289772d2b89591d42dc988d229c8393a2a61d44282dd535c4a292f166568618e20692b4618b713629da709d1972b4b98c35bc4483158324413f5c4d392e5bca986d0f62248a90733a62c398912341794b49988511e2248393a2cc629410ba5480d2a29872de27e69cb796525c8aae231443977262262568439330ee22c3f97d23c1529693318a2ccb498b0e65f58315541c2822354515a4bd2b18c29c568751662a537)
(k 8 29 0x322176538679532e65482d0e215e2c89b054c9b0e21a4314b72ee3289d82ce32aca50c218513160e49895912250425e4b46514a5399e0ea2dc4998a9b8528ba0ae448a990e4b8a29860a51865a49898b20e5489b10e144629770c2a8a24c2886d26233cbb9070fe2c87132c11a56819456a8a658de13b0930b718c3f98a2244692e1b4288af26a654b888703595a2944d95332616ccf1863c86580b29692f0ee528b70da5c43886f10a4d4ac8750d22bc448579964b93a18a0ad4dc0d8311123284d93a4c44786f26a30c5d9060bb0cb25c25c692622ba3c85d91e5684b9061644888910a0838b215cac88308b524a510e1f44986f2ba23c3f9510e20fe20c51122628658752747313712d2355507509b274b3))))))
(br 151
(br 112
(k 5 17 0xe69893554c5685999e29c5d4679354342fc8b1373244dd3915b4cc14a59a5a19a408649524fc2949d)
(br 100
(br 103
(k 7 27 0x3507309714e5796d0450e63e84dd0d0b4454792b4aa82344995a1b4a08470ce524399772da1f49f90f19425d5310d053936328550ba1363a9512aa6685789715c4345691225a2c84b90a0d225c1f4990ea4544298e0af4dc282454a728611c9a98e1cca50a718e2948789726e15ca90a28ca26c4484dae63d83585326e408bb)
(br 184
(k 7 20 0x1552922145553521e6387b12d514284a2a822cab48234b488551425d7717656d5f14526a5057d0a294a9d89d8cb9321369faa615a26c25d3d1af4d45f89e8ca15e9f8a20a6504639022ca2b6399b9145504d18852ee6285084d4af27a538c71762fc28875354514ad9592923143293d1aa4d4bb8c32aa12e514a117629d0d0628a094e4c8510cd13255c9f8c5136504528572b42fd5306a94e9d857902132638b49551d515)
(k 8 25 0xa4a5a354be8a89452aa55ce096725a54c628a4a7e14e408c30c52ec5a4a916756d3b35a14e9a89693b137504504d516731c1cd3517ebb84e8f612e4fc4b5776e44d49f87d0b220430d69112314750bf4341d44b82fc6f5149f8d510a2ec28a354a710a28aa08a929429457a6a12e5dc528a91262ec56ab61692fd5310d07725c5489d0d619cc3097186294a098aaf8538aa8538aa8d52fd5f2825a4c695e15e288538d20d64d8590af4ec2fd530a72ec428c30a72f25644488d10a26c4b8510ea54c3994a17e6388110d31515)))
(br 135
(k 8 36 0x294b398e1dcb789a95a2aa86852aa60a531dcb0abaa69d8a0a6e0c726431c756e42046389b98a1dc3e8de22429463b4e2de2ca62abe1425044a8c50a517c59852abe5d8a99352342be4e4a5334434a09532ae594d396f10d4dc448c72fc27a4d49c87d2661e49d94227a5f486915302594359312761d49c9352aa27a3e9532de27a3f966234348910be59c4e4cd12a24c9b8990b731c458454598e65f82cc9996e31cc30b32ecd51512825b426c3b8532944348d0be1a42dc910fa5542cccd0b32243d87f1260ee5d8a9165204b899e322554d297d2d25045284c8a52d21ec3f8972aa24c458e61324e9570bf35415a868972b65e4aa89d29269c9d95f2a21b4b88d523425c950cf2044dd6705b91a2ccbb0bb1bc2fc4b9860110fa5288522a2ec378bf0ea1acaa8c31263544097131d59)
(br 95
(k 8 29 0x11a11a22a4dd4505e47557d314d42ae9b95313a4d8c502dcbb8a913229d5f08d275356544d41444ca8a4dca496f30254c868c555421a4c8825b42e88695329e55cad93f1521b43d886aaa624628a2846977454a895b13a2249f95714e0e65b8868f62829e98957c2b92221a2824e95b1355dc6298607527e4dca0a6a1e425c8d21a17c2647b1123146909908d5149f8c55942bea29632d65b4a494f2fa34e9c8792ae4c44d5370e6132644be885654434692b64fca08654b32b64c44a8350ea4e84dc6131413aaa91554c2bab211514218c288a912e2749b31c2dc509a72ee17cad9331361a44a89915e61c2b8a70b31329f8539262344fc988da2ae1f85b855c9893f132af8a24482b87f29e4ccad8ea0772a6434994e4112508412822ecc709b15e5dd370a9a6e504ca8b72e24f446a2a6a827aab8ab8c62aaa28988ea2929b93922a6a89715a2a56919516627ea296d2d23152d)
(br 75
(k 8 31 0x29e17127e5284b44594a6383d93a4ac8a93d262126ac90d29c2953504594a4ac4a90d1a44dd5f12214a578968a21324688913709b31464d3510a54c4589d01f52d294b898e26e2b862ab61bc9989b926568295412a43149996e0cf1cc578d60d6314454cf0fa2444d4af13a11c5488111a224751690b294e9b96f2b65648699517c5c42f9860c55049896f0a24e4cd0a72b2aa86689ba6a09314e6393727e4ec4d89589d936629330ae1cc4289995a1865789996e52840aaa5082144acc50ae2249e935504b3)
(k 8 25 0x14e2a4cf02c8bb29ca528226e4d95508e1bc4e8c3037a821452a24b53b4dc2944cb3614f50595141098a82b898e56c2ec7b0cd4fc0b62644dd3b504b30545874ec6399b0f62649688e14a354c30a528a2c62824dcbb11a4c87b04cac6524b79534fc505692762b695ae60d531c6684726e30c3f0379735044ec8914161c8693729eaa84c863976d385982d252a822cc989532ec2ccd527611c0a54dc9887f316a092d21a1f42393b1691ac3d96e282ad89927e102264468d529c0b35154121a61abe26e1664dc96a762645495b2a64342dd3514130c294c70c6a5a31cad93f152524869551f43558159431c9b9651d4a107f0b707331caf94a30c4c8a792b29c2946d0f614a254458c30de1ec52499152434610d556caa9530ea62959))))))
(br 154
(br 135
(k 8 24 0x2cc14a618ad1332cc9709d15c324770911665f85096e2ec2dc529aa04b9226bcaaa66354b38c92b25acc19631761ed0d14f61c294b08d54ac1595dc971aa2ec6188f21c12d29470a9e63860ca51c26044893d2ba554ac9411aa4ed371371aa16e959671962d663a62059a5a284a51c22dc6a8bf122604acaa60c72b45d8c90ae1ec46885152244574968a90ae384428c911a9b8cb33c1314dd412ce69415ac391a5f4348e10b311e4aca50bf26e31c4b92b0d2294b8992166af8aea7630c6585f8c316e9985689d95322c959331922ccbb0b335515)
(br 155
(k 8 27 0x28212d2b4c70a62144586793625a3c8831a71532b454c2762994e1a44fd2d5945253d37a2f2a78a4a1a0af2b461d63604c915f35431c9d0972dc29ca9096a761bcbb0af244aa9590cf4c42de6f5312ca0d4478bb0ae18c5b9830b221426c4e9aa234548c910d0d54c4af2aa4b4bf01c5150971a4ad0f22145d8b71225642bca513a264bc85f88a86917e2bc4289913a2ecc911a544ac95d674aa85f8cf4c4731410f25642893b19e2a44e87314a1d4176af96f14e69c2b8b71aa6ac9d8cf14a26d312cc17e295311452dcb793f30e31cc185319215c4693b28408f2fcb38974542b55327a4b4a7829aa24ecd78b32ba50450a561662b4e1)
(br 167
(k 8 22 0x2ee29c52a6615cc396f324086a66af92e5f95319e187186196578bb16e1fc1cc9513a528274a529c29c690694342ee4b97e3852d0a9833c9756c5e4a54b45f9c1286a28509aa0c3aee33c5394a604ac95d28a56c294498bb16e20c648cb1a4618bf326354c7010e50b064e55b36630ebb9712be25aa986397723c2ee529922b6349432c2244709591aaa0864aaa19e15a2a46788d16e4f4a52b25c4708910a08992725e446a5a25a31cc916e43823447a5a578a09613365f84b5612822445b9732a65ed770955543253b0a084b98e61cb38c921c528912e63849d9512b25c4aa93a3553f)
(br 175
(k 8 24 0x256145194a98c3166284aa93d12d5049593132c294234730ce454b08872ec0d296a1a0952ec514af0af14a4b883166454cf06588d27a1dcbea662b4a18e12ca08f59470a2a27e508bdab614159c658e6196958d69412fa4b4cf143196a982bd151534b43d92b11656c50a1a22a5d85289730cc9011e5e4aa9431425390d2bcbf9530e656c4199230c4a89da566a8a9839a5a6149e9611665946a898a5629c9d95522a4fc29ccf21a5b8398ac90d5dc1a5532ba21a8a886b0e1332753f13f3542b62b632c7709d25d5315230c5d8af1c22fe4fcb590e988ada561315bcca93321a384a709710e1429993f07756c4592b23cbf)
(k 7 18 0x60c2cea29732b631ca9869cc92a6b08638a52dc70a5a30e9d8655612ba544c38cb28654d7719b3549e831d2d2a64f4b29411aa3842dd590e158555053aaa2dcb99ab14a5149d8528c710e32d414c415a14a63a5a32c3d8c195e2544284696e554488b333c354638ad28a54c5b96f34e4ed15)))))
(br 95
(k 1 1 0x8f)
(br 65
(k 2 2 0x4dccd)
(br 138
(k 6 20 0x46859aca50caa8e12fa204868c72c21374c5572ba26ea283c9aa5d4b193f2b228a1366a8b316e43cd59752c6434b09374cc4ad39)
(br 100
(k 8 26 0x56c55c504ab842ace4b8bb0ce0a54fca720e20e9b82948d18a102a284514550432cb893a196a990714508f295371762e25145d865ace41c9b8e62ce19c83986968584b498714eb696f2fa194408850b6aa65bcaa98131423d65053a5aa885c59534a5ecaa8a74f45d90726ebb814e348b3aa69688711a2ec838550ca14a9b8c310221426e6288f4ac5f54512d5558509fa56256e09772a62b4890a0ae643c6190726e6a89994520e5f4aa8c527ea484788133d3b09da82ac90d)
(br 70
(k 7 32 0x14e32ca985934a23ca528a56c5b93f0cb33c2949b09a6d42bc6193d2b65a4a886b32a134388bb28ac2a5a244294ad2923344e87510a2544c8a293f15e25cb0815aa28a11322753b186254a98bb032d614ec618bb152529494b46688526ea08879aa5541365b8cb17630cc29374ccac90d)
(br 64
(k 7 29 0xae1361fc2f88f2de4b97720e2cc1e56114e4dc15cbb09733d2d29466885594ae9490de554998a296d0c51451cc59ccb2a62a6a78a2a56968beaee20e5141652b62c31565079214aa85096735414c4d97d4cc28a96ac210743c6915d244584a299a33e9b89992d2ec294cf504334e14ecac90d)
(k 8 32 0x16606197712a96859d2b504c28790a14dc5494912d10eb78452942cd610a28a29521e42887114229c2b93719e2bc2c8954b412d2ae3994914e2a4478c329442937504598ad8cf0fe5b92e9d86f15309f85daae4dca52de4e4a895d2fa21c378754eccd8c328a9887b0cd5542dc709614cc25a528c3176314958d22a60c519e1bc4aa5a097314b28af28a0665d8a710a26d414ec998a09864c81394b4a298a30c599492aa2143492e1bc7093712a1ec9d18e4345c4cc93f26614a2643a98d2bcd50a09374c5590cd13725a26e136254448850be1fc9e9614ac668cf18632c4ac5485526e2249d09723cbd9492941a46f2aa26e4b53118556456533047a566a8e14ed0f)))))))))))
(br 133
(br 134
(br 112
(k 7 23 0x568bb58493aca5e4ae971056a7e55c40967106264a48c917650d5915954455d6b10a33c4fd4f12a12e9289fabe176494408cf1462d2648cd2b62745e8679722b52f1251574fc979272c653c64a4615a042926564ad2fc398cd13a13cb687b132246518cf13625c978831aa2ed31)
(br 100
(br 156
(k 7 28 0x5685556912e3143288b13a4b4d89a11455c46685524a3542fd3528425c25cad58431585171204584b88c62b65e82f561256314b689925e9f82f53f2442f41165a57125c5b883161224619ae0af13a204518a92664947528a2446b8b0a4e60ccb0bb14229e554bf1962b49f8bd0bf24515171183584cf)
(k 8 28 0xbf13f57cad8971ae1831222dcb294f2d62b2938a313613635c9d2960eaad8cd5149593358419b48d452c652c329332fa4acb28d5604525690cf32a35d3504487135c9f97a292286c19351364ac9994b2b45244d84d1ae4c8a29590f625cab95f07b4bc49c5688b1324d84b97e246a5867a664ad7107715a18655d5f2fa2746591f2e24cc6a93512e508ac8a10e22640c75547129e2eca98bf135525712564cc928814545c42b6a28c8a7eaf8b88ea09b565150c62f41229fa9617a928b8a464cc9598a1ae1591ae3186b8ea30c518e22ec5b8234752a46788103a92e11a1f4af17633c5499615a4c89f942292204918a92ca9284083eab24e8d51593144fcbd051467ae232c5195a2dc408bb18a4ac548bd1452d))
(br 95
(k 8 25 0xa22e29a93115511a224428a5aa231422c5444b92224e9887b1554fc21cb94d44c42aa2891a2c8c19912a4b704890e60c31ac22aaaf89889112e3080fa2e44a95f244629315651515112325650ca29774d4449492620dcaaaa89711ae524b59392449992705dd234d46b9452661512ea35d7d0795c491a624e48fa9616f28a98b2a2aa9789fb1212e2469faca2928a81e54b292266a1898aa263c918569122349792b2aa594524bb95149463d4527e2928a8a8b12af89185dc4ca6aaa9a50d22097a09ca7ea595523e53caf9615a430c1721162e4611522bc4acc34c45b91f082624bd2aa4d4a892f2ca9684c89595530c54856b2a2929698311631c8a9420979534fc4ca721429693326a1225e95f1064ac5d9713022ee2969393f2d20a11d52d0ce27e5b89798e2e2418939764ad3113113549d23093ac64ac9c971454d5)
(k 8 35 0x4b8a8a4655423449d31152274bc9150f623ca49394d4bd04c52d082654449910f630c629992f21c4c08bb1064e4bd2d25244389d14448c990bb18a26228c4e96311e1c49a8c30be4ac638bb2da1f52d0da1463d95503892d2665eaa207111a5e95e454b489aa72b885eb1205d92d2ce31ca587b18628c4e88f2f551594ac84c52305112e27e488989494d49c8410d20b39764c86b2fa1a4aa8c5564ad1ae5b89b08d32c4b4810af059cbd28c468468e232c2f4612924e4af9590bb60c8a95a30c4d85d902678d51712925544088d2ca584a88bb27232ca10c526a0a314b53cd791f09730cbf97761ccb92f27e49caa95718e02e2419465e92510e31c5551f2ee55c2f4ad10a30c98aa20ec3e8a92fe5b8cb48c2f4cf1235a4106654408c32355908d2ec5084ad2d22a6a89a8a891a6b8b8856aa252ca9850a4e55c308712b24fc98a720552345d86d2d2204448509aa30c9f931524b9))))
(br 99
(br 143
(br 103
(k 5 17 0x11d2e48d1622dc9a87917a17a9199924a4c42e4972da414648a3)
(k 8 31 0x10223c3a8731622244c82fcbd0d614c1788d0ba2242f8691021d4669490ce2643e9162948285f98a2626a89b1c224a24a918690be2944b9920a52f4d708b035ca522c2727e3543542fc2726c2b5570bb1fc35c8d0318da5886b0e6192518c79720b109ccb1c211e2e40b9274589162646297e13c2e47317611e5685f8fe2343597a1dc4b82b48b05c8970a62744c97e5e8c51aa2ec648d71963843f0b68b11aa5fa5e2589a90512a28c9f92311e26c35d2d0b94c4c305f0865241d85311e274548990970bd3064e4a29250ea24ab696213158c430c22a44c4bb0a2174bf0b11ac25c7314a26a5085b4b128c5250504c5851945698a17a1c4408a135c2ec9b04b9ae61889081176294d51c2438324bd18a1925f8a10fe3543145fa0a0a535cae88727e48c4b98632c708ae2460972b49a91d2e44b5831324ec284750ce25a828c3176324b7))
(br 131
(br 103
(k 5 16 0x2762820f24d87d2862725452d0e21ccb987f2b44a8c3246414ae931)
(br 106
(k 5 18 0x4aca14c45889fa3a18c1d5613062f45493b0e6294618c912d5248a905)
(br 100
(k 6 27 0x7d0f22145486304da724549597317e2144b91d2464942b83a94a568668de14cb08691ae1524b4918a314a4984993b2245245f8cd2e225cbd0a92041a4529620934ecc18990c21c44097113a618569231cc284bb)
(k 8 27 0x27235d252949fa82604b89512c25550524623a544a28b12aa4b4b892b27e4c4569960a65c8bb1391230cb0fe4ac4b89291637847b4e2e45d962594a10b8962bb812c7d0ea5041989708b18c5d9831265f84ac4ad550cb504528459722ecbb8aab0624e8a85c87d474b1234116398d7136162498b698a4c89c9511712e4284a18b927eb08992aa4c4c3024c7d28625c6597e1cc2e45f92520a24d2d28230c5d9231361f81533146b877504b0889286529551722b49888d17e5c49686ba562b8629592a24548e830d3918a5a4a294b49495850aaa1c4988ad17eae8294c50e25543149717e17e6689c8a32e40965c87e14112e2a4989ae28c3a87111209622cbf1625c4930d620a2e4c316b15a468528c32ecbd0bd0a114b4145e91d2621c44486192e5545c9ae2a45687314626c4c44997e32d49))))
(br 147
(k 8 32 0x2623845c85845f9492e65b43f92510cae95b2ce52c664a08bd1c2988508d6292504628e62724d84c4bf1e4978a0a5625e648709aeb185685c97626c5b8c91ae6ad3501e5712c4ca85890e6585f99917a5b4d58d72ae3142a9671c252ca0a0a454a28989710a1324549612964d4438812822b45e8b114a2dc584a08b722a59ca296d2b26145294b414358e10bd2e42e52b09c96248c9a8c52924accb4fc15aa088917a4142725888d26a2f52329215c4c86f16e0b2414c52561965285e97252c648499ae3849d19e27e0fa354bf30626c1429ca0a20ac2935131554555670d51e45048d1312242fd490cb4ac0ea438a52f460c2b86306d32c4d97214b3145d8ad0ee584ac93517a2c4499052dc5a4d705f9422045887314a48cc919e3852d0574a52848286791a4fcc3)
(br 101
(k 7 23 0x92a0aa096d2f65dc24a14a508ad256315534e4b89432765548a8234ab95a4ecbc96d262254204a111e10e474209310d23345493b5043688e9264ad3f0ac8a0a624ac8e9052c4ba8c524aae85146f52428436a6a14a23c4d9732561429f97759c24c791121424b8e1)
(br 151
(k 8 24 0xb98ad352224c09512f62c49185891a272ae856a6a0ee9593108117225cd78871861d4498bb15a508c902fa4d4ad0b24acb1146458aa9260258fa4c8ea06a915554990ea6484c49c9350aa4b495962324bb0ad1aa3484e98a27e4e44a95d11a50cac9411525443691526c1426a91528282836a4a0c92244b8ad2821b5491151765c848ca31265b48292d312524959410b91a46289913a2c4648872f4bf05c8b126a969411734142b4771ac172b88b1097504958a0a0a3256719117e514b485712624a4b4c3152254628618bf5545c84b97a25a318458d61163989689322430d930a12728a84690e2921dca29812a23244e9712aa2f49286b0e621d050bb94230c958bf2b2224bb0934c4d7)
(br 100
(k 7 31 0x92a96554389ae258472460fa9f89f94215c4fc890574ac5051d07e17a4984b4959392925c4238810d23848b13a4942987d2de378458b61426185e8d606148a8de1dcb995334e0fc5e9ae544a192b27eabace0504ad0fa2c2308810e2284a19ae30c8b14924c9f91e1425485696215a54c3e8a12d24749d923162399350baa464ac9d96d17a59c5886b25a47447869186294a319e2dc5d84b44983f27633cba8a516e4d48e8ad4fc9b)
(br 171
(k 8 25 0xc51254e4b891d0ee828528a12dc475550c5354194bd15a08e90229427e5ba822f43898a2542dc890bd2a43b88e95a4b9150bd4ac589612a230c4684584e49696b28a82882b2e1395a54113b5746294a1424c85091a0a99428295b5cc5051d0a52b48a84ba5614a448e135c08b08b2f49d8568c617a6b8b8a7e2cab09db15952c3582c9361c47092e58d2d05c49722ca494b136ad83845b84b97a35d2d0de398528e10b20ca8e91a1c2508890a52ec8a97215522cd484b23a1fcb48870c51262a4589812b65c59730a2ecac92b1861dca896116115a4ac47430cbd2c2142528ee38411c632e523)
(k 8 26 0x4c462c498ea31636870b9a684131136544a09465f89313a204990d617528c589a10ae2848b2761629589ca922a4678a516e1aa0815053917e2643186b146134ac82f22a2a428cbd123414c298a18a45452891a561ac6788d1c25645942c9165c9351311152c45e4a516e33c2fc25ca33142dc2c4bf1f43148906698a4985c86a97ea486b14119e4d852a0a17a26c4087511e4143094114624c8d474262342588571c22a4bf0c61ac678a516e47422c52931314a49352563385c48ea721e4a48919552349d9592624d4c308d1552fc988650ea52cb68692925949d822cbf25a59c2f8b70d24c4b69492f4448cd12d2942c54109716e6286293211a3584c9421422644693633cad))))))))
(br 94
(br 107
(br 100
(k 6 21 0xafa8215a2fd5123e4bc13a4b9261ec418910ad08f294af1c215ab885716e14956c8109caa64cc9791d16e328928e215a2fd0709714ab3847a2a15a19535)
(br 64
(k 5 19 0x4aa0a24c4c9552820954950726a14abb8498e22826295b13a30c2ee8286514a4b88291a2a4958b9)
(br 130
(k 5 13 0x24c97127282618990c31c40c68395e11aa284aa2a13a4482884595e39852976184524b7)
(k 8 32 0x56c988caa286d0ba092aa62e48f87649c2f977043aa62e4469162a621c4692731e5ac1fab61862782e93524e14c8f8b910e3b92b2744d45b024d310baa286d0f23180751749d172988c314b50c195411514d40ba18a4985f275252ba4ac1952712c16b4c48e94131e54449c838b924aa993a47cae9061062be4d48b20e10ca909d2a61b44d48b2bc5ac1b49d2244bc5c95d29620c9984ea4e4acb70971323d97e08b1869882a64e9074c4b28652864ec998770c64e4bb95d15a2244c8a924c4691d26a2be4b92b2ce55c8f0e62622c223e28a49aa6494d989525c838a991e09722c7b0af031926a99065941742a65783287f11e1545124d7d1572e425c2bd1f4d4175671352fa24c318771352a4c308b2be958a888d2dc2b4e14b42bc569354545049896f23e41c1312e4308ad28a5442e85912a968572caa48abaf62a65784b9262be959351122445b95d29420cbb))))
(br 98
(k 8 23 0x12704b04e96e5192752420a9f90724e2954b12757c3245788b13a4b92317210712252ca7949181415392be5b42469caaa1234e5150ea2729d91f54c524c0a4a06192e2dc4a9054e45f8ad1925152d105192b38a4889246294bb1a316e294dc8852469585f85dd49414b8aba13a02caaadc8c33222ec45842af20b72147348cb689391e32420e9297912e2dcbd97127630c9994f24ea58a9ace112644215794fc23aa5a5a2ce8284b56d2f2c68475535254104b89d48c4ac2444484b9064fc2e92b27447caf2fc2bc2749732a4aca087923a244b708908348c8397224623ea98e623a264aa98f0f21322bc9323c36aa2976112254398a31722a4478870bf2bc5d96735531)
(br 93
(k 4 9 0x3baa641cb392b2924d45b8af)
(br 68
(k 6 28 0x8302197e4e8458ba14c2d8751aa116318488752828388111a23c64848c478912fcad2ce1ac3995713229425caf0b715c22c9524e21c0af4c4bf2965dcab9510ee1844387910a384488a914a15c3988112e498cf)
(br 91
(k 7 27 0x56847c1e445a625244393928c144970831acb38a9aaa2e227e49d312e69585195e1311a4a90a51b42469890a0a24e8c888205909887b23e48cbf10e3b9461cc2e9732440ae23e5292e5689189117e354b086923a2a48d12d15513923e4952328c20c912ce234812e4194930ad50464905)
(br 100
(k 5 19 0x17ea992f13265cc396f2ee244a89672ae25c4587b19e27440945)
(br 103
(k 5 21 0x4fd3925c3597f0fe4b49d88f2ee59c9295529241cae8730f650482953)
(br 95
(br 131
(k 7 19 0xa9857817456afa38a62214b29052c245424422c0af24d532921857d4e49514115a5ad2d09135426256a3a1222b4589412c23544b028c83174b91492822552b052d552e22aa58c57a8a5d53120a30cad92d1454ac4ac54d4525a47482965186575390d550d230a989315e9895b31249c828610ba2c4b280ad48d535f4b925a4cc4889188f0ba30d4109d4ad25)
(k 8 24 0x4a84a92e4ac2555512212c3894915a09115a9a84bc186aa985544969314d48a95f1712724fd231c24b82ca9c92e2e845a924acb90b909d254d511e15226a25c2f9250e2574a49222724e8990ca1d4b191d15a54c1224783a90e11f23a25c7708f89510a524970950da25c870fe12e5254f2b425c8f08e90e25c9d096aa63855f0ad0bcb922c262454af89930c478ae26224614b4c49712a4547094909715c3d83ba7222c489722623a89d28c474474368752e223ccf96d0f2524910e22644e85c9866a8488710650a34c459175770b90b9106574a59532be5dca0a622aa4e4a099a3842589110e1392469883caba2faa49411354acc3135494172518af10e56a4e0e10712bcad1512c42449d0f61232752513905f21c3b8991622b44787b0ae3849509d25c93))
(k 8 32 0x294a30f22349a95129258404e4811949292e1544d46d0e226a5688f16255c1469c8792c64ac4c51d12b1cc4ad57097272184b18f65284b8929064e828c830b21cc4e8b12564a9270194a325c588a91aa1ac3b89d12a23c8711d2561cc3d87f10e2b48b4b45782c52d2a2468910146cd95305e18c56b0e4ac3f90623e05289111a185390da9fac25cc979752be53c4e51d0f22729289c851a6aaa8318c34c41461e5512ca5552b17123e50d5712b2749708311a55c2986b0c61cc3f95315a21c8b04baa68382c48b04725c41c7b2bc21c61a4e385232e424651a8214649905)))))))))
(br 84
(br 149
(k 8 26 0x5549889910a5942887d0bf26a5b88115d3149294908124a8e9955142645148e87d1022347515a2de6287b14532c4bd8b061a6ab093a063c6f16e254c323a4c44ca8216ca4a762d248c8eaa627630cb91232c22355f0a09862e44c88d2be5288f09909d8c52be22440995284919650ea4d4d0961132969aa29217e9885fa8254c4c5610c22444b4811121ec4789b15a32c30c8d18c5045043897128a4b418dab31452847af264420e31a4a32248832c8f05a4918ad494632aa1f43097127e3288126a2dc5fac20ca4689a84ba0e508605ab1495c42959114418ad599111a2449905f9426e4ca8d719a294ba96f0e228a3e8aa9232be5a4a988514ab29711394d44d57918a3a8b89aa64811e8387b2fc92898a6a59cab89725e2dc528afa464ec408d507d324b1)
(br 154
(k 7 23 0x48caa838a0a5249889b10652c18450a5a264588cd16116f1624e48e88b1064149d1223345148d0875242884a9321ec4797e13a35c4988b0d620cb704e97e5683289d13f32c32cad0a2334528a492214a6b871162648a086b9422c4a595925a4084685b99e294319490e24c410e4697e1865093b2e448cd5)
(br 164
(k 8 23 0x3545c4b293b0c657c4398a41c1029692f142186a28d541426c82ab21423544c92a2b44489f8ad132354b719e2941ae5296530a2dc678ad17e6042849d2d252c96a4a0bf5c4838d711a33c5b93b24a224204c9474204b29390648fa2244a93929561064a4a1fc4a88317e35c17652a0a56c5086b96e30c9f93325ea08468bf059284929813424ecb28912e41725f95d2ea20c5288e99e5544c88f28a4ed31026ca54b414aac88d2e4ad8cf0a54e4255a126224a2144a89e1ec1dc658ca24433c6712627221cbf0d7272b593f06b91e33c9f99210622c3b8a32d624c8289527e24e9c86735433d41083274e1)
(k 7 20 0x2aa33c5c85c9862044489514a284c8856ac22c4234d50b96142e4e111f25a48c678b711223421ca109b2e45285c9c22c42aa4ea821922ae708b72b41324e8c51c22e4bf1a9172978bca3a9c82dc174b12fc568e10e12e46a816e6aae25086594112220ca54c415748c93aaa2dcb39330a15148f86aa3a4b505))))
(br 149
(k 8 24 0x25a1d94a276142a089d17118c2848f0b926c4b962102628659460a3284d515a1026b86a93214130c3190624649c0635c5071bc97891a822a2c486a932186478d72fc35c49c5888f1465f8bb0cb59c568b90b94b49da6a0b0992554ae8a0a4a6b99726a4e45b8b08b291d2944ecb155c2e5930b14c48a97f09d96e9f8af8b959c2a65f93148c2fd2f0b088d2fc578890e6262919652765242e96b1022642e4a516135d0703e8aaae26495b17e294918a7a8259c9793f26241c3398a17e282968d71424bc555150a141c4a8ca8a0a769286497128248c5054f20e9c86b90758429448c3153f3246313f38e285310b71ae9a84b85fa0e65c9d9672ae23c399620b116e08a98ae260c4a961272594a488114f4d452972a289c93f18a60cb28b90f217e969492be4ec408a5057d314b4518812d25845893928457c9c91a1928a857cb5a6255d1d13148c9a9673548b)
(k 8 34 0x988eaaa84b9270ca69c2f93329232c1f9222c6a28570b618c3d97e1624981625f86f10e4b82fcc349ca988d11624caf0a12043984b44b87711a514409624d84895528c11a5899e3341ec9994919e4545081b4308975543c8a12445193b2e40ca578bf29226c4b88b19a338aa93213f17221c96a726c4d0877296186a089b19a4c42e44896252819ca492308b244bf35449c4b90514233c83075122415671550cf1aa26ca498328223c4186129646823e58951292504a194f21c8a8a30ae5f93b0bf4142bc5c9421622fc338930ae194a49411aa4152f13211e619761021425145f941292454aa89d414978b935c32c2441b49697217ca093122a5f89392659c3288d13235cad))))))
(br 112
(br 134
(br 145
(k 8 32 0x15907f554349890ea4bccd97f12e26a4f55b1162eea795309eaaa9f85652d5d450c1aaac9894f56f1274dc5e4b090a2aa15a9e92a24e418939872f253c459ad3125bca997512ab892509f92a64c4098732e274678bd1661fc4f5531465ac3487b18726ab88c3ab62e22cd4f15f24ab18b91555bc54c8315526a9b8a988711a5d8aaa8626a96aa217d5dc5653d1593549792757415f2744fd3d4d44d5431356349b9830ea56c5096f187494c91432a2ab84dcb8aae0ad5dc9baa249c9784aa7a0cf58d351571ed31)
(br 168
(k 5 15 0x9b89b84b996a989bb362ee5f89697a16656d831222ca538d72ce2ee4b5332d625aa7869)
(k 8 29 0x14e4cc648bd32649c1772ae53c5ca664d5492c63d89fb2e32c2b21ecdb99b10243d2f10632d2d0872ecc18a49660b34cd7103f8d719260d2f13a52cb19275ac4d425c51ae62cc328ad0a353d5b01ed5b17e4ccc1a5eaf98510f5844cc10e5da5e4fcb082ec4987b5947709d15a09993632c479592b654a92648ac93514e5984b5354dc4bc8789733e5ec64963172494c0971292a98a4aba678998b48334a72ce574d48b91ae9f8bb16656c2e4538b335256cae99e65d2f2c62d2a7892ac25f43549306ba4aa9893ad61735555709d116574b0ae252c4d5375e410f176a49770de19e9bb525c45242ecc90bb2cc9b2b665c565572a60ee0f69f97e176a184890f18c524524a31766b85e8852b56f0aa8870bb33c194c913f3344a8649ae978930cf5853d056421d355a4b589d0bb2846684d87b43c26c26d3f33c4d5a50f2978a497a5f44f4931064cd31)))
(br 94
(k 8 28 0x1ec5c89a9410329311ecb993311a274a09ae4dc8f827e3d88d266504a89ae4dd2d0931aca709fb3657cab9ad3125946a88d23e52454967282b889a8e601a49a8a90e64cc7b29692ac2234a895513a4dcc907b1d44885329e2cc35cad0b31bc24ca309293f2b49694f2de25c879572765244ec810bb2945484988f2c46a89d0bb1c44a8bc9854dc5c91f54c0ca2e66b93532e2fc3164395a53cb90ea24464856cbf54c2fcb30ad4dc2cc879aa1664dd4104690e5da5e2a655454c66cad13a25e5c88d5442e4928931465bca18a72ae968aa92d53c25d3b0ad15120c5d96f2ae9b89a8b949c5bc8f8a88ea9f8438ad11a4ec4e93724424a9f8bf3240a72b498a5a1721222ec5695f5f5355c44c4a892550523)
(br 89
(br 103
(k 8 23 0x23ea98a9ae2204772762664a87f17109aae2504770f256d610afac2138af96111c56c8f0910fa5884cd775bc1e4828ae48c54d2f0bb082912b39aa0915844e9311aa1254d48329c4d4979670f220c408471412542b539246a781e4a71761bcae93f0ae2c4a99771364bc919721654f4a09552be574254a8a465fc54d3109609c294bb07927a978a0ace2e49d80e8652964b4b089b0ee2ec104b904e9a89a95529e3a82b8774fc2a22754926a4fc3715506e1514d53b2465049794b1264cc20c998ee2829c89ca7e27eb395d1511354c4b693d2b26249189aa8266c9c9671bcad09127e0e69c96129d37)
(k 8 27 0x155056815a4fd354c4b293d4dd531375043d84f5410f6525571552444e8989aa29c9992724c2a64c45699a126b793d29e60c4fd490ee65c8f9352ce49c5d9374e40f69dad60ad1dc9c97e25a1373353b41447c9b8de0a488b1425d93f0aba7e9c8de2b4c589113154c9289d4bc13f2c253d392be5dccb92711226c7b1765c9630cd12a25c9b841a825dc26ab09312be564a092729e6a95725e1dc448668ea26a488499761414d427e24d3513255cbf83115c988588e64e4ad0bd97f23e555371aa4fc3c89512e2aa27a9b99a22c32d630832e43987b25ea9855cd527e49cbf1630ca49c9e8911121dcae94129e1265d8ad2aead8a98812ea0832e4a52825544c8bb126b883d87714e25c3195b25e1bc6a88327523))
(br 95
(k 7 32 0x35c9c83d0961bc8706a28c5d8ad0a91b42887911a5c8d54bc64854c7b09e69cafad6224be84fca89724f42aa24d351aaa995748c4bd8b25a027e3d88b2aa1d44886d2fa438cb0c62a5350752b4498a7132234952ca5b41cd3d3164b421c93977316594be89917657c488c91124fd4919443d6f11e11ab083c953142544999252fa224b686aa624b4a498b2de584770ad9aa1b49897d12e5b4928ad10f24caf93329262c4496150448d05)
(br 88
(k 5 19 0x23c2de6589327655c9396725e54c5089713f26c4d4a711a4a8549aa334518bb)
(br 83
(k 7 34 0x87a5e4c45697233c9e843a6a15a9189928229204fd611ed2508a329a12e24d4938911325a45195928226caa93727a2b446850a464bc439920f626d0512a2926a8830b08f648c9b99a0c91949d87b11222c4a8811aa574a4850889334930ad2eca9)
(k 8 30 0xad23ea98a99364dc1a42a6679393365c9370f223c1948132c26ccd1372644f4999261725192709b1469789c923106508659ae0cf20cd50cb0a535c9392d12a4c4448970b28de1ec8795f2a65ac4186327e35cb90cb2b424d3704b4b91921ec4e93b122a48672c226e478829960f64ec972822924a8a092f2b424a649266789b8970ab9965695925e50443a4611e172a488128c5bc99856a7e1729289311e4dca996327a50482aba15a196214939232f256c999264ec1089b88a0d64b86312a4bc5c8258f622c5182ed2f19e1ec1e8a125a414a08910ea24c870bb2044c4990bb14633c1949512623c3b89b1ae4149e891282528569372ce4bc418872a62ec2b49b24a0f64795929256c32ca514614a6b9929a8408ad13123c6599a08625a2ce9a85f21e1d44899e414a093d26263c9d92308728c508832f618c4787b12a22c4e82ca7e1dc498cd354a9)))))))
(br 130
(br 99
(br 98
(br 56
(k 3 5 0x4fc9310e5e875)
(br 91
(k 7 20 0x12e22c23e282ad93649cc09020ec9e88e8c21932741892d27ab889e86112c5042b9590fe2889c8d627a3783094627a26c8303cb0604243c3794b24e1cc97ab61ac2b87f22a20ca113f12f52492840a3a4982049924e28cac87d0509364744587d08e5649e94a20cbb029aa20ed23)
(k 8 32 0x598ca5643c92d14a45492821e529362eccb8cb12f22a5e4cb84d8838ca43caa91512a4b49f8811aa56d530b194a9e92625e30a8217a2ec830bd2fc24a09296923a4bc8a92625c3f8470a65293f0be1ac49cb30e6209672923343088104121d41302614504d517e378aa821c4da3a9d93727225ea092517e6148395927a30a2e620e5cc511462cc4b93926e614409264bc9e88317ea9897a3ea882e6409791734b497aa22fc9e8d548c29424649ca08a0a4a1cc4089922a9c8470aa17687824e8392d15cd70bb26d532ce5242ec35ca894927e4994f2461ad2f2aa1264fd6d2ca27e574b68cb0ce204358cd29c14a4949329e4548f9232725553b17e2a45188ab0220ca1)))
(br 146
(br 103
(k 5 25 0x19129e594918a72da23c3f91d0e619c268cd2b216c504a912a19a388b12722ec274832cc64897)
(br 107
(k 7 31 0x4fc9382850721e1994a5a4c296d106a995b12e11493151474319590fa5945182eead9790fe47cb78a48ce2f2369852ba529a9302274104bd0a159449c8f8bb4d45196d23a1654e47d1350bb1c552cab95b0b64d4a52ca68551141564c305daa65dcb493f14256c108cd2ca474610b097a0ba508e20590a15248e959294c90bd1764085e94e1925f81b4930c31261449f95519a474cd93b0e2a49a91022f52f)
(k 8 26 0x57493043ca12dc4d4a098615c4f4a096314a53d2f0285410de879620ca28240a3a23a0de18c97a1e4b49f8a796e918a0a761491941fc30d412765941fc570e66045889d16e35e3e9420ca8e95906520430c710b129d390a9ab61ac3988112a4185882c4a520e499672b25d966162648bd10e1261f49f89d0be334a48832b22a45e91d2ee2461f4a31660eaa082c4931524745e90e25e4d97e01bd3929256454aae2fc3f97711e08755c4998b2ea564cc96527a91aa614a14a499595749a94f24e47caa89385bc5da7247d5329e554b321e2a28e9670a925ccb)))
(br 80
(br 164
(k 7 32 0x619570fa9e8810e65943f8572a64dc2ccb785743c53c1ae97aee4dcaba7252c2b6978c316e1ac4e9454b456d632aa25a418a30378ad986454d71022dcbb04e4b34bd3f0a50851dcb089d32e6489f90e22a4fd1f0bb14c54c4984fd2f1764ec4e9154e4408a326c22a6191a25a47ca09aa0a50ae234d729c07d3243793f28a47c9a94111aad9152fc65907)
(br 131
(k 6 26 0x5742a61fcb31522fcad8a71062ed3d48caa8c91ae4fc544c325a2462a8a9ad612630d3b0c33340cb54c419654f4589272c229c9b93f2d64ec96a8a24ea082eace2766a915)
(br 176
(k 7 27 0x13925a26cc796528a56c12343d35664a589aa9e55c26e9194f54c5b8d52e2272b38ada4e5b427a968a9ab65749ba8264c25aa09512469f830d351ae27e91a2a0d730d1f09711548c8703ea462462b9271065389c99212354c4e53f0934d48f91516d504bf)
(br 169
(k 7 25 0x16627e2a2598b88fa186368c90b31bc651521265f8d510f2c4b2891b0220c2a4c0aaa1921669e88faa2bc825ead88d2964ed3d1922fc6a89e31656c9a97913b5458313d13d17e91aee27eab852a8216226ca08a521c2a29199613f2aa9c88324e204ae8cb3564d4cc9754545449f9271964556d)
(k 8 25 0x9c8bf0b34fcab89aa9e5dd231ae1ac4d89fa824ec9b8a786698156c25cc90bf5045d8a50c0986544bb9371762fcd718119230c5d9710bf505a12ea51456c4d4935e435d9313d15c27a9a9652ae1512fc369750f24fd5d09316ca797348d2f093a7a27a56c3f94f4bcb70c31ae48c5895714e2fd1f1714b42ba978aeb225f4b28cd0fa154555712ea5e48f9272468a85b94114127a9fada27e0d52fd150bf25c5290e17e4540da9ca7a17ea086b29608b2fc35ad621c5453b09935c649751060e65b8648834fc0832cc9a9514f4c30ada82b6859a5a3784bc939664ec468c922a1bc4394159c21e4e44d55548ccb)))))
(br 91
(k 1 0 0x0)
(br 50
(k 7 41 0x9d94a4d4d482107e6842b9451ae5545458114f5843589b0e64e4229661d424cbb12e21c6597111a28c950176a09492953d2aa1bc388c20e21a49d2462826785290233412a678cd0d22349d89910630c3a92323a4e4a90598cf25442883176474919551323344e84b0c61c4a70126598bb0d22044127247cb886f10e48c950e26a8839921ae5e84bc9192a5f851)
(k 8 27 0x4c8379072c43085749f85da469c8a91065645197e14e2cc9b0b32942a658996132a48918cf0824ec4c8bb3241860ea4b84593b1bcb30aa1a41bc3c89727a3983aa960eab186b0bf26c4549392f2d652c1cc5f94b48c8f8368d615c4da1e17e51861845a464ec51a0e186a482c43c8a329649c3f87329e26c3aa82204a507f07d0b3294930f225c4e89b32c5445489911e41c4d88129230c528470b62ccbb065a460da4987111e4ec4e8990d62045489b2923546186f21c1264544b869246184a88a913621c4120c5e82ec810de1362092313a2a45899e12611691935292282598a314132c4b8bb29c9515909911519918641ca58a31764e46595330e4fcb692d5048f85e90e5284cb0214ea889d0839663892a196408bf192144d7))))))
(br 94
(br 98
(k 8 23 0xc3274af92316e4bc458b308393a51a7e59c4ec979aa09d1162ecb396d2fe8eae20aca7e6aa2a139574555512969b92715960496841c9fa6653ca88b6ab64549692f24aa0822d9113956c9793b12e29c3594b24a124448811843557904896e0913544189514a5bc329510bf14f2453713b1c45388711e51838941122618244b722421c8114f17e30a922aa4e42d69cae26244e54b2760914e492a92272ad891a2a18521e9cb022b65c52703792324d372f23025c4bc91d22a4fd2f0bf14b25c6b967125272b98bea924ec5e58526ea88244d51023082ec512b24e424c619395245f8ad9391c49f859951474a78614b41764395720e5aca49793724748a93712549c5e54b50553)
(br 146
(k 8 22 0x1260911465f91f2cead8590d662ca593b14927e408b09122765d8478e616120c9a93b10a1021024194a30c9782d2b211233c498b70732fc91095604102418910a21064ed5925e388398c309722d0f04190716e1ac5f92217c5644b0a24ec2c8af14a4bc3293a17e316a8981474294408953064742895126a5e5410950a519497976122334b12cc09d25c2a6329511225992614c2547717e27e479770950dc959584585410651442443297e4e87730c0f24994e0bf54d2f06511e5d8730932dcd7)
(k 8 22 0xf63983298605e4588393a20c6786b2964ec22a3d85b2a656ca293b1165442463192e1123789a8ca2fc52c37a6e2a68383d88b14e3549b9070be2253f2cc2c487059922578bc89aaa256cac9150b347cd708928221c298770c2244839760bf1ae8e852ac21668f9390a285fa3ac88791aa5849107928a9989f9414bc564b08e212d23a35ca7966334438a9a762444b4bf11f4fcb293926616b07c2eca98cf15e47d8b0a655c438bb9ae53c53a5e12646aa217e2443089722a2242084195e0f25294b0d61065d8810bb4ec28d070d723e4bc488a720e52c358bb14120e1cc538f65984185f14e14e208a50de1dc4388d12e184cf25549)))
(br 89
(br 164
(br 103
(k 8 24 0x133504d19020cc4793905d8fa288c32944282b61096127e6448f95119b4bca50fa174229452aa1ec47939224388b087d26e09b204950a54bca281f4836041bc670839370ce288450ba0c4368393426a44a9812c232820c811c4204cb0955c49d09c83d9061f49787914e4a838afa0cc288b71526a8be9450f629c4984131e5645b9371aa60454844a828e85049c94a6684d82e93a1452b61cca51451144286d126448928289372748e85b2b23e8b0a72296548950c58ca26c4a9372041942554b19a2942dae213a388668d613711e214652ec91)
(br 56
(k 5 20 0xba4a9710991f46284e9422a65c4b493d21e2648e95918a288452c22aa6a98629c9b86a8ee20451889)
(br 97
(k 7 22 0x9a8544515710bf35c268a25544c9a12b24e88f0b73146ad1d05d15941c0b725e9ea8a3296713d31441c8f13d11e4b9220284d720e2dc9aa7a5649d34220850848a0e4a823e509352aa474928c51943517d0f24f56908f091294668852aa564418d723a3b84a818a4ab086b84e96543c9995550427e9c91d18a47cb089511d164d5)
(k 8 25 0x2a226e2a2628a728a53d2f20e58ca50c525ec083bae2095205610cb35c488c38a50d525aa98969ae26e9793524a4981ec6b93709354c54d2f2e2529350fa668a592d13735c8312e1671ae5c44c96b12e4dc96aa60d754c5153d3262652f146274a112f2fc09122c9d84993656d2f2fa6ac25aa586b10653c328ae02b97ea28f62a41445094a3228e84bc4bd1d2721443d92262818a48a6e2848e86a132294398ee1aeb4822ac218a0ee5090230226e5155133427a9b88aa3a4cca5a8225e274628a923a6a81dcd717e315252dc2ce28225e4897d23a4e4d487b2d25b98a1043b9072c223ca282899616e6b8a097e35413a584b71aa4dc6b907196408628cb25463))))
(br 154
(k 8 25 0x1c5612a6618bf05f8a11612de24e604671d46b85888a17e2e9691274f4c313b2945393a17e3984bca524629c54976054491a76528753022143b89d22ab087125e26c48941126408328792f2144389692e25bc29d510952c42ec2892716252893a7a1620ca488ee67849c1bd613325bc9527a1dc5384e92e12a3984e97e35c658bb13d29428ab21260a12ec951ae6148787711e53c4d8a913a2049795509133c2ec2a4cf6045555906f2fc2c4714dc4e4a893710220c5d96317e2a291a8a05fac22a69293b1865093719e668294a11864c8b09410274bf36a5fccb96735243d512720d71ec9692729e26cc49231621ae294c3584294aa92521ebc8831451ac214528811cc9e8a093b4dca119a564b7)
(br 159
(br 156
(k 7 20 0x24e504968710c55c4505510c348c33c4a90224a2824ec9194a6689194b4dc4949692e30a30c9902c8de2442d93727a33cb10c513a5b85453d4bc16e629413542a65f4c32a21aa97849ac213a918572de4dcbf09392d354d49551321aa5893b0b227a9788397e1d44886a9612dc56d2526e294a11712822c4a8a3a12530c9391d25e25c4c8b096e5542d89299a4dcd7)
(k 8 28 0x49c0a1274c32d21c4b295305133d5513d58c047d455444a93a618a2a5e4eca983d99e1747d2da2a428aaa92726458ca51514dc30ccd0cf204584186999272c2a295350426e9992325e4ecc50a51533149e92326e33d1525a0955452506ad51274b295d2aa5b43897d1125149d9152e249c9688f92d032902928715845049ea5e0b7494cd05f14a5f49515d1024c847d3d5645453735c1234f49b8812442fc951421c4b104ccbf13b4bca58cd2d20c34cd07554c293d354266a08bb95320eb892319e22c9d8b11124bc6b897aa25151d))
(br 156
(k 8 33 0x6f2744f4cb15e1cc9b87f41cd790f1aa3345f92f03f94a2c4bb0a5225231071226293b06f33cc195b29e2aa8a80da31457a5e41c6594b2ee23cc3276204ac92e0974f4529371621ed2d0a520e5dc6a8c32b64eca7983584555672821626acc69652825e49e96711e2746298313612a6193b15953c5ecbf1760a2204668a91625dca785b122678b3ab61861423e92e9284b438986554658bb19a204b093728a6b830d250415e4448b117626426ccf07f08f3143d1aa1269b8d728a4bd1d02846f24cb885dac21864898f0ae18acb9410c560c5284199e19e30c628bf176334478911025f4ac865aca928315794bd27)
(k 8 24 0x838b185db1e52d7922a5744556b28a24a3984990235435d2d05124aad896a762ba8e830cb884ea3e25a6793b1961aea2858ac609ba465844497110a1143d8ca5d84d8cb1761ec4c8d71cc4b48f4f44089e8c3049b66a082ba8620e35c730a523c4ba4a0bb4dccd93b28a264408c33762fcb88d74bc41c47c9d0c34bc679671025056b0bf47448cb896d0ce4944089910657cc09652762ec8f92d09d25c9795b06194ab398a18a2957d54441ca78c52c66148f94b1514ec978c29762826b892b2235493981162584ae91528a5c4aaad211e18a4f5510ee49c1c5612c6224a287326e18a658619ae27a2642892518aaa8b88c52c21cc9b88912a4186a93b20424a9186a92659cbb11514149443d3d09d27a4dc529060792245b23a6786789e9861024d94b28a2ec52d370c34ec4b9222f63549684c8d54f49b8890e615c5d8a92fd59)))))
(br 84
(k 8 29 0x1861271062a64bc6f1414cc8f92d2c648c25d6f0914744798a04792f644354713144285923a4d44e9922246681aab698a509254fc5d861996282528cf0c9123354a092f24a2ec5f94e2dc4f4a0907514246629074dc504928a30935c45088919a33c5d8b72042e2388186a98f6514499420c323a4b98a0bf25d2f09d4fc324bb92223aa083e89b1022ec8713b1964784e91a1864c83156f25e53849a6e048a7e59c9b9ab1025a4c52a6334d508e98a4489d89b09d23a2ec4a90726e4cc97a821f4a286591e528a08bb1812044893f1aa6783d96ea4830c38a724ec668cf16e28c5d9672ba5b49b84a996354b1)
(k 7 21 0x2ee18626c3395b27447962061a9e9c861a820de67847a1e21e9e85093a16216267aaa658a895521e13a67a6e2a608b1ecc326e488a08af17e244928bb29c4ec49d39514418c28bd82724792730ca094ab092f1414f43993713a11e274bf0da29c5795535c13a618cf0f2234a295517e2ed591391ae5149904b44b4ad94a479592aa1e44d8bb30c3988113a1765785d94e4dc2a65d99e1864c84089d4bd49)))))
(br 142
(br 94
(br 98
(br 100
(k 7 18 0x27e16ea98a88a2a824544b8734ec28d2f0b59155249fa6e0c610e9f94552c296a99062a65d85188113a21c9292d0714e48f8a99764bc20425d5354447916276614a98611121cc4bd7710220d6713f4ac28c1049312e35c538612945045053b2d65ecb392b1768385189f95354429cb713f31a544a9983296a085044094b2ca29d4526e1cc9315961523)
(br 135
(k 7 17 0x7f2ccc396b5744e84991609627445986172968479763545744e86150425c9d8d70914dc9292f2465045ad4f20ea98ce85d9652a2969cd372574d2891179505390a593724c6a9230d21ccb792f31624641c4b9865f82a25292311e2ec9c90722a4c4930d720c978611722dcc70618c72a245863282176a98a9a9629d67)
(br 95
(k 7 22 0x39aa625a1262753114e25a6a861d5955413a2cc348d522aa98c314e53d4108aaa6a488f0499154c448a6e4588384166c2442dc488975aca30a331c24c24cd71221a430d1f14e9f8398a20791d42f88b0ca4b44dc511811c49c93f0975441947b18e09d24c27531152438691071161ec448ad16e4dca29ae2a6a08a7266a583f98304b52448c639a111e15d5116e16e9984594e95830d4511e20e30cd518e4ac5b)
(k 8 31 0x3d9462cc1897918e087204930de55c288611514e421c4ac815042ae554ac95d1bd3719b2442044893f2560e6428c709147c359511725b8958a88b926e5b88718e14d311861661ec2e4a718c29e518b30b74b42189d2a216c1cc9b93929e25a4089128245483aa626e25a358874bc204978f613724cca8b923e5781e43a9411022cd5330c54c2253b0f21ec5b92f2f6544a0a7e26230ca0898aa224497a5603c96653c568a9132214448750be10c1fcc307b1cc5110e2dc538af09588905e1fcb91864886a52b2042041bd2b514514930bcaa229c5689585155496a7e2962449d8c22624ed3717113b1469f94b2baa083c89325a54c9598e27613a9686b4e52313702096647c35a8a2a2979810614c412c53098926184d722c97))))
(br 92
(br 97
(k 8 22 0x50c5c54b1555d42c55d2664fc26aaaa9226ab583c862322b294f34a2342c41acc894b26255443a4659c4790f0d703510a8789108a4eab21624081e4850b21c49889105fa461ac3b871122288aaad62055109d09d48c838644d726a21c9997e21e4785b1234ac274971021ac8309d3229c83b87913508325d0f11e5985444b94908221cc493926a184408b8952329591aa2c52d12d23e59c9988f1872fca3096a626e448ca488b306574ac96561448d7924a5144b44ac25c6521e28aa2694a5)
(k 8 26 0x54495aaa112988710a22462a68793a08525c9111e16e5285701115543c7b14f25654c9d94349462cb795312b12b5444894f03d25c1fd3509709c52d430b74bd231aa1ae25d371854ec478f22a29c85b86155543d491550f2d281a84184b96e43c9d92f1946aa5a0b219429c41c53a622a24c55918e4dc5b8b79222952315124a409490488f6978928244a1aa2256408b78f659ca997913f565550421a45546102dc2dd3f544b29530424c499aaa184529672f2b885ba9208ad292e2469c848845a6e41c3596714b07b0792e652ca2a56a893712b5ac48d710433344fd392ce4b89ba924cc5104308e12e8f90e1310654d4a28545312952308152425d2f1aa968218a88f2184a59492666949c832a5a4953b28c03090a53c3986d09a3c85554b2764c53f21e4b96309722c4e88f0b311e538c727221c5792d17e588488b892f25a2c44489143ca786b11e6788d))
(br 86
(k 8 37 0x37926024c8b4c4a08b12e24b87110a14cb787f0ee3984b96e2a42d94b05b8e65254509b966528691222bc538112499852da4949f9311414dca587f23e458b10d22442dc572de5f82fc5714a246b79334ac1cc1ccbf21c2cc8f19e15e4ac2fc7328c4dc4dc4c4732cc678871ac1265f91f1625bc3588f14152c9591a0a0a8a6149296f11a1b49b96d0d6184930bf1c4c90970fe43c498a729614c528a311e33c3488720c1664c48a9ae33ca28832465d8194879261ac958bb13f1769d92d1922de91a0e08d2ecc7)
(br 100
(k 5 13 0x1ae2fc518711765641ae1aea092525e2fca28cf5244889d2ce4ac89)
(br 70
(k 3 3 0x2a209345541)
(br 146
(k 7 23 0x23c49895816f2754b30cd71224bc578cf2f6388731021862dca31531642fd410a562c48ca88c095114548c48d2b1162c4bd8e233c55d2f1535dc0e613a6b8e223d0f08362c20c87a8212f1956710f1065b84292b13a4b9664ec2a648c832ec1222dc3d83c94a12e578930ae5984e97b43c274cf0c0a464093b17621e4788722420e16640a8a4c4878d716223ca7048ca71868383354b2fcc7)
(k 8 21 0x4e9ae0e6588aa9222a49d8cf0771322445c5070ae13a25e5f92b35cb305ba6212e12625e4b8a51444dc990515141ccd52cc2bcbb0a526e274418bb15326e5146f13712c54c8a8a52dc43c6135c13f4dc968d52cd890d214a409121372cc8a8a525a35c04e97ecd8b12662dc1cc972f6498cf09a14a43c1ac48d0f2e24e89722a0e26a9661ae63a62ac82cc529150a535d312e2204589a54e42fc54c5f91225c8f05f8d50389062bcb307935c35cc716223c4ba622eca7098a7643c35c5385996e1a43f9164e43d94b2562ec968a519e48c999452a2a085f822cbf4dc4794610e1dc5bcd726a0628386aa464e4c3)))))))
(br 99
(br 100
(k 5 19 0x10717ea88832461f4369852f25b4498a715212648c928822042fcbb1412c45b8c3)
(br 64
(k 6 26 0x16620c4daa210ea48b8a1e4e48398522a4946a8cd1252c42346313a1663a891b025b4c32822649b8a71962e2504c5)
(k 8 32 0x10f0ad0b899e4fcab8832a65aca592d2561fc664ae9572564d492a469888a8ad52466841912598870ba10634810621cc311e1ccaa8891162ec4d8a319a2b4428b7544b904ecc311623ca4887144308b70e65b44985991f0e654c4c52f2464b41553b0de30c8a88f0c325c4598312653c26c890b92ed0f0970f24ed250b91664e43791527e54cbc8a32462ed372941152cd0f04ec67a465143188722a4b4518852e4c32da588a48ac92d1621bc5488526a18c9d83285245109e2b4c293f27623ca524620c2286f10a0e4cf22a5c8aca6e2dc499810c2468418a89372964c49d8972da5249f92d2b446a8220e4c4929ae21e6a81e44d8832ce4fc9a86b33c978879724944b8d729c6581764c96b1161fc478a713a21ca589b03124c8a91f19a989832fc07d2644c47523e2624397e184538a516e2a44c4b3a1e4ecc5)))
(br 86
(k 6 20 0x8313a0ee3993f0a635c3488d1522445454525e21c2449896e5c42a6aa8c5262234a48a928aa0826ccf25e29c5d8871262dc2488d0ae588c18a92fc478b9)
(br 89
(br 106
(k 7 26 0xbca8225ea492b2721f45c93519d048d070ce25e9b9352ee2968f9322ae6184593a32a3f8b72fc6683f94a2a42dcb913733c50ca5a1e2569993b4c412326e6049c8415e4c5292a285050f20413abc8a530a1dcb69370fa2249a9491e422c4d90f27653c9593f28a504b1)
(br 159
(k 6 22 0x5b8a891f48d4512b4bc2fd3909d564b68a0a921dcb79071074c455cb791e1324c52d13159c2f24e41e8b12924b9312e413a928b935c678bc92529444937)
(br 155
(k 4 10 0xf230a2244d90717620c96a625050f)
(br 135
(k 7 18 0x25c18cb72fe59c65c2dec2a922c4c5897b4e60cab9721d44c90704297210a1f4a50ea2641e4890a52c40ca9a8850ea3343e95d1c44c56d0b9554a084da4a678a487f23c14a29c4888333c3182d076194498990e625c3ab3a20e6b8a481c4c534eb89412f25641bd5109341caa83fa4a0839625c96d28207a9285c89b1e4cf10735c1bcbb25ea98c185055352cbf)
(k 8 26 0x5c420420e2564b95f5149c9ab2864ed2354425d4b0b952412ea588b13619c83848d514acbf1392a2ae848cb91dc11e204c52aa494af95d5642e4529692b24cc9d87925a0c548c8124a0ca4e96e2722a66ad492d241c40b020a92fc5c88f25a588a597b06d494315492ba45499a822a224a5c9932fa1d44c93b0bf23c23d071715ec2e43faba4549985f94b09748c5283f93a4ed6f0832dc48c2704597e4ad2f4c4614a492b59c0ea59d3128a23c4094925a294aa93b1325053503a9352924e82a471174a085b0f64b4528811726b85b94533c41c89)))))
(br 54
(k 7 30 0xb104b90f26a1a4438af0f25c8751322c49b89316e25614ab787923e1cc9b89348d31043c670c61f4839524e4478970d21d43989d19a4946589b1322c49b89314a4884c9120912e4cf0a929c3554110f0e22344c92535c11a9689312241cd892313a4dc4799114e6046b941112408c9)
(br 84
(k 8 29 0x9c830d3148c18619422cc52665053117629c4789b93658ca9a1e53c43d071072e66b8494cf1869f881087a9235d810630ea2824b92f2924952b0878cb5249b9550ea354a09230d54ac9a8814b450cb28b79871ae2a68f92d2ca53c83a1e514918a2ab224425c91aaa2aaae84ba5628aa089c92d21e6585c8654d40b930c5292e28c4988714e2bc5d94f20e504cf11e3557108513f5146689585dca999513a634afaf252447885102a08a48e22922892f12b2829d98a4d4c90a313a172878933024dc538d5192504b712b2c41725049298130c5b87510e5645893105884596f4c4c30d217c578a70ee12e418c1a5e0fa1c49288b2ca4cc53a56186a08389255141624b93618a438b70712e49d26e23cbf1590cf5245f92b25a2948d0b90cb25c4092b17e20c89)
(k 7 19 0x4b88d29217632c2892511e6493107f2fc2d25f96715f3244c9931126143f8bb24619d8314e16e9b8324b72466a8172a285ad455246a98652c5b88128217e48d5314e12e35d2f091972b28b10d524698ae21813149695f24641ca08b124a4dc5ca761021225c46b96e4c45888d2464bd15)))))))
(br 145
(br 106
(br 152
(br 95
(k 8 24 0x29656ca2aa62de17620c9397f1222dcd392f272a29975f44e9750bb50c2bea5a1a10f2beca97b22c9b83144c8ea69c6197b1762bc4e92d5042ec4296129654c6395b2fe32a8795f06341d2b029d2b2c641d5f25e65ca08839765dc9c886a1e132938c74f40a9a8a52d7d2ae5056310d43c2f55b1862be5d8a0af64ac6384e5530adaae41c538c3176959856557907b0a72f4bb93d09631c9ba3e10d2dc33853a1e21e28d771662ec52cc70bb4dc5795b09149c29ca58b724e4e85090f47d35)
(br 80
(k 7 21 0x2cc3b8676544995d30cbe92706b2bc9b90d1624ec9a84ac24cb7839ab64c9662a49d84996263887863966314a70751224aca305326a20c4ac772a62be869630fe1ec2f8a710d1f4528af1225b86393547c0b20a23389b90720c20cb71221664357d1624ed5f23e4e4b9)
(k 8 22 0xc709eab624c4c8bb0be16ed396627ab785317a1dc4ac4f4c341c1669a92d2b6224868912e42ec8699e25a9c91f056d532cc52d0d05ea96514a70a72645e5730b765c18d390a74f455d410b92962ec539972824f445a0e20e2646548793d2ae514b317b32e56cd58bb30c41d531413152b0cd13a1f44a86921a2642d69595d2c254d57282166ad8a309d1dc750a910d264448cd282132ad84c92a1869e8598c628c5b84a8a3314c702ed7d2d6aea6e1321665e93d26e29c358619728f8166288bb12614e5e87115d4dd5f13a47c4a89928231d350bd0574bb2962f4b32649a8b91221664a92d13a6790612622c639411764b42be5992d1974ac4dd35137434ad90621e4acc507d172294488cd15e4dc5188b29c54c9aa3e2d93b)))
(br 156
(k 8 40 0x126509320bf2c41d40ee4fcda9021343f8a512a09f92b1d48114a1fc4102a1956132e2fc4ac991612c42957d12b6245757909954ca12b22aa204612cc585810da01b4eca901d4b725a43cc08458de6245f9590c25986d152294648bb2f2449850c312a256254bf4f427a1d4328cd14a65c5f966604369ad30a2881fc4a9663183345b8bb0c65998129c1dccf0cd2f42f4910a11622ec12ab098532e61c938b70ee294b34d404a937584bd30643c4d5812ae4188d0a217a618a112d27e61c4a8bd4ec4fc5e96214622c368890fa654538a12fc9e8bb2e426e959272ae2f4284ae98e16655c6797d29cc392d1555945553513b4fc5d9155045e4256bc88aa7e5754114143c31ca115932240895b523229d85fb0a4f4c5)
(br 192
(k 6 24 0x2a44598743c2cd0d1610fa5389108d2e49b8c195b49c17e4a8ca144b484d5552843a93b13d324ab85053d2c28a82650f41c1632ea4bc9b96641c45a822bc5d8751021c44887d17a2e48697930a5a4b0aba2b255545)
(k 8 31 0x13d264518cf17a14abc86d1762a42e87514e14b58427aa0a1e55c5384aa8a5f43a85645f88b27641d614b4958c20b343c591450822ba5298a0bd1729a8631265f42e59b2440b2a0b620c71222f4c510658591059a7a2f4510b995b14a2ed410ee4d431cb0a7a4ad1504aca996516e598cf1229e95526a154668bd1940d4a091a25a067aa616e288638634ac2cd3b5044888d0c72fd3d30a19e14448859ab2314a2aaa25a5e8599721225042893b2569f9a12244f47d13d19b4d44195720e31c5389aa7e574244b91c420c488cf16e2bc2ccbb152264388c50bb2e50d028aaa8418c62a420d9b18e18686915282ac9070ca172469b50fa57495ac24086554105126a9e8690b3334184a7141234565a120e1f4868b90e2645690ac87d2cc4593b28a4fc958590ea2bc2fcbb0b32e48a8a71465882be868514f49d9352566480aa2dc61a7a2a4579663143153f053a1e8a8c926a334334bf2aa244a1))))
(br 100
(br 134
(k 8 28 0x43cad18e30c9387b2b6264548bb4d4710c31341149d0a20c220843a9615a5e9573221f44483e857c7115f4fc9794b22c22caf08230c49ca91320ae0b4439220712b4a992f2e25e9370ad25e30cc70714d45b85113aa282447d2be5dcab94f25e50d2507d0a908b274538a3352a288d2e6408518bd27e55ca58870ad32c28c594cb1c42686599e0fa5489910231c5b82048d2bc2fc548991125d83d9861022885493a96811a658a327e388af19e20cd497906a1ec208b71862645d8bf11217a268814545149395727e10c2094b34239e514bf25a326569b124a224c5)
(k 8 23 0x5e52519a4dc678929b32764bc5f93d1bd2744f4a519a5553909d1971020572a4afa4a28c3b91532c4c861a7a13a4489e8bf2a61acab8c609714ea5853b46214c5062a8a5843b85494e2c45096e0cb1522ec509414f468cc54dd2b09d1790b8aa69c842a824dc194a5314c09612f40bd2754126e594b888925a4f4a8a0e25a1021029f97a4f55905093a28a154348a50ee21c469964dc668832b22f53507d0612a4388a10a7544418b712621c21c6297a13aac895a0e568554628911322944089d24e2a69b96f0ad5842d85f94620c9d92b0a329c54cbb0d65e9071cc0870e61623e843a4a1165e9265f85f95a2949d85b25630cc7))
(br 97
(br 92
(br 134
(k 5 16 0x4181452b2621c44892e15c3384ea4e0a2438b71912a45c4a108d5a4678bb)
(br 94
(k 7 19 0x4b8c710e0fe5f86381069f8914e49720e2589c95d16525a9f95b1514d42cc7909222c7b14b122164bd96135264c3c89aaaa4c425caa916b8841833c96a965542195d0920ec9720e49c43afe1274e44b50729e24eaa8b61669d8178d60ee2622444c4b2abe4fc9792e17ed283faaa41c35a56166166a89312e661ccb83b177166458cb92d34e45445a5649c8384198e1064eccf43c21c1542688721e588712a226a32885091454164950592a48d)
(k 8 22 0x2945d8598b094a0b22ec3592a14cab9074ec4ac93a6221e28819c838770b611c8b19e1bcbe88114625c41c299550fa0b44289527a4948791526a33cc704b9165544089105a4d43d92522a2144a85b9071072853b2cc5f96225625c93959082454ab93f2aa1c42889127627e0a51452b2c45842890216667abe26a494ae96118a51415328a45845102289250f65549a91517e315390b111a4895919eb2825ca517620c664cf1222fc50858535234a9028454d5511a10d3517649c9689d254629150f21941e8672ca55c8388308331c87)))
(br 101
(k 7 22 0x11a33c2285d0d24946285c52b05f92b30e3a8450ce17e5485d0d24f5350a92349d0cf162152469221554d55905dcc393a9a96616f13f54c9a8ca5649894a1160765f49743c256c39555744d4770429422942884b92a1dc1acaf19e21c50ca30952c42cc7d0b322c24ab295210f594c50555352546295347c2aa9aab219e4690217717e21e98854b0e3a8aca4e1dd0d)
(br 98
(k 7 18 0xa899106b2561664ad452ba2fa1d4810812ec43a822a2b78244b35641d4950bb43428a254419071761ac5f88a90ea084eab221e1c4be95923e2453124e1455049684193a1c49d89c93f5f45bc5917613a87898a3e282b28ca21e6450d065256554a792d17112c5f8712ba256868aaa62a88514a9aa22497a2822a4a1)
(br 93
(k 1 0 0x0)
(br 95
(k 7 28 0x11620e9c9511222143e9892ca4f4494594389160e22445b89924e9a93d0fa2849d09d2340bd22d510915650d13104997a5a4b994f2b2234ab96b0e211c3398b15210c4351f22c4d4b709d5bc5ad611425750f0912ae2b89885dc57ae2334aa89a95220c2ccbd24e8695b0bd4e47b04a93a5749f88d09d26aaa84b1352842b93d132a0841d712821425b9354ac4b44a8b89314ac4ad3f155494a088709592a49c8784b2f49a841c4b284b1)
(k 8 24 0x2048397a4a8838e22aa9a8670ee2a41dc990fa2dc9e8959312e22f50d13102d92a41c990b21f45650d0ba1441fd2b31c2562447114b2b626a13157d5127e958a90bd3350d0b20cd2622a4aca4a9c895a8205d2561bcbd1450822f48689aa62244ac8458763a9072543e85650d4f4970928ca24a3e94a2625540ea45845a564f495132588495411321f44a8670de25ca889d94f24c4181643a88306c49907132408ca91565c14ab293b4f4505310751ac2ca31d390af152958988d66fcad95f5144e4554c710a3349886b28a9a8282208ea12aa797128a32e1ac06d5b4ac2c52527a2828393a2721d4a58a547c4c466a1a14a434af8971161f49128428654c9312a2963585b845b0e958b0a76256ab813aa592e26a95ade0ea9384e94a2e283813d4f05e1264a99721a49ca195304b4ac9781b31c31c4c54b47c52c9399e0ca434ac9413164ac3f8a5a9e4ec388cf2f50f))))))
(br 131
(k 5 17 0x18e2cc5ca724f4988790528b911aa58430ce554cc8871522bc494bd54c17a2d94e1ac658b1)
(br 101
(k 6 13 0x5045982bc254a50ba2e45392e2ec4085c5590da5444094112a468a09669a85c8d22aa2e45687d1664949889d10e28cb1)
(br 157
(k 4 10 0x26a18e58a1e1a4a78a326e4fca088d)
(k 8 30 0x102244834d40868e24c43e8a520c9c976244ad29629c3492f16250406f36ea997524e4944093912a2445e8a70d6434cbab650cb1853a961fc4e8b70a084f0824c8af24a5844485d0510825284c9222aa408328a52e45e89b8ee1262ec5e8771222e44c4a716e2754b053a9e47caf9a72c249c4b05ca6e2c2a094f25a5549296f2e231c53b360914d46b153132c584d42055349cb799b23e53c5b9592965441cc538b712aa0ab603ea6ea896113a29c98a1a418a89312a6979660b90ad554b327a26a988a2ae2126a985994131c4082b92a2a454d0d0d24bc58ad615121a0af1724dc3ea1a1b4588e249c5b889126294bb15226a3096b296204538912824685785784694156c2b86920c2cd5310e2444e94b0c613a4087d0b325452803f0de4c85f2ca2140f8cd94a2b4929662342b4910fa5743490617a4384316e5d8a91625183583b9264b84185c97a49c5b89913a584ac8751522545694116225d3f)))))))
(br 75
(k 5 19 0x43c43c4b42045b90d43c529311622bc8a93f2ca2445493621e5e97232451941)
(br 97
(br 107
(k 1 0 0x0)
(br 131
(k 1 0 0x0)
(br 101
(k 1 0 0x0)
(br 135
(k 7 26 0x939322dc40819e3d9664aa6a1c43e95710e25663893a965ac5d9aa2b221c6789d11a2c49c8638a25c84589919e14220c670fa26c468bf2a49289598a0b3354a088314a4946286a90e5e84c4a795908b2fc22cb30b3154b085c99e6aa1a26a176678a14b41314d42b85f0fe23cac9570f26a94118a26c4d4874ec26c5984398ea48b393d544314c9)
(k 8 27 0x16f2fd2b2caaa90d2fa52cc089a8c918a52c5ea7226a142648ce25e8a898ac209a97e60c999674ad5f056d39554b286d21a1e4469152be3a84e4bf5644fc8107b10e26aaa9592e44c48314a0614e45e8284b34349e86392a132c88510b91424085ea5617e3a8868b331498a5a0f65d85c53506a5fc4685e87b2aeaa94b16e1ac4d8bb2561465c88307b1165085e90d144548a52442aa9c8a1266095245352965243c84890626a9e8c70b30ae9669893927a4cc9386d27e2f462a5618a64862a5a0c724e4fc409334ac9c87f10623c5489525a2443194a13f2548d22a2ed410b927a2ec285352922444acc52963253b16133c2ed51)))))
(br 101
(k 1 0 0x0)
(br 160
(br 107
(k 1 0 0x0)
(br 131
(k 1 0 0x0)
(br 93
(k 6 27 0x6389b966184578b112259c408a912b43c4a93519e26aaf85f836a6a524930b354c3d9aa18a5e8b70c94ec5388311a494508ad)
(k 8 31 0x4b4ac43c9f89b0b38810b7214b31523345793f12a2f44fcbf4ac43c634bc314870b352c2569ea762ba2f44d50f2965249305e97e28491059a1e8a8358b32762f45f95726e5dc938224284b315232aae9672ca4ec9b8ada1e978264aea5e2f4b393727651aaa25e99862a2a17e4d4874e42b64ad0f122166358959362baaa86d10259c9f8bd0bf4d4438751e42248795f2964c4a492b4b427a454b39330d64d52f14a6483342dc730d624c9d84ca72039a562fd0f3145e8958b12ce4fc8a8790963a85f95e17e4889b8b726c4ac518ae17e26c631390bf2545490e14a224c94bc4bc5093d4b48b0638bf4bc5994b25617e3186293609121e3245ea5e4394e10e2dc4591a2be418428bf10252c3b89b27e324418a71262bc488a51ec2fc9c88aa1e4b46492b54c1492b69e84b09e93b31659d2f4dc4889d0ea2c4409bb0f62f4792c208237953296494cf))))
(br 73
(k 8 31 0xc707d2cc518870b629caf8794bc4888319a2bc5e9610a112a2cc2aa0ea509492ca2f49a9710c29c8691152622f4914bc57d6113913511631c34a625855b25a20c2cd4b0b71ecbf19e6a826e2241224da625f8a7296584678810ce6aab209516612cac95f0e21f45b97e5885153127a4cca591526e2045489103a8af26e0ea3e89a90e4544490d102244679aa17e458a94bc528b717a5d9510a50b326e29c44856ca116657422c674e42cd2d26a1ac6781663295b1526a8a10ce1ac5b8a50bf2c44e850cd54d43ca620b6a49510f614a4d49b11a97867a968789b8812fe5cca785311e26c589611352845194b15e4fc354b71354e4524a90cf2f4288bb0de2353b15a2925c41165f8410da184ac8ac93f29256c5555f2444e5710e22e29aa1a1ec678629522c4b093b14a494a88bd324838d7)
(br 93
(k 8 37 0x25a2fc3782a243c528969624ec3b97235cab91511629c4891a3144549897e11aaf84588d08628c5789513629c568d717e2c49d8c726e5481623788b12a4eca4857354b310f2ae4dd2b0b11ed2f022a26e57c3f94921a1cc48a6259cc785198a4ac9a84f1bc5492d1169788d14a2545386449688921e57c548a54bc8720e1ec9d9aa25e409512642e48316352c4bcb704dcb4a1a57c388a914a2dc9d852a924b49a87b35463925162584a899218a5e8a1)
(br 81
(k 7 23 0x5984d4b918a244b712f4dc20d310c9264b085bab2654538bd0bd018e37a6228a4e4b314eaa845a6e4b4454c94bcb086385396e4cd2b15f2662b898912262a597e0bd18e9791a0792cc62a7612716e2944485b9161ac3ca5e2c4488c9276584630648a53144490e1926781312445089935420d592724ec4089d14a2c46487511a21c6ba6a3d951)
(br 67
(k 5 15 0x2e45085245b9aa4c4b088331c838ad08d43ca893b14a2c44bca9)
(br 157
(k 6 31 0x1490539665b4a292522a1ac3f98e53d590912a245492aca1943d85b97a2bc5496727e4e42dc2622649988b2844489518a6149e89b2c252ca28570a75245793f0b64b4b319e112ac86311a244d519241c6b86f)
(br 165
(k 4 13 0x33c9989543c9c98727e5249689111a1365f8c9)
(br 155
(k 6 20 0x28426a4c4ac96b1526042e48d43c5792d10f2c421e2c49b17e4c8a11161aaafa5e1aa6482444d4c186b0255392fc669592cc5555f18e2e52f0bf20c679aa5446f15919ec58bd)
(k 8 36 0x6792b2d626c9c843caf9422043c8a221e5e863132598959222e23882c44113a54c9512d234648151102638a51621950f122254b297214e153086a621c48aab23344888931629c4a89d1025996b05ad35524bc99122a4f49888909b1448685d0ae1a4b9063aa2468ac95159426cb11532f50f1923c826cb327212c398c716e3f8af05c8aaa1a5f85b9392660378890752853115e59486aaa2568797e2622849507718e1f8a909b15e4c837a6a27a2dca50b715c154284bf4b44c4af972272116144bf25a2646109b2563882e444a1e26cc090217e57c2fd555640639323396528431d2b524b30bf13116e1fc4d9273020ea309832be1acb295925a1c4b312215cc505716e5e84582625b87710a1fc4597e378c61622045c8a11223c84a8b92345c4122628a91621dc528de648a710f33cd502050d1668789915e2f4af85b1ed2f)))))))))))))))))))
(br 131
(br 109
(br 142
(br 100
(k 8 29 0xca23c3b89309e19c9b0cd19e519530569362a42a52b0b21b4408d22ba1e85692e15d1a49f12d14c08524ca50d606b50c2b49313733c5194926c23ccd0e61364085487a51d3b0cf026c5195a3c8591020f418ca906b33433c834dc4dc544692742994e2766a852d3709b83d5244986d163574a896733cb59a7216146a985313a2a43999524a4acc70c511218a1f44688161c276629532c620c639d519a59ca90e6a68a49592a25a49589ba824fc23d8b0cf4ec6285692e0da3988310214c4e8d545c2fa4ec9d32c1063188d15214c498a30e623c4297628e13a5444095d3144192d2de2ec478c730c1125397e05faa6ce9852ca564a695d2d645c9d94329e554b794921c0499529d85110618c9d2de28c6a8730d52ec6391717e33c7f)
(k 8 31 0x8597e4c46593b28628c51c25d2b22e53ca1879146618a295a0c32347d10a058cbf14e53ca193b21d45146348a585f9522b42b4c526c15a4792225a2b4730548c52fc4fa6e2ba03197e20cad13e55c65a165cc519170e62cca78c32764dc315435f40b33146188d1252b4bf13e28c9daa633c1a4184514439521b43888922a468b313e30cbb09597e2b46198e21624c5a44e8fa31c4dca712228e4f8969461fca986911a21c92889176408408c193e668538c70c309b4acbf3540b98a7a5aa299313760c50c1d10e2044789d08a6284895a18e398538fe2349734658cbb852cad2ec42825a5198a32c299631264d8cd03495a67840906196618d52a62cca5))
(br 95
(k 5 24 0x3548b858d0b0d22b45385b176245453265952b21e21c9f9572a6554a59372b2454928c9)
(br 133
(k 7 30 0xc30204a513a508a90a14c458498996a6a565245354714d4fcb797d2ee5b464a5a2b4a595310e244aa917031c991226189b13a51cab88712b45c9f94b2c254c4286915a08b9860595152b15f4c49f8872842655310a29a4d84a95a5844e8a92946786299225ab689883152b514a996d18e2b442996a08a2a9e354ac8cd)
(br 72
(k 5 17 0x19a2ec26c43cc314e2b431a9d8852de5842854527e274b694a21e6a8a2a9695852ab253c98955)
(k 8 33 0x296504a889d25a32c619710d226435407f14a40a56629490fa56ca389327a14a8a8a99322b4be895a6e21c678cd2aa879171552345da765dc24a9d9551962ec5388729a2648a89b11aac8ac92b18a22e26c969410a094a0d21f418aa09864b40fa62875294a912b4dc4288917d2b4584b6aba594ac847b0a9288b92533410e28c49a4a26e6694e12b26c6189594a878294c52ec504d54ecc910614d4dc9c86484f98a4dc658a913a234494c3132a99a912526e3e89ba2e5bc294c70a711730cd513b1372c69e97118e5bc4e8d56044dd2d14151ca10b385d82a8c316618e1894a2749f9732aa54c5188714e4b4548619362b4a10d22346782a93251caea82050a8268c2286927a53451a2e3344f8d52ae33c5392d28626d3712545445d595140a12945ec9f854aa66493d0a94dca38a98c3594295590c529c678cd0aea6e19ea995a2ed252e250ca689911a3554f14125a534958bb10f45531)))))
(br 133
(br 134
(br 112
(k 8 31 0x64411a5f947352146cf8514bf30ac59a532a12ab685f8ca60467c85306958a8aea2a45346645152b0ca1ed234c42b4256a28912fc469672ae594bd13156426cd70a327c54ccb29617e4c4514b914515a5e8a299a17e95a4e0a317e6585faa650c204b909f5342f531054996ac8a6b4a17ecaa521512fc938a91275644e89f17aaa852d452aa2525e89fafa5aca19472625d5490a39425249486d3542b29f96313a2f4da9a532a53c4f98519a55ca394b2460f29383aa66648658b91523344d899306324a488f13e10eb399e0658bf554428ca942a28a2b4a17e3d8811452f45c9490f228e17e499592da1e45ea625942a2a2a5629658c938a130e2044f8ad0ce32caa95715ebe8cf192262948544a32622a2b38cd2c215158c579490ce2446b8aa8f64acbf0bd1423c8509493245f42fd534a45954b4cd25)
(br 100
(k 8 28 0x3da4e186578970972a44196d0912ec3f8bd0a917a24e564c52e217c4487f0d21cc2184895e1869197d2d24b4a30c517e2449b15f24a2854f0aa95e3c81614a49c96925a1e4a33145496d11e20c449811362846386d1aa2f43e8e2146284ad04997e30c969ae0aca72524b297524a1142a91518a5f8d52da5c43687713e2f40eab09ae2b43147109f1e428d4f18448c30c469464082a46b04da925c4bf0d72b491a961521c45693915524a508c317a136488494af204cd)
(br 79
(k 6 24 0x5c4c327232cc89570e659457961126204ac94b0b9234a8819e515252e42554d056a526584a98a9186195915924cd70ad5544d8408d7264234911291bc53ca1)
(br 95
(k 8 25 0x4a9462962c65f5230c3494a49452562be535393122c2b297a246ac85e89494b12948c9594d34a9886f2b217a48891996122468c884aad24c9522ec292af9452b42964ac4ad472f42b4971275343c84cc2b54b28a30c9597a5a4469652ba535230b9564338bb5c416151c4688b256594a19452d25e95e26c1292e25b44889d29a9894517d5845797a17125298ad20c2d28b48de594acb0213f256949392842b29f9331594e4c092324a4ad5501323081ec952e43c89311209335c2e43494327e3095a988b89455242098913a2bc9497a234509550a3a62ac8b0aca968af8a1a521164c92d2aaa880c44894d25a5785d9470de534a895311a2e4b49291864d95f0af5542bccd0c310e45c8a91f26626c4992d08b19c3a9272aa5242452928426248c8b14425a26d3117257c4695518c2e4142245312546104da4e638488992f4d5)
(k 8 21 0x1590c54b41854d0c34c41843889189325226ca312d5644c55129aba85c8bd2440af2e52318a11a5489b1ae4084184b9594b4b089119635c4989b1e45c4a28ad2ca524b09512b233c37ace15e234919320854c4378892ba31c3a9612a25646189918a2b4cd13110e4a4a49512c625a5d8918791364189124e3344c9aa26248c4c5273025a46a85c98e5846289d0fa24458d4d2ca172ac8cd2a226d4b0d515a48ca8aaa0b9354949552722b4a289329653ca1)))))
(br 139
(br 130
(k 8 26 0x276a48618a299635c31d4b16f51c3246b98a0c750418a528bb152624519952ca508b093a2bcb397d28a354b4a76969430bf2448a82eca28c519235489122604589710c5564c2a3a047a926b93f23a2e69d8a494620c398b099623a40852852ac224458959274645532865153908111f1612bc5494b13b1222ec5794a47432c4b8c92b60915651d54c2f28eade6294909d1943148e8c90e258cc711d54458830d3b14a204a11391625f84a8af079294328b18af4e410221ca51bc2bc832a20c55044889d292544a10c92fcc18294831265d8a09866b8474c58cf2de59cad94712631caf9965cc4886598658c4589f17623c734944ec32d451515b4524910d528a5b4a98cf13e1cc40ae218aa08b88c5564a58b14cc35ca89472e22fc6194d2b647cb693f0c5564a19331aa514cd)
(br 100
(k 7 27 0x2144e85f94b31411c7d1121125285f95a59c3985f8ad2762a48e8c532c524a10c314a52c5e8ba0c550461d632f24e413a8ea96122ac9850b0a7e54861a5a25ab88af2a220c14c892921cc14a288712b4544c71022841c46197e17eb49461753145f8af2ec28c3e8a8a4a2fc489611862848a8d52c42b4cd)
(br 106
(k 4 9 0xa88a51425c8b08a52526185298a4ec66915)
(br 160
(k 7 26 0x14713eb3899284314a530c2c4af0cb1e43156d17628a5e94b05194a568658de28a488af9ae20c2c49286f1262645694b58c5d441a3a25aa4861ab218a4e45152d15232c5145d2922a69282f5255f4308a993225a638494ad95110a32c8e9269488eab21762b4b10b115e5086f2fc2fc24cd71224484cca3a8a2443485894a11ebc8b0a52292ac91d112468cf)
(k 8 29 0x234549492ea24c5d87517a6189c929126234bf062a524884695e13a44830d2d2544a4c194214614924ca386f13a31cb9953071564bf2a25a4449321265845e85c88d0f220d5923a1bc9f0c333425a5153952c2e45ea2a1590b9254ba8c530c5d8a10ba4746b8871125282bcb90f22744c8bd23a5e45185133c52c4995a12a29a133294399732b65b4c294713b2043792b0b0aa25b45913e28cb90f21864b8bd1854a52d19a05692e614948930e22fd2d474229750ea2148a96209c986528b12560cb2e4418a319a30cbf0ca5245cc959493321e51d0bd17ebe8a125233d25)))))
(br 99
(br 149
(k 8 40 0x14a4588f12cb691d366589552ce0dc219730ba2542d8970f617256ca99452de5f82f8bf62c6853b0a150411d4304f95a284c905f49c1ec6b1021725d85c98a03f892a520ed6314a25419a465049d8bb07e1dc3d99635c2843d89f26c123116a68bd2524948e9410661dc2f86b11e254aa9431461ec3c96235c648a611608b0be9185f996524a08863244dad619a2be24a9192714223cb995519a2ec649622463249f13639827e6499a50c509270e614c3f9452764c4b587d12a35c5c8cb10222c5702e48b0b948caa8c92c4278a90d61f4c185094649c4c8c51452fc6b8de2466a8e104ca9a2ce32291aa24544c529098a5a284b693f57c28c8f1234e429583292292a086ba4a26caa86b19a324c3)
(br 97
(k 7 25 0x4a8a12f2494b6a5a24e2be5ccc39572da24c3895123e9da0a1168a8b392519c2847526216735c9711f50c9f9391450972c4328d724e60466d4107d5c466a3a12a415552f623e2ec939592822f45497510250c98aba0a4942504a52ba64923)
(br 169
(k 8 35 0x25d250e12e4384bf3161168f85e85ea3e384d70bf45418a1f4a487f28a5448aa0a9d84da861232e4730235230ce414ad9434e4b697f27e47ca08952aa4ec3a8e12c452d2701f5253145f8589721624698b2868e856d231772fca48cd19e568151494a094b18cad9150e649c829364fca18891422f4918b13242345f8a113b1bca494d23e474a2931246504324690ad1cc2b8648f625463c468c928215cbd102136678990a095a50c478772922544d8a9294324a493e1f4325050828f22fc388a1314a30a30aba4624e4f89506e06e829411054ec3b96220a3987b29247c9f8d713625c709960474339690aaa0865494918a31025c4c09591322a4aa93f2da514a887d414246829552625888d1252fc4c4690b11cca18938d756c2849b1055242fc5e8b1324274509230e62c43e8e235493)
(br 174
(k 7 27 0x5091f2821468e97329645492961324299230f625449426c4c88529a1469f94b0f26686928a2543e97e4c4408730d72464988b0a12e61e4a891f0c61c45f8a3414125324ad1762049893e1411165544d93927e1445192313e829430e22fcc507923e6584d9311024ec3992317a2a4529aa0e2678e1)
(k 8 28 0x1413245f8929262ec508234ad13e2e2939152521929689294225c529452622049b0a31cc2fc951271422f48f863354494a58a90e6828518bf0e62eca88a12e45cccb1c223a4b45893117e15caf837252286384bc9612aa5044489b11d3242b527045a3a554408a51922b4a5a3e31450852a0ab195b12a262284a196324e1f44695519a26c5f8138a52ea3345091d0d2584c90a123a525051c2518a090508b2fc9887d1c22e51509894a498a08aaa5a2fc4b89b32d3f00a6514b12e4929553069688f2821746b8cd024a568c62049393655447856a925846b8970e65cc448bd1626485c97608d286398d70de4549292a2c68283c87306f354c505c8e11aa3248f8e62eca10bb1052c48f8a112e26ccb02e4a196232ca090513235d6312e3344d8d517a3848f97e2e20e4668691412c43795128a4745c8bb1521725e8952c228215a6697e3149888119628470946b3923)))))
(br 94
(br 107
(br 102
(k 2 2 0x5f8b9)
(br 100
(k 5 18 0x5782b4e124ea991f23a2a42797e25c3585693e4b42bc8288d1322944b89d524bd823c93224b392b)
(k 8 32 0x15e28e9684b12613218a254938790a98c65689123c0e2314932745f45b08b18a2983197d24a2444c88920c4cc3309d0fc13a4990e0ba548275535ec27494ace06922c9691524e4a49997209d54c418ae2fa3584a848972618418f65f8988514930ba4ecb48630e15d4c1845ace2a5251394a49391f1945549391f25230c8d04997e28a96895186454999275ac4b422c262a3a8a58ca986b2720fc2b9292665f82cb220ccc189f0f614d2b12d23e60c4495315e4a44a4651224ac4acc32940999265787b1524ac9389591647cbf1222925048a91d51c17e4787b52c24c5714a11e4f8c357417ea097d2d629422c9727218a9484592223422c832f659c2b85248f30c3149f12d224504505251943148f92d0e228896ae2185050652ec2ec2eca39393148f92715324e4a43c9064cc194389491124cc4387724c6049911a1ac2ec5792a14a5c8a91864ac81)))
(br 98
(k 8 25 0x4a50523a54ca28478504c932252cb495525a48d1d05f2742881c50521c3094528c204a089d28a584a591627225d2b1410e2b393109d09324412ca32c22c69595b12a262252a99411310ce3249cac21431c44753f0760ca9595b0beb895e093244bb8871acb38478389294c44c8b594528e8e8488ae3555d0919412bcad8a218424c494872fa324999232f6184b392b262938518579263d81c48b1225497e07712917c4948f28c4a93128a48c458611025281c4c913a4f89c89f2a65c896825428c4e922122c6a8232213a2fa622522c84ea7213a548ad8a25f84e8d511e828a28a31842bc4e87511e25491831a5612a2e92d10a2e24c947085126549832ce27c711392e440986082a8253c6194d22a4949c8915746a82690e52ca293112a4b4bb)
(br 93
(k 1 1 0x8d)
(br 100
(k 5 16 0x12d0914943845749f97e49c8e8a5122949611121c2a596713a41466881)
(br 95
(br 73
(k 6 17 0x8f1c420c3a847a3a48c4748d24e0e28295e15e4b92903895e4c88e9620e21c263447a6231aa09491122143084396223aa58a2a4e568438951c22b8910b112a6a89385144aa625788b07112a49cc32462449d)
(br 148
(k 6 22 0x14548c8a93327e594ad96d20a4b4a08b1a4e23c4accd1233842e4912ce15d48c7097d17419148c48a8a505250458c35ad4916d4e44c51d)
(k 8 27 0x4e80e29591f2969896520a474aa82bc8b22499ad62629c8354712c42b82e898916454b90912a41d48f09ca623845c9460b154d251652b416928ca1a624e4b0858d9f57c8294b13159c4155d1635cc4745d44b54c2be274630fc1465c99a01f50c8705695e254959255043353308b14c17c4787528258c570af0b94c44c51d12a2243184c99a21c83098aaa23e9c94112a224439222a60b25c8d5286708a095f29a68cad9772c6334b099f2ba262a492523a59467d3930d4708b1724ac2b87111a20c4885f43c9392e4a09462544c8b105d23c9396b1aa3d89280f622d472ee328271624ccaf1312444c43f09593a1d83290e0e21064a98629a4b44acc897529a2c4a59771532149291d10e30d312ca5c85ec2e56322c490b1a567092715314615e9284111a282569272965948e90557430c4195d30213a389271222ba8e84e912132bc90535523)))
(k 7 25 0x4382592d2bc4884f95a10aa086b306246094a469588112257c8e97249c8a8a9a4a4e40f29596251841812a9890628a8f9462443c8473340a292510e989bb2665dc9397291a9625659c59427696972244579391164b88919a2dac188fa9615a389530d614641a7e12e0ca256ba9254b411d6730c584584969412529191a1312a632aaa2a623c9312b04ad3115a4b88124e968890b094a51c2e93e24c635412aa24549066a4667852d232eaae905))))))
(br 149
(br 74
(k 8 36 0x1d42c45c83f94a2045689d18a306b680de6193353561167624418a34b42b94909db1e694628a319a274a29532aa9c925092829545314aa94926211aba89d1064e45f8a296f2c4c30f60a12042844ba8a2fccb0a315c2bd5350429a55498986494c18ad1729185c42e55f2fc9393b3060b92c54d12235c568234b926206f13669d310ae60c9c98f28e684ca9890e2554bf2da5042fc751ae2b52d2923142fd2508d18a5285b0ca1e4418cd18c35c48cbf2a62949905889195e1cc4e8a914a988b92be25a15e5f9866241b72aa5c52d2fcb4a9a25ab08baa922aa4b4650f22924682fc9198650861a4e292c193b155334d505293b28616c3587b176a08632924e4988a319a26c4c88d0e623ca98ad1ae1365c93e1461725f96716751448cd519a17e579c229a38515)
(br 106
(k 7 24 0x310ba224af89111a384918cd2fc24657c3797f2fca11231ac549162463c82fc9687085725a2c853152458910e617e419492be2ecb930606f22d6715b31425a08f2846f22a5b4a391d15e1426687918a5d45491660c1424a4bf59c3346d176618588ee294408c9)
(br 84
(k 7 22 0x5fa3a1292fce10ae35c4fd2719a1464099219c45850428cc9106b183ea76234aa8d73221749388e99a618408494c34a44488f0f62ec56a8a094ab6629320c32fc8e972146494334509924f8505451729685c8e1125324a517525a2fe2e4629490f6644bf2a667c47a62069324a294d1292345c91d1321c49d1250851252fc7d282234b1)
(br 54
(k 7 25 0x17e0fa1724f84f93a1d44685c99a5884a4708bb27cae8652b6504a511235c4948a95d2ca4b4aa85b2661cc528770d62bc668bb2b41fccb29220c6284e88a8852e42346529224aa09551962526b8570e614a3b8c5306334c5986058a469c8e118a524a09023244796f)
(k 8 24 0x162568379361f4968d728a224988b90c319232c449633063145da4614a264b894111e26c6b8c52524086589b10a5086189b142358aa9230c332ccd18525a4188d028ca52e4aa8d70d6708b0867c94a464942c55513151c50ca996359c3d8752fc2e25fa821426b8b8932252628284650e615ccd0b120448c6194a0c89629193e2ce3342e5250a32944f8d73845142fc4f9612e44496518a54c928153614ad95f3325343c95748cb111e26d291995043348310235d750448c524a2046ba8a052a9a589712ea594328c52e52d22c33414651c6510213228c3593e2343358b0a33243347716b35cc30a31cc2948f0a354c28cad1c25bd5d0469292fc708cb1762944c85cb063245c4ad0d61dd49)))))
(k 8 26 0x4280f25c9c22bca50ea30c28a4b98a1924185c91a224aa8515294c4053294b118650862a96129324a9815ca331428cb94742c4284c91c28a8968e125411e3888114a51441949162828cd019262abe9494d0ad98aa09530a123c4f88909d384384ad0c91c2668b90cea52a285c93910615c38891266314b089d2824a88f8c952c4a45c94a147192629551720c55844494111aac861af21329894b09b2b52d1311722344494b15a514aaa3a0d7a5254d712aa505050951460de564948d72fc4e43914130ca6894861a4a828618b92042fc65a8e1452e49f12618623c99127272678274b925247c385052822446b94a19e5d8829290a52ec4988913e35c4c94126252c2e4cf4b4494514b914a8e81f5290949c2414998c33626452508558493851afa4b48e83294a234c909b0e24c4438991222bc5d8b928a2545f95aa484c49b1864a465962548325291421ac588952962ec9885da5a6a923))))))
(br 145
(br 134
(br 112
(k 8 24 0x14d5843285acaf94328e3129e8bd3722ccbf51428ea8aea28a15a9e8c95a4544cd13727a5ec59ab217e2c22e48d06f5a4598c919a172ac8ae28a42853c7b1c350c9b9690d24ad9b0b190a49c9993d1929483d9592ae51d2531a28e11a565552665844dd252d22143a8bd17b19a17eb082b9161a42b2ce89d102554ab91a12a3b81ed552f5450cb27a24a508bd4a429c22cad2e4494c95dc2f4598ad1724ac2f4690a70f615e498b32565f8cf4c412a5f85f8544339265689d5dc58cb897a2b210e164ad3344c59b13d2ae53cad89117ac68ac8f620cb082c6ac97e1e424a6587127a50cad9375d4a789913a20d471454ac21c32c591065c8ab99326658c58d4712e2182fd25324326585b95542b42a4458792fc4998710653c4c89d2142e4459471264f4a795519a2cccf54c55417e4a95733e50c9b8834ac5e8a917251c2cc549260de4b8aa94733cd5)
(br 97
(br 148
(k 7 22 0x28c3a8812a25dc96869314668c9147494c09430c52a250ca38cd0eeac866a4e27a3e88d16112e594c090f24e54496866a662c692851a5619a59850a62658314ad96b13abf92d266334a892535e2f48785f11aa782cccd0b34f4830b492d564468a127a354959722e228c658519722c6b78b4a9a2561e8489522f62994308b4b4244bd1710d2998bda4e2e2b58215712ccbf)
(k 8 31 0xb95441432e4a127a1a4278750822ccbe846ab21aa2886129e49d4d0b91c44ac8114f21c2fca91462b22444f8871522bc5d86510228c284952b61c49908105da864897a1221945099a2b22443295b0d52845d92719a6289597527a49ccb13d324192ac8bb1964aca2b021276446a95b28e4cc958bb146284658c9059a9a324629a505a5948b8cf256284a2a7a12d56575584145314658b929e545594945f4969270bf354c89331474aca295127a2b2288cf0bd5343541ec9511612a6794d0a25144889f2cc21c57ae217e4aca30671164ac6299a12b6444ad7f10631cd181c4950f627cb32642cc3166aa7a50c5184197e2c29597116b53c22d450a117f144b0a9a4946b17632d31))
(k 8 25 0xcb096a4e19656c4ea7a4dcc90c96044a84895a25c5f9170cf192668579662e2604b90ba91a33551564508c085d92d0f218a9e8833021f52724a14e668cf0875aca886495a2b68b92b1160c512d2bc5f9926584f4cf2143257506699e2fc9e96624a2f4b94a420c65a620bf254408335590be8af58d3125a13e9389ea1e15e4dca6a561025d9662c622c4083712e50c878731fc5654b2b61a4324910a88a8ab253c9884a84225c2856b1835fc4f43d13d14d4c52b0812ecb3041a625e947095234488bf2e41665c86f17e49cad9470be324348913141664a86b29e1e4538a124cd5)))
(br 139
(br 157
(k 8 21 0x4e50509514a2845c84689c9626195b10518a2cca59752d22e44baa21e44b54d5849b8629aa0c32e4ad97f316264544c51122cc12a32cc32d65dc9b942594a58328d526652c4e9451528285c94351d3d0b127a18aad9371122ec5ea820cb4f43786b0b61cc3f8a31264b4a099e1595844cd3d2961866a850962142528a31122f4398c73243546199a162504648a0a6e5689c9052ea2ca47c812b61929e95d33219228e40ab216632cc719a12ea28a28e61929b8598c32e42e4ad18b33d25)
(br 86
(k 5 18 0x2945e9221462f44e97d25a94a8a21c2e4b115158c3c8cd12e5dc2fd41192284504c5)
(br 162
(br 92
(k 7 29 0x13d1c4488cd2962044b56114209499630c8d0ee1fc3d833a6191a2383d2d21449292b166062508b088d2c62c89c96924a2cc951461bc244bf13e5884b5612f41629e9bd10252c194cf3324b4b195119ab2840afa186a68564c331418616571176664ae9611525642f45892b4b42e2594c32ba2a53d5e44a42fcbb336334be97929658cd5)
(k 8 29 0x10627a2722722745789f2fe20c388894f4ad99658c399692b221c488bd4142ccbf2521226289e8bb3542522fc254509623553d29a2f42ba94858a7a20d25095a4a28c4acbf50426432d2517eac8268659653465d45fabe4b4999792fe66cab9512862448f89cac68284f5291224b44087718e5f4c58bd2f2254a69592c650c8294156c1c43a8a5125346bc85eac23545c55113d25458450902628658508a90b22746a9510ee2544fa7a31c409412b22f48d176618a3832c3987f29451c81342509512e24dc388b89625944a94d112564518992fa1464686f08d1aa5f85fac62b25e9053344f45c55102285094a5345e8b8ad25f496986949590a12522f45893e27a264830b89965ec8d17158430cbb0a38c54f4d56142945984a4cb1629e8732c6334cf))
(k 8 29 0xbd4e44387931a5fcad947494b48b10e62646792911a4ac6a8c92e24cca194d0a320a61cb895b04cab229425cbd16627c25ca30ca2ea5088b1aa628659622724a4cd14150c32d810b114695986054d250e26141e9692f631ca187916661ab225aa68b12ee2646a86aa0a2349501d4c5166184c311218a488b12965ac13a494509532fe5052912d2645843da664dca59390952344949c9620bd1aa254a097930c5911f20c30d050ad89498a61ab22c26489358c4a4cb2fc2fc528b111a254828a89924dc3988909d56c6396b4f44a45193d1aa414bb12932215e083204a514b27c3788f91a11f30cb10c32cc518a389f2d656cbd1252fc6644293d2d656cae94b50c4944b53d26e5744f492aa250c48af21162bcc55642f4cd142354b9))))
(br 149
(br 112
(k 7 25 0x6a97e059a6222d511462e45451f2e23d98914d5e4c0898ac260cb48a6a524dca19470bf50454c204b933e275390598669aa22c7b1062a49493b15a28c4e9374f42ae5f82cc9eac6b797f26e27ac385f95a2742de3795e51d450bd0cd23e5989d2520de5885888d2e429c568458962ae2f943131504a3898a521629298307328cbf07f20c19454c2c454ade5f8a325251c9b89d4f46313d146334c9)
(br 97
(br 158
(br 152
(k 7 20 0x14a29a6a96b2a65bc57cb7a522b81b0a91aa5f8b78b19aa252b5a3e25217c518bf12a5146b094b0a5145156f2c42d2b789510657c8794d062b0e54d1f0f25542c56b16f5742fea28d64b57116f14a514b589532c5ac6a97f4ec4a4b59532762e2a6a822a6a38bb)
(k 8 31 0xde5bd29153166c399f2d2354969550a50bf0a31061e45d90f2e4ae95b4a4648d52aa34e5554d0b327c0855c458a52274d395b33a554cb1a75e420c56c7d2644a4ad9655a456d250cb314244950cba9a574ad8c713e2ec9292d504172b885ca9a4946a90f63d630b1282b58b2a860c3aba252b889f1ab4e45895524a5144a95331eb1ac20b8b0a554c89252c251463941095655632ba28268c5d93250cad84aade29a668514b929a25492962325510a9b026945c56951c354b095b28662cbd8adb4e5fc2cc378d6324544b086f282638bf93e13e5d8aea8e9d858cb91062a61629c969286172a88c72fe264aaae207a314ba88d116654668c713a5546a8e218a0d65bd512863485c8860a32e4ca8992725d92517167418ecb88d0de25c658bf2a65bcc492a30ead887ac251d5f))
(br 186
(k 8 27 0x585411255146688d162324638d530a57c8f8b92e250c494b18b7b564ec8f95f17128aa38b0a8694894a9a28a51c5095f17253579031cbd5055504a52558d9715147413b13a8f92a5146385c94612aca87d1912be508cd16b2c4c6858aa20fabc828cbf2a258c544b95bc28eb887919a5e4b195d2aa5449d8b89663884ec58a3ed184a85f850b2ea689f31a5e4a38710f217a518cd3142c4a2996162162598cb10627c2fcb595128e8f8a90a13345e8c50ca2c65195d34a9481bc830d243c588a315f2fc6b06589a2c2a38b10ce5ac6393b50454459a3a9886284a9624943595533a474418c92ec0bf3152933a234c896b2a6324548c72ca5c4af94d25a29ab18952f25555b)
(k 8 25 0x2e4948388bd04521e1b4b592d2e4a08bb12298825cb0a3e2bc5d95b2a22d25c92a172468b1aca28a928a892928659492abe0e24c892a3a324584aa81ec951621ccaf8c92ca2a56f04c92a8f84e8928ca3588f8e22c623ea2a5228a3e88f95f31464428d2915c28427445a621b43e8c535449409558d914e4b895f28628a98b022c65342c53124a1a4b28d52e40e60e26a96564458d2d2c24e42852911f22c47c4a93a598a097147414292a8e5f88f8bb262264358c924a9d85888d132654b28574cb4a45e8c733e14232c5f8bd18e57c4aa4a3241f456d293544c555131474cd)))
(k 8 21 0x14a13ea88711021f44891d3245454b17e0622bc5e8a91023149499a0f6508b90b90de504aa8751222bc9d89d93a988408b926e4585c892906334579660b35d4a5a8a1922944ec7d0a55844689d9422fc3788b1662e428d3128a5889505f92a2f42945083d8a733415e9892a12a25c5093b19a2c4710cd5fc12e98a820832fc6f13d4dcb309513119a57c4a4b12cc1ed8b3061429d8bd1025c85e92212e1f44e9552ca2bc948a882c94258458881334a08469764f812e4a90f2cc3c89119228456c7b3142c6a58cd2a28e8172a29312ec2bd472be1221f42d8970fc12a538971cc418791421bcc585da761722b8cd2962762589f22cd5)))
(br 101
(k 8 33 0x4986f3065a4948792ea17ca68cd29628cb29425e4ac822ca54945f8a91120a2628a8a3a49c2187115a554a089495116f2b227c2d852a66928709274dc4e4cf2f253428470aaa06f4143298a1334947908290251858d054744e4a2a961452944b91f29e4dc9387911a20caa98e1c2568bf28e0e218e27261955284a694f28e2b452c912c2252668199c22353d05444e94d1465c5052844594b29e4cccc94513930c2949509513e9e8929525644691d07d2fca38ad13d33c578912c425458c61a7a53ca3850aaa1c2568619623766292711a19e8e94b17ea0aa60a51c23341e4c30d21c2588ac94625d5333e5d4a591d17e98863830c6793b15a51c7914225ca51221c25899f14652c9691d3063345f88d2e4438c9)
(br 169
(br 89
(br 63
(k 7 26 0x1633845c88315a1c23183db762c6af839aae66cc59ab17a1bc20cd504590528662d6b4744f87086e0b222c4184f3566783d8b609c8cf0cc2361c2d6458b95dc8785ca4e28c05ea4a22d1d19e3541bc8358c408951310dc1ecb90fa16d4b)
(br 112
(k 6 20 0x5a2c65d4a79411162bc9489ca7a13c59162678972ee1873347b0af24c24c949632f42c65f8588e625c5794f10624a67ade0488e620c278812aa678bd0b11ec1d43197e27a94a3e159494b9)
(k 8 25 0xbd18e3542f51f12cba866aa211d24d770bd62c244570762fc4b84c41d4c314547430d2512a498b88e61062e456892a3a3784aaf609507d12a2792530ca783326e3145c89714652c298ae4582593e0b58e216f4c49c8812545ac8b09566c4f46730c254b10573341c4af0890e62549116f43c4f8418c32f464493a962628e830d7b0b12a253c3c8bf2828ea4a073296b5b460a124c5fb161aa23a43d1f19730c4f9723d84c45c9af23e5dca897913e584a58244c34f449d8b1914a47b15a2ee879390828a51aa47c488f6142414b115e18a4e4878ad2f452cb91054a57b05f9052c24c4dd91f5ed253465fc9b94f4cc1612442541434f571095554ba90520c9baf66acb198b23a322a590f14b4942bcb91464594f15a49ccf)))
(k 8 31 0x12a4b986504aa85f98a3342750505f986254388ce2343b82bc4c97e12cb590f23a414650de03dab23342186f17e5c90609730cc70a510e474a889920a2d8890fe2b42e443c5841c4c54a4a688fa62286ab9411434e4143514bf56c3e8828ee54417e8fad66193d112282568570fe458495752aa5bc998c61863994b01ec4597e56c4289505c97e4888714b25c4747505791f474998c32b62545307b1dc2d88d08b2b44c43f91f11d514a085b2664a49393729e584a18952b6418812f4a301eca32fc9b8810e61f45688918664820a6290f2f4a691d26e20c468810ee5043c86292a3345493d1625443e87314a1fc4494b0c66a8638b933c28c878c915a5085c87b1860c328d4714b4cc3e8a90ee2244a96b1424f88281c4a32fc98881152354588950ad85788d0ce5ac710a65e85b1625444085e92a61857a6e2525693d0fa2246789f10628493))
(k 8 28 0x5982a41dca50ea599aa49c2cccf14620a8e851886142294c90cf176294ad04aa0a4e4548ad27a25c3893114210c4f8a33143546697e1765c8528529720824a94111a2046484a99a172338a914124ab789f01bc9522ca109510c254bb09728c5355b30c7084a84ecbd9725bcb589898a276c394b126122a29812aa8e92911d296a0840ac215a4689896523a5d84094b3242cc490c08a324e5c4584b3204aa94511a27d050b913b1761053110219c4998e0599062bc949794c4468930cd2fc3c85f0d2244829aa1724e44593b29e50cc68518bf30a554578b328a8f96517b5bc4cd8128e2e228ca2a3a0712e4328bf4a4564c8a4a17eb08254d550426228cbf1ac2e44894556c2e4ac8922b2408b08950d51164a492a6266894a0a146638bb30c24a3d9550669069888d384bd))))))
(br 112
(br 157
(k 8 29 0x79052972214aa93e2664a94b0a54f4514cd095354568930793248285c8a30b927c3989f9592c61944890529658494851aca4f4b313924c4cd550910ce594cd0a351c4286693f2b427c24cb32c427a549ae0af54cb09650e21d4528931121cc9b8cf15a6485c89f15e3344a9474ac2cc294d992b28e12a4cd3f27caa84899a24ca08c91e5252a21361d424a4f5530f6234988c933c33d3927e1663186490528a3342b873122254a71aa19e5885497251c2e52b12e2b51f0cf11f1534e4aa96618c259470a99724f8599260cd2cc9e8ce17229c4fa560966b84f95a50c6a9162561c41d4489290de2524f84499251cad8a59452b651caea6e13e5ca4a0430ce5644888926e928b915e5c4b493123e22cad0a2926274949432566b97a2624acb29832ea24ca98cd0b14a50f)
(br 94
(k 8 30 0x4fd532e62bcc794933e5bc359632b25dc8788b08f20c5996706b8bf54cb79a30c65ecb186b17229cb397730628c28cae9a533a27e6b8bf2de5a422d0f1aa21e49a8e13e58d3713f2cd29024d2554c7b28615e28ea0a5609351d570ab89313ea39911661ec358a3102584cf9692b25c4ae94925652c6694f26e594a1a8a30e4fd270ada1a2528794b12a51d6b12910e21e2cd0d2a6134a295512aa684184397252c3b97716229e5184997e28e5f531129194aa828aa3a52434ad10d5343d86b1252cc4489524e9980865f87522d1f)
(br 135
(k 6 24 0x8693e1366785d05f86314e27d4729e2b48b0bf1cc43493326126c195f10629e2b26a8a70ea594648f21ac65a524e4588a9a5652c4a8cd)
(k 8 37 0xbf2a42cea98a304fa7e60cbb85ca668686f13117716727ebe8a71252fc87085694b488689f6242a54110d2ce5055317551459ca513f24c14652a9221a2e45d086a4a4fc5c94514aac8458f2a3817e54a7e9e82fd470ea6a86aa9e1aa28d3705caa63d824d0d2bd290b92c427c28c294b928a174aa8ad17e9294f296598cd051c1e49f07920c4e86b1663250d272948cd2962c4cf05c941494a589d11a1d45985094a5146aa560cf13e5c8b31ae4ac578c927aa6859c4f50d4a5270564b384fa7e1ec93a1a324498af1592cc4353d14a515291624ac6694b5ac494598cf2542bc0ca205250e65944c8912a25bc3d94f03355333d3311e598a72862a69f8aca8e2a6588a397e3544e96b28a828a28d503da7a4a8871361d45652514e2bcb49612522c45c93115a1292fc5695729660cb98d51962c5472724ad1f))))
(br 101
(br 99
(k 7 30 0x4993b1174f4bd86baba18cbf97113e17c4d94552c4ed572c649c16335ca493b494d5867306515530bb4a4a796722a15349c1269d8b345cb79294dc18c49c7b2c68f84a49313e276a4a1e1494a4b191f12923e3d8b12e259ca9ad629630a949392f213952d25474a504e49321e1aea496723e5295508614c41ab623a16f4e45496323e929272524dc8795528a2344f87d10666871)
(br 134
(k 5 19 0x18a4ac2da6b9334a460559324509272aa43c4a95117222e5f8cd28a4dc988cf)
(br 130
(br 139
(k 8 33 0x4cc524a08a0a7a276a294a2b2bc8a09471aeb68a9ad617627a6bab62a6928a8a3a09f4ecc90a89454cc8f852551474968a913b1ae5089ba4a5a4ad8932824082954527ab884948f90224cb698b2f21dc418c928e4cc969a12de0dc204ada822542cd3d0e20a54949992d06e1f4d49471264f4a10b34dc2f8528b32a4b889ca8a2da494bc96f12656c9693d1464388d0a12a2504bb52c5442729991d2b651c64925524cf0a3a76474a287d2e24e4b104eca2a96528af2725dc27d590a51cc4ec588772e22fc39ab60a54b4ae9711065ac5f9772aeb982726b91533261cab8732955312d2b6618294294b32a69da6e33c13a9d87332561)
(k 8 27 0x4cc2e9412d65a43e9812e22aa8a93723e5b48e95911f061a529d97d1265b46697114a254a2824a52a520c31bc2b97724a25d3315227496861a3e5988aa6e4754902952528a474939692b2254a0aa65c4469020a9a825999e13b11aa48811923889d8cd24e5c4ba94523e1c4bc89d2da1e44cd552c4438294a12a649c8e89d814294966a99414949f14924a2929991f17e5546495b0c21c44391209f294c513b23a21e474c319e4dcaa8c524aa885284eca525a47c9397114135cb789e927514b312532443a9615d15d4a5252a216254487a96514b588785b12e59cb895517620d1f0e24b4679155844cd47))
(br 165
(k 5 18 0x35c408a30d72b45899208d2924f9371521028f8b29514ac3246528a8e88b1172e4878a117e254988b3)
(br 135
(k 5 21 0x598b95c46b88d1162845fa925ac8e89595256cc19670a92c52912651c66895)
(br 95
(k 4 12 0x2564b4ac8732be8b861a3a25a5c8a090e55449937)
(br 155
(k 6 25 0x2520fe62d3b12e26c3986292618aac8790d65543254910615250854a4e53ca28b91174cc9888b1664fc66895)
(k 8 33 0x1574ec4ec1469497d126b684ec81051a5624cad8194912a5291171863b84faa25dd2508147c57c8b9622763989dae62beac89fa9e648b912b5142c22a42ea59d6111261c62959204a384092a4f45689d9ae5bc25d452528b82c53b2ee564b92d628a8f94929e58d2d15f33c25ca084f825ca0a7a23e9c84ba7e618648de9d85b2be4685852d32660cb98a32be58c8302e52d12a16c4892928a28a1af1924a4e195b5852d172618ad176192284d728e2c29c835c9e9923782e450a5a0f2214329925ed730c90a130cb119a8b8504d79533024a45886f2728ba5649533262039945285414544fd270568569624f8959122a6628588d623e418589520b198b28c2b49f32444883504a286190e2e49885488d13a47cb59732922566492e22e678619162ccac8cd4742a2be9410e620c9895919a2cd55))))))))
(br 97
(br 130
(br 153
(k 7 22 0x141254245592d647c27e4aae220c29e4e42588323cbd96b1625e8a903d94110612cb327e5fc9d1413549682445dd252d6184428b12f52913f54431e5649c95124a2f65f9c9037936ce9b3152a99292d61a4358a143c11f58ca797d25a1668793b284928bd047d0f1255ec4997d2725992d10628a4d8d5254ada921414f46a8b1a928b849c589172a46a99204a91e3553b09127426d2908a94245d451064f8bb)
(br 139
(k 7 27 0x91163494a297113d03897d1a7274b0b0e66d1f0ee21c4f8be98a4941ad392a61cc479ae11527a0b6ac95b4ecb896362caf8830d718731cb78731aa55c419760a898a1cc58a766489c92547435c4b14324c23ec597e2764957b)
(br 161
(k 7 24 0x35c20c6b95d29a5151f2f656c35d3b0d74b45d9592aa2f42a6a4850a2a4a89319227c54d0f1495044a5390b08712725349689d21e629411622842f44ec6b31e1cc3b9262946489f0960b32846295b19e4d8bb49c1645e93b1762a6a0a3a1160c54fc588950ba4b4b298b2f624c4f9392cc87854a4e5053d)
(k 8 28 0x25459c1225e97d25aad83596b2fa3543c8933824b4c28d22544a51f15b45447d0f12723e4b4929152cc54d513146389484eab65448f96b21e554508c72ceb08544b324e4b49496b0ce24431d872b69e84f4951aa5f4a086712627c9c8b5a52a489c9555142cc389850c55544d8b118e5251d0a13224548f85f2c2648b697625229215f2949396d13243c9312a5449691523a2928f8b68a492aa289e8d65995b0564950d65248791d11a4e9452f424a2744b8a523a234bd192264a88a1136478a30929413065289f146594428690d62342851f09549c1f4990379424e83e9920a12948f93d1463283397a24a2cc509831c428494aa2292292605252b22f4511674b4294b994f19247c3297b2d25649c8bd2da5551523a6382a64e8a512a4543097a28cad98a0bd1425289310e0ca2b84991e25228959155544628912ecd7))))
(br 135
(k 7 28 0xb102722c469391aa1745d9724b4329550d63344389e82ba988b1564162354b95c4328f221c6688f23a9d8588d21724185e97e19e1623544e89b2e4a892d4cc2fcaa9ae0bb2f4c509b19a2fd0d1535049289d9420cd4f45f9412a21c52b00ce86952565292765d4528bb2a21e4638b128664895)
(br 139
(br 189
(k 3 6 0x5f95f28a2545c91d)
(br 92
(k 6 15 0x4ad4702358711c12a50906276cd84690e28c5245a4ad96527612d4512b4e4ac92e2560975653b27247c259492b62eccda8e12eaf88e97e4a52d)
(br 175
(k 6 16 0x23c28d632ce25c6683590d2fc4185fa3a958bb048a565843c98b1160d722cbf27a33450ca13140a14948691527a5844ba564a85faee2522ed5909f8b128e54cc9a525944a9492de5dc9292d56c56d45)
(k 8 31 0x2c29d8b65082b0a11ecc591d2f25b4258544266b085910a634a895b126a08a2ab24545b51d4ec948cd1592fcbc91f31417eada7a15b2b258c9c94928e35d3354c25c2a262a5a12d314c91292ca5f8629021414b5490d76452b13d1424185189d92a4f4669492b24a45e8b110628e5fa4a28e2563152d126334ac8b112d4f466cbf10654c8b0830c52849e9761424e42949e8b112e1ae64a5a4744f529096a7a468648e227658cb3953102a486295323e2d95912615b4b57d17e20d8704a4bf56c14a948b6292958a3a7a2c42fd591064ec4b91d50c193514bb9632b624c948b11aa3344ac7d28420cc909517e594a2a8617a2fc8f145276a9ad22fa1334b44896923e1629591530a1c4419792521ae51494883494a117e12c6689da7a12aa185f98a1164989dab25985f8a89294b50d))))
(k 8 32 0x12d0e22e4378a52a615f4fca493124e234589512ce1f426c6296728e5452d0b931c13a2d6c887d0ba594548549725141cd292fc2e4b115f1624686299a12e2c4a5102958a295554d1d2f623a5d89594209150d5b0146548972fe644be85513a474604a1314528911629485097127a4b4419652ea454529ae21aac8c70548bb961102474c52fe948c729e4b44ad3d14a20c588bb24eaf95103098a2563893d1422949f13f5cc4a54912b5542a24acc51025543e88318e524509aa6480bf4ac4f92d29e5849889a21c9f8bb142454c51064f4a495b504252324a0951474b0851aaa5d42a4a116222c988cd12947c6393d2922cc8aa762a213d146214529ae554b9818a8686514249cb999d14a51a561e46695911d2fcc91622f455d4516f2cc348b925a928ba88514a5642fcd51663345892b3224948aa6616267895))))
(br 142
(k 8 29 0xa0824a5289d98a32882a6e1414ed2d0e227c45c6392b0a7524c921e18e468ad1725d85f99a5642565049b9392fa3245c9765bc43829d3b22e5f49c92d14a2e4a188b10e1e4468bf089415632b2a58414b315a2e4ac8810f2334438e60b32f46490618a2cc5685e99249810e649510fa35cbb11a2b45f8b912e51828ca726e5d4ac90f1ae252515051062fc5c8ad117505470bb5c42fd3113b22e28c9c95928251c4690519221c498a715a588628b92e24c45892b1461ec9b14b54c2b4cf)
(br 93
(br 134
(k 3 3 0x21e4b456517)
(br 95
(k 4 13 0x2bca39aaa295913635c988a918e52caf8c9)
(br 103
(k 5 20 0x5c8b114627c948872865545ea5a2cc93a664948794f1050589724685695e53c63ace26c988c9)
(k 8 38 0x2045e9292c235517136494879271929983251721e52463811622e12622c2592d28a4a4519395041ed252cc3987d11224e5388d1943145110e528328a084a96647cbd10e11caf0b326c2549282098e2cca889b04d524d712914e4b49b85b11e26c548c524e308314bd2924542888921e47c9688faa22829e9290811f4990bd22e524449950d247ca287d3665f4a395925215e235510c26a826e4cc8f94a17c4388d11e49c4d92914e3292227c10227c5487f2b62645398a4cc5187310a354aa8a513652463992828879174ac129494294c726650c8f92d24e2a50514604e4b336656ca193341428250c8f95b26619d0511c6294a0ccb288d0931ec5788f0d628d172853b04ed3718e5ecb890f23e4a49394a588ad08b94922a53c939591522448d2e498841412931d052b2584589732b650c5197119212527a2f5292ce28cb994315a4dc938d5524a890f2943252b4ec8b8832622e55f))))
(k 8 28 0x4e17e25c4a4bd45cd98b12e222ea89391ae504939312aa63c514454a893d334569550a12a29290d23e272938335055ac354bf0d513ea0858a562965c9310a117e4ac498b92fa9482bc950bd2446a8cd1424a4588b915a5c53b1ae9984989f137294a78b92625a4a09272aa5ec4589b276a18628a28bd2e42e4b1047cd517e28ca58b1515332ee2b4499592aa4e43e8a49ae4144ed2512b434a793113649ca1a5a2561050bd4ec9e89b1052c45f92b4ccd99872dea994b0fe35c4594343c28a16ca5a0a2a626c9c85b14a938cd2c24945c931167098ae24d8a322e505291054b45b466a762b48699e13b02729cb78813555f)))))))))
(br 133
(br 134
(br 100
(br 112
(k 7 23 0x9f83497e514978a491215c418328ada8a1cc448832a6614a194228aab850a8e2525248f15b2b459d330645452b6574c1ac2274ba88b30a634a1856d455dc359570f24bd231361a3514ab9272aa9589499e28e1e4b38a31594bc15aab96531259c4d8772f2668a1ab617e5e9271451ec1dd2915b524a5a4a15b524d7)
(br 107
(k 7 18 0x62a721162da2444192b23e5846b14526a6682f44899a928ac83aae23c8c325c24e4b57312652c659612ce11641852d290488f6a48ad1e420c5d0890832ac5499a2b223e4bc958cd29eb992925c4d44ad3930252553186ad857c9112f2f41066695615f56cad08b8bd4e44197f1562b49391224ea4a2a1221368a97f1066149694b0975a4bf)
(br 102
(k 8 27 0x9292328e45c9792726a47caa8310a26641c89393f2e66146a8892aa514a10f62641553917a1368a9692da22a4fca39272da5ccb494511226c9c9554ac48849ca10559aab69292ea59420d230aa2464e4aca4a2b2a28a286d1425ccc29812aa49424e94a463081069f9222bc4d89318e22c319170aa2f4c28992d2164568918c29a8328a194f28e514a12aa564518b715e2244d82f8ea1643c8ad0c631c5e8994544fc68563055959644a288a92358c565990fa302448972444941f13f1862522be8a922c389c8865d42a8791444a424483326614b49595c4bf0afa56624bc91f2b2252564be94b19e1ec4498958436c9b2d2136aa8bd122ad824647cb38772b6ab95514245460caba7225ecc83911557c58d2b139194ad1862445e9691c42bc81)
(br 97
(k 8 31 0x4fc7708b5844988131422d4b0911b44e86b11a0c525c9b10619647862b0215f245150b6825d6d25e57c2aa7e25e8a98a306938978da0be32c3693a234919421f41f425a4949714f0de5783e91a0ee2a9422ac34857b021fc1f5231235c429226d3f1065c45187f49c1046aa2a306ac85584a42d22e23c418571321743487f0da4d48f8a31364b8aaa4e12ec9855ac62be0da4689298a8a89184e0c519c5108352c4549185d2b2142468623224543f96113628c139231564945524449ca488330a5a4c094509a27e2f85924a5c49193a0da2c6509452b22448a85490648c26cb709d4942843e92e458632fc4b427c9d0fa564db)
(br 62
(k 6 32 0x50ccb10c9785f25653cad86336c8b88f2a624c9988323e174a49272724a4b38a927e2dc4cc25c9b11620cbf09f95e3c85fa460de28a6592529e23c4d88912e56c910418bb2fc5b9aa17e48d4b)
(k 8 26 0x1dc913149185919e2244f86318e1223088128c27e4d96925a3c83c9562345e92b09f89b52426d5913548c2465644d8a10ee5b4a394524a524915845644d91226a5848f889161524b994524aa58aa92f30e9c854a5a152b497e22a33cad02a4912fc32c4f9231122745b9170822f4c515a3489695f2562acaa92319e32c730519595543495f2d248c4492b11e2f428cc52963885f9231746d8378a4aaa5844d822cbf12728c28c9386d57c5588328467d2d0938972fc3b9961364085f96119e56c2048f2e226c134cb2d24b456ab214f2fca397125a4bcab8ad48c11232cad10623c0ee4bd453149589b1c40e233c4988909a1d44e8bf09131432c4d92d2055915967c0da48b225a4790978b88ad5654f14f28c49c9fb06684c88a188f2564086f52758c6f52d01d32d2909b19653c45ca497e4ac94aea0caa5a114b492f514515490ca154aa85a54f494b684e8f658c32d590da22e678d536caf))))))
(br 145
(br 112
(k 8 26 0xcd1521b42a4850ea6589911a1f445895056525262254aa8752fa668929451322344186b2a2ba898afe4b4ad0cb15a518564ad1dc5154f11215912aab84f33222c5499e354106255590d628c225992e41251464b48b24e53cad196c182e4b09461532b4c692d27e49ca68912d2584af2f451d2b09524a4ad2f06f0761dc2f88306624c3289113215a60ccc92b0ca1dc411461466584f17a284bb1752b232d2915110e54cb093f13f25cc6856a5a5a450d7f29e24ea6810eafa4a988264651225345189293125450865ad22c2534bd175544494658ac9562845eb4624a97a8e196948494a98cb09ea38bda4e5d84a8973065c828d9f4acbf)
(br 148
(k 8 23 0x6449f82b4cd584408c30a89594d4b29152ba286a585c9561069982e4999226186198a18ab499125ab88488bf28419a19a568bf30a52c63a3e57c55d4f26662c4fac61062dcbb87714f2fcd29691424945fcc887113eb18c325ac682fd4f0d519e2f45b8ad1428f9332ec2f45b95d29a2ec285832ea1726a8c50ee31c2dcc34ac25c5c8bb25669c55c8d17e28c639332ee30ccb0c388b53c559971aa2ec999772d216ea895d2c631cad85d55f2fe65c5ba5632d310b71863544c8cf156644066a7e4c49995f2fc5eac253ccf9830ab52c4fda31aa55cc7afe2e24086693e17e5d87115956d27)
(br 152
(k 7 23 0x19753d4528e4ccae95112f5344bc9914d5f49a86a92f284ac843a9649c17551cca94d0836144ccd52babf96317125c638a394b28a54ca7a4e2569782c94532e10a5b9271476146384b1472ee6a8488d528ab197228eac85c94b2ea4bca29d918e9a8db86aa4e51c4a8bd2865dc9a89718e4bc9909a8b74adb50999562642e52718e21cbb0bd494bf09ab0e08718a514929352f43287518e5f89f14256c4b52b14b4bc2fe5ea4e334ac8cf2b4564cb)
(k 8 36 0x15730ea793302fa5e92539a0a4b19332ee274b92aa2343a89517617e57a9e2ac678c34d430ca118332ca692d0619961429a8b89352b42885184585f2c62ec569770c62142347712a284af98324a50c51db906b5546392d2fc678712e4c4850cb917a4089a92b335450b495530633c3b9c71462bd452b64c8668aaa9e6a8ba94331a27caa96f24a2b49693316e1654ac56a7e55cbeb2226a5dd4b041972104668950953545789f1432e22dc55818b15e2691a30c4b9155542e88528658cbb9470d2104668950bb28e6a84aae228ea88459355142347d2fc4f92223e11a5b8cf13e30c559020bb2044892719a4489a89aa3e51c710bf4945cc50d5156c1c43a86d18e18405f234910e2548410870f24085f8fa17230c548bf0c22aa4892a13f554b88c713e2bccd08d2eccb08d0ab2443c92d2c21b48a89f37250c33caf19a5688f81dca192209abf92d1125f932ac84f828879244c5))))
(br 95
(br 112
(k 8 24 0x14917228d2729e1769786714750c4fd912a21ec50d2915a27e3a86baa61462e52b12d28e4ad6d06aa5224ca392b4cc2c6a48931455449509395254ca18a3a5a2e45d8ad32c284428ad28a1551dccb292244a794d12a4b8979b60bd2c25cc9985712626c488db51d251470b914717d2b2c6524428a397612b51ccd12752c0e55925e1aa9484fd2d5d45689399601a8daa395f2da17c5184f14763ca98c897a15a5648904990a1dcbb0499aeb792925e928b18f609309b54d25252354518af1322669f87b29e4b85692b36d31)
(br 150
(k 8 27 0x514bd14205bc991475649b06e28659c9998b21c22c830a357cd515235c5689d05cace6f4075270b924a0e55f3420dc0f6a39bd24e5bc518c210428c3c8a90ea2749588b1322e97a1f42eaa38d710e1dc5e92718a51492951116284be95e0750da194990a325622c4d8c215617c2f4a924a348b893a12a354b90fa292509861ae3544b87d18626c3688b2b25b84c8a597a31ca18c316e2849595128a35a622b22840ea128b1ab2272bb95f2a6186a184d89628421c590c398a2844a8ce2bc5692b4c4658265595242849cb1212a3e81a4d515a524ac9552e4a2a7e2d22848d2ca142564a8a6a0a91422b5611722ecb89511ae948db)
(br 175
(br 146
(k 6 13 0x1d4d08a315a9891504ba521a522c614ab039126b4afa29215a948b945410a4892932261849aa228cbd16122a0ea6b8ad564508db)
(br 109
(k 4 10 0x25e09930d2b0af4c4a994b2aa52443945)
(k 8 21 0x2446295513251451813a62a52525310af4542649517211a28e8a9420b92b4468991ae254aa94928a4e45b44c97126232c2b4831721ec2628a94510e52c8b96125559098932a38459121861ec4a515284ab0a693f12e4546288d4a4aa8668c52d62849312a264c789ca8e998558ad27e534a29692e2684a3aca27222498aa22a258ca395522a49cb293913163d2b03d96b2445249311510c29e4993f2aa514a394925c334890b09452da49d390c428d6916d2925a42e9451042889493954425248a562fa6052f07922a07b5f495083184208ad0c28f2bf8890c5082a689497112e328938a229a5f54905d14549c8a9729897a2623345ac832664bc1bc950832568a8b392f5f4aa830c832924fc334b6a56a38254cd2928b8949261424c42ac670a11345653f1314ad2704fd270f22bc458f62344386314730c1e8458862624195913115e3689891215e4b849c958de51d152e4d5)))
(br 109
(k 1 1 0x145)
(br 170
(k 8 27 0x534644959670ac96e1fc49cab25e2546a8792962245ea9a50ca3933127264912a225c1ec6842ac234c3564b68950cd2c227e5c9aa488489122f44d55109c9aa2b2585351392f43915162420ca89328f818535494a280972e55926654c209472561d54d17a8a826a51d272a6489852ba164a29332562f44d5615c40b922a0ce6a89917a9396b2a2489451120aca3e49cae96d28e4cc9128a9f84995925c245255245c49a8d55a4272a68459aa2560de4acb594726aa697322a224a59612ce93857ae225c2e44aa9e2e24ad5124a514a1)
(k 8 21 0x28e58c5e84cada4cc2b4a8897334a287b0a69aa56430972142448a897629a6b8ac94526a15a2dd2949c30612eb68aca865d4b395113a5fc4a84b8fe4d54d14d224a482c25b51f564a797f159524b28a69634a45acad0c324e5e9470832da214509492ce5fcbb8ad2caa885094f4d44a52f4fc910d710630cb18bb1561844896149417d51cbd12958cac89497f29293859c9faa64e4cb96e4cc25cca98750c4a493979292978614a897ab983c94926624c4597535e4bca19732d2b882c69389517ab49322fe4cc22d632e610e17a4997b2721b499a4a2d69789b2b22ed4f0b717f264a396d6942f42752725e544116be8992444a53f09156426547272618495291294fca88545295d4a2895172c8817c7517651c5c96d24a50893893b5622cba95112765cc096f25e50cb9a9a27e13f58d490ea2242e493a5e20c4b93935531))))))
(br 150
(br 109
(k 5 21 0x4515e5549594b13e26c5193125e524b489d26a204af89518a2ec6187b)
(br 112
(k 7 19 0x1761726b85da6224c2e49f0f20f25789913a1ae2b404b2b6a394924e6b8bb252a592f1022bcbd12b262524b09461721721953126c2e456a7e0b5a929795933c2ec9f8d51265085c8a309e17440879081274508a916760ccb)
(k 8 34 0x2f52726216e4c45144a92b1360634c4c711a2a4be9352acb28af135095a625e8ad15e3884ba5217a5d83883289b4c4c3097262b080ad51cab3121449c96b0961fc498a92f4c887d14b27c4d9650974a4368989322ecac8c22ca1a415a98933312154328612648935c5182561dcdc92a989350825944d95908d1c426d291311542346d0956445148927e5c82f53133c26a6b86d352654b68bb0fa2bc6187b0ba0414d44387919e4e8b92626581cd2e42c8754d4cf11624c958564184b90e21b44394b4d4468652ac518a90fa2ec5b820d272f44489920418428cc312a6443798915e2dc4d9652c22049498a2a212b12e5ca62262cb8988e618a578870438e2204ab8a91324d84d8f2102939613542ce2ce98898a5624ec18c73545d89f07b264368cb15a27eb28caa6a2da448af92e1863e8af28a5085c8d71711ae4b9a919e50c56894a7e2252f)))
(br 98
(k 1 0 0x0)
(br 106
(k 5 16 0x17606f2be9482ba565c8cf0ce25c8a9170ee47c47cb718e136618af)
(br 112
(k 8 28 0x5645c8ac8b9514595491320a5972a28db1262ce6593a26c32d290989725446d8870ee5644992915226c658a21f41464495a15a3284ad453342b4750b92563345e8db2bc49ca486715e564a588b10e4a4bb03a92f0be32c988db5145c97d0f2ca835c5daca32c6d87932a1d4668da2ca32c9704b8ea2ed750b91514ac668ad0da6946594912e5d49512b0b9224bb94727e584498cb30654ca19331323344d8ad17628ea88975542eccf03287914215a6685cada2454718322495898a5e25628e5697a26212e4bcbd35c2f4beade1422e652cbe98530e22c4f99325d6712f1ec4bc4c4cd2bc3345496134a4bcbf9272c64ac999491ae52c2b4bd0f626c564b955c58ca384495a35c584cb15b2f495abe15732c5e89b25659c93b220771472b49725e19a4d9612be35c9992b24eaa841836d432b44bc9f1432ce5146d96129227c9486558c2b55333c14b51cba9911429892f2ed25)
(k 7 21 0x2e51f136ac89d18e584a493324a33494856a6223e2624497a0f64a4b083d92949c2ec8111a17a44844a5e106c189492722e9985c94d1b4514a6ae62b24a4990650bd2b44c97318e4b822ea69064a49292f12e8f84c925252234c335c4c4194b989b1272e44312723c48858db1272564551274944c5811271e4458972ea12e252b894555c2626b9870f250c9c88b4bc35d172a29a82349b284554a88992c2194b689397a2853f))))))))
(br 107
(br 149
(br 102
(k 8 25 0x14122a2be9888914128e4948a90f08132c628891552e4630ab172468a085597a2983d93e2865084e450d3123a4a4ab0fa2246295b2642e56b06588b4c43f8a913e2bc639290be0ad2d2a088150c2c877095284a895b0a184d54317a27c5487f505690b21dc569852b6475251123144694a09b1522ac2f84d2aa2fc3e8895a42d29487b23a5ccb8935454ad99224a5b826a17c8b25c878892c25349889518e0c9196154a10d60d9a629a92a1945b84a9312b42554d23a12a468a1963454ab12521e2645b8591921c4468892f46289c9312e47316124a5cca3955272544988bf2d615a26cb711532533)
(br 95
(k 8 26 0x16d5a4508b929a4c42622543a8ad23c525351532e425c8d092172b189b29a3187b07e15c5d8369451120991745c84c54151c51ca19914746324a4e458ca3a2a4a422c50d15324ab15322a5344488d24a1dc5c8de0b95a4568950ea234378770d61eca683b0ae26d6b13112d50c9c9292c61ec1ed6b24a1bce11311311bc9a9392521568a8989c253c6496b0ee25c2549b4ccad805125c3f8b09252b649ca2a8e5e88d2744d9170ee0aa97a4753124a6442f53911a244b289284b93aa084a89911a2446d0b95344c4572a41b44b94226a05d4c46d272494ab13518a494a296f2666acb1a522c61d51504e9422acc907522a23457d29192379860c51724c450845952618ab17a2243d96e059c5f22c3395f2acc7)
(br 138
(k 5 18 0x62a52604bc8ad11a4d44a4b195d2b653c9a97130a59cbca1e5cc1bc97a62262aa8e12665845c549)
(br 151
(k 8 26 0x10f17662c15b4d4ab0ee1e4a888129a5246288d0ab43c708b930662c14d504ab1c29c8a493131c2dc6d13525c7304b8af13e14a4d88b29a14a5c96b28e989552ca544574e128a62c62a862b64d4c91410a52ca53ca28b726ab48e117292839839a822846488d1762da5045695f18aa19494a42be5748795729e2f4a3a4a254a48136b7a1e6ac6ad4929e544a3a6228253cc097112943d8b11a2525c8628b92ae62ca394953409743cad89f2a29894f4d42ac648975141a12ad4128e5245c8bd2ca534c5957192b98b894d2824d49494515658cad9511ab3253914d1693149a87109d2544c4a6894ada62c9d95728e53c9c94214a9295b1b42dca38a6a6a56c50525554c3)
(k 8 26 0xc602ed412b6a386f4c4262545614d4294b9052a5ac88a08a514d51d492ac58c4cd4329e2243d95b25a644116286b38892ac2ad932e60892ad631361ec378a12945349a8c529e56c4daa62d22e4a995b12eb882ac6595329249ca7a6a3996b43c4d45e87b0f257c4d46f136644b58a527c1334b4af93b29e5b4ba89930a244a50970a52ce1754129a1565e89f1a52e40edad28a51c4cc2aca51965ad2d0b794a4d4a105059524e5298f2d22f4a897113ac88a08de988504ab0f21bd4930c2e49395b2044b44d452a92142a08b3a9a468a085d4ab2821329aa62262a49915540ab0a531c4d8cb29eb489f35a67ca386f14224e43cc3504295850da4ccc8a4a15618b58cad96d2d65c49da1e264a68b4abe1b44494960c9c8e1)))))
(br 146
(br 139
(br 86
(k 6 16 0x284a09612a62a45b89d2b6648649262545d8a194b0a14d46491d25a5043995b13e55824ca11221a4af93513e4b43887323a368bf0ab0ca2fc498289922ecbd)
(k 8 25 0x2dc329292b20bc628cd17229287824a821423b8a095e60c65882863aa21e4948bd10530c6493b24e2e4669450a110530c2c6a897632c771050652852d066a721863bb020a265d590c30a132416505504614828b70c63089c8a194249c5c8792be4b4bc9291263242889d0c2558a18a8a0a30c4989525a3243bb520a130c658c9326488ae95112264ca295f0655044152d18a26aad8b90829512040cb0dd0528a2d29d89f5045914b2be4b4c99671265a4d082ca82083204d0aa6508b1879272504c92ca2b6ac84ec208c332647d0525a544b29a11393246154b12257ca294164456529032d0510aa989ca76bb85c8194ab1063142a4b721ea9847d532ec3b8630ab24cad98321d612942acbf0c317e4bc9c87512a13e5e881352142c28505595842fca0a8e4ed15))
(br 99
(br 112
(k 1 0 0x0)
(br 97
(k 7 21 0x50a621f45c8a91921442ac791391054a46493509893b286b3a8212a408948fa144255591725284154b2b22ac1fc4f92a3243253513c2bac28ba1ac4b43b89b0975848715d0da5d49690f3165044f9674bc0f22725093b3322824a8ab294284c91055d4255590e22824b48792728651cba9590e22acbb15221e5c8af8ba12a5e86b09721c55d2f5245d515)
(k 8 30 0x17a24c26c2b45ea1e18cbb9612964b4828a297e0de2acc90bd24c2f4559522e49713e1922ac67c26d692522b4318820ca17543c2ca8205699a3099257418ac20bd19a30b2215a2897725e0cd0f22885e8b22e4d496112aa88184ab6042964d9491723143e877204254196a98c2324e69bb26a6acc892934259cc095d3525dcc288f2a2204318408fa30a2881dc9793b342644aead256c52cd78bb36664caf8932ba684a39592b6b09a90b662a0a528324ab13a314368931521748296317a2e45d89f1c4126136628b928221c4a96725e2b4a196914b1054e43092d2be2a66492909b5049382ead20a65684a849ac21743683695a214cd09b4bcab2945f87328450ca09592725ecb08baa928a822d532861fc4788708794a9c85f9761e422c312b617a35843cbd1cc59c69ca54b4294558f614a4d8528de2862b4cb08f1961643b89718a2ec978a917e4989a8930f257c9c8732525085594127d31)))
(br 94
(br 154
(k 8 28 0x1770ad1550dca9e2b44aa965f8a192e27c39a622aa504910ad2944e4810b795514f5f4489a10b2294a08950e698831e5f95d0e62ec174ab14a9892f342329392a213a3b82545c9514c4970ab2b440858d6929669cc193329e694b2957272545850a894f14c4b96f5dc66a1e2962c6254bf1ec504c297d24e53c489552ee16752d3154c5449894f34a24466a520b212e4cd5558456cc0823cd4859204a51860c23b94313e2742c2b494f50425d9519a12e1ec9108f1b4294510692fc38a0a20a1c4c9)
(br 164
(k 7 21 0x4788343c5330a51cad9511050ce384a898516e134770d60b48a682ac221e2085ca5a09141430d0f254414505692ac43ca7a5e12d13e2dc499162acc186b1764bcad05594a6a4a284b92223a408e13245a4a78771c42551509d1312e430c9107924c19c5d0851ec2e4611511344c48a95607b2449512912d274548ab2aa5a44a95b2c259424c7b192414710a9384bf)
(br 167
(k 6 23 0x4c55f33e49cb796d2ca60cba95b03ca62644aa898aeeae95114a27c54c9489341466ca89635a417e49b022a6b384f9860772a64988b1722750f10524e4c487a8217e8a8bb)
(k 8 21 0x13b11f296b087725e0eea195528e1562864bd055442ac3895a24e2523896128e5f84c4bf514514489922c28a82585d19251c529c20652944b9952ca2e4b494525a2b658c4e46128e49cbb89d8938654e50525a1c4aaac21451945115a15624c5692214a2543d8a8a9670858d6128651c56a8210e1e49482faa592d0ce328beb22654ce9564744b450ca55042b49f141334578a392d2dc2552712d1dd311771262722e84594515b274548998ba59c8f9274c412e47cb393a0a2474b29052ce5454712a4184ba521ec1ec8f9331c22669495120a5049395e0932965ecb29a11725857d5a423a4b8513242c207ea39770a65a4ad91f28659d3109a3245c8952ac11651d312dcbf0498910ee254870828b392a338491222dc4285315a314a50ab1c22e90f2ed53))))
(k 8 31 0x3a89d17614a5489f05a0fc31850c6192a2ec4d96515332c5085094128e2b4a98612964bc584569761745794a17e2884a8e227cab10f334131254ab1cc116b49724ec131274c319a948488a53240a12ac9d92a2b45042c851252274628af0fa53ca91925542a46b0f22fd4905f8c90e255c1565fa6a54a3a26221e528f60ab14b2e45792e14217230d0f29430c930da27c3c81f4a9324810770bf3252d0a51961564a4bf19270810c5d95b0a61644d87f12622c25cc30a21844e94a1b43d8732520972042989307b2ecca86111630cab0a56a4c08156618972549105092a4287117e32466a0a14a0ea21e9489b1264ccc1a6a4ec174ab25a3248287b0e65b915))))
(br 138
(k 8 32 0x5c84a8bb2e220d0f2f4a284795e564524528710ca2e4be95912f0ea51c5795b24e9a856b465582fcbd26a948ba95d15e2951d0a528470a6210f2accd02b46446297f0ee584bd112a0863a3a4a44ec650ab1e44d4cb0ab25c4d94f17204485d2acb08cb0bd2e54318f49cb896b0de5649494f2e68784a88328531056d412b4b68c50f215aa489b14253c733062629988d59c29215a6588b12620cb092911a2946194f18aa08a127c1412ad632662bc4d865186284b70498bf24e0f29794f2c25e9831861c24f9392b23345c8a111a50d5520a32440917)
(br 143
(br 139
(k 7 29 0x5e94a4a56102952d15e2744293b584b923a4d44744d4b9544b894d1392442fc7d0bf095292a594229a4b45298a1632ac1912862f448a9269cbd953584ce85913a529792e62fc0c29691219428a448e214a196a28c31f42a62c69aac21dcb49595342c22f52d1b42942c69d94b16e51d450ee2fcad94d3226044886d2e25656d1a94bc534c523a828628ab09d92f5245b97318a56c9695322435811252a923185098632cc914b0bd56cad)
(br 99
(k 7 16 0x15a2245e84d9472fca2887a3a12e14244a5a0c63d8a6a961568285c91a169284c90878a4a0a508658a131418c7d0a13244bcad0a48bea583cae61424a8b92942943196b2aa4d42f50f13b5d45099312a4bd3115919a21e9894d0fa224408c514217a285051723985090f0a153443d3105d52c2ac5ea0a3245642543c9362643b8531314bc3284aa6a2e44285d294c3)
(br 100
(k 5 16 0x5f817c8b1061ac6692f0204b09122749484b98a2dc8b0d61165f8448a515a31a925e84ba6a1f4334a1)
(k 8 27 0x4b854a62559452924a42a4b9083186508ad4d42628792d4744754b0618950da33456a624c84c5351dc1724b9020b92fc7b05087b2ac318990be2ed050b9082843d4932c9533a5d42c97925a4a44e8b90ca604255310954bc6688795a9a85318a52ca5096a9a58c8910f14d12d29456852a62a496e159186b094f0ee1843489115a4c44c8bb19a2e47302e453429956a98970b595554c6317f5d487a624ec4084c5454a425a5f8419315d5350baaa655c9393b25253cad86b296568a5b0625aa18558cd1cc1721c5350ee6449698330c4b48788928a5553912d13152d2f0a9a622049a97604b9065149d94322c3d87325e2ec408aaa72628a984892a4b4449454142522fc29a5a1cc3885b8972764d4948c512a5849d0891764085d8bf326878ad92215320aa889a92d5848e92908ea0a4084bae25585f961534274534ab12e53c9793512943d3114b29e55431425cb92fc29477095414c3524bd))))
(br 139
(k 1 0 0x0)
(br 99
(k 8 25 0xb184a8790a51690ca3c926938a5a5213c4bc8710f68cab08525e26c5e87906513614c2f9292b624e2754b2943b8b930c2944a8449264b8568b90d63143293517a25c2b4b1a5e318a5a8e05f4a536a6e4d097129a142caa1e314a289f26a9794128ea18156a185595a1cc3793b43c9a9550d632ca38b91868e8314a584c8529562f49549c4397512e2d610eb394b28aa18a1a8e4ec35a5a1420a11e45ea8e1c4ad94d18a2e4a29351591264a929276286afaa615607343c2ac9327254d631735d4a18890fe21c2852930e22ca88a093e4744b8b933424c26cad897a8614c379292ac24d1d0ab59c17abda6a09aaba2544e95643ca68b95ccbf1c298957)
(br 64
(k 3 4 0xa91424142a52f)
(br 152
(br 94
(k 8 23 0x2ba4cd2925a2249d94702098a4a4d192e2be296438750e2558a9b2a252ba85586197e978628a4b0ac68968569692a62dcb3a522c88e99a0b6a965d547346aa9610a59563344f8731724288ea6a254504b19672c25fcb59a32b654c419331864b42f613c4f9562b49992d52c254cd0ee2e24d4b18ad8559472725242595b20cb9aa6126db92f12f16e3b8db986042b7e2dc9495623d672fd27062842941296a49350b925caa825d296441b4891271ec49d5b2fc2e4cd16f5d44a858cbf12a2245289f12e978bb0e6a783b8ab2ce185052a4afa156156b791216e3985589a164328528bf23c2ac2ad1d2b40c317ea59670e662a5209d1861944b8615f4950c308b614a884aaea554474b72e44bcb185cae623ca7853cb949c9d92907a1554bc4787329e2fa938b4a524ec7116f25e2884aa8204c97e535bd50d3516712a5dc59d274b4065574ab3350f)
(k 7 20 0x185294a285683687b06d19a0c3254bf1d4568cb0ab295271272e42549717d22c1cd434d41525593e072274e104c8650652aca94a41325f9512ba1cc4787501c50f2a29a8932be5596d0f62245694114a1e494a3a21e26a5f8ee30a5d4aa8bf18a5152d09321e2845f85498626a43c4d8ab19a1e46292f1269492d2661ccb7))
(k 6 29 0x4a421cb9027d29294a393b25e1cc998771262ac4d93915e32c6487117e49c429555242957b1495c4ae894a822844a905)))))))))
(br 101
(br 109
(br 142
(k 7 22 0x26c28a5687f1864b93130a18a17cb18c30c6958a29475cc30c5688d1bc15715a9fa8a5cca3b1618a4185688f0af274c59312fc4aca98e645c15e8b8cf27e4cc9687f0a264823d2d26253c8b898aaa5a57d0519433064b8473265ec28c5b13f504ae95110a224568532c618c379570e645cc7)
(k 8 34 0x25ab194718e3850f0e114d4aca186917e5c4aaa622bea782c2878b3ac6959474d44b5532b20b48bca9a6143195328296a8e1dc638cd11260c98a8a29e9c89a8514c31352bd2d19a384499832a631caa9432665644494155c6788705155f2664b42a55325664965145504668514a518c504870a93842b4528891363348794f2aa1ec578385451866495909b5043846d1772be4e8af902a38a08e131c4b4504e14c42fa8794710e9a8568af33d250af18751c6696326214a63a7e26a0af26a1ac3e9592e2648850e61ec4889310e5acbe98b2ae68cc297719e57c5a54329aa29390a09865093f0a2a829984eae631c4fccd16143d17))
(br 146
(br 99
(br 112
(k 1 0 0x0)
(br 88
(k 7 21 0x1265f84e92b47443d292ae4eca084991d2ac48c878430e65dca28592d256c3f8811521dc3d89317266891a0a15a4aca194128a4eca5091ac249c2f8730a521ca2843ace2745cd7d15a19a2869aa6214a948b91412fca10cd0aa4ec959292ba61515)
(k 8 29 0x47c2868783512654c3a92b27265c329650be11c184b18a90f60a6a98631262144c49b0be2244ea821024c51f294274a30d62d2504870974742049887513a4ac4c51d48c21c8787319a2e84d97e1520bb49cba9932c64d487a821bc49d5915614aa48628a209b0fa1fc2c8c56043b8bf4741945587d27421e5285926a669234140ea2043e88910e214959450aea0a514a48828ce6144489b0b212c7311e528ad12e4544e93105595329245c4794a4ecaa89d12e50d3515213154cae8812d212c4b87d0ea51495a462ec518bf284112414a094a1dcb492d0962b28792b0ba524505450f60c42c8a382f99a408879262fc13a448bf26a1f51d176a88204cd1521ac5189ca0a2fc2c852a62272628bb23a1f52904d9562849891511e4f8b9)))
(br 139
(k 8 37 0x15b2929d85594614acb94310e0a28b119d2b3344ac9f10655c2859316719a37927504679591590b38b12944395917333d41584584930b4a82af86692219ebe8a096751c23e284a18b92ac891591dc12d2ad5b15e274b28772b425650a5261412e52953292515771761625f833d272de9a8678a50ee614489771628e82a2529461f42b45497e184c28a106f15e61c3c94725a5049a89117628c498a12c49d830aac95118625c41941112528910a528c9f0892042d25788523a244a088933cc90558ce14a648a08ab2c42aa2a0811622b45a5351222fc30cc956430d410a54742e4cd252878ba85295e21c518970d62a6b391f2860af5051d09395e25c5191d12650c7d04a9412049d17e272628ac9921615ccaf88717e5045194323a588528c956c4e4c0a9223a5642887912e4ecbb98519227cad8bf30c27650c5489d4e4a48c32845744a9612924d5510329022c44f87718a5643e88933505)
(br 149
(k 7 24 0x151324b099128256c579453063349693b09f2844183b98628c5f85192d21e2fc53d3514548c8e84eb0e55c970b483f23a4b431875306324c334e1dc3d93b30e2fc5705155b654b094951c19a5492317e2c4568a4a8e27658c30d45254ab1611922e4c09ad139644ad94949c27c9184092a33489051a5232515)
(br 154
(br 100
(k 3 3 0xad10529450465)
(br 84
(k 6 20 0x414204af0ab2445084a93a1569890f07b1224a44b97e1861312b62bd2717651ca798327624c3488f254294a089d414ba8cd19c4149f04cd272ac9d90514a588ad)
(k 8 24 0x1722fc5d4508b92ae10c43c3a9331ec48c9f3065589199a13a4b891a3a2ea2c85044f92e408589262d20752ac50a6248c254cd2b61942558330c50d2927614112e334ab0a21645d89396282848c9894f04a9425891d54c258a39460ba95e48d53194254bb95b292282aca4e167254ae9772a2564b793124656ca191f23ab485595a20a1d50f13a4a4254b92942042ce505272a24cc9d8528af41449d5716143c5192a4a45c8aba4627823c9520a2049192914301d5272ba5445185d2aa2c4954c49185109190f0e6b08c306a1acd495528626c812ac5c8c615e2b4478651760ab5048294330212aa8839a6223c4e94a105254a30a21412549190527650ca785b11e589291272ce274ba97267814a5792a334988c31622fc2c4b90c34a477)))
(k 7 18 0x192529050ada823384294225a2fc19d05384488339861421565fa620ee4749889117243ccf051a5a2fc9704094125a828b912210a1dc5c9273846d16124e4c49698a186ab8559572bc568ce8c91052ac5799127649ca29311725849d0ac9560c4c194f276184828218af0ee43c498bf3846189697227495)))))
(br 143
(br 99
(k 7 22 0x2545449897125a0ea938988ad5644485d13114d48c5352d2d21945094a27240866891a62948534a55b429498a9225a5250508d131254508aca862249c88727e28ca9a76558a498a131146262398670d243c668650d65142e97126a414409568e8b913f05f9729187d17609e988a115224e5192b12a23c2fc7b1232949d87321e131474ab12310e66891a0a588e1)
(br 84
(k 8 28 0x59c2527082852328cc98a530617ea187b1064b825c61a7e20428ca54b425ab389754c4b45703b43c2a670af61c215c618c60972fcac8518a559cc904e9351563249721e32e918a98ae2e43d86333c2ac389231024e49498328608cb109e26a21eb394516764466923306204468a6a724ec25cc913147443c91a52958489351c259c2bccd23a32458aae12d2c4668a50558f655c8e929122524408651492945c8c29c22245684b49533c631421362ac488a115e618a98bf28e9583344aac630c830a9aaaa28a31923144b45749c29a475490812ac918cf14a224614a78952ae708b124e8285588119250c234408c930cc08969422449d8cd20a2c517)
(br 98
(k 3 4 0x8292a8b91d)
(br 100
(k 3 5 0x1050f230c5d8b1)
(br 54
(k 7 28 0x294508752aa58c58d3127650c9184aa7233c328851312b21142e8510821a4918870b25d4428bb15a1754c45694a194a492d1721c430c8d05f887956144b493b0f2ac97d2a628495887a6248cba9620c31421c4951726045899a21e2c456887246604a799e9a84b5494147091d)
(k 8 24 0x5da8a2c49c9590c316248c2c53929e3349d8a4ab2292565170ab186524bf041a5a4b8a294f1762fc5892718626d0525424e4a89da0a4489a8b12b44b51d1494a470858c2ecb915948c82939254709272524749d94f12d224cf05889c9592ce51d6122e29aa492a3849491d4fc4d45593b2e25249c95d27e224be9772b233c938874c40952952d0ea274668912e22c49594d25225a8e89b29e2b45f9315b429412729eb3ac65645f9992de1862b8970ab3353515960c5244acc32b2468e120a2aea18aba4687819e2bc8120a9a8aca5a15c5f8ad2f22b22446692b1c43099114226aa484153554428457a622c4ba94511238555))))))
(br 99
(k 8 39 0x294039a1eba85f2a651c9693f22a26c9389d295310a22a44287f09523440929039a5626ca123a1742944085fc469952e2594d99832e6174a895526a9593922a51c730a3a56a99571464fc2992722e04e8e99a18c19a9599731649d2304ed2b10245c8aaea4a49391d14259d4908796523a49c409834ac9c95514226c89066a563886b12b26a2b44e8892924744d97e5589585091e5142098b0da2fc3f95505192917e9584a52b2625d84107f2b43b97233411a5ca3a2562043f0338ad2e65fcb3ac61ac4787f12a0dca291d3164ec1793e0d093e28d2b14c31850a860a08e628c8a87b23a95ada042a62959290a64e43a91728a4542f9271024b48e87b17e1ac4e8952acb12b221c49905)
(br 74
(k 8 32 0x1314fc093956989494d4628a49722245d416d4ec974b40e4c495f098a824d4a99895d4ab83caa223c4d563102262a483a95e2ea43d3b10f27ec189aa2e49cab2944c462453c585350a549c3289d22ea08571d4b68c510214a3d87d1522ec294b915e524a10ab2928a861a7212e06d13509b4eca529a5589893e2148ba821a44fd3922a194a88b9145314cd13116f28a6197e26a43cb68bf24e1069891528a644baaaa1472acba852a6219c5447717e9189385f898a5aa38b921e624a688114121e454509332762bcc18b925a9a9571274e48b95112722e2b4a38b92944d4378ee17e919620a14d44ed392c62a6b389ca4e149294aaa820e244849c9d93f0a1534ab112184cd14745458ca8a462a24e452a9e46a56091a7ebe98b28a5bc3c8570e62048795356467905)
(br 130
(k 1 0 0x0)
(br 102
(k 6 20 0x16124e409474aca887d2b20ae22e62a5247449c8ba6a06d2ad310e22e41392526193112e12727cb14aca391743c0672852b22e5f889043cb124612c5f86514a958b92b43982e47911a1bc4189717e30c77)
(br 193
(k 6 20 0x16218a2248a86185c94a1b4568c52be50a2e5542e4ab11743c918bf0a5097324af8810972742fd4f24643c4689f16219cb18ab2a52b2ee564ab887)
(k 8 29 0x2b425659cab1861728e8b3a624d4274348e211a4fdad08d6443843d86913a514a688523a4c48b8fa5645689f89b0972bc6195923a1c4c92a44997e2944081425c4baa5a4a48a9411929582e51756c2e477131554a789324651c13a5497e2aaae838a6a2141fc2747d11a2445d8731262fcad15528e45c5f88526a19d3f09994a26c3191d1222565c895a7e0ee5489da2e56c13127d3353c2ac7307122e61ace0a112b2b43e93e0ce54895a7e15a1c457a6a1cc12c811312e4aaa86564b116724e438c5049cc91721bd2b28e11c468810ab5645082b4628b9262b392e127155112284a93854919e13e4aca08c911a5145088119e13e5296245459c628b9186455170a948c2b812e62a5648c4d94f26a19445c479861628e8731472ac4ac7d10212327cb905594d29e959352525dc41a62ba85588d0a930c8a8ad12b4c44989d2fc2944092d21ca3)))))))))
(br 98
(br 143
(br 94
(k 8 23 0xad8a54a44094741491927276246a28919762244155508220a288828c249404192330eb18974152929a2c65c92b0c22b49692728e554a2ac212325d3908e9755c4828245492d25749c94d4a50f0c314f48c28cb70c20c748d450a2174939472fc14b17f4ac2fa46518952ce23c16b2bc8b09711e4897e2462fcc712317e8789d8955cc2e4488af05b95d0c65190f48ca98e60b72fd2f0b7987123554a592e21e418b3a5a2ce4385c57d51c2fd270974fcc309113a59c298770be1464388f12a09c2e9271232e425ca50a54bc245730e63d8a99769888e96117e2bc1850508f4ec48c412d25c4938510ca0af5c4710af2045d857a5e1a4c9)
(br 139
(k 7 17 0x2969285191d4b45c8829aa3344142ee529474b458c6d25e2c29292b30c28aa597715e474ac8cd0f6192238912f62964ba522b228428cc293b28a648cd29a9c89689695917256c2e9864743dae609f9865ec4394d1aa4b87b0912dc4748909715ead8a2942334bf10512956d81)
(k 8 22 0x9185fa8e174ab8b386725cc48792d2524354a52764a89799214a5b91d12f2469489190205f96e51c8ea466682fc9543c25e3892b049ca34fc928918f60bf30c971252945252f06f274c912917e9888792b534246b095524a4b430d492042bc5d8ce25425a4090e10e4fc5c82ea624943d8890c3294a98cd4741225c4c31494eca392d2aa5346692723a82828d3f28a51c2e8952aa4ec2bab089faaa10664a7254c8e8aca0a09128c5285351d4141c52d52448cbb09c92e48d3121e6a84b84089c9226484a4bf4c42aa5fa1e30a204978cd2a635425d3112a91891976252192a489d11e5289fa0a4c9521421741462944b9aa4a43991d0f62ed2d27643c30850a0a276a184d8d505b9368287b2044145099a19a14652a461465c88781953b23a829161c4c7)))
(br 146
(br 95
(k 7 24 0x17a0972f48f2d25788a90a11650864ab21862485e9521a4504890c326c2f45488949c6685dc4792e8e823c9114245d050bd22e564a49770a22849d0bd2ee65d230a38504912749492f08f5743d85d0d22ba618a3ace48c2748b2f4378491365653104593a21c8b8cd0c226c5096e14122e6187b1262ec4d8a12b22a49592a23a6d8c7)
(k 8 22 0x32e51c4297329e5744c56915b32487882824e6496728c20a529864b4bd10f36c8f05c90520c379762dc30c6d8b2a5a292292408790ea54c828490e6648951124d8a0841945524ae9610f62dc204c910526c4884c54f36cc986f27c174504db1722dc3a931051294a1028454ca1a8221e9487b2945c9452b216e54c8292e14a44811269c9cab652a6227c9b0de2f48e98e08f1863250f4544a52312309d14f25496852a4e1275a55f19a31c94a820de31c4da5e2c649d65161141334ad8bb0cd684378711222e4c98c90bd48d0f10f2c656c2952d075324638bb1121ec5b8a30a548ca110f10f49caba7219a25e5a54160430ca29b621e32515093ad23351d4ac43ca28cd08f1b64554124e564a58a5aee47454d050f64b517))
(k 8 31 0x9d296296568a92921762e8c322e69cb2a3a3244a97e5a4408992ae1b4529612864e42e2a18732ae69d2d2be3345092f1330325452952d27e47426c4b4318c3294648648ee13f5347522e1864c8a68d6244294cd25c1868e89b2fc4fca2a7219aaf8a299525a0b4318a795f5343488e8ea5a5311393552b12d13245cae96912d57c55d3909922e5f85152d1f44c53f12221c45ccd131354a1864a5e564aa94b56c2622952f1aa0a698e9886399a55c9c828a9e2c23a8504a554c4c4d54ac58d171413250f)))
(br 95
(br 138
(k 1 0 0x0)
(br 109
(k 7 27 0x8704496e0ba318551221a49d4745d89302829890e8e95a254508c913f07551c6495e0ad59d2d13257c4c418c8f3843852f0ad122234a796f43c09b4cd471223852b099a8a8b856847922254274991922dc830950368ea12e9a8912da2566495928212e4d5251171544a93a0a125c8e96e13245cb49251331528e965192328988be6188785dd0f30c61caf10e45ca289b10632443d4b1766a8878e104292512e5548b89321d1d1764acc7)
(br 99
(k 7 29 0xc8855a722344a8a10fa12c4b8565912726a84c4d524a1c4559462c46482396327e5344944d4743342ac649161eca48bb5ec49c5d0388c63349891227e10e4b8bb14628444a8604688b316474318ad1321fccd2ac6487712e27422ca32e22843e8d508b2c4348371761ed23036856c35b3e4fcad04384b2749295310a50d6322cc583691e1164a8890f62a41b851c8f0ae2544285d28c28d2714226cb91c28f893)
(br 143
(br 94
(br 112
(k 5 24 0x15613111a459672a22624295a1649384b11e43c3b85d0ea25c578a48f6244358bea524acb58c9)
(br 97
(k 7 16 0x28e08ea493f2ba051554b083a96241451d2514f4d428c6103a8f24892e0d51dc5c91d13a1fc4189890e2ac575471314ad2314749c51d170488b123a4b96d22e49c68c714a42aa488b127e1c42e52904b0ba15d53d3515e28e9f893a560b95ad2d4c42e44385c92e4ad231551346d)
(br 85
(k 8 27 0xb704483e4382bd312725444594512a5a4670ad45c4686120c3185baee06114d2441122344788b0da11906b190f0661c4b380f13f0d648c3f88b2a650c1390e5dcb90632c42623d8a609695511618c3f871246b197251841891922668958af0a19124388e88e4a41c8c907164443c4e54731e4fc95a4612a27e5b99a15e338578b945c23c298a93222743188d286368514b915a2465ccae9872ee15c9590f0da19c2e4ad4c57110c15c8b8a985727e50cc395d2724aca492f2ee474648af0b7244b395b14b45d630af21e475711171465682396222e388648ce16e078a20ad2e44d42dd310c65342445d0cd1444c5472725cc830b728c2b4c91392c527)
(k 8 25 0x34a8e52c9689d0462141b8214975dcb90ea12e9284f0b92622144c89d11e15c3d8c60c6b182b95e29a25c7707b04795ea38e2046b38514b919a8b804c9186b27229e958958fe59c969722968b85c8ee474b718b06935428a4e27233ea29351922bc1c47512d0ccc29510c8a9e2bc649355542aa52cb94748280d21b96e12ea3977132474578ad09e18c3ba4614f0ba554b9192415495c40ea3d89725412ea897107121c494438ad92e4a410e568a90c22549c9310a943c54d2b2e433a461721d82891e08f0ba4b91720c2985c94610e224298514af06d26243825c6d0fe258890aa5682391e12e3a90f0513244186708f59c630568970821b4a48a2246518992dc21c25cb91251725488d12a264cd0870a351cc396722e19c1d88916e20c9485324408628c4182a8ee03c488852e43396722e2dc438952748b))))
(br 84
(k 8 27 0x14f12312313aaa92d3425c5353022145094512926a3224e57129a0954d42eb6a5cc5183a9062aa9284ba46988979290c32c491a5610a5b85886524a3e83a99a24a4d5171591621f48d2922b415620c318bb146292618ad13a9a8610e226a9889490a2542dd251365c816e3298528a1f448d555c43a85653518692898a72262c089a9622b51d1310951b44a49711a2b4478568a22c420c7b26423a55912117244b885b897156a488d1322c4535791595a449c8941422c2144692d0fa2b69188b24e2eca11365643352523a2c44947b3244941ecbb94717626c5586713f25c6304b56c2244f32624454d831474ac4e5230955cce1)
(br 139
(k 6 13 0x2924944484487d22ca6827e50ac65646d0af18c3d820cc317622cb917d1aa414958991452bc9a92a172668b195a04495e2554516e1926186d0ab12a284b905c986565390a12b4515250649862ec2991d2c52d)
(k 8 24 0x3541d4970d52e45689c95669c5557b15954c5d8988751ec2626a94629a1d4318ab48c5dc12e488230ee23c2798618c5d9451360c63d8618a621e1ed270619271b4ba8974b4b10b1142828468aa959354618ad29e43d490a4a624e40f698971142544519235549900e2988da4e4c305125c4754513254c3d8890b72ac284c91c216e94852470a8e3183b95a17234e284c308e1c43b9612724a4708ad95e9184d8ce12351c5596712d11a61861a6a1361515549f96930d4f1352465b49f8693344d56313f52458d0f1354e451ce125426a619473165145d8c8aa62240dca31c2938aa8a8a8ea1a561722ac21c33927091275310a22dc4691d13225215c7d0559294acad0911ec2545c91215a2249389715e3542b89d10e3b8618e241425cc913149483))))
(k 8 25 0x67139514aa849d3f033a4e2bc4d967254a18ad1725485d8a61924ac56a5215c58c9490e27ead84c52b54c10e9f9310da25418d471472248b12d272a6858d3143c254970a08ab2a42b8d525254c4394f142172bb86d0ee5e43895b262918949550854c49596712e2244a44528e1d46a8ad0e25b48285757415b0912ac42952a48cd15a1d43b923162928930a98ab2b49983892649c2f8892ba59ca394925628e5182e8a30ce1d4488f609aa08951231532b45152910f49c2ad47054a1ea48b193311695a620ab11ea3851cab43c5787707749c9784bace15122c9797215619d3315d28c24c7b1632ee574b789715e1ac3d8a30ee4bd231491269492b494494a9891a8e59c2b969324bd)))))
(br 92
(k 8 27 0x4ccaa93104389699e5a4a6a1e6144a93b09f4c455d450cf52c5784f94628e2b84cccf5dd4929e08727c4b49893b0e611c2b8b143c97a522c69f81cc4c4879290e615cab2f45789b25e1ac5186f2b2568a4ae21a915ea49970961644d9730ab2b46793f47c28c5892f12a4c5230c294b58ca792f15951c68d3f0a318c58cad0a324a4a90f2665cc9184f8e693896858c7b4fc0b2a5aae9c825a5288927e5ac4a899ace9388b0ab51c55d2325226d2b16708b2ae4ac21c51a5a154a88af12b27c2344f29aa48b124611cbb)
(br 99
(k 8 46 0x5686490f19a2549d91525249c979362f4589671761ec61836ca115a12f1864d43c9293061fc2598724e4ec3394216ca987092f14caf88f0de1412b4c90be43c514970ad334a50cd5848a93f10f0a884fa825343f94a14a3e89d284294d50de4fc8e8e115215a6697517a9886d8ad21e2f44f85350c14a878e10734b45e92a08f21e2644f86f0be474db12a5d87b11655458a5611d07725c25cc32aa958a0a2e4ec9491524e57c35946234828ab1410a5284282594b196f2be45c9d9272b2a99494b49786dace2be6190f12f1cc5d8b117a15f1c214a8b9422545b8ad1624d45e9292764752b0f64145591549424a1524d4388812e2969412be5ccb498521e5848b94d1124549492f2621cc9d8bd16230c468ab50c6309b24c9191f)
(br 91
(k 5 19 0x494117294b88990ea508a2a5a1ec4289b13135430c9727e5852b19e5646691d)
(br 139
(k 5 19 0x95851466897145534514bb0a2ac6274648cd62c514ad3765b4a127e5ccbe96150458d0f14b474ac8cf)
(br 147
(k 6 29 0x2b4478bd2ce5ad2b2ee564b487b29a48c49866a7e0ca648418bd27c2f47312d2046d86d93a17a515290bd47c20c6d92513e47c4a8bd5246a9352a633c6189b)
(br 163
(k 8 33 0x2560ad19529466899a7e1523d88929aa297d12b54c57d61296554a19812ee384b19592720c93843688115257c4e93514530d250a08e1132534aa92d5152f23a6d8649561b64148a91d5245251f097a565d85496223e6a8224a089f49427d612f42da36caf9752aa959252ce654d69712b25344794912b2f45152d22a4742f44396215a4f8958a135436c9713a30c2f50f12b48c9a8af4c40ab17554c4695a26ca595b1262fa6d892aba23e9f88f13e5a49c9c2564a6949102274969350a530c549052c2354579151762c495)
(br 93
(k 7 30 0x12d061aae2b498812d5154d11e958af2aa584988ad0ea104bb9292962a477246454a112b494ac85694647c828509621b643859d5325610e5294f0ca52c2b92f15e23cbd0504ab95213c4c88519224446a921c4518b11422b42394d26c28495)
(br 74
(k 7 34 0x24a54c6795727253ce12b22649f89b13e43c9587911a568a115209197a55a3e23ca488113a1572922354527e47c55d2b13a23c5595e4549690526a2565bcc309724a23ca490f2b24ec6686719e54c558a09550de26c4e88f2924d49892d2b48f90522ab396109f97a588d5)
(k 8 31 0x94832432545152142979670a950c4ea4a4b44b51d36c0ee5493f13e4754911d28a9a85157d30c3245bc9691d2a656c4fc26650cc92be584af21e4c4a692e262b386494611d324a90b3a8a57c43c5354125cc30ce6d9294ac2d21c252847aee0ea618a91414fc31861a9a25a8e8668c343cdb0db19c57049864a96192a192d29a4fcdb23a4549186d94628a61855d2f4ac13f26cdb19c525772524583352b47c2a49288915e25cab03252b152509aa25e11e25ca32f412e5e9620829525fcb68890be1c42984721e20c9b0e614b27e14c9c89f1350e64fc8f2b48792f36c918a31562928f84f96230c5e99e025cab26647ca786528a2249f97a23ca58630ee1bc418a52b227e22ca32ce27c678419b6274ad2923544d93512530c87))))))))))))))
(br 135
(br 109
(br 112
(k 7 27 0x97855cbf284439251414c44785092e0734bc25cab29e4ac4d9372b44e89f15b2942b2528790fe22c2f89797e18c2b49729e03994a648970c6274a7b0a4c5351370f2204458890ad2accf173092ac621caa86312ea093930e6685853521a658959354ec1329a95b2da5a49882b4bf5049d93719e96821cab09a9566590619e1ac388772661e42ad2d0f620ca789b1022343e8911122645088697e5a44dd3108f4ec4a94d13a33493)
(br 157
(br 101
(k 6 19 0xa0a5661c195351355f43e94f0bb94a9694727a2845695522a1260c65995614a25a4b92b4c41522b5af1562848d11730e4cccd04ba624e4ae94915a61cac8ab22e5cd8b)
(br 89
(k 8 30 0x2da4ac9b27216c2587313e5544b4cf3025649a8bb12b35422e1aab692e6044cca505a618678aa18a26c4989716133d5b0a494a3e8529224c42c66a9592e65544d8ad27a4e49993112b61cb099a073186554b18933542742392e5bc969311765085d8359863343382e2c23783c9512b6274999352ee5581c81ccc30c31fc4d8204ab0f216e3987512e2c62199a2ae988618de2ed2b09d0f29981e52b2924c4aaa2abf8958959aa2b49e89b2b633c5d8be0ce25c55cc313e2948f0678a08be534498f20f29682acb70fa24c2fb0e0c51e42faa21151e41b92d19a2a4a589313c314334a49152f6574a9a82554ac8752624f49693519c27c8f0991bc2823c93a19a4b84d4a5354354a10a52ed37)
(k 7 21 0x529352622a4bf8891371572ec284b712e17d2b25e0ce19231426227cc5504a694726a14a5485acc54b5371120e61922eeb993128e254ad26a2a49712d21c12eb295526a4ad4f0a998a18a97862a561aca395911a4d4b70a52564bcc30b714262cab1351315cccf26c2ac30c8f45c17729e628ab2c25ccd395919a4d46197f26d33)))
(br 102
(k 8 28 0x29454c9b88ba4a2da54d3d13d2aa25c3c93326e224d0989102584ae94b2b26a897a1a5989298a2fa9c80fe60c4ba5620c4d8cf62c2ba9596922a4e56f2fa2d2cc95712b5acbb85bd6726e9982dc354b296d2aa494c597d2cc9e94d13d33c43ac620d5b12b1a42b64aab2584a9a820aa6488d02a87933c559332da12a1e4b312b61c24c5b8d26543193908f0b70792ac6394a4e443a2e1d4ad09b0ab2cc3557318a12e4990d0a094a9b8c34c4434a988927a2346a94d2725b4aa8b19424c4619332ce23d470b7a56494869393166594f)
(br 153
(k 7 31 0x14a2443785c47912a5fc3493a195631522144694711214a2622949130254cb694211e6284692617e648bb13e25c2854f013a354c32fca58851765844796627ca38b71022346485311253d5915a2c626ab396d12e5641a54f13e2b4298812826585092f2a6234648ad28e32ca78fa1dc4bca782cd35434a997f2821cc4087726c1429a90e2acad937)
(br 67
(k 3 4 0x50a6a56430d31)
(br 150
(k 5 15 0x14a2a6c292f18a2b4659a928251c4098b26e1f4b695b)
(k 8 29 0xcc89317e2ac5696b2965045dc528528bf12a5544b936354b335627a31c3c9492aa5f44d89929a619510618358430fe2cce39a7156434a11976cc30dab0c350431d9f1412ed2b1265dd3517322c4d4a0a2a2d21ec434244619aa2b4678ab0aba625549b0bf25630c318570f61ac6798e2824089591a18eb2898a2a9786a906076478a6a9212b53430c3f9670a165ccd9ab126988a6b0e0b34ad172aa2564688baee2c2ab8ad22a33d3558c1412cc5f8ad14224c3b95527a55c6795b2cab18c7156928b494b12f53553045a2e6482622e65689d2642cca54bcab96715b354354a5983282265530755fc4088311e45c468c9564534bb89297e0bf4ac4c977126988ad53c095a625f4469632c2618ab18e5dc678958ee5648ba6a204ad99615926a17b56cb79592ce1ccaa95153412a5999e5a42fcab1635052f22a20d3714d0b19354dc6a8c30c31064943997e59d3130654c8b88f29e32d47)))))))
(br 101
(br 99
(k 7 29 0x276508a09664942b8530c66b8830f64749386babe53c5cd470ab47c13d544a522e918918e212529e669620ca1ec73058a4a5544d86f1293344ed491ae3ea0a246b8859ace0932461acaf87917220c5593d15a2248aa4a2c49f262434a192b)
(br 112
(k 7 22 0x92819e156a092a35c2ac9324e5687b2e62624cc4b97e53cb0a6a4a42c6549161169d81752b57d3064c49395929624c208cd0f22fcb09294d58f0cf2043b83244c49317250c4184aa661ed350a625c4a53b14a5344487927c1e52d033cad2549887916533452c650ee1352caa397e4b50d)
(br 130
(k 8 29 0x4ec5541ae26635d252548aade9a88e8494a54d4468c91945658b14901ecb35253b28e24c679152b649cb394b5843b84e8a122c0b0a4a1849530c8f141166594a38691762fc8e8cd1922c49295b2669b8b08c327c204508fa0a0a7a5ccd7143177614cc9572be5c4a69472e6564a4ada4b44dd1d14149cb58a08a14ec4957d030a865cc678c315952c3b89f24eb08939622fc99a2e2925bc3e892a9e4dc494cd0a14ec1564eab222cbe9520274972546488d2963351f0c3284ad91527245c8e89f1c42acb094f0254ab11a25c459830fa2ec3b97319a27c678a923a8ba6e49c998284b347c5f8c9224183294bb9ae26e8e89b050a926192726647cc50d99662ac35c16259aee60cc32be26aa387707d33cb589e93e1429996922a56d290c315753c61d3b2c61dc448c524e47523)
(br 103
(k 7 30 0x12505894a5ecb794d0de2864689aabe324968919272fe534bdaae27ab3861a82ac82e53558c435291355ac4355b1174cc50caca92055d3548c3395b0e65ec5396711249c99ab28f97713d5b450d3705d53548cbe95525a504a19670d2988599234ec4d856827c4da6a544948a926692a3a05f26a0ab2c4b324e30c4d8a9061a2e4aa4a4f54b12726245c5987b2ee4dca49671364cc9d9650852c4a589a98650479)
(br 152
(k 6 28 0x8b1350cd12aba847d2b13a4b4a88b329422d592e650c48d2513614b4d4bf1350f2254509250e618cbd88f2c4a08dfa764f5570ce1ac4993321a0ea9396728e0baa48d7)
(br 100
(k 7 16 0x5f84f4c329629c15cbf1369588fab21dc4a5270934dc48c51c9397e2b28a897292204b69394344546b038a6a8e84f48b1264d4558949526b8868891232844a4c50c54ac294ad12b17e458bb0504a54f4388ad18a434a910215224650d591ac5bc938ad2c42862ed3d4ec2ac5689d8ab2953713747517)
(k 8 27 0x2460bf2349e92925a116554278b30912a44a95708d1c44089f1732fe55c5348ca489b564528d1a9e1612961ac4795517e434a189b23e53cb3ab209753c5f97d2aa1d453d1f2f660c669692ce51ca1a6a49d250548950fe1bc5089b494a796226a2ae9492758c25255c5591521a554c3917094a9e9a8a799a919433064f4b393924e5252b04f4a52965852b1165f4a895925a4356d123256554565432d6234b194f14f2ae63cc097730e4f4939174d459d7d1274a54104ea2e4f49c9591294aca092d2a258ca791f4cc2e4669230e24d462a3a0b127a2d2a09492aa5343f91f4ac8e89ea8653cc597d25251ca59592ee55d3b1752722d22522cc478a9122a5a4a126a197324e1655b4bb902332a696708f4cc8686b1254544f4528932345bd3b23a2824355912e47cd7)))))))
(br 107
(br 112
(k 7 19 0x15929a2244a84a84ba6a13354c871362525f85f9754c4449562a65644b89b2ea53c18c9397e3d81e5594ec21c868952564954b04497e12a10a5f8b905da9a9a86b32e5dc928ad2ac25445a620892565e94e17e3b899843aa64b85f9311764d826c731ec2244d8de0891723d89b17e2a4a18bb5cd2f)
(br 97
(br 134
(k 5 18 0x4ac1443289d02552b2e48d25a102b485997a325172aa53c0812aca5a2ea48958c226638895a2a25cac931)
(br 130
(k 6 28 0x14a4945249295652c2b8928ca534d09812e262c3997d13b5845452f0b349c5252d23a4e4545170c2a2e478614a131c2dd77059942948aca2a14209d5654324a9a85296f50447cc5)
(k 8 32 0xb89512d25042863294f18a2a49a929099ad65fa6207925e19438a5224a3d894a6a5dc8a9590ba50cc9097a622a4a1953306284b09352b24ad3b0928c523e8e88d22a3588e9310bf0c23144094d08214cb91362844c4b4a4a2864cd2f11f58447c7b22a438b491f30a5dd3d12a26a14a9e8bf05d96f254c19912da2f4968b7a824ccb29290fe14b2947912f454bc85c815cb49332cab69424d42952714d6144e8a4a2a9e8478811442e46b0a117513b1753525260cd995126652cb18810a91ac4ed2f0f263c8d1a30955044ecb917a5948a8ca17614a2e92d25223c3584792a3e8294810fe1724583b0e65b89a89aa2a5f8b48e214a151295412520c712a63c4e8ab30249ca52c22e43988f16eb18b1a6a086978509762823591517e9283e80ae45a7a508713252b03c82e48b152508b725e958958a614a328bf10e24c999930be6285cab25dd17)))
(br 152
(k 4 9 0xac8bf2d652c45aba31c9a92f)
(br 77
(k 4 15 0x6f58c59a525dc5497323a21c4a8832862dc49933)
(br 146
(k 7 30 0xf6a984a44f54108114a2e4c097a02f292ada5e17e9a85c8862da4a852895142668308d6598598c631c478529928b8a990d1563145c8730d62548a8c711e3245fa4e25c16e529764cd2b08b8c926e5bcc19532acbe8972b6a194f10621cac9771261512cd1d)
(br 142
(k 3 5 0x2ac99a3e266a08c9)
(k 8 39 0x16e1bcac8434b725a2fcacab62944a8b930654c5093d27617e17e5844bcb92dc5850d25a2142951505c94a9e85699a25421aa99150b91492cc5b92d2725c4b094115a2845f93d00e16c2c6ad99223c298a48cd2964f447ade8b89e90a16e358a9a4e29c2c22daa5a2e4f45c844ac6234a9a6613927a598434ec54c4696b254ab4ac1630bf2e44a92f2825849e85ea4e958c945ca99772b225d350668559321565286b0b32a41d8c911a8b85f14e22c3887b18e2f46289518c1562290621c2f42245f87d0ee2b4b993b27a4d43588114a5842d88a4995529e1151973252b50c8282b52947c12b25a8b9692e2ba8a126a4e44ad5108661c459612aa50cac92729e4f48f84a8c5015d1709e4bc2f94a4542f489117156318bba6a2642f46f23e17ab984594e2a66387b095137284b3414358872669d813754c3da5e278614a087714215414aa656c5d0811ac54cbd10e4541d8a712620cb991f2dcbb)))))))
(br 134
(br 112
(k 8 24 0x12554435aee604b198324e15695854d4b1532fd290ad5845d8a393325655ca79932e653421d4b2869885585f85fa6214e5dc8751d7509528e1565f89717954d590ad0bd29d5f0929292e43593726253426a94ab26782ad3515a494c90ab1734c4cd04b95a26667ab62242b443810c3c99e4b4b797715a4c42593618c28633c8b37664c50d2d25613e49d732ec1531cc8b25c668bd13114d524bf0971bc26a116a49ab14e68d47197594938a197e4acab89d1494b4bc9560571cc18ccf2b62ac5394b1ec2fd293061565b43b8cd0cf324224bf15a0cec085697649cada669784b454c972fc648cd0cd33c4e89392a22493)
(br 77
(k 4 13 0x2864543d93930d2f2562dc4a4b312252ca8931)
(br 97
(br 103
(k 5 22 0x12d4f45c8a912649cc709545cb311a2f44087b0b347c50d673361065d88719a4a4b592f)
(br 145
(br 95
(k 7 18 0x1ec4b8a913a5fcbb8cd2864b4a782dc4c4b91661ad8b2c232e554b0953296bd8a3a4a16e5cca985b92250d7f12528e5091624a62ca797f58c1fc5ecbf98b22c6692d2668b8a585c93a93849d7b23e1ab50cb198f2668b8a1a8e558a9818450a9e52c9794332e2442f4970ca58c8b12720c644979311ec49c4f31eb58a88d522e16edb92f12a58d2b)
(k 8 26 0xb189586b2a65fcac8ab0fe4ccb30953144acb72ee51c255270b794718e98896b16262c09651021aa2655950c4684b97a3241bc508c911a5ac17c474a450c1acb313c2ec4b88b0b94ac468670be5dc24cc728e3254f0b092e324508992564a4454b72c61426384f18a8f853d512e60f6468b49321252e4968bb1322dd2b0b31225e92712517216e4b8ab28651c49cbd4c42f45c8d53141714d4a38bd4c43491f2ca1f4928ca3245d0b195324e18ea194b26620455966978468564410a68f8652c24bc870339064944b8910e24cc629472aa10cac893a862642cc952d647ccd))
(k 8 26 0xe3ab252c97947142334339772da49cb187112b5440a12fcba8aca6a4bc9e9561669c8b195952c5d92b05a5354ac96aa213d50ca8aa60a4ac620cbb9532f662cbf2564bca58bb4cc4aca496128eb3805cac69aa9a584c88bf22a54cb693d16e958f62b24e4cd1591664ba2e0a88974ac5998f4d45456f2ee53c5456b2fa1fc5d8932b251c4ac58cb34541ad2712710c969334c4524a88b68bb4c4b094f3143344c4a797e59c3882dd2b4bc5448722e2749692709a8cd17e585172ce5f4a398b26221ca485fafe2d6a789325ab1857d314f4aca5213303b5249288b2fcac9430bf1634544b93d272334aca2e20438992163354a895926651d1f)))
(br 100
(k 6 27 0x25619a9189992b494b887b0cd23e4b49295f28e2344f87b25e59c9b891a5633ca700da669565f926156a195b12b5b43347112b4e44087d29222ca78c5)
(br 152
(k 8 32 0x66abe5444c8bf1229580e69e9a112f2ccb09b12965acd29792669595126e56c4bc6f2ac2e5910b365462ca796b2a22ec9996e33cd52ee13d1665c98b2ee274668bd2a249ca493729e1564bd4b05c93318a2fc56865116274938bd132244b32dd290f24b44997d2b251c2f428416e10c852ee51cac8a892e2564a97212e155732fa106968538adae693894ac212a5d8338ca1d42ac5991207a348599510ca1d43488928e50ca69591f41725b84f0ca31c2b820ccd1ec3492753c1bc2394f13e29c3d8b722c1ac4f8970b222c4a8ee0ce4985a4950d20f42892d16e172508891261f44b97e264194be8a71422a43187713e25c2fcb719a4885989725a2844992717e629aa91887)
(k 8 29 0x6a8244bf05eca70e62342794724431953355592c231c5b97125628417e4f5232864cc45d39292938204b933c50cb89492724cd2f11f5dc27266ada1710669754cc8156ca18c0a9627c33cab2c22843e94f027aac972184938bf2669194b0a20b191f17e5352307b53c4989f2843893719d544969594a43354315925a4dc939172044a57125e4e4d51231d4246a797504dc73cab2844b8890ea2f44a86324e45c9796d16e1c4d52e2604cd4ac20462cbd2c25dc359630cd4ac91135264b30354a389f14e5c46787123e1a4a7ab21664086b48c509392925b48b14321c4bc2a222c2983d0a25c9731065a4498a925a2ccb882452353cb693935449c9c9491264bc8b8ab4cc628ad2c22843a89916e2f4bb))))))
(br 98
(br 152
(k 6 24 0x4a4c3020c5f8ab92a95894a7a50c9997b0d649cc348c2fcbb10e1aa638619263344756728e19aa489f28223a9789b)
(br 146
(k 8 37 0x14b19a53cc096d053d532be1ac4394712b45d230a9a8251d7b2ce47c4795d17222e22e55c58dad332414ba95f504c197b11e5f4ae82dd634f49c94723e6449796723a949a10312409992f62f4b998312a9595727a4156310e17ca391f12e5fc1892ea4b4b098d48d2b53cd088f15350cb3aa2604b694930c9988b84148e92b52d4125a4a593054cbd544ba92d2da59ca49171864acbb095a822849c8c91769385d854d4b2f62ed2324e5249b86b0bd324639175dc17661939292334939331494ad150cd20a4cca88c956c4cc958295052665dcb322a31c9b)
(k 7 23 0x94896a8649c24e59a766195b15a29c2f4a987726e2e49393d2ec186a492a17130ca90618abaa6a89aa2761054ec5c95b525810619526480b63f9231921a4ad8bb10e9d96e16d5749e861a92998829421334743496b28e2844a8872524d8949495844eca5a7217ab380b94a4bf95530d230b912a3553d22a4e4a496719a49c4da5613b4145085b9664acc7)))
(br 139
(k 1 0 0x0)
(br 99
(k 6 39 0x2464a49c93d2922b4928c90f66695661c9689d2a253c458bb1362c43e91d2fc11d48ca194f1764f4b394911e49c4a8d51368f90e2cca090514a2e4bb95f0de27c5b8cf25e24c9d8c3)
(br 86
(k 8 36 0x2b86b16223c318a712a16206554cb90de4ccad848aba264468690690de318710711443f85e8da12e2e49f15d13c10c6b2ac4d84f86504fa86558368c61dccf0ae9332ac1cc972fc26a33c9f2ba26c5388b312294ad8679565944694120c1bc5f89f17a09c2f4632a401d92e5f86712a5e8772be20c4f89b14e49c9d89d15233c931532aa5f44789ba62144508bf12e584cd0558a54d43689d19a2fcc9022d312c229c5ca6a49c358bf1354b4bb05fa4a4dc8f8b91534bc890989250fe29c9525a274458771520a74c49f192959c24745b82f45c9392acc58990ae2dc9e97d0d65844e92929e33495a4615659949)
(br 143
(br 103
(k 5 22 0x5c8a70d621c3885125a234408430f21f4329612963345d86319222441929)
(br 93
(k 4 9 0x2466a8558bd3848e9051662dc6193b)
(br 83
(k 6 22 0xc622c2e4439272ce50c9994914a172384b393d28e9a8811162569d9561c26482e4bf20c2f4b71a34743b8649522cc8289b)
(k 8 27 0x4a86a85892a65cac95326a2aad18b312b2dd23153494b69862ba54d1d0c317a62cad8cd23a8288e93626620ab59272625849494b2564dd4904e95264891a8e08b4d4e12fc04395929651d2330cbf048d352da4c431645a3a13cad97b2ce4e49597e5e8619aa29a2a4b702464f53530cbf2b6475292922244d86f14a1dc408b32e49d8448ac830d23296335252662dc4489b2b65b49b88e9662a630d270c323ab3893a7a2524d5310a1b7a1c4d39392962cc338b728e22549026d535249288915356ce12fc13148cbf2925b46488114a26cc198f0de49c5b8b31129593b03852b15220d3529650c3549487f11619ca3a462248e89189191652c67d431294ac4acc32661c2b39271231c24a86191e2d630d9714a2464485f2f44cc21d2328658430ca919a4f4528918e1254358730be139371334ec21c4a902039a4621c9488b2665b49294924e5e96e2ccb90b925cab))))
(br 94
(k 7 21 0x891314ac28644a5e14a27c4955908352c588a1a5e5383ca9e1dc29d7309d99a49c4ad352964a49296708927c25a4ac9aae6978978ee53c2986690603994eb992e3d85592b54c2ce9a94d13e1dca79332824bc8708712a2249308907b29c0969892f12d25e9a898953494234538910e69495607b26a0e49894328e9784b1124b89289392d4c4932fc2acbb)
(k 8 29 0x25a54427c22ca38650d64bc4a82548b2a227c4e9361e4530938a65d9721dc26c8911e0954d4a107917653850a8209a8f62997e24a5882784d84293e6788f13229c508bb10e4b433c9d09b1946a8a997e3984bcbf09b33c43054895282928409123544786a97e31814c9f15257c2e8410ca1e49388914e2eca090619e49809f26c5481949513eb19831162c4b92c22753525a35493859c9a8431aa1cc9b9751624bcb94a4388a728213525e989672a656c9688b11a5f8890a52ecab05f53525e54c4b95b1125f99a0978a65c92d14e53c448cd0c69d85289f07d33c388893244d45ad6326e4e4b98832660f6a98771022749692915225e529250354b94d49487725a4c45384a4b90bb4bca50a55049f12f12a4489492f2869d84492517e6484cc953352b)))))))))))
(br 139
(br 109
(br 100
(br 101
(k 8 29 0x2945442825293a2a4378ae8ea2044684090e06e2f84e90a2cea685511233c8a88b1774fc6145692b1561cc295410a521c8a8cf4d435a8a13350495852a965a49fade12e0c311c2aca12862a46294a1bca598926a9d892852a6652c6299b3122047d13b1af4cc275592925ac55892a8615c468505454ac4ad1515b22a27695895b0661cbe8755bc57c2be99a8a33c51a6a57815ea39412d621c359772ae315452f64d422c55a964cc9f89314129aa1a3a0ab0a52a42c22c85295250cc31022ba30caf494b796b62c1254ec2ad1d5042854b0b09864084e8fa27695852abeb98b485795f1161ac62986144c48ab19e1b50d)
(br 95
(k 6 21 0x1aa07322411a3989911608c138972b5452bc2643311d17c23c531372d25ac4c88518a4345097f24c54844ae61334dc6d10652c2b2998acab634ea292517717c2351523a52c25ca930c4753f)
(k 8 31 0x1122841cc9711a1fc6383f8af036a6e22c3e87913a0631a4c891d2bc0dabb86f4342bc9714323445418ccf1374344b9930cc23a9ba660da4d40d90d52c3352b2b419c1b8bb8a510a1654510e1bc8e8471aa25c7311d0a652c9b98e03c8620e60ea66a6e2744dc9a9492bcad10216486946034a861cc9595a4cc6aabe1421f4579524785145f4c492526a0e4318e69b96d15b22c2d881050a6e50c288d50664786d12b474378b1ae60a10a54cd371413121bd2b1375cc6a899a3a17c219461423e8b493753447425e5791d4cc970fe15e23ccf0ad9464988685f52c434871dc294458a312623cbb0514af14623d2b0aa2743698609b94111e0dcb889d2c24f5430a34ac468d50b22a4a51762c66188720c26e23ca693f24a1b4bb8a093a4bc998751422643e8b994124cac88b12e4eca510e14a5683b92b30a58423986434c5)))
(br 95
(k 8 26 0xbe8930448cb2ca5ac8d15b4fc9787b167474c593d2e20f695a8a0e64346397d0f653455a2a52c418289662561948a8972962e8a086f1664f49911d5b427a4742664d48f234af18aac8a091d5a42c212a9591527e524ad93d13357cd39651451cc869732bca588335407356c9e96527232caf1265fc928832d252c8698b21c2ee282b097d25e594549470a09aaa69590d21d44aca0abeb186a95f29a25c54a6a4f4166264c086aaae5955b152524d394b1154f42cd5915b11a3a8afa5ea282fea2a664bc2961fd634ad0d0504d521a1413552b1ab52d6315226ab08ac87b2349e88692e1668aae62b6514a386aa96b48b1a4a25624a2a54b30a1ec8a8c5474c3)
(br 155
(k 8 32 0x9f965075294a490d0e655811e174a50e64f42c8893345181e49f8850ea30e669561844a8a327a434910a52a49c83c8851522244b89314623c2b91d2042046f2cc29535132274104528811126a8244338e61aa4b86b21a2744596e0a523c6508e93514a50c5b88f25c6a95e23a2cc7708108f2944589710a52c5486f0ba24c2943b8ad066354cb95d2ea614c090d27a27a505451416245154d2cc5b899284284668fa0d52944289d27e2a45586b15a28c9e93b21a4549a89312e5648e8cf2341351661f4518a1a9a4cc7703b94a205411325088f2761bc5146b0d24746a9592ec2ec5982c6ad8671162acc1891366275451cc2ccd520c20c4798e16e56c549432ee4cc2f89317620c56869097294ac9610a509d4745d8b71dc20c9907758cc5)
(br 86
(k 7 22 0x28a12511d50c4fccb2949e82ed2521c9c92f059afa9a8528e6282475330cd11d32c9c8ea25632c6691527ea2808a598cb294c492f066ad9560a1a3a6593d2d24bc958b721a23c3b91a27e4743389d11d1ac418771664b82843c8398cf2cc524a393310e50c34a3a1ac4e83c91a2dc5d88b2ac9aa761564c8505451661d44c88325e4d55f0fa176334af)
(br 160
(br 176
(k 4 8 0xb311e658d518e50c5d86b)
(br 158
(k 6 21 0x10a6945d9654ec25e544ae94b4ecd986b10e2bc5d95662c284284cd4ac4ac7712b23409d2ad6f32c4bd5924a31c9a883)
(k 8 32 0x862099a594ba86f132274b312a49444a56194579b50c9ade9d9772b2266be93512b2dc6784883792a24c8a8a306b33c9f85291219a328358d222c578b793a4d43348d1352dc4c8399aab98254b319ea28bb18e21c0ee5b89585cd5b2561ec0de6a9492fa9989312b0da24ca493f2e6528959560d44a93b33414a4096e1864c8a8a721869a8669225986503b8814acbb1333145dcc59391524d4618c51166588701bd2b0d6355450cb334a482ca7657828a5985527656c6587915e1bc518734ac9f9772fa316b99354944cc9a92b50c5cc9593a0cb4acc700aa52a56618a315e10a9d86f2ee4fc8f2840c317610c548a30cea287911e1863d89d14d314294cb0da31d2b0d20a12148928655c9f9590cb24a8e88720c1861565985093b2663c88d0d20ee4889d4ac5cc244b3474448870d516e33caf10656497)))
(k 5 19 0x4fc4ac33c8910a5988727a122468652c24342853518e5144585993a26423cd50cf1064a8bb))))))
(br 134
(br 145
(br 106
(k 7 28 0x8f89fb225d4bf2ee50cc32b605452933a959a912a5a4bc96110651d630bf47cc08c92ee50d4b0a360c9b82ae5ac4c87d4ad5123e5fcba95327e12b5453715b5744ad9513f62c2fd4728625c64850a2a0c94a57712930cc08893342453d1272ec30c959431665444a93d26e5e4c5)
(br 148
(k 8 26 0x17d272fc4c8932a25c49295b0bf04f986205270fa5845fd250e61eca30c32ec584325271325781ac3d915352619711590c32fcaf142c589384693d0ca4945f8328c9204a886318e658bb2ac2fc25ab0a4e5e82bc9113e1e4b30bb18667848971102284cd05090e334489a124a544ad1570a30d255ccb3062fc8a92519a28e5e97203bab6619532662c29f86499a33ca3ac60a886295911a325612feb192d0ab62c9a851ab65dc5c85849132c5846493f50c325811354f427a62976618cf19a19256a3e0ab544544b289f19e204c099a32c5d8651424f5370bd1861ab1ac2859734e67cb78a319a0b33345f9563248f8bb0a13145bd7132630eb098f52c569574ac5c49e9251272b42456107b2cc4f847d7160456c3e99223e5d85f9424acb7)
(br 80
(k 5 15 0x59a962fc3142f8af12621ca39630cb2fcc19255149b8468bf2e49e8ad)
(br 172
(k 8 21 0x1569384885790e58ca698a122b887d0be98a32cbb0914d46453708d24e1d4928bd13a2ac711812542caa299e54410e6485117e2445e8ab26e544ad0bfa4e5b8a38b183d15324a3025349297e488812f451d431535c43889f08133c2b4771152ec234cb2e428a3025c94b17f5342497a25cc68b70fa5c4b30bf17149c991912c633cb894705b97e4c97d19232ccd09711f3249e85988fa7a4c9691722c29a83b91a0b947cbb02996628e9e9560ee18a3587d10651c8a8b3156334428b912a5a4be88a961234a887b0531154f43b93512a5f4b4a9a6581222689d32417248952544598950a8a8e494bd1632a24c864a6a0910fa6488228eb492d2fcc3)
(k 7 22 0xc50bd1225f9892e24b41632a657c4aa5652cb997d2b6a692514b4d46457505d52b2e24b5450bd2e4be9812cc4d4711635dcc316925a6444994713221c2f4bf2e2315830a333c2c60af4ac4998d2665597a47cc09b928e5f44acb719e624628b195a256b899a26a6593d)))))
(br 149
(k 8 29 0xa59662dc5487b14626444814d52d2928e55866aa24545b47b27a192519ae254628a888f96e51c9a971089324b4848ac25f88311a25e47ca10fa09496317e314ab9815448a88d1465e8832e2284b90bf26e2dc4885fa2a3249e9aa1394dc5b9710d5324b095e0ab52c06b1929496552ca889526628c0c0a52654ba8952f2558bca721064697137e6acc196f52c999614d48a85798ab18a58b711529a5088a88a8be6489aac251c2897e618649370b32ac9704946b89913e2845798326650cba96118a619371461bcb5ac64f4568bf1122ccbb06456352c508c51332cc22d1514d1425f9bd26e26e1925595e16623551167594b0a8a2c6102b4a4e2e20c354452cd70f25d45fa6a166b289a96e28a578890fa654c58c90975b493a5a19256ca68a2a964a4b995f26e1b42da9ba2a49ccb)
(br 153
(k 8 28 0x4b4a198b19217ea487727a3145157b30cb585f9761765686192d32c2bc624c94dc5b496a5215158ca48812e23144f89728e5ec658a11324f49a95b15a5146499a26a1513556d52c2cc2ad2929a5144b54927227a5849f8b30ab544b3abe1564b4649292dc8a8a6a6e014ccd2cc9a929302194b087111e17c4392f2ce2a2a585ca5a56cab0b326e12aa59452b61942fd2d1ac1665f85310e4b4c597b2d660c97a7e234408c92f42925457d0f2448468bd25a5d9ae26a51c6794d27250c5d9732c652527)
(br 155
(k 2 2 0x32543)
(br 93
(k 2 2 0xa58af)
(br 89
(k 7 36 0x9c862c910910258832da5fac6334a297116349c209a52d21c44a48112956c5656109911e3b93d52c17c1d4bf2844fc9714b12526a4192624e65a866192d0ce0972da5144c8bd0de20c3c8770faa593e1965c8af13535cb58a1aa62b4678b7)
(br 102
(k 6 26 0xab4549101925f922a59354fcad88130c4f8af0e21e4b4832ca587f0c324c324ab2d651cb896525ea19510ce2044f87b2b6508a598a2dc5e8cf1122e4568d7)
(k 8 32 0xa593d1ae1e4518a12c64bc564534534ac992a196b1ae5f86b93e0978a130c9f96152c57956064ab2a5a4e0b492e64aa60a31426189f28a6049792727a5c45f98a13a2047b0cb142a880cb564b183244b8552a2634b889f196a192228cc327a55d4b1635b4a9850a4e1ec57a5205097e27d4b2b612e489320bf18a0ab4a44a9353025c44b89fae65fcb38a5ab63689ea8a1423d83da4e618368ab26450ca30cb54c1b4649ae5455f1772da2fc4fcc91425145c5274b42445597a0cb2342acbd12e2bc3e8951321c44089798a27d1502f8268da2bcbf2e25444b9aa2dc1accf11226a5c4c896b28e5f4b28932a24a455893a9656826a274912e26185c4c328a25ca885fab2a586f2d6286a38a312d1a425ca385f2f4408458cb1dc338a193e29a1dcd714b54c5688916e33cb9))))))))
(br 107
(br 149
(br 100
(k 8 26 0x505690c50772449a91d0a495a2bd4115227a47422d412de2f4548912ac2b56301dca332d330fe1565a4a8886528224911b44085186f1020da1d49982e8de27c0761345f85f26a50d4919627c3a961146218332ac3b87f284133285492e2142948c54542928a8e20429161d49a8711024549484595a0fc549463143b86d0431bc3f88d56c0be4491d28218ca69291ac2ac2ad1516e54c3a8ad0ca16496951282584524408791466143491d11a1d42051519a448448e23989e8af1f411652c56ca30c61fc4782e9565291509a12918a5f805a9608b28a52ca125a5453d14b2044894152438986015d535a4b3935276584d189128651c8a8508a960cb18cd0574bc1749f18a1f4a50d61fcad8af98516e2a4b485f102016a584bca5284358bf0e24b4c30c31cd25)
(br 97
(k 8 24 0xb9544a999116e51c3c98d0c25b43895b09517aba8b28ad82956f2b6b18a4ad29a9291491e4a387d29a12a0b94a54d0fa2dcb2ac225ab689aa4e1568ea9660c292a8a5e0ab26a509472520a111a559350ba5a40f8332762dc489729e8146a89393121ac38827d4b2725e93d1474a4ab23a2552515b2524ccbc826aa5a4a57457561266508b3a4e51c2ea4d4a12a261cada8a474142b49495b42848d1672b652d2d0b09271461cc3b8a918e5089d0ba94a494953664a45b9354f412a49ccc96311a4b4b093313a1fca523a204a284d5354109113907757c5b54b1ec22cb708b27454896894a6a598a683da6a2ccbd23a28e23a59a825f83d8a08a51291022383307b2fca117a474c50bd31658515)
(br 101
(k 1 0 0x0)
(br 138
(k 5 16 0x1565e8a28524948cd27a4d45695617eb196e27c5089e8ab2cc2353b4dc8e971)
(k 8 25 0x1bc4e84b28e204528468f614a15a102184951351ac22c5123e274b31522864785992223456c4089528651c4888f11a3882988ea8e20452939122448a0a9a1664a4a08a54cc116a589529a1e44a5910955845f8af1121668e82cc714b4b92ac4bc4dc2752517a5245048114a04089d2a22445fa82508528ea47c358cd17a3d9664749688e91223423439a7a3145c8204ad8732525c88d13a292a08cd15b1ac294ad14b19a5ccbd09e9125f844a6630a1ec910b927a17c269290e62f45f8cd0892143a9351794b54d0a31125345292d27a2fca112d17e2b69283ca5e19c24444a7a15a668b182f2be4584cc814745348e92926a2451f0b91acb315b28e4cc166b1a962144693d14b49c9d91d25a2246d2acb701bc319560cc1d86b1220bf2248b0fe1f422c3c8912e2474949351521f4a31020812245e87d2965d96e1c44a88d18a1ec9909795614a204790b32549e88b14651c9f)))))
(br 95
(k 7 23 0x9f9350bd139285253163145c847cb34f4285810be2961565f4b35441b4c90b358412259951192a69470aca3e32494a2a192bd85997d5042ccac91506124c24cad26a5343491d2520d64c8619372dc2dcada8229230c949270c623c3b8870d22344c94726aa189697228c628a59374f46497b4cc5d87b)
(br 146
(br 86
(k 6 28 0x288116524d196f28a5042082793ea58af10a56c9d8ab324968b911e5285292f1461d45589f2846384e952254388910da2cc294bd)
(br 59
(k 7 31 0xa50bb28230cb18710e624450a0a2744f92d1522722a26592f23e5bc3786310e3344f8850fa1c4196286a5aee47cb798a5842de2a52911e504b0a7e1432943496125e54c37871142ad828ac62043985493a1422586b3242ecaf0da14a3d8829662e45e8b7)
(br 138
(k 2 3 0x1865653d)
(br 101
(k 8 20 0x28e828104a526a51c594a98c34e49b86497756494ac21373249112950c13d4143a8812ca4a48e95952d510828f632412a214518791942e9492b24a4b323a04e54b1945853b23a5b4ac93d4143425954b4b45c88286516624c6487b18e5594a2c2324508c214a2cc9b8a1245850811863249b8910529a14149e8c50da5f4c891d2522a4649492b216618e5d989172594948a915630d610c92454b0ab25260c8ea7e2989c9272ee2ac5bc2b65297552cc30a127c9a8549925646e4a98ab51c19224e9db1a296619511421cc949674f49b8c694b50d41)
(k 7 23 0x18b14b4fc8f96528e61850859ac24d4d495d2d21991b34b56115e4fc2ad632ba186a98aeb52b7861a8e1928f8ca20a2caa0ab6564294618a919a27c5c93529632452cb74f4166c286b2b256c5bb0e16637814a524ab0baa7ea09864742e55930e1bc504558a10b62f45d94741415661a3e324530b34dc12a4144a464857d392da664ad9694143a8ca51c9a91d0c91c42965293512a1b59b2b2122c094930c30c810c32a2a084097a4dd43)))))
(br 155
(br 94
(k 5 14 0x15a28611d10a2e4b30b32548aa6615a97956334585050bb194628c9)
(br 92
(k 1 1 0x11d)
(br 101
(k 8 30 0xa593e54c36912454ad86526a1d428caf14d16625420939175604458c70ab2bc3491d2b20b30dab0850a7a4749d4143e8cd17613e0a0a7a164298510931151765992d18e2ac479432853b1615ac419390af286286598a39021845d912276ada0a0504c296f41561284418cd1461848a93f2f25a49693908a1a4b291d252144650c9342192a483f08e534ac84f08a1a46396523a27c9488f102a58912940faa486d0821c43a85929619450a662a413927a504308bba862828e84fa2a8289109f08e5242d87d12a20c328c728c0de52c9488324d5b2665282249f0ae18c96827c634ec50d3f2b6254af05194a5498a051294ad8a1126274369331561cc50c2745292926a5191527cad)
(k 7 31 0x9e824d3d1420a4a7a1a4a528614a1a4a9ac25644787d04aac2408c523a14a2cc8e94d2f6524b297510260ca19452c6685411591b424cb722a828255514b438835a665d89eae61411acad1411423c84f4b320c1fc598176509022a49685f1061d44147d2dc6388b0f2274578c527e5cc569463344f8c9))))
(k 8 36 0x173644b084a827a1422389eac25286b10e5f49a98604892a528c63225189d102828af19a27a648188a620a186509660a5192488829422ea762923984aaf60c95849ea72073414408ee0c3284b70c30c352471026a0a25431871166194890c94a4094a86a59771761ec4a95b28a454c3314474949591125c8ad25a05254b0a210a6191527e509472d24e4948a926a1a4aca7a13d1535245454b4149f850a5a4542ad392522a5610a1186204c51290654146291d1c44885485084598a528a28c62042bc6d22a2acc913910231c9f88298a4b4548a293d22a5a45493f2724b4ab122448a292d2e4224284a522a1b45595a6580b0a8a454bb26a9da924e49494d13b3146492d2f41cc10a598a519a1444c9812e225a5b9565344d4a104132c648c514b4f4488810ab1869c85ea3a45533)))))
(br 143
(br 101
(br 102
(k 4 12 0x24648862a565b4ac8890ea4dc33841585474588ad)
(br 97
(k 8 27 0x2922e29d9169e845a722ac0cab4a526489506754b26654455992ac84f42ad29106cc88d14a08c1d47b0a155c2744a922162598948514692ea5bc4b8a51061ecb0a7a1e4368ab1662546508311a164b9057a724f49d9514ad2304943d91656c3c8fa524a693314d12e508a49722722c8631391b4564a692a24ab6891a565f89c8142b8ac219452d4912aa2820ab20c94a4c5129534810565232769c96d10a1cc3e8c51592e4a4a2a13b5bc56c9193f30e2cc4a9755845c929139192aca6a1723251d0a488129624aaca8a2e45986494a25456d3515951c5656d0a998329256cc296d3252914919456451d492fc2dea5a720bf2e51d4b428a649151725345e52326a24a8e85194a11d2e52d051b0a534ba82f152628b314d254254928c5192acafa09d2842c8630821845886d22a474398ab2fe2cc4a8648a10e62acbf88d2b22a44a87152505)
(k 8 35 0xcba3a56c9a8b1294bc862ab22345489524a1845248eb021c4294a10655c42ba528a4a8ab08bf00874f4b386319451a8a1a4a58711625642c5291351628e85790215e2853722c2c422ca310e4784092223a17c9187920a28422c3195e6282348711e5d83197e0572bc2051d25c1124e8850a61f49589611623c568bf0662343e8a112e18a2b45d8bf1621c45089728c6f08b15e2c2439060ae1a4488b12469981621bcaf20a3e87112228c1c44898a2fc234a10692b48e95211531422d3d14215c6d32428aa89492e22b2a393323a2fc418f61474ecb888327a284998b123a2fc730c923a1cc19250a8a28a1233255127224458895494598ad2ac5c84d4ad26626e648b30569925189985295a4f4599565c45152d2521ec1469da9615214a234558ad06b2a53d146254308810af2a64d5253369183e84794a1224a82444a92d0bc518c9234254ad2c42a4c28b34744cc8e93d414cf)))
(br 95
(br 97
(k 8 33 0x1c4a58b126a4f4508ac85595358d331aa2e42e4a287322a49450afa20ab081061cab21752d14b2dc28a9689d0da3148a9731614d52b0b91424549f93d0ea494be94b5a42e495a520b72849e91527e5a49294374c23a28aac8a12c22dc2ccd51851565e4518a9172534589611422dda10f61729992d1592da9fa965dc8a9354e44b547022d0550c4b52b23a1aa142a193523a3685088b45425d253242cc52d1d12a4544a54769c2faab93f26a4a44a427ecb9511722646495d16663ccf97112a5e42844aa722ba6a94d18a38a96a964cc8a93512522a4b55b3260c7a6aadae6b185095919251cd184a58556c2e59f62c494ad98b15b4d4a1aee1794e49499f4ac52c2e24d46a93f2e4912ea6043252915958449494ab62ea5855109a92d2ae56cb94ac6146155b2c25445c52b315450ada4a604a69351aa5f4b998b256668bb95918b041aa6a291664c9294b4f523)
(k 8 25 0x2964b49e822c4a4b90e2a286d0ee2543a8af09c93525266ca6a8a5e8559320b915620c5e8cd132a289eb1612ac0863252324368c73542bc6a96b2961f4b889916e62a461124554912b15a07b4acb595e24a334752cc152578a284b821c239724e43a98d1921925794d2ac514b318a9197a19a4cd890a3604b8820c94a461ec928c90ea25c4c89d2921f4628599465b92f5644b4599732865ac244c9252564335375b40f2234508acad252c968632e4648b72c41232445687311223c558952bc2447b0da2cc4c94b2ec2cc3e8b718a2ec31eb1a961669b82564497664895a864951d04f5512bca496b2b63142a51d15949505))
(br 97
(k 8 31 0x14b3242866493f4e415b05b205591763b822cc917c3292b1292845c4ac854c3b8a9146948650b24fc998bb1922849594328ab08950a12e2535390b7ac64cc9584a492ac65c89527250cba8975454b19f17652c959734f52304183b9762e49285f48c97856483139246a18918be28a4b4a88b62869f88f266a582c24b89952cba9492ce4bc518911763d89194b2729e891ae60a327a1e4ac89548cb985297223c8b6444e5810cb85dab266cb392f1dc22c792fa58c48d730f65242b6918bebb84b4458b937a4fcbba724948a9295b46685349f9151166492b47428a6492511e2445d9152569d83287925612b4a49285d22a4cca293958c208cd25e474b317313a4f45c49685d8b099247ab222a274651633542444ed5147505)
(k 7 21 0x26ea2816ca58a52f65c4568b708e4e4bb4ec2e24f4a38c90831725d99b12a25c2ba8a1e482864a7607b1dc598a912e2545cb121661225843888112aa29aa9185e856d2306497652d6125e355454b43242b6146b0a8a9197325e1e52b1850af06515226640a0a4b45c9250e25c4bb15a25c4592b47414a5999a17625e648949aa22ca1))))
(br 101
(br 149
(br 97
(k 8 29 0x31426a67d6111a59cc79872f65349e8c52ba48d3b02f324ab8ada8e2ae218969724540ae4558327a48d3915b29aa5862a522fc25265c4f857a7a15e3b8a598a9188d0cd25c19a4b864a96158b49232ac334204918b4a969288d5044189c8b48af0ee534c8a825844b88d27a4a8b08a8a465f85fa6a2966dc4197224a2fc528950fa4f45c8c54b42d29492312550c598952c24d4a692d11415e91a2aa285854114552c649731454f4af9154cc5049e8a0b2e9389a83253d0a54d43887b0952045f93924a3354514562428e93a8219aa68a09274ec56d2922aa48a696d2525046498517e1922c5251664551d)
(k 8 24 0x7d17617c398651422b42a8504ad8ad28e9d9531760651bc7313b4d428d2922c0aecf86f13e3b85189613a938ab29422414248c319460ae294b11064cca6a8a1124ec3289d0fc258315232040a12c44093529a1c456a8a4f82945b49c49c6d13d56c4d4b88a108b4ed1506f25c0ca4e956578548631421124588512e1b45597e1411622ac5d8a930a2523e8715a49a86d102524488c52662fca691547427c505272522fc6288b1e453467d691764ccb792318a56d4b))
(br 130
(k 7 22 0x5045989510a1f44e9b715630c668a133616128254c50977346b78bf32e49cbc93d26e14a142bc95950d3915b13e3254719b2721765795b19a51ca194125a55d490cba8251c5f985474272a595313a1e4142a595f2ba4f4b317e17ea195b2c451c55c588a095e4d4a494b2ba5b4d498550cb293d1862c23e9372de56ccf0cd0c99872ee5255317e5a4d3a3a4d44aaa2051b5e408cd32e4f46187717e4dca9866aa228e638831592ed23)
(br 103
(k 7 21 0xa5564950be594c68b085cca515a27444a825944ed35172174971452ec9386b0a34744d42829d856a86238254a523c6045d15e2e44f8569661ac52d1d2ac1562b4a32c21dd29052ab2282938bb28a9e8245910a9089244a315a15e408770af1acc914725a2b413a4f8350ee11c358a315623c429512824d44099219237856a3a11e2d8591692e4b1)
(br 100
(k 8 27 0x151474c597d0c5a3aa59290a514c4fcab08b30c408a593d5a45049a862902ac8ac99127e2bd8512756c294a113f09125c1622baa596f0b2c8818942529990a156c52c811495449694151449cacac22c252c27ca316213e9e9350d4962ac91d15951c51c58a6e9d85686503ea8a4ec558910c3204b1129284162a2aa25e4a089488131414a505451020ee6197313b316b08b24d5230a2a924f4ac9371592c422ca296d24e2c93930a8a89192924e50cad822c4794a2ac2f8820841884d0de1d42c8a312620c4285298a1623146105f15e408194a52444a45113d25c195b1052d413221f54524e508ad13b474a9)
(k 7 21 0x4193948c219a92b62e6a5ab2282508771592fc07551c952c42bc5645054b2a2a3a8a0a3ae66a4a297929259c5956127aaca5a09c97e2cc4b83c90a56c4fab2194b6b6e14717956ca1a8acd8a9854ca49615cd4749c49c2ac93a86c68c589c8ea2ba51c8a95b246165731596a4245850a0a7248cad94919c13a5293e4f43ca762864ed350c285897ea58c51664ec52c598a514d1d)))))
(k 8 25 0x873242bc97012d2e4bd0d631d6316e4f4a18528be0b09922f4a32bcbba8a1772cc9714121c20c790b94ec5fa460af11e20cc90da2a44a96510e24c409420812cc48a0a20a938414b33342fd1d0ad841a8215c9c97e25214552ca092328e16cbf23a11e52852d454f448ca08a154c54d0502885733654c8297e48c4f966a18ad88f2042a656d41272524b795114152cc0ae609d1225f96537262cb9857102b08508811ec51458c9e9669d88a9761412940ea508a09922549e8a517a1e4a3a465cc66d6d2be1922c6a09471425f8ad92e0813253b0bf2a258565094a46668a294b6042851524e4752b041a4612a4b52b2e4c3))))))
(br 138
(br 160
(k 1 0 0x0)
(br 148
(k 1 0 0x0)
(br 109
(k 1 0 0x0)
(br 143
(br 112
(k 1 0 0x0)
(br 152
(k 4 11 0x15326e2565ac5289518e5649a93b19633cab)
(k 8 29 0xd5153604b094528e31cbc97119e0929862ec5393b040a7e4ecb305eb0aae8cb3149e8c730291891ad22349a8619422669b8b10678a526a5255923a284449562c25681426186727e22d052c251c6a822c3597a4d49e85baf62642b89193d166558a1a8e2a6928aa95a0c26a8bb5646384a9352c44756926e32cbf0a997b14e918d515a33cb39354bc52448d7132404fcae97a4945b8812d6488554914749a8a52f69189b3022b45dab22466a8cb27612a679720584bd12e2ac2353d1120f25385c9552fc1e53528e1aa62825c9111a4d5711321aa388cb1612b40a69864886d29e628cd1aa1d43c88d1322ac308ad32523564509374340cb26a619250e62b49e98b2de22c4f4679724dcbd8409aa186638c923a9192f13b59ca490d4e42e44bd55061a465b9532c231c584bd28e3544082d29cae26290d4ac2cc2ac4f4c32c2a4969055a92aa85e97e2dc869712664ac979390bd324d7)))
(k 1 0 0x0)))))
(br 134
(br 143
(br 101
(k 7 24 0x10e0912044a89eaa227e548209161922a44a4a12fc204a315913c11a245471952308333c5dd3316659cc305fa5259c4a9492724dcaa8cd0388389921023e84098a146948bf48c3c97d2d24dc6695156433d332bc234ad14b26c254569291772fc6697212e4a52b0a915a2acd70c55b433d27)
(br 107
(k 2 2 0x3a891)
(br 147
(k 3 6 0x3242fcd525a51c9b92b)
(br 145
(br 80
(k 7 23 0x3222a22eaa29725849285c9aa4bc6697f13555430c4c8672d2534b09452fc30c20d292e231ca688709122c2cd612d2264928598ea5540f6c898f0ce1bcbf8914ac51c6195e1024dc9788728ca2ac62c61ecc914f14f0cd2cc3689713a494408914a44597125e2344394529c4a4bb1290bf29e544408951325dc669864b4b492f28a628ad)
(br 85
(k 7 22 0x31c7130c4cab2244544958a711625c5b8c328e5a4b88ac91a2f4b90ca2aa44856424551334619770ce1d445861a8e4945d8b72e25f8554cd28e2ec4886916e224468a713d2e5450913240d6618a71724389e843986334679711925784892b172408324bbac25c49788d17a244ad)
(k 8 20 0x12a5d95e1d44e8a71461762ea25a12ec8ab22a29e9726a85d8a35a4bb85e87d0ea274538a351445899045b2268cc48972566486a8cf5843245b8b32b415e2565b9aa5f85682e4cf18a4a4af2c22645f89721c2cc05758cb313251cd52964ac348569920b7354379224bcbb99a29617ab184194724425c488ea106aa85b9551dc29e4a9471464bc9e9720652542448325a5a4928c5a8e296a28b8ac62ee2aa92ac25f820d471521065c8650972cc378b60b72e46b1470955c4358d38ee0a6aaab60314bd51448aa24bc9e8a5b4a4b4544cd2c65fc17e2dd4d34e4bcb58cd32a5c5911356052b0991525d825c5fab23345b8ac86295e4fc4bc710d64884093a31cc09921321061f43287712e17254922204308952c21d4648bb18e1c4578a3234c3)))
(k 7 20 0x2449598a4d40c353c5b8814e46693f2a256c51ca79911126549f8af4b4b094b0c756430631cc316e51c9696d2ee949aa05598629e4896d16e334ac8aca966a86aa5e2ecbd0c529e52c16e20b0229c568209761869a9592e21f56904bd3314e5652d33ca2937)))))
(br 145
(br 148
(k 7 19 0xad05304690e56ab22cc4fc518a11dc1ed890bd0f6495531aa0ee32c790ca1634fc57c22ca91462ee6587f51c51ca70928d2c4824a568cb5dc5c8ae1923d8b093f234234a1a4e0a14c4d50d52a64d4bb2fc2f4518ad4dc2e4c18b31064dc3da9e18128ec1a5609d196bb883256624a988d17651d3d)
(br 152
(br 61
(k 4 10 0x12b55c2bd2f316172a788719649c4b977)
(br 106
(k 6 16 0x39e535471065585e9461dc3a89587f14e598970ab2642ae958c61642e4cf08917e2f4538ab1061465c9760972fc93)
(k 8 27 0x13319a2a45094f0ea5bc2f48b54c4ac2bd450ea4dc5c9272de978349960ad2f4a312b26429c2b48712528a1949687f11225c1a49795a2a44e8b490a17ebe8a129a558a99960ce2f4590bf2642546592b0f2224378a11323a845946a38508651725743a83690a1f428d912ec35e55cad3320fa5d8a733c17232c4c88a2cc9593d1422ec8315717615a132284bb4bcb182ec4c8cb21c5997e0ca348144ad2f421c508b928e2f48314728c2cc5d96329c51d2b0cc2bc2bc1470cc5e9595442fd2d2b4a789d27aa989724e29c9302bc6d12a194ad17628c4c8568cb1dc24c264bb1724f47d25612e4bc458790b91964a92b0cb4f44c9562742b4cf1450cf4bc4a92b146598498bb19628c9e8568fa4ac5905cab2418544932664f4a388713228e2e82b55125e9a8658a32561b4590acaae4199a19e2fc274509961325d8a333220c6452b1d457)))
(br 176
(br 102
(k 7 25 0x28a56454cacaae57ca394314510a57c4b85ea8e574ac9552a232cb88544bf4d4be829c911142fc751552fe5989aaa6192514a38cb266569435dc11427e0ab2a5f44fc756242f4958b353c4ccaa93f49c15432989142114a2a7a26a5fcd5)
(k 8 25 0x11a5689722c32caf0a79165d97d08b1d44086d03291a5486590a2b2a682b97f4d428c568938ab10e1162f99625c9d0328a311220c3e94e53cab86d0ea2147b07d0da3c89a8a295a644bf8569465e8bc83ca7aa984f48d19225c3e86d0f24d4328752a65083d8a32a6598518bb3541769e8a92ae1e4c089eac653c9a8d5166274cf0a32a69285dd2513f13f51c29ca90bd4944292b0ee2aec88b3514515430bd11aa88b1a9a27e9a8af98326ac08a39435641fc2294754c29c1b451c930ea21d2511a2b8112649533362a5250da2843e94d31a5c45148d25a14e958971ec1dca38691529e84485399117c18c7b49c55c9f83b8d206d2b4538a121c28a648f615a3181b13d2b268ca38a314293834893b42654a993d24a5f49a9521922783246d2accb0a71224acd509353cbf))
(br 172
(br 55
(k 6 17 0x4bd551470ab68cc897e12a59851a6e58c4dc554929374bcbb1475fc2cd5b0710912fc9b91a33c4dc9394712e55cd50bf1765c89f8cd32c4b49e8ad20c68c7b)
(br 66
(k 6 15 0x2aa2445f4ad2a24dc495530ee63451d6329e29e264dca7e15a2646a8791d41b14fd552b69a86857b2a62f44c8a31065d84685699a4d42b4bd10615a6784197653451)
(br 33
(k 7 22 0x15e0ad2aebba7e1f44a8538ce544c18a6a8e26a5e89bab633c4dcbb15520c4fca397226a6a8c39272ae20c9b9913526144698928a354a3b961062fc9a89aa6e1ec75147494234cb056a5a10e4bc498cf06a11a5e8cb17217a5f8a919aa28668a895a4a831a4a17e2eca3aa628a544938970f2204658b9176254aba6a1766a856c4985f976568cb1aa3a85f8a69123d84dd5320da3)
(k 8 29 0x264a713d2cca19370b32a46585597257424d3f19a28ea882ecd56141aa5d8961aa4881695a0c64a86a99e2aa4395732a17630256856ad260cbf95b17e25e208cb13f54c96896aa212a5ca6a0f255c8309aac627a56c5c8a72de53d5525a3d84a8bf30255d4d0bc8a717a204128cb08a9a99224e4b4a3865a7e20c5e5371aa2fc4a896aa2644449431d454c13415a658b31d41aaee0ea449371460a726ebb9434bc2353d0334318bd26e32c2d10e6442b4598a71960baee228aa9432b62cc3d8a91120d4b90c0aaa5cca89432b64f40f49100214e244b99512b6c886591a33c4487b1064aa8a0bb07908a4d4978a92ac6487f0fa20c15c9310233c2b48717d4dc170b326a5bc7711217a1d43b8971662045c8792b6544be92d0da1f42d1351ed25))))
(k 8 21 0xcb07308d55c9f89eaee5685694211a9b94708d28c1465692525a1e4599910f65e8bba9e2ea6a817a46a8a29c4293535a6446a9771022cc3c94f0f65c86a97627a2bca79534ac4dc6746a94d4f4a79472aeb183d94712d26a4cc5e8bb8f6aa8d50d22e6a98a39635e451d6f29a28a51cb1a560155a355cc9aee224429a932267c6a820b4253543055aee1ec46892aa6354d697d29a4ad3f08527ec583555f0c4aaa6342b4452d6354b19431762e69aaee9e84c8a11764f4958bd1aa1dc339661262cca393d53cbf1893222aa9297308328424caa9331b954cad0a756c555712862a64fd2b07551c4ac690bf142be86d49553c5a4c892b112284a9a7a06929c9b97d3121d444947354cd)))))
(br 151
(br 148
(k 7 21 0x28c4b8548c921c2fc9993d29e3d8a7ab60ca5384e95617a4f84b95b14e324ad14315a9884947b2622a8b6b2a1465d94d056a4a5ac9695933c2ac3d89d13e5989fa560f24acb9050aba564b28b2a5633c938bb2142d651c679721729f8a70bb6342e49712214625cbd08b2ccd5)
(br 153
(k 7 22 0x3022ccad82e66492d1665e44959b5243489d302bb9950d4a5ab68a48baaee594ab979624495971252b4a78929ae4f4a681ed5513e2a4ae94524a1d45e85099a354534b917e2cc338ad17651c3ca4e0814b4649753726eccb86714926ca78cf15a5749e99929a1e571)
(br 152
(k 7 17 0x32626a3c9462562ec57aae15a4acb32ea5749284fd9b0fa2e4a785594221c678d556c15aada862d64ad9109516b1665395b2ea27467a7a2e6494679b329a50ca3ade1a52e25a4b6a8e2bca693f32257459aa626a24a27c795642aca989f3225a44c89d1532fcdb)
(br 164
(k 7 27 0x5bc5dc67a862b2ae98109b514c584dad62d25f8bbaae6bc5cd930cf36cbd94b2f228c2f251a7e2bab28678969463d8b58c192d5cc554912f6598225653465e450d733061b4bb8bb0e6176598db49c334648bb1ae36d5b02bccf4b45995b54c0ce5fa9a11a1ae939352b65944a9534f4192ad96919e36d4f)
(k 8 31 0x515811925545ac5bc5bd2d5542cd4f11a6a4c68d1ab62ae2b6a9a8e5ec27cbb8bb1b6234d588728ea584ba865742e454d6d2b69f8ad9ae19e2a656992ac827d2d1b652c4b8bf0b34fc649792ba51826e5acbaaca35cb393f39a1536344c9552cead8968f25e464ab250cbd9b92ae604a394534a2853505fad656d3d0aa9474b4af94f27a28eab896b5e192ae8a327e5ecad98162417e3986d14254c5149e96611aa189d17ab8856c21c4f8d51363a86f26e29cbb8b58b2a9e2b4b98a72cc554d49672a69a93d5640ea5e8bf13628c3d8a71021f46788a1662fc538870f65b43484d0ba2e4448815143289d14250d6909d15e166aba560b35154d0b2827c752cc6b8ad95a146a78334b313e9e8bb28e30e17656d3d50c51cd195b5cc16657a4a36d5913a93983)))))
(br 148
(k 8 22 0x518a5829c2b4a32f5471364b8af27a1462f835c3b9265f856abe27a5d98d2c617210622c9f15a2ec2fcaf2d256c4b93d1b41721265f8bd14e20c658658eaa396549c2a69f9920514c52b09593d17e32453abe4cc438f609394626c2993e4f45d8ad27e4ccad85d0de2fcb306a88313e5844889d0bf4fc648da28c2fcb58f62cea985f9334c454cc196715e35d2b13104b4fd250bf2cc59c9706d12e2cc56a6e0e22d2568a14f42be5d4468a717a49cbf27a27aad8409964dc4b9831663295615a0c6a38c917656c4d4428d54dccf)
(br 103
(k 5 18 0x5e4a492d0f625aa999528a2b2c094f27e5c44e866ac22fa988d52d21b63c93d)
(k 8 29 0x9f89baee0d29394d14e17925664cb9953286af9331534dc2a69b92715a35cbb86b196c197527e59c2753d02f4ad2cc950a72666a836a8e2ec6493e13f49c998a710c49c5f0a5893a565d4b393f27a14c4d8c927c668bf2ae3d8a38b093e9684955314ead8a393f16b07b32d6109553466cb2ab635ca982cd3d2ca56ca9aae262a1849d3d4cc49d832ea2ea54ca3a4a1274fd6712b053a7a4cca6aae51c4f8a31ae5d4b393f2b65f4bbaa213d4aca393124e9b84f89e87b57c6a86a8be16620d6516555c458b5a8a50ca995156427a3345f973266939312a254c9b96b13650d4912b0bf5652d2ac4cc5989d13e51cb294326e324db05d89305fa62a39331069392d1331ecb29510a3a66544a59314fc2ce3daa650c6d90e30a27c544a48db1371b6968af29e1565c8d527a56498aee534b48ab9371aa4c45396628e9f87b19a5ac97))))))
(br 109
(k 1 0 0x0)
(br 148
(br 79
(k 1 0 0x0)
(br 153
(k 1 0 0x0)
(br 143
(br 152
(k 5 14 0x7d1aa4ec6387926ea58bd0cb4942fcad14b2ec30cc50bf5f42accf)
(br 149
(k 4 7 0x30a2d26488d162644558ad)
(br 86
(k 1 1 0xcb)
(br 95
(k 7 25 0xb32849284598a2ac2cc9e86495b494ab848a6e29c314bd0af51430c5b86195e2ac8348c22c494ab35c978b0a8e24a8e8649595b425c9793632d0503993f0c228d051962f44692f2f65349ba921922f4c70b191d12226d053545c86052552c5d8e1)
(k 8 31 0x6516229228a529422769e8c3414284711c20c3156474969375249a88d10e4e4488e125ca68cf32c9f86d11d0284ab2e25150527a48ca50ab3344b8911324e44d4c325e2dc6a89b2cc3b8618618bb1322ac1562355b2849f852822c22d3d136528451221fc4b8a18ea2964e8732fa4d4ac8488a78a9a962acae94a1cd2501894a27a4587f13a25c2286f0e627a2895926a208a49912640fa508e2618509022a6668c89765986590e828a796e2a4d711d2f432cb90618bd25c63817a14a598c712e2644d8549929d8a9a464093f1461665b93d0b30bb4eca491d136488919aa17a3892f0122c8a465b57111e1bc5b87324e5744d93b038a464744d94358c4fd7f1ae2ec16e9f9060deb38a993f1ae474939812ce4ed4b0730714ec648bb3029284188e11623a2d8a915312c6b8c91761886494323a22c5d8d73022083899610e17a32c971761dc5b8d7524c3123286334528cb0669520a44c8b7524a1414c5)))))
(k 1 0 0x0))))
(br 94
(br 160
(k 1 0 0x0)
(br 143
(br 112
(k 1 0 0x0)
(br 103
(k 1 0 0x0)
(br 176
(k 6 19 0xc31352ac5997e2a29b96d14a2dca38bb296314a294924e1762b6ac94526a9d8ac9254b42929294520430cb1)
(br 88
(k 6 20 0x12510a2a49992704b10e538468d62744888f0a9a8e5b45c898a6649c6452b25a618368852d25449c87511e5681ea9a25c2e45909d25a25c9b9664151d0ab35430c95)
(br 142
(br 64
(k 6 19 0x16d53c48d05292a883b976224278c90c9246438a5b0a62811e8298a0ee6196d12332496889292ac829d234ac3244ba722349b8b892b292558a3)
(br 107
(k 7 23 0x26204acab16e98a963144b4d29850e23155924a3c84bd2b5249c82254b5a4256558c71164946b1490b8aa6262264c318e20c9faaa2a2a289598a4e49295906f156998289314d420cb72fc1665f8b7132224cd13121c1c44b5312ec2650513127251ca188d2665245693529e4ad3b0ad32407917e448972725ec668994cd37)
(br 95
(br 97
(k 7 21 0x9754425c9197262c544a48f64149685452352c4c45b44727e3885cab226a9c8194b90e21b49f87550c51c4c44ad515544c52d2b24e4828ae17235822d2321c4e45ca661515bd250970ca314db9a72a64cc388a9a46c886293128eb382b84c52321c95898a925a45154d1312ccc89672ac56527)
(k 8 24 0x4ac2887115e4943187b2862da0d54c42bca9aaa9593720a096a582897164451d430b34d42b44724a3242255924e4e4ab10e059a6228c710b70851aa5149a9372ac2ac6b12e5c8262354bb8af2e4ab05b9564898f22431c2bcab166b884b8c70af0e6558b31ec6459b0a294651d4b0b729e6d44b8c72e22642dc9115e224ab8b34ac0ab4dd312ae25ca38c727e2dc3d92b296225850ab3162dc9b99118e0dca794b30ad182e498959554a689d13f224b48c726a4382aa0355e55110a5589913a4dc6a8891c45794e1aa4d42a87530a52c59a7226e2ccc5153029c9faf250c5b98506351c65d372ac9c99316f27e5cd9130663c4b855946d59450ab31ccd935495230988a718e2dc938cd2aca78c525e32549))
(k 7 24 0x2dc0b952c9798618cbb845a7e1c4578a708b2dc186418f631d2308321c9c895a924dc0974c4a38c2ab21c4bf8a724a2b431c598a71724ac5644b8f625a46122c192f07b30c31c8b2725249b946266b384e5234ec48c4ec3553f2a64955111e09154d4b1161863089da924dc63a0a1221531cc6188f20cb38419aa4ec978c727252495976139274ac847976184c9))))
(k 7 19 0x5b8d724e246494969493160a2a184b30cbf0c30969869993728e35c939433145546b92728aa589197b19229c3d8b72964cc6b0d72a29d8618c2022c8730c218cd12535c2bc6d123194449272fc539472964ec6495618a4084489d8c3314bb))))))
(k 1 0 0x0)))
(br 99
(k 8 35 0x5445117613d4ec3a87114219c9b858a4619aaa883054c9504192354ca10d71eccb1521063082988327a54491ab21029386b89b1c4348c2a3a2c4b9956040a4a4b4348b123a528d724e284559764bc4c8b70544b8a3a1a46b8919462dca508eaa223caa9272c25d8c4a7a28448d2f10614248c9388325a4c8713146486697e8285da864e448c334bf14a6a81494f4b593f29e5f4b491d4144f4612aa51c2555924a0ba388a7a6a5c440a761cc9693930c314324d715a32c5ba561860fa30c5388b1561a45887927621c5b8a52e24d4928ad19691a623851f1712e4a08cf)
(br 143
(br 142
(br 89
(k 8 27 0x1863d8a28478a2a462466a8f60ee19c4b26e2a24c4388a728a4589192e628bd8bf49435830d450c21c4408a50c55c49b0c34e414b30c4d98aa1861861a465c86297613112352c2dd9130c5fca511249c5398314695854d232ce4cc3d9451022dc82898a6e50c9292d14e0de30cb92722952f1254d412354d2526a5ac4c92b1364bcbb96726e2dc338aca0a558ab85b8c88cd24e6192f26a2e440a562945d93720aa481ec95a9220a91a760bf4cc4c53b26a172958928f62964c85ca5a24a3e8b719a2ec9b88935c294628314aa8c324aa8981414488b91464dccb0ab20a6784bc9183ea4a49c558b72fc678b92c41ccad)
(k 8 26 0x918cd0a5324538890d517101d5310bab898a4d46686b1712444ac9ab0212319262906618892a415248c988b922cbb11a2c41722c4c307f26a2e53113208e5186714e28a10a1c49d1311d45147b136172519470652444388d0752c4479522245d8d52fc4fc58a4a27e9b824a1d471172184408649622345288f1aa224a92ac1312a44c549272172a88c5136224bf0c22049b8d51765b85c93133c5c44c8a51562dc5895118a5682fcb90970958752fd312762044488d2a4324a505ca622049288915a558549761025b93735c4ec9b8b70c525c5394f19e4fc999232f22c505))
(br 89
(br 112
(k 7 23 0x5549292333c4184f4cf0e24b4b09512d205720d490775c55313227a254b112e27e378928a719625c9195604ea9229ccf35448cbf0cf1492a44c8a72ec29454c3b8b12eca598d12e29c3aa5e49c564a89ad28a5c45259b1322c49784897e3345d858ac29a8558571aa4bca104bcab2453b)
(k 8 26 0x7d05f8cf14eaa92a5b4668990c309eaa656430c55871286514ac94f2aa659ae2c2668b719e35454d670a194f26a6b8bda4633caca7e1ae44aa21335442866b8a9151334a7aa62aa9785096e33c35d3f24e4ed250678a995665892ada1069989916e4bc6a93f2045446792325e354bb0bf2c416e6189b05d35c578619333342aca529627a1753b1762764c88107d2c46792213d3362b2b59861229d8cb153204494bb3142866b9272ce33c5b8b126a48d2d06196e32c0a29d89b25e244a187717e3344493704ed3d32c458971122864889b16e559ae03fa764dca19ae4081ae4f4999566595519a26c5789125e2fc6716716e29ca688125e5849b8671964ecc50a19ae3149904ecd72e2564418f65d8559aa33d49))
(k 8 32 0x7d32c678a511225e234a28a717e2ec1922994225a3e96f0bb1924fd371067089fae21562b8928cb30c26a514a19372964b4c90c61dc3789925e4fc384ab17e5645288916e33c9d1aaa4897ad212e1f4448e22c4292708524832c250c9d92f0e10cf525471469a8d5058471162aa98629c0ab2a44d458d4930c4497e28ca394b1aa2949d9221069689a9764a870848ab2033a9217e488524c92de3e8d53845187090653425ca68cb284385270c929ca90479c25d854ad226ea594316e2c4a88a69470bb4d53b13b5853d09e841a926189d9766284881522c49e8a130c29e56495244bf0cb3849b870a765145387099e2dc5d8c94d43e8890e1294668c548c6f4294cb07150c264bb0a51849f92f17e6b82a24cc950cf5844889925e22c668c94d42ec1ec5d85d9066587709521c2b89904b9426487094e3346a52f1aa1524893f5242ec2087735c5881964a93b28a22c648cd4d52318a2dc81)))
(br 146
(k 8 31 0x25d3913e4cd532da4bcc49271ae29ca09810cd28e20c9195b24e5f44289730233ca08a71ae0a9a8e9a92732c32cab92d106b785491627c38889176558679355e433c3e8bb19a58848ca9a7e9b84cc578bb11635cad95f5243892326eac856ca111235cc596f2923245d8cd54428429d3f5840ae15133d5316224c4fa6e0fa5385f5372aab689516160404894a2a5530f2554d49390de57c3889b1569bab213724c9716150422457c53a729d89b8a58aaab248c4995b54cc68ac97650427a9ba7225c539332de6589d83e8cd33c4dd3913f5043d89f12e2ec8f15f13929d4913913e2ad27055a925452f2cc524598930ab0b348d352be504938752c21f4bf0910f632caf85299e55c938a70a12ec1bc4a84894a5883ca8e35c2cc9f03d9422ccbf0a3a6662c4487d25ea482cd532ce334479492c22ec4094713e4bc8b04faa64dc4d96114a428509925bc73)
(k 7 24 0x548a13225fc388b10ea2345294f26e1f44e8d5106224b08bb09d1512724a84597625c2eca12cc4f4254cf29c54c9a94f334648cc84e8a119a214529612ee2ec9b8a94d46494732c1a43d92f11a3546689128e5649f89a99e32481))))))))))))))
(br 142
(k 1 0 0x0)
(br 138
(k 1 0 0x0)
(br 112
(br 130
(br 141
(br 107
(br 134
(br 176
(k 8 36 0x4484c94b29e514a494d11a564851065bc3d88f19641c3c8290833046985b0fe1d448c48c772bc234810ab33c30ca308326c27e23cad9824f85148d09a996494b11562644947512233c710cb156264410c10bb2ac5791628e28cc09130de4fc3d844c8925a6096b24626c4381c4cb2ac32c8b03f89f27e23c6d13628cc32741862fc1cc9f2c43184299e26c448a389d28c27c8d01b4b11061e4478cf112428a32ec4088b1f42bca489b11e4d4458c318226a3288b946648428ab0ba1d4929350fa3245911730641c4c95b18251ccb8979561b44097712f1e426a978e617e91891ac626c48d93051956b5857a96246a98b78c61461324bcab2ec27c5f90e2de2248386d1272ac4d8bb30cc5)
(br 164
(k 8 22 0x11e11e5c81b4ad8e64946754b2a24a852cc92642541ccbf0f4352b794b28eb4828c4db02918254b1172308b792332c224bb04bd4d15e32c9524a19c38847976678a38a695e0da6184a9621dc6584093519267867a462ac4d93a0a330c3244093d26a9795316f264c195b15b2aca39230a32ec48ccb3140ceb996d0ab53ca59172c655c225472b228eb7826444a5e33c4bd47226564b291729e0cec997e16b224c99595142fd5114f28a5f4489a92e62aea88bcac65652308b2e6ad8a38beb0228e898d32b256d3f0c198633d37147099544baa4a12f2fc4589513e34c67936428399252ca60c4f9472965bd07)
(br 168
(k 8 23 0x9e86184a88148c41a4e1329294b027e6192a5888227c48ccb13f51c698cf0c309932d370bf2242c43b94514622c448812ec13e0e65788b13609f1bc1b5232346055312328d3d28e4941b457a7e2f2c6826d4726e428919470af2fd451170ca2bc26c770526a42088b2ecc105792317e22cc12b628c3058916296828cbf15e32c968cf3021cc1624294525a204bb2ac26c29aa39232c45596b1a609f1bc919860f66789b93f19452c8915e4e8c794722e67c5197f2a62bc25442a4655c2553f02090a6784a922136a5852c9d2242fe4c9769a80de2fc4f89b08a51c27d453049294b06d1f426c51b1222c6586710a2ac9525a2c85d84fca348ca98811161565787326e1863f85589627e4e94712317e4d84389a946a58a5a9e146b781384b07320428d4727cc5)
(k 7 19 0x28a382624b68750cf64d2b0a6af2614a598d15e4fcb2a4e48c5cc9f98556c2e47d067a6eb78958c92b61dcc297520e2fd2515b19e2fcc093f4d412a31a518af2ca9396f0991f45e5810929e82655311a30c3b89b19e4f4bb1234b414d4f4c33125945785daee176a988d1270b42ec9b13715e39883a9608752d470af5bc52cc094d2ea3029292d27cc5))))
(br 139
(br 158
(br 74
(k 8 22 0x449461ec5650714f48cc313a09f32caf04ca4e5e4588aca0e5c4a497e1122bc5fa822964dc918672b2274b799e2b23026285793252852ca31675e4588cb15e33c2d89d14ab480f559112274508529232d22fd491250d42fd45162ce85189296b25e53ca893f0b129eb78b622c2c49905b51416d9300caa25641e8572bc2bc6d00e9461bd370a32de648658a352c184e08592942c46494149c27c379a9274c10a798220e11a1fc50c57082608b62742749299e19e228a290e17e4bcc90a5996628c2a6e192618b396b14a50c605532d29182c92512332d2718d56539)
(k 8 23 0x26a48c2465787315304195e529166585d91e11a8387d1234dc294a312221c3d84088b176634bf04494a698294cb27c2246789f0de23c3288327409d2249398927227c27ca10d25799214a2c8578a4822ca54d4a315b1b4c98990ad9465f89284354c56d0709f2044e4ada4615e338c794f28e13c9795b13e658578439325d85d93910232c6331413e5f8790c65c4368cf0a32841e4c91766189c8d324a2643693f0f65ac9193515e164294bb14230c5f9621461964e8bb0af1b49c9410622fcd68a50810da2244e86313e2fc5198a2c4c1))
(br 150
(k 7 17 0x61429eac9510a11852942ed350bb544b5ac2ad8b7a7226ab48b695b59c4e52b16d4dc30c6587333c315230cf116176529930a527c2a6418a31a65ad4b2d209d2247305099e9c85d8b10d34e54707b48d4905186795b0f6b194a34c6195117e272919654944dc5c44fac2504929452d2564c1)
(br 182
(k 7 22 0x2e45886b5512542c22bd992866144a82cb02134a505292aa083e8ba928ada6a1c4545792e25a44d4b7a9210a6348d0b928ea2818c418a50f609451a4a314bc895b4a5c4a49410ba2342944d4a493f2a24dcb994f21462aea14a215450e6508529350a55152f)
(k 8 29 0x2948392f2465acad83292314a2543c8712d656cc5135272a285cade11eb292b2ea22425569141027cb914ac29454e4cc8438c52ca4a8b3a4e13e448a2a5e544114a08950ca5dcb187128a2824488514549cb49512744e5750af176294bc8da48c315351351353155b634254314578812743a89c9165a4319751391b45d13912a1b4218a8a6a3b8b593518509d294b59352b65158d19248c3b86d2a2d68658a31862c4ba8772841ec32ccf2461724485c94a162958d310232448cc30b791a62a9228e48ca89856442245acb911630c918811f49284a80f6a497e5cca786319222cb08cb4e4408591391b4bc93726a13a6285dc810de2646495e15e678275392942a652976224194c11075157d))))
(br 149
(k 8 29 0x15e628558b797e26cb39930de978c10fe50c6988394f1832fcd58c127e4bc3243fade618c187f15ea9817ca314a304a9a8e0bf1fc10cab15e678ab84796f28e225532725a49f9631221490aaa693f2de62cb90428da2443898b12ac68469321f451d2d12d28c2149b0518865f852a7a19e4e8272a6a92494c90a114a8385187b2bc2865288d0cf2e45f8af13228cc10a516f112294368c10c6978bb3145bc6f0bb0bb112558e64582e418d070de4f4928c922c304c513221428e4597e0c63d8648a398a264428fe0e65884e8c52ac50c5b04e9924d49f87326e49cb795e0c24d41825289a9122c45c89f8a55243990751cb98850628aea58b7a721023d94618317953ccf8ab2964d4b787354d6314709f92a92847a926983984fc5f26a2e4b692d11a1f43a9462de698a130c9f)
(k 8 29 0x17e29218a4693d0755cc4289e8f6518628c628e298b98fa12c2fc6d32618a4955313d2a657829942182588928a30f65c8134c92ac14ccf13928a6ac6995b50c27a5187f30c27a518d31864e84e86294a28e9f94329254c4b4610e625e9c83144f1b432c52942093ab69797728627a3f8f61461c44c87b1869285299e0c52da528ea0cd86d15e2c5512464bd2714d4dcbe97328a5c4b49132820bf25e63c928af05960c3f8588d629460c9f49ca994715133c49d414f49c89c9721530cf55cbe95130617ea38a52fe59c33d2326ec09132b2224a2a9217e3146102bd3d6154b0ac8e652d770cd87b29660cc2a925dc9f95b2b2b68ab947292a192a13625e4e45652713e4dca394327ea685ca820bf11226aa22a2cb8a50cb32e0a8aae2d6a384aa5ea69432264fcbf112194528da050b024e4938da5645299d0b2b090a2ed35))))
(br 103
(br 134
(br 176
(k 8 32 0x2ec11e5d84949590a1f4b888d0e216c3a9420ea4e87b15e10a234c11dc4ad4f1470d215c6187b0e25bcaf92f29e1f43a8af13a23866492923214b78bbaae5fc6187b15eb18509960bf196a38a11a62343d93e28e284c9051d454ac9e8c924a83817c850de1a4448790b61ac698c30ee1fc558c92261163d93d2f213eb78534a11573248397913e16c6991e13e3a8468fa176498710e62bc4e89a92532c671a509f2c45d88d13a41c5790e05d88b28e928052de41c1483b1252fca785f0b61ec2144f284698931431866585d95e1ccbc87108d1f44ac9d0cb126608b79928b8a38176a3897992478a2a0e6689f22e32cb3)
(br 164
(br 100
(k 5 16 0x3da4a1161fc598ba1c44942e93741c33892996302a696f1251bc41caf0952ac284bb07f27c32c9d)
(k 8 34 0x2f81768b90a0a124a1bcb29691122ac4994d13e13cbb0bb4fc2ed6b51cbf0855cca78af0234f45985997313e0a127cbf08553c15246a7a6a8548b191725e62c22c871aa196398930572acbb15e4f49b94f55c5d42c4509aab885485f817cbb2e48706e1dca28570b928a53c9fa6e30c558b589f0dda8e28e5f93d25a2240993715111c46976284d532626ec08b28735c49b0a917315615222c3e8b312632cbf0ae30cbb0bb1165086aa6e1969e94f15e2e8a3839854a8e6a85d15e22ca292a08508521c3a9372ec259711865345585594527a4b49787f26e734a108b87527e5d8612e253ca68631165c89f0b6152698b312a47897869c929561fc278429162041d8632f624cac8429121bc9fa8e0a390a34c4495232c8727a1764f9711862cc8b8af19c19c4f93a0bf2ca11c8b937081224bc8b309b354439760923a8930752a4a789d15e668b78730c2334711351174bc7b027a6e2de3a9ad24a48d07))
(br 78
(k 2 2 0x51c9f)
(br 168
(k 8 25 0x9f88f4942ac8525a23444ccb1624d4a193713628e5bc588508ab2a446858af2166448589a64f84a96f30429a5b54734a15cc782149b30a4f44fa6e2bc11e50b6221c27e928872a458c579851826a49ea2e2a630c4f84d91a21c234b113327aabaf211a23c4d86719663c2485d06a1944589315e21cbc8449523a8290b10852847d1660a993627c5897f51c6596f30a55cb995b17e45c9e88d1564fcd50d51964dc3385d27a23c2485125a24c4083f9452b65cc479850da2aca698d3522b63e92d27a508c1644bb017cc30ae5cca11825c42ec9f19732cc29070f628e5884f91a29a5f81cc954f42ec7d29e4b45902c48522e10a9b87930a5e43e89311230c4397653c598d51361a43a82eae241c19ca915e1eccd)
(k 8 30 0x479424689b90a5d85dad257c838ba851ca125a9ba4a63455d8114d64c2145c89545ca793f09baf2a28af06a97e2ac9688d1841729292d1cc2cc398af08658c4d8ab0cb2ed3d13715e54c4ad0710e2ccad8a125a57c235472da5acb78d519610a92913095a8a2858112528e13c339132d22bc8392b50c4dd4f27e3161b42352b4f42144d8fa26e096a382ea7a2bc952a426c2ec9695b28a4f4c5a8e57c4a8a3a7e5c4a79070e29184a857a6e9a8968c30a13549f847a8a2bc3d8ad90a1429a99a26e26c5495324a27c51d7531a48c57866a6a2ecc9)))))
(br 92
(br 150
(k 7 22 0x54824c8705fa921343c94b51c958a397717329e59a6610e292a3a4a2929b9aa152c288b8fa06a45c9591e2923d8c11172bc4dca3a720f622c438c15849a85d8a0847a922c44689f1361662394d08b4d450a8e2921fd3708f4e4ab833a561662ed17182528a49472ee53ca685d16626c699571491ec3283ea5623e579330623049d)
(br 78
(k 7 22 0xc127c41cb30b31ec44c7d0a109e4a83911710e5843e9a627253cc298f2d634c9a952272b189aaae26a32812651c33a720e69a89cb1e5aca6b3a0a64f9711356348f89aa5e5dc34c87246292abaa64fc2d6bc94726a26a4e54d0c34dc534b31855bc3a8a94ac1d441d172ae096228a913513c1e96b0212723389513513545d8d1351ec1525244a87f1a6a389b214114c127e534304838a392a4dca48a94ad41)
(br 206
(k 6 17 0x51c9f2e26a44d9522542e9695249a92510a135292268bba8217446a9a26ac681ed354e42c64694709619cb88bcb0a1542e8b5a5e0f4505252464d517)
(k 8 29 0xa296b14244cb195b23e55ca395f2ea1074ac27d4924658c4094709ba56514a39634e41f43d095a6ec989b9473262148d53428a958ea07a10a2cb520b5a82a687516648c409752d26159105c57931a1f4599170ea6a4ca96530a5052b56455cba9474fc09a20e20e4f9172e6272b292f10e55c8fb1a1cc27c8b9b55141291a1f4534851665d4a4ac21070ce958490ea5842bd171745482f21c52b524ad93310e634126c08a2845a0e528c2b1a326b584f90ea0852863d2b504b0aa628213e1754dcbb29655c8d4fc25627e4ac838d52a44a98d30a4dd41073134d8895ac232c8b871182535471495a41fca298d2cc5044ad3712b41c608710f45344a8ba2f258481046a6eac9a95b41522b251d4d4ac9f81f455a56a49170ea0fab097513e4e4c6a4a1574acac93729631a4f8a98ba0ba9c82697649535))))
(br 146
(br 139
(k 8 25 0x9e83e852966152284588aca7232c2957d1b45d8c10a3ada6a82502c8a90ce4a8910e21e8ac82556d5049a97e17d28e205591744ad576041f57516d66455cad9652c6c682c4c696d32d611592ee58c294b34b41571aa56c5da7a4e4b0975604b192d1630b11b46483d26a50c2e94aa482f26a87b1965dc5d97534230d6d2b24e449889095284648c115e2b25dc5d96d4f5510508ce142959430b32442ccc918b24c19cc3014966398499760e21cc4896213923c498bb294284af33427c368c92c21c43a8810bf1761bc9199d272324a10573346987b05dada3f89316d294084668a90fa25448939292588b6b1a30485)
(br 149
(k 7 19 0xb309b0fe2cc2845b162534ab859ac21366187106d30457a6e2ae338bf0649262fc23ca11612ccab94316f54c27d3315729a3052d51c2cc1869b8fe34c4586715e2fc5714706694151d815245b42cc618af604338c90813045358d1490ce2fd791811742fcd50910b11f4cd07f12a388335592924485283499a4f5610a510a166b7a7227a0fa9c859a96334214bf12615e618a928507)
(br 154
(k 7 23 0xda214912962a4be9752da0da55d411615fc2a55127e2a25b58d17715212a6193f2fe2e89e8b129212219c278611362245d85f8a521458cc0aee5f4388450912c4215611b427d510baa384f8329762149f8712a22443d0ac89a152a89922c25644a8ea1661c4428bf33451d39)
(br 155
(k 3 6 0x2ec57d392825dc648af)
(br 171
(k 5 12 0xa396314a2b2669411964b458c64a7a59458c324cd10a565511515dc2456d)
(br 159
(k 7 24 0xbf93906aada17e4297f2b62245297d27a0d56042e95110aa4a8e14b545970b110a1664399a10a3347116b1ec26cc11862bc4e45708514d544c59a732e2942ad3915e30c3d8ce0cd176479390e230c5787532e3045084390ab0854d473241aa598bb13e176214c927a2943249515e305770bb04295351c6a8af14a0daba83d1473341b58d0a165c3d8c15b46354d27252541)
(k 8 31 0x4593d1475043f91e57c2957d25a1dc5789699628e6a8968ea087354bb0951aa33883811e5296212aa082c6549766a8d29411d4a8a8e20e3d8a39512ca5cc9c97f2463388f9920cd162634a596b12a5fcb295b2a25b4bb9b751c3894d0bb1473553315e3326487b0a8991292674b29874f4b997f0ea122ba8d541c41c9e9755e451d6103a8f60f61c4910ce1dc438529a632cc692d1aa9c81c85595b3120f43e8cb2962bc5d8953325288f8ea0726a8839261ec9ca8236e07d23ccc84f2a22ec668a49aaa387b2de61c2ba26a985bc66a92544ad98b226564c69772da534c294157cb303984a8af41c5887d17647cb30b33542b854c2548f8e6599750da5b4a197721c2cc7708f9129693e19250c85)))))))
(br 158
(br 74
(k 8 27 0x11726e5440e25983d99255c4d9071cc1cccb27e16633a6494515ea5852c39a0e45c6993f13a24c618ab26a2bc658ba2961451c50713a634d888f29a9584fc9b94513c8b94b3540f419c732ae564a78c958c41c116564b31cca5a8e04792224c559372ee51c54c839172d26485147b4bc6a8ba0ba618b111a2bc2a62e93315e0349a85532c4ac6493516226c9d0d21f42c83246a8648d519cab937196034348410aac496311e754d28590fa274d88af26aa886d2a427c51cbbade302548732ae4dc578959222944784f9965448b9355044acb79820de10752497966142c68839361dce395b14551cc1845cc928e6984893a142618a49170b31ec469432a6354da84b2c4142c689d2c671ca38ce28e2451302a91e528ab0672bc51c16458a0e2342a8ab07a2744d8d510719c5795232e18152caca2e9583989b30412b1fc2f9c52a22a44e93f0e623cb312b3053708d32d39)
(br 96
(k 4 12 0x13632ca796322612c398c9122164458d5)
(br 82
(k 7 19 0x1520b30fa4b5492ae1668386d23c2a5410ae2ac468b115e2ec6042345d0670c945ca131a0924f85da8a292b481249b85f10e5d8c913e63460c811564485d8a119227c351431529c8a4957272a69961624e49b03e9529f81749c8a123d2b)
(k 8 25 0x22e2bc618274672562ac4d93713e1c4274bba961969c83f09f1865645586f0ba398c910e598591472342562262449d2cc2a48d09c95243833a8e1ac51c8392626c0da548b215e2ccab0b352c56c578d50e293a2bc559570c6a484e952458152339664e47d03d95e2588f9960fa4f8838cb324a1025e9c9920de509592820d44889f2a4388c30b22ac4091e07d1432468b9610da6344f99626e9f850a724aca68a49662ac43847936244649760e22464e84591a32c2849f15258827c459420f49990709f22e2ec43822d490cb4e45d93f2a451d13019ca11029c8e24685590722e27cb308b8fa694b085b2f2534898870b21b44989b1561c4598e6324bf0a5a9a58535))))
(br 164
(br 80
(br 131
(k 6 21 0x1732fc598b126e30c2a4598422bc19c6f28e6689cab617d2be9c96b2ca51caba9e1fc4a86ad390ea2446494328e23c5893a19a44895ab227c4ac5898313e51cb288f10a234ada9a1524ad41)
(k 8 23 0x3e8ab13527e0ce21c8b2465f86b1261523d8a51661661d44a91f13a12c4886710a6a827c9c90e254b113519a5044d56d29a4b49f8d514a2c55709997e514498528be0dc4f89b12d2cc3f94b1924e52b09f2ae6189a89aa8227cc38c328a4b42788732c1ec4a88f0c925a53d5710232c1fcbf0b34fc6184593e16ca08ae25650c918a510252c388952c61526495e09f3543b8a527213e9f8851224ac33a428b31965485499a23d370969161d44984295227c0721dcb30be27c2184f10a1bc2593f1263d8c309f11a30c9699615230c8f0b5a6a214648ce29419a4589f2c42a43d84f0fe578588bf26e48cbe84f19624c9f8c315ea1a2e22e0da6688b830c2bada0c61743286f0d69b89a4281346691e338618762bc4ac9b97d19a5149685d17c27c5799644c32c2343e90a5488b87d2ccbb))
(k 8 30 0x8391712223c27cc308712b06f334245930da2a64e8a9ade0e68b96506f15c2454b16f0da3a8489864783392b35451c711171ec12266a0e11e4fc9f2cc0a932c8ba5a4bc5793f12f4d44f94125623c4885999a534559760a9244a38931762ac3889f19641c428d52fc20e598350fa28ea6992006e135071aa4dc30b0219c4883e91e19226c589370c22ac85196294bc84eb069cafa4ac5e4b989b14f0b351c9ba7213a8389ca562244d46115f0dacc837ade09b51d3f53451c23e41c8b5348b9372a2b189b93544c274534a583d93726c9a8bea2e9c9896142964d4b315e32c5d0d3166b2864ab20da14d2fc850e245ca58a95b41369591a13f53445c8514d1aa69c9f92f26ab484daae32c2154716d1d5410598a92ae4d4b59630af4ad9d1925644493f2e65b4528bf51495))
(k 7 24 0x5b48509a8b18da54c850a290a6344098560423c9320e4f89593752c26e4fade17410a36a2e2563e84fa720cb0c630d174b49188bafa44c45c9c87f1224fc9594d13952cb308389c996598c927428a8394710e1dccc98536a68ca894d2864bc9f8a3ada56ca092325a2569a83b26e44ccd))))))
(br 95
(br 139
(br 102
(k 7 25 0x991522c65145c5a32fe51c6f15e12259859b721321bcc91512b6514b88c925e0fd3501fa6a628a095125e54cc19452e69c830d3550c51cd1848966b68d1aca1120891bcbb5e428c26428cc54d4368af0de2a47506d53c9583783793f49462a0e15e15b4d4a32e25158d08b1261f4448bb0ee4281ec448a39161b46192b1661d4468519765b4628c90b34d43ea92052548b20bb51c49cb327e4d41a45da4a2bc2ed6525e5e4838979924ad0d)
(br 106
(k 7 28 0x4349f9732862346296d0b352483896ab663c5257d2ea17652523058d2d2ecb6ad2176b88a49431ccbc8bca5e24e2794f05ca5aa28b88bb16627c93a7a18458c850929491254b54710a4bd41092a824f52b13d2f253c629452d252468c5242f8992564953d2cc59ca192748c1f4bb2c614948c93a5a292bf8588da1424b45d8c12fe28c8d1962e539)
(br 98
(k 7 20 0x14648985095164a4a72126a38a3ab62721f44486d3249584a81b8b260824492896afa5253907b28cb30a3092a72b089592a5789389ca4a56c459492b250d3513913222c438c20c920e4e43d10226451cc11163028692b08b60c2a2c0ab65044682d89a1163e92d27c13e60923112126598a10932bc439760992ed6d)
(br 156
(k 8 27 0x21b4610e2c8838c785e21c0da3f8a32f25a4648d31072a428c3d1a32cc4acaf13e3461654705924c60c524932565a46189f0ae50c378af29e264b125427ccb4f43a9350c90e22925090a1231b56103fa9296824c3792f0fe1742587b19229e2b92a1664c883946234b183795e09f4f4cb1761d4b09820852c2be9075fc04d0c92cc27c590b31ec51a7a4a93525a2142086501649187f2564949513e5a483a7a5883299613d27c918b30822449a93211a578bb0ea5fcb0b1a17928e28a838851422a491949234b9)
(br 66
(k 7 20 0x25617c4994328aa3834c6d0be0871b54729e30d3f0f6316c18a3ac621abc85d89f24a24aa39072561c48905d99b27e12aa3a1a1765c8c348c27e49c1e8fa4d49792328a2e55b14525e4ac50d4730449c9595b1824949a9412dace82ed3f13e4ac28e95a0e49c6089fa8256c8d008127d91544b2a1a25449d790c1224978592b64d4b49590e2504434b9634664c9)
(k 8 25 0x2440e64399249ca39b1102304368930838e64f8a38ae1523086095e141304b14f428a3986d3625449f92716227ca101c43788b32458a7a27c990459762c24081f4bb11217ca91623042249f06091224cbca8225eb6907045a0e95840b1a28e5ac4397127e48c578b1152544a492a468594918593122653d5f41324892f16606f264c925a1246096109312a4f85497618524627c8d10e1f4b49071926596d434674324994d41234b48691a5e4a79471925a459847a7e28aa1846a5669412a86a4e25aa09351493122e8711823a83d8bb08923c518398e218525ab08430b228c869824d4b913d24e2c49f949152634565792c643449d510bd9432a648d4716d58c4349eaa23983989fa4e184d292b1d4564c91635f525))))))
(br 131
(br 134
(k 7 14 0x5b5250a393e9f9591532b2a28af8f628a9384ad3f30c4ccc913350c56424d2b0b22c4b089593e9e82a4102c089314667c5493f27c6696528a99a921aa534c59792de5f43a8c0951494524ac8cb1623046a88d4f4a296128651d23)
(br 149
(k 7 30 0x4a823d3d23e2cc579451325845883d0ca224b68b90ea3146a88d08d1f4c318b51c4088b0d30d330c5787b1669f81095216d23c61c9c95330a5c45c94902f96751c9c95325425b0212660cc328a27246899b262a411aafa4e4f830cb315e0ea5193f095204a288b0dc47c60ca394111a1841cd3d0ce4f8618de30693854cb35bc214c991630254d4518328a49d391334fc4d0c31532bcb686b0af47c3f84aa8e204428a95ac2a4cd)
(k 8 24 0xa384e5492cc51c102629251664f8b92922bc30c730a393f2cc3087f10a50c57992a98a9ad618117d4cc629972f21d4bf9614e461a4606291f244c32821d4be93328eb784fa4e16616649449563604b7971172b684fc7d125033819d3948c6d282224928654f43e8a991e4a87517227ca909f90e0a948cac94127e49caf92505a47cb31725843784a8fa2ae504b09490662e45185f09615ca6a8e145172a3ada12a3a8a48b9246428ba08b24e4f9232d6214d50a98810ba30c37952634259832be534939630f648cb591a28a2de56d390b315e9994311e0c9494890b322c24a5996551c25823ea49422c89c92726622d792da1d4494c533409f4e46194328a9f93308509f11e9caa660c525231275ac93)))
(br 147
(br 134
(k 8 26 0xa1a4628621cab8db9232865d8691624d42c843b46a38d314760ca797b09ea46b38588bb11a4882355112a355710a7a8e2a2929691d42f255a5612248c7b04532451cb294f2565155f04a848a4aa3895b0232cd68b90f64fc9f04895f15e264bf8751675145354f2864ac264a893528660d692ca4a8afa262e45352530c978494bfa7e65cdf9711765e4b195916551cab9832464bc9694f28632c468bc8cb2d668c619470cb48d450644992148992d2de6246487d5a432d3d12b1a630ca199d2d260c9196325e5146497153561)
(k 8 30 0xa38649654f44f425442992204bf8bb28e28e58c9f97f2f65ccbe9672d22ac9f1621d53528628ea28b5844a8ea089e84fa9a5a4428fa0489474d4955c453583027aa3b0a65c27d5b2fe5cca79434fcb386293530caf99d306214bca7228e1252c6a393d0fa272d697b2ce12c6193e2ac51d830ea5c56111a4b44fc478a33340c6a82929a331658cb3a9a18a34cd19932e65bcb09635e46495729e4d4494a0ab250c306b0943282a39712d23469c9450379862bc6084a88f1764985590262c30cc50a392a4949a9672c662c9c93e09f495614f4bf823d474b457c24d473352b13d0952de5e49c95b28e59a4603faa24a91314726a19a62ab655ca0862b3a0bb2ccd513d594a288511a18a9694f4bc27a1124a9231624bc2c8a10b30a899a928da57c4fa7e0bc99a92a6a6744e4ac9230ea2ecc195f13ebe92d10a54851c952722349f99d097a9a2e9252464b4b9))
(br 143
(k 8 24 0xb31762be07a3983d8d52cc2b96f1a64f89a8ee09513e324b0966b89832d61132ec890c9166378254b32a458d5b0c0ace1dc24466966559410910370fe3342d8af21ca09a70b3324c30cd1352a6324a09712555706156d326b38ac85592f55d4d1492b21f45492d2e45b4428c927ca0a5616159c5498765c192ab96729a0b29a96111a5041b84711615c5d87725618637861b1e27d3f16715327c428b928257cc100872546d6045da7e5345042a53d2cc9688d0a2152509610b3314d284aa6a12a2cc608c54ac2cc4f93511e34c3048d152398b90559aa15c4391318a1cc8914111a44c2c4b598327e44ca09534d443945172428898b333547)
(br 159
(br 163
(k 8 24 0x136292504b295b04e11a3349b12574ce19264d49c8598c094511d231a612b3543f97b2b623c4596519a28454896096b585249188510d4cc5c9262a4d187f11e13e69b3609f2cc3a88f0b61845488d10a4cc6996224608e5193919a1fccd8bb2d634c13a5e12a4955315326631427d250bb4ac62c9506a92623c979661263f8a3095166cd84da462b82149b04612c670c793311ec090d17648c59811c5f2a4234852de34626ccd09f12c4cd4d046558b69531254cc698590e22845c92312a0b609f5b4bea6648c9cb0221a9e812c9f24646842a6a23c16d494852b24e49e88d16605b1b48f2a42ec5999a2c2544a08d519a56d45099224870325253342ca292589512fe6346acb6a4a54c2c8cd214648b32b28682c92a2e49e84d8a33142ca55d4933654cad98d2e24e4a09aa12f4349e91a2a24e43a8b910a5844694130513)
(k 8 32 0x3245cc4688530a5846698d172494a195b4e4a794515f25e17d604a90a934c4998531a534b694514f584a1ace0954e44992f54c17659c6695f2a61ecd58a30de978c3126868899492b6ab856cb2ad654ca1ab228a604b88952ae56535059976186d5a56176166b3812cbb31653c379a624c518c327c565230b88649714bcb696531e35448cbe90a5654936654c48ca9b362e23b85ec872a6a699724a4d49595f4cca082466ac499730fa9c8bb0b32645185b18263cb49531aa9e9853220924e4598c1324bf8850a7a926697d29a27c4bd6d2262ceb089c8ad96666cc795322627d25044ca188d2b25d92321ca685b16630cafa1aa88a78c924a5356f))
(k 8 36 0x9c8af2cc918cb2de5a4953229e89c82556916959c6a8851722ce3e97511a334d59832a25fd810a15145bda10a12a421d6b19322460c19ac08d511a654bf92d19d235241752d2c09933065fc44b0e594918cd10a5bd0d13d0cb434370a4aceb68cb91e1668984283f9665bd6114d0a68d5434b6ace4e41326288f2cc5a5132ec5b4dbab630415148cb688f524a796f28a594bc84aa7a44c4d55b18263448d6155c18a59853c11d4d2be0dcd98a361d3308734c64dab06760c5356f11223cad8c127c59c4f4c98cd306a6860a72958868b92de5a4699131694f46688724654c9689516f04c98a1bc5a4952cc22c8929e23406d4d4b392b14653d4d214a892d0b33342ed2352434ca796f19660c5c945226304a9a722465446688925a27c5d88d2a42245993556d4702245bcb32dab4a924e44f8b932e2846699315756d41))))))
(br 131
(br 105
(k 7 33 0x1f45c8790da4cc24a52cb35b4b298d21ca2859b162721b84b0e65344289d11a1665197751c2552b15e2ee6487b09ea72244b797f1465c49588910a24c4685993a0870de599523251704f4b324a47d5328a1a4a09612da534368a3106244958b909615c3d8af11a4d8648b94342645c93d29a2344287b12212c8692b12658877043a9e51c549832ee47caf93324e658c10a917245cc3)
(br 134
(k 8 30 0x4f89127a694b697b09f54491a6e5a4b394b2ae1fc5c4af2be2e218a2cd4d2ca6dcab94b2be93861a8a13d13d5643d96d30ca7861a925145786b0fe0af4f4a295b48ca5ac62de65cab96b2be27a5248f16622d9b09e9232be52d2713d2bd8d16f0e6a98648b11722a491a8627a9f830c49a6e55c629672d253c4893f2de52ca9afe0b1aa256cbc8b130c5c8b32ae66cc6953296534a4a4a0855453313d24a334548b315e9582bc4e89e8a15bca88c11463064f885086334a496d2b6494659861464d87f5841bc5fc7f2de0dd47)
(k 8 27 0x1662bcab96d27a8b8b6a9e56c2593312660c64843aa65bc4f51f19958c4cc6695218c4dc51ca994529e13a5f45092527a1ad3945c4f51f26612651cb309ea2e5792727c0aba7a549b75248b94f27e56c1cc8ba7204693d28c1cc9d16224420c489664a8518ee13a2589b23c2a4388890fa584658c50da304599920629224388d10a2745185c9523385489f8c92c645c628cb0daad85716c1522ee524669668f93724a12c8b8cb24624a6493909524c2548f8c9314af04a94d05e5b48d09a2644886d13a494a889fab6214be8c908d2a49e88b9960952e49e94214257854c93314192628ae13f4e457c732cc9f30c28e27ca796f15259859a722bc9392310a2347f)))
(br 87
(br 105
(k 6 22 0xa527cc19390d64ac5da2e0952cc2ed1721c27c6586532e20c4893f13a8f897aae0bb23e57ccb49c534b10890a2912a499213d45c8687123e4e48d065a2e9288f0872e44cc5c8a5122494479571623d83393622e498c3)
(br 77
(k 2 2 0x3352f)
(br 101
(k 8 24 0x2924d45d88d11e3382cc9f24e4389aa6e22c3787718255ca187321a28c2ed23044976324bb82ed372ce33439a6a5bc3b8bba1a55c4a83b95212d435274bc246939062a624e55ac624e27c8f8890ee234598cd04d5590ca8f92a2a46098627a4dcc1a7213a142494a50c92cc4a8c11410bc3b8a98b10c325ee285988b5044a88d27a18148ca2b0624665c2f0c5304b484693e06d194c91729c85886b0de4184585293e1dc478951061d45488d19a0bc8912f1322e22845c47705714ca292f29414c4b17218a8685298223c294a905327c4f5692ed17)
(k 8 27 0x8d0ee05591ab798311711723cbb2840dd350713241066293a03ba1a5092313a1cc4988329a66881116116528a6899266274529230e2978256369424a812a9a8391534fc448870de4bcd097d2d6204648c519a294339428f80bc9d2a4275690418c51921bc668870fe0c5123274b78991ed270938f6979864dc4089c86494910e47ca08a925e16c9c8833344091e0a607e21d2f2942649526608f15220c3794d282584919390f2204cd2ce3226289914a274930c327cb31720b908d11248c2387309617c359770ee0ae5289f314af8c90ca1bc558c32ec31424cb90be18a928ab0b31d52711e1c447c24c9f0ea4a82acc522e1c44a8c94bcc108b89f292334979121ec2552311e304a3))))
(br 61
(k 4 14 0x59c6097f24a4344293910e24c4788faee32454927)
(br 143
(k 8 31 0x670912243b8ab2eca99854d4c192f0e2514a0851162a692d27a2cc4e8b906f25649cd504a966584c115325649cb188f19218c508a6a6aa381b4bb32617c2591a1764d44393728e3242f95b0c92ccc512b0ee4dc598672942949396714714b0852948754c18a4f53530c2cd371530c32cd490b310e99859ac614ac194f182658338bb0bb294a906a9762cc3786199210e30c8d1270de2d831916192b986295627495843a665253f00cca99764d88306e23c3994f1662742b80ce598fa5bc5493527ebb8a392a304588598ee1472cca59673062a495a4e30cd3)
(k 8 23 0xc52243b8792ec608469721b424459a1a112304950752563889e8b61922e49d0c920c1765993207930c4e8c914a4784ac813544281f4bb2562cc6a84b4bb504a10830da22411a6088923c4a8a11923543786094616c548851622789f8b08c507d2cca52d2254418a90bb2e42548f1aab68ad96912a4bc5497312d5bcbc821cbb2cc1bc18aa385cb1a5bc4a896a4a56c4953d2942ccad892b1a24c3793713a2a442912152172b494324a56cac8871af2ec8b0611262e45d84b10a49cc112d27a24e4f49d4d54103253d172608bb2da279960938632ccd513d2745d97726a176868204d51122445d8fe17cac82cccb324c184b12619b51c2c25bd3d24a11c2f89329e254cb2565288d10a13a10228e3790d0be15cb096660c104931761d44288d096294c115230cd3))))))))
(br 147
(br 109
(k 1 0 0x0)
(br 134
(br 176
(br 89
(br 106
(k 7 32 0x95ab21e4b896325e224ae89f84acbb1262c43995f0f64b49d8ab0fe194ae88903d304bf32634d2529e52c51d3d09756c4ac4795f13d4bc9d89f3021f4a387f0d22c4a70a71c42ec5184f0fe34c3396332c6680854727a50865a0e1322844b98607d57429c5d88904a604655540991f44fd2f13e5d8291471a42fcc12ba1042ecc515d224ad83b9965c43c8711712841e50709730c2ec4f9a60a1134628425554d)
(k 8 30 0x4e8af0274832bcc30cb45cd7841b0609f2743c9820fe9585f16b494a38ab09f3244384b8892fc2244197627616b19283a4a28e1c44d03b17c3c86513a1325d86290618c9108319630d5b0a393e3e89a9170be56ca389f23c1951308713227cb287f16b20e4e88f0fa1765fc919712aa51c4787d4bc128918f21064484e8ba1ec324cb29c49425cbb0ba1a43c85710629c3188711e2bc839130e21926587d28c1345385f89f84887b3065f93b3269295929653c306a392f0f252cb293f0da4ac64a9a29a578c8a7a14ead83390614e1824b9961c421648a0e03b10e24c2997644865a6a274c50fa23c5190219609f26a56ccb11258c45c969824085d1224ac1d50706923cb59a61a628e4b96215e4ac5394227620e2bab79594fcb49510ea20cad94f29624aa3813f244a88af41cc35144e92d0a32ec41cc514714258ccb1072c4cd))
(br 59
(br 101
(k 7 23 0x2ad3d0618329569e9ae45c478274d7514a18a6a8e29c5f84984e9a64f85389f2b258c5888ba8642834c9f5f42c4d509913a3e8a39431475145904ea8a3a86088598a27cbb14714634c969134942bc4f8d325e2148b94717e9a8579073343043f8c31762ac3689795e13aa195b09d51c274d713e514ac88f17e5f43a93524a1f4c9)
(br 78
(k 5 23 0xa327cb18972d651c899233044c92f11e6a42084d26a1f43a8cd14231455943)
(k 8 28 0x51817c6a8c12ec5587d36e62caa94e53c29ca193e1422086092b2a256d5f0a72c40ae6199a142314870d51b40ce304219793064b4b289f11245cad94e4c8618c52c65349186d0ea1f4c912b12b1221d4a896309e304a31ec4bc29a21cc528c2f95e24a11a6089f20c2ec324af23c534a888d2465c4ac8a68631734fc4b9132d223491a8e55c4952d1131aa9e846aaa176684919591131131b44ca8e354ab8b1a5642892992051a4a58d3f0da614358852ae5a4cd29e27e2ee9298129a48cce92d2ae3153512d05b534b188750c30451a8a5f8389131251822fc2d8812262c44947d28c2c48f1060968ca6088928a3144991a14630cab0712bc264918ab112649ae0b1864a5e928c8a7a286a889eaaa20ca78c8a8a61897850a8a858629552ce354a1a4624a314c141c22e494ad9071262b6619221864f88d12b2243a88305891a6b8c911e2bcd3)))
(br 54
(br 107
(k 7 26 0x4fc918b12a24bc398832bc9e8632b634c558a689195e5ac3199609d3046595927e2244f9861d44bc7d07d13e42851d4d2fc305130c32565d86993f28e1ccb283ea9612c2e8cb0ce25c9692f2b21e44087115e1624f87549427c5591e182224214c324a2fc838ca98d13e6445fa7a1d41cc7d264274b787d1822fcc908f1622444489910a49535)
(k 8 27 0x838bb0b784f8f225ccb0812ec32c8d1261d442d2d0bfa0ecb89125634c1cd25322196284348699022c4275351221d49692517626889017c932ec488c9186608509320713146489d1a62653f0cb23caf0fa18222e3390a0c341c5d893286668659aa0a697657cab94f3542ed1308532c4bd430d55c42644fd4d51c32c8f25608530c4fc619420672846309f1f4968930e6614698428219762d6978970930c49a92d19655cb118a928af0bb27e668af82d8731869d9232e250c97a0e24a17c27c629265ac3d8670fe02724cab06aac64c92328625a8984995e608304d31965cc619232862eca39630bb44c8d0508af23458a7a324bf))
(br 79
(k 8 24 0x1cc8390a5387d0852ecb996312e0e22644195925a4d4959251561f4a304b97617ca10bb1d41cc20e428359825189298650c1345dac64b4bf04098216c8386f0ce50c4b89327409e275991826585f8a10ce32c318831463d806757cc593d29c658bf06b8ae2fc8d0bf316be865906104234bb04b164c126a1f4ac87534c22e268d70f224c8387d092104519920be30c4d4ac87f176304cb2bc30432c3d93a2fc578bb12e5884ecc99730e625c9688728658cb493d20e5f8cb0339325387912610a23409a41cc78aabf93d06f30cad8790e24b4c113d24a50c9d955096544968bf34c34c5d8cb25a589aa30629a13292849156604a30931ac4e8a11251c44fc5d95e0e2b189d8e606f1225187f13a2bc4d09356ca189f8d50a7a7e518bb25e0de2685d99212e4c98617641c28cd715e9e88314327a2eccb08318653832d2d4d4c5)
(k 8 33 0xa70e64c947122558690918c129c6f0b618cb1889a160d2498488f622438848818a91b5a5d8712b658cd506082a9125f95b0e22aca30a70ce15c6291a18a48c4490e2be45c8f06f15644c4390b0a658c2fca10b618c468710e628c3d92e044932a39632e25543d92d2563e842d2b41c284629551174ac4887d1d40bb48cc111e18a49862a0e28c3a95e14e494c90c120c1254fc25d472a253c51d3512f514bf2861c4ad88333410a8b8830a1246ab9550a32c6bd821cbb29cad94d0c6106838509921923d84195615e279961aa41c4887b10e42c418750fa32cd312f03d94e65844a862aa338579564d4c292d1261a6438970ea244a392b19a1f49d13d1170de25c538c51a64486325614c1466087b41c478578a722e65847a160a32242b97613a2085794d18a6485792f2ac2c86090a18a214650c54d43a85797e0c12bc32a4a1f4d7)))))
(br 151
(k 1 0 0x0)
(br 172
(br 131
(br 102
(k 4 12 0x20c48aaa5444087f1551d4628a297e5c464923)
(k 8 27 0x18913e4c85d13b354859372b620c38827a518c914519cbb95110c418d729e27c13e518bf14e4ecde8d709253ccc848aa2378b596325c134a297f1063244795e618a186bafe4284a8c930a5fcbc97325659ca188515e53c5988d34c12ac494326e56c4395f2e227cb909f2c64dc35d5f08330c429962a20feb194f0de35c6a8852f69184c95f2b65bcb88af1772be9e84889f28634c6b8bf2de594bc90b0ea2158d057a8a918c9554a58378a314e1ae1224fc2a8de0f430c992aa1466494505a2564285790e1ae3d8672545c8859021224acb304b8851ae19cc192315e234950be12a8586b9722ccbf08517210c830af17e6589e85f9225546a8850af29c659452b650c5c8c90f255d770af0fe18a5185c4c319c14e5faee2e430cb30910b46b8791964f862a961922e4d353415e58cc295d0ce25cb599d30c30c2fc554c316655d0b2ca24c2fc9f2b69d89d9aa1e455cb186d17e6b89da9634d25))
(br 106
(k 7 23 0x6f1130e650c4b87f097156234bb126142d1885840b4650ca313f0afa469eb1a27e9d836851922428439230f62aca72fca5828cbf0992cc5089723c5485d9720992461ec559222a4438538fe122478378c61525983b9761b4c30b32d64fc429552862e4750c52be1663399625628eb19432b64b4c68a1a7652c29c379860f629ccb0f24f84f4bf276166548972861d45d92d0ae1b4d3)
(k 8 27 0xbf15e13518624c419420ce4f8a9027c850f64ad4d0e6558a30a693e17e598b919a332aa92b106c981ed4d186538790619662445194d13e122508b90ea57828cbf15e51c8984c9661e4c50bf14e1fc5350b08512e4f8629462bcbb0c30b307f284976142ec2ccbf2ce9685fc53b2e214b995f56d2511718d4f5690428af494d30a88b915e57c4f9472fc629ae17b42c9a8c928e12ebb969312ab85f91a27a276a683b8a698a2a43a834d4d25425d5b13ebb92d0254775346495517622ead8754d428ebb91721659d570619472de42c4fa9a2e43a97f2aa6345495b30ab486287b1772fcaa92d49414e4a96630a2845f99a1762ac4f95b14e20c6b8791a62a4852960f627d7332c1892feb38b397e2ceab91714d50ccb2165ec59a4613263d3f)))
(br 131
(k 7 25 0xb59432ca4ec4ecb58835544f5630b313ebe8b589f314c30a721619cbb96309117cb297d2fc13e6289d10e2bc5150b166284be8cd2042647513315b4fd250539832e259c23d6b4f4254832e653ca18d32ca4cc9f9372fe3343a9252162058f13714529e50c5f88519aaa8a6ac618cb395b346918a696f0fe10e0ca5789f5545f99615e3045150b36660cbe98f29648c2d66181fcb12aeaf93b0cb27c27cbf4f45148509f15e594c518f494d7)
(br 146
(k 8 22 0x598852245882915b0b33346086691e112268291965d8608cb16429d9105d8a7216624c799a32ca68752be27ca109f25422e56c858bb224d305388951cb785d95530cb59631a662c1dc6d266cb8618cb10407765c9516657812a658ab22e4b4a195e284a3ae613509e4498f2ae304305470f6534af96b15632c2eca7314314244a39352ae254b198f2e68b8d329a2ac8596b2aa32c530cb9a928e4b47735c5e45cc50c5586f4fcbb1172d6b1855aaa30627c3a98629a8592d0a19822e6d28b289f5342feb9b1a55430655ccc94d5dcb9af20cd5dd3514d0bb0e62acb796627c25c63226c282cc4f84f97628c62ae69fa8e18a1122bcbb13e1f49a8b10fe19427ca119a1a64a89faaa12abc85549164c2ec3f8ea4985e54d16b4fcc292d35cbf)
(br 106
(k 7 23 0x56d3f18223c558cd1624dc4a95f0a71123343189912a1b4549860bb2257f2e653c2445395f13212a5894f10248c2149f2fc5344a94f15223cc693d2b62089e94d2cc2549e84897e48c6687f2842ec4f51732c29c448bb55429a50cbf58c534a782fc5f27c4aa8e2ae32c75)
(k 8 36 0x13e9e97f28a1dc0ee68c899556b4bf8412d61b46299b0ca5cca796557c429ae4b4559771232ec55d470a750c27d0b14528642c4f96328e4b517304548a104f90a3142185d9a32c61bcaf9231435ac5355725a28a27aa6b4a27645ca6af227a8990b304304468850ea1f44c91e2a4bf0a68a72444f87513a09192a5753d2fe42c8b97329e194d728e11a9687d14258812a13e6b86d534579820a71465dc57a9a1743a87d1dc9686509f314b994f1422a45f9861866682ac3d893162538bb17e5993514303ab6e64c608a75142ec83060a868b8514629763343e9b112a285712d2286b18af9230b26a49d88532e6149b98f1562be579ae0972fd470c10ee17eb38c895e45c2345918a31250a5a11e57d5b04ca7a4f86095715e63c4f85fa86bf84c8a711e2eca397f15e27cc2a6a2cc13e57818a578f69e8d335e13e5386b8b231e298a11761765f90b0bf51c51d7f534cb)))))))
(br 139
(br 146
(br 107
(k 6 21 0x5bc40ac29faba4f4585652ce64c5855f08552c4f5792865645844087956c23d510b931418ab09825041865ca5a0c125473)
(br 106
(k 7 25 0x2fa52cb186352d5ad6132262465947302254c29430a18a92ae1ec508952762e469ad60bb5845f8c51127449696551c56ccb2be2c2c48a8aee112585a1574122b5947334958a38992a21c43d8d313e5944a9852fa9e8166698971f42cc9525a172c984b95d05d104bf0598fa368519420b92ecc507f1ec64ccb13f3353914727a1329c99d0810bf0fe2ec6d28e2e453a5a6641669eb026085fa8209734c9787f2c64ac4888f63c4e4c3)
(k 8 28 0x18a20c438851961424785d8c51625385384c88f1425d86092e0f42e8a906293e3696615d3146084f92f32cbc88526a14a549720958a117255c49ac24088f0608c9314cb2bc25a58c959ad2764d49c947162b096519215e4795119432c578c12c61824f9511cc17652a820972ec4c93b14a1b43d92f2b6594ac9411526689e95125e224a092a1921f423c538972b24d444941254628ac99a6181769693f2ca51cb19772ae4bc6486322632c518a11724f43e9021dc3287328227e2e4648b11322bc608b323c5485792a5f8578bf2c229cd3)))
(br 158
(br 106
(k 7 25 0x4bc6584e4bb2a232c469ad0f61324386287b5c46194e10e5f828cbb1144e4a10e22745882ccbf2ee142618539a6166ad871164102538a117e30c4e922182234b48be9322c44e8a107b32c6192f2a24f8182d498d346545392be285850322b595b2e648cab93957d511865484882fcb32fa5144e96924627e50a722fa6189717732c9502fc6f152698bb18651c4fa5625651c4f8a118632d41)
(br 162
(k 8 19 0x529a32962a427cbbac2659510bb13e4bc5f9831a624c6191a2a29f825eaf8c31515dc6994b254c10c11592544e4a506b88f13e50ca79962b84a8de52c4e45909214a30459ac25195b0d7139296304cb14e23c30cb31924185484e5792563241826491235c951772843794b0658ae992408a535a1962295b16623c188c30ca4e56127462457da31426345e40c42cc451026593f0b24e497ac225e5db1614732c2c8913364ac18295a8655c6483784a94630cdc98d2ba32cb08834e43252f1c412f54423cc30c14ac4189f13935c9513a2ec4e4a529658499)
(br 95
(k 5 19 0x15d25e704918c32a234c6b9131464e4659ad0e61f458823c8d28464935)
(k 8 31 0x8902f314b495b08a21c509762264c9ad26ab08a90c51ec588c90448a52ec648c51525184e4c5256504399671425987102ec893264e439947246324b4ac211e3e8b10a511e48cab93930a1f45894218a14a304a72a21c4518731422c4b309f50425ca932c196168b12a25043785925424c649611422c2ac93530c5a4bb8529466989789f04caa218a4f98912a1dc315390c90f69786d161276324c489f62cd710e1121b44988d1062948f06b051992538950a61cc4188f1264fcaf0d712a3289c8e214a4b81dcc10c61443c85d10e264b288d0c11ec9586b0e21b4499470224a73053f0c14e44b86514a698539231261ec7d0d3097304b10a70c92bcbb893284224a909f17d3045492f010ac230436992152509862723264e434d470ca5dc349891622844987b27eb08538de1fc32caf1862726fca396b3125dc58b1a18a48834d614bc9596614a5dc608628de4d4a39855049d))))
(br 102
(k 2 2 0x4e4cb)
(br 74
(k 6 17 0x14f30453caf17e634978599469c8bc85754f0a34fc918c12de1dd391326289c8991f42de355394ac62c6b8bf23c13a574a596b28648d4f31a5dd452b60a1ababc87d5642baa292b0e21b44c95b2d25ac9798b1aa54591)
(br 84
(k 2 3 0xd432959)
(br 98
(k 8 21 0x4892f306b089a8b284b88132c4e828d2d35ca3ac219632ab62a28992b04f946126294af14e5943052b08589f614bb0c114e264518af0da2743b89f25c9f9234e4674ae94f15e2fab2a86196304598a70ee44c275430da2ec2ece39135745849908355c9785daee4fd4100b53928613e9793a55c3b98615b25c978bb2fc0bb50c811612cc3687713f56c4b4cb3022b66199d15d50430c9d3540451ae26456c8119696ac257ca3981161544ac8a3aae2b69799d2ce44ca1979056d3f1ae5acce9474b44ed2f286564bc98d57591)
(k 8 24 0x2cc608a506a1342c881091a72468852d655c575591414bc4aca0a6a56c4b41ecc193e13e5d8c317e14a5383384093e34cd519957c4b4b112d177574af0bb28e4e43d8cb29e1d4af88311e27c579660b3164a395915ea089687d07d27c5f8af28c13e28c3992609c438a707248c5792b07312e21c6b95714e0e4579230ba188450de28e3286ba5e18c6993a12f4e45f8d7065ab630c339630e62bc5d8bf14e4f92b4d457485048cbb93a6588f1393542c9410ee2c42683555d13a618a512f1965443e87f2be2bcbb0cb27c1dc5d86595e504b291a07f104ad96533a28ea085528a5f86a93213e44c32cbb1861763b86595e1966b84697e4ad2d2841965d943246324428c3162196599411b561)))))))
(br 149
(br 131
(br 97
(k 8 23 0x13f0b330e3c8830950d528a59c4c8830da35c46a7a214c1145047ab2514952bc31561035c950da20c588f212a57a9a0b92546087724c2c23043e8c52721b47313b4f4579870674fc9f0c127212a10c931524fc57b561aa08f2cc628850ee2a40ce3793e13e5784a9aeac9a108f23e1dc9f8a909292a578d75ad630a91ae1aa539a611e2bc15e15e19ca14f4b3850ac25145c850af212a6297b5ac2a4930a135c09514e314730ce3793e27a6993a2724944c8711124fc3b89f37268c2c91f2f25846b8bf10a2a42bcc51a66483888511a4f44f53710b3323465656f13d2b22bd4113d63435ccc9910ea4e9552d24a8aca8a172549461252cccd)
(k 7 20 0x2e4214bf125254608832de2de598489aa4dc2fd450bf24a2e8304950bf2e49b8b11064684f94e12a2fc529450bf5bc9b95e0955742554d34c11a2649297e54835d251aa28269945674146554698a52d62c4368810e2284c89792c26b93a14e1824a9251aa20c4e96f26e34d3d10b1aa514cd))
(br 133
(k 8 24 0xaf0d70af3042e46297e34c9502e4d70d74dd4d2dea082bcb92341374e4953325c44495d55428c5fac224a156628850c530c528d306d18a34cd703dab25a49f94f28264cce8a11462e56f0bb3269b892aaa4f835c698bf494b796905f89a4fcbb87311a6293214a17ea68fa02fc95332bc99d132a6a8a1724e8cd058525172598319ae1dc418c30b923c5084689d26e294a31a655d2d058547122634519330b34e42cd3b494255550954fc469450951c4164b92e2334b49aa17e17e9295206197234cc117e334549571425551f)
(br 84
(k 5 17 0x618ab4946a8931255e424cd30d5224a29472e217e334a29471262ec46885146ac89f14a50cab969)
(br 143
(k 6 18 0x2662cc3697f0fa3344e92d1060b927cc30d55ac2ac7f07328417e6a9452545644ec618c928eb08a52fe699350c32bc30d57)
(k 8 26 0x28c3044f41424aa6e4e49a94e2e433986146528ae89f9463043f956282a386d1021822cc9a86d18a5dc214ab28e504a697e17e9685f85994614e4893315951c408793540b31826193b0ea9b98b1924b45c85597e2043d8a52bc28c6a86a94eb08354429330fa2242d8c914a4987927e4dc5884cc388c92fc6292d26a214529371625185f97214664c7f13f0c52fc3f9332ac3145295e0d51721f47311e2945584993351ca71061ae27a268bf15e1d46a8b90a31f49698606735451c4094614c28c8f26e2e43f8a50c529cb327c095304b088925ab78584c10a35645993915d0ba2ccc696125a539aa13e5286b972186579a612214a338a333428c17e17ea6941354bb8530fe199351923064286a8a711e50ca08b92ac3183049f18a4b49306296629c9b9632862ad3f13f4e45284995e2ee6196b19a35cbb)))))
(br 154
(br 107
(k 6 22 0x19d2313e095544b999d2ba9788f29e13aa095926e58409789f62cab2bea88710ea1945f96113d1ec27ca509f1569f8b0a7215d584578673366149eafa2e42e941494a292d)
(k 8 23 0x8f89188f94ebb94122651c4983f9562c42bc3254d0fe24c9514153c51c558812ae4e43b91e276a2891972658598919969789e89d34c2e49f9852aa05c8cb28c9548ccc8650ea156479450da47c9696119a5f84a8a70922949b89c95e5481a65349fa72544a08cd2c25f90a0a109d18a53c5889548cb31561fc4789710a1132acbf0bb4dc66864a3e196549452645dc6cd5f08f58c998bf1772ac3194716134c2bcc325a5049f06293223c1a94f4598bb0ca585372aa6187b0b1a6e51cb08a90ca2b252815e9b95b58ca38da554cb151504254498a9132294598a36340da52afa14a58c618ba0f63a813e61899976a68a30a224cd49732822c44b8a90cb1b485021436ac2558584852043a93d1661945794112a5f89b85f8bb1622848f2b214e618c531a2accd0cd1662bcbea722ba698a08bf2e525))
(br 89
(br 95
(k 8 26 0x8383d93e24cb29232720be858a39234f42c8628e220e4491314623c41ca116234ca08408bb0fe174a79132ee47c6190b2d615f5ac9d90b23e5ecc595b2fa254495512e6a38a6ae25a491959062a262ba929234e44bc9c94721648d2d02c961282534388891f55513909f584284a3a4664ca88c323e41d3d0710b2669aa12f20e47862a1625a8f8628ea11f4f48910709ea724786549424cbb2462841d44f41fca11821b46286093225c25cd31629c8499231626bcbb13953434ca393e0ea4b4be9592be5a59920e6a8b094d504142355612aa1d4a08c31262a46299ab785089e92a314354cd2ac56ca884f9aa2ecbf9410ea53545)
(k 8 27 0x34c0de27c69a5e5043b88926e4ec499451862ac508b909911234c918b90e22a42e8b110e2545093b1262ac25444899182619aa5386a8c314c29c9c89e9824e84c8d52764944984e89547c3a8c512f1421749286310e24c859450ea1b4bb29e4b84f89328a1c423cc313a264af0539aa19c3e84a91e3147b0bb18a2e4489131422c44a8c90ea2749d90b0f627ca305382e57324cc32b24dcc594d2965ecb187f14147c2585d2de1375050b09324430d4517b4bc4e4812d618628ab592f4f45844099283841cb90ce2844993d2464eca38272494812d251c3d95b12297989216504be8c91524c892a3e1a64f897a8a4dc4e8c515652828a6192325e1f452893584ad91f28e4b4a09550c91761bc499472822945491e2ac408509aa314cd))
(br 92
(k 7 31 0xcc835d3b494c098f25e6bc27d412ee5aca18839862eca39912aa2ac8985f87d0c341c899411122ac6b94e20e0b8dbae21865046289d1ae5c4898ab28a4a85fa1653c328858c51564b4898d75a491861a3e24a578494bf20e6981863f93e4b4a18d317e194ae8952d255559)
(k 8 23 0xa30928da2342c9692ac2acbb0c34dc48cd509794e354d30d317e968618bf25c14a9295e47c5f46993714623c5fa0e10725e47c91a7ab8829cd53165f43687d11a204428494d52ec558bf13a44812a4c832a0e5dca1a7a1d45d883912294428cd564354478d323e2740ba48a0e4b46688551418629d2529e4dca29072ba2ec4e85950430c28c4dd073522c4186838a714a1ec47ac25cd391820fe6a89ba5a1aa8f856d3935c2ba585075144bcbb1a60c94bc519632ee1ec699472e69e8c78a550c1aa618354b792a5f84e49520429c1e97610e3a84ca5a2a430ca104b0fa50c4b87b14641c498a917e4e44090a17628c55a6e14e24c96a8210a3f8af14a1562bc3f98b26e10ab09ae17650c12648881286504bf14e1ec6b853956628628c11763543d8d314711e57c3392f14212440951272504428ab2ee50c25cc32fc6d4949f))))))))
(br 153
(br 131
(br 105
(k 7 27 0x2a4534a485faa626cb90f61722446490e47c5786a92632e2956d0d52725b4490cf15c24d3f09a166a8a4a23423e5ca8215d495550a4a4a3285251f2baa285351f27240828a354a6a3e24cbe8b12de2946099e5749c8c927e9e829259a4a204649394bc4bc292858c12ba4f52b19251c9d06f15e2e454849aa24bd0d)
(br 101
(k 8 29 0x2fc5f525147174b292f0a784a99e59aa60a94e4cd08715533cd51530fa648254b327c2ccaaa8a1663346494547c1269191a0a924621c5096f25e24c9c88f8ea594a3a923249d1532721346a955082274cb90b2a2514bca9a09795528e928b954d6d12f12527c4e90b12653cc502113b0af0ce4a94d29661c6094512624659aaa1342c8a314e28a5f9970a727c095544668a918212c4b85f0e64ecbba4a515470c115e4eca28f209ebf96f1472469784e992868334a68c0a1aa4886aba314b68c913eb88a88555451922ba9c94725e27d492b2b484f9251122845f860c8311f27c2a65788b1ecb312613e9d89289a15e6484fa5e246cb88faaa0ce68d0d4f455541)
(br 95
(br 160
(k 2 3 0x2da5152b)
(br 134
(k 8 28 0x534604bf9a515e654bb8993266246492a674be82faea2aabc8aa94e5bc0992543a99d12235466893146a4a8e1a4192baa5e2e46085555d34a61c979532fa24c2ca57563146a38d2860997574254a32ca12a4b854b6664cc3aa22aaca84895d0beb4a4aa762925949d93f5d45742a49f62459419c3d8cf2163556304d922215552fa3158101bd551624a95e0e62a4c91510aa604674a895d2cab19892f22bccd494244a6ae21922a4c08d517751c628bb8ea2e46098b5a42a6aa97128ea28675632aa9e92b)
(k 7 24 0xa28314812cccc98b2de5f4378ae8c0859a725a4bea7a5544494d0ea5bc4e43e99a28a4297918a91859a8e0f63345886502456312e2bc9d96d28e162aa9661949532e24c42a4a1423142cd2511a4bd0b012abb96619c608591cc4290b126648928a88ea6a809a59aa620412e59a3e4f8928a284992ea48c927a54cb895914642d3f08d15d24a549722ee2b21cd2513961c24aae9825c4b4866866902578aca3e18715e554814f42e4a310b4fd2b)))
(k 8 28 0x494a11490cd47c335250fa1e42d96651c4996d0873544952f0a127c15e3a89f2a4354b114a24a6488508b3044e46cd2507a2a418c8d0ba3043c89d2e410a9589328e4bc554c1504284524a6a4a3249784ea3e3043084acb9214498ce1255649798f126324528c10954e49b8d54f42a2116c0867192304baa4a23411a45a8a1165149d0a915e4953d0af19a9cace0b90ea62cb784d0c624c4f93915e2aaa98a52b6928a4a8a4dc42879125304648aa93a5055d0a8aaa18c4e8c11723243c93d28a5c4b4a1a2924f44188d21a0ce578b10af3346496f05b0ce9c85792621a428c148c1550fa548a525e47c354b913624456479033ac64e8712cc66848d0d12512a47c488a52d25c4832c45249306723e1a4549651624bc4688b12626c5395e504525391391223d8388d51624f8544ac8914942a2a994313e24c3e97d26e10c294a95244e99224a4348f89f162428b194730473))))
(br 103
(br 106
(br 134
(k 8 31 0x6bca8867116176659a751c2695717754c6a5c30a8976bc95b1475341362fcbb2aeb18bb9132a256cae94d38658d730bb292664bc95b2ce1bcb991329a3185db5a1663c95f0bf04397ea384726e29c6ec9f2a29f84392f0890e6134a887951cc59632be2a29b8a49a62c6bc883226bf84b5496242daa895329a5d497aaa2921129ba462862ee28e9689552450c9f2ba57cad95529ab88ab8832c64fcb295f2265c42ac9f6041661764d88b15629c4b957106254a68b1a46a485c93e33460ad210a25ca39132e25544fa9e2469e92b)
(k 8 31 0x9b0730b92ec176929361e46689d142598668bb5dc4bd5b28613689827c41a4a5c4a29412725384bc19cbe96d2f2a38a7302335252b65c4b4865ab214eba9432725545254528231e1362754744c494a12a40ba952a4b522844a94528227e4da3e13f5cca08b155c4941f4bb14e4e451d130e648cab97e2b24e54f0a90732725989c92f2ec4e5574f45242e4659669b8b38b928a284ab96d24a8584dd2523e27e28e5595333a694c589d2c65c4b696926e53c8fa920ce9c94527a5052b1251261492c45c95220c97))
(br 160
(k 4 6 0x2ae50c9c9351354f447d2b)
(br 159
(k 7 29 0x156a88a70a91743e85095112a5fc498ab14729c2a47d1512c4b187b1921c50d0bb2e413e429a63342ac5bccd13e958a515e9295928a5c496886a7a2b244d69021a5dd490bf534b6a4a4296f1925cc5288d26a3344e95325a5149e9712d2978b3)
(br 180
(k 6 23 0x524c08bb10a5b46687d2aa57ca196f1724e44e49aa26226ae95904a8895254729e2da5254514942c4bd0d0bb182292a387b1225644f94d4b44b52b)
(br 101
(k 7 21 0xbb83385896510292891a5ea48a4a9e25c4f86492525a5fc2748317e8f84d1511e425e2cc2348913e55d4910a1165f8ab96d574a297615253c9685da7a8984f89d16d4946495d2fe4b4575231255548989e9732ec5b54715329229a2753d2264b4a2aa22269ca6a12d17e5cd4929e85891827c4696526a4bcca98b2da5c4bb2aa2865451328aa38aaabe1164e93d1232bc9b8a3937182134419254b50d)
(k 8 31 0x14750c2da86aae44c2a42c4508bb0fa32454a1a2cad384d4bf376654b29a733a29c2fd6d25aa997d17d21ab785095533254c968c90fa524810c1a1a29ca496d1a63049f1496043892b14a0334ac3e94d5640bb26d514dc05554332a62cd29a72b234c255135249597f3025b434a8e2924095f26a4297214954cbe93d26e2e43ea3e1764acac8733352500fa5f90a4f52512b1c44e9454e426a26ac590a5d44692d27a274a297d1ec5448993953c028e5587b2fe25c4a8a71125550d5242ce9aa26334b6a4a2445281a6c0a9242c5293e324850c0a1a2346696d23e44c38936274a992d28a53c9e971272978b3))))))
(br 149
(k 5 16 0x4b4b7a8e9f90b28a3049a9411b65f94f21a4e43146a89f0aea9937)
(br 95
(br 156
(k 5 16 0x5252328e59457b0212a5494526a2e4ae94d27642ca789f)
(br 161
(k 6 27 0xb8947434b78b12fa2bd692ca49419a54863cb7971043912b48af1a64fd2f0f627e648cb434beaee2ee5c46a89328e27c4697d2ce5745792a21aa6889ab667ca2897aa2304b194f2be564ab941)
(br 172
(k 5 22 0x1829295b2fa5549fa3e334b288d2ba26aa694125a2cca291332628ca390b0b38872ccd5)
(br 96
(k 6 29 0x47c6495514e2344295729e574a3aa20a38b6aa69295f302a89232de5f4b393d15f1262f98b15e56c4955527653c48d4514d5a4649632e21c496a7e42c5c913)
(br 151
(br 164
(br 101
(k 5 10 0x4f89685d95e34d0d0a95442a4c90af2542a4211350dc5a513)
(br 106
(k 8 22 0x2d22d259d2d28a4f4a099b2a2534166b392d494ad886a4625a24a25a22d0d02b9769f89190a334559411a6a38370b913e2fe3192e0de34c4f891255770b319a5145d4b48d32a225c9194d302a394155420442c898730665446698110a2ad471a6504cd892aaa43871cbb8899124ed0d12d48ca7089aee56c4b95329e5fcb395128a2557119b47c5a49293f2aa5dccd91327618c428b7a3e2ad8712334a5545356d336ab889859a7e5449185397647c5d)
(k 8 32 0x99175246174a79532ce22609944d3f29ea395d34a246c0851902302a68d30bb009aa39762a577264aa88134a604214b10675fc3d8d332a2bc5193b0912766684c98a13264a4a0ce5d4bb8870811165d97f0851b4194a91a62bc4a94d5a448d7105a4629764ca5a8684fc338aaa4626c57a1a1329e9410a913253c3887b08296891aa6022c3990abb89b4344a8c51922aa2f8710f665410d8115e44c5195b4944956f2ac5bc2de4c8a30f654caa98326a5c4649690994ed0d32a5b48584c91a2eec594f27c1870ce154699750fa1750d3866d4579952264ecb7a4a54cb896d0e24b45587b11a27cb902ed23434b890b2a659c4f9555141764c9551728f812e4c95329e4ec45971192554c08a10de574548730ee2c50d0da514668518fa18a8f8710f62acb3)))
(k 6 22 0xab11a335512ea1cccc88514657447cd09aa2a6315470c55a4316a8aaa1aab8892a5a42c4d45495d44c2aa9ea8a2e4b790d))
(k 8 36 0x2da27628e335872a60a69184c9b331464a1a2cc61dc913b5bd3f09f6744fd5b17232c5dc5797d36d2502a2264499890ea324b79b11515750d2be36ca9a7e1511465bc4ca7e204a3b0210a172518fa076368648ca21ab68cb4949506d86d494c59752de2cd790a48bb152928c512e5bc5987d1cc9e827ca393b22c5787314928c6583291f19a5488f9b65e45995619ab48a48cb1469690b0b287b176624cea9258cbf85d8751a61c4629811662e4870ab64c9e95f2b65e49690b1b65a49aa262345454f28a0aea9a1a4c396713e4b4ad91f4fc17f14613ec091351c25d632b657ca996d3129f82faa39812be4ed3f2a6535554940eaab89310e594a989f2be4ecc49672b65b489ad227e9e94505257f16666c59d5513e55c3495b23e9f9455d42ed7911f53cd506aa3e36d7111f14553541))))))
(k 8 33 0x3549f9590ee4dc18a2cc5ca3e354ac9410eea98930c536cab866a1a42c4bc869370ee2744aa4644c2a41321663553d11a13d234a90a926c558852ec2ec7712f5cc4a88b0bb2bc4fc9eaae8f94e1c43d94f054a462e219a1cc9b94513a6dc6a96613527d631712e42cca91372ce2c654c48d2d4f453a4a12f5245255355429aa4afe2a64f54109b84949f26a9e966184428a91631cc3287525412d4bc6a97909f495a90af6ec27c8b14e514a0aea1492b65a57129a55454d5953c27c514af25a6d8cb94f55d1f04aa463b8d4a1617686848ca924ab986da266586a5252a2a188f80bb27d5347ca09132cc868a0aba50cab94f30409514e504ac9350fa5f4429571aa18d4911654c6084b9350a61ec2542cd3d14a554a08c11454d52f2ea4f860a4a8f8579721aa9f8db0ee24c4390b21a698659462929c947)))))
(br 156
(br 139
(br 146
(br 102
(k 7 22 0x33c898990919764fcbf040976528590fa11e5889fb161a422ca70bf2a423cc31b60cf17ea9858976284204af2cc5186148f32c2fcc50cf0cf214438a70e2264164c30678b12ec619072cc54834996102628db4dc2bc478c697e25c518db4ec4dc658bf19e1e84aca11624ec5486518632cd5)
(br 150
(k 7 26 0xbf0d52856316114a4b85d8bf27ec38d30a930cd984b8fa0fe4f8af33a15e4c8684bf1632966785093e6743e8af67c33c5f87a0ca2945094e0a6c58679960fe30c659874ec29c5f95d1a423c659ae0ca1725298214a9b82092312b2e4509615643886a8704bb27e126369133045087d16126428ca517215d564cb0b29732de4ac814ec2e4d713730cc5)
(br 158
(k 7 24 0x1aa2f6ab86aaca41c9586aa7e624a19670d55240f4251813146f4c6aa2226be8a8a46292b082696129423ca88c51b4af847ab2694254de85d93f1b46dd8d2ae17e354b58c9166564c104a0f452c9f96113e2c46a8bb25c12a9f98a37ac585295e2b2d284a9a6a985454b0a50da5d8a8b4a036aca48cac92a134d28bb2be584a98a52bc52cb793f62d3705d0da1bc648a11521244084d17611e3e8c520e27c518a994a6e4d396115e4dd5d)
(k 8 21 0x58c61a0e32427cd32c20e6428509ae10a284549492ec292a997e1a610742c349370e258c850bb56441dcf08390aa58d0ac21942858504a5c85189517e4085c98a17e2966793f1a529c614970a348cb79aa0b92fc594b98b0a8e9f86bade33e48d2b0a52bc2e69f8a995e8383998227e1075bc851855841bcc514a54cdc89fa6a12b2e44f8d506a976598c2ac213e3d8bea0e14442c3d94a2de1aa48a7e15254c0a64a92b2cc518c2ac21aa288d70ae32454ca534c7d0c52bc6085f8b098a0f62450713f214919850c53546d58c1dc33c9f97e1622ec524bf0bf2e44081ed8523c7d05c97e4b84185f91630c1aa5095714e1a4388ee35c4bac20fa2ec4a8b91225983e89513431a5f98a11e2cc54cbb18a1625c94a2e60b95f4b097e544618c51961343d0b297e1cc6185f96125c628b09aa3689f9828989586d4dc0b912b23cbb0b934c5190a4dc598428b92949a89b98a614608af5655d))))
(br 98
(br 106
(k 7 19 0xb329d230a327e1b42d8b32fc3386093f2564589f8de15d2fd6316322651c2fd3d4b44b4a387b21c4e88317227e4f85c82687d58c9e8910ba13e28c8d17d60412344ca710e2644f897286c68598da5d89691329e2554b14f14e4bccb)
(br 92
(k 6 19 0x9b89b98225413e60a564d45e52f05f48c6344acd70ce58d070bb4fc41c3294e17624c5089510e53c4f98127e2746350725e28c9a95e1852de6592b5241f4584bb25658c9f9072cc4ac12e9fa0e618db)
(k 8 24 0x2749689e94613a65896ac222632d2f1812b225e5f8d741c3044b4b32262fca996327e5e4619711b62554f09faa66144ea860812bca78832fe28c618bf4ac196598b1a462c29f86517625aa989fa5e2fd4902e881544c198d0da194969a713e5e4a394b17e2ecc58a51664bd3506692f2ec9586b9161dc5184ea6a1663049799627e35d2318614a4fcdb13f41c176b093d2fc25ab08db1464d4918de2549901ad831065787710e13c9194125e27e48c5c5072ba6182653f14a17c338c113e5389f94b68c12e65b162a6604a189fb4657cb592314a2046084f25e21841c334cb25c5914b44c5845184985713a18cc12566b8658a31592caa593f0ee4ac2cd0734648c8989d1bc15e6186528e204378b358c304294a31fc264528899824ac618d70c11b4a184989114250caf1592c6918578cb0ba124a48a11dc9784f87728cbb14f36d37)))
(br 102
(k 7 17 0x14a12b2ccdb07741c3f83399e19e5d8a997e20e33c588bb10754c614bf10732c4c8508bb13a1645194a5a5790a31f4214d50508cf24641c204b30a32fd490b32742ec7d14b3548991620e294284af25e2c46787d17626a5f8991aa4b82c54925e41c5387d0c33545d8bf2a69f84fc4bd4b1b6324428ab97e0deb184b9aa1f42fc599372de24c4e8a50fa214618c91fc58a922ec65)
(br 92
(br 190
(k 6 17 0x306b18b1af26bcb789ba7e0ca5d8b08aeb0a48ca288b276a48a988555c26e9f94b65c4fc6d8c3142b985793f1ec27e304578ba5f85193f53c29e4ea6a186698355491826345789f2c659c9a95d2ca2a4a395914753d2d)
(br 154
(k 6 16 0x254a309508f33cb08b1a464e851b9a1460293f1231949685a5796d4514350958db5858508113e146a38bf0cb33c3287513413a2c2bc99628c2e92b29451d49)
(br 81
(k 7 17 0x13a2ba51c7d10a604acac225441cb092315d514c0a922baa18a3a261455742cd2b53c13a33ab086f28eae92f25a1662546d8af1ae2e83a13f15eae82994a35c6da6e1612745989f1b610a408a928628ada84e92a44d8d05397630c268cb35412a2a4498c330a634858ba1f4bf)
(k 8 24 0x29629e2264b9972d242d2d32c5f891a0e19cde8978b0a5a5782fd1325e5d84bac61851666588134c4bc9512f21426ece8851a65ac408db1765645faca4fc13e4e98213a95814aa79532c65cc578a2a864ad7906095e9b869b0a4b43e93f12b2de4fcb9869b16246578bb1072fd49065a0e25e41cc3963204294c116f28e4f84f8bc902174af14925a2f29194712f41c57985256458db5855d16f0b193b30653c3e9795842ed2b25aae84695225a13eb796213ed1832a160ca2a8a3b7a0a11f4850cf28ea581bcb125a604bcaca10aa29aa29e107614408a50932ed2b152214658c29aa6a42359d28e5646755d2ca4fc9680623892d30a608a509d14a2a8b10451d40c44ea0e196428459072ba63c958b33425ac5906f3542745d04fa56294af8a71664fc2352f12d3543a8853425a45fd5d204a38db5841862bc5998227c4b8bf33a32c8393f2558d))))
(br 158
(br 74
(k 8 24 0x3d86784988b2bd8112f18257cc187b1622bcb489b9426186092f14659957060aa6698db113182574af9cb37a33c979950f655ccb0af1a61663046797b11e379a328e36c65867a9630ca1a8a0c954c196c08c32ba57ca993f4dd071371af16b52cbe9732865794719219e3f9db18618635c911b622c5acd313754c3d95753c28c5cd5729e27c2c9132fc2a233c608a914917c4b8a14bc34d570f622c5894b1865f46588313e51cd513f20eac86990711e22c2f86d1ae166ac8508af2ce6186b94a36c3d84e8af33c14e186a982fb666986994619e578bc9ae2ccc10a59672d65643795e9b8d54ac28cae9472be56457d5306f4dc1165799e36c44cbf28a32d23)
(br 96
(k 1 0 0x0)
(br 105
(k 7 28 0xa494e978c32be614a78b10f63024f90719e2bc5c58b0a48fa958b0afa5646b83e91a2fc292598cf12e2744f97d28e6a8524d52a641c648d71961a8538d50c9274292f20fa32c44d2f1044ac528b20b32648387b19e32c5f8599622bcac86519238945)
(k 8 20 0xbb24622c3988994f0e630cd51b61162eccf12e324264b3068c572be53c47aa64bca50ac91a15e67a0e50840853d4b294de8295375bc458528e615e8385091e5a42852305c4192847125e354ab99624636c6492f2be1869f89f18533cc68678de2942ccb113f19e2c4c696914aa793a2921b4a58cf12f32ca78c0aae4b41aa6186a97628c83a7e19641c6199202a94e6a97e0bea4651c96a7e4bc5985394a2744bccf1920a52eccb44c2a65294f1921763b8bf1866b8d48a50bb33c648b30e22fd591f411a4bc4f8a320e6bc3898d5bc2cd4b1ae274648bf2ae0d761c6486912252c9b8710e623cc699e16f13a35c5f8c330e1645d942de8a59aa5a545))))
(br 96
(k 1 0 0x0)
(br 74
(k 7 24 0xb98bf5f427ebea9e55ca98a5b3a20e979652564d455d450b79862fc30d3719e355630c919d490cb23425ece985246294368d512e19e9f85197e54c4fd7d11a35c8b02cd491461642f8850f653ca1997226ae89714541ca993f1494d45248d14a5f44c9a608f2fa5749f96f16229650cb586f24658c6d8d74dc32ca52a61344685886593a4fccf17ea48992bc48d8d)
(br 198
(k 4 12 0x15726a4ac528d3102514a793f19e214264bf)
(k 8 29 0x3d8c313532c478591520d432c6526e53c6793f17e21427409697e614a789d4fcae9aa73c368d711a23c578db0af32c6484b4b992b3545794f25e6784b49794553d4b14b12b33d9d14b2fa68c518cb0b22c4274c327e13aae8bf41c2fcbb524246a4a6a19613a32c4f8b35bca5865afa0d43287d1323542bd630b31cc25c4e98612325e618a31329f8354b30cf276578a595930c51a5a2ba2ae2469f9aa0ee5784b9855f4bf0a71966486795d2465dac20cf1852ba409352fa27c6188b17eb0865836a960d4328c917e2a4b30274c2a964aca79132c6ce8bf1aa5749182c52325e264658db55c9aa9225e5daf216206aaba235490aa4d4368732fc41ccb2960d40ee4b98612b574bb09706d2ec51855044cbb5748b0b1274ec88d0a320e1aac207d186be8ca4286586bade2c228e27c2650b25e408730ee5d8408f6174bc88d10a26e588db09b9966494508523c0ba5793f1ae2c507294a1)))))))))
(br 109
(k 5 21 0x48d5311a62cbe96f0ab44cc38c5055a46968428c5226ab90b2fc4952b12b52c5794f26e5144e8a3)
(br 137
(k 8 37 0x1964fc928b395309284788133c23d2f21d3f18a2d64c85da864ec495231495bc2ec77196c3963054d252c25f46693d4fcb48c52c62e42a434c3e88712620c4898d354d3847b16674468cd2fa3164285ca6a2ac50848aa611a5249a86a99a4f4bb33c2cc34d2f2941766aa460cd2cc710599764c84f4cf32d4705fa7e214be96718a5845d9231322cc9705bcd333c4aa9e05e27e4caae0d52ec5252f2829b8598a49aa59c558a117254c3b9352c20b92a4bf2ae3144bccb19220c5d93729c27a9f9822ba2acd704d46a8cd0f69285729227463d4f0e627e4b8d726e678852762646095752c2fa35cb08d53265ec6996f494858a514748c25cc109955ca78cb04a8265473546b97e2a42ecc52ae2942a459956142b089d172979670bf29ca59160d71aa9f88d1822949192d12e0a92fcb913d5842555710e1525394f13a4dca3)
(br 154
(k 5 22 0xb08a518a614aa89d4ed3f33a5f4a494b286334c185fa8e2aa9792d28a5e49594f)
(br 145
(k 8 32 0x2ae4fca9a9215d2fcbc97265cc186aa7a102418585633062acaca4a14e629870618b128657ca98bf0f6274a2979099524d710a42c3a8305454bc2ae4dcaf5bc20427a554bf2bc628d741c1ae5184e9825c84e8c110a5e45c99e2ae6a82c5072922acbc8cf2ae4fc6a98d49427a9f9072a627e5c85393a60c859164a82549292d19a5f949306354afa7625e28aab97606f01b9422744a95e1f45c86332e2950728e0de58c408ab1963244d8cd13a4c8979762142bc9582c5492ecbd99e1766a84f4cf352234354a11632e4648cd1761943e9590f64ec2542e4852fd3f0ab8a727a9f85fa0e32ca32a40b0ac68388709e678910e622cac9452b657c3b96b34e65c3d89918228c4b94725e27e2fe494a48bb35435e6aa8e1aa6694513f28c2844a96f18a978a98e628e5595b19e5f8b196f4ec58d8712f29c1bc488a70b22c49f8c510e1cc4c8c112e28ca4a6e18a284438971722c4488991826186796f32cb3)
(br 95
(k 8 25 0x19e2de0b313e15d2e47d12b584a984094e3052518a9d847a7a62caca7e1cca688d054d634ec42c2162c26495323d5d31a216c0851859a169d8c08cf4f52b042d5d58cac93b1721a6b0a8e27e2ba54d2527ca682e458d532de29d3f13f55c2ccd314742cacafa83827695835d25574a38b92a65f44398b2b25353f1472cc469560315250da55ca997d11a9fa76564c58b94b404f8a751c9683692e4acb3a769f9433526545d9592f262c4380bc95a4a2ccc388758ca693d2ae6a8a4a5e15d2e654cc095519a838775142bd4f)
(br 146
(k 8 27 0x4ac2e4a90e23041aa4d92a1cc4b8a71969b9410d55642c226451a761dcc084dd5d04f8c34f4c10a5276504c79a14fc1b58d0a094a33d2d1832d6c0a5609b4ed7d0d79872f2604af916859ae1426682824789119242c528cb2ec4a8712b21cc5787b0ce524458d314e598b09531664dd4703e8a399e29cadaa610b58d490cf1b432c812820fa9d8d71820b94fc5bc858cf28e205632b20d29b358ca88c114e57c4989f54cc08a315e4ec9f89f98619440966634950a58d35f49f90a17228e5998a276147276a996655c9f99a0b199e30cb34dc35cb1869a1630caa88516752c9f8619462cac08c509530221467a6e2ba57d610a50cf2bccd31a50454d3b0b1ade5e4b94ad07)
(k 7 22 0x5648b18211c3b8b98a693f30d2f0b912a18c499551822143e93f09f314648730b7986478cd0fe2950704a8bb0da294af04a95e6294929e5749b87d25a55442857a5e264d709d1821646a8650fa33c3893f2c217655c8b08e15c3387713e172aa860b3a574969a60cd41c3d8991aa1f4458a317233c69867a9a4b4b3))))))))
(br 106
(br 103
(br 134
(k 8 24 0x2a4558cb2ae5fcb998313e5942ed5b35220c498524ab9769b8898831166a45089f4f45654f05ca7e4dd2b04fd491665d93d48c2265d93750c2a44d92309b204b29532ae44ca78a14bc0bb25c5392b4fc9e8b92ae20c8bb1a19621cb594325e4fcb69770b316248ca188712629cb1af615958cbda6e1724184599a246508538b925c5648baae4ac6094f51c4dc8b9652de29c2e49719a584b493d13e28460ae228e1ad5244995906f12620cac8972246696d3225845597634ca78a713e28551)
(k 8 34 0x95834c21d6b2ae58c9589b19a22e3fa9205986dc551b4891265d88727e0f40de368930ea21c9b1594ac668959860da3349149426c6587b10e1d466aea17604b524488730be0b44d912458494d329ca90a72fcb08791061126089f8892ac4948b89a15246820cb30ce3046593a15245cb108bac25056d12b064d2b2969f96627e8b8c316228e3a95108220ca10c3026cc35243684132e23c6595220ca781b4658bf495631764b84f4bb18629c658971472fc4889d04f2cc2cc4094212eb68a49264f8b088312b22e5d83f8832461ccb592f24a34ca383d2cc2ed591615d427cce8412d234ca386203d09b2ecb322e1024f92512b13e168598e61762ea9217627c9705d91721621c8991f0d353c07c3f89b2564482d52410ea486528229ca7a9608f91a5d82b1364947311722c4b8494959910ca5b4a18a728a53c508ba4fc4d82d0521cc308970d2164a085510447c9f2a4b9))
(br 95
(br 139
(k 8 21 0x12248c4088b09128c28c9f94529e4ecba89151c1721e88d0e61024b92f27c3083a88b256668a38cd12ea08524ba965081514991823145155714954c224b91491745457d15723e5fc2597d35215cb497b2ea635230812fa8992b097ae227d3d11f0812d642d49352292b88b8a56246c68a4a1a60cb28bba7a24655c658a731a30497aa21724f5455845246989f2fe28c6593d51c2e46295124aa082049722655c21d3f0ee21a478610e6104538a319a164314910ba0ca468b95b4bb)
(k 8 28 0x2a68688fa8e9f8c314728c1775bd492ca2d2a98c69821fc634731861765199323e5352f13f50427ea48bbac230ccfa4a2da47d5111f13e4bcb79435c442c27e60a5e56ca693d31651ca089910d2245c9a60b32a25d98d48c584a4a8a2c234c5c51f13f51c166a395b48c92ab210d28e9fa7627e51d4f1470acb1e9faae09e90b286304b8a1a5bc918772921368f8a7196504bb44c24a28e5bc6194329a5146692527aa489f2b644cab96514947c30a7e14727d71282545630bb05cac24f4928ce28cc3866a920bba4647d3f10d2ecb398712654c6989f09630c7712355c55cb596f2d25149d90d51c2ac2ed1f50447d4f0c51cd2b))
(br 97
(k 6 16 0x4fc5248b8b9854a2e0b60bd231822645c94d2eca70da2cc2ec9f8a12864ec868a31a64f82a51f4ac2ec5991e13e1172ec338a32ba4fc8694e97893)
(br 85
(k 2 2 0xb093f)
(br 98
(k 7 21 0x5c851cb32ae64c3c8391225ac4190b24609f2cc8103289f2cc5c93d0b35b4ab84f94629c27d2f1475049f80da4b96d2cc4195712228c5390e8b84fae61664d88ba2624cbb04f8a7204b984b2a648c8993b146504a394f22c45d2b)
(br 80
(k 2 2 0x5dd17)
(br 77
(k 5 24 0x9f34c8996d1661dc3987f0b220c4892b1625ac9e89d21621c328cd12e1c460923)
(br 56
(k 5 13 0x11703794e09d2046090d11a4f94709f564499a624466937)
(k 8 30 0x4f88d29c23c398de6cc2cc9f96d0ca1cc871620ca1b49722642cbb29e12e2ed630868a384b93e448592cc468a397213e28e29ca29a92da1948987f1164c82b63692f27a5dca288f0d24c8a725c518868ba1640199022e82d09a164478a35842a90d11651c4f97203b13e4c8b91d40a328a5dd6113e5b4869972d251cb92a24f57108113e28c368992ae1342c9471e412e5390d2340cdaee60ca5a7a1d4bfa92684cb9472462643696304692529d8b2262e4b69520b59572254928e5b44b85496623c235611dc2e4a3a825d85392f2741d42a86d0f21eccb97329e274458a30b223c4f8b92c466a2e28e17251d4b24655c0ca4b817445aee4f48911a29c1128b952172868930b35642654d2461528984f8ee334b99761762e56309f2741d4b132c113204b697f1128692511a1124393b2e224c4f8cd1622749100891bca734c5bd772c614e2e51f45c5254d0f642c2352327653c2ed0d27e4dd2b)))))))))
(br 101
(br 95
(k 6 23 0x2165d87511221c2ec3065d9472a25650d0ca5b49e88711722455cb90aba3e53c518ce15b51c42cc134c8d05d1525fc6093d2bc2e58d0af16c51c710a14d4a6828e34d1f29e27ca692528644d4926ab18db)
(br 139
(br 102
(k 5 12 0x504225472e25fc978a08af65c2bd5713a5145fca5949434b994f)
(br 171
(k 6 20 0xb92462c46784b84b90b614b49232b651cbf82894e14a9e8409820ee08a9e8b110b2941dd450e62e5a508591a6784b91e5d8a92e61c44e94f)
(br 163
(k 5 18 0x15b6146b8adb0e684c895115b304b89492765fc699232d2514a789d)
(k 8 30 0x5c8b8a920992b652ca98c513ea49750e2b78c12a21452bc4797705997729429481126634205130a52344dc2e4ada96ac84382c966a289e9451dc4797608d52d0d04c98d2945c8e612610e5d8c19665cc8988f0e666c8b02945dae24498d32e17cb49132e656c5388f0ee18a9794610d2345c9a605d0e623c5394a30c58840972314388fa177294a98932749d94f16f09f1a61e9592b633cb48458e618c2947715913c23c869766b8699514d491ac21711a625d610c52ecac8a933648cbab1217716662c27a409232bc21c5794511e33c750cf1f4698b890b08766c368cf2946b9765cca78608c50ca33ca788f21a3b8674892da434399690da1d4ba8b90fa54834c772756b0a50cf52cb982da60c4f9763054b2822b6cd9232a22a6bb90d11e3369bac22c227cc294b11ea48be8584a51725456d246524af2761724dd5915934d2504dc9796915956c91ac2614bb9764ec1b4d71525cca7864c9f2757f))))
(k 8 27 0xa592f06797617613e25c13eb696328a33c42d592ecb3152166a3aa616b0bb58492af626aa398b33e60c61a8209f19d6f04e93e69a3e55c0a5ac6598599521064b9470c68f8aba1628e698a30cf0584672cca69350fe25c504c508d0652cc629251725784f9a623d1f19a5d897ae625e3ba920438cf47c6188f9530f624c6198a2ac4e966538858af574a1811eb7ac24f44e96726e54cab8194bb2d25445acb1a865f4499570ce4d4cf106292564b9a8e29c518d32968682cca396f0eeb195d25e0af2ee979630b347cbb1469188f85acaf584db067ac60af2cc97057aae6d8a32ba5fca1937296a793b059847a5e4346092519a0ba4389918a4d44b88b2ecab8a31a653d1304689794911e578d31165a4678a314e1622bc4bc7728e4e89f43418a36a6e0da3e8b91422245294f161494d7)))
(br 96
(br 172
(k 7 26 0x246468be89188fa56b88a32ae52ca78992820749d98a35d612ba23e225252260da55cb88a71ae2fc5c87328a23cba818a1dc5f85c96629c32b62494a29132ec3981d13d35c67941584618d30c528c4c829d6127a28c6288f0821ec6b95d13e5046994a14a18812e4ec9bac2124898632ba28cc51ae34c6194513222a2e0b32561c51f1ae574698c319e10423e3152b2e4ba840ad644d6d)
(br 176
(br 98
(k 8 24 0x5ca2e25e8688592325e56cbf92505f45cbf1170bb27c4ea3e25645c8fb3e13e9b85bd1714622e5f8bb9534bca089d09faee86825e4097f5dc4186f1122e44e94d282ae845cbf4ac2587b15624cb30abafea78408652ae0232169f95313f48c20d3d2865d88b8965042e445c8129425c7b13a23e5ac599372ad6305fa5629c868e613f2d654caf1322944e9370a51264f89192517222ca19372164b87335c0a335c3c8974344595725e2943284f9022e4559370e69d8c7820cd723e5294304ba764ac4ed4f26e60ca694324c3196b1022fe47cb311729d4b)
(k 8 24 0x24605c90223c8d06235c618a316229c4ca2e13a3b8910bb12f5b4bf8c319e1042fc8911345cad87110619e5382c53d27e24c5f85d28a0ee5193b2965f4538af35d0d05c420c4e9266b8bf43420d3705fb1e9e845cd71764dcb6a1622e188c78bf114be93e116204a50651022c8b189f2fa1144992311e5985289f1562ec5788d16630c5f98547c0e6224bf2b620c8f9172964dc20c2ec8d27e1763b83517e07110654cb897727a194b192f4349195e23c4593735c4344109a0e65985914a3684f91f07945c36a4a022ccf12628ca52e424a42c8f9721044093e2744b83108a1b43b8bf1122cc75))
(k 7 30 0xca9b9892fe5aca796f18a1372ec919470ee6b9170bf29c5886294628e4e8449a622e2c8a38bf1a6d4a1a19e4f84eaba47ca5840a5e5049f8a98b927e34cb31535349587104090d45ca38d70f61d4398409322a25f91f1564ac9f9c117229525)))
(br 146
(br 102
(k 8 29 0x5652b0204911421ccac8a532e5d8c30cf1ec2952b10e62d1713f2ac21d610e20a4ade4353f0912a61c495a2e2764ad612fc11ea393617533c95a6e3142cc51c8f29c45c5195e0a31768b8a9ac252c5889b14a4dc5081dcbf1765393215d282534a59652a2a39372a617eb098b15e44c3887b27630d2f0a105f92221c8f0b319ebf840b16176b0847a6e2ac628488e22bc2ccc347c12f33c21c4486f1422acb35245852b14a11e538a9026ccf21a50c8591314e5b423c571564dc919762a4c5aa23143d8711640bb33c4993b23c4b8c318a2244d8770e21ec548a320c47cdb)
(br 54
(k 5 19 0x285172b64bc2c9470ee20c5489b0a910e678db13e2ac3d8b118a35ca5)
(k 8 30 0x23c0ea28ca54ac0e8732b648cd72e45f95112343427c9703f9722ac589514dc8f848ca32bc564c307312b30c8f81fcc517e6b87d16234c7709714234c488891561dccf01699e408528d32cc33cdb09589f07a25c7d0aa1d44888108262c4191f0f619e6d9371562bca908599e2ac3d8771b62e808925c14a5c8792ea1cc8693e8b88f28c5589b0a329c18a5c8ab2a6434a89472469785597e21a508b0962174578cf23e22c5497616f14e284434ab14a6289f13647c8b87d2964dc1025f9892261cc1e9512b24dc0de5387513e1e4d698521a18c419511422fc45a2e5044fc8695618a6b97609f434c31620870de4fc25c0b60ea489761c4812fca5886a6e1ec2fc4f116124c50e62565394115630cb30a108129caf11f36c1cc5d15234c4793209f92f0a64dc4399e0f4b312e2ac4081aca712621c458532b66245594112e0420497636c508d70f62e465)))
(br 172
(k 1 0 0x0)
(br 151
(br 71
(k 7 30 0x21a06a33433c15e5091a1cc2f8870ea1f4538ba2925486d16f2b642c89aea2ea9a8b10a12644594d2ec434c30a934c45c9d10d1761bc4c8d32cc47c40859a6a4f886b1a15e21a5d8a31a627c459ae13e13e5d9721530a75bcc594f27ea4a8e17e2ec9d95b0bb33cb488b2825442844e8990fa1c4588bf45c2fd131132cd3d08f9a609147ca90b345ca5)
(k 8 26 0x18a8b8cd09a97545cbb1360b3434bf1352bc45d7f15b48c175510bf42d493620d728a62d711763069a88d09f30c2ed1308d2fc205231713356129a17e1352469f8a735ca595105fcc51162c44d8bfaee869230bf1b41b4d71522da5d5350d717e3e842cbf2ca44d690869435b58d28a5d82ed232bc5fc6b89b2962bcc693512268c9d89d1566249194a11229615ecda1a2945389b33445cbf8d734c9919e1350a526a5c98b19e2fc3294545d4104089f044afe52c509662bc2854531a504bb11a2c4558bf13a334618a947c10d2deb485bd0d1664dc389512babb89d1a6a495b29a294b88b9246514a78cf0ab50547))
(k 5 15 0x24614e868b913a294898a926a4ecab9412a236ca3937)))))))))))
(br 147
(br 82
(k 1 0 0x0)
(br 143
(k 1 0 0x0)
(br 134
(br 109
(k 1 0 0x0)
(br 107
(br 98
(br 148
(k 8 22 0x2662b46489312f28c27c4f54b0f258c3796b53415a2e4ac8d64bc8987942c28c4f16151c53497a7e10624d3b0569614bcab0519821463b9631721643691345c61828cc13369189ba6a2c627c998608ee13e9f8c307b13c1824f94619b4f52314b2c2ac89795912f52c9a8a31743051332c4d4a585197e4a827435a9a2549784fb4a20424c6d21632c918c31062ec5c8a712f195a3056a764bc4f46f2462049f8b916168c2e495216346274c306f27a5855904995e2b44f97e8389d8ad17e4d4a3949226564a595125e4b4bd)
(br 176
(k 8 26 0x48caf0bf12620ccb865860a2e0f62254d12e5a456d2f0970373049128c08402d2d11a3584e96b41c24c5f88b93b09114c619464bd3f2564f84b8af1941acad85f13a20c7903c956132329760af24c25a5587b2661bc8ba5e11a608a497e15692814c9327c32c428c113e418978cb30c17e4992541c6d04ca8a2f26083284ca4660cab8c10674cc498830651653d25625e429251462b4a70389565bca397309727c3688912310a27c5f0861563986f12342cc9885ac625e928519254cc27cc109f45c1c4ad9232164986091b20c25c1ecab0de1fc1c5230972eca686d1022344f88927a20c329860c924651a0e12e15e3c83ca9a5ac9f9071822ec42d991221224f816c4b89f28cc30c31eccb1dc41c9292d2c629a3984e9861868d838a4615a9e8429230f22ac5d8be27a418928971761c54912529cbd)
(br 164
(k 7 21 0x29a13e5f8a30d194629c5598d1a32bc304890c313c48c9d0bf60496a5e2b6ac857a6a2b65649fa961764fca5a7a12f3049f8c315627c51ae60a7305130c094626a4bd4d19d56ca38bb0991562544f95b13a20c5d90a15e296518ab13e4fc4ca9e2fa26573055b3a388a784f97e6083d8c344d1b09727e0e4368bd2162ac578952ae6945d91325a92831a9ea5e18d4bd9d3265fc4fd1b29a494cb)
(k 8 25 0x618b3a5e4b4ab89f306594b4b1a68c4bd0b31e10aa38168bf3525cca396345c95896a9e4dc4f53b1692b6a5810d2f193514428e28a368ca5a7e20e44ca394f26e30c428832c64f46f07f27a24cc19bd06d5a4c286496316946d5b1374b448c850674ec5a5574d45a446c8592f214a38c2a6e276a5846a5625ea78618a715a52cc916315e378931064f4604bca6aa6866c5794f1ec46c48c5730cad95f0af0bf30c53a2e246498c792e10a0a29a98117ea686f08d51c45cb48be93d14e6444b8cb2b6b593e2d22d2b594734a6443c88d1175157f1b90de0dea298223630c32d232e22f4a3a5a2365a44b51759409128c9f0a64cc619732ca2243292317a2545f93f0ad4ad3b13512a2ac9d95f28e12695965226ab86195b3465cc4292b1725944ec9ea9a53c3b96729683aa20a34ec85883266192618bd1591b41b4ad0ee6944dd7d15951c42d2d22645c684c125e4fd25))))
(br 94
(br 131
(k 7 24 0x7b07b15915224d23306494a583f0b142caf2d65bc8789586712e0ec2797b2fc9f88591e1622fc918c625663cd306984e0fcdf93d1625644cc6f5941265fabe15c1ec4ec8513b2bc1995f19246c9f0b598f25c1ec4b92556c918b3b5616c2547732613a215832965ec56d3f0ae4cc4fa5e12a12e5890f26227c34cbf2b212e9e858ae22c69184a8b62a48d84e8bf19cc3)
(br 96
(k 8 25 0x12f01e47b29c6506a1149989e8c634c4ad0b06b274a384e853a5e43c8d94712e61820c792ec274618820d6498b08a71061dc95826a7a4f82043195b1764cd2f28e28ea68932465f4850aa8c35849894507921452d5728e45c8db0a16b1ac698932b44c41bc4b8c3097274428b0afa46c858ca276499230b2ab69e99526e524b106184ea9225e578ab9373129ea8a4a4588ba2521769792d21645c9891b44c59427d8f08f43c858af28a6846488328e24c4bd2313d32e52caa8b115a2ca948b3a9e51495a9a0b148d7d14d4ec45ca597d1475555109f09f4bca392315e8d92a10610a45c4bd472c44bd4912f1023588592628e8985692a1624bc4a89f12644c9994e2c242d2b0329624bc488792ae19c958954ed25)
(br 148
(k 4 11 0x4a82b4ad9a62aa898c3266978568ea4d4c2923)
(br 141
(k 7 18 0x8b84a817a5e4f8830ce1525d88bb4225e3583597e0e6192979560f64bd8b098b0613e4bd171762b8618cda5ea682d8bb48c4c44495a03892d4d434d451351cc4d46f4bc5596310649460cad8a913e5bc4d4b910649447a2e2545d95e0bb45c56861a5e1569198b0bb20c4305691226a544ab13e49547)
(k 8 33 0x27e618a913e2ec524d313b15c525730c61a6ac8a4a5a09534caf0bd89e44c9d86327e4b89f844d550a22e48b88112260c5789f3025f46494b4d4ab84ba164b4a289a92a226594a28c912a1ed3117e1614d4aaa9a12e14d52c8f4ec59c6709f332514619472664b52f0ad92e5f4969315642a23d8512aa17ea69315242c22ec5789f34a4787d122254dd8e21924fd2b4941ec9e92d12d4c462c4c4a59710de1acab93d2b22ecd325ab58999314bc2ac97a8e5cc4bd1312f4fc544930d31512545845528a3240ae3d8934945584f88f21e5649f8c64bd3b1251262269fa2e0af1ccc39472c64fc498ac8b38f612cc196b2ae24c9b9a6545692b42c45155f28e0f6cd85787510a2544b98b4bc5d897a6642d23)))))
(br 86
(br 152
(k 8 27 0x20e16b20ea89292b653c9b93d28e11a3aaca48c2caa8a9a14d2fd45085aa260846891a8a2485894b4b441c65060a8a64845cdf8bf51419c956545445899b55c48ca691715e5844f44a87527cab86517e9a8558b797e32c248a327e34c4fcaf22641d1b04e84b9964fc32caf1d444dbf1822ac69a5e065191144a38ab2fc6583d99213e2fd4b0c94bc544ae832a2e588979a512e254839462ca4fca58991264bcae95744c162698992fa32c499471462ad2d12f26a52cac93729a51c4f1654cd2503f96228c2b8a915e11223c4693229a4997615624c9992b11a5cc6097f2b653c8993720e52cab89aa9a4bd0f)
(br 148
(k 8 26 0x27ca689112e1515342192f2545584b4cb2ba4cc5754d0a65898d0a893e534adac229a2c8a396b4fc554bb0cb09f305851610aa2ac5d97f34645c5c93f2761652306092a5f46d09d04a8f643c4f84992e4cc5795932c5652d0da9a8a799518251c8b87708a6449e93b2e64b4b29132c21948595530a48cbf15532a29a51c85a961dcb09170d34fc24d8d2462ce32d3532412f1b54d2ca5844687d1761949189119623c12a2089735a4bc3e89111a23c969826141ec7718c59462ccb11324c468531622ec28d2317e3a84b89f08634c378bb0aa3245f93f12a1b4a9053d2f6349d88d27a1626345faaa165634cb18b6e44bc658c96542452309317e5444688f0ee328adb0a68d07)
(br 176
(k 8 27 0x65832c9925c8b90b2b615c57c519821462adb715e2169988b8af982698498aa8a29925a44ed4d0de609510d6234ac8990fa6149693d07716251c9e8588f624a3599610a9a84c8c12fc06b1eccb1d44d43527c32c5a4932a428c5586586924c44c3791b1ec998978e209732d35051aaa57889b465fc25e65ab691832c6091a6dc8b84111e2bc558991265d8518971621eca714509f3245589315e2ec42889a6a146a68590ce2fc9e951152614539120b134c2789d04fa5e4ec9e9130cb45d5b0452242b224c6525a9189f9252fc23c499821354bcc907507a48c64a161922fd4d12f29a544be8715a46d)
(br 146
(k 6 18 0x4ec4ecd312621696865abe1263989d9562ae519131824cc32d471552ec14b614c145c41ca6a5e2ae2bcaa93728e264ad893226648a88974d424d3f)
(br 171
(k 7 19 0x1bb167564c48a913a26628c3f8af48cb28518934ac2fc1f8ee29a514b2af2276d389dabe151514c78c93062bc9694b2268582754d51c4d4a6ad225a5a52f12320e2bc478a72662466594713c2465f94f21e42c96836a5e1328d89d192558a289d3725f4589692aa14d1eca38c91629a8aca5a28ac894b2264bd71)
(k 8 27 0x13560cc894511a26a9199f14752c3292d0a345c146609a61565384f8ab22e48c8d94732c48c588d32761f42286532646c379b52b64b4468591126441968db0a9e85589f55451c51cb3a9a5948bb12162534918771265d8a294b42c42ca284689f4f5070a3ad642d1316b028ea291a5a52b5345a53d0ca5fc4d52d1355cc8994f22e554bf19b13f4bc4b8890ae0d4a684487f09f25c144b902e24c6d12f6245ad0b03da6a23c5c84f9a612e218a3126d188d06d52c554978de12e27c5c8931d45e45cb0a0ce6ec538b929a24ca89851515144dc952bc34ca69510de2e44986d15528a9ea0e117216b592f15214ca288985325e224990cb2bc5193d59408d57ccb26a4284c85c95634c8b84a92612ac390b25a27a898a913e5f8659472461a651c8b9233241dca30ab2e483a3618532aa69350ca234188b92362b6968992c4185534478da1d43b95528a234578932ed59))))))
(br 74
(br 148
(k 7 26 0x25e28e24ccb15625c0948f2464fc25e3293a0ca2e86d2c45388bafe2a4648b912f11ea78a3024c7b0de23d4d06a0c1654a3917246ce9510ce5f817e978cb162cab461a62ca608698c33224f43c96909f2fda50af674ae85d0aa18230c9d152324518b941c2fa28d4d15252c3292f16441c618208cb18f13a8396229c071694b11944f48f01e9622c93f0aa644655691071e44bcaeb462aa51b120ab1c4d88c49622bc538a927a2e45fb1a0e253535)
(br 152
(k 8 22 0xc10d327cab819a4625e53851a3620e544c30a8986548c9956296634a295e2d659424d4b2b2574c6885060acab497231a2b2a892f2966580fe5f93223c5785929625c4e8cb1723a8a683b8de878d88cb13e29c958971a62e45789d4d44bc2e41c95b26e5144296b42c658a314e928b29620b120c8589312e156979070f229c5788b98f25e928ca03f93232cce94d46c4b8a70a934c478659465741964c8af33a2fd6928e22e6089191a29a85853cb131a2144c93d2a24fc51a0e0a395215c3d94d22e27c5387a28c578cb162928a58c126a5cafa152236ca8bf13d5f43d89312532c514ab12f51cab9652b241c1745f8ab42c99869a9a3469194b0990a31c4928bf4d4c9)
(br 164
(k 8 21 0x25e6192327627c9a94715629c182518711620c11bcaca0e1d430c5d08f2bc146839962b29289904c9862bc69952112558378c312e2acbe8cb5cc290af53c5f48389315515e6098910a494ab8b12fc34c6097206f2ac3d9571621c41ec449230af42c5898225e8d83d9572ca1c48da8a2caa785f9a625e29d170b14d428c5587b3164d52513b2ca1ec5389d95653cab93728e28c8b93514d26a44c54a36312b9afa12f2ac498c10de5cc838d313a3b89d92317245c5a52f29629ca39352262accb14d17d604a2a7a1e83064190712f34cc10f62ac5489909797e51852d1b06d107304b128a6188395732c2ac544b11645391a1451694bc999470915548383da4613ab284c95255ca30a35342745f8a92769a90f0c308917e9790f2ac1528399617e27c5598b26a9285f86f30e2aca68a6a6a51441d2507b27cab89d1823b84bca308645c9a92534c0de6095729cc9)
(br 100
(k 6 13 0x2362a428d2f2ae0aba7ac684fc6532cab13524c46c6f0a352c4f49a9572be24cbf0990e61b45f90b1a624c3f93e12f264a715541c55d25)
(br 184
(k 6 26 0xa6830545234b994f0ee41c1e465ab215e3291b1561828b92f13a1b4ce95d31a56c588618cb4f4be969099654b286589914629c4b92f0ba7145796539a674be8b10e255535)
(k 8 32 0x22e48cab96b2be4fcc68932b64cca394f2e66848599d312b48b2907167306b4a8a26a6989a92332c46ca6a962368986582fd3508a4ecc89329e81862fc9912e53c698a715e2e446c9f4d57d0413222e4b111b2ca48c5191327a52c8d091a7a4d5550bf29a51c51851d4568c6190b2ba59ca58b10b1296b297d2266089994726e554618b13424d4ad93f49459c2c57315b2fa8d88d27662446d3d14530456d252161624f4be89d132838ca13228c5544ad4d1675a42d9375145794b21627c6fd651911b4362b4a6a29c4bc555452a41e48399618625eaa94d04cad29a9654f42ac710af19114e25c578f292858cc32464fcaa9692a231a9eafa1352140e66590f26455d250e2328a587b1465444c91a17230c5385c92632c3889f0f66988391b14d654c09252a24d46458d2c559))))))
(br 146
(k 1 0 0x0)
(br 54
(k 8 32 0x44a6a5845887911e2a45782649d09315223c4bcaf31a114b890b584be861a5a1e46519d11e2bca48711926995917641c5f8752520ab13d0f22349697d25e2bc4b9621a42c88111223c24cc91132fc4f8bb0652a4c894958413a61857996196838791762fca489f26411a328410f22fc5d89f2bace8648ea0e20ca9890a19641c94ad2b28979651922c54d04bc850de6e4d28555949a92d2fa4a4839690f25c8648fa15e2749194d2921f45c89113e24cc1)
(br 70
(br 178
(k 8 29 0x1a528e29c2b8af1b934c99a5e1764c9812aa62cb88a4aa20a66589312f55c2144bd4944c4bd2d27a53424ca304c90a9d85c8af41c4bcc9064a8a08928cc126242c115590bb1ac05f2241e9311560c410879322165451525f9131455443254d0c129aaa8648ea1829685588997e2bc27cc117628a6493215e27a619910f20026593a13a1523290ab082e49d12f154ac95d25a2a4a6a521463241e4711762fc948a68a4a8a5c85c90a44c5385c8bb14e4f4cb04c89e34c3d8971922ec539571f45345916114546ca906595232a9613a3044c9310c61f42c9492b20f415245c278c31942c93b4b48395d1262e4a68a494d214b1)
(br 44
(k 7 24 0x19628c839230a21ec5d897156194488b0819da1176428b092e22458531192154d68a4b6a6645258105b192ca9131894f47157d3625492d055d452a4515ad2ba6948987927a5355102a94623c5c8a299641c32891204948b1)
(br 162
(k 8 22 0x2b6ac9472ce2a49881442e45f262734ce95229c1ec9909f1c48515932409f11449a92214b593d24651ca898210a28c3d88f176224d69952e225c5789d126624648711d420e548c11dc2a42a54b1942e427e42ab25448b9a32ae46c2fd891925c5b911b09f4bc1e4b911e186548478ba2ec5385d9323785782e222946608a70c14f4ac8194c310a5482a4652ac28cbb0ab18629c608a30de2ec9914715e2ec9584f42c0e2608f202a912bf8931761e4428751226445490b2fc089304450a30be23c9895e1dc498751520ca5f8518a71222646590b0c61e4498751eca68448a715224c5182910632c5532561)
(k 8 21 0x20e0ab10730ca929a0ee2148394d2c42a4970bf27c154810a490a4e8588ab15e3885497602a932a49292b223c388a732448cb955409a55ccb14627cd49614c41465841686f2ba25c8115e2c4134429832564f4ca82d25a4c4b093e1c4c104c96b2b69794f24642c3f9590ee2928386f22412f12312932c85ac2969810c11543794b15956c42aaa5e44b5571122aa408554770aa92d28e3b996564a585893f2a4278bf112a886592941c988ca2a25351b))))
(k 8 25 0xaf099146146619120d622614c838e21e4cb0c907110627c4a54b204499822920c328c9f214478aa810c9aa5e5186b12625c585130454b447821a0e22e6991b043304378850f23b8518d31d411325e0ccab0ea41c6087b192658ca1f414644828d2f2264b429644c989126486b15447935156112578cb10a194a7077001c931566443c90721627c2289910a3b8aa871534215490a23041453112328e1744285126a15e328792623a99630cb10538ab13e6594b09f4bc1269a8be2bc47832a620ba1068989f20e64824c948a71869faca0c332c419070ee204ab83b9561743789f1a62c44792e224a90a31554d46085d10a24c918cb2ae41cb9))))))))
(br 95
(br 52
(br 148
(k 8 27 0x872b410a5688d12a5746192f53421834c6727a83923042895554c892215a9883116624609155497aba4d4750ad09a95a33a7e0b95744f88587a3c84f84897ad28569820f22ba468bd2bc29c27cbd12f2b49aa5a13e4d4498971222bc4a87911a1342f8da16611a518850f2122398af0ea50c3f8a1a266286a8af0da2cc44c5953115f4f436ad610a5749e8bd0da8382e8ad50c0ca5698212a408538951866285744295a1bcb9030ca70ea838cb27c25a56a6a0ad544b293d2aa4d46057d0661254d58c0fa6a8a685115532c28c972145844baba3146ac4f8be15a0ee629822c20de609310c625c5349f69415a4b8a917a17c6288f097354870a74b427e27c5f25a2aa3aa5e0fe25c6a92f1521d42d8732261aa618da2a20ad254519aa25e628c10ca4b45e966a38618d318a4cc9d8ab14b2664eccb047ad660860b1218a5e860a5e17a314810ab0f627d4d0c31614ed0710729a4986a87b4b50f)
(br 152
(br 106
(k 7 27 0x45c3b95a304bd8635ac998590ce2165983fabe2145187514b24cd08658a32ae2344286f051966568b917aa3828c5f4ac2e45998615a4acab0773165383569295aa684f55d15d594a69a14bc1b41e8b917a17a42a6a0ca57451cbb91a4a8a695122e51d23)
(k 8 25 0x6f26432ab49a514529a6486d2ba2d2be84caca164878b2a6a0be9522bcd0875126aea4a0a3a5e4c84ca6a494aeb3229a45d5116b14d234b49724a8a2ac228a608b106722e1d4878c125e27c5890a0b212aa38b115e304b193548c23425455ccb296a292f32a075594cc9a55f445d0f09544c1d4151235a42e53501a2cc3683b8b92fe44c3d09526a4cc5794e0a210e32d451662c449065a6a1268b853a8e42c47846c9344c2a4b92462548511b15212a838c125e226469bd10a32858d3f28e584a689915652c58c518970ea6b4879471262899528a55c5ad2f34a1744a86515f4d52505492a0eaa293503a27e4d48ba4a1b4899925682652527a44c698a308f2bc918ab1862c651c9f9710be62c9192b42cd09434b45942b56911e2d24a8a28ba6f4a884694553441d6112b6d42e51b12f44c968569470af4b525042d2551453907324bd))
(br 168
(br 133
(k 7 27 0x13e95961514322958b32e256895b4a1b43e88517a3341f4810cb2d2194c12ba2cec29632fe12b4fca39aa102c18c8aaa0ea9194b1614b4a78b2810cb326628d47172224b38aa93341cc185ad6552c1e4d09820a30673544ab22a686683695a2f457a5a9288b8609552f253c5e9661dc6588d2d248cb893f44c44d7d)
(br 139
(k 7 21 0x11b21e1f43a8cd11a25c29cd516b2b4a5853a6a17a354369722c23543a90f11e4d57716117f51d3f16b122918b386aa564a8b093532c2b5131a10568bd302225852f21e4ab966514dc8a2b260d52cac88ad4fcd69351455dc28e9a8a718228ec8ac618287a4a0b628a4394750c132a295f2ae584608c532244c6a93f0952cd3d)
(br 145
(k 7 25 0x19630c114bc89a855aee234c495a1aa9694359c178931bf534224d194d0f25e424cc120e46c6f07709c28c658c63462c65382f29a67c498a6af2da82356718a2c45e89a1632b4b3b222ce554429912864b42a54529e31429c3f897244870951075546a8be26a26a4a8ea1671aa554ad2e41dcb194344c28a3b8a69aa3144aa8e2aa28ec494d2869f84a90714d51cb3)
(k 8 23 0xb32d211324c5ac4c9665f4b484fb0615a51a8e27e3d89f8cda8e8d8a395753425c51d132ce4f4cb1691662a43542c87a27c588b912a194194bd15e236c18cea9a314c30c312e2ac59a5a13e2c29f89e93506d08d2245795a15a5e8959aa0fe4acd69351869fa9a0ad254b34ec28e5f4cd85122629c5c88939a1665ad5533a1ec4fdb925a0c328e2bc4f912b493b4d421c26aa39665a43b89293e514b39910b2b280f57d27659c145912d22354d1bc04f98aa6ac21469594315a114b192d27a13e4cca7037a9a5c8959666085845981e8928ca12a5c8990b33542557969427d6739a2ae585691573025dc369672264945117f2262ccb39256e44f4b399604a1cd5518131664ca5a7e2aa9da6a27a60abe0f20a327c8d2e60fcaf8498de6ecb184698618c535a11b91945855509f2febe84f9960a35353f1552cd07))))
(br 146
(k 8 23 0x5dd732364acc99ad2f655c57c9fb0260c2965559915d51caf8aeb1227ebe89a8b2a7e59cb79832c6c089fa8a1266983cb0a326d282cc931029688387927e58d774ec2baa397d302514bc8c93066945f58525a55465d9310e28ebb8c4ade57d6b0650f24b4aa87d10a514d28c9304604628a3a96204ea9352ca2764286d10e30cb38bbaba16b2ee59d5d5f430d452de57d4d06720e12e41cd0a8a28cbd94b05e9865cc298ad2265bc368a34fc595910ad276a68a69a629a608438971a6304588a913e1e4429570ea1b55d19114729a5949a88119aaa9aa13e1925198a19a2b46290743c1f4448c515a195810d0a8a52d2d4bc1b42bcad1aa192ae830d5d5f4bb8d093f51496a2e07914d112ccb0e1bc409a10ca34c498af2c657441cc90ad3040f2518af20e224c51475f415abf8b5aaa968af9452fe4acb592f6050b)
(br 137
(k 7 27 0x31259449a5a53c40aaa60c369572fa50cb194b1994d4428ccaf215a558c196957c0cd81049a5a8b89aa6612335497a160821b4999855742d2694cd2ae1945e98537e624b784911a48c6095d2faa38248cd11a3044d51b3245550f)
(br 101
(k 7 31 0x18101dcad554bf9470752643256727627e66a8a5f41dd650cd15243c4f0b8a8a1484b866a461e461a6a2e2ae83f8468ee2684890f26a1d45f07518c5889f15513e0e40a85d0e618c2685f1921e45888a27e2642f8cd214235070468ca40827c2fa8a5a4ae846a761144290f0b2608468770ad2154d0b4a6a27e268da0ad514a68811045a47d0ad2d2234aa93d1321dc1985f0ce1352b4cd20e1d4d5)
(k 8 31 0x9785589f3145151b21e28e335910c5574be8c90cd1fc1fc60a5a17a3590b0c10da1f49a8815341924f84f2365cc9690f15e2a4368810961fc4b8652462144391a27e246668a294d234930a311a2142d88715e1fc4b853166204328c15542f4630bd34c24c698629462c5070b116651c51860d474d41d463102604879aa0812aa838c10852b418a8393e1922444c9912d6314a31a613e49824c813542f54709e8bda8a97abe15a558a38c52f28b8534c11a64b4438972c6334770910c13144684393211a6482495a33421cbd10718c2b57948c30427cc50fa35466aca0d327c5e85e9aa9a82aa64891126264c992b34a2154d1a655c2f4a31552b46085ead220eae891a5a276a38a2a2e1f4328a685e9129a8a6afa10251cd50c51aa3044c92d17c4d50f1073357f03d93228c3250708517c4b87d099194234d32a4a7)))))))
(br 195
(br 154
(br 106
(k 8 21 0x9f18b25c538bb0e634c57d8304f98644c6d0d31e418d2912f4cc19c65c39ae668c27e97a261e4698dab061672a21ed695244fc5a46d60414298a4a17351c6992e14928eb4a664382ed493068d89e85f55124a5cca4a620aa5fcb99495a4605bd31a53c25d551591b444c98a364ed630b1897ac29896b3026348db4a2be5843697d2d24c42849ea9213e998a4a5e0bb34a32c9da9230c9ea8e30224aa89590a32ac5f45137a59c57d3d0511b44f5331474bd9d5345a444d3f13f28c4fd4716958c0bd1b3069683063ca8e2649786727613ea484ba2e0cc51cad0c605b2645697628ecb89d94919a57c948a31832053322603392a2c4898891e44c91b2ac0ce4b9862763d84ecad1fcb3)
(br 151
(k 8 28 0x16522634cd18a731666cb3a7e0b495a29d6137a66cd19672be6c499aaa332c99831794f4665c733a2aa2b29fb022eea58b4b1a1762cda50569966d4e398133a2545c96516660cc999b514a78a785fd81196b0a9a29a5dcc0889ac2b88ac96729e60c9fa5a13d5a42ec4cd4f0a11766954753428e2145d98128a57c6729634c65aee326584cd25aa48b28bd15e29ccd9931a646cc194929a324a795f2962ca28cc998319266cc691b2e234cac94b5ac2e6a3a1e22628ca48d313e324bb15f28e53ca69a54f531)
(k 8 21 0x29cab0a727c144b92d228425c1ddb72ce15a5ad3f0c328e1549f8a332ea68618d62ce68d3b1492628b85193e13e34ca494d2ec4ec55a66658254a312234c578429725e8b49662261661465589593e2eec1a8e59c5355917a13129a4ab4228e6684c8f62bc9984784fa622b4a69a757c13e4cd5f29225c59b020a13322ed3131a2f42f5b92fa59ca581e49f1cc694b13021429f8c92ee8b8bb94d22e6949598d2ce4fd3b4941335441664fa926e46f4c90991e451a4a514b492d1866284c4ab30a59ca595937e34c59c4884aa566183fad22cc4c53f07e2ec2be6289517a4f868d4d3724b49f8b151d1b)))
(br 133
(br 172
(k 7 19 0x1ec3f81ecab19313ca30950af00cc30c319410c518a617c00c4c53f2965ac6295f44c2aca395f29e314a693b296254bd8bb15e41cb3163192255831251aa69898883a7e25e899792e6346a38a390a58c9d94f16359c2cc2552513210a318c317f28c16cbb1624fade20e2ec3f94f186554438ab13e28e51869b421765797216607f2b41ecb318a9280da4b95a8984ca9a5143146a90a0b32ce928cb3342cd07163226c184898612e5c8598ad2bc1f)
(br 152
(k 8 24 0x2a21a6a593329e5146195f0665251443c899182254534852de12f44d3f0bb2e4c88bd87732cd7a8e25e57c7b04a94b196a386591312a2f58d2be2de2f4358cb1a6bf8af16f30c4b0d52c244c978b992a595710dbad62f6a6ac615158c5ad3f1252cc97859a8a30c518af14757c34da145c2344c8890f26842f97d0da1624a8ab0ea60c5e8850cb30c998bb17228c9f0bd15a0ca4a8c322632cc90a39aa322a6a561251744b8659920fc6189f04b514d085f17210a354a28b94ad07)
(k 8 22 0x14b1671452ceb58bfa9625ac68ab494684a6a7e1463265356b32c0c16cd2515632d470684b32ee92859a8ab996310725a2bc4f86d30c1a31822caa6a4a5a54719629abd9830c159ca59814cc51d4f081167316999712de15f55459c27d6b4ac5c8bb0652b4096568921960f933514b194f13352c59c40a5a29a9d82ccb1a4a2666593f0d528c61892972266a58cf97a3164aa8e059b22a384092b304c196713b4fcab5441963145ea8a52cbf8c32c653c4bd0727e648b19332d6314af896a962ee979812e23266a93f2d253d1312517f1634954b2aa3245854712a2e4a793b5f43042feaaa0e166254c912f2b42556b2262266a8204bb2e529)))
(br 139
(k 8 27 0x6589514b65c18aa89613422ccaf9630bb15a9493b17409524a6847b1748d8fe099166b59ab5dc35418a2e9252b45d87215a18a2553d28a494b393b296978254c18bb354929622c61a65daca02b4d5162624b89ad25259cd292d18a5dcb4ad6a8965276878b19515e433ec195f172958c30b09764f88786a976a48354910870c6604b88af2d244c544a1a9251444cc511a2d2978b4af25d8245131962553d25212235860a1e40827a5d95a5c428cc50fe1765989516515a8d8b48bb27c50d630c99452cd250b360c30a5682b53f5944692915f2f459595306254a493d2e29885ad3113150d0f564166a296b2264a4a18c50c54fc988491825845685f09f4946599208714523c8d96624a9d89530666c468b907e0bb20466d3f28c0d54fd4930c28c619962c25252913f13f49513169192a18a18438952cc2cc7314632c10cc34c432c4696321e5a4264ad2862c650cbb0cb62c618cd18d47)
(br 151
(br 100
(br 79
(k 6 17 0x8105f091134264bb3142ed5519c0f6b0a360e6a58a90bb1e42ec7d11e32c368ad09130427e2c97714e43c8d95926263495)
(k 8 29 0x4cc810a31fd610b2081584bb98a2b44a9310ca146284a695d10e5146697927662c3f94e0fe478f61662594705a27e6589f89fa8628cb98b328e21805c7b07b2545e8cb14610e0d85908650ccd93b11a29c1984b28e398599835ec334bb1490a49466a4b896b18232c8794d03350c534532feb08bb0e6b385a42994d3261cd670fc51c9f99329a5dc4fd731472c2598a70c52ec13259a6627eb38999825583695d1425342acc514d2541564a84b2262bc5095a5ec19c8987926643a5213f13f14941ca695f286b0859a26146538952b224a554ae9733062bca1899a8a6dccdaee3d94707e00329ca39333061cc598860fe1cccb0b312cbdb4604a8f63044c8a91462b46688d0fa06c258fe5eca18cb28e2ec1b83f26629d4b11328a0ee10c398a929c4a91b06528a2542716f5dc3145125212a4789f88f1323684c96f4c414eb7a0e292254b309e8a12769f94532cc3))
(br 163
(k 8 25 0x5dd7b0d510c928328911ccb31722d6898852860fc9981953f18c5683998204b9aa4cc31889142598a188d244bb0329665143f8cd1725e4998dd97612e4ccbc88549430c6311e2b45b0a491b30ccb13d2e23345087f3462345c8bc9220fc3194634624a555992ba6743c92d0c1524c49bd35e59432b4a1762441c8c33162c4598431691e4a28b0a965c4bd91b27e14527dab0916bcb2a9a14625a292b494d21e4c45c98666cb598b15a0fcbd0a4af64fc5d94e029a9a2ec9987305f08c770c62444fc19cb311c1dc60a1e0e65e833820a6630c5e84a91b15a3993e2f230ca704498a11a608399662f4810992661b4d299a0ee3044086328cab0548b930c16cbd30629cc599b0961dc628268812ec2ecab09f50c25c8d8891cc1e53308d22613e6189517a31899847a92574a286518a52c5252d0be0464c94d043254524c59c32f69f8dc8332448984fc491dc08d1b2cc87)
(br 181
(k 7 20 0x13e09f29c358b61070874fca58b62587f1435ec21db70d360c22625a7a09f41da52ce13e16cc69692866b43193f2b221cc197b20409f5149fafe5ccbb94b19a4f41fc4f95a65c4a85688660cb313d2ce31a598c6a522e84f4aa90ecd8989452d250c29c872f659c9d94b5c462c19469aca50c948a714610ec18ab27a5d90f)
(k 8 26 0x2aa1432142156526657cca96137260d69155694a597124a6c469408559caeaf258450a927445984899a166b48a48ea27e4394d069976b28b08c331545044a9259492a1e1822ed291670c127c8d93f10f5a44886d14d1f45984f9aa6e42e65754952c6945096910e5d832945314b2b0218a5c41aa59a9243c9d94329e4a52d0a71225dcaa9a50b360c4a90f252c680f2a1a522ee9f94f2be6cc41d6514d4ec2ca53b2610c3f8a4ade2d25e5670bb46c46c14d7928c554c993f1dc21c5a55520e5bc3b8430feb985088744c4a4554a192528a2d8870c35e4b98b7aeed182ecbbaf24c4cb9b13325a4968d532a6357114d286878559733325a49694524a226b28c314d43d7b0508cd3269f95514959c838c0a9a2923184093e4ec134a696229a29ca493120e354b28729e8b98aa8d519a3f89f8d32365d8430bb2e6438a5b2e2ac19cad0c35ec2ed132cd59))))
(br 141
(k 1 0 0x0)
(br 148
(k 8 22 0xa30c516b173304a69aa5f42444294614e3043b95a5584c4d521c564d31591ec13e5d89525c12e5d9430ba1eda315f59c14655a7e15a0038ce3042185b51c6987f2662ec3d9aa5f45aca32cc2b4ac8a313e29c6a85592a5243a8c610f09516b27c9714e29213e36a6214eb08b5abe28c4fc7b2ce12e599aa5f4c30a195628c878bd10e1d4810d527e2aa50cb393f102524c14ec12a6093b186314c90628a327c579ab2de10cbd8d327e0c659c9f83146727cc313f1fc634b31554cd07)
(k 8 23 0x4fa4a13e838d507e34c3062ac6993e14e9f84f9862aaa284fb462cc5547f179635590b296f5255f25a2be59cc48ab30a324a5a7a10727d331990f20aa1e4629852ca52c1464f8b329692a9a32c16660d4930cb99452e24b49ea8e14941cbeaa20b894b27c87a922a2a38ad20e2c4649821965fc8392d18a60c5587f27e5cc5c9a724a59ca3ad624a514aa88f0d62b4524d50c351c27ccb053a9255861a7e34c5353d09f5ac684aaae2bb8be8bb92e60cac85acb393e5dcb798327a604a28acae25554d09f3242924fa0e2ee0c923cc313d305a350c0e6538518ab51c668d333e4f441d8d1661a6588d9abe4b52b)))))))
(br 39
(br 133
(br 131
(k 7 31 0x16209511e4995509a19ca485d1021bc2f42328c24c532f66ac4ecc315f16c4ec6309560c4b87913f2bc57c3f0254af28d3309148c25657aee12a3240ec6f0532845244d09527cb098509515eaa8b286f1261943f8fa2566a8cd18a25cb3059abe2963784b34c2cc498a32925f42f49f192292608c31514c44cca494b34d2513f04928c4f99631a2d2a299d24a2146a9292922f4b9)
(k 8 26 0x584514cb0991aa674bf86d18a2cc99885252489471a64aca594f06713315128c9509624c5894b0b625c3f8599a632c32c59252a68b08254674aca59454c40a394668c5887f2969f8d30f632cc999d25a5c4d552425c9f1232bc12a5245256127c9d92b12d25660cd1a8a1f43285890a25624cd514548c17c4ac4f92a594a288518aa38b5996608a686aa5632c5788d17a5c851c4fd5526634c5c9aa2543053118a898554cb32451430c518b129624c3aa8e12c2d8958fe28a698b293e1424285949510a9886a8d32b2584c08755f45e828d474b428c3c98a1aa4c495b1a0ce6489d8c92bc354a89610fe2f4a2aaa09619298891334296d187925a65c6299b15e34ca49930c15ec9995927645cd796725d25))
(br 139
(k 8 25 0xcb0618b64c457b4a1543c8d30a714416d1b07f4fc5ac4304517c27cc10a70d61fc9f9130a23795711215a9181511fcad0b25249484321ed287513e3d84f51b17a4985a491861a8e3051b0b634c3189312e5842589899a2565782557d494878a70c332c5e8518d319624c5e95a12a234618cb0f22f4b113f28e0f6c187908134c1784a9862f446c8d27d790b089e97d46c8d0da1943c87d14e3349a8bd0952b4629770a349427c452260a348cc30c12bc948cb32451d43)
(br 145
(k 8 31 0x12a29246c0da5590a68c2591314e236619772621fc4b8bf89728a1d5611451642acc105e18d472d61aa4984b9622362c5710ab146bc87b286166838304ab0d528c57c5f03caaa4a9a3126634bf8c30af8f62ce61a0e1465ed4703dace178154ae9aa9f83786195f5251b03fa0e598558d544ca19220c11aa5349132c20e3044b8af2761d49a92a11a8d86b28e4c4a196105e0fe598a394d34a5849897f25a6a8a699b31a4b45797f12e5841794724c15ea68951513543992d2ee2a46094329c5dc6a8ab32c196a694331a4b44aa5212a4d4228c119629a9f8838cb236bc84bb0a4b4b12b40c351cd1a36304305770ad4d45391304a8f6659920c50a72b54d1925dc2547b2662ce838a48ad3542146aa8e1861922543a97724c6a947236d1855a260e61ec2341dcd534625c91186324b78508a351c358358ea22824cad12a3548d8c932c3f)
(br 157
(br 79
(k 8 23 0x2f22f9a121eb09812de57430457cd510a25c3e8bd3429284c88d182a28b909fa8e4a81aa2fac2b88584d332c35533055ac224acca6a29a9e824a5192a2e26a828cc114e4cc670d534c3547512560434cae9652ce4cd550c15144fc928d3214254cb1252f49aa922c24f4182a6adea18584931462b2c18b327a4cd070ab0a3266304af8b327a12b51c9520e0a15854935428a2654d27a1cca482f12e5542591a292584bd16120ebc8a38a71a65686093f2e42ac9a99612610aa3853ac212c5897712e4f4839492aaa1aa2107254618d3286948b092519629cd088d2865652d)
(k 8 29 0x7525609524c3a9660754cc730ce28e968af0c1166378c913311421e499070cc3549589710764c8d083a66b382d99350c50ccb0468469824987517a19c96897166518379a60ad1aa1d4668bd2cc5197715e19c468a38c612c2cc6f19211469a7e15a2969f8598de15aa6864817a7e5199b0ad5c419c9103f9332962c46a84b0ea54448966554cd8670d68382b46f27e1e5670c62a257c83a5632c9681bd4925255c928d510a14c3187330427e569a650c4b89a9510cb324be95525a34cb58c127e0e62a2a68b324c2b56f1254ad7721e3d859c811672541924a8c14ac4cc4d25a256b78dfa8625a5c895a8e29c24ccb12b14e43c228c92be51c319432ac41ca91a61f868c2cc973544acb8a0e122c996717d145494af10760c2c292a5a32665895a1e16641c4a8cb32441cb0a5221e698a690f50cc3))
(br 148
(k 7 18 0x166151254aa8a5858a8e15528c8d3043c8af5343a8b5a1e34c898c30b62d616c27cb327e07f2cc9303c96655824cb33044cca89670b328caa8b09865245249893d09643cc11494fc69a9a6a828e60955534468c532434c9989721e5ec6491309530ccb06d0f232c6093f302634618d315e4b54317b21e50d07)
(k 8 27 0x27cbcabe4cc28e3544c93f27ca4a9a32457c4515e4b4ab813ea692614c6999727a5a43fa361aa2f24ccc987f0a6264b592655cc1aca0d327c4b09311b2244c8de2922183145693e1e4668c90861cc508b91521ac4c8af0fe1146d03692610c538750d61dc5787f1324ccab92d11e5891307309f5dcb3059926318968535514cc1ccb30b31fc5390f0a6b32056abe6a9492aaa897925a498c904f96646c4987f1462c446c455945793f17904551c64a265583c93d0d524c52d4d25c0aaaaea882f2d646c1f8432620471831e51b24c3247711eaf8af25a34c8987f27e25c7b0e989f57c998630f625c8999612e4ac9f93113e06727eb597b25657cc189fa623685b0d52cc185494355655454719230657caf0928da5549f8a312e6992d1310f619ccb89113e51c1ccb325a8d8a58a3a36534b394f25a34d4912529cc3))))))
(br 26
(br 221
(br 148
(k 7 31 0x4f828e4a9652762f4c29351724f8bb0fe276534a313125e55961060aaa538a8a2ed281e8ca5ec3544927e0feb384695a1d40685855128627e838c0a9a2c29999d03a95ab48a690719630499881594535352145549196329a1d49f8aaa0e19644c3ca62584554234c12145ac9dacaae8a683aaba5983a85d9722a4589071132442a4b309526a4f8838c13246d0410b91b45990f0ea9681ecd515a3044086d20e2ccc5)
(br 152
(k 8 25 0x5686e45ad9125e5ece49792be6fd6515f2e652d4516364c8791a0c9a56b285b16551cb190f5a40af42c8d8ea64c28b2a10a5a430ca5943156514a69a110b5ac8d17ac286095169411a8ba460d30b26587f0e630c3e8a31123048d86f28652cb08bd4b442c5ea4a0d2a16b28c8a4a174919850921d43e8cd16265479065ad260c255b5236674dc8569725849294d4d41626a8ca145254609252c22f4c90750a8aca469691820da6a9250793342d25692a2f45452d16f50ca58a592f286bd93319243d13)
(br 168
(k 8 23 0x6a9614d4958bba4a624ac95716946ca18234ad06a91aa196129646c92969196a68a6ace2661562645887b0fe4ec9522646cb306f0c64fc658b32e65550713327e26629d2511b5a46584a969534c888d20eaf8559a13044ed2d058ca69794d45dcbb11a57d6725a5849d94328e64432d4506368c5553f1552cc89a4625a0f629c3185983e6a8950b234a1ec910449029581822cdc328a2a52519644c3f89512c2cc8f17a26a26ad29622364690f07903ca4a25465a8e4d4468a727d17191095a7e4ec559790d32b4658bb97651d4d166194b995526652c9692329e58412aa393319a27c5e9553261811e54d0ab5dc838d328a928928c144d0b)
(br 145
(k 6 16 0x14d11264cd496122eac96730244c9a8a69672c241c8d9695e41dd3318229eb18ac9a130646cab96727650ca28bb9962bc629a514e58d2d)
(k 8 23 0x694b7a4a276ae95728653caf8bc8aaa4a9a850d650a42045ad2526aa28abb06326998a28aaa9685812e57d255554705687aa682644898a0a43544d11e3344489f0991d427c7d15d2c4314851e415aa68c510a6442047b13f45c8d07b182234568569a32246688f0da648d19915a44d4594b797b2f257c46a7e24aa58b594742c51cc12ee06d4d4afad26044b55d2ae4cca794321e898b48958d30af9a6a2885a5ea68b4ae653c29685a5a44ca1818acc8f260cb98c33565dd472c61128d8a2a2e25a12eb4a6a2c228a226aaa5e1a65bd4d1562cab1869a3645c2ed352869f826455495a5a0feb195f0d534c579794944785795a53c1564bd2d18a57c6194729e898928a330a2f45693b29e4fca395d45c30c97a3624a44d352cd590858c914627cb18a752c58c958c911a5553b2d2216a296f23629a9f8abb0650d07)))))
(br 208
(br 148
(k 7 22 0x34a21e28e608be29ab39430da1f457d630ae91a694950ea14e5d8b492d44c4b555096902254b30951049885740f5690a26a97212a614a185d2a43546054d2626143292d16610a8399d2f41953515517211a574a91224d43292d182658c9)
(br 152
(k 6 14 0x12306d3543e96125a12f354878852649291719911a5885499a11a5e88d88932469428d2b19248c8b88524a4a935)
(br 172
(k 8 28 0x32c2288151441c8514d1325e4aa92a2c4d48234953142e5630952cc3e8bc97a1620a4d51911723685356902a208b892f27e34c0f9852ca51c515432361b45d8489aa4483554d584668838aa996328a28a198a5dc5887d1122e45108d33a584a1b7217f5a535042d610fa3357f17a53c449634b45c45d96316327c8798328e4aca18b3aa2594dc825ecea9ab49171614d45e4cd16b4b4a700f48d1121d52f2865942687d17a0864a9072c61b4c913510b4bc8d8b912a43cbc8c928e50d1301769698a194af8af1622f44a96666c8790729a34c5bc3350b28e0b34b4d5554555790bd3245c93523661525)
(k 8 32 0x2962aa4096722e57c9d8755fcb794f2864cca38aa875075495450815742aa6a97330652c3695f22e694a3ad205f2cc91a6a0ca5a57910b16426a4fcc529c1221ed453240da668d52ba06d494628494b43244d26a448334839331a69291b2ca2044f8c11f4554b10ab2a44d4850d28c927c5892315210a4fca716f46c325990a95743049fa8e1dc368a5a161d46a91a286b1862828a8398a538d526a494ae969236a68538489aa494ce97a13f6649187d2c61225e848d2f26a9697b07d45c6655f13f2344d54f092982ae8c923650d1316126a26a27d1b123534535431355dc9f88d92d1522c44495524644ca69660a350d3b04994545c6944a9434ecc10c893f1669d8892e260c8799f2965cca196741c0c519a2252d2ee50c9a93f45c2646528a57c4294d0f62c45c8bd12a2ac2be59aaa9288386a8a2acea694b08d594b09730ca2d69695529e44c1aa598969822148381e97a27c41c951725352542d51))))
(br 148
(k 7 19 0x2be4c49990714d16c1262da1e3145353516148c5354714d4fc6f4c9155304554838bd102654608d50e68da266428753326548d0a73142049518529a2554726a02546d5956b29a302b09475a418636992135354658339071963049f32a21ebd89aa2ed2835283a466045556b08211ab0959262aeac611358c58ca72865549790b1969685a496a5e644b3)
(br 152
(k 7 25 0x3285699232a5646093d2c60cb4d49785f0ad1d464856982b28325650ccb08c321625ecead20654d599056ad2ae84294b2a246cb98c9372584cc9132165e8b18654b42b42b565162695850bd49432a5648393329e57ccda164ac559a514e27c27d470b94d49784c8ca216608b29622d25e885a46216289aa25a16958c998590a26a9ad1926694d)
(br 176
(k 8 25 0x17f2464fc1dc2ca648324a317d3f11e41c5e4d313f4f487a5e28aa18d2aa20be608d5099182244b30b4af251ca891746c5756321602fa5e0b32165d9aa1022c92b5fc478cd12f2f454859a362243e88d10b26aaa9d115a43c1fc608ab58ca1a5a1aa2ac5485999225e5e864a7e132628878fe192c895d09918a5443e8a917a96896b0a1aa60a4a13f27a5695f26a2ca8d8cd21e214a589aa8e5444b466a4a1694d4919ab33a45cae9852a259457d255e4998264a598b3065acce8bd1522ad2d2a251d0b28627a624c144c09f2b4a7048c5f32a46ca396526a4952f33a5442ac892f411a544b48af5fc569322c54d)
(br 166
(k 7 21 0xa2859c8d5e5cd05227e5a4c292b16243ca59472864f42242b5ab5540a446a5e0af5541491b07a1b4ca907167515795644acb3b4a2f29282f5554d42aa979352be4f4369921925a4a889d912574659852662c45c97934a3544116716459d65)
(k 8 29 0x46c615250d524a968b496b2aa4953517910b3045ad4512abb81aa44a6a1669295622642c96a4608648cb190f122314c194b16227c6aa0e1825953b1810fe2cccea7a22ea188d88da46554216568a29815e49d94f29643ca3a5e5a4d8848d456745152d0da192d483692d33a5444b94f29644c9585b31432535059d4512abc90a0bb324410c512eb18af8b195e5c8918852c644842cb59514fcb394f2ca2c4b1b12216216b58b11694d4d51451232a4b48c513f29c6a8bd0da43c648951672de27d6341c4f4674b1aee6ac48d8328e6246a8412762145c95150c15558c5554541ca39852864d52506d06735428c913221322686a9131d43250715218a224cd1251f4494bd1912b442ca397f29e52c9292a2c42542f525132335552cd59)))))))
(br 208
(br 0
(br 106
(br 133
(k 7 20 0x97186664b188d0f60ee958a392a2141dcab2621562ec5912b2f466828c9519a304968990ca4886089892a698558a49225885d9720ce0ce218338fe10a6990730223c244970494b419c81067134598338c60a69494209119425cbb2aa1425884d11a1fc3d8bd0b24ac4b)
(k 8 27 0x5a44d4c189a84aa62d287f2d24ccaf91b0a217cb88895444c4c89a628e9f84bab241c45cc104a844a7e41c4789716c60848946978931561824c49a842a3618c8ba462343040a248947147284c090a142ae828aa22528784297a25e4d4d31556f45757113118234c51d33161594675512d607d27c5ca521222ec58a4626a5e87a4ad4d07714614c948b10c1102d29234b430c29ca7a8e5544fd3523626a55855ad6292989330c353429a5bd4957c29c55830ca7162284558671bc2687b19a6d4bf86317a1d5230a39022523a8bd2e42de919290672ad1309f13530c4cd2332c2929a94714950c9520eb184c83392e2e2af95911228e91837a2614627cc10a11fc1423a86724641c950f62accb85d9260ce27d331315bc176918c1296a68584a48a3b1a4b5992361426999735e1475258326a292998a3a6297828ca14a4b3))
(br 98
(k 8 23 0x24a1766d4c29652d250d2d143534494bc8598a317ab0891956534498494a325a334358971261fc7b1252142cac699b2d64b4aca8626aa8850a569f85993f2bcb18b38a3a926045e8a2b2a13f4bd650992ccb7891aa26145a53525a44c2ac3da4a147214c095134aa6a361221469685d10a2f44992312a664a696315e8589595f2d64bc218538b325e42c67092a7e64864ae243c8d96314d48d0707f0854bc969134a44b44684f92f2de4a48596517929a265711121bd490770be4985d12f1220ba5994325a1cd470722f24b4a70574510a754485b225c4dc9610520f4d28891642ac539512ca1ec3b848a5a32894a1e1568992b0428772ca29c4b961132c884888a9281ec8d254c1)
(br 148
(k 5 19 0xae8a117a6643e94315515f2845794317a228a307a4bcc08750924b4ca8c923459935)
(br 102
(k 7 20 0x10f17a51c23c3f9862ec2923a94648c1d53516124ab28599262ac59563054a1e244cb0c8a4a2a57912f0ea48cce9712b25a43f9632ca124c90250a3196508932aa2a45e8c942c4fca892a07f254878bb12e0ea9a92d14e2442484a8c21749290b264544838509450a632ca889717642d3f0a14d44d56313f46c4952d09126a91864a6225a2bc8d85d0ca51c5d86315625c3a96622807c85a7e14485)
(br 62
(k 7 22 0x4c858a9a199292509a51a62ed2514d30418c850a498241cc48852d6634acad246cb08510c12341d523029c7b1261d4c689924a4a89f10a4ac099524a68c110a4a8bb4fc4bcd30b792a5a492ab20d329a4a8253025743f8492e2858892c22ba46aaa13296985024aaa3042d80d31a0f45993124a21465)
(br 154
(k 6 17 0x13328e03d53459aa24a8c695e292bc850ac60c692a265250ba214750cb5142eea88b324658c534cb262595a50a26e45e5692c20a28d92d)
(br 94
(k 6 17 0x10a2aa5649193f1a68389194620ece8a391a4c434a8399262c554a6ae22d28b892a5a16655848c45c7b5151b)
(br 74
(k 8 24 0x19d0b21e50cc0869a5e48d550ba2442c82926228e25ea683390742c5985bc41d455444988f132654c093114e45d2b14d58c51d2328428e4ed2532a51498843d2545c41d231594bcc0aba12510f174c095d32a53442963284aa92f69443c69885a561d44f91a14234a4cae2145234515553045144c92b21e62cb88a3332694b18c12babc82ce53d45544609433025e4b990f2aab4850d452626482cc4cb8a674b1861a1e45cc4848a9a2e26989190f50c2045914324c142428b91322349f09f0b21948788d08642c2e8b11266089287521e24450860ad218628c853066944cd512862cab1a8e2aa2864c88f29641cb2826a4a0e429c48d5d24a44c0f82d11e09442da509152c4990f1231fcc110b1822cc5587330629ca394d27645d6314d0c14bc8791728624c3a8ab1324944332549)
(k 7 23 0x4bd3f12f3044b9432365e48385d07b2561943089716226434d8518219641cd298114624c194d32a25855514946c851892ca4b475012a92ca8c9042aca46c649950ea48d31069848cab194149432d624c4c982564091195552a4988a8a8e22441c51c4528411b1a64284cc9f304478991124c45daf2bf80ee508be2f26087b53418cb885088a5385d8a72e430442cb94ac1423d9922462bc648b91d545)))))))))
(br 106
(k 8 26 0x25246d510671b3144958932c2224b892f034d2f6ed5513f56425e9aad2262948d2a362d84a5a541c2eca3a4623406725d3f12941c2f87b11206717a2545da7e489a917f34c0925f4851496055502ca8e148a39512521ec998d323428ea892f326594999831a618c430bfa965ac9197b28ed285ad4725e8d8ae93528e5457121e4ad4d09f12504093e494be8a3b225c54925243d4d091a9aa883b9235ec5346325645cc10c315646c4488b8b116c178811941ec52c9a94f04551c94931694588ab0ab2f42647511a968264890990c65d8731264cc9480549f25c1fc2707717a2184f9a626625c398930fe26a8b96214e3d90721c4cc21c4c88f2ec8d89318327c5187b1561fc698cd04ca5e48cc10ab2f427c51d2f2e24cca693518234c9512f14634c258ab182898aea521829596606f0ee45c4087f244998c10c612c5d8c19660fe2ec5996214669869a562e50b)
(br 98
(k 8 24 0x9f4bd4909729c4bd8d13f5945e84f8f6123525170a2947524ac8c360c214952264ac325430a74ec0f44c851a5e46ca28ae8a2694c095949429d0704d14e2545d897a0e5789f92317651ca491b24a13259861ad22ac32aa209f0f64acb0a360f44b8af27e254898990ca29c92a6a0675245d92b24a5cc28cc3226858578ae88541cd2a522c217614685ab253cc1892aca236a889794e0dc29c248430ce1643b89a21e89843a860f6da9294b4286949230a329c92913093254b28488f613e13e518af4ec5845f5232eebd89da1e13e8b83d89f42c60c4887b0ca598859514acc1)
(br 148
(k 6 20 0x978aa9924a9612862a42c8b90c121e6984a8ca2bade98d17a13e838a88ea2ee9f85e95e196304699430822bcc6b0a08296935)
(br 102
(k 7 15 0x12221448c64875264988328451124ec4b97a25e838248c9135174959521523249599114e0c91349a9325782e90726a0ba8d96610a12e32a162aa2aa9693120e43c29c5199214cce87f097194428519561924ca4a24a24432d5120e0a3246a49924c44cd2b06750c95)
(br 62
(k 7 22 0x92892a7e6d4255950c9695490c94c4b08b4aa219519c9293e2ca634cc9592c227c98ae228e42860a5624a698510c12345d819c5e84318224a958d30991d427c911495a4164c92542896111aaa86530a46c17aaa8411824952d)
(br 133
(k 7 23 0x1494bc51cab2969f8b11662e43045993e16c27cbb0c15a42cea69493125fd510a2aa23056b0cb4c40c14bc559552a24a9852ca2144fd59262584898b928c3050707f0ce92812a4888a594988c9172494af0c30bb4cd2b1510a341cbd0c10c1254588b924a2f495847a0e6984c832d61194599693622c26096533a624bf9312564952d)
(br 94
(k 6 15 0x27c852365a49688b8b799b494aa94714ea28a29460e446d7131623691892a6628a674988a727e4944aa0e24a44c5396b26628cab)
(k 8 25 0x7709199627e9794d1a60be8d9072565c4204c1514514b90c906548c2464c88a2e4839652a2ac913060864a7ea285d8c610a3b85daee21c8782e6bc8c94bcaf97f1961245dd6f2ca694b38af2a2aa85548551c43d070815354904d12f32c538992ca324448971724f8a28c907748d3108d90a1dc28c4f87f30659489931264998979a627e4ad47107544751470c128ea69250c128e4946191711a2fe1ec4883914e2c44c98d06728e9f93e1622ac4c8ca09f28e594b4a5e2c44997d1555344c96733a63571125545490bea4a55434cb49832665c446a5e50c750670a92443a9714d42a24fa0e13e235310a3182264af0495072f29d9354ac1fc1bcb298d03fa7e12c5988730623d2f126564558c305f51c65897a0ea48304caa9291860a2e146989924a85ec4f93b2564fc988591152d)))))))))
(br 164
(br 51
(k 7 21 0x41c9f92318c554d307e196258c10859463786193228e0c6978c329c34c858c317a578168d5172164538c1091a7e408c30e60ea318f621615528c7b2440f62ce545232529f9352ac32c25d251aa5349f89197646c234ab0a3a46608a38b615e3d82ac7b196304c90c30fe42c5d8ab182518ee1861dca3a1e13b304c695d28a2aca895910e30c51462a165dc2546aa622629a9690a91822352f0952c26484ed0b4fc28d0714746c9f)
(br 38
(k 8 31 0xd524a0e49f154188519224d44484325a16c9f9432ae29c42cd30d34bc8b86a90e27eac88ba362b251c5998618246d230c12ac1d45e95e0be9824689f146264304d50d542c27d2f1231d44bca90c5091afa609661554bc96a4a1822a259c4791aa286a8b34d4224cd2ec12a2de6a85310e4f8390864b49f85d2b248c5787314e3d862862ad28783d90f24629c6085193e83855c4892a174538771252bc558bd0cd4fc154652c21f4878bb0ea27e6283992f46c3048f1474d4c9)
(br 64
(k 8 27 0x4c853899254558a919a1fc25c1d03d104448b918a1222c81518327c1224a87328a1ac5c96917a1d4d30c52342cc488d329a1ad1b011a8e13e51c91156234a298214e2ac598a688f27c4d4d323618da50990a907f46d47182164538d30f63283a8bd2bc31448848a262e52d0c1972264538770ca1d45482891331446d3511302e5986599a5d83d89f1a625eb391743c6548788f17246c6088d14e42c9f89f41c29c634d181696614c3a88f09621c618bd13e2ac48860a962662d92a0f66693521e1665d86695e314c9)
(k 7 23 0xbb23657c9f9470d355428cc905132cab9432521764fd2314712a0ee4f96528a246aa84f9924a4c10bba8e5bd2d08b9aa6245887b2ce57c618a28d548c354988c10f630c559662864f993157166574b78c32ca5fcc496713eaa8aa89aa8e92860a5222e48ca1a7e28e234a186f4ec48c9293f326144a295511a85aa22a218a60a1e2fa0cb5445451b4d4b293f0f642c6094321e4bd6917f27633e9190f25e8394d))))
(br 148
(k 8 25 0x3544a99108213e53cb39072261dc6192327610e41c55aaa51ca18bb22ea886a8919075753f083a6669813eae9aa2881868387928e27c9502e92a27e6a8f6144698a191e20448c916341ec4fd072bc0ba838249aa4ecb30d51471475449527629ca18910d5584569822ce0ee0ee57cd18ab10c4cc2754428d7b10b14e32c9f0b3aa22889da5e29e59c539a63168b891a7e50c2a2318c110229c3a89f41c850ad0913544094311a968538c10c12546490f16741cc5)
(br 152
(k 7 21 0xaf94b0af4ad0b19227c42d2510b172a38535830fe1ed3510b28e494870afa4a2e4c59471322bc358674bc146a395643c51c254b31cc5bd4317f28e6185696b1922bd230af13e4ac8b8a311e2ac6994310a1643b8a9246234bb1232ca57c27c95a8e32533085b6e1ec0e49f1a64fccb17d2be0a24fc6088d146a38a397a5ec6483da9650c5f5331b743d13)
(br 168
(k 7 25 0x9d85acb394b42d4d18a1a6538c8b1a2b2968a5a4a29a5584b93b29e314a1b362febb88713b57c5649fa2e4cc5bc3869294646c4792b29e50c558479861cd470992662bc494c52ec2eca38b099625459a4613e1964b56124a50cab8a2a0e59ca5aaa2fe6dcd69812ca45c5995517653d7d0999828789993f44c5a4c194717725c5396b27632c9983da460b328e4a8b48fe2ce55853a7e34c255330b32c232c5da46674d505db02156b492353535)
(br 172
(k 8 25 0x3560c35bd2f24643cab98d30a4ec13f554a58b312a5789f2bebc8699aa15a628a2b0625ea7883aca276959430d551c3329184ba1605599641cbca464bd4514d50c5993215e3151711716648d1b0bb14e9a81987544c5fc644b98d52beb78ab2165f441ca6aaa2ec8783d9994ac42d850af52c214a596f5942cdab10b296bb859a2e4d4a18a6a8e46d251692762aabb94b17b2964ecb5a7e1329590f09751c1969f94748c35448c8729c2b4b912f2f52d)
(k 8 22 0x12f0630f6658d51865f49a865aca50c57cd30c946c1a69d8c8a46354c11a30d332c30cc95bc48d8d0409962252d0a3b465e83353528e26ab2a261a3534919172364d496b0609fa461f49d88532cb28c12fa276a688914d3545e8c542c4fc9a9472cc27c27cd315e1cc5e86f1125ec958631669981aa59ade0a66281f1475f428caf0af30c2ccab23615e51c7316b28e534d5b6e25e898d31452deaf8cc94d1a69a864c9f1922a43249796625c9a8d34cd25)))))))))))
(br 105
(br 139
(br 87
(k 6 12 0xb328428c50a361724bcad0916441122cd4529c3284e88132c4fcb291a25628d2513f0cb2cc4fcad2542f44a92510e2c43c92f2e227497)
(br 172
(k 6 16 0xd094e12a648bb9120a32b43685f05e0be5387b0f24f86596208325c5397613e5e85683c8da2241dc950f68d8568bd11a5c85685686d0732542f43930646c409351764f8a72cc29c254cb0b961c598830f643c87)
(k 8 24 0x2d6c598215a499452ae2742c44a8d21024492f1522e457cb31860954bc9596327652c948c33245d8b4a1e50c1bc5c4810be98264931162112878935240913045d90224c648b91621925689fa8a4bc244b315c256548ad12a46824a3bb264eca597726a114438c30861f4408b32862348305da7a2fa8993528a59c58d4b09e9aaa783494926aab862cad61c1b5431461aa6585985895a1a4538954bc2d659c3794f14e97ae22744ec4f4b0a7e4bc4f053a96644b391317213c5089d12ad08468be1824192e24a2146a96125a2c49a8830fa23425e9f96b15129c31860a5214e4186d0f60bc304b12b45488712b1126186494215a4b85f4b095a2c50b16b1921dcbe8a7864ac22f4be8d528c4391b2564f4494b10c90fa2c4a7060a5e1dc95853a7a15c4b0d68ae4a41796b0f66ac8d8954d4b30304bd2ccbb09302792924cad10242c5382596611a3c8599aa14e24ca910e2c429c29d3f4d4304bb32c9f)))
(br 131
(br 133
(k 8 36 0x15d0f22049f8910a615cb086d07e2842e86b0ee2a4d531a2144e99b0f6234b180ea6a9661250d21d4953244688513a13a508568ee4783b85992a284b10408ad23c25856992274bd0c159c24a6498612e4bc519721661dccb17117c1bc4890e059b061644b89311a2744294915f52c508c317266cad96336e4787720c25eb5933296324bf8670ee08c658bd1861525088511a2e44f0851922e52b033aaa5645688d1261461e4aa9370ba24cc91724ac2545e9614942449292f30c3244bc4b32c4ac5989d17aa28929552c4af)
(k 8 27 0xa719243c5e8b910628c59caf13f594aa8aa86a83a90e59830c9518211a4086705998228c618a915e2746f0ae12a3d89f8c19662a42b85d2c22bd8d0c31b4d181789295e5e9921860de538c60be49435ace1522bc2dec796b29d0f0b30648f6579961aa5c85c9250af2663396b12529c5ac630b33545899f2b52f13f15b2d62d6aa9712fe1661ecad356173325832ce97864afa58c8798f106af82d6378b90c60b92f44a8c109632c1d4b318d0ca9295a284cf84a8cb14229c8109130d2f0b321cbe8832c64b8539260d54fc57cbb9423b92b))
(br 135
(k 7 19 0x2b42c5610a64f86d0af8b127d350ad2bcab9431761aa13e2545c9821b43d85ac9f2b456d730894d42d6a18a7292988b998615a534af4bc10a6190e09995a214b089a8c12c44493e55ca188715e4982249f17a2ec5c8cb0ba4ac3c86b05393e438c112f1bc3d8770c324c8f12b0b127c5e8589861ec1824f9965dc27caf4ec08929c43a5e32d13)
(br 83
(k 8 23 0x1469d8548564892ec2ec8f05516664a5e20c276409821aa4984e8549aa2ec324871624f830d2f1021522ec8f1722c4354b31264ed3504991242827cd526a2ec4e8af61409d4d4468b14f4608af1762144b99615225e5da4a0a193e9d860a5e2bc5d8c912e5681bcc915a0633044293e32c27aa49862bedb860b422c44b98b09f15a9884f49d9824d4469431962c4afa6608527d510b1abe9484f91e2be1673245495911e4fc6a88d1862cd2f1944ed970912bc224872544fc2c2159824d428c6098611e304b3296162989572869585544ba9a50c6a8932c21225184f0be09f3542b9331062ec2e86f14625c56a6a2bcab8618b349477)
(k 8 24 0xc910481152224598bd4ec0f6298410811523288916219c5e8bb09a89a99214c8f09632c548a12cc2ecb94bc234770de24c9583b871112564498bb106324548b12861645083891a4f84f89496126228425945025c7528a2789119238a5e55c5d90b2a24dc28d4319614d51419d2f17429a4f9260ba3286b2b41665e8830c90ad2f47b0bd2e49882c25e99221d0b05ea5e4ad350ad1dc565511350ad2cc9785f12e2ec5488727c16647a921925086d1962c5250b310b16617419cbd2b427ca106f55c548b90b924c2e54312f21c1b44991e2625892a1764ac4f93710625c9284b92a618c187b05e9662c45d85990e1ac4f84e9962e44d4338cb2b42b4954bc3252518624d1b)))))
(br 101
(br 131
(br 133
(k 8 23 0x27e4bcad2c23043c9490be13e2bc499331663d8599230c62046199a12f2b59b05998f2bc8301d52f2bc3c85f13e4c4a68c15c45184a858d4d3145485924a152aa85793a354428b398211a568a299a24c4a49795913a58487244514164274975544fccd2ce122418630e619c2b8930fe57c254aa93e21c28c8513c4bc3984f96624c4183face13e51897ad221428c870a495e3284887b5442bd3119abf843848cc0b1e59c318ad2d6aa8578e60fe5989313e28cb107b12213e1cc4993326e6289532421c122c6977254aa88509f2aa2e499a5e15e4bc4294613e0b24a9922c23249d1aa12658c4184a9662b2a893319228cad0524652445184f90658812cad15e27e618b1335990b1ace4949b83da622c6a4827abe1222c8ac8815fc10eacafa15a21cb18632ce57c83126325af091962564439450b357d57)
(br 145
(k 7 25 0x1662b45bc2744f0da6145889512f2b63a8a895a0751eccd0b35645249989559c56c2718f0fcaf07728c8d87f15925e12a588852a263c4e90e1335dc438ce12e0eeb38ae16f1dc518be1a329c5fcb318c10c8d9261a32bcad9bf33e10ebf854b1e2aa2f8a306925c2b8930c62148309314e3042199318620cc791b0a717d5f)
(br 151
(k 7 23 0xc315e2349104f95e2b652c392f666d591556cc334a30810b327c7913f0872046319935e0a86184e2e65ec9d9b30a618c5887910e258488e605b27e61c2197b2cc39ad60c32045493a1862de578b230e2e8408af16f5cd0f09d15e998b58af1465680fe579732cc15ebd98608730c30c7308652c3d87956c5bc15d2bd593149489d129604da99968c274570b30fa27a3c8ad4ccc909f2de1749884ecc3324878ad26666cc1)
(k 8 25 0x15909f96b2e616cb1abe1825893e15d57cbb85f0ca20c3fa7a095204af31e25c99827c57a661ccb58c7986182498a317f19c25c570a357c12a2749f0f62bc518a92fa09c2e88109320cb18fe18f24c618cd13a1ec5188115e58c3f94e03c9595846089118a4f84a95e0f2338b189607f244568b14f424ca70ba3342187318613e998a32cc1661662b55927a334b39bf09367c1582735e174408731fc2185f14663c174c318c0955243c9252aa5849f2ce296b981394630c29cb115963c29ccd08109f2ccaf4fc0f6ac96713a20c5087d1822b45486318613c3289f2921662e84eaaa13e43c951494942c8bc8aca4a5249ea9664a7608527c87))))
(br 135
(k 8 23 0x152499332f62443f93b09727c2a55b0c62ec2ac0a655a5e1563f84b98618a5d86708126a564af09f2342bc25ca90822e8a39432965645d88d4c4105130c91564785488b95e5642f098a5a588bb9312aa52caf95b0c64eca399ab082982993e6085786093e4a84683e89797728e334ab0cd28459caf2762528b92e0cd56c8f17622e5886189325425c5792528e2ec5884b92a608608c6328559130b156c2acc112a18ca705889a94ea39672b61b45455932662425ca3aaa4dc5854902aa52a682a98255ca1832460a6666c4793116244c50d5926a51cb58632f61cc5d84cd6128e5643f92d26218c4cc7316944c609bb2ad2f09307111a354a88cd13aa1a2e3b82e85589758c3197315f24c5451709d50c8982d64e92e9784f98213e45cb08a6a5e6486691311330429d171295344cd2f51c45c4f95e26e25a498a72862b69984b8861cc338cd15e15e565174ecad)
(br 139
(br 87
(k 8 27 0xb3314919671824c448c1e46094b3149d8a294926a4189f28654498ae232e1223249198a4fca88a609d635bb13f18666ca89292622c2628a10f613a389b13122a4ab8c11629e827d3518a5bd1b06094924448c5c5453241945509f1d45891a33a1230be628b3584a896912e4c4c48c1336635a903386b2a29f95a1674d44b4c52e6674a18c116f4f4b49813122b49888f1594fc94b0a0f22b4acaca10642c10c3582b896919651625d88d8b33345244f89f95a4a80f259ac23043d931162564509510ca33525)
(k 8 23 0x618c119c3b8548650ee2f86489563417c1f13f13c1dc43a5e04e9225984a9922042b87710e2143c8a11cc4d4338cd09e3546288d0bc2cc398b616125e3b8b34c41dc648b22c2bf8314b3099354989760ce3525aca3a7e56cb39432ae5fd2312f1825687b0bb28a4ecb59352861ec1f93d04b2b44e8898898f69f8a31861321666693f1522e44a8c111a2748f0ad48c35428c572862e4549570ee14cb58bb08f12c56a8e1474fc4e9731224f4518bb1422045990e16151c5684f24c296494930a13144797f1aa146438b90ae2f84a9064b80e48d96613c4288328616630c418852ce4f4971465f425c81126324ac85c85185d9025998a33260827a620f25385d85198229c8d0531821463b8831262e4988b12541b44185b146234648b32b425c52c931ec9f))
(br 83
(br 93
(k 5 18 0x2f8cd4f461c1aac39661cc948ca4384306a25e649311420864682f9521661dc4293e30456897)
(br 86
(k 7 29 0x5d0fe08d12e2742653b4fc1792f0fa132668c510a2c431a9f91316c43a463d8731465eca384f04f12e12a1ec3524c09e1dd5f02a50c2889718a558558564cc2b85552309e494608a32765783d85118215c630ab0b61449f)
(br 100
(k 7 22 0xc34fc4e8730f20ee4383287711e24c564872260ee3387f1ec2743995618c0651ec3993329651d452ca4d43191312628ca913e0978ca489660ee98859a4a15f2ba5249889f25e4a4a6a7a4a813e62a7a494388a20ee27492851ac26083f8898ce1749287910e2cc7d)
(br 176
(k 8 30 0x2de3f8156338b12cc989232961564b8a30b61661dcc30ae12c1d85587e0ee438918c6a38a384e8ca4782cc91246bf8214c32a44f84ecc53040b652c398a3162a38c12ca4b5290c32bc13d25c3b98610255855866986074b32fe11a578570c521c1fc9f262305630a38488eeaf8469461fc1dcc30b323c17c592761232445488d10e2c4398590ae2646509192215c2c8a92662cc970b327c25cc10b12bd550588a913e5c4910912cc0ba489231fc30c850973142a825c8d1e40ee4893a13a354730c32765793104e92260a5e1ec30c246264334c50652a45788f0cd2cc398be8e2284c314717c910b10cd30c630c33042045705f1464386093e1ec2f)
(br 191
(k 3 5 0x17128e55431943)
(br 164
(k 5 22 0x2049493f2d24cc9193515e19cc993b13f53453461ac624ca292227c9b8a6962624a894b)
(br 23
(k 6 20 0x9318a4a4929634fc999710498c10e6488608be11ac4860a4a55d5f0af9863048f07f07e304948398bec7848c7f25223c4b0c32463185707321c30c4e95e1829887b07910e4f82444ba7a304918590f64c52f)
(k 8 25 0x10a09f4f45894b2ae5c4ac8a312e1fcbc9452b6a385915e0a29663055f18a10aa69970772bc30d430b312a438c38c112a2644297928a4dcad9432a29f95713b18c2542c95627a4f9224942b2328b18ee29a4f8a8a4a2b65e5470c32bcaba6a11e16b15f564ad94324a489514fc23d710e611e2781ac772bc4f87b66c4f42643b8710973544280da7e51c355572444f4a1a526243d84a93e4958d0608cd27a33a622e219a28e518ab07a1942593b2661cc4b87b1829e9250b24c52f0afa7a48c29a9a89d0a12cc2a48507725423cd51824882553d1824f86a8cd13a2553109a8d5312274a68c12629ea5e0ca545256a453448c4f89110a2ae2c93f25e53492abe2464fcc4848a5e162ab8b324a1ec6094d12a4c81024b96f13a5344f9222cc6089565c1224c848ab2b482744689519c5715f4cc1dc439852bd55))))))))
(br 133
(k 7 19 0x275553365c4998b126e28a31eac9372623b84c8822b21d441ac616217666a7e11a10662afe0b12625d93719119aaa85da4ac285893e19a5184689513aa68369922b22aa3154913f4a4ad8aab2e2aaa28a294211a9d94d2624942cc1d4772546843b9761292749d86498a5344103b9864f8c78a297666a5e24624610e284b35644189f26628c6493712f164ad)
(br 145
(k 8 22 0xad2cc4e83b8870a12045985999a2ce218f628c2a42a49784389a2e42c8351d45d8c129a1146696204310e28c6094d554554b31022aa649af15b244c30da03615a21c7712f2cc2c5330ae4fc3347f11b27e618ac9922ed350cd0861643493f0ce30c358a305725c418910da1e45888103bab659c155331464fc6196f2742b4aa8811944f0468ac8ee2a48312213a99848a7e5583b83d99220c1929f8da12e5d89e98210e5681ed2f186598a1956628328c10775343386b13215c4bcad3320ee559af2ae4cc95)
(k 8 27 0x912be56cb796509a98628cc92aa4cc5882746b0c530aaf8b1296b09450c309d4d47531a29ab884d42cd5f16252d615fcc484f89e9228d8aca4a13aa189495f0b88eea692a106668a68c92345d81fc7b2b4ab82785193e12e56c5318209f584411671949f80cc951632742194b26612c518cd2cc5643287f0ce1d4270ac93e2b80d6b094311a4f85d2b41e44f8530ea2b46199227a27a3d8a32e62b66089727e334ab4ec2542045bd59182b99311352aab0848aae0ea27c7b097156194c51552c22c86289d1044d4ac9312ae30462a7a26a2e84887523450ca695708d2864cc4f8f617c50d7309d4c4608629460fe598a284f2a4c90c50872ccbb02e6ad8bb292aa96f0823a9570b24cc518a11564c49e99a1571ec5d81b05090e5989f2b52f)))))))
(br 93
(br 135
(k 7 19 0x2b29a91e59ca589287e14c29cc10c333423d132ae24a579332860ee26610a8994e61c368b11525cc2aca117209c1dc9f0bd1823183792d2b4334478ad2bc2b45784491e262368e60c52642a8510d52245ec8f10a1126084497261a5e15e284978cd0f24b45455b182314684930a598a418608af25a68c4492f2b517)
(br 139
(br 87
(k 6 19 0x1e4b327a5f43686188d1a91e49298218642d4b0bd104324870a72a430ccd0cd2844f86b16213e494990c52e42f47512513561c2348318242c24a59a5e24cad)
(br 83
(k 8 22 0xc10de9f8524c123c50d2f06f62c28cc30899510cc324518a88ee6dc6f1b70892f45d02b92f6ec5687712c48c6b06a52f44d8b06a8deb387902146f2f4cd0ea9aa15c5188511a23cc30d428c628790d6334468ad2645bc608c311a418409bb0c33045986b0f23344c8ad1fc20c4fc918352861adbb2a426428c2346186a4ac23499354568830f23346304783d35460859cd519a3252f13f102518b088126423d2b0810de1947f0548a10ae618832561ac6486f18da10a9047a5e5e84492203a6288d1722b4ad85ca6248c3589910a144870791666849f)
(k 8 22 0x13d264ac8872262265e8b114f0fa668ad96b29655cb88d999a9784c9225988511a25e0fe598b18c60e2378bd2ae48c5194f06a56c4995a50c286588751262343c8851820a64c88917a684a483b0568de15c4c86328c4087e29e0e4569720ee25c3241bc5982245528c8d8c1244468b90821829598a1aa4ac488992863c8958fa18a2a43915b18259cac89328628cbd01dcb31bc9a959286054499620da4293e0b125c1724b8c117a6a89130e6dc27c5b1261663c84b932324264898da2a44288d19a0da5691e08f49427c18cad0e623c64866986c389324628cc192b2ae46c4694217a3144c8b308524c3194310e2e483)))
(br 79
(k 5 17 0x182081354628b31332243e83990a4aca717228414e4391a25e20860a1646c518b1)
(br 97
(k 7 27 0x3144accd25221c588bd09786b2bc23ccd10e1025185787e25e1786a52f28a4d4a688727a32425cc51422925189ead625e6686095e25e4ca7e25e1329f8af2a4dd85e8971824c44487f15618aa188711a12e2de09297a92286669aa11230451b76292db89f8ae2bc770651352f4549bb12f1dc2f4c112f1326dd4718a6152505ea5e1940974bc9ea5a5449f8229825aca69aa4a42b8c620c9594e18a3684bcd52e423d1b)
(br 65
(k 6 28 0x1672164c49294b0da594948632364f442d6f12e53c4786b226568b29825ac2b8ab1622144c8a316f51c29d35)
(br 73
(k 2 2 0x9e8cd)
(br 83
(k 8 27 0x286595470ab0a198a17a3b8b361c3781cc3798a17a519311661a87d09716c1bc89059b0e5ac399d5076478264b3684508898ab10e06f2cd2d0f22c2a18c52662bc4c99a30e548305871320d4d08a918c4cc898a30c38af224872b52f0850ad15e205430c61e4518992340870316cc2cd8306c2cd872ce1cc21ca313f50cad94d1a914412c598ce979332c611ea8859a522ce4682d89e9254bc9992d4c44b85198211e5582045e8a312e18ca19334bc2d93115a1dc9488d2ce5445486a6a85e8aa8c512d2b4648204c5264214ab19a9783f8a90a31523787730e12c264524ad8de4cd2f0a95ac16c3b9133140de4087715c559aa25e10a2e45586511a1f4989331522b4a2b0e684a890e25eab8544771665782f4c515259c59c771aa2bd4308114625ebc8af132214898c917a1dca29829192b)
(k 7 21 0x18742c1a9351824f423c2b29282b5252b25e8a92cc9186091a11ea495b4bc18721cad2e4358b114218ad089195612f06a48c9b95a4ac358b11824d4408ab14216614c478752562845587916230440b0e4c8ac9312b642cb18b10a61bc559233344bc478979291624392b0a6a18608598352b51b))))))))
(br 83
(br 131
(br 81
(k 6 18 0x55497943126314b19250608661244e97d19a58c9299206f324af14360c4fd3b13f4ac4ac3493110a4784792f18c4fc4fcd19652c26344e9926dc33a522aa5e84ed552462769796530a19c4bd4524a2f481)
(k 8 25 0x4f44f97f13c13c4f9451cc2d85d4bc27d2b0aca7ac186292f2bc5c44f53b09224cb59632fa5454d0328564a13142d85d11e124598a94bcc90bc93e428578648af1aa3153b29a25e2bc4c942192be860ad2214469452542bc83097aaa244b59510af10caf97b10658c2bc64a7a254cd0339934bc9b92b3065344bcaf2b220cb19514942bc8712513b1ccb1050d3f126284174c11552bca892215cb192e2fe2d264a6213b286b28c530a10ebc89d96b5543255926e58c5792b24a12aa8a1e09e2f6ac86095d4f4a893f0912bc43cc50870ce6856310f25c5bcc09592a26ccd097f3064bc4688115943c4f45927e1225787b25410a4fafa2aa13a4390627a498608910c216c9f87b0c519c18a9793a6346344eaaa2a4c917b07358c578b327e58a5211a145334086578b31224ec2d95f13c4bc775544a4c51550ec132628e625e428979aa15915e2792a0bd19aaa962066aaa5792f25d23))
(br 106
(k 8 29 0xaa8a39823389590a21c2d84c8e60fc5ed2f0c625e4aca90491fc2560ba5f53d19a64c4bd7f0c60fe548978a316c51c97aaa19a3896726e3394b22621d3f12a04ca5e4b4ac88903ea382f18228e8b95b2a24a4a49232c615cc987b2860fc378ee18a2aa9f92528613248c50a5e5245245902d8ee234508c52f631e554328de2aa4bc8996b2b64a42c94b2761753f22e21d61097102c28378c624665c950a492e5483187712a0ac2b9122c212a44afe0ee5bc1dca695915652cbf88112a4953f0608eeb58870e650d6312f01952d4bc8112a614a8ae201d304438ab29a2844491e147524408952d61614b42a9293043b87d07a5344683e9323147f0291422a418d4914419d2b2444d45ac8925e182b08972760552254d0952c6548c2a523150f03f9124c4338770d64ac51cc10732549f)
(br 96
(k 7 24 0x59413aa189eaca07cd28b12c2a49970890ba255451930925f43d8b12c627c6496608929644c4a93ab584bc654b40e8648ee12d1474f5551f45dc9fa5628a25e4a92b4c41958514b256928225252461dc8517913d4ec4ec9e8258ca4fc4f8578bab08a2ad244c43d2f12f25a98841a465e80bc5511212a4f54910a6149595112f4c428a9a0b125e328c928e254518649652aa614770a5ac2bf84293e43d29)
(k 8 27 0x10f0bd19221c578632862842c8a921e668d292a0cd12d2442c8870aa2e4508af13a1cc878851472f44a91e9789e88d13a58ca18af0ae13acb90f1252f471089095324338f608524a254895342f4772460978a4aaa448178f64c49484aa6a13c319922a43e84a99a2f426e15e9a8730ae648ee26a2549f97f3765accb9b728a584afa8e2142244888512a92848b0a51806f1dc4292e25e6496113a2345e946204bf98515e1ec5990f0ca6289f0bc8b19a52cd2527a0729f969262958478328852622243b832a5a5e8c520c25c27e6283b8f63344484b93a0472245516218c244b31474c43ea5e02453f0fe2bc971123b81eccd3243189f9661549da4a11a5482452f2142249792a25e4f86690613e878468aa8732444e93108d324275430d621c3d8b121e2244a98510632851a5608114b254bb86710a284419122aa2547712527e19cc296128a0bd350433143141d07725c254b30cca4a9595153499))))
(br 131
(br 98
(k 7 23 0x25e17a244579854fcc185ad3f2cead8b1a8667427cd504fac6124274a135250c4dc97992a6885a4a192c682bcc0a5eb889fa562b24fd5104f86f09125e2995f2ce4fcbe87b142518bd0af494328971669d82452f14656c49857a164dc4a9515141429599a2c21813254d1aa4eca295106e12e9f98d0375c45c52f4f4146378972e4584a892543c1bc3249495e2de4ed6312e2e523)
(k 8 29 0x1224a85b0ae1bc9e89303d1744f48309558c2458312f1dc1bc2e8ce12a6a86a848a162aa3787b16323cc199a0ca15e9da5608624c6a8bd2562881dc4e9220de2748325646cb105199f1025ac3e8931524dc4acb12546693b2ce4f433545057a8ac28b192e2c62564dca4a1624c3e9314942352f12f43c1c413d4d1465852914548c102958772fa1ec948830aa46c3392325e2a4850a921e6a94230607505d2450b2c660c8d9662c6ad8548b22145189d0361ac59d0f10f24c8702849528c4190f10e21e4b9670ce4bc919721720a30a46f2d612c9e8b310212aca85c8b34bc2cc2d0ee142b088505921c3593e0a333432873050b065c4bc98105e53cb79432bcb489326220c9e87d15215cca90b25253409f94621965132478772ee16c368551524bc8d92a3044f89d246554c9))
(br 81
(k 7 26 0x2560c927c9a85924a2542196b06e44cb48067324af2243fa7e629290de13c27c4a9250fe58c2453f25c24a9f9232c6324968a113a4ac8da8e2f41149588d10a1d41346496b25258c3249187644cc508e21c318a90fe2547b0c91aa988a38fa10247819c972e460955)
(br 135
(k 7 16 0x3685591e25a24a5349708f156608aa93a2c4b90974bc33458ac225e3285e85486d12a6a8c10f64488b90612e2e43591319a1aa5e98a10e13c4b86a8721ec4288f1224acb08cd1621947f0a126406d23ca112e1ec2687f126554af)
(k 8 37 0x4bc10260c85929276224a694b2aa4bc274912bc24c2f497304289470b625e37846c0f5172542892d2c24d43a86710e4f8339aa284b30951acb3892a2609296646c97a2e588509920ba558958912a412e4f8448e65c84bd2513e46c2ccc11922c4548fa15e2246091a166234559631626bc0b3254af4ac3392310651c3e84a9825544bc9d1224c864828458a2e4bcaa8550af2f43e89d09e2ac4c8830992544bc9123c8592328e28e6a85b0de6684a8a125646c4c98a064891ade8d821a5e1ac46c929225784e8c52642364c4cd26a2f446a5611eaa8951823545c8f611e12e20c3386f304a683d2aa2c4494cd0a21f4438d51922a44686089724a5c8ab1323f8338c11522e485)))))))))))
(k 1 0 0x0))))
(br 134
(br 135
(br 139
(br 146
(br 152
(br 106
(k 5 18 0x1431910e656c5d977574669612aeb58c30b10c34b5471a312cca85fb3217e9a89aafa0a14fd2f)
(br 176
(k 4 9 0x34c694bf33e1429f8c92b64bcbe959)
(k 8 28 0x16f0b1a7e50c24c6918256c5d8d715e568c911227e9782c4288b28e656853112665370c92c6a38458a915e20c5c8d31764386b8bf1e41571ccadaba1424399315d664a389912e15450c5753f36a6f4d699d32a4d4b69b14bc3244bb1a1e5b90baaa2d282ec378871922bcbc86910629cc68c1054a6a2eda517a568568ea0a11a623c5395a6947d1631626796d15135c3c8ca28e6d8c303c9722c4284548abb4a5f8af17a0a1575b90bf6a407a5f8a91062bc6d8b925c648b98bf3041dc284bf0cf3249b9962de5748915728e5644f9b9322574979650c94fca195a4a8578648a12fc5c8d71963042bad292e73417e64b5219eb78510c12245da920ae97e9f84a95b50cd28b1a8e292b78db5f41832b45f9732c4ad96d16331e4dd59151574d68a3a922caca85f8934fcbea5a15230e1acbf26e4bc3984caf25bca38b11920a10ca369762541623989b926658b794734a12a6492d30a6186197a36ccd)))
(br 103
(k 8 27 0x106508508ad2564d577177324a184aa361924c8a39b64bc5dcae8c933458c6d88b1021b64189323610c4c8cd1861bc2649a9433245449a8f60a636c3d97333a29c6b8bf2ae4bca49430a1254cab225855904f8a91060624b95a1fc459491441ae5896318655c458811261ec9f92f2c22a2bb9494b4544574a886f28e4d46d83199a56d6312612a2f86198b2aedc84b0ad1cc658bb17235c4fcab861a6a4dc18d83256bb98d21412abb8db28e13ec498b0bf4a456d7919a324ca85fa924bda513525e4dc2c65dc5449489f30c5886f1b64285f99620ca1159144b0b0234a2a22e45f9422ec264c925a5856d18110a1449796525a5dcb0982142252a3858a6e15d284c59351769f8a39614b42a6b0a5e50c669aa27e524ab8aca8e181255432da27eb08d50d54d42b4511b64b57d)
(br 109
(k 2 3 0x25e30d4b)
(br 96
(k 6 22 0x1652be2f4448bb2862c54912956cb792b26e69413724d77302204e6929137255510b16e42ca949772863c8589515e44fcbe9495841e52f16f29296861a8e0bf524c9)
(k 8 28 0x4a8c32a24b92b2ae4b4b08a717e324a385958109f0e232497ae612e2e49b97d192a984a9522a229661976186578c097a2b464424c4a9424b4be98919232c4b92f5dc54d9518f64cad82fcc31764bc2ec790952bc24cad0ad32c32cc94a430c4996212a4bd8b19a9f8bb8a8a7ebc8439650f62bc9b8b10c530cb398315b54cc294750c2d607f06a2fcc32ae22c5eae66ec658a5b1661d3f0e620c8d9472a6142a18499432a662d5b5241721866ac538992d655ca997e5e4968c915a186579490c32d6588cd4fcce95130e20ca18732b6b18ad94336660cc88bbaa605dab656b0a58c334c30b917e5e82255b4b429cc956421c5c8bd08530cc58710f62bc6589495a32425464af22e6a49a609917a2544a4ad0bd1949a8c3051524968c94fcd7)))))
(br 152
(br 109
(k 3 6 0x679972d65bc4b88f)
(br 106
(k 8 22 0x1435f4d69952ae5c4d28539434d450d9315d334a789fa520a88822e9572766dc2f29a92d2fa30446aea2a24f89933c1cc9a99625225265a8e053937255750972f43386d1721328d8c1152584c307314e1865e85f93e19a214630951ac4d487346584254c119626a5c8a912c30c6795b2f25bc9b8bf2ba55c9d84b4bc32c6f09794e2e4658bf16219a2fcae9512ae3992d0de5d8458589a55d46ec9484b1575e455c95b4a5f8b589f2ec2ec658de2ae50caea5e19e2ec369520955456f34c1163045c99e23c548bd1764ac4494f14f19e6984b18621c83)
(br 154
(k 7 23 0x1961cca115120cbe849943106564c987a162329630b134c12b334af2fa29ca798635c5a45684c93a23c438851693341ed7d2a45c81528d8cd17f2b4be93b29e544b0aca2a2d296d17216907ac79965f825ccf0b117e659431ae2e4510cd0cd33c50cbf1723c8c913f0d3324af97d25658c5d5a51625244fd3b29ebc89f856aae50c5494f0734bc6189f2ec1b52aeb49494bc66d1b2a2236be84799a3245897a27e9482b5652c62a4b998313e30d47)
(br 74
(k 8 25 0x978539a650c195510d724c6186356b2f2096ae97e0bf25ec7b4a0bf32da10cb0a946d7d03c96b644c1a8e32450c5495d2de1963425f8c317a0725885888732ec696d5942b4abaa20c35449956429c5f8590cb2b4d2865a8e1bccd0cb2e61e45087b1732c41e48509617c214c10cf264438aea8614313a568431121e46092e14e5e8be8930e65783d8be9966684985fa86478659ae28651d6304295a4189b9862aea786b8cb17e4fc3c8cd0bf10a334ad8832845f4af46d75)
(br 66
(k 8 24 0x932d651c2b4174bf1ae25c4984694e0b15d49f1b913e61897ada1e4234b91752f46158d15d15b4bd69564d28698a1845144d686534a21c142ba9492da21d1b1861ac50d2f36a1741e8b96845485ad2f2742345093234a6086585892611a5e8d8ab226edc89916d28417e5689318626460872126ae82c48d1ac978608932c634c35c8d19e378c895963425e56ad217a29c7918725e438284bcb2257451ccb34a0de978cf18626449b4225e2845e8a909360c5393a25e30c67896b285f8a10a72ec1eccf0bf14e51cc33340de50c3488d0bf24cd296b28e20cad13215a608b90cd2f57d)
(k 7 21 0x965f83d92668cb08712de28615e2fc4c88911649863152524418a717a5d89d08f07f46cc305492667812d1b35c34c34cd719e29c6f0830bb5ac979821822fd4704b17a21c106658de1066b8932c619a6184c8ad2fc31aa1a8e0b10732bccb10e1965f8a192660c8d833cb15bcb184f88f10e4185098617e5e84e9ae17e2f46586791a24c618c219625e568a190e1e46b8bf1265d8578cb17e66aea2e475))))))
(br 148
(k 8 26 0xc34fd652d221d7308d5ec2755b0c1186684498c954c5c8195492b654c3b92a27ea88618b9996274bb96b1762e4584c152c5e84b4c110e30cc50c908a12a2d8c32a621c525a512f314bf0c313f5d449951306314b58d32cecb8b6a8e4dc09d1422e4a99732346296d17e2f53f26e51d850c558c2544dd3f3069a825d750c333c0be9f8b699e63cb197e1352fc7b06192ea585accf56c2c429cbf19652d6106f17251cb09822ce1bc619355fc27eb588b2ce30cbb9374bcd513716152d2b0a895d2b660caf959584418732ce1829b8ad96154c438bb95b2ce4dc56d7319e30462a5e26a959472b452ca48418935ac578952b234d4f)
(br 150
(k 8 23 0x26eb795323653ca39a506595aa88ad9591611352045e9671595acc7a5e4dcb194f28e1c15649aa362b24dcb1b2213ab88679375440ad5651b25eb4aca28e53cad8a71726945f951175335490a994928eac9632ee53c5251b6545441624e96926e65b0a17e12ca79672ae60cba98f2fa2b43793510624ca395119a46cc506297e24c4e96f1a630c2e8b09626542fd630c22f4b49820cf4ec22d470cf20c658d31822ec51d6f2ea64c63d3f26e1775949aa5e0b5ac258ab6334d5)
(br 174
(k 4 6 0x196584594bf12f314b194f)
(br 157
(k 6 22 0x4d46945cd6b362634c0aca54c4fcc532e1825f9471652c25acb79772b25d4cb98328e36d4b30a58c5b557147354524355612b25bcb68895444fd4f17329e568aba56292a195b)
(br 101
(k 7 23 0x9f86793f524418d328628633c50cc089aada9f8ba91a6944e967594af98515a51c6a86a97917633c5f8ad2ce36cac8bb9812d2a4947584594a1897a9251d5717327e20cbc8d31268d8b0b06186b78c098232665ca39831865bc60a6e27e4dc24d572b220c6999f18251cb69435445cd5b)
(k 8 29 0x1635a4b89a5316604bb9670954dcaf8c52c254c2b2143525610c32fc699734fc4d45f9890e22f45395f30260c565435a4a98479b6978a1aaeb2862a9e0aca7e9796b2ce2d2a597112658ca7b2e0b6ad229c9f9892e20bf525653522da54d594bcb396326e65c594baa9e2daab9615e45b4b19832d26a82ec62ac223ca58db2b2a38b09732eeb788d86aacac284e8baaa6ad850c69a5e608b29790265492d697983286159525650fa58c23c4bc99334bf13a25eb98c50b9a92bb8bcb2e3045cd6f1aa2eaad9850c1584a394f63410e58d693062865795f095634b09a532a62c6b8b2aee2b2a597d1922cebc94729e354ad06bccf26e3144e971594b08c934a53c6a9794ac30c33cb38b11765d460557044a36bb86c51b172674c096b52c33d59175137604ac8bf4fc33d490d32c2a7a6a50c6d96d2b630551))))))))
(br 151
(br 109
(k 8 23 0x254669ab02b426d331cc9713315a4f8b91735a575028e9895a4ecb295b29228e92ae655466b3217e09e4f8632626585c8fe23c156a48bf1755349aaa605f93613327d7711ea6953099a9a3193b14d5246693761c2664b856b023341cd932765a40ee99a9219c9893711e578ad85dc9da66266a692e61c534ada8e4dc2b5690fe55c988861722fc5786b2ce32cc305549a8c52e6658bf13b2b4971362f45c8c324a23c9b85b49754d2d0ba8af25a568569962accf09d95a15a5f95319e30c5bcb92c212e2a63a9a50aa2e52d1312ac2748516955426655ab615a6284b9334d513)
(br 148
(br 100
(k 8 23 0x30c568af0d764c634bf0ae99619612a618d715a2bd075d432c9f94726ea584f88b07335c3b8bd32660cda8ab4c44c4a917326654cc68338bd0a90aa398cb0f230c5753f326838618ad32635cc18ab4c52509f0a9594b487110e2ac2fc55aea0ca578c08a92f5a504383987130c3f85d13f32d0715a2ac4594b3145bc4e8ad9372b44f8a91b424a539751421d4b986d0ee26c568bd1161865f8a90c30792fc4d857916398a995613e6591e0a4aea98a260614fc438732de4dca499d16f5344f84c55d18644d250569ae29c9b8c30ea2bc19c6d10eba9a611a314bb02ca389492a64a87b0ba2b4a70a722c2748f0ee23426cbd0da1365d8af09b2fc30c9f1812ac899821522bcae8ab04aaba1949b88728e4fc4944a84f1a69984a956159254558c16d426c612b42bc69b4a2de5a4b2a261a64584089d1132343f8ab12527ccb0872eccf)
(br 181
(br 105
(k 7 23 0xcf2c241c5bc1528394e63c3d8cb17e27c5d83791e2aab38ac96f17e59c5d8cb5d45e8ada5a305491374ac33d690870a70960183795b36e4793b2ee9f84b54912a17656d3f2aa4dcd713f0bb1ae4dcaa96f0f6302a48962f42155b19e59d5304399e29c378cfa0e1ec4ad3b1742f42f4d290a4ec6098131a4b481)
(k 8 25 0x29217e2da29cb38a3b665d98120e2740c69f9ae3026096f107182a4aa65dc54c9fa962d265854c29d071564fc60a9252c659ab07364c7b0974ecc18a98302b7a0e2f4628cb162a482755d51c3d8c11812ee57cae98d2fe275691774b4346a399365c4b5610b7a0e5b4cb95f2c25a5310c113aa5851c735492e6584c1152574574b48a9356585070c1204b68b6aaa5644f860a5a2a6628554954943d883ace4d8575750d54b42596926252cbf2562ee30460d0714b194ac92d18a354dba760d521cb38d720e142574468bb2d2584b392d1ae4aca717e6acac8bba961b96bcb9898b224b4c5a8e9f9860e628e28e3984ea9257ccf2d264cac867aa621c378c98f663c51d5b0bf4c418d3b16f30c14e5bccc8c1524c887932e2b4b492d5ed13))
(br 163
(br 97
(k 7 23 0x5ec2ad530d589f09b2e45a4bd30450ade2ea5a58717b10c2e55d18a0ce14e5ed6f2ce5745087515621c6588f35627c6293a15341cb08ba8b95cc730838870fe27c558bd275b718710a548469612ec5844c4c152c2d289862af62a8b98c119e9685094b17518a5b56916d54c52c8d0bf4b4a68a5b6e5753f)
(k 8 24 0x6a85a53f1a55d43c95917b574cca0e1b45d97e04e1746a84b1022c4354bb13a678458bb4c42ec57054c6287220425a0e0fe6a85f8852ec2553127c2f42f4214a941c9889113a2c4538629763182345d85d1aa2a645ada52c5e8b12626084389726e2542e4bb97e19e538c51820ca9885f93e5682c5331422e443885296354ac93126e56c538de14e2fc19d4d2ba2a4ad90760c19e428a917a4c43786708d3043049d44c152574969992d244c5697e60c608a712e1a51049b2b6266cb9312c25584384baa60de44c7323c5dcb382c24ba66234568a72acad85d9335cca589108118237837a7e0e6458898ea2e64789f06f13e5eca595d2b65342fd0760ccb))
(br 64
(k 8 26 0x2fc4590a2a45e8a70e62ac6b89d15e2ca698628d313314cd993729618c3999618a4fc4a9860af5349f97729235c2552519c63c4e8da0654fc69969362234459610da2a44e99e04287312e235813625a49513a5844888b15e2a412a2f5070aa10ca589d15624a658d363c7b03b996c6842829c951563288d18a1443c8c324a608494a6b2a4782fc609653153b1654b414b304950862acb08bb1222a4276609070824e8b497a1822fcb495b0922a45c8cb2c22742aa5a15d5b5c502544698241c99b4256c67b16aa8d08aa9824b4b49372ca315131551692f4a58cf27e7145a5950da12a4955d2c24b559)
(br 96
(k 5 21 0x698ad29a13498983276274a586d20e4dc5c87f0f62ac4a8cb0862bc2ecd7)
(br 78
(k 2 2 0x428bd)
(br 98
(k 3 5 0x4cd7313610c32c73)
(br 172
(k 8 23 0x3544eccf2962966594919564c5e86a9762e69293714931e15a4ad3717352c9f84b8bf12a1765e88f18c1cc2b4cf2bc354cb0e46ccbb8b119652c3f8af53444c2b4bb9612e65252d1694fca587329a1622557524a6b84a82e9421692849baea24ac892d0bd59421d5517632c33cb109f90e5849895f0ae1b4398ad29a2a64f9550ea2c4899aa19e1ed3b34c26e0ca9faea0e6a58cea9a1429691a2264ac33d492624eca585da7e584c31750cbb325d57325a0ca9f95b2260f227c538ab25a4fd8f169302524c987b11a574b79752260675a4548bb10e56ccf8655cc1ed2d2aa69835d8f4ec41d371bc23c14d5cc9513e2bcc599341cad93b2962ec30c970ee2969b89b89b91aa982550735c4dca90dc955254a989bb024ec479b531a52cb499527e4b45db762b633c538bb21c21caa93b0b7a0eb994b1560c317e838972de2ed5335423c658d544c4b)
(k 6 16 0x9627e9d86313e1964b8658ee12e5e883936176368a69ae1ae9886595615e25c35c9b1561dc3f8a71ec1aaa6b062b689937)))))))))
(br 152
(br 137
(br 159
(k 7 15 0x2ae2d211a6e5791616355936e33492829c29ccf0a71bc618ab5945856d1a149426487324574970bab2e33cae9b711ead8c88c92ba6b832ea1aca5cccc8bcb1a9a85a46bce2aca0cd5957532a2f42ed49172b98e497355cac85d8b9b2e5b55b15b6dd47)
(k 8 26 0x5a4b58bd85fb1e6f4b69a518255d49332494ca86684f2e65ac4b8cf176a38c7ac21865245d4a48bd63d8d2be17b26e354af99731a60d6b574524bd98f2ea46da12b60a710e32d7b1654dca38ab09563c304bf17a2ed430a4aca684b99612be56ca38bf286648b497915a694b99a132e68cc698328e57d35019d494948d844a6e2b4ad9471aa4d55902a8c116f32d8f4ec13630ebcaf609e9b93b28edb8ba82f85f9764388f23635c3785592e292ae96f1962de3d864a7645826ca1ac257cae9592ca63c2eca70b0a8e6595b17a17eab8a394360c2ec5a57b2ba2a44e8de35c12c6b91604b26c6318f29226c4b8cf28e1495acbf2ac2925f88b1ec77))
(br 105
(k 7 21 0xc35757b32a5d453453916b78aca7e1592ba3545499923492af22b221492b1a2b65bd6917b60c4fc524468ae90e2ec578cb18263430c9d0f6258b48b5a7e378bc91626eab8ba895ab29d94d5942925e56915764ca6a6a2aed2822cad1492a4494af0951b42d254a6a0c35749f8a11529583c98210e5e846976648b0853a7e46ca494331a6bcb9861d6b2364ac4d55f1495cc578578ae1bca6aca10abb8ae96f60c0e55b1354dc9f)
(br 97
(br 188
(k 6 23 0x13a5846685f92a2966a96f0d54dc29d2b5a45253f1756445d45124a2d62e62fd495945d5a106d5c45ac4d56957c5d4b591a2e2ae8b5a7626a51d4d08d27e5d5590af13e12a548c10ca494c9)
(br 149
(k 4 11 0x1691923043556f3322d6ae9a523652ca6935)
(br 141
(k 4 12 0x5f89b32e2bcbb95f2c260c5d843a7e27c5bd4d)
(k 8 28 0x9b0a913a57c5388f2864389a92e1321884b8cd0e6838188b593a57cbd8d5574354bb0cf2d2524468bb2ba5785645f94e574bb8cf1761763699d16b644cb96d3164d4b095f10c12cc10afa7e584525731bc2346689d07f1b4274bd19c33c5d8a732e584af8b6af62f4609ae192192ae9432c25653b0c3aba9b9a50a7534132a585494e09d2a42a45b4970e22ac9519219a33c4f0bdaca53a7e0bf2549f0a919c2962dab49914fcd50bf2da20e5396915619c430eda96608b997605d93619a538a9594cc8339824949a9711722eaac94d2f417652c67937286285750ce468a589f2f6534b284f31661c5db4aa3826aa5973274bd8af2865349d99317657c18c83982575830b914e14e31a2d6b49821ec478730a732c9517e5844c8468fe065254608a3ad2234b090a12a2846d1652a41824693e1a351ce29b532a694a685d19c1ec608653245a4bb0c94945ac57d692ba2fcd509f5656f))))
(k 8 24 0x1e4870bd0464f8838990992ec5694d33c2ed6b05f99e1343c96b19c15a6789b1ec2649d15746c1725d89d12e5bd8f14b2bc25d5b15908b324b594b26a6b8b78a5af295841ccf4ec2845c88d04e88d26cad98314e72c958b7916116ac854992678538f62ca5785d8b49832dab293714e2f44795b10c5742b45ed4731e2bcbb2ac5fc18d6f11e0e6b58679765ecc18431565f867839ade9d8668ab15a584ae95b38e69c5a5b70bb2bc5a50706614c2cab497e4389b8af52c56cbf95f2d661d3f50c26c27c1cca3a860e6b58d526a192558aeb0646cd68afa7e6799368c1ae22d730f62b44b90734663c1cd3526e11e50d4730611e5384dd4336e35ca588f0deb584f0461161ecb584f14e4dc83877306198399560f6298b2a7e27ccb))))
(br 164
(br 131
(k 8 26 0x2da574608af35665433cd08a71162bd6931a1742d2b58b7ae62fc459c31995754716d3242deb28b117a2a4d309519a6f4a699528e154a1834d5d21457ab20c9b5e1ac579912be555650f622cb49ab2e61fc6b8d34fc5545ad775e45bd4b0aeae62ba2a464d9534cd296956c534c497b11a2e4578752b2654a5aa617e15e1a1554c799b2fc9f8b95a4554cf1ae67c5b55d1929982a8951822f4d28a92963329988528654d3b0378d31862bc588c7ade17aac8a9312aa86d155634ae8acaf22e4554cd1691744fca12d6325810c319e34c5e9ab0ba14e378b5ade2969d8a6ab62dea38bc95b2d6a9812ab7ad6d286793a2962e6b78b932ab6863d3b32ac88a388f5a451c22d6f5dc33cbb9ad15e35c9d9811a6998328c106692a174468771221fc608bd29c3a83a9332bcc95d41ec0cec0a6664c304c305fa669f89991615e6ecbd0bd35c0fe508af14e21cc697932a12a3784aa664fcd30a154d25)
(br 95
(br 195
(k 8 28 0x132155214698af1866449d9653325a41485119230254cb79652ae8d84a8852354d09944c594a92ba2ec1125a4bb913214c50635ac10e2149da9a2f43d8bb23c2648999a28e6043344ecc311a192c98459760ce6284a8f64c8764c693264ca692d302574810a9133334ae95729a2f4c0a4a1762ac6acc313e1ecc993b17a478479a63565745d9255ac44cb4a869f82aa3b94d2ea9f96513f2542b93532c214234b595610c12c4da8e0c628e4093e34c649822de6341164c88d21422ccb07f57419c3d08d2a410d6b08521c304bb0bd8ce6684c8cd1d422c66a6a1cc10e286458ce2669fa4a16c2ca468cd2ba1cc9a99210e9689a96534c1dcb494d3261ec6685b5472145a5351536045e55713534c6096f46ccf)
(br 182
(k 7 22 0x2663424caf2aa8d32361a65d5a5155236c989fa5a27e214179a12c25bd6908b09519a9f89f32451c4b91e32a554b282f30410a9f88f236174b794b0a23044fcc925a6949a84aad22ec26ccf1ae2d89984c8bb4fc668af25a34c8d9690954d423c7512e438aa8998c09024a84bb2a4d428842829c955d4a12ca11e64a9a0972eab4827e4393250850a9a236288a391a2eab59352ba4b4648af314324bd)
(k 8 24 0x995dcb3862a3619a3024288b15e13f15ebba6618a8d94d27628e8984cb322aa46b4207b14730da113e5348f1af11a4d411a32840aca2ca1997526a324012d227c06d6b1721f4a699612d0c544cc0b424eca713311306cc106696f2d64d4439b726651c4593b25ad0a8630250c6083047b44c9d8730a730c668b5b4a4d45792a0cf26a1ac968022ec9984a9992ba469ae23606c6588f36e5dc1ecd710e698629470e6ab8265692360bab5e8d95509528eb499e28ed094b25a08d304baade1826bd250c99824784a95753414ebc8c13145a4c0b162b26bd6516f4ec35d3354c29a4fc5393324add93b2ee17cbd)))
(br 185
(k 8 28 0x15e3d8bb11a17625ca68b10c64ec5788723c4584784290e51c5498612e54c9d87b56c51c9d06499a1323296929a144448649822843d86f1772ae578d308727455cbd0ce17a494c30c1063096594a19622bc970968bd28655d3f15215c699791822c44e93509718c3587b0c31fcb788b0ee24a4f8af23c9b12513e25c578bd08730c30c8f0c126aa38299765c84f89b0ae61c3391b2ae2542848713a2bc5e98a081176258330b922c608b103317955caf3a62ce605430814ec5dd9f0970e62c4adad61134fc8f08f18c2769993e34c0b6549790d610c3987b2fe534c388f1625dc25cb915e52cc332c5d4aa8cf27e3045785105792a409912d20ba4e8b497a4b41d44e9921522a8378c93140ee18cbb2b60992ec8713ac7830c4c92d152b48cf4d4d7)
(br 176
(k 8 27 0x565651322a4ae94252c968678ab99a9a89f17606529633d652662749b06694b594a71872ce1cca98bb2ee44c8d957266574ba90a1873365accf25ab783ab2204eaca4b5a169414744c57833dbd3353511e26a5098131ab489aa9a2ee19aa3ab62d26b85d830c648811162ed651944f9812ba35cc892d29a5a47d09913f2ecaf9571755bca584eb422864789992e1aead8d7aa62de8983ab7a10a4ec6bb4a574c092d29a4686957531a324c88d730244c969693045bc30d472b61dc32d3315f5344cc9b2a62248d8d6982574c502753f18256c6baca0c95d47529a5a4c09352ba6983249998f2d66853f0ce27e619a515e6442eeb795b31e9694d2b22b6a98c11ae34d25)
(br 101
(k 1 0 0x0)
(br 173
(k 1 0 0x0)
(br 77
(br 100
(k 6 20 0x4a8ba9a62bc478184ac8671421f5a930c594a90a752c23cbb0538a92544796935cc0892847aca605a505788f6a48d0e2352a68479471329a95d1351d4534c5)
(br 221
(k 7 32 0x44cc329622c27d331a62ec22627cb596927e66cca92d11650cab8770862ac998b699551c27cd303291a5d98221c668750cd2648108d18924aaaab21722f44e99531a1c82ce609332ae1eca726e1dc438530e61d4898de19e55d350b4a6a8d825d130d5a6a618730f626a6991e18225cc502348133caf)
(k 8 25 0x264d28a18af5a42f4bb89530244cc10d7096982a393a09d236618ce11a698a389b976478b489911a25c870812d23d8478d709933c3909714b28e608de0bb0a72649283125a3143386f13a618d3276147594579571ae314c7a3617662c899822cea1a7e19b5a54d0619821722f4628571761dc8105d982319750e619e4585893a10a314ab95329a2051b09d5dc534390ce0ce3d8409ae06518a1cca71bc14e2793729a234338b5aa627cd30cd5641472ce5eca984116244cb89862ec378c593735c6288b304ac8730ce4b851cc31ae47ade10e30433c9909527c8d8c795e4ec558c785da8ed284093a34c2ecd715219c26a274cf12e3049f98f1ed33)))
(k 7 29 0x30cc495d2966744288b1521325d8d317a254d28b918a7140bb595131722bc5a4d316f2157516f62ca98ac96f33c5bc508c546c23c5d3022de9288da9a064b025a43d94b0da23c3e8853125945d9775bc4f88d13a314578ab3042de21cc595725a5eca71762269f8b5aee5348d88991618662a8e19e2eab78c51721a6508a5aaa5753b0bb10a13a678d310e1423d86491a176a395d0bb33533))))))))
(br 172
(br 146
(k 7 17 0x13705748b51cab99e1ec9a98f3265e430d4b0af2ba52cd5839ade30c4c99953408b33d6f2ca5dc668bab02aa84d42b49b33ca194b2ee44c6188f3242eab786595352ce18673024dc6b94d14d34c5ed8714b2a6578a5b26838899bd2ea5cca98af56c19e4397b0ccae6bb8cb0f270ccb88f26e63c3d91332634d2d)
(br 154
(k 7 18 0x19e192684a193705faa66a49594317365cba8d712b55d6905d8cf5ad770ab99e8d9790c317e64cb69732a632d4b5942fcc099717221c25c2fca9aaa2c29694312d65cb48a1354152b2b923264d8c91652f632464cc0b1a57cc58b0b32284ba96915550c5ed972b45b460579286a58b082eca754c70d6737664c6487116750cab8a594365c59c634c32aeda8cb33422626d791922bc61857a862e4af8d32da5ea7e1753254d)
(k 8 25 0x26c89975113584aa95d2de4dc3d8cb15a55c3991b161226b599b05fd6161c29d7b1ae35eab96916d634c596718b31a5b46a9911722c5470cd2c235d7509b5745d56f54c4fc89955236376b59972ae66d77165137554cb97b13759d930cb9762daaa88911e32d7313f0da59cbb8bd1961eccb98d15e698b7a7613f35c6a8cd27651ca98cb2c2ad8959672da51c63cb68b115e35d7509daea2ea9f97b17a46c2144fd8f5a446d671554acc30671ad5d4ad1931475ec4dd1b66432ab993b2564fc57aba2daad85b49505393f2c2e68b1354288c0aaa284cc9690850cf354bd86f2c26545a49b1735542c4d7192b79a6a68ae86727634c579993024fcaa96129626543)))
(br 146
(k 8 27 0x15d28e165684325335b454ccc98d624142cc98d6545756b1a56ac2fd8f05faea2bc6b97b2be9a8ae8d53565ec83983182618b9ade0f6ab85f97708b664ae8bb1ae56c578c31cc574d5a9a0a6a6a5ac658c32de55ca16042de509a604cc6595725660d3519e66b02aa8a381dc40aaa14e6f4a9155376a38850ad15629c589812fe57cbcb1a5eca99b11795d4665914fc4fd570a3aead282b5a1574284678790f64cc6b8d356c2fc4fccd15635c398d363cb582646187b334c91775bc1aa5d9828983c810e618bb5b4dd94241cbc93315e32caa84f99263cad95729a35c56a960ad902d09bb316574698ad2d64cd2d)
(br 186
(k 7 29 0x2ce3b9791760a730621cb69a1122274cca26a386587b15a6486493e12eb286a8bf5dc44c44ccd18a2bc2eca719227c8900caa390a899af1a627cbfb4a362354b68cb1ae59cdf9c33162f2b99ab32e266a19bd34a60cd7b0222654d2d17755d3518241cb795b296574aa93b)
(br 154
(br 137
(k 8 18 0x969433024b8c90c304088f0fe25c26a7e6584d8ea34a5f8d30b487f0ea2b45553f2f66586b1a646ccf13f604a90ab08760ca397611623c2ecab0f634c3a8c92f230c890bb28e0ce5f83d8aa932132a384c9026789f8c594e618a99551555a4569a51774b4973340ee5d8449861e45585494219e6597711e2040f46697e2a65a5a5055912458448da2d24fcc0a866a867d5531657c4b99b17e2aac08cd1ad54c50899aca28eb699d1336947357b16d50c85)
(k 8 26 0x2da33427ea38a391b2d6224cf15635c699ad15e57ca68b6b1e2b4c58a6b56b48a697b28653847aa6694aa83154d2aa62c9596b029d7f1ae9f8ad16d5355317f5cc4fd1b14d60ca1b0215529a35427d473169996b14730c2be9994e2aa6b99b0af30e534a3a8634ccb1531926f4659473725546689d155147664c58a11972f6b683688519a26cd889d09b5b53308734c54c698a96f53f1552a6d285358146da30a9a8e605570ab9695b45954335a60c449a515a5552d))
(k 8 29 0xa984fc0cacb9022b4379a94b4c5818a5391331640b4e15b4b4d710ab296720e5dc8d83786191b315810ba2de64862aae2dab485bca196d34262a9615a5355d0714c93425ccc55e461c0a763d4d2262a4099685652d2a195d38a55ca593b18f56c50d6b2045584fd8f2ae5ac698de31ebc821da1174d5096889b1e4096b2be62cd29072d2574a58c7af2286c0aaa20e5bc3389b14e2fc19a25cdb9025746b96720e274bb94b3322b5a110a99852cd50bf2ca2ee6a8b4aaa4099915aca84cc8daee52cad94333255547)))))))))
(br 148
(br 131
(br 95
(br 157
(k 7 21 0x64454c5258f0ea4b9551025dccf8a490a3024f849a8e12e3f83d89360c2faa495528e3083d88a2a64ac4f8a115a6784fc8130c52559020563694a90538c79aa2c98d1362bc409591492142849118f314b085cafa554306428952a41fcaa95aae85484aaba2b4c9)
(br 163
(k 8 23 0x12a09f2545dd911bd4c45dd9f30632c262a8986126ccb4a1a413e34a7e2ce55412a50aea6545ad3f046adac58ad5742da4bb6656433a3388b5bc18624c952de1861889b0871622348b1922042984593e3985cca99ab30659c952de1a421d8f58c22cb99312b215cb789517713621c9330658c318cb1e424c9989b3045b44d8fe08522c5e89289530c479610e6174554cb13e2b4a90410b6096458b10952a429a4a93611626c5485491ab1819c85085254c30932b4cf)
(k 8 22 0x2e69988118f0b6ae82e952292aa8c91752c6a684b1632cecd8c333cac8cf9750ca12c3f9692e659caa9592a2b789734e4fc2da5d4bd98b29cae87f37e2a4d29872ee5bc6796706458118126cd285315e35c609261266498b152169604db93e3822c24fac633aaea6627e24cc30c356553058c699530ce61ca718124cb397730cdf9970fe2b26796f32225c3995534ab58359770ce23c3f8810f613caa96f2f659c54963081096554c793e32cd997d2b25ad83)))
(br 97
(br 53
(k 7 20 0x3046b84f11e5882d65888d0f64a873182274a70930e41264a9aa11a6286093e126304478a10da5786290214e6482141ec432c25eca729e26e4384a8da32c32caf2ce1522a64384f2c21b53f0d511e2984386994e3184a9020de4f82ca5093b1aa5394f2ce2bc4f85364c2a49b09535d59)
(br 159
(k 7 24 0xd33262925fc4796d0ae57c5b48737e14c12d4715e59ca79852c235d590acabecb84f8a39b32d664cc094f1a6324c3ace29c578d72a4db93b0c0aca7249d9532c2244b689d30a6546494715221c2a5670b16dc54d2518ac88539252ce4dc3d88d0ea14e5886d15915c3481890e35c608af12614e5e8e688719464c6106d1444dc438672b25ec4b8af276be84a9925a575)
(br 168
(k 8 26 0xae92aa98671220baa8eae8766b4c88ba89f69451c498d718a2746d29e2b29d8575594ac214631822b2578a995f2d618c9d92b18ac08254ac8cb11e19d4708615ca796f1264b80da4a9aa6944e9612fa554a90ba92a2bc2c87d0c6304354a91375bc628820d32c42c4a71592a4338c115e12a4f94f18a19858caca8e604b98932762769594f67c1552daba95951c549811b70ca9d94f13c54c4dd592d623cd183786d2c45bd4f15529eae85389611e498a9a76152578d709527c2c52b18ac182e4952045aca796f2b26e4b28a3aee29a498b194d5ccaf98316327c19d5330e3046b98115e4ad67)
(k 8 25 0xb610aa38af254d18931375bc6488117d5a4af93b0c092a594b19472926ccbf8aab0e5ec988b1a765bce58d756410aac93e26e2c52b13719c0c133e6dc952ba24c4093b0c6322b795915219d4725c6645ecdd9a30af2c4198535d451d59051d53254bd87521c1155f0954ec4084e93e14221c8d0872766a85893b4ac6b8c51cc5dcb69732b22ba5a5632de604338319a62bca98aca56a680b6284a492a6acae8ba88f2c44f8a951c5d5972fe2eaaf9810ce61c6993b13c60c58a9e16332e5744389325c6796b0aa19c6744a97d2d624cc39992a4ac8d325664c6b98115e32567))))
(br 53
(k 6 25 0x149032c9f12e214568430a63542e92b4ed630259a627c4ba6e09f2c47327e53c27d331ae0cf2c55310259c2b4214c10cb2c433d6729a16c4e84a93e162509260a9a4a548450ae27c608af32425427cad21c35cc5)
(br 103
(k 8 26 0xaf02bd252a421c4cc7b08a15c62c8d1062ea3495a2042bc468c222c126b79820cb2b48515927c5092a15e3c84989b1022bc5389f16f644308a90a91745685116f15246849873694565852e42ea5c8790a132cc99a507927caa86595a6a8136699612f6544adaea1fc428998e614e4383095e2aa54899b3e16b2569bab222caf8c79634ec4ed730959aa4f85243199b2be3796b2b2535670af54c104af84293e5cc65a8e58851c54d75254724873121ec4f8c12c22ea428c988a5f49595130a594284658a391629cb09aa31e59d4d262172d28acb02b480c221c955d4459471934cc2b4850af274494a904aa66b389b93b2a6284998439525a45ada532a625bb06992a4942bc7b1160d4c48ba147254659a514e5a44288a12a4ec4cd673125a59f2aa17f2e656c3796333e4ccb388511651c1e56d34a5a4539726a8b28ac9aa4cc4e9554ac0d31c4ba92a174cf8af3255d)
(k 8 22 0xc1a8e09751c5892a174398d715e13c3d99606a90a2b43a8b911e2bcb10ad0972e46b8a110a2a49588b11e2bc9507b1cd3b163266b382549354c14cbd03c9264d85c84f152564568d50d7304428398f259c369a634e13b24d8f2fa304c599f13613e4684f8ae2bc4083dad6196af89d17a51ca705644d8b104d926c0967152234b912e524568af14ea994721c0e6699a50fa204b789113a284a38cb0872f4608499472a44f99213e1969d8bd15a2bcb794f13654cc5)))))
(br 106
(br 181
(k 8 24 0x17605329e5f84790e49898906296c9843a6e0bf54c630bf62c2ac2b1472561e4c98e629c534671733266584aca995653d630a79563d85385499651c419374ec304a58872f659c9b8bd2b62a5130771822ec20ca70b14c4898870de6986587b0cb4fcc386d17a31443853982af84389510624c2188f1424b46989117617e6285f94e14e5e84395227e21c969831565bc5d87f2621b45488f0c09614fcc996f25aac853a561ac9d85fb4a10e9b8be08d2a4538bd30a5846286d17627c2ecb09564b913095304c309297e0823b854cab196a388d17325425d3b064497254c309f29c4fcc08950a730cb9ab22a629c830b9a8eaf89fb2614e6dc9f9a74ac3165f95515a1dcb995b2a62a6208b0a5a4acc998f59c2cea39632aa4c496935186604c997b0c656416c20aa68989581b887226568771822c5370b9a7e0ad59d4727614e588898ee1869b8568da186958bb2a4cf)
(br 146
(k 7 18 0x315a72fe27e1ec609812262ac9885718a29c9309fb726449897657c2ac5349312a0e63d8398ee4dc899960fa564388a915d26e4cd551331cc2fc5117f1963285f9761968984f98212a2ce9f9131ec094ae9472c444c551351b4cf05f99e54c5d95926260c564b10e644cd30a131a2ec3f8cf26e2ac5492b13e17e338508951761fd3f182154368ae8a244cc3)
(br 97
(k 7 24 0x2fe11e27c33a4f89114e1cd750fe1423d97e13f2fd6118217e368bb1a50a158432d473263045d8972acaf86b15908f51c989833263045d89353c2fc234a712212caf9550e2584b998308759c5d8930d653c608ca19e898439472a429d370bf4ac21c254a71521543689f1473054b0951422ac5392b15244c6f)
(br 186
(k 8 25 0x29c7b2c644caa96929a23c2b6998a39260ca2f99661c32c4a8972ac2ad6709712aa984b98a13e9b824d472625d85f9473064c48713f12e2ec8993726256ca39932f41964b85f10e1ec77011e9f97ea99312ce19c3d8c508f26a254a392e13e9d9930bf28e254b11b41ec29d3b34c4ec3c95330e2c4bb94710e2f436abe0a724c2c48f1472ecc1045a8e1a64987b0da2f4438c108f2ec6f0b10952ceb984d53f0d34ec25c89aee59c12e9fa661561cc3f88b10ea384a91a5f865abe18110a1f42d97e5bc46871162328539473049b825c9517221c5891304d53325c4f14e34cad16308544c2888310e1e458cb1142304699531dc25c4689f2ec20ca99330e61ac1dc7927615a3691364ccf)
(k 8 19 0x9994f28e5683c99623c508c51630cb11c53899afe1b4bf08f304116a3a2609f2fc9995b29e5653113f19e698ac9352265bc4b8a929e4c44fccb1ec56c65a9628e19c65b0618232c5694f10e2a2a38c557c59c27c559a72fc11e5f8da2669f83390e11e608498c10dabf89fb261563d84f8bf34c32ca70ab0cb27d5f0d32ce25c305a110617c24c872f656ca9869a6e32ca387326667a9a27e51c4f8a8a625dc1a497152162ad85f98a17e608609a61b53b)))))
(br 146
(br 101
(k 7 23 0xa38254254bf15e284d98a94cccd84cc9557c4596b2b20d2a399e0a397e524aaac617c579592be5ac1989990634c9f0bf14d2c43991324c2c45f4255552b44085693e4c4ac85114261469a6e13e3a83b98a17e12a549370ea5646291328e2bc608bb32415e2ac950f63c84f84f92aa58a38b197d13e554d28c52264b8a930657cc2937182584c3)
(br 86
(k 8 27 0x2ee58c53a7e2548986dccf4cc1a610e58c9a99e9f95b30644cacafa2a25dcadaaa1772a64c4c88b114e4a88717532228462ad660d370a98aca9a2a4cf0a25dc4584a97e2a6608ab32424c6091352c3046accf2f656ca693f3164c45e89126660c5aca738e564b198f2e626c4585593ea38558648bf06721c5899e2844883392e2f445afe08711634cbf28e4dcaf89b14e2a68989723c2a644c9317a18228e8993f2acbe84ac54d3f1a6b5867afe4dcb12ec33c5555327e4c4628bd182324508970f652cc188f1762fcaf1310bb2aa24ca886d194db91330636e9a84cd5369ca586791315622cc98a612e54c8f15329644c988d31ecd7)
(br 175
(k 6 24 0x1cc7b30c6987911e538619521865583049561cbb8af0ab0c130cd70c35fc226608ce11330d470339823686b97205f2f45c8c91ae438558c361423c67ae614e23c51cc328462961)
(br 85
(k 6 23 0x5f861036a8e4dc1eca70f222c3f833ca11262e4618710d621c899370f23389b91e1448504ac95215931a53261dc49913314ad80c32548526cc28731264ccb08792264b85f9ae12a5782fc852ec2fcc1)
(k 8 30 0xc32543f8d32844f84b91e12a2d612e23cc30961e433c670ea2c42548108527c4fcd31264cca12fc958644aa92a9b9852c207b0ce23cbf2b64dc419550f224c628ee2ec0cf0f43787517e22c3385113e5c8a116b2ec3287d1621ec9b09f1c46b84ad6b12e65c27c588f656cc296113619e34c348ce35c5d8b929c30caf030c6521430ca11531743a86918d5544183508756c194b11ae2bc4b95214e64832eba83d2e6524c337663c18117642a7e22c699632b22bc2189721ccc82930a69423d5115356cc894d13e6e42ec5782f8bb27c790a692e29a61aaa2561ec71175324bd0a704f17a1843e8aa9721e8aa95e2c42f5750a492ac084d95504a19cc285892223c5f88b15e1f46501c49b0a75d495082094358910bd2c45789f09f2fc4992e1442546187d0ca33cb086115e6482925392a1c42088f10630cb08678c326cdc8b90a2428958c92ec069b7e4a98b1722bc5d93e3c8be965314c1)))))
(br 94
(k 5 22 0x6b8b1262234a78c91a62b44b85d15659c299822ec25c871475642b58509f4d41563d97e0b262879)
(br 101
(br 181
(k 8 24 0xad02b49314e57cac8a111a1fc9533c419891860ad59c9f85698229c628ab12620c970a16146148f0415845d829d1326e2aaa395b27e0ca14c6192a10a4195218a5cc5c8f214b14cb195f2c234c3c8c5106296c293e0d322618cad12620c1b8214a9584a484f9425cc5d96219e12a176588558e620d470bb1a69f89f96118229cb28d715620cb18d352458c7b18a3b84b85492d12a27ea68c152451c8f14928e2d8a4a6a12e1dc7515a12e30c3b88234cbf)
(k 8 22 0x5396233cad0370e62346997e19e40879085274578c31630e62ac2b66bd7717751ccf14760c2c6998930e63d860a962bc51c2bcbf14729cc32544cc52c3ca8e2ce9f88f0a72bcc28c3154266679ae0ab276898b109751c318569160c12b49f2b21565f84fd3b2ee59c4f8bf0a92acac8b10ee3d851cb112630c3d864aca5344d4bf0654fc29c552b21acad889a766782c4ab1e417e44cc10c325cad830cbf4fc25c428f610aaf82a4bf62c62c750ab0a71ec8994204997e204852aa6785f8c117414c7901b053b163b96219e194bb2356118f29a10a59ca3858ca6ac2be96d2e6644d896933269496b0a07d29a342a890a4b43a9492b6aa99515f19e30d750a11543c83293ac481dc952c24ecc50a712e23c6793530234c565931ae30d37))
(br 97
(k 6 17 0xa71621775541f11a53cb38468da584298ab15e0a7162b58428f62ac5788f0aa19c298d625c5da9a19420513)
(k 8 24 0x12a6788f10e25c59c4d9470c20f44788d0aa34cb909729c1ccaf1472ca54c5896f1a653d5d0b121434d8305549b94733c95116ac94b08b28e25667976176176438c90952bc7715331433c219bb0a659cc184a91e27ec984a8ce2742ec551920da629560670d31ec3792a2c41cc6994f5ac4685114209425d550cf114a38ab10a23ca58c527c214539552de2445d89715303f24c8b12b4cc4d44a9552de12a3f8bb33c19cd315e314bf1a51ae25ca3827e24ca993328e4ac955342564cc952fc2a99e17e5d85fb3e1162558307717e3284a98a2a651d130629ae51c4e89714e22c3d96b2be1554b0cf1ae1ed3b1471266484a85397e33c3793b13a44c8109d1a52de53cd69811632a65bcb09732664ac63dad29ed38a794760d4d14952c5d83385f976628c19672964b4be86f19214e3393b64c5345d91e2bc9f0bb17e1760ba5694711e32426ac22bc3c8589362e4584c52acc1)))))))
(br 164
(k 8 36 0x28e619331762bc55842ad21475a4990f661c5386193335c51c4955313a58c89b4224a12e5db262ea968b4ac22ea9b8d30952964cccb12555c30d430c357c6d82a44b84294259464892996d789b13a68444d932fe5b4ac9692c209925412aa39616bcc995946c5b4bb8a7266664b499a31a5dcb09992d2af846ccd32625cbf97b26659c46ccb31a564b9a8604a97e24c4489b236584a128654d810c996946c658af2a25ccb08b95f419a58d255542ead48c34dc5dca19552d264d5714711332d2d09b17e4b4bb33c2a6ba96934250cab95f2c6176a396112e5dcac8db5349d8335652a2634494668b92a219a694bf13e2ecb6a8e1864dd4b11b2d64e93b02c5752b29289d55c2a29a9472f44694d25a36d310bf4fcad85cd31304a7907)
(br 154
(br 109
(k 6 25 0x56464815aa5aee27c5dd3715e60c5c8c0a9a20c2b4cf18134c4c4c909930c5455309764c19e508c31929584b9962ee25ca8a6629a62a4a192194489555844e899a262aa33d2d)
(br 152
(br 141
(k 6 14 0xb48214b1226d28589760d52ed591570f2a68545572fc5452b0a950c4dcabad6095b066186bad613e65d771aa32c56957176a584fd7964c60cac943196196af9a5296664cd)
(k 8 30 0xb28e395f50c9d9370668568d52a56112a13c5e98d33a2c633c58a8619645861ad6a38b09432ecc9832d4704eaf2b5a9613f594b4ab214732c58c772765ecc687b3265fda50a38cd1ae2e44a9a531e58c9b95915ab48b1326634bd96560c09715ab0b6e2eca5aa215a0bf1522554716333c5d8d32be3061ec9f9932be34cb9aea30ca10b5aea52cd887b15e32c698b91520a44f9995f412ab1a6e0c315633d632be6e56d0bf1442846e495326b2851cbf1e4664b18b195f2a2a597a0c32ca2c4578cf0f657ca13341522f4de9a551c6696d2be2eac18a3b826e40a2b1b6258451ccf32427d59165159335430a89424dca18510656145d9b92fa564b29aa9294f15128695851cb69613322a43d8d51625649fa4a52c5d45cd4b26e4fc6b94f13a2bc930bb34ca89930545631a69298d0f62a24994f2965c4b2b4a4ecb48baa86ab89b9610ad14b12aa88b1afa2c5992f264c5e89d1925d54d))
(br 168
(br 141
(k 8 24 0x61849ab23545f97915344c628bd2ce1e42ae50850aee614bc8d505f942b385accf734498508bf5a422624ccf26434c418c3564284b39371e444c5e8c5162288899cd5f4850b392d1725698b26e51c4789f2d21d4618790bf31428e5dcb39ad2b5131776ccb88bd02e56754cbb92b1574dcb588f27e5e5590969132b4628cb2b26b97606788a24a24ac19370a3ad2285672ee19e8984d9722f5a50cf1443c90a10aacac604dc9533c56b4a1442fc7b27e60430c30ccf28e4dca11255646586793e10e5d8b497a1a42ec679aa12a4b46a89f39a564288872c4be9521763545685c91e5cc59cbf16757c30ccb1694ac17ab48bb1962e4d71671ed4b)
(br 146
(k 8 29 0x1130d621c254354b5986a38d717615a499570d74cc28879032d7717a5fcc335a1eccd8ab0f26ecab96b372142ba8d30d3186af95308f1862a6bf9471a632d134fc156618d72ae1443c8a158c30d5908995a59415a284358d309e25c448508ba0ec7b1021322b45728e5f84c8ad0da1423d8d31144cc65843ac64dc9f085142174a99722a65784287f12e2bc6588330c12a568508da03c5783b13222c54962042a26aa8ea12a163195673722e45881e8a930a2c4a13545ac2c43d84287b54cde9a108b5d41944f1af29c2a4589aa226c28d3332d29571534dcdc8e60ba90a2c4698731721d414ca91ae568a204389bb02328892b43a9b90a144c355552ec2569b95f2d621cc39772e654c4c97522632d5933c14752c4296b14e2b2bf96126e0bb0f6c2ace2b24b98733a30c19ecc9372ce76495284d497917aa685349f97f1562ec4f8af2ae332659b9284c5)
(k 6 19 0x19e15a4b88f09dac29698511367433d8307355ca785f85dc6b996999370969965888917a254a792b2a453c4799f2265d84ea7e1aaac865b0214e2c2b38d72b2a6859d4d52c27575)))
(br 184
(k 5 15 0x2765e49994f16550c09732d611433549d88f2d64dca7a261a33354731a604a5969)
(br 166
(k 6 25 0x1752962fc9f8792ce29c5c8b1132734929331aa554cc9695e4a38494589595845c8c998a52c4a9752142c28d9331aa4fca79572965d4bb17a2744b9a5)
(br 172
(k 8 23 0x95a6e11346c6a857b7224d532ce53ca584dc63ca19830d54acc989955c26e929a154c54d551576345548d9374b42b496aee6794f29606ba56a981e53723664c3248d8af2546b89594e678e4aea256a586b94b44c50d9b0bb25d6959411b4dcb38d730e4942ea92aeeb28c925a2d246cb094329635cbb925192a994f30c28655c50d1b17e30c8999e3344dd770f652ccb0cf1922d62f66a8cd0c914e5e5935943028d95510a3358d16511b5eccb18762ca59572c619211b61c334a712e1d442896aae2bd6517235c4aaa62d2a18c9b2e9f8494cf57c4b4ba961226324bc93f2869d811b2257f0d74dcb686a94e44c4fc6991b4b4bcaca25c595252be4ecbd)
(br 103
(k 8 25 0x1471772c622622692aa627e9695f0d31065b46aaae29ca189693ac393b0274b38a633458d532be19653b0e226bb93b4cc95813d132a630c649691261432752d256494359810851626a85689f2566648d89b126204968c92fc2fc8b15e10a3c844ca395a5d82563383baae5097926615c0a8292fa5543c84c864a4a5f83b93629c499691aa1aa9682c95266856865a86354972ac4fca997b2ae28eb18a999a5b4664d51922743c96925a4ec55d2b1fc0e2c08bb1322244088b1526642caaaa5a2beb485499224a958aaa7655cd7)
(k 7 21 0x11212e2fe96a6617e25c0cebb91b4cc53a8e55cb294f2761aa6644d89713b2b4698c9051d8f2e615adc9795d42ecc90cd2a46a8b9aaa5ac0cb57cc32c64cd8149435c9d18112eb4858d4f2a62a65acb394e65c6b89d4b4594b195f276ab854d1350c1565ac5797e26c6595f0e20b59565f8711962c4578b58be668d30cb2ce24c42850aea618898fe2eeb48a398a0c52fc9f0871ec54cd70b12751b4fc5fd2b))))))))
(br 170
(k 6 20 0xcb27e30412ea897e0bf27ec49aa968305611e451d371511aa2f4c194726e56c998555c4ba89999a5e42d6adab22144a84b9b652c83981)
(br 109
(k 3 4 0xa893118a1923154d)
(br 98
(k 4 12 0x25a304659830c22146689529656c6b907)
(br 150
(k 8 23 0x16504b89d17e3a83a8c62ca2a89f26e6585fae22b62b42a49d23c2fcbd0bf1e4d285accf1120e20bf2c49713f51c548bea2613e9b8beb1e2ee61a622eec48588f219e2ae29c4f97e44c33cd30cb2a461ac20a712eb09026a85483795a18cc288f06332c5089b15e2fcba86a9025c4cd01fcc395731ab78451562a6b28b799630c2193f2b66a86f0b1996388ba95b51c58cd704f9aa9b8ad97a26d590bf06112e2343c8b10bf27c618bd1566a8ad13a614c1)
(k 8 24 0xd52fc24d472c220c29cab0a71fc3785394323c2389f8a928633847aee0e613c47864a7e658dc96536e68c4d8c955c32c3889d0de5bc3247b22c214196428950ea9f92e296214324ae9162e4c78c31522545e96b35c5ac5bd5734c6ac9f99e0ad17a4283fb22274534698d72c4574568ea0bf57495132191604c11852a45956f061aca24cb799a2b22fc6985459113253cd6a9a2bac18c8b9230cdb8584a75bc5486199a5dc2a2ae8ba2b2408a6b1e634d502fcbc971574c08c1254c94ac57435c3548b17226c698cf14e2557536a63c31a6631e1426a832c5fcd389718c2146a8d322cc98a944c35c568af32658c698cf35aab8ba8de41cd094d13e988ba94b325a515330629635c69a2632d37))))))))))
(br 141
(br 139
(br 152
(br 102
(k 7 27 0xae4c8b11260792cc3d8a115213c578568b215a3388b1921164c8a286a15a2285d88f13a1e4458991923a99e1661dc950ad3545e85098628a2b49a8c8849a8a5985992a2fec28d54ac1dc4590a2ea49430d651aa5141e4398ae1ac4288b41c2b48708528c24c228bd10e4bc3d8b304a9aa0ae3d8930924bcad09317c2b4750875242b492992125324429865f810e5f95a30ccb)
(br 93
(k 8 25 0x8d0c616224a32c5c93d2fd232ca0991fc6a84699e60cbb8de19e458830d528c2a65f84c9aa2144b04686f3062844594310a6785723c162399250961c4bb8750f228c9b926172264588a11962cc9f1861265ac478791232345190e0b12b42c46a97e20c518930ea21c1dc9f1861e5350932f41d4234bf13d5142f5533424946189f0ad4d44d52f2bc1125e8cb1426484fca897e63cbb9232de5d4a7883171524508b30e24d464d4326e56c2fca30bf58c6485697abe8468ad1460ea5f93d0b14d42585fa5e15aa98c30bd21c4bc92897a6a30c588cf2bc2845d45c91a5f42b56926a6344390a0cf2c43c8a30652fc1fd2530e4bc1bd690656345e84693e13e2fcbc8872145a5355955902593217e578cb26a27a54c57846a5e2fcad0650de34cbe85517e4f49a88315c264c309196222c4c8bf17210c3c90a15324634cad1861e52513528cd7)
(br 84
(k 8 24 0x1ac4f83d8fe0d643869b92146d284d08f2bc2156f09f0fe2fcc30b12ccad86192620e318568ba8c92a64bc325a31a64a9832ca1ac254bf145234428929722bc6184dcad27c6545697517e5f49a96113e9e84a96267841c4f9922bc4793d0ee2c4618bf32c3245788f20c10e6187315a2bc30c9f19b28c27d6b1a620c2b46799626a589230831963785685192a21c3588311e1923484a93215a3686790a22432897972246588c617a0c3264649491629a925134d70bf95a4f45190713d4acd5)
(k 8 26 0x1626b84a8930d50932559707f3244597e17e74c9f0d31342544995e15a274ac93d25e2cc5789f15c34c24cbf1e417e498d61ae6585e8c318f4f465ab609526a5f8cf11e30c2fd2312b15a2348b05f9532b57d0bf13215d5917512c3381ec7f1d45e85ec95b4a4984790617a23c3193f05e3042fc932d66ac24c3f98633c9f1230bf0cb0ee4fb2665c6781e93f35cdb9a17242b4618658c333c30ca31822e45eab6428ad97734229eb88ad2c648c318b9a5e11e35c56a6e5b4b08b98f257c33d570d75445459708f32c5fccd8a3162684b9a7e0b133c6988b1960de979530b124c2cc2cccf15e2e4428cb2c22a2bdab22c224c5092d0ca618699462d62b460ca35f56515316536a12ace975544af8b5a7e634ab92334a3242b64dcc6962d08ad9535f52504aab227eba8b315967cc892530655d9505e5b90f219e34d752ca55cb492b0b1564952a29e8ba89eb06c283789e8c3256598cb3556f))))
(br 164
(br 107
(k 8 24 0xc12ea4fc5c8a92c254ca389d34228a25e14b2a16b52d652de2156914717a48c5109f0a24bcc5028a7e92817a548855a4a58acab632c5c8c534248d3504d2d61d43188b0fa2542bd3f1522fc6795317a3044fd2520e28e919922c6588a286086f5acb484d19e1529a9230c62fd2d0b117e2a4519762a216156cbc8b3a5e54c5854f514a38b098a17334a97ade2e25154b13f1725148514f25e52d3712325a5882fc6f27e1dcb985f96252c950b6a5e56d6516b41c8d)
(br 95
(k 8 22 0x9798214510ebf9872b258c9f0894d427cb320e3422c49682f10e2cc279ab48c5ad4712550c354678c12466945e8cd18a41d3d09f2469f8b1859b1a4d430ca33021643789f17a41c65961051b465848d0953044fc97a962966299216927c58d9312f4fc838cd59428c48c5191a03795e488a3132608a28931664f86091e25e6687d14532c4fc851230fa678b91231824fc57a4a25a58cb10cf27eb286792d5b44bd352d206f3045189127a0bc668c509148c25a4f9624fc58cb314326427c398d312c4fc87354bb)
(br 103
(k 7 16 0x22c3387f15e1cc4488f05487327ea38af13a598c10b12e42ca4f4b0962514928892ec2844e88d2b2174514b94bc2844a8b91ac5bc4f8a10ce29e5dac6186254e792f1474d4428991625cc3d8af3340a94bccb0b34d4a786117613c4bccd32a12a838a9a4a304c9)
(k 8 25 0x9186293f2466346487f30c498a309ea46658478669765982ecc5304b489f87b166166b18cd2ca4e84e9a60204652da5944191e24c2d89d2cc3d86f0d62c4468a31a65e891844ac64a86097219619664ae618a3045b4698bb162598409961763042257112c58c3908d2d69f82257118a4fc3592613228c5f44697618a658628da17ad284e982654c90931a627e64a4a1690fe24cad9669a89a8608af32ca193f17a21492ae61ec9f0c1923604246c0992594b796318323c5c85c89f134b593f24a83824c28c6991212f314658b35844bdbb14f4dc2ec6b08525453cb10b0a5a2852507315b14d730871ec4fd0727c4d4ad82998a2a4b785d9121bc41ccb07320eb984faf21949109f2b6494a29432464d46997932466afe27a26e2c4a79872be1fcd095b3866194331a166969611694d4628cb27e48d47))))
(br 176
(br 146
(k 7 21 0x609ae2fca396f2ca54c5886d1630b32f4c094552c5957d05997e5082c4ad34c28e598d72b69a8c88a32965dd3f03c97a08f2b4ac8791222646514242832847a5a2bc519861762fca394532c2fca585dcbb4fc2ec50b0217695828ca997e24c5e9231824283c9ae27e336c0afa296b785f8ada963052d3142eea89532b251c27d4533c18620e5f8cb52c6788528e5dc7d)
(br 154
(k 7 20 0x918c9116bb833ca94f42c47b25e28c2a4b30d720c15abf9a619eb18c9ab22f4274478af16632cc995930c6dd6d0cf0c94fcab89594258cb69592861ae9e895966c08bf19331421c568d71a625e429670cb48c3c8a30a12c427c2908611e4bccf0cb1342b4830cb2fcbb)
(k 8 29 0x5dcd09b717e17cc199d2ca5acad97d0c92ce214c79652faac9a9145322b895f0978d35155706e4c3515471592caa98bca960bf27ea2a8653cb1861d651265a4b195f30655ca395b5fc51d851835b45e4a593d166634b48b10da2da5e8890fa166628468bd21417cc115a5642ec9e85e97e1826b8d299e615912de9583152b15a32cb798f2ca5b4a397f2be53c478851ae27c589061910bf5b4419632ee57cad8cb286a297d17d4fc57c8716252d510b58468ad2eead94f0a9274b3841ae22b29794b514be835cc10a127c2ccc30a334c4bccf17e296658a28329069eaca27ab7818c5dab632c17657a462465185d9662fcc514b2a25dc305656152d)))
(br 168
(br 146
(br 80
(k 7 22 0xce84318a5f96f0f61229f86f2ee32c58cbb1a62465bcaf06690a15ebb8bb8a61f42c87533c15aac96220e28a5693e29621458cc55941860916046d4dc565452465cca18b1bb2326b684faee28e9f92a15a2ae6792327e66ca38c54d433c58d812da594569aa0b1a968389f2de21433cd30932ec2b5231aa28ab685d98a4fc7f10736e2ed5b)
(k 8 24 0x26a26a35d232965644f95328e246615452da15e35d770c50cd32e6b4b58af132a29a912a355070af1642b55b0d75945c8891472960fe5996f2ee4dc12aa294b196614438b117a4dcd719a56c3125993513e56cbb0bf17635d6509f224254d31e46441e537304312918c150c59463c1fd6d19a254d6973644af97715e0f2d983ca462d6a289115a4d53f01aa6a51ca195328a1d43e9651a5354594cd2da116ac89f33c18a5645e867aee26e6085f99a19ea2b222ec57899172225a10d317e614659732da20445852c5895a15ebb9662e4ce8b797a1666a8c50b114659c5485917221c5f8c527c684b597335a59c58d4b304614a28871462a4c496d2ce564d70cd2b2ad82a54748d2d))
(br 150
(k 7 20 0xa28508891664c887146244418d317227c6b82cc594cf0993345489f4dc3d828c6f2e45bc6799619e918479062eea795a2ce132a2b1215a48c2293d2965a45987d2fc33c9e8cb26e15e4195b16252c3691a1b14d45f82ecad5149187d2f45145f8b130453c659590ce1dc508631321fc43832cbb48c1ec6093e0a32ecb309930c5f85699a62833d6d0be1629b88329e31a9e84faee13e5bca38832b6a582cc9f1764384395b314d5)
(br 154
(k 8 22 0x35c18644ac615e27cbb172144d786b92b5fc27d5f09f32c2bc588578ca1fc5c8511aa215230d734c52d3f17313d2542ecb111267ca38b9256678b38a35146942e42886516652d6316232cbe97e32e6d4ce844acedc80f4ad15b58ccd09d0832146a89118a2244f8b927ec084f8b10ba2f26a8990bb5dc4ac5dad225651c410cd58c274850599aa20cb90cd164628f212a3265d432c3195a2ed6918a60466979162ac85dc4e8ba4ac2fcad02498a2fc9f2c627e4a85f90a2ea2b65699d17e33a9e99e0bb13cad8b30ea58c3354715b2b44189f29621c6293216327c4387f17e6a8228eca564fc418bb604a1)
(k 8 21 0x1ae6cc548bb18915241cb986ba9e5bc5f8cf302918c4b0a2e22ee679aa123315592560a317ea39b32f24f433c6ed9356417ccd02d0de5985a4b92ec66d711712ee0c52ec6b8bfb024acb18bb99aac8429712d2a382ed2b0cb41d6510708511251b420d32842a4cf1822cc5d8862ca1868393f12a4f4594dc17e679832b2b5850d7731a302a999d0fe31aad96b0d765c4f49ba9e28653cbf19155caf8ac9694fc5a49f8a168453d470bb58d2351413e6a88d2565885c4c2a6e3554b))))
(br 146
(k 7 21 0x6b8578838bb4ac30d8312b33caf8d5942a29b117f6642fd651c52c42da95ade3322fc6b8c515ad48baafa15b52d2d09f2da684ada6a2f2515570ba8ceac6a296d2f6214dc8a11ae6c4cf8b12de5ccd497d2caa9833d652fe48d430518cd21427d4b0f24acdf8d717f33e5ecaf97d312838a1aca6c435c56d8519ecc847ade26e58866a5a10e2c42187f48c48c2c4bb1bd47)
(br 150
(k 7 22 0x314b19873265bcba8628ca5ac5958f56c9b8ada8a176b4835c9195a5cc619a94d40bc6296d0f62845c8a31625982c4b334c48cb28fa0bb2cc2f8752ce5b49b87d35a23c469962ca32cb693d296314bf04791211a35c549a93222c4ad1464dc2ec23cad8792bcb316b2e42bc4988714669857a462ca5f97a2da29ead8cb2fe244a399a16528a508589ae2fcb18b90f61724dc659c12b4382568b925627cb31374d4cf)
(br 154
(k 7 22 0x3142549e8a5a56314a10cf2b44293f0a11762a42ed4b27c2e4568a22f4284d30bb18a32c428ad1941cc2ca5099e60cbf0a148c26e5993f30615e5d8bc99e09f56d8d15b3342ccad98727e978c6a7a1664183fa462f4c918d3026b80bc438bf146176658b330627c11e4f95259c9196b067976318832b42a46593f0c635c4292a3263d8658d312a4ac5fa96095594c33025b569)
(k 8 26 0x710b35a4b893f2b651ce298d2464a8e0a6e614de827e5d92f6345f93728e628c09620c305789e678d74dc3f98731a2f25c4d09851325fcb2987312a98ce8b2a6eb189b96b60c3069e8cf13232c5f98730a5c4bf8ad2a6b48b5a462caab8548850cf23c598bf196a38578d733a3165e833d912b46282e49e8872e2a996b18a58cc3b6620c5f8a99962c65fcd9a465d8bc8bf2d22a6b289598635c5e58d0f632cc1a962c6334918c4b0261d7b0c69812fe919572ca4bd3f2be1871969e89e99e4fca5a862f251caf8b2afe5c49f98d15aba883ace11a38a57d3756d45))))))))
(br 145
(br 107
(br 93
(k 8 25 0x564ad266544b39490cb4f45f8219361e4418319821b42bc810ad1f4558228ba91a2fc368c108d2a4234608b95244190a1790ea514a493f2a620442a5e20c5f8654d42145e98617a928ba8ad28c0fc4d8c10fe15a488830f210e5f84398617c30ca315e628928568a91ac3e8bf0fe624418a30f23141b4850832049908d1530c52342687f12219c9b08d2bc3c8830de15a558a308530c1b43e8c52645703ca9a2bc5f94925a26c9e93517a10c2147d0be304136568cf15e9280e65692d15e0f4a787910a3693228cb1)
(br 84
(k 8 24 0x5141364c82195620c2accb0cb6049507512412a338cb274234a300fe9f91a3aac22a211a32c51a9220c4d8b12b25a44a8990fa4282e48d2c2c2825575075324a88691515f4d88b12c29a8bf857a7e1566584a97e1bcad8831942652d1592fa192a4a4a0bab124a861a6a2749994725e324bf89f9962e49292d65c21419d252f40de2a6679364b45f88d1465683fa6212d5ac5793f35a2c4136c4a7a6542157d131614c0826ea293116251c8d25aac9b117d49417e4693524a4b4a318925e6484d8a310a2ac618912b2b48bd1342b44d89508d32416ccf17220c63)
(k 8 21 0x6784d2ee5fcb39972a22fc5c8370f60b11795ac9897e1f44bd590cd9590fab5ad20fe288588b62d6494568ce0b12aca289b18a1b8979724286295b04c97e53c2e439b26184cd87d1821fc950da32c790cb18c264558b104a89e55cbf28c1e48395e07311a30a5c85c946274851af2bc2ad592040952acbf13a4bc5885593616d3f0670e61ecac88330621c9793d28e2bc6195b2f424a838abaa61ec545350af4f419d771854dc2fcbd04aace0f62f8ad0929783f87b15728c83ab22f22f226cbf13a56c1dca315925417ea689b91a27e5e89518526eab83d8de1fc55d7d34a194695350bf41c5dd4f54485024a9217c5c8b10ca4d4514ad13d56c4cd2518581)))
(br 103
(br 100
(k 7 18 0x12a28a4d88d0ce5485249b28e3984a8b22d69884d9472d2b783049b2ec0ce2b5452b60eaa48a48ae4f4a688720e54d611812de51c5db1a0bf15aa297f2de56c2c98d29a1b48387d6140864a8ad2741d48393d08720e4a9ad0ba4dc2b2a295a1a45153130a66858d5315a4c4aca4a25e4dc25eab95a58d35)
(br 164
(k 7 25 0x5d85d9424dc5c94f1121764d85dac6136ca8215472fc6089ba7a13627858c28e99a9e56c9892f2ec06dad3061629b93d12f0d43322ccbb61c5e4af96927a4dc4f0ab18c5fd6b32609e26c23b02284359aa25a56c9e98308551c285371371426a84d8930ea328af1522cccd0672544e907)
(br 93
(k 7 17 0xcc98314551cb79350a8aea604a398529a5149ea6e2c6928b197e2a26a84b54725e0ca5992518321c9a82b92f26456d4f1a366426e3293d25e53cd515eac85789b29e0ca43a7e13f4dc3385f90e27e618ac9aa126a999a1352c65e5753124bc3554d25a19a9293f28e25ea2898aa62fe53c928cb5845149b896a4a54c9894326aacaae13114729e2a4ccab26a898aa625eb088728a30d69)
(k 8 25 0x65c9f8339594943c9a529a4f40e6142b18a925a5349a966214468ab16308d55c55c4f0956dcd488717250c9b03324c5657f06857b0a92cd6309e4bc49a6e0cacd8354b30c624ca18ce166a78af15127a9f84bd5951cad15705699a2fed293d29e54cc79572fa5bd47147614968c0a4a19a4f56313f4d5611632a215a53c9f8d551c3553112d152bf9931866656914506696f4bc499ad0a892a585530cd5142ac8d13764c4c4c115e56866b32b88a7821466a62286588bf15619a9786d2c24b4a78ab9514fc54c9692f2a418d472b44b48b0d566459))))
(br 131
(k 8 25 0x3348705697f2e262c525454ccb79592d612a134a28372d65253d0669223a8a6a862ae9897e0b321c830871dc2de2ccb58772fe56c9115e4dc9284312651498986091131084bf2b61343babe19a2f8b7843922a782ae9893d1960dc2f8b9292134bf97e3f86053329a4f42a6c69690ea50d6f13d29a5bcb0931134c285f2ee286af8c099653c3329295e2de4dcc532458cc797d2ea56c599712d2534af9372864f4bba8e16316f4c49e97e22c3785fa8a19aa89933020af564b885712526c4389d0bf2cc5192253c3b87f0c9184534851063c863)
(k 8 25 0x26654cbd96b2a25642a4584cd172534ed9b731e57ca9a8e0c3312b0a4a1ab2ae62d6165c534a4ae669c63d431594f4634bf94759c354bf9853565142ed4d32e54d4f14729e2ae585532ce354ad0a8a7ab78658c519a2a44a96f0ce16929ea48cb15728e6446297f2de4f46597126a5d843a5a0d52ec668952fe4d4b784aae25d496ab22c232c5e55751409b21c9917a5bc398aba9e28c609925f8ac84c9769b855cbf1aa5bc9e87117256ccb98726e5dc60891192132558379965985d89f81bcbb21c648bd0cb06b0a2438b92fdb90b92aca685f8ce2eecf89b0bb4dcb595a18c26aac8d1859d81325491ec28e5d55935a35459cc926a514cb98130e56c5bd372ee2ecc34bc15332c2ed3712a2e25f8852de1ec2bcc31aa18d2f2d698963))))
(br 131
(k 1 0 0x0)
(br 151
(br 107
(br 152
(k 8 19 0x6343c8c68ac96f5d49e9a1174a294d0c9a8a6548d0bdadeb28898c32e652c66c730530e654cb109f34c178568c60b4adec894b1766655919b51431a514953422ec6c45d959594a5b7228a644ac89211a5d45d57322c4b0ad8bb30c278618ee27c4aca6ae61941d46319334c5344296d2b26e4b291a1122144911322c595a128a378b98cfacad28a69b51462bca795727e32e2a49ba8a1523a8b285e3425946794d2a65a44fade0872b4a28d332c5bc3aa9628a1b44d89f34a4f4a689264858810e6795a2acc91862fc5c84d88b1441d44597619e19e32c558890f62bcc91722c46185c8ce6e45193a15a13a3285d916124850a90892ecdb93d2f535)
(br 164
(k 8 27 0x5958f16109f089226b39650ea9a94b03d64cb78b0b1a17b1ccb78de29a458b797556c214cf15b6445853f08117a6084cae2b485bca594f30238ec99615a4249672dab58215a5165724c58cfa9e2d2b7a8e14d3155915928a13a56d350bd3143ea5a09b28c4a84fd812ac368a997e0be22d350610e6a284c89f33c274750fa13a2264fc489325489f9453061a64d4a296909a1c43a839aa64494d28e4cc5497a04ab36a2982648d789996710a5b4d79a1136c0965332266a283d93322c5bd830b12ec594a6b262eab88752962e2ad84fdb72e2b589f89faca64cb6afe1121eca28751bc5844294b17617e458952b65bc2fc5198a1f41bcc91866085b57526ea383155b28e9684296b2f65bcba957165564cc84a992176a393725a0e63247533c8d)
(k 8 21 0x2bc26c4499228a618bc9822c4514bb05f2d23a94b1670ea5f851464b362a4ad0fa5bc1ccb29752e26542a9b317654c3694d0fa63d3d17a28a68c1321e48131e26c515475346096b2fe2665f861912628b49454b453c4594d56c4b51306c46760417c2b4cb14630ca912d12d19469976336a68398f62fc5a43d97a17f0ce54ce496d5a49695b3153509b36a54c6041b427ecaa7ab78a92544fd6503593f186d596111654ca6a8a2dea5822c519933143e8bd11a59cbb0b0b123a82eca5a7e0d4329530a214d51c8931a5bc8514d5d4322c697f0ea53c9b973296214ba97156c5bd6d05a4891ac3d83d9a63021125da7a18a6195314b56d3509a94522456c6a4bb59456d6f08917c4694719352d2d14727a56cb78b11722a62bc388c329e5b4ba92a4dc2e64aa9a2e6d48a995a27a2489ba5a2a63a8b2a261924b53533d59)))
(br 103
(br 152
(k 7 18 0x2de1a52b634cb8a6aab86ab2223444c5bc5cd8d55cc19b31794d45e54534a15a5355b1745642e94f6844d44709a8ad2ec428a921c226b898318634d3706595a10e549532b6254b792b5fc36e5489a976152b58950775bc4693e04395269843a2622c34d5725630c4b04a9661a31755bc951522eca48cb2b6ab92b0af60c2382f9a627c1a655c5d9669b89f8952a66346696f44cc9)
(br 164
(k 8 24 0x5143a85485492a534d38350951c453cab1572ec5784a88d1164d8468a13266340e6c499a5349a96f2642bccb3243344718259411e2accd8af29e648c11969b89b8b12c26349f0730b14dc3a93a11a4284d4ab9592ec9b8a13543221645089511a214649611873348708531a254b599353cc196f2b6bf827d3715955c3393512a274771712d223c608b9152714c4832aca334ac830c8519a22c0a4a91765085d8b34dc2844a8b316d5bc9f0a12d24e8b49656545a4ba99513a624ac8a208b5d43a91a11313cc1b2216d2d65a4b88470ce55cd196f2b26a89d4b434a8998b0cd2d25085a56d2ed3508f2b66bca69332d2274c18cc97b53c6095732547)
(k 8 27 0x2da3342749e84d0cd26c4d4cb14719266ca788d44ca905d95b1964aca92aec083384695a428a382da9f9af4ccc189598634c59a8a5a46493d0cd0752b5132fc19a4cc568ab99634caf97351451d4f2b644cc087628e26a66957196234ad97332266ca7b621f4b783e8a391a604b7a9a1535fc0ea5d9025bd2d1450ad2640ad604b098751422cbb5e4368a290a26ed09a910e6645eca2b1a28a4f4c6b2a5b42357509ba7a2142b4bb2a655cb096d3421d5350a13342ae4dcb69aab78cd9572ea2e4b69354b44f455d372a6334b79932f621cb698722653c9697359438ab2937137514b892b2debf89b98113d1a64ac5e59313232c21d735142ccc98d35d41c55329e2ae1a6bb89bafe342c697329e64d6513d44c55d6f3245dca6ab617625430ccd38a1325684cb1625a4dcb79575d468c5956f18622c4b4cd2cc1532ed2d3544dc8506544c30d4d51d59)))
(br 97
(k 7 26 0x19619c1671fc548cd32410e9f94d16f184488b0a960b2668731464b5471474ac224328bd29a2444f9811674ac6687b1dc18428c3b8fe2844f8cd0dc0ea3f8548cd2563224ad6f34a57c968ce5c41b4b78a95a421cbd13e17827ca39122385fc7f15233442b2611226a89b2e5f93707f28e28e488cd2c227cc99972cc5255b18215e9882849f5dc23cbb)
(br 95
(br 163
(k 7 24 0x11a0c52ae594ba9455343048d3062f4549795b45fd3516d2544fc5493532c5c8c1a7a172a9863442a7e6851314d5c49682da60a66224bd9a32a616d3545e8951565996b07710a2cd1316d1c5336b7a7e336226234baade5ec969655645d44f96d2d254a9214654c9a92d52c336324a4ac2136c39592a621ccd)
(k 8 22 0x15e5344884f99218766cb589991332444d310a627e698699132a6262399835fc870671a65fc51855a663781fc30e9f9764384c889534378449465bda706049f8cd1874cd4934e648a6969564699132623d85d85e9aa52c508a919a4c4478648fe5984d54d0c9a9ab3961262262a58cd2deb88b48448bb2d61cd672264c47705bd5919c096a265d8c961c359830a62269985ca9a37a5983f959254872b42a613544cb88c531653d612d65b4a584aa8a13f44cb696b244c992d05c90ea68811312cd8765c1dd2b0958ad584c11310812b25d83dade0572bd9b0bb65c535830a7a624b4a286f5ac52498a7a1760e63b98206f4ac2ed8f0f666d3f05daca524c194d4d41164385d96615651846a6227e1b817ade2263783509506f1665d898ade1469598315c514c10951a46599229e5cca98af1662de898a789ea2632c629921a69a95a33229a29aba95f2f2594c92e231e6092d4cd57))
(k 7 23 0x5342b42b47b182ab88f08e1dc2f95b2fe2e434d370b29762e45090e2de15a9b93a1326f4c499a0de4a8c505d90e1dc4f94b1463369b8b98d61fc99899b0609cb383b95730460d5b0d34fc55c4dc874c44fc2ecb33422b29897f06a56c60aa608729a3685704e0d44f8960ee2f9961a695823cbb26a1ec5188726e324ab)))))
(br 107
(k 8 25 0x2745688528a4c42894d17e186ac8b12a2302152b0afa10a2a451b361ece298d18f1772a454d832b21cc21c5447b0ea5f4428ac8be90a5885888a67aae0bf12a5dccf99e152618512d22625a5131465acacafe19e968224abaa61bc2f8af34a2fa11eab99e26c518450ab30c1532ad3f19ebf8559022a433d2d0448af2acbd2ec2a45689510a2c433cbf27c0ca5d97331e524544899632e654c4f9a70de63ca49566dc969a515e4cca698359c5a45a4d4ad617630ccf0a96dc525a516229a4c57d1a556c44c2745e86730c28959336a88618ac99e96a6e0c54fc5e9772ce2b22b95317656ca485125a55d4b0ad13a66cb88bd08999e4fc5c8bb15319e30cb693f2fd6903d53424a524ab93f2fcb68d296d1462f44f87634a2f9770bf3157d044ad22fc5898b29aa584e8b095b3145e93d6142d21655a54b544510cf18a9685e8ad32547)
(br 103
(br 155
(k 8 25 0x1aa2540f2a893d2f2604a19ad18158c60cb593d5942eca15642ec8508a16315c5453f2da5acbc94344c254bb8a91641726a89e952958baa8e27a5e4c182b57f126a894328e4accd19310e2a444ccd0631147512b12a2bc3f93f2fa194a38aca261643a9862fa159214a10f25c4a18db9872ea5b45789f25655ca38a94b4544cd2c427c668650ea26c5c83988a284589471864ac9d09513e334c90b899a0c6b18569665642c4752d21e44f85492a2f2544bfb0a1522eca1a2619a64a623020ea3988519a55c5785c97d0e22c43a8af13227c478cb156284bb14732549)
(br 187
(k 7 26 0x898b11610a151ca998d2c656ca29513344f86693a1763c8899995cc5d4cc93f7242b5930450cd30cc18b913e2c4a2b4a28a28a545475e4352a88c96042b57109f2a264c2a6899572b5690ad2feac85e4beb5265cb68791315ccb49473021ccb19712544fc989632e26a92b1252865a4b69312c2af92d)
(k 8 32 0x15728e6942b45f54703995ab48751922bcafaa6184989492b228e5b49895128a6045d9632b26b4bf92d2be17251d572a410e5d95127a2b8585471322ccaf9590bb21cd288b0f24b45496264c19935e544d2ac257ca2a8e4c43d8a99a928e58c51cb12a2ab971033942325490588ad61d5925a6682cc0ce50976669864ac2b42fc61a8e4f89f89ea926fcd697f2621e4ac8c39690ca15c9888a28e2a4c916b1eca68b12e230c5449f3262b2c092b254054ad254496976254af95737a5aca6889b16116d78658bb1dc92854a862926695b1694f49f87930aa383cab260455c2dad098b28655cad87927e2a4c2a8ebf8c3a6219a5f4af92d2c61cc8995a2a2b88c3b2e4acd5)))
(k 6 15 0xcd0bb5ac5b5530a11dc2da2c22c94253432cc91664f4a5a8e19221cad0b0a26be857cab8b2988658a2a62a189ead217b59559)))))))
(br 150
(br 107
(br 101
(br 98
(k 7 22 0x1561e44e88b13e45d6131251c13255a9215a3f8978e61132b56f045ac2538b90932165245c8a32ec5ac4ec9315151c9198226a5789789f26e524519472ba64cb790b27a59569035a7622c3286f0fe2ec2786327a4dc858af22e11612c3da5e44c3c9234a415e21c5188b26a1e4971132b645c9d87f52c22c990872ec52c2b4578ca2acae87f0ab2649ba7e2465cab20af4fc378732de4cc5acac8a318622d2f16f51c48d1726a11a5d85d87321c77)
(br 86
(k 8 23 0x978d309d1164bd3f2c64cc4fd7d15922e2bc378cf0c63d8bead22b29b852c9d9374bc999850d324c27e97ad225e85837a2e09624c2751709333c2bd852d21cc7b1d46081b53f48c14b2d63a9375d57112f099a7e9d9952e25a4b78459872ce2a4c9953246ac90b16b4dd551175442c4bb87f2c64ec488a913e28c2a93351c5f4a992f312564ca93d2a214b5649b98518254433d0b2b65c4b48a35945654755c52c4bcb495b31aa995113745c5196314b2aa59c3787f26e65cc6a2622e9185456729644d3328e19e25ca58af28e94a6a2a634c9996312656c9d9930b4a7e918a9a2e52ca38a394622ea88b5a6e25e21c278a3246ab85ad613054513f19e2bc5589f27a2c4438bb15748ca390b296988296ada5e4c444c9dade262ab83da2e13257897b12126608988d314658c998935844bd2307f10e24c8989f33c5f48b8a3116554b289f1264dca393b4fd25)
(k 8 31 0x4e856423561194278411064c45449713f2aca91461864f82509d114458ab92f2e40f65c88713e23c2e89112e264b08979862465185c8823a83c89d1763b81dc459322b25497d2bc12438833c2bc9d0b634c3dac22eca5867c711b42785926e51c595512e2152948ca174268b913b15e28ca48d309e48c4107b0ea2645187918c0e63b88a2ae988585654f42747d13e588458244b10ba274653042a416b19e34c974bc1fcb110eb08a713e22c268a31729a925)))
(br 146
(br 54
(k 7 20 0x28e0bb5dc4fd1345c45d5915948c176ac9134bc4fc5bc8592e51c55d231822a45ca762a648c8589f0de17467867ab25785953b17244ca89a61616a4cc88b29627c85893226114b29474cc58c25d594dc34c45cbb058a7e2a251c37a2e10ca58732fc51d330bb4dc51ca88aa2b235e52d5344c27c8b98217e51c4511748c162acaae9884c4b597725630499a8e4fc91b2a56949)
(br 84
(k 7 22 0x6788597e56891a2610e2883a93e30c58827cad19e21d3f0ad2c24dc618d329656c999ad27e5945ca5e1592ca978512764dca3b121343162653b26e51c998831f42b4ab8c325656c9b8cf22628ec48b135aa884c45787f1a656a2e1262f83e93f0d4a48a3)
(k 8 28 0x19e0fa608ab1361ecab8972664bc5782584b8d31fc5f87d19e4f83a8608e22ec5652f2a21448b2b45f4a38c50fa2bc3d843a7e2aea888348ca484b88f2921fc458a715e2ac618919261744f9221e408b92f10e458672fc3986f1225685f24604321627cad0e2174438792921cc998ee28c4189b04b94713e62956126578a71472a25244187330a24c9589b2fa45c989761266783d9622466183c96130410c7d2641591d4ad1626242b4a311e4bc9185d2925c84fc4996b17613e4b86f58416352c89ac2608adace4cc59463d3b2564cc5f93f32a21d5726e182a3825a9217d22e56a462923052f02c497276ad8e4a4634c4887956402c92e27cad1d4558a70ee5844d83a8d215a3883598222e2b4858a89825889b9172ec2b5234c4bd)))
(br 152
(k 4 8 0x14b15731e5f4ca91329648c65)
(br 151
(br 148
(k 7 19 0x27e2a6628c32260de2b4d313f0ad34c314bb5ac1a656ad21a60ca5d9493420e4a989f15e4fc4591330412ccf16b15452c59cc127ea382c4c14cc0e452c6f09631e5dc18c3907b1cc25d1328e569331d41592f44e95a4cc5d02e8ea29c6993b32622cb28551821eca3)
(br 164
(k 7 20 0x2d66085f84c9161563d8a715e62860b2a15629c9d1331742a88f0bf13a314750378ea5c8b10771f41d42ac58a4652c2e94628e17662a6a0ba08d5149908d23c369352a423452c234618bf1d448c552642655b1d95a4609355543042ec6985529632a8594527a5bd7514f6248992318a4ccbd)
(k 8 27 0x2b62a62b41bc458bd986df8898be5dc23c5691334a62caa94f2ce1454fd772aeb2a6a2a6b498d1574f4858264c50c556caa89d16226c538d30be2d25ea660eaae89a8f62b6b794b06d16f2645697313b52c5bd135ac4fcad95d2de2a656ca295a234a793b1166789a89d18a5185d85d9371162a45887312213f1121b49b97612e3d8ca898af0bb52c1ec56c7534c6ec25cd351409eba8a793f2de21c9e8a28e62e621c388ca568439375b4a397a0ad08912e3a97615a5e85ea8a0965c8a295b1745bccf08b0a725cad9672de33c9ba8ea98568c594b2b6e4a6a0922c44890b17227cd089930c2bc468771162fca3015aa992e3265195d4fc5e86d2e65dc898438ce2b63984b9472962e55714b4dc52d0b1170ee1b48586f14e2f4398c30be2e4bb0a32bcc556431452c9fad61dc459822ae4f4c789d216694db9a126a17a56c17d454cc2659f1a13045157115327a56cac8b936e5c489af664d23)))
(k 6 26 0x45a7612653cbf8bd2fa1146193319e12cb685ac4f98a28d3b16b2c41bd5515555c346aaa4618a5f89fa26b081956114630c4fad218a85828d2322642d490bf11627c52c655141145d1514dc2c547)))))
(br 103
(br 106
(br 105
(k 8 39 0x30c55cac976548a70e622c498970b926c2a53b157172524b891714e5f8569420a12fc9f0a893e4dc858b91366082cc50a2e29c4995913e5549b94326621cb1a7a1661161524d8ea25c1165d91e2fc608aa93e29c4d42595a1a430ca109f23455c2b443ab2284608a71752f0459762344993722e25c6193d18d2fc538469061764f8c11429489a84193145d2b0097a6e5c93f0221bc999170d250c9a9650115747040d159494970b224a276419432ba13c2592f58425d7109709c2d84b8ea12e398b0aae15c20c77226369312b4958b309b8da54c3284d0b22cc4f95525613c2cd2f1822764bc690b61cca493126c5485490e0ea458a7097284b1)
(br 93
(br 92
(k 7 25 0x10b24624621cc18ad2b620ca7ab224c25cab13f27cd298f0872cc1e56308744c25ea48930861bcb19135c44bc565574dc42d511491128b88b8874c45652b06d15325c378832861648993311e764289312a215a9192b0ad45c2689793e15a3085d2c4564aa93f10244ca192f292664ba82a5492aa1e42a8ad2d24fdcd0615b495a6a26e3524d45ad590a645c17cbf5b453cb3162286a88369160da3085506d2b529)
(br 148
(k 5 13 0xa88931361e4658194a49524686593e22e51c9791e11a5f85446d2cc2a4658be22c234c1)
(br 86
(k 7 24 0x89a4614f44c308cd17e1dc6587f2ce0732cc3b8372c51706d1064b847956132278558b229e4d8599261063184d91a21622e9195213612ca38a90750e43688d11213c4993d2ae9b89f95721c4fcad8cb2462b6a395324a4dca79af3064cd2f1771065644989b1514dc26659d6144caa88989912e51c9b95505223cb10374ac288448c20660deb397d2a535)
(br 102
(k 5 23 0x1162cc8992b29e20c918350ce18c288550ba4d42cc7926e45c308bf102224498ab)
(k 8 26 0x26c4d42249291e1cd131131742cc7f2ce09e1024d8ee5441320664da263a84bd371ac1941cc264408ca4c4b18752a4cb0599772a4368452c659c4d91613744c93016c6d26c378930ce1842e8771752e222c9296b0fe55ca392f13624c9e9661d42890e0b0aae4dc9a9470e629e8b89baa25985986a1ac7905d5171354dcb311632c3f86b20c55cb385dc871269980a8aa02ac88598821361793124645c6597e0ea24c378b22ce5bc9e8890f21662786b0ee043932979310ee4ac9b17732c2885927c51c5489791e2fc418930b24689712309726e978832261741b51730405f19c9922642c3b95608210e45ca19611824bc9909791e4b83f8c62ac096439671060ea4786f19955c2383ba164dc30891a6245c5589a0ca27c369171642e81949b13e1748b88f156548368a190e2ac4f8a90b21dc1f9592b61749b91712e0ca4788b88727e4dccb16751c45d514d4b1)))))
(br 149
(k 3 3 0x246156ac947)
(br 86
(k 8 20 0x8b844d6109742c10c872fe29c44c498a75ed3f13f4dc326bf8c6a76948439611529983d8a909732c418cd16c2a64b93327c4bcac8b910644ca189f2523988b8a9a7e9889984baae25e548ab19612e4d4cd0cb17e4f9a529e4dd470a7a6618c9b8b12aa4c44f8588ee5bc9e9832b212e66aa224a53c658c9a264cc53d372a220cb31672b22b2b099526244c59ae226651c56429a7e2628583da2e2622288b9512b248c630b23b64f8ac96632e44cacae227e29d290972ae12e8b86917220c899892aa2769b89b9595c429d297144cc3194722e5bc5992909726e49453a7e0fe2c8ca12e4fc6693d2b22a445d13196b089b9332ce44c2d8670f64a44f8b32461cca3b5e60d63)
(k 8 26 0x408a392f26e0f43d873152554369622e42245f8ce3045584eca906195244ca79610ae216bb89790e3a91726e1620eab6ac61163c845a520b90eaac94f184608548a989e0e49b93e13527c7b09b8ea2aa4591764c19631e61a8e13c2a56111a1124f9291563043d84f9724b8548458431322ac4993b136a39350b258426cb1334123564bba8e4eca796155c22c3489f29c0bf27d3b19a304539370cd19c4391327a42d314fc25e10e458ab27c588b315155c5385f8932a22244d9570bf29c2fc750bba5e5983993206525c5499660c4bcab0a72c498a8e13e6085884493e14e4593d20c1323a84995225ccd1294dd33)))))
(br 102
(k 8 27 0x9a8329490b19370fe1f4bb08f25c998af0aa1bc588588b292935284495550194bb2ae478a288a4d89f8f608b2c45f8ea08a4189794e18c6d85d966059a7e4d4a1a8e4cc2fc7515e5483a93a2b245c1dc3da5e60c4bd13246152498a2a62049a2648c9292b2fe9f94f26e1cca3a860ae15ea18932ec1dcbe8a9a6a4ac5d8ecab6644a39372d2998989061421bc548af0b123c558930871a43d89b92f4cc959691251654c5571611d44e8832cc5ac56d592c62de9b8c7a62b88a3857a2e554be96126a53c9daa209711e5ad5736cad)
(br 86
(br 96
(k 5 15 0x23c4183692312e51c11489494468b093f2caaa89b92629e4c4aaa7a0da4f892a8a2bc2bc5d01dd235852f)
(br 101
(k 8 22 0x306ab99f157564b792517d2b28589f28636c5493d16348c50d131474c4b0825c3b88d09721cbb1554cd2f12f1b65acb1a76048d575652f32650c5656f13e36c9989aaa24ecb1931252578a99570b142c9d9352b655422648c5888736ee29992ae13c1dcbf8872d69795315917f5dcb1a6a25e58d3b58448d250a98ca50c978af13a9484947d15e274b786316224c4384f29c564aa96b24a308ac9452ca98a7e2ee2869d92526e2b2494a3a5e2c248c9b9952d255d5514e4a55d07312f2bcbf92328e2fc2c93b26a0932ec59a262c517)
(br 154
(k 7 19 0x3265a4448752564eca295514f08756c6ed552ce4dcc1947266978438a9162b185093a0a75644193b2565549b9172bcb89b734a29e5c48b8af25264c9f8a1aaa20c9593b2c6b08b08979b656c99aae13f584ab97d27658ca392934ab5951)
(br 146
(k 8 25 0x25e22eb79132ba63c22e6995328a5545392f152624564b34ec4bd9513f59427ead90b2b2be844d1724c17e2ec1dcb14fcac87328a21d311b60b34fd2308b8bb9625da8e15d4ec2c5472ce2a45949d97e0bb5652332a5dca285da5e12e6d9a52aaab94304bd235848989f97642d330699231232c40feb2aae8b92b13621c6d933286a8809742cb113b45caa9a91122e5592622a434d2f15927c2c49793b13e2244d96622ea393327e24c6da6e2aa4dc3792b2c64cc9888328624ca8897a7e45caf)
(k 8 27 0x5852f27626c2aa0b2a7e978ea1bc4997660cb5a2627c6d81b43b0195594bcb5a262ac4f962025962555131ec9588590627653827d2f1b620cb90ac93f286544a393112f53cbb8b91260864192b0de5d8aa1372ee60c4497636c9d87b2cc4a49fac615b126b09312742ca224b0842c6d2aa2ec4f92e9783a97229c3b8b2a2e09622883262544c788d0755f4378931b6698a193717226eac8b327e4c46daae14e34c5c87f2b654441891a6236c37a8a0b35642cc8726e36cbe8930b220ca89632622ca36d4f0de4ac0fe9b96327e20ca7a7626e2e4218592fa1bc41a1626e1bc450b345caf1292aa51533)))))
(k 8 34 0x21ca91820f4448c30b234cb089b15e07a4c865826c9b9130521bcb09824c4299590ce32cb285d1262ac32ca11943c826c9b8cb0fa44cc111443845ca917e26c4486d2641963289b142949761ec284830a39762a42ec6f0ba164b105844d90236d4510e25c3387d2b25d42c89311e2a451c9927c2c52b0550af1862c4958831946994e12f252565953622249586f2e412e2c4359330b122c3c89f32c5785d93620c4488700fe369764c94213e5c8db013a5e478858f624c751491491d42c4b089727a25e2e99627a41820ccb27a578d313527e53c8b93d1ec1d4448a71a624c3993527c26c5392f1022e44f982196194870b9574266978d318289832a564e925))))
(br 109
(k 7 27 0x14e15a2646729e52ca48592aa1e4408244919a1264c50ad2344f8a11364b87f17749425c8b19617127a524b28598cd0f650cb2935296bb9966f43689132653c334a798626c5f8b90810ca30cbd0bb85911e1e4970da4dcc985e94e2fcc48a1172468668a112230c5c8bd5a40752cc8f32a62c5396727a5cca79451694ccad0a116756ca3065aaa2fcc58b917a28c39a46296515252bd2f)
(br 139
(br 101
(br 93
(k 8 31 0xc10e644c368ac95e1022164c91304c9669789f8c614c2cc9a8ee28c5c8409230a228c319421722bc8d11324c1ac5193e6284b91e4c41525996d17725c26a8989614e9194713d08727d310991ccd5065146166578b108244c5c88f1aa1cc750a71f42844c862a922e2ac9312fe2c4cb99a0572bc238a10d60961f84f0fa44c9186717234c398830991bc20c3512f1442c8259aa28c538438ee15e5486318227e4984b8af28e21c3986312620c5191a2c4ad09324642c9e94716b31a25ca393527a4a53f18d49421d6908f24613e4b9aa27e51c5eca393f5ac9e84ba8a246b89574c4514a3931304bf)
(br 87
(k 6 25 0x795bc4bab2246469a508d544ca83c9065a4a493115a61469ae235a4e84f92310e9f92903149f2a20dc4192913ac6aca15b52c6988d0e6614ae9575f465d3513f494478cd)
(k 8 23 0x16f0d534c0a1314097315610c2354535fc25d4b0c298a56458a7a4f8478c11943b86084693e5f87d0970c31722a434c8b17e52c9f1d42cccd16b04f96248c988cd13128c4fc974ec4fc7713f2e2898898d32b63344b13f2fe29c871131314fcd50e604b8b64f53f11652c34d511465a4918489825f88993527a48c9ba5206f25c5fd770972fc3b89f90e60c858a316b2525dcb8ab60ae5389d9829795a27e11a4b88709f93eb589f94e5ec918b8aa659c4e8cd26e27e6a88f19c18234c9f10e4d49197b122418988519295ac459710e6544aca8e13b2961dc399772264dc4c4872ba568b08c526e2ccbe94e23c56cbb96d1914c4ae9aa26266881246524aca4a12e25e598979822e4588a91734fc21cbf08f4f451d4b09d34c2fc15321d3f2de4b861c8b18ca88a9216274698b30972d69795a20d57)))
(br 105
(br 106
(k 8 26 0x5697a4bc9e8711161dca488308b1725385f0bb2625449e9710d26842c8890ce1d4418912d228c7f13e172438c30b13040da21c9e93b09a4dc2fad615a2e8831822d65c97d14e12e459130a728c54966167544226b0aca4bcc19692929a85985194e9584bcc12a230c3f89f32e1765c818c43976146a889f2cc29d2b17a4084d4ad25627ca10a70a712e5680fe4bad6234448da3042b48b13f4d425cb312b20429c608cfb064f82b49714e2444085398227c2b4b32ecbf)
(k 8 22 0x28a17e1652c44684697e304b495a2e4618b584dd590deba8b917563cbd4bc27c27cad15451563050946408870a30a92b4a72fa24c27cb894b1769a832a561692e25695e12f1663797d30a2e46187b12655c4398f0608b32ae44cad28a21d7f15e197544a9856afe5642b4752ce17aab8b5a5615a97859a8a5f83043f85e9665143592f2a64dc2f45d09624c5c95a13457ade16505ea7658d612ba568914fc1372c4ad1262bc9f92f0ea1f4c58670e244c6188714e27cbb0a352525))
(br 97
(k 8 27 0x28c3b818d204972ed2f17e66c91840ac62e45e86d17f2cc9498a17648cc11061223d85fc9f2744fd471471764bc518990da4d44f8a123c2fc58923146134948a90da27c4c93518a182c68a13365783a9452342449f9772621ec1fcbb25e1764c8551252bca28c526a4f4a789297e1d4cd02ec810ba23c3b9323045186d0fa2fc3148d30a48cb49312a220ca39631132757117513527c56cb492951c52d712620bf48ca586d0a327d6109b9bb29c19da910e4d45458f2fe14c314b688f09a5184ba9e2e4bb17f12e4182054b27e04097653ac2234508b314b2fc94a5e6a823d252625a4284bb0d53052b)
(br 93
(br 106
(br 95
(k 7 19 0xb09290ab8d0ac62eec396b18f5c4bfaa265452d3d27e29ea381ba1613218c87524312598a4ac6594525292d2244398ad25ec58b59570e628c9794e14942c518dca524f4b8a26027c532cc990b2334948a711a0c65c8911461cc245135b4322b59832562caab9612265d4b893d13d51d31)
(br 148
(k 6 17 0xa64893f0f21cc8988309f21c48c7f0974bc29c8f16d1624bcb391310623c9eab6122b48a908d30407521cb118a3049e8a90f222c4f9660a75acb9)
(k 8 24 0x388599121621665193e13e1621d45495b27ea4972162328b5a562ae494ad14f4bc1666283593e29e569352464f42b4598a32242aac206e22458c9f116234314a31522b47706f29625e4f89627a15353c5897134622452d6325c2a88d1222a456977172c58a98b1aee27a9f89a84fa5e12e519672164f4c1ac22eeb890e12e025b663782d93e599772a610c8588723c53c2447f20c21c58c5992f11e54c218a31822449715213425cb9106b48568544ad24620c2cca49575d4b1352224cb92b2c209f2cd3d3060b325ca30a315a2249e86d0aa21c8f11a2a45ca620e22e47322615b12e22466d7118237856d9b23ca98b0ad62263f85853f21c524b3afe19a27e5184b09e3185bd4934218c468972b64fca596b2a697863d3d65417ab0ada13724651c6f2a225cbf8630bd33421d8f09928d3102d90e4f83189f4aca7)))
(br 154
(k 4 7 0x22652c31ab627e18c45b1a296a499b)
(br 146
(k 8 20 0x13f2ca2a2a289f9462c29792b0da55c6093729656c5aca49451492b618a9794529615a5f8af256b0b4230a2b4d0a8e6540ae634b38af584b193714b42cb79475f418a85937162594a58b39492fe6745bd2b2cabb854d7f56c48d4725eac8478b104592e2de4984391e4dc25c770992a45184797a17e598a716156ca28890b11266085f95e5685993e9884485085995a42cbf2b62c4314ad9232621641a94911219c7f0e21025192b0b11dc5384797a2de1669595e1625945f9772c6204ca9891122bd3f17f4bccd)
(k 8 27 0x2162925f43190b2de5fcb589929e12cb185f91a104518a984b27c55d4b3145c85d05d2b42343297a09352485a262269887d0bf2c44dc17e4f4c18a32ee4c851a9e2bc0de4ca262f43698a65425c5d2d212e44c2f4a30e60af1a11bd75226598bf17229cad18211a11a8990215a5dcab8bf29e52c9e88d05fd132da52c4f8c54fc398632d662c9e9672eeb08c12e206f53c89946b284c8ad29e54ca48a30713362b4bd11aa2a5e0af29e2649eab2162a99132ca2fccd))))
(k 8 23 0x8751c28c9f14e194918518a593e2cc52d47252628518e61463f88595e1635845926a4bc18a2ca898752fa4d4b1951262c69232ba51cbf85854b0b32c2ac96725e11ebf86f1650f69f83794728c27cc115748d2515d5a4305292b427c9791a16314e4bcc52621cc9e86d0ea1f4478ad2ca51c9aae20ad52c9a8a597a5a446a562ae17a5993f2d24c4519350b21d4b899a09128c2ccad0da0de4584fcb3116a58a58c20de6085184fcad2cc970490752464b8c10fe29c668962d648c22c268cd17252460a7e15a518811ec1254fc58d1317256a6211634a28eae9461ec9f09e86f252544b495a12c518aea464d44c4cd10b164408c62ba2c2a5a5624613e9893b09617c4397725e4f4a98d61021b45999713108125d4709d9464f8a5af628e4586b0574ac7335429c15a5854b24615a988cd3125645452b2921825dcc496d2922babf8bd28a2453f49444d7111323493)))))
(br 168
(k 1 0 0x0)
(br 95
(br 159
(br 148
(k 8 25 0x4ec5fd2f28648c5c86d1564f4a78b32b4488a31820632462cc518ab1266088d0b21b42087914230c3a94315a1dc4398a19631456a8e15615a3152f2f4292ba8cb23c50c6189f27651c54a6a2c21422a645a5e59c619350a748c584a48a494eb185ca9e1269985b4a999531656451a5e3045993d26a48cb198951c58c5fcb1ac29d8bf85ca8e25c58ca10b93045bcbd0974ec2ecb7b1a2762fe4f963196488608c20c22ec3b8a712e10450962172584ad5d429c5c8cb1822cc4f94752c15a3a8a113e30c3b96350cd5)
(br 152
(k 7 22 0x338ad126a385bd470b95ac5ad7f11634cc98ac8b196b19a24ab2a8e5753b056a8e3345094b6dc538898ee6a9a90ad31eab82265695930e30c99afeb083f8c10a3a16c399614715928e6a94f15642caea765843b8cb10e2ec9f16b50c2ca928b2a165b461b1a1aa28e85a56197594a3a8a053aca4cc85a765a4b688718732ca19130d52ec5ad4527a51d53)
(br 176
(br 133
(k 7 32 0x25e1aa33432c9188b17a4b8d35dc5d8ab0a32462b889896176378930bb63c1d85789a4ec9996705f5fd550bb15d5542f4cd29625ca18bba6659c8718215959ce488997a64d8d16712e2aac3a8a226182a9ac633e2ecc29631870974bccb18219aa283b2cecb8c50bfb76a48c38bd10e5249f2562fa25ebb8bd13e58d6d)
(k 8 27 0x5396d09b34caa8b5b1617651855ae62b24894313d16521d452ce2aa4d53315930c4ccb7aee9794f010eb99692ea575554bccb98d36e0f6b789798614e2ec9e8d332ebb8aaa6631aab97d44c49821d3328664cae94b31a69ce884db1e316b786f2fa5ac498a30a730ccf96727a0ad21c4b97d2a664c4996b2b25bd7729e4f9631652b24d45b4cb1591425f49a8bfaee594c594e1265dcd99d12fa4d4c78ea2c65986856f29e75ca98b36341665698d31eab8ab8aeb2e29cac94b34e63cbaaaa17d4cd674ec4bcab8998cb989494bd95726a50c97aee17c65ca9aaa2ee899a72d62eeac848ba22de17d672920991022345e935342b18c1226564588d09aa7443049116f554a192f186538354beac6624608b34f424a5ecba93b65dbb097ade53c9d9850ea55cbf93524a5f58f16310e4943a9a116655d8d48c13b69d8928627cb694b156594b395930e4cd2b))
(br 149
(k 1 0 0x0)
(br 154
(k 4 13 0x55444ca58c3276538a10da314b19752ae53c2656d)
(br 177
(k 4 14 0x52442ca393d29e4cccb9aa4ecb69672ae1a492943)
(br 146
(k 5 12 0x1471952ba97899aae30c4f9672d652cc68635775bc4bd45)
(br 172
(k 8 22 0x2762da16d2644495d51c5383a8651761765384ca2634c8d1493345c8aa8468ea478292ba932488c784f8925e85185dccd1663126296f2645e8912eabf8a38872d62ec918a722659c2f4a305556d264a298d0cd1460d48988912447a163384c9892ba29c468ba9223d84f8a48cd2643358931a6585d54717459c5398728e63451d532962c442c410ca2845c96b18a568898872ce2a6a38b34f52f18708d51ccb846aaa0f45591310b2da3396514228e9d89f09f29cb386184b82688b5550b2ba33430ca714208725c42c918ea574a58ab14e2465d861aa621632c9151c9d8c79492d64ec4595527c29caa9915945eca993b0bb594509971468981bcc32766ec0d5231a6b3a5e06f2161041d829224c88b914267cb59232b428e5994910eab89da9e08b44cc99672ae5f4c49494f4d5)
(k 8 25 0x1890ab8530f64f45187f354a1a46081355ad11e61c5dccb01bc9198d2d24c987764e282aa5d81b1a6bb89715704d05f3354731a1364bada14ed6899b0e52cd50bb88d51cda9ab2961933543a8cd1422a4a595d68455446a264f45550b1771762e8ca86a982228551692f48101bc75186a39ab2ce50c91913216574c6b12342335450abb125a4da94b28a628aa81d56d36e69cbda8e48c628b6a265fca29ad5d52f0d50d52eeaa9ad1ad314b3811628ccfa8eb694327a52d9528a32ca789327c18d28e27a46be86a8bb897186978c12e664ca18d312f28ca292327a53d6b)))))))))
(br 86
(k 7 19 0x538770ab96f2ec48c32d6111a57889a1617692b722d2518b4afe4d41665da8e12e948919252ae27d6b1611162bcc10c12b22ee5994f28ea58ab9532965145790b19653c928b098269891a6617755434d130de5fcb394715355c234c1252164b893512329c24a919354cc21c4b8a315e4cc9193513e59ca3ad23384b81936e64c5790b13e52c16cd3266304b9)
(br 93
(br 62
(k 4 9 0x8d1422e45889f0da2242243689f1664c8c1)
(k 8 28 0x5c4a4932494d093d0ee29c5584b9236b4b285191a2462924585f0bba92d08b911329c5159517f594585250ba608ab89732c63d350c510b1664ca8e08d314b09352463682658f0ce53c898c10a4a8ab79892cab4842cc529254cb394b2ee44c69833aae29c3b8a91422e4588ab0ba1b40da22c3b8ab3145885d15e4d4a793d0ce55ca9a4632d5904c92e10c488a715628c264890a12cccd10b16c3420ca2cd8719644c31259ab229cb69532642aa4ca46132468b48ba1b43a8b11522e4870a70c125c519694a42cc8f09f1330ce1fc4484facea388f2961820be328305772b24d8a319653c971a606324651c9b14622cc389711254d5704f92e488d2844c5f0fe25d8f29c13e3395608a2c2608ee13248ccd167116468ab8b0a6608b08611e92967264669130e629d771562346990e28e21cac85992e59c4592309112e22c4f8871dcb11230b612e4387532622c859721821944b8c54a4d5))
(k 8 25 0x5a45bd7725cc187b2ce4cc4cc391624d43788d13348c5c899899b1eab8a490e2de12ea59332aeb28b0863cb307654d710fe22c2059536612c44832e55d335c4ae9672a644ca194f48c5bc8595d1662046295e2c2a58d09a62aeb5899a7a1662bc918ddaaeac8918af0ba5fc355611a62925ead2116142b49231663145787d152c68bb9694d49116909a8ab276bb96b0d660c51899ad21bcd50ee29c1dcc10c7a6629cb788b3149f08b2b21463046a86f555290608459aa9988d19a2d65a4948c325cac94505cab24cc449af28a28c9295752c3f821d5729e514b787948d47))))
(br 86
(k 7 23 0x918bd037b7219448c9729643833a66246858c125209e4d93701d8de25c564919331362588f08715c21c5ea16137565352cc21cad8a326642c5989d17216624637854db92ba50c5c85928a438a1a164cc51aaa26a1b8858b30b30cc3b8731722a4bb19f23456450c39933296aa9712fe0845d85913f1b45183b9660dc0eedc8aee98a5a522a69b8c132c22d3b03dab24f85985997a4dc1fc3d88f17655ccfab613e2f4ab9375dc3684fa1629cd3)
(br 93
(k 7 24 0x3b8bd26e6fc2f96716628414e42cc11525642f4c314232c438ab194224598aa11e36848c2f9022e4539370a763cac8378ab23448c8713e1965989b8b30cc298538ce284618bd31426cc685d0bfaee514acb429282049117a2844da6a26e1dc5488117253c4485d1a14945e8c313619c750810ba1e4a48c526a6f41a9252aa1d4558891862f44d99a15712e23c6196d2044388d13e1b4608a914e2cc99)
(k 8 29 0x1662442e8a116256428a1a15dcb393a5b4ad94b554cb86d0b1334b289f06693f585351233142453b26e1615bcaa8cd1614fcc6ab210413eb79a52f655cae98931a5a42e9750da594a489d4f4cb08d4a45546691e49448cc109f2aa2c2669352f64fc628b331a11e4e84794e2aa275491a653c949860aa96659c9b93d24a26c4f9a61591d48918a304539232f4122659370b0922224c516123c495591723042aa488b92343145910b17259c9992318a28cbd08733430cc397b0ae4cc224d315523c2b252ccb0a334d3509d4a4530871122646094e2aaa7afe0d3554668b913e2ae5e8c526a4cc67)))))))))
(br 131
(br 148
(br 95
(br 174
(k 8 23 0x4682a48d51c2a49119d494674a10d35f4b28db9921426a8a38a3b3a4f851c6492a6846096306a54c6996d1220f6548692c20f2324c52cc05c2cd752b49585dd5129235413d8915a6049d92b13e4fcb28c92fa5b5670dbada4ec6b88555451d690c91232fab18579ae4ac2b5550af24c628b193e0bea38cda7631e5555309f1a6428d560c2ccca9610ba314db8a928e3725546483a91acd8c105d1025dc8513b2843045859529ab48ad0b399235d8108b3552f)
(br 192
(k 6 14 0x2a249aa6126568958ad33c978a8a7616f4952306b97a2a662ac2256a18a19675f41ae4aa921262044586709528458c790cf4ac4ecd527c194a684f98a4ec9f8cb292184c9)
(br 183
(k 7 19 0x714d29252ca1aea680b2b6b3250ca987b03d3252f1692c2d89230cf1473246283aa162141e49117d316468679422ee2daa394d4bc4bcd512f2b491aea0baa8e33c244931ae20464ada5f4b28cab0628ea98c7a460cabd9b12c25a55510b2465a4b68498a935c51c45a5e20448c7b0ad33c5a52b0af3246d)
(k 8 22 0x2cc48d530391ec6b90b2da174978a4828e50cb68d724ab09491660ce1ecbe92abab925542ea4aad22aa284ad085544a906285f25ccf8d732a1bc4d8af0e6234bb93b20459ca9926392958548d48911550a912eba92a67c9d98308712e6dcc18a135697a8e1521222a498977052234956840ca10833b52be83542f45d0a6a386a922204138b210251c57a562565f49308116518a35569276194cf89315167451d7d08560c4bcaf09134c3d04695291825442922d98918a325e6b84098f2aa2458769411aa3987286664a495515a6dc368af17a2622b5253242142156d2d232413e02a4ba8e24c2e8812fa2c428cd7172244148c90a92345d587694152d287a15a3546d09759461))))
(br 107
(k 8 27 0xa395a2744899330219c398a910626c648d330613a1365694630421c6497a0969d897a1609f25c4d8c9306378859472c42c422c318ad30234d2f30653c4193f2a628d6f0c11721744386f11667825e54ace4fc398b399e4aca984b1162c43250b13f11a4aca987913a2445d14625caf033c9d4bc2bca310e25e628a912f2f481057ace1622bccf48c24615e4a97a3042a55d05e534658c90af16c6285849f28c17d470a31524583a87925c17c870af0c2678588a9ade19e324608b918aba8910d627c518871cc93)
(br 149
(k 4 10 0x1510b151c5799b29a162a987b0af42c9f983)
(br 105
(k 7 28 0x14f5540d52ccb7b1e19c4699f3665846a45999222c12abb94212e659814bc428c10752c45557d0c920c2bc4aac62e41bc5dc4d95e568494c929c33697a7e2aa5744e99f2a253c458aaace15a2a4858ba8c61525988b0f2b188115524a22d2f10a354cf0cf16d55493066cb183a92a56c60aea649b71aa08119e3545694f26c2ce578ad11653c595544284092e2c553)
(br 103
(k 8 25 0x1064a89b18229c6b4b10d6962154a795d10eaa8d288b15211615a608b30b16942a95d30eaa84190e2e459c3d0b10a421c5109b152468548b115a574238b907a1443d88d10224c2a854ace14e60afe39859845aaa20450b261169785d4378ad0ee21c228572549789b2c2534419650e2204469921162d85689d8b1aee0ca5988b37254c25849936284950f62c425413c9b3725845888b48c2b42e8a910e1ed9b25e12a40843992578648ae95a4bc254a936e0beb78568ba192cd82556758c20c851512cea38428b625e24c8b0af16622c429624e8978929921922347328e1f4b089d1162c46a8278b61424293e13a2a25986511a2043d84a95e16c2bc598591422e46aa5e21448cb114722c79)
(k 8 24 0xba8aab6251c548b12b69d80313b0cc6a88b2ee02a49f1bca30955542bd3f0912b46a8579628584f8720de2e806f27c428b15d4952de2bc4b09f15e3d85794732427ca707d36651c8709527e2bd5304d054a76649a90aaa764088b0a92dac884fa8e1624385bd915dc3245797f17212a3a9655a45bd8116f07512a51c4f887324c516728e568269aa9780b319c9f1929d89718121c85829cc510e2f96f3665dc399261670a92c45195e13c6a893192214a385792e17d23))))))
(br 105
(k 7 26 0x2ea578a30ae2ccb392f42c40851467d251664c4b192f42c6fc812a65f8578ee29a4b8578f62bab885fad24f45f5831362faa48a710e14e26258cc089d27a21ca695e6489894d1026794f0b15dc544a997d29e5dcb896927a5358f)
(br 149
(k 6 24 0xc63862c26253f645472c61ec5855330e5cc6b44d9262bcd998115155451d8f0334952da2e5312ba684aa866aa2b497e60c2bcc903197e2bccf0e62c46854d)
(br 145
(br 107
(k 7 22 0x7126c2ce4a8c0aa6126588c512e0ce278a4a5e2fe33c9794d28a5dc8595309a4c42587938e6595e0672bd7b0a918c26ca790e17a428578ad0be07c1584306e5ec5482719e15c3786b09e19cbf0a497e04e5784d92f2fe2044c83199212c2b89710e20c950ee1362784d8989622fc2fc4f1721e41365495e1522745890e2ce9e8a9a5e6785f9222a2628e62c22c4608ab97e2bca3)
(br 103
(k 8 20 0x2d22ae5144eca295e305550c61622eaa4a8e28eb78495553165a4e18b921420caaa9a2aaa7813caf1e458d3d053aaa1e4ae94f3065249e842a9a2aabe97154415e6683ca8e4f4ae8a94c45d4c91610a716f514830651d42aa6aa4a55c2fcaea9a2c25346305fa8ab4810a418c13264dc97957554a2a920f20f2a3a6212a0d26688d25e648495c32e4730c91aa67c279692fa1e49e9252a224c549450588af0cea49c70b61e42552528a4f454aaa60c5f92f0589062bcbe8c9aaa5bc2d89b2e22fc54945335810b309515e55cb38bf043335510b64bc234b11511dc3086d03989e604b385b17e4bc339572a44bcd19815e45548515560c136355515a4ad)
(br 167
(k 1 0 0x0)
(br 65
(k 5 15 0x2344a9552bc19c7911625c2354915a10ea88850a21f46a893)
(br 152
(k 7 22 0x3241cc7917a2b418cbb8b365c1e4970671968583989b27624ca495d2fa6544387b27a4583196229a1e4be9a1494060a8ea295132e55ca695d6446482154c1452a463116534ca88536e64c4bb5a1166a83986710e1b8af2fc2f84d)
(br 176
(k 8 25 0xb784692237e4ec1a11bc8b0378beb883b1552cca989b2ae489492fc54c2cd5525c2dea2897292a382cca497e17e244811162b82925491a2f46a86a96215c5089b16428a5dc5157f244599af13a49855d2518c2bc4b0c511a3b8a98cb29c5243995d2aa2344e82fcc54f4a687732424a51432d552925f8d51321dc0f654cbf29c4bcb30bf0c66084699224c4e8ce034b5e574db97e19c4b8648c619629cba8af34a324ae9b92ae5257f05fa8aaa8a30be1963785983613c4e90e14e32c649872ae5dcad9752924944293b2a2624be9450b127581)
(k 8 26 0x1490bbaa609daaa2cec98ad244cf97b2ee5d5a11a14bccb86337217730255d9304e284b195d18ab8879095624be97e0cb58c4c8b125e274598c534a2b4b8a9a12f524ad97532a5ccdc94d3120cd2a2a493b33258ca68b918a24c5e98726e5757151418c3c8bf860d492765f89d14935458cbd9792fe4b8b117a5c55532e3a81cc1eca9254978cd15e2ea3a89297a274c90604bf2fe5dc3054533a5d54927a6e4c483195a1452ea555491722f4ae8c515ab897d0b197515a2cc6294524464a9ab482ba0e6a489310e214be8cd14925c5253b149534c198b70c519732fccb8bca8a2a6bf808d5253b2a64bcbf2fa534ab827afe62c43995554292aaae216328a5fad2a396f)))))))
(br 133
(k 8 28 0x9f4bcc78671622e4568428329522e45087b0871221d42b9af2de61c9783725c5bc6f177276bf8a3b6612a4f85bc66ac21bc5096328c568c4b1e5f8978e61722c6aa85497a6b8c799e0e61469d9921263346b8bd161554a296331e2aa678ad2bc2aa624ae8b118255d470bd1922cc65b4217a498a28ea336d68852ca3542fcdc8f25442a4cf31e534c88c495abc820455493544a293b25ec086b8409512c63025e94755451c489420e635cc952451c6b8b0b02302a68b098155414c6b8b92e61a4ab98719258c598951aa5498f0d75bc2157904aa92ae8aa99e2a65849d8972da58c578c51cc584cb05728e524a35f433e4f86b86083d13e58c2b4d718cb28a38f25f8c39922ca6785199a0d70dcaf0b113412e2bc7932d31)
(k 8 28 0xbbb2a6a4ce8bbb222b4534d70f62bcd69650b697e5744a8ad62427e334588b9116304b08d5524d4995306534b29472ea2b4c5866adad0828ea294d2cab095515abc8b099e13f09751cbf2aa67c2598b28a32c6b8ad664c782144b93e5146b84a9020841b92f1920a92f49319315239832c4352c312aa8a134aae84c8811921b4608850bf2bca28b113427e4f9aa1921063d99a1ae284e188b2ba3542fc58a7e334630a389f2aa3046b97e284398b125e334112284a998a2a46687d2b6304c90bf0e61b4b195d19a204a29a113e2a4af0cd32c3665f9aab08574669871622faba8292f22b4a2aaa67a762aa1225f8499ae1ae628cd25e5fc438b197d33c1a56849119e58cd685ea9a31e2bc4287727cb084f8ce2c6be89309f35c27cbeaee2f2b287920456b021835345357d2c254c5f55d1aa1926696519e98951))))))
(br 107
(br 146
(br 98
(k 6 17 0x4984a5772de2ed4710e182858af09b524ad84ca7e2fa525570ab8a31e45757d26e15e9fa461610811562bcbf2ca604794bc2ae9fa6a4ac144c9)
(br 94
(k 7 19 0xfc21c499512624b89f0532ae8585f86519c1a84b9132965448595b55448cc9055d612629190b10c15a5f8c0afe10a9d8a22460ca2c6ab8a915e57ca6ac269c388c94d412a6087d1525bc5546717e14721627c3c9b9322ba9a525d290aa879102b08535613049189f93b514c481824d55513e52cadac2c08514bc9585f48504f97e2e4970e22bc148c952410c6988b18220c054b90932a45d8328a917e978672561265389795e2ac5f)
(k 8 24 0x1620aaaa22463caae5249489f0c14bc5584c99213e699365fc5c8a301e94d192a48af0dfa92608a315525e325230da57c2c4369352ae9f8918f228e32451cca8f242d3115115155c6506d2469497e12e304cb0ab982958c09513421a53429aa8e246148be87a644ae8919472aeaa8a395515256d651672a260d8913f27ca59451650d22c4a584b93e9d81dd233243249d8515344ec9f9651769884ecbf162304a39d52b62bc4f965296574585232a25155308b2de2ec52c8995129aaba1616727e919572fa52ca996528e27d371352ca2ba534a385126a9f8afa7656c4dd4b2a618248c858b1a6e648a3aa2555291471475549a9653225344f855c9aaaac089187d32451c6d27654c324514bcad)))
(br 151
(k 8 23 0x5f8a48c928c3a8bb1450595244a8870a31f4cb14913aa685d8a32a6c985597f53c26c4a85da8a32c519822c22fc289773142142ac5893a25413a9a946146628b0aba2b69e8b39613242ad930cf305131492f41945fd670ea30459d6911a6444d4cb0fa5bca595d0e253c1c5452b6534ad135292274628b90ab3242884c8da2d2858cb1824589f9554ec4f8608608aa8c119e2082e952116a684ab4a12e1945d8cf16c32d3f04b95a3a94b51c17ca3276604b2808b1bc73091234c129611a5495d0da17e4f93f0ad21c1ccab08b34c6287514664a521560fa6585f94604f196c0a4614f5d4c089a98a5d83a95a226cc8c0a9a57454d4529627d71)
(br 137
(k 6 21 0x27e0b0a6219e9a99b4fd3b34e60c2924a49aac222c27a8e27ac480e29a95f1352b4cd96f2ae4c45e87d5844497b5fc4ec6313f15c51c8716f19e378a3a162ae5f937)
(br 171
(k 7 30 0x605496a43287914932c519a518a6eccb867a6a2aa568a6a9e167235951755dd2305dd5148d690a3324b795f16351c4d53b0588a32ba5dc9d94f312324c89550f291ac214d524ca95d192584d285f2da57c5588726a5f96503ba9259464a162ea4ec429654c4a593d)
(k 8 29 0x14f18314632ca593e4d54d01825fa8e28c9f2ca2bd6909f1bc09f25cad29e43828d4d2acad8136ba93551cb39651752553f16719c1964a94f64c1d49a8bf29653cd29554ec53c1b4a58a31964fd4d57c27eba84aa8e9881dc9508b1946092b13653c5f99e9488513b02f5554f42f86f604b995b2ba57cb88b0aa24a4b49a518a4c4a29470cf09b949534c3a7e65c234a334e19ea389f8be26e37830abe11a54aea27a524bf0a31495354f33e26ec185893d13f554a98bf26a53d6704688528e21caf9962fd7748c554a896f29605dccb2a69f86591a2c5230ce5bc39854a8e28ca58875844f5310a929a9d9371162544f9320952ca5bc4c86729e51429a9a2465f94725659d0b)))))
(br 103
(br 148
(br 106
(k 7 19 0x5d425c41ac62c6c3955256695350978ce0e6558a917625e598214a12c42be4593617e2ecad15520c0ca11a5f8458a625e268ce3045894315a20c4d92a02f15321ca908210eaface2ce95a8e0972fc2fcad17653c1ccb113691839810c7324a58c2a8a71822854744c4945dc919472febaa6e15a44c2ec6d1165843d94f17e2cc51c9f1674ac93)
(br 86
(k 8 22 0x4e9351724fc338c917e2cc2e4390bf2eca784e8550ae64caf94f1430e41dca38ce2ccb0a264ac126a194f34c50ca71911632c45f8730d344c5392b2aa3d8b08a1a7e3244fca1a4a286a3848cb10f6584a7913256bf9822ea64c4dd7f3766b4aa8a39552be398bb29ea68c5832820a8e11a5492e274aa84f1754dc11aa3a2612ea18b30b32ec2ec4e96257ccb0970c90a71ec4b8b11763981510a12a1c8d311a2ce51c5d4bc12e929370860bf2a5431765742d8218bb0aa50d4d07b57c5fc89a9e24a5345f865b321945995f0e6338a394e176324258a13029790e25e58c5d89d92f2ba5a4b193559caa89b29e4acaf)
(k 7 23 0x5f9421943d8d30961645889b0d327c9593704d8bf12e2bc952461744e86f09d09f51c3b87119c26d1315617e4bc3c9621623e9610aa2ec0f44f87911a2ac5d92b162428176a18bf26cbf8ab25e19c650bf15e274c90978e64dc698af12e20cb094e608308aa89d194b284993e4d4928338a989f2fc5792a28e1c84f09d1ec2544f94e0a7254a38871732c227c46827aaa2ed2f15e4d4c91064dccb)))
(br 145
(br 152
(k 6 17 0x1473045d8598bb1514948595f29e69c579ad2b44c855cbb3542eccd0d51343c8588950ce25c9d95f15e6593d)
(k 8 24 0x4d5572ba534cc8aa86a92f02b4a92f263c4aaaa57d254fc0ad61d61534ad8554b3ac258d3d0328554bcc96042ecab94d4dc3a8b195520c32ca889d2f22344a87926ea380ce2b4baa8e6dca89572b62356126a9d8388b0aae53425e53b161354bcc895f28e6497517256c4187512a4dd6914705691a09d22c4947319a15a558569363665d8bf85694e57a5e28e2b4c10ad19ad68b793b2be9eac219a8589f92a1969b95351417e2de4593b19a54d452ce604b489526a55d710bb306554354951725c4b494726e4f54f0670b0ac64eccb13615c9a95313f4943994527a42c1161cc4c99251d2f29e15e28eb188732a53ca284f27a5d85145fa5e66826d4f20c32c1cc954dc58c2397f316176a38930be0bf51d3b08b1666b4ab98727e2545095353c22caa86727a32c830a38ce398aba6e16151ca735549))
(br 171
(k 6 29 0x27e1825952f2be274468792c62fac096735ab0943312534a88cc92b2fa2e44a99d2fe5ccc094d2ce50cad9491492beaa8c09962ea544b295f2aa605631255b46653b13a9a864a620a39635453563cb89692164dc9e94f)
(br 166
(k 6 26 0x9f8bba5e5cc554ad963604418bb13510224c958c93021cc608af2da58cbe95512f2aa9dac225eafa4a102859692e224aa893126e5d49e94f)
(br 180
(k 7 29 0xbb3556135a63d351a6674349930f6624ad96f2ba5c49e821cd51560b351cc49652e21ecad95d27a5543b89a95a26c3c84c992398569a615a2549703249d176b093d1022844a87932d2f0d0a5ea78a3abe0ce3244188515a5f4af9824aca89311654dca9945)
(br 162
(k 6 25 0xb795ad0aaa2148586697613ec08a3abe4ad250c904bc990bb2b525584a18c114732caf90b4fc19a9f8cb1bc6b4930c154c4e88d2ca53c9b9712a24c49e935)
(br 158
(k 5 25 0x5249f8c136e6bc4b93b2b65ccc897d1066c4d299b44caa96313f53cae9512a64c4b3937)
(br 149
(k 2 2 0x54458535)
(br 155
(k 4 10 0x24aa893f5fc4f94f19254cb8949)
(br 152
(k 5 16 0x6859932a5c4a889f2b6524ae9ad0f669ca99430cb0a38cb25525125574668899aa654d39532869f8bb)
(br 168
(k 5 16 0x2ce5dc5dd47177694c8a4a524ad96d1821969d99b2c65c4a7943)
(br 133
(k 4 8 0x12a0974bd1307753c4948731e54d49)
(br 167
(k 5 13 0x1762ce214c993f1664ec2ed491922653518227eaa95d)
(br 184
(k 5 16 0x5d4bd96727614e66d493225f4b69933020c92ea6652f15a205552c619aaf8a49a6292ad95d)
(k 8 28 0x275a9102a498312663cbe93b2f258c1921765d43253f2ce9a88d0972552f2c626a63c9f8a135424d7f2861aacd8baafa644335890971aa9da8e1aa6985252f27658d812b63040996849a8b30c94fc56a5e1764d5472fa1834bd4331e32651c4ba7656d550649a6af8a389714260c684bb2ee5cc6998f2fa58d5d06ccb0a7e9d8254b39a510aa38d2aea6bc2e993102978d2861d6126a6e45f45d9421bd992f264cb78c115e1457718f50c3555b0c1aaa15a9daba1a55dd630bb5b45dcd696325e2ed9113f04b0bb2ee9a93b51ccd97f12f5745d45399531621cd68632262ecd895d644a19632dab28aa8a4a8e1a551cb0a5e28e6a96d14758c3558f0892ec58cbeaf227e28b1226a4bcd08bc8ad2fa58cad96f554c782b52f2ec41b020ad4fd5316f28eaf8aa8c0a6a1bc4095d31e24c3d93b0aaac29f8832be644cd057a7e0e6668cb0569550fa0994bd495d44f95d2a4254c116134c154bb32525)))))))))))))))
(br 155
(k 1 0 0x0)
(br 149
(k 5 13 0x2f94d28cc99bb35a50c544a2ace28e648cd14729c9e957)
(br 95
(br 159
(br 148
(k 8 22 0x4884ed6713e63c246a695a2d2a995f16750c12a4d4b38a12464ec929961966a8ab5dc59cba88d2da54cc11432ed6330e0a6354598c88c096554cad28628c32d0b0c12ec2465f56359c2b4a7a7610ec389a99f15642cb396909da6a4596f176574be86f27d7f17f0a317640a5e16959c9a92329a53c1ed7710e50c12a3d99624a988b3165304314bb0da64822d951267149299133e324be8a915a12a12a6a996136518cca620d57444a8ad24a5357508719454c559bb0861b460ac61aa5bd3b17f06f28c5a4c113b354b19661529a86a8632a648c558811924c43e8871722c43048d1522b4659b92ed47)
(br 137
(k 8 36 0xbb12f28cb68b111aa48519aa5f4568690a632c6086751cdb9970978a32eea3973574c3819208e338912ba66c3189b4bd49146558d308125c354574b29754bd0b0664a324aa38bb4c4156a495d126a1829d491ec3325d4d699511a594be90b584c09690f650d7f29e0cb51d6314906f16f3662ad4930e979810f650c6989736e24c85aaa31e2ba558932fe4c4be9812d22445d89d98119a6496355c28c659430509922f4c79892f29286d2c65a4c08d32ae5544895d57c4ec55d47544284d98a3ad228e5389799253caa85552f61c3254312a58c17a6a9812a25b43d8ad0ad3242cd7f1962c228d5f29e50cc79632ad3504d4850bb2b5472fa32411226c598974bc990292199762cd2f66c5847b15550c6998f08b57c658932622fe25ea3a1629229231aae12aa890e1162be644cb8632ae654cd9890c963c4b95d4bd3d)
(br 161
(k 3 4 0x25d2f2ce2ce54577)
(br 177
(k 7 27 0x9f10e51c588d51a451d5d3aa06a2baa3b1226aa98705572babba4a1c92a6929962f6654a998217732cd9ad2276d08196c899b28e9d8519561663798b13b5cc48c571761964389f33e2f4ca9352cea2854c9a9969e8645b71aa27c559531766049a9775346256d123525611472ae988ba95757c51d0b)
(br 145
(k 8 27 0x57ca2aaa5f49d9692ba54c4d57729a62c14e64821454cad494608d55dc21c324af32c305510a72ae26a57ddb5544bcab87b1462bc658be18a32a4c88d17a2b4a99751826ec6a957146544bea8e28e16f51ccc96915e3244d8bd4bca89ad15a574a997d1aa604cbb1626a334ab9472fa6253b1810b9b1219adc9815142cd3b18224a305512fa32eab90b6445cc5d8c59252f6c88af535610ad1962bc32d452d225c2f8a312a9e8ab96153c5f4c48bb31667c5e5952d26a4d68afaee25ea390b1aa53d6715d05757f51cd98a90559aa979930f6342658c15dca698104952f5dc5dd7f10e32cab94d2ec1aabb98a342a784ec4f34251cbdaaa192192979752e65446594f51549)
(k 8 23 0x3365ccabaee19a16cb78332f2574304c90f610e17ca28d518228c3db6619235425ca135655cb29362ba3346a8a334217a649572ca6c48108b57c10e314c92bd610872922f46a9572caaa84bb1e2ae574428450b66b4c488134251428caf95d28a2bc6a94e2cc32c4c45394614c28c6728aa38338ad15c6983345496f0cea388125c19ab095d5553b14909108163cab9650ba2b52f6045cc4bd610c5514568bb1935f46495d2ae57d4d05fcae94d366b0a76a99511811bb0f6aa8bb942534334c917d2cc5dca907b2eea98509810f629c499552764b80943d192e285dd6754535))))))
(br 148
(k 7 18 0xa384099634c204a30de2ca3685a4aa8672545885d17604e468ab216608628a9162284b31471752cc8993b152604bd05bd552ee21c3383cb4a2345085d8612cc2ec75296a38d32ce04119c973540ae9661b4de99914e1bc67182a395a14d136ba8a314e59c4ed5d059ade604558af2c25a43b8ad0c22eaae8bb304c9)
(br 164
(k 8 23 0x5d80bb61d77284d287b0a3aeed9923192928a30b35146858b0a3aeea7843996146146c08448b32ec5e8c52bc494a7aa629e59c0d9bb24a55c29eb4a8e314a58ab977644c389f3046053b0609a513e25c858c93165e4b7b024ec5984f96561c43825c43b0e234539712ca62cba9535346056928eaa96d1472ae28e2044288919c166338669566484d8ea63c1382347b1dc1dcbb03d9822b819cc13768583d92e5ec1aa5990e3061ec4297b2ea64c489bb1020dcb88a71bc13228c608bd19aa397b31e3184c9b6898bb8abad2534d3)
(br 105
(k 2 3 0x2244b881)
(br 180
(k 6 30 0x32c089554d998b2be32c9e98128655c4ba6a1acb78c095e304a598929e57451d452f628a32cabb2228ea695317759c48cdb584b689f)
(k 8 29 0xa28608cb0c11e4628d52ea192bd8a317606c68caf17b0d4dd8b797333a6dcc588765cb39572a614748c2bd4d2ce55cd48919b919a2bcaf865da53366b4ae8c9176664578c1514bd8a3aea5bc68cbd967594665575dc5cd550a69929da4a2461e4469b61a551c6297b19a50ca998b2aa2fea2a6a0a7514518c1176574ea8d526a5345096736e9eac213d5d54f17564c11a36cb69531aa20433aaa2aec389a9762bc4d4c38af28c61d7702154d1469a9432ba5d4b393e24a6098f0cd32414d36d252ee55c60b12594494608c530e59c4aa8a18713e53d4d2864f46096531e514584c96bc13645b266845dc24ab09351765dc5c89514253d232b4b8b021460609891e46a8b1152194508c90fa2f4668ab95a52d772a628c2f45695e30eaa9c70bbac29da4a53c9e97112a5981b951c4b8db322cc95d30257ca1aee53c3053d2aa6bd13))))))
(k 7 16 0x948c510e2a4bb04da525684c829cbd304c90f628c0c51dcbf9924f40ca4f5a923459c5494513a4ed551551522ec3aa4a2aa6681dcbd9531222ec36ac2252cf95a65821cad12a50c518d34d44945482a4539764a4ad17211aa489513a204628ce043aee2e45382fa523342b53d2aa55c9a9972da5db361760cea2ae21462ae53cb3a4656cbb88d09b5bc4d41b95a102a584e92e264db))))))))))
(br 139
(k 8 27 0x282dc97e2943e89504ba6e678a115d33441973186315250c532c2bc2bc9327e544419810f22842fca888f32c628d312a126ae92f1865c88d0a5274b794904093113525e4ba8a0a33147f24a05697d0b332ca09313342b4650b325c4ca8a584369352bc314b9056a4a1372e46595d29e5bd414fc29428a668ad2cc659312464fcd29614f46982b4418750b22a43697312e2a2668e61fc45857972204b792f13d32cb089fad20fe9a99e0519866688b0529422b45984ed455a44e82d2ba578cf1252869f856ac215a9a8510a52e48f0b90b933c34d372de274668c32d2878a08c507a1c4488751420da32856a6a2149f8c324632c978813164f4b497e15e196a292f23e584a590f13a4fc6988519e2fc5c89915a46a7217e15b4944c4930b923cad2d22944b949106314618cd2de274bd)
(br 158
(k 4 9 0x9c834c9fa5a544a39332b44e935)
(br 135
(br 146
(br 133
(k 7 22 0xa986785c95e5685d28e1dc3387110210e26c8f2ba2642ba4288b0f21fc4096d26626e5799215323cbd1630852f42bccf34c2f45692e15e11e568972fc6183993323e574cb096aa62f46599a099a6e5e8cf12e1ec4c8cd14a9884dc972a62fcc5)
(br 151
(k 6 19 0x9f2e42948129a56c54c770408e66784297a25c136a98861725782148133429463062b022a46689517a32c2f59919e64c32cb92ac98825d531564b49f97762c54cc315323c56d37)
(br 64
(k 1 0 0x0)
(br 160
(k 8 26 0x11e04799aa986d26a5f4cb88b27e32cd995a59c419830658cd19e4e4a9a8e5f454d1f10e5584793e15a578d318632619a52c619672b6a997a12a0a68e62d667aa610e9f8429562ae578972b4988c32fc4fcc99392fa55c64d1f29660c618cb3142144388f0ad2ac2acbd0bd34c2b56709b1ec1e4a393e2c219e5699630c3325696123e578a3856aa634c31a5349536a19ebe92d2b64e43faae10eb08988d319c658c32fc629722c61722a242873296b3a5634a2c6154cd172614ad87915b2bc2a4d315b5444f93f36e2a29c8c30cf14a4c8b198a53537)
(k 8 22 0x2bc21cb90a5aea694a88b917d1574dc27d532da6784aa621725f58d13f1a44cc5c9561562bccb0cb25cad0f25542549b9530955454d0570f654c5d0ab08b2b45c9390fe6285f45454d33210e548af2b49c8a9a7e156c0867ab227e5c8bea6225cbf025d650c954cb995a18a558a90ba2ee4fcac83999e1ecbf1374c42accb1576942e65697217e3c9555744c42ac4dcaf5dc64cae992192a99b90c96942bd3f14d14a4282fc852ca5f45283d2622bcccaaa5e8c3)))))
(br 76
(k 6 26 0x15611e5f8870e65345289b04b0452ac3e90b11a284ad8bf0ab2a255c5095517ea485fa9a13a4084d4ab2262f89b10e12e4f98a13a578cf04d497314a09334dc2b52b08f15e8f89526234c648c3)
(br 174
(k 7 35 0x26a11a27c12e4fccb09a18cba86f13b19ce196b0cb1dc4395a2bc2b4bf1a630c314b913f33c6688114723c1474d4ad19a3a8a693919a33c618a915e8585594f5944ed2b13b4dc12e6297a9686293f2143154910b4c4aa8585352fe4c4ab95f2d6564a995526e51c428bd44c33495)
(br 101
(k 7 30 0x4d4c58672ae47c508a93322664f9312de0972722044892f2ac2a87526255c3d8930fa20c458ba94d0834e44ecaf0ba5284b95a15a25e2b4ab1169a85584351c2ac6f14205592e6685f1221f44586f106204a909725e2a43398714255ca38832e64c43d8fe1612a4c313912e4fa5a0338af2b43787f2aa96885226224b907733c2e4bf14725e30c8f)
(k 8 24 0x26e618a512a5e8b90a697aa9824c53c52aa64bc4b89c99a18c4d58310619a999631a627642c4dd2f33c504bd13f4c52d10a2ce2f425d352ae2744b48f12f2a25053723e2144fd4712d4cc4d53110e8989d9354ac5dc95055a5a4ac2a8d313e33cb08af302324a584fd412626689d0bd2e427453cb909f20c9892b25e4cc69a720953356514119e584ea90a25e4ace8991262274468c92c227c698bf172d6a9a56829a22c6d04293e9792d0ca2724ea6a244ab89b8871264e49d9812c620c26a97a26664c294f0bf56c9719a6282fcb799d4b49a9312ea2549c96132e2bd55)))))
(br 143
(br 105
(k 7 23 0x7b0b323c9c8a12b2a087f0f22252510226a4e87104947315e9688127e2750b048935514928b91926b43888917a1b4a48815342f5330a995a3289289f1f40cf505392161b43e89d29a4a823d2528a9d95511a0754e46488d13227485)
(br 103
(k 6 23 0x4b4870e622c448398f63924695e1c4558810fa11a4a8990f25543188513f29615a598c919a26c318851562e4a510644ca988f)
(br 153
(k 8 22 0x1560a7514cb12a2a45c8bd2ee53c958539361dc5982465e94d1424fc308792966049c8a928a5f5252fc9681f99a0969723148b12232c5e8b30508bd1729a8a915749419c5148b27e2442ba5a0b921c6289128a3294f22625e1dcab14e2ce9d97e14e48c9d93a13e17e398b6334ad0629162ac9926e24a2649a93f0ea19aa692f04da5a52c9c8b32823d93b13e2343349d0952943c88115655419a408668a6a4aa28b90b913a9a8494872accb12d1c4514c91352f4af)
(k 8 22 0x18a20c55957123334539132d615a5987f06f11648c2ae9196f2bc44cad15742c53d470e6658538cb23c29e65a6a15261848cad2265ac408b316b2bc479550cb4d4bf0b084595623439a462e448d2d04399a9b82ba965140a12bccd2cc2b4514af2fc27e929352142b46691e08f2cc5f94726e5cc558b90c6315830a3a6a8985993e20c504929869c848c4493114e4dc264b319255414e66996272528aa98615a9284792a578c510a44ca9a5e11e0ad23caf14d29cbd))))
(k 7 34 0x12b2662e4cc98f17a979552e22fcae8c52a65dcb388729223c89a164c44f8d32c625ea584e50b4fc9d817a4792e2045992302fc8f4bc528ea4c4a495529a30c3f8d328632c628ab2ce334a293713717a928aba9624a2f4494cd1574dca495e11e5185793e2744fcaba5696825c3995f2b45e93326e9a833c6688b4b43e88d14a1fca18cb13a2544295513e28c9894d18a51495a9e2165149587f13e28c5589d14a3349ba8e0813144b4ad163334a7))))))))
(k 1 0 0x0))))))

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H4 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 109 ≤ p := hlo
  have h2 : p ≤ 109 := hhi
  have hp : p = 108 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  · exact one_case (by decide) closedAll (redAt hr) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 114) (hq (115, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 110) (hq (111, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) (blueAt (p := 104) (hq (105, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 140) (hq (141, 1) (by decide)))) (blueAt (p := 115) (hq (116, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 113) (hq (114, 1) (by decide)))) (blueAt (p := 144) (hq (145, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R2_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4.result
