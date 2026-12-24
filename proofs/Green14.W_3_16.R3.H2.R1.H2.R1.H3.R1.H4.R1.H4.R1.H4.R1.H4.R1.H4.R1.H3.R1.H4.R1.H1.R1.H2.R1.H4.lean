import OMAReductions.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R3.H2.R1.H2.R1.H3.R1.H4.R1.H4.R1.H4.R1.H4.R1.H4.R1.H3.R1.H4.R1.H1.R1.H2.R1.H4`: the innermost unequal reflection pair
is p = 111, the pairs inside p are folded, and the colouring extends one of 5 partial colouring(s).

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4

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
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 135)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 133)) (Nat.shiftLeft 1 139)) (Nat.shiftLeft 1 136)) (Nat.shiftLeft 1 142))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 117)), (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 135))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 129)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 117))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 132)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 129))) ∧
    ClosedState 111 238 ((Nat.lor (Nat.lor (Nat.shiftLeft 1 110) (Nat.shiftLeft 1 112)) (Nat.shiftLeft 1 105)), (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.lor (Nat.shiftLeft 1 127) (Nat.shiftLeft 1 118)) (Nat.shiftLeft 1 116)) (Nat.shiftLeft 1 135)) (Nat.shiftLeft 1 117)) (Nat.shiftLeft 1 129)) (Nat.shiftLeft 1 132))) :=
⟨(br 151
(br 113
(k 0 0 0x0)
(br 128
(br 93
(br 134
(br 154
(k 7 22 0x1452dccb2924f8372f6292d49312960b71ac5d0395d4274490bca8ad2957024879584c1b7a0352a5990d15645e4512aa2f2524b89312562c809240889186b0953142534ac87f3242f2b09432965d44b54917a324ab9590a213aa695523c28a2949113a388d5)
(br 132
(k 8 27 0xb719616e3b8899aa1945188f09f2865cca593a29c9b9270cf21c32c6f0cf23428a534b994a2849106526c514d71862e64fcb895b12e1cc999cd11a1846a93707127cc498a0ee5d4cd05bae623cb299216e60c4f95e2e65d42a88309e23cdd953165294c285115c6a85b9061cca58af0855d4478bb89b14a3e88d08710a328379221135d5591423254d14d192284b589b2b24f86a98616e6297a0c628c1dd1b0ba5c52b1653441065e8a52966844e97318a07744ccb1ae2bc5ccb70c349c33aa6a6629a2bd3731a948286b089130a5d4ca85d514509732a62a659cc7a663445e93708110a2e6a2995524584c297526e54cb9ab61462b6ca9892a69f850cbd2923345089d0ca4fc8f4b406f1065e485594c28a5a526742a9372a623c2e99504390a28c2e8cf11e54d4514928a4cc4e95313e2042a92b2524dcb7153624a9)
(k 9 37 0x594148612aa0bd4a44fd650a196e5785d2362c2a4854b2ab4818545252c6842b5227e514d49332c228a4fd53286252555491851695159d32a968b4ae22c25143c9a5106554898cf214b689b05a614ca9ad0af4a4c69522922e8510c20b7514d10b22f410a3c98a2c579032952cc84a4ca93f0f22745145d5a4d48a28a28555854918a2482d2b295b145524c78a1214a59a113a5c4caa620ba1275542157729215eab854aa64fc10a54ada144214a10af2c45245908514a328abb9210a2f5b105d1852d3321244dd3118ac4854ca28a292932ca519e30c1dc9498a2341e4b10c54ac274d117a1242c86d2625e471062903196b49852ae4c4b896138a6854d14510e614a69a92e2684c78c3332584aa9313123445e89d12d52458aea0a309f5348d8cb2a62dc50a8a5942e8628bd0ba1e449262634ba9293121c4c917328654c329692f24acba8d1173585590ac8a51125248114e23c579750da2c46485294916262467881ab210a4782148f284164a31595e45a4a2855224294c91dc20481986344cd05399a3445e8c32f21642949d0a56645357508f0f29684288f0aa5483454515229ca68d7186274564cd28c2f4a698a488d5)))
(br 129
(k 9 32 0xaf1bd354628508af5145e861312524d28811491860f23661865386a92e9a8af0e218647a72654272a2a9a2dac483cae214e408d127465c1aa32c5ea6abc9892929f8528534af9534e46a89b10621c529553125c46893a2c45eaea1a15248918f6349f8f24f95326e55d3510e4aca48309391242c97109baee5d4a19b32ce5bcb8a9a08a4488d3125b4ac8bd1a2a88628b15941861224f89b0fe2bc478409122c45ea6a0c243844ae2162b28da12b27531061a7208f1e4cc95727e25c419aa08f07930d3510625c564d121c1dc5d14e0aa5e84e4d52941e48131213a4e54909d634275312d44e46a8379a21b4274628a50b21b4bc93f2a2a288917a28a4090a0c326e2bd392ca2146588d1a22f4c48a51024c4ad027c44a6a1bc9d09630c3289b0fe174a99650e264824468a8a354588bd1122046494d2a2b489c827c9a93f2da55d392a25a56114a6249888117a5bc1964f9920c69b9531352b4a906f15a66858527053902a28a50a927429c47a9210e14a568c611e2b8515a125c2f4292529691526593e1522958f1611529a823d274e45b4c3aa612e63ca89392a61945788f26a9ba5a28a21421cb51a2234c496903ca724889f95a1a44489caa2284668af25a2a429435535204515490589aabc8224d51c45156f1924c4cf)
(br 104
(k 9 27 0x49c489a10a35949997327e4ac348658de292b88a915a849270ad292948c30b710657957514c782b8850bb96e329552ae11e37894a4e16e2a5450518ee23c184972a2408108712242a432c4535a5d45a93a0abaa6b48b4a7e584a89392b41bca4922968a484b1aa32c67957234524a18af15a57cb995710630cb292b2664fca591b2a644ca88d52f432c5b8ad0852d4c298902054533a624c79490b74e4b516734263cc497919a56aca0ca5d454d49236585950af2444a5ad0812342b4b29752a2524109712f2624388492f425655d4527e4a4c797117a6aada1060a48ee968a92ae5ec448b12564e4b715518c2146511a30c6a8cf1222b45d0488d510a8496d16b28654d3f2a22b4ab8af1622f5590a496a13e21c911394b45cccf9521225785d54915254cb095704921c1acd51862049d02a4870c29c85d0c633c5b937102568ba88115a2ea968711622246a8d21aa54c4497a9a82754519621450c8d1122f4c9)
(k 9 38 0x11324e6a8692d229c98851a9250ccb1454243c91332c3f88d1022c44e5552d2544b394329a28a84ac2212b289a8a73169688706525a5b85390a1ccb786aa522d49b82c90928a5bc94851a924dc5b98a30c578a106516a2c444ccb23c266a2929135294439371624b4619121435149b98f18613a579730e228c468a12ca5a452531145424c90a711e3549b9670d5215530524a31454fc7714e2841bc5290a2bc4d45294514e28a23d552dc2dc651090dda92948b71394d41cc9a93f0c623c418b0b0650d45096ae6b785ba3608527c3189aa264e84e535252c79962c216e19699a9213e9f8a310e1450ca2c446887584b48851248914514514652c9b91b10e214479492ae5a494ac264823d4928a5cc8983f0b6284c486b90a11e9faa654828c479520791221dc5793e9a8cd18a4d85b95a13e1491612054529a21c4196e174314852ae3346a91b15a958164b51371855244095529a32444aa26346596f2362142dc18d46c695292a230c579715b46588f08511b624d2b0a2524489498f49d4915a27e388a4a9a27e4a51326e4d52d054c8f2364295f18a2946189f14d5942dc4f0b744c4dd292b632cb388d94610a5684f9922deac94b1292929f95142416a9a969354544b48c915e46ca68ad10a9889aa565e828a2dd5303d2b4a910956cba8570460a52a4732aa09a8ee2dca932c4b871085354a684304fcd527c1988d3663244389b2a62b4509292362dd1318620ccf))))
(br 102
(k 9 36 0x9129c9d31e1c4508a5106819590f21dc3389681dc7b28a5cc619965783198a1964b847a722724289b11a14243868a3625a5249c8590d12bc5389b0cb2246296e324069112b48790c2174ac891142868c920415e868da0810ee3450d272848818852aa2bd3109c90d2dc9516a1a216e6595a0428f25244a96e124308590d22243d83c96219c3f8a11921cc618af2061b4b393933c15a578c323621a689094ac30c8192d15932c30c8f1024254d10d2065344787313a54c408ad1922d49c8952569f82050d0b7174b297921225a9c886b1e22698852a064fc6789b12d16e5688707b3244a8b52a4112434c318a294a283192e59c3b93f10a21a4c49f8b10722d44288f26e21c5b94e10e578ad1a215ea68c90892542d44a94d424625390af14e958a928c262518a92da514628851922561a2a283ba622a630c348a926651479083664448cc9025b84e851a8a224cb27e20632e518972f60ce6193332a5789c95a0e64c4cf16f4244e561044d7b08664cb793318628cb70812921a4228d11524e89117718626c26c7f0ea244a48a4aea17530cb989b0ee4b8a4946588a10650451d4ad0812921e43485320620c3985914615a47891142344851612921645489b142594478b993365cc99031865782b4810974dccf16d10654c6185ba122445087113728cc51370a55245956129a5c4baa8a9684783c9332264ec5896e09d1e57914630cc485b955312154b288512a2946286152430a5248992b12a5b94b2b230d090aaad25b4a593b09d514bc861212214628912563484889d162448479422a62d28999e2e60ee658b708623ccf8a4b124c41ed330e252c4b881a6e33c6195e1312bcc9434db)
(br 90
(k 8 30 0x15e6186192b0fe344810c6102b084f98a13e2b9550af1865b8968c34a44e537056a6a4e93304d499142618e616e0564f857266274398f606520c850a1096986569550fa25a628770ae4dc18c1785f0fa1ec508952aa5244b93a2141e457906345030ad26a4b43e9471620ca3182f16e0da2693b2aa2045085090327c4d47123c3451b16114b30ca1a062b44783114513430c810ce9a821d034ac4d5510c35544e5571352dc3b8d127621494868a124c4d503d2365483b9ae4fc0772c46891e32e5b97a0a91ec6a94e13913208f0f2b08a62b42185685e24e9d9862c2b387b1374ac5b90925213540c568572b64cc5295e1dc428409522e65e8a727e344a30bd050d4726e4a4c34b4a299718a2b2358368fe1dc4a87313a2062585714a4cc5485e96e4ac9f8a715e3449b)
(br 87
(br 109
(k 9 31 0x2ae544b4909694db8a32964e4555295842da59cbb959276594a5ac2a492b26264c59c2a44d4c935c32c7736e26ac99550a34c41aeb39792ca534c28574e44ad290a511a4c4568230d659c9a94d122614ab9ab25d451292ee5ec1d9312d61ec5495f2ae4acb7098a725888f03591e59ccb97712e618328c929a6fccb8892aa2441923597b08652cb68d125a15f19252d3514a12eaa8d12729987f2764e8bbb0e2c4478359864c5030d5986544bb95729619232e339bf28c549030cb25c4d4d762c524bd0b99334b468995099a5a6dc6ba522546488f2aa62c98ab6132429223b90908511c468710ea1fc2b859c52a6656c9d8b0b726144892e14a648a32ae658953264ac4d8890c92841e4949592f656c9d8c93442b65192d6dc1926ba96212478254389465e8b104314625cab88f0a66dcb706b30d0d052d031622dcb892b2d625c5497b65c9c9ab1869b89c8294733b655c8511210a8489b2a225a568299522ce948848a935c9589116e4dccf)
(k 9 34 0x14a25c2b24ca1ab996b2c22b4cb8a740c434c911a52d4504ea8a9c84ea620ee1bd0907b50c2ee3b94b32e50c5146f2ae49cd103ba1a5b88315728c29c8f0e6133344a588d1469489a89c8f242449d0d09d0d62ee65d0318a5ac1ad4b0760d63d82b0b61fd451274a44e4b709714c4cc3787f0725193e0a31dd1b1352ae29cac8732ca5344791b2c449c86851464a96958a2ae263cbd94d03f97b344358b393e4dc398b119623d3529208f5849894b09f4dc9d9551a25643444fb2e2c4b38a2aca5245554d08f4350317b13900a8d681a6a324a684382f8ca0e46495927c275310d14a48d865d6743455c1ca12d589596e16e4b8a71390a689aace4e88f12ea284ba124344c84e8972dc8d92a6186896721a5248d88f10d09aa4e2141e42992e4f89c86f0c2214b58a320668858aae30ccb04ba061dc9391b1463d89aa6e02653554484ac215c32d432ae434949490974cc9f95b1b42c2938832920dc8d89763c30c9996e1354dcab94311e0d6b38b721c40ca74b41062dc24e5b9461cc4b8952968694327e6b81dc272b985515a2449f98b4d429427c2949714e4e82654509659c3096911a64a0656c1ac7f1832661fc3784704e55c6b88d0ee4181d8b62d62952900f83b0fe3b8d72ae56c418a610a1acb70a723c4349fa366581e4a71122343f8771ae3988d9270e64c44786596e5889526e21ca90b726c4dc5289a8a90a710d1e4a50b61c43453707326c4aa8a096a882653530c40c65922206434830911452a4ad0489a221a81ab215a15265a72043a8a2b49b8852a40b0a8a3285510a21ca92ae56c2b95932652c628490e23c84329a5d4b49920a912c6493f0a919229c9589f1a2224508c530620c42a1a84821a3987b2b264caa94d2965149c89f5cc958d11069485486b1368d8329432dccf1091462dcbd))
(k 9 41 0x1572753509c9494d4ac89b1323454531a5a45252d096a8ab7847aca26a2442654535423c9509c942104308ad0ce2ea4e43c899274a713925a354c493b25cc327e2a50314a518690ee2145b8a299e24e4cc2f93b27236c899572ce4a4ad94b0e628c9f861858a5a534328478968a493a4fca69572be52cba962564509450c3354434939450f652caf92214eb69434d44e4a50a35a44b4370ae1aa4b93110a0a94d428ab096514a96849c9d4e4a68d52b467a066588185084ca12049d0332ca90aa21ca48a112a1cc428232e21c42b88927ca989b13f2125844299e21a5b8849a230c0ad2e221d3507930c4d88540cd08d1274435870a92954523623c515291355d4ac84ea9a648594cb9432ce6149f92911aa288693233cb68452e21b632989272312969ae0854243887512a35461959262534ba854ad24d4bd12d0c32745e47314e13a4d84ea5625ac4886ad226a36c898774dc1869c9aa13a6498a05dcc314e26c9d31655c8999b29a4fc9994b276625612565a4ac965152519672da5bc2923156128e9688528614528d3105f1271fc8984b29a1cc44c3a96d30c1949110614e1b93918a26a2b42593929a244398c51dc4b44e92e15c5248f32c15aa29a28184096e044d2d11e4c44c8c92864ac1a84f152518972b23444c53910a81a6e212a9825a3627249c2b88318a634ca9752e25bcb29452664ecb49672da50c428893544b4bd064a064b4cf0b735d51013e9c84c8414d46298625425a61ae615c13a4f90e122448a4a1a518830ee1864d84f94a1ec5846593526e54c2b90d10e264ac89f14a1dc4794e4c44285497a33d55)))))
(br 132
(br 103
(br 134
(k 9 28 0x9d13720e4d83b90a5bc26ccd10e1a6538812d651c3183188119a26634ca928e1ae538578710ba484a692924a2242793624a6485ad5326426c21cd32de51c4c8d65b86486310a52817359d592a4a28cd0da5349f91b13a4cc1365786d23621cc91cc1ec429a214d28a4ccb72ee62c2f857a765bc3185793659c3384c8e616e6b94720e324db0d324a24a54a262ca3343592910e29ca483a95e5e4ad93311a16e3683f28e2644d8811a2274830ae8a5152578d328e5bc319131064f814caf0e62a4418a711a46c3351325c09b20c4dc972dc468538b72642dd130d614a3989f09b41cc50992663b8692d65bca90ea1c43e88116e6dcd194d2ba1ac6282b2b995d0d21d4db9a314e2dcaf25c2a58314227c419130c665894986354b72a6684618750960c22e97f32e59c294970b9996256a983ba4a408959672eab58a29a21426682dd4519654865ab60855cc96ab228a438c38a2b6e8d84284296e30cba9251061d4d70872666a83b8b2ada3546184e90e25cba820b2e46d470851aa32ca3a6e16d5946592b15e9f89b84f87315e4e992021c9d594579712b2534669950c2b68752ea27c928a533216e698428a522461a922ca35c6a87d11226c494712ea174578c9234bb)
(k 9 26 0x15b0b53062042ec41a4a354594838c62b24c8ad4ac3994d25a32c14d2d54916e56cc199d2523149d95d0c32bc60ccb02b5250f64099718a32d2d48413d332e60bb565130a293725a44c9994d2b64f94915e2dcd309f93e44cc916f29225cbc96d30a4dc6989d3342ed4704294756c4f8b714a25a5791b2da29cae9495cc048b732c839373060fe21d130cb16e4dcc191313e25c538c626e9589284294a4d8ad8f60a515ea49a62524b4544d348414a34d2527e5a8428cb1a66a819435a92494949831a64dc54d2110e51d4519d2362d44097920e2726b4c699d14a2645aa922522924dc850870bb1924d9021928385d96e928958852924fc999ad069a8ae29955b44948393b15e2b49c8d3292ae82999624a898658d33543d2a444c276959612b65242d5371452bc8391b11a28a4eaa6167684a4a6615e2e8ad9492aea38524b520e2b4a514532c514194b2aa644c54c448a512e6a95215b20c28e96aa64cc3a9792ca5442952b60c30a13a6a8831475948d8712ec2ed4524255c9d87b1532bc274a511326e659495742ea514b689113e294b2aa64ccc912b26e51cab93b0ba5246590730cd1077050a264b41fd5327655c9596e2ae4d8cb1253242d4650b51cc2a4528c38a49212f234464a8a328658ae332ad86b83b9321c4ae89b274488adaae0b51cc3595d122a88999531ae9484ea560a4aa62996e578494b515e4f83989b1122346589113a1a21323b86511226c659d725c830cd24a2944d98a16a09e16cb70ce1363983998a1ae218631968385088108e2a4a385f11a24439833ace41c4f89b34cdb))
(br 98
(k 9 32 0x2dc2449f28c4195e1ae399132a618c4385b81fd0d434519250e250c3394b4aca4864b5606b4341b1651294349292d2365243c8872ae5b84a8c92f255c488652a22185d12e5784352905d514a192d24a26d2109f18c179861124fc4894a04f95e1bca310e18c3987f2a63b86197a1ae30c328c910618c3b89f29c0925bade09f0a612925a869272f6c193912e46caf3265cc258658e620c899530c62f55b04f8d719254caf4cca384cd5325659c1f843a8e5748d98512256c6a92126e4fc5954912e14729220cb72942148d1922e628ccb0e61aa09a25ac19464ac5b93714e52c6483f94213c3484e95e26660ccb05bb1e28ca4a4213332c650b727e898489364f82e652ca3a5226eb8873574142928948deb285089b96eb48a3a360925297514b28e4dcb698d32a294ba8b2b125c4a1a1a173434ae9375245246a96d2a246c618ba1942dc4489b0854ac508490e64dc54c9f9711745cd4908346c2dd850ca2954512921a1bc26c5b94646c329922a24a4d597327e1745292528a194a488948417c4196b1ae1cc538a319213e4cc7732c644645470b254c5b8a135228ac2842912194224d51755252d2f4bb10d09f1125d88d031a1a4844a90a13e348b2a5614626c4195e12a4c9572760995ac4a8572362743a8a732cc10524a98691821fc4487312a2849b93b27e55c41d5b12e61433a1a3b83b932234434c30928a496e15c328c15949995b16a1dc468da1969093933416ab08a30850d616ea39512ba5dc468c32b616e5a96705725c515075b4292b292916a9593b0b52442144c8952925bc9d84b93a59c3486f0ea324468c32a256d570949360ee5189910a324469ae28a1ae928cd20e3989492122641c65013ccd266869290ca1cc8999613230a4e92912a0ec4895d21a50851c4b8ee1cc838cb2560cab79212b64cca517a6d8514bd10759415e25d5d4a4eb)
(br 93
(br 79
(k 9 27 0x32c5e84d9923549f96125617a3249395d1962dc3a897112292d28a493ab28a99251dc324429422a63553926e33a4dcb68811655145b85a16e6754d0b5959594649832420a44887726e0b4514a11965ec9cb561655258f137196112a9868b3a1a2ac8c5b1e1a2648969595944852d19667c2796d3261dd0d2be62c5e8939a64dc75b2e28653561125356a88a1a7e2ba9c8869675240e6a492126ebbab62ea16e4dd430494c3146a8a9264c2dd530d216ec18cb2725154b07709714649cafab26843446b18363c2f8c914230421a9391e32c4d93716e8983445b468a1a274ce9394b4a89370bd53421ab2a926ec5356112d32e5a86994a0b3aca1ac2b9a25e45396110d534a88d335416d2ce86961344dda8a28621454d610c326c65cd30f218651a4a18253459d452a24e4b095d60c21c51849ca32c254450949344478ee2a64b443a7e18f60cc595311e58468a26a385b89d19634c30c790e221c608732bc11244cc10c160c14d9714e2923187d0c134cac86086314e9f84094206512e564a594332c4485314618c9c9492941ac3193654c5a80ca86996564a88a73721549c88528e54cc90c1a5a5bcac95116516ea293916a5d4a988d0ea688731252f65d4b69672a66e4c79592a2514494868a328644c35a5a4e4d514d05f0e6a289b2f53303e85e9126142f4cb35457c6090a28e3a95112d4e432cada9609685a6a9614dc2144cccb0e228c2f55d2725284356526c56c3453329628c618cb4fc54d2114b2ca57d2b0b719657832d0d1a62f4214d125613ca114d2c252c6a8a9aca2ce9f92b2d4594bd96b29617aa9857a562d69f9a11654cc4cdb928e92814d6510e2dc9393728e63c51865a2621ad58d132423c3b8b712e4cca392d51529)
(br 97
(k 8 21 0x974b45093724ea38d50890ca539591ae21a4fc4daa629c28cad09b4fc2148924ea38204afae6478949ae10e5781e4851aa30451886a7e2b44fd4312d4dd59021d7351cd4889524434ce844a5a35c578a3a922e97a02c90a2842091b14635547684106538439ae434d49492de1744e871342958429472ca3346a96e14e648215670a9a925ec8691e2b25789b9922a68d8a39790ba1d45787f0e221c9b8a319a25c6492d2dc106428b73542921da4e68850c9293f2a62049597a5cc869a116e614968c948417a2eaa4961544b99130ca1aa5250d025d0d1924e4438d52145393f0e23042c2a48ea35c89aca0973545957515a968a896a4ad8f)
(br 55
(k 9 23 0x2ca2749c959149514968cd9923545248715b4a4529371452dc24ab2863d5b09b51d2d2ba5344cccb08f25a1ae318a114613c538cb1dc51d371a614e5d44183f2b225c928a119623d430c119621c478b75154d18d6532a28c182318ee102668870c15d4274753365142a4a51422e665a9205d2a49488708634c9b94d10657a1a11e26e2864b8d7434524d31494e4a28b72522bd6b12d0855cc9b89b27e1dc4dca49462526999528a5d5210810b2a9a29a5b97315e5d456d2d24a5ac59d454345353717351c9cb061211a632c6493908a31e3293f2a44d8d515a535510d315e20ca194914263c86a560a39060974a51326ec18a315f46c57496a861254a5651362265448d8665142f6a8945236908b3833192564c7ab628a6cc645432b29581994314aa48a89434fc3244a55916e63cba9491a651ca18775cc25c448d716e594c783b01b1dc56a663164fc4394928651450c4f0761948d8d52b63ac21c2794320c544d710d10d10aa39492b65645288316e49c6ba6611226c518872923ac428e61ae698c6286514949bb35251c868578ee64ca489386334c59d730b38d7544b98a32ee43452a562a212eb3a7eb597a17a32c4091b2e651c948509432dc2dc4d894a4e5185485e87725cd50ad15e328439a61493664849c9515ec519930ca4a457c771a6478284b744c11b655492264a44e9ab10d5946a9731d4d1)
(br 67
(k 9 29 0x51cbd2c225aac94d3260ea635210d228ed093928a2b6584a985d28a2945ba9215a428a4a9632435c6a8bd24230842886b0a484b0b0611225ad09a21aa1aa6890d14a514c18c927450c4789d27e15a5295e2ce584a197727e46ca58495531aa17aa68b08dba7e969390549062bca49a21ae38ab630e4daca0a923c538a51aa09e5b9a64ad6533a234489752da3243287311e56cae86dc4784b8ca5e8d154c28c9d1834dc0eea4ac22a629cd30a946c6f4a28cd9526a9391491a654c40a4233a4854d08d0e634c4e8c92bc224ad05e9436145192b16a5958f5444b42949f9472f4569391a289868452a1a5acb38b715a21a6a91b28a06351c429432260cc398549aea988d97b4845158307728644c9c9212ba59cc19a228e9f8a9abe2bc95ae61491aa5e90d2e61922f58f15a173434a8a422cab08b294d2e69f9391495142dc4086516a514d10bd10a1a24e87717329c328d31526ec4185e8a922425d6115aa3af22b66842f4832422d415c4b4833442f4344574dcb09450a74ac4aca996b52c15d7319216eaf88d8d30e2344568832bc10adb8c90bd57c2f48328a0e646caf59432410a538a991e3525b842a1a0ca9f8d515a5ea4a11e106869612ce25ca39731ae12c6893944d29)
(k 8 25 0xb28771a22b454aa63ac29d271421a25b5512422da65863c0c5516dc544545535a454c8917b674348a9aca1e411eb48ee35e8d8332f4584585512a6c1814c31aa617a3bae61d61dc6b93924246ca292521a5cca33262a64848687f31e6981dd4d1a613c6595f2f636e92a261610635cc2f46309e3b8a91aac79432968697107728c17abdafe21a68945031ae66b85494e316a98ad1360b63443599714657c56973286c98b692e9984d965292274549cb4ac2a25e87725a5944e8a51534344cca90494acaf0d7031a56a996d27210ca38d78972da57ca6ae66ac35cd331e153535131254dc2daa98831aa594a69732c2274a28d34b463c899464cc59428c4d8ae0bd5344d8bfa9635cca8d54ccae8a6b420d65749290629a578a9ab22a69b8b09854b45956b0d551d0d0d326644ccb0b9a8a5344b53748529)))))
(br 117
(k 2 1 0x4493f)
(br 102
(k 6 23 0x2dcdb3365b96e6d9531a22252d0a52a4bc8a4a9a1964a8c915a0aa929752b24e5332364dc478b514734c95921)
(br 97
(k 8 22 0xa69aa514ba925305a526e09692515a5e96113e608c649c9c96f2861a62f48f13f55c5195d0f22844345753708552c8936cc126e2b432a9a6540a734c9514627cd5053a56a28868a31fc2145392e51c1aa60a5a0db2849696a13a2b49b8a316c2d43053b4fc4ec9ba421426884f88515929cbd10d28a6585e8db13e14e56443aca4fc6487116a92829c38a56584d58b994b085564a993f11a2f50d09593a585831975ac1822f44e89711a86951272d88a69592563284e4ac9852da95a8a28a5a89fa5a0752dca68bd4dc1ac6d9830fe2b45aa4a13e5142c8db2b2494c92bd29)
(br 148
(k 9 35 0x2de1b6514c92562342bd0d24a0c14346b9672a24ecd988512e53aca6846892d32a514ac94711a14e5289f95a21a6da663544fc9993b30651cbd0af1ae29d530db28e4949588d142354688a517a2b4830bd153304468a51a2318434b29825146a8a109f4ac529a61a610a958bd136196578971a21ec4ccdb2dc20c4ccb71922349289f0959426986d98234454cbd1d411e6589996714e23452907306564a895328a4dc959252bc4b865982354698ad0d318c2bc9b0db20c7f0429b689835c9d0bd534a286da562bc9296a1963243e89b16a4ac284d70f623c4b88d13e1826d91b0db1fc52827ccb1ae2d435cb711a494608d32bc29cd50db26e3544688128e1b6649a20e65e94614212a434369130ee26c5196b26e5b94b27e2f4a38971a22bc6490e02a96e608cb9832264ccad8c10b72ee44cadae65e852a961829384dcaf254675471332264b85b9021cc4680ca5e8af3044ed0d0e6548868db13e4cc5487341c25c41caf1fc2dd1b1610af3049287b13b2a69b86d94726ca59452424fc4b87323c2763494e1525185342dd0d2424fc958a90a9256ce97a4dcb085b0aa1a43a95d1466b85e8db14a1cc5193728e4fc5389f2763b84285b97a35c4b94727e5152d0428af28e1a69289b2dc29ca31251542d8452964fc4b94514535ca10851464e813e2bcd32f45489d145304899611464944b93f2b40572f46090710646cb98a910d29cd315d51c3485391e21a3588694a0b734c5195a1dca587f0e62744b93f3542bc2553f133274278831332f4c18d318512e514408c12f236c51a4224a5b8c18db44c484c1a6e658a995d27e664b4832d6108a5645744bb8a5442dd9d614214548aa17a328ae8e22542bc44cb720e2969589d2ce5449faca256a28d534414a698a39523445195b08f27c2f4a70811fc3993f2962745689721c89)
(k 8 30 0x16ea49b62b6524cb1a612d304a693b292244508a509e69945296174112698a32dc4c8609ae1e4468a512e5382dc6d99614a3789b24a224468d31825786d86994e30851a8e868538db98228d3f0af0db2a41435144e94d15e52c52996538b72b24e4c9060a5a4e4698ea06592d36caf1cc2dd1b04496e52ca39592a24e4a287312e32cd515a21a0de6b97a0a9182658970db2dc2789b20e254538938c644ca991b15a28c698bd1ec4fc5792d146224938869b644cac951272494a98d51a60b72748da922b47f04b8d716e1fc9388515e609432b229492873236354548d317a5a8b394520e6b4c596f2a6054996a2a1a46c3187511a204a389b1aa2b4d14ccae887))))))))
(br 134
(br 148
(br 144
(k 8 27 0x2ed4d27e4dce294b162154d88a70ca2b26d8cf1732142aa2bc851922c4ca98667466c951bd15e6282746489519e619b33262f4ad8a51aebb9a314b0af2ecb792d60c2f45254b2e6938b98bb14d49cc19a332c5541cca50cb2bc6795214d5ccbd8c92d6146a59b91496ac30d7715b4b42f462a6e1869f9820af2942bc5d95919e5755518a61c182b688931296aa615360c398c318233c4a9594ec13a2a45cd2d176ca9a515561441c548a34fc609270954ecd3)
(br 150
(k 9 24 0x17aa98c31465845653f1532ca678e2a662926589989fb62688ac8a933cbb89f1622f4538c319660d3b0d1654bd96716928c30c2a4999969f8a995914630cbb995332a495e266112a493b6742ba9d99131a5ecb796b2da59c28d3f19354cb48a90b39765dcb996f1534fd891776742bca9ac2c285e84190a33ca98b71890b41acc30791c4714d108f10a548d2b9a56427595332a3828caf2924cc6d9470ce2da9f82790a26e2bccb362628b08618af2ee1146590a59c14eaaa6e26e6283156156c5b57b1535a40b4229775245dc61a7e0c3214628892ee5a45ba8e15330a32947065224a497a654c105b4a351c4dc68aa64fc9985d9ae2663985198610a538a10688b5ae649c9b9762a49713322660cd4854a6e658ae899aa6b0854a7665cd50318852ce36d5515554c389971533445b55b15556426c51a662e6938a4ac22265dd651373545cca99330a52a66c55d15b0755856f2b20a51524495914e5b4d50b10812dcdb13733d3b0a31ae29c999494fcd3)
(k 9 27 0x5e8aa9536c44fccb16d5cc4b9312be4cc4fc594af52cec852c212da6359d14b2aa4e85e9653065cca999524e44c988cb2bec4852caf58432c4e93f51c254c9064aee16149c5192b52c998b98a5a6660cb092b2b6c786d9a61a69b8b0a7e1552ec3595f37223cca93f12a2e4b08a31aab6852d6530a51c9b93f32a26c698d51fc2753112730a6546496d1961064f8630f635c594d51865384287b18636c6489d54c2ed133042ca6885e9aa5082bcb731414b37a57857a7e44c36cc4b0e428b78e21541d555052555625990db2ca4fc6497b0c32e65d931226d885ad6569410e2ec851e41c4a4b2a2921c4525650ce62851cbb19232c8d0db1650835dc6596931498999226a68248af2c419c95027c790c24293f2a6524469990ea5ac172428811854ec659316c41059d01e0851e45102890a1a8b78e22c410a2c483aca29c3a88719614c508af2542dea6b2a10a2bcb397732a5b4aa94929ac484a8b966cd30c51922ec428cf04297618a5796e0d72bd070fa1a63445799652863d9b0d329668ca98c311a6546291329a51c2bcc961436c658a55cc58834d8517619c750104cb2ec510cb5bc39e30c5db0a61ca396f5543e9495842f669857aa652c10aa9a7e60c9d8a9b122f6418699254cc51976694408cf1ae1fc6887d12e26c4488f09228c1e48724a2c56113b0da4cc3b86f10e664b294b0774fcd50538890ee284d50b42bc9503b95e4cc34d27332254a4aaa0d121434c8f20e2c4648cb0cb1ec5189523419e9d9331ae54c65a2651c08f0fe659aa624a486a8922e5952a55d)))
(br 153
(br 176
(k 9 30 0x9aaa69aa92284539272064e9c510a5945885b9991ae324a999b1b6608a51aa0c1325250d56ecce8a49472a6d289a94b5e432c2ed352442bd7103d8b71b64e9a1162144608a533204c93a93aca494bc96f1aa6c45e4cc8f2ca8b4a260bb19e2925b4af16e9a8d52b652ca98a4b1629c51d2733a214a90578d528654cc197f14eb48b1554176609970db32c3c93f10a57cc19792262f2ba8939a62da578b6a06226d68a4ae2664655691aa19aaab1a0ca9765ecba8d320646c4299734a5e46a93f5dcc19532aa5c55d0db32a0c91273146d979206ae9551324d49d162594b6a9a1531bf304b899d336534649773164fd492ba292c89b90ea29a62997306354aa9794ec2949a94327e214b48a10e23444c8cf29a60c4fc5099227ebc8cd96716760caf0a30af1425b89905d992608b290a16e305475cc0a91e43199e65caa94914a2dc7b09f0548cd2744b8d31823d83d99e0f63f8a317619d26abc89131a0832ec9d10a2e6ae94b0a9335830bb16e278648a4982b78594a92ea61ca4a7e658698c11a329c668d736e13e67833cc94fd3b0cf09d32468857aca2445294914232c182b799a1442dc338d134cdb0bb09f32ca493f0c621460865a8e10626ccf2762926d98a0324a69965796f0de204508f25545d93f1a2176a38cd1123143193b33626c09f2ed271a225ca30cb112245a114721413a339b615e83a06a28b88ae96904c82119aa29132da9a8c13523422dd4916929235cb797b31a6b4898a32ba56ccd95536c26a50c995c49d1492aa5ecae96f2b64fcd898d1a62ec588a294916e2ca56c5b2a462b4a28a28a4c95d2b6304698b728636c710699aea9854d654ed2d)
(k 8 21 0x5285799e34cc514e19aaa8b915e24e54860ada324554cf17770c33d3f15562c24a4d94a0a970cb68a55746944d9714eda916d18a34c609252ea70c215550db63cd6852a6a7345898b4b459d4519616e36c5c82dd45304b484d9822c49d2ba2946317a3245b5ad09d3349a85d0632762c45c8bd28e32c578c95d45dc5299e0c149d251c316d12e27cc11964945e98a192294a3a7e2da574baa9ab984d4cf03395e4e9ad08534cb48698c619eba93f0cd324b884f8cf534324910a73045c8bd0698cb334b141c2741622f4a288518c8198233428c1944d8bd18cdd8852963242793e34c304af09f29c59d1b07735c5b46699e24e65829c9f09e1748d8cf14635c331a954c15e14693ae613c4089b077152224649453762bc6505cd270d62bc279bb63dc710634c198d71bb54c26ca72dcbb))
(br 103
(br 183
(k 8 30 0x1ae968b130ea988d1591b45489f12d494bb8658e612e898929a65d89509690a5c8269650ea5e49d8d112a2c4710ce29c34cc30c31ec242a987b2f64ad1b19231414a9696529a514348db1921dc4693b1863144a8a7152308368a295234ca485da5a4841dc8318a30c448691b62e4648a70ce1ec9d93a09d30c588b72e6838176b09731a265c399672ae2c44a8a120e658a294e1ec6d8c517230c1dc831a64ec33a061453249914318a20c4b45154954c0ee96a4a60c265130992845250704d87b2623b94e1628184a9a613b2dc8990719c1ec2e88530c29258a3616e2644d95216e64854cb716259c928892065d99a2361124eca18994b4d5)
(k 9 26 0x9d8af0d309b5cc51c98aae60c4fd3b3345a454d494b42a69695d29a4ec9f957172ac8c2b262b24eca989f292908524d32da62c4d95330664c5253b41c16e6692115352456c992d219c89af213f574a1996196276969490cb4c434d7915525451d2507b09a13a6597912a485950d344c9a89b2a45854508530c30c588db17227d030af13151c4d52d17232454d790a199655c92ab22a6a28548a2a8e4b5730908a556ca28b91c4226968af0894943699a25a8186684f9526a49a88d112534bc8aca4a26c9094513aa485ac69a7e2daa98c92565149a8b746cbb02eca390e969352f24c46194d354286a492b1a240c898a499641c19641c4096b28e36cd29b73264e91b0a99a65b89b8b72ec3625d8a23154505245da8aa18da6142bc508129a6ac87b09e2241288d312a28584278a2ab2658ca0925d9570ce18c4dc5d89b10e4291b16e54c2a642aba2628984285ba8a59c3d9a61324a8b12a42ec989aa16e4dca49474943541e49b96e36ce899334a1a4176368b712e29ca198909b2bca905496e3d852a0611430825ca92742dc670d530c55c3994314a29c548b7136184b488326e4c8a2a360818eeb093b14235c5b9132ae51c539430c25a46199615b6657118a968819132a6262b983c9a61369f8acaba1329285b91216ecc83eae2175264a28ac8632e65b9535843484d8a996e6495506d0996645ad6917356c9d87716940ca983e8c2a485b8d31b1555350958f24d4649251424fccc8a216e16159d49099564928c926ea18a49591b62549a9712f22bab386314530c3e97b2aa1375656916932429d2518a2c5070b70ce1eca992b1495851b0856142923d8871624fcae8732aa4d44a8aea4a264a9054d592dc5497114236c5149f99928651cb98a11862a4d49324dc5ed6930a46d2d33565))
(br 163
(br 93
(k 9 31 0x26c5cc3690a1022250308f21c28ca71752da4f8ba97a0c50fa6093f23620c439772ba3b8bb9522ba0f24fc89186ac8bab0a65c688da244818792da214548ab9cd28c4e8c515920c5cd6b17730426c618c2199525b918b186b291b15956c2ea10e5e84399aac89118a46c40cd530a30c6086154c59cad97b32e624b686113a31460ad260c31543018cdda064945399b2a60965b8c31534dd590c36244e8c105d24a30b422b22b6cc96d13a59460ae29682aa56d2d5ccbd88329650c0c95a4ac8b48c15d4ab853146244324a912d714595255ccad8a7524c284494929656d5d155344c1a4e040cc51735dc9291b172609272b656549534665130bca4a55454d2d14632cab9652064dc9fa8a05d19abaa6a11e1651465eca68d52b25143189765c7718340c2e4c314521c2f8b286696e2eaac8669966e4b89c532a2d29a92513e5345e8d50ba9690eeb299b29a15427c852f22e4548d53042aeba96f514635a15cc514514bd192354530a91455949a85d09d3346a9a22b21a2a184e986182898b92929b861830c9b2868194e9886281b50327e5ccba8c502b96b2e65188f32441866d7362c32d4b51427cb704fa6a2dc4fc65a8a54c6197318a63466d752aa2e6c48cda9a152d09572bab4832454a8a92889a3626a6a830665a8a3146a94b0625d4c1092a6242859cb9a0646cad91328654d6510356433256cbbaea324b595323662c4295952422626c438a32d618cac9652e63b94308f54c30d3f14259c214a499911e32c3b94b26221c9714929c21c9a8c32b2314ae82d2aa51440847a62818ab85394240cc909d162284d133561)
(k 8 25 0x28c588a496e23c17a59cb6a9255c42840a5a54cb4982262688418ee5cc4d8851121dc4893a1543c83144c493986ba9825a4a99131495746a52d36c1e460a8a3245c85b95225a162658c327c12e49c8985bcc130cb126a5544892d09f25ab48584a357464847972514548bd40c1822c4618b75850712d19612e8186652d30c8389f12a354a68bd56410740ccd17a5148702ea42945594658cd304178871462249695d16149cac9571420ba9122544089f0c126c224ac94661866b0a2e42b8c540c418328892f426aba89226430859142294648551125c4428812b225c588b940c4187913e2f460a0e24e62ca91031dca7))
(k 9 31 0x4849691310e63cd78a527cc596d1062bc3b84f0835ec12d3f09fab221d672ee2d6ab81dd3124a684419ae08559d53090b0a102564909a25dd370892baa68344b9a5a5c8b598224a5342bd5d19a46c388a5089304508cb32409f17a939772ae13e31ae625c4199328654cb3a921a24c463ca693118c535590336dc34c9f050c2f25a55caa94d11e34d271ae2bc7909f64c50c6b89e14d58496a260a644cc90d128c262c19611dc31e518d35cc50c49d7b13e1dcc99b72ae12c19a920b4a5a52559226a996e11e10a6096717a564224b997518f50d2114210e49ca914d3063b855d312ee49c5b99a2ba2b2a6aaa24e5652d1272c218c5ed7752434c5ccc19121948983ba426b821c57a861dcb29772ae53455d314dc6f0579920cb594c386727e214579c52ae2f4488d729a27d49083ab65dc286ad99636c3396f30e46c8996d1aa6a55d13b13b2e6a49772265b456d615d4524b28bbb12929351494b407712e2dd611ae41c9d16122496a8a2da16e28d6116527c508a5206292ab92b12214956c9a9972daba8c93064c8b29215a420c60972053565132c1891336354c69692de24e92ac21451b655cb5ae6a48b0a0654c89af217919225aa49b317a354bb0bb25c4d9a30b950ca986b9495141065b95e44c8731456419729aad9031125d8a315e31656c771a754c6b8a49a65641953b5841591dca18b9614614894844ed070832c427cc9a624ac50c9b0f65382de1149fa924d4c28d52264dcd88e49922492529a386969712d228a308b0af2574c3)))))
(br 153
(k 0 0 0x0)
(br 76
(k 0 0 0x0)
(br 144
(br 148
(br 150
(k 8 28 0xb38608bd564b58a526c2ecd13125a4ae8c554c5557709b68c624a92f62ce5a8a98e61ae29cd49a6292a682dd6b1a62bcb498918229ca697f346518d4a7e2d654cbd95d362664c899d36a5a4b38aa94d2ba664da99d176ac830d49312674b38af332644a6a8a4fd73069ad6cb81756b15d5dcb99672d25349fb0a28a6842958532e69cb99a92d210a2bcb6ab2342a88a931e28abb95d2b41675ad4516e65cae9693525dcb9b064ec534614d31762a45b4c133262cb78c2b265cc5dcb68756742da5bd9735664c6899f16f6a4d89993225fcc59672f6e28c298f4fc4ec5aaa618ab49490b55645255556c176b585b8a534c6d85a9514ec28da532a5eca49890d49992d6654d2ada625530b6aa630469ab2276d88c28db31660c6596f2f64ec6b8bb67408a408d106f27c5b8550ea36c9d9863062ecdd8c331537)
(br 162
(k 9 25 0x528af1950ba218c116f2245694b0ba658b716b2e62b5a309e1732bcdb08931414618528d7311a2b45b84f32c77041c6f0f630ccb29cbb81886658d2a2ce8c52ba5eaaa2e69f8b98b9a0ea9854d556442e6aaada46c9d815ec286b5cca88688ae9a60bd2bcbb1d61a654b3a1763ad6f1392762f4c50bb2e6b682b851b3a34ca70b71fc304579b629a52cae9510bb2349d0579b617a698eb1592ec5cdab29460c2a4bb14a274ca8a735652cb7aaa95854d3b1a62ecaa94d2361dccf0c316e0c15641bcac88170c5acd10fe2d65b8a90850f42ceaca4e35652b2a36c57c26cc16fc12a1a4c11922bc6acdb33a344430bb0af3043499d10a27c6d9120329825d8b51d62a4529b73125e8b38c5ad62ce6995f7143244e98714a36c3f84e96a3ad6f173186e4838a608c916e294a315e3aca98bd0b9ace6ecc292b04935cbb92714a5d8a994e3b84284295e32ccf0b58952aa28c5c99d654084bd1b63241e8a53142ce5d8acae61126d82155318c35c8db4614e658eb11b33c46dc517549)
(k 9 26 0x29649cbb9b92562a6b9ab6c196a52ca99cf3626240f835072124d287598a29d3b0b52f44ac5694a2a6c38c7a0e59c5bd4914b46c2b45a9533620d4d299554415ec28a50af2765b8ad9b6654b390705daa261d4905da928d8a99952a446ccf1852924dccb2146749593b1763ac615bd2f249c4e8c5052b0a314438bb1d62155b2369c836c438cf0db30c4f860aa62a45a82192b2d636cad89f2bd4b1935b4ae8a998a17ac38c78cb34c28ceb0bb1960f25385d9522142bc9d02e9626d8564af30c6789f18a3ad39021996af85785cccb4e4c3857b5620c678eb0bb64c7713916d2ba659733726aca5b061a633cc18c305d5cd77033a57ae6a59a332660c609530af5b4699872de3ac93b2a3065dc93aa20c312e2bc3d89f18a1864d87712712c5bc6db0e0fe9583f8caa965d8b6aa22f4c10a995ece857aee2de758b9aba2a269a92aa82f4951b629430c850af29c34c7f13a0c793a57ada182628cf0af23623c5698f1a6544408554bd2dec685e982136ae98513a5d835caf2b227ca98811b66acb789719e8385e9d615b2bd270af0aa634428698e64fc214c52ba52cd19270af30c34dab15b3accb0b72b234c678b69912f45c9272d416eb98db1a63ac659272de204a9b2a2361a75bcc39ab322b996715e6545ec6d91b19e6ad3f31a1b633cbda5632abb83faaa34a6fc658cf68cad826d5515e41d531552f656c95861ab241864d7b34c2ce69829b0e46cadaba18a758bb8608655bd275254d)))
(br 168
(br 103
(k 8 26 0xa985ba925bc538d72cea98c1aae0ba41a8a28a9d85a89518aae895aaa4d4276525535d420ca1a9a0832bda307b19c2a4a492b0ee55c2ec57aa692846c54aa63989a8968b52ecc3057953276ab99d0b94b4254b514b1742bc490af27c4ecc913b2a65484191b08618c3989b346324772b4494b59452563441cc7b1066d8344af26a2545ecc31b646c409960ad11a0ba5c8d132a15a54955514a48a28db5bc15e56a6a2f2a995940c564aa8a2996152929352ba5bd070af26e514319031352ba4dc92a0e2063c85b9034ec2e46727e2ae2dcbb0af46cd3)
(br 98
(k 8 31 0x6b08927cb6aea55c4a85d0c9534428830ee1ccaf2de0b492a8389f29c4d84e85718c41c8713b2c430cbd09736c15cb70c32d429c4f97216ea986d83c8492dcd70c30bd2bd250a19963283b907106408618d746c36c4b5371ae28620cb712d19440cb90cb2bc8d98212b2f4398514bd30ca19770810432f48da9217a9685b95314673427d2b3529288d88d89f2dcaf08149c2dc2149f3042344f8a324e2f4cb0851825c8c49351925acb496d2aa30c5382b8f2524525a90c12e4a992b40cbb)
(br 141
(k 7 18 0xbd13163ca295259c2dc439671e49b85e9a64fcbb169172618c92a61a22a4b496f2ba9585b8b132c16d2ed8f28a68cbd96b2a69685b85dad663cdf96f2b64c46255d192a482a54525631ec284b91a28a234c78cb33a52cb7b421824e95d29a1543a95b22422495)
(k 9 27 0x15e2f42bc9d9860b25a8a1a5a27c23ca929a31e55c9d87725a525530bd186c182492d3440923aa06262564a992515a2a428cbd14e35d351350a336cb793b29a17a6b89f2e44944a8a32766944d50315326a4b45790312a2a4a4aba14e3995529a29acc92734c1594946d8c11714d5372d26649694929a5549d92732c12d29ca30429026b89f91e0c94ad5316b2a669851a060a33245644b25a5542e897344304c792d1852ce15e9b9962c45a8ae97a102b785e8e60e6204a30731461968199225a5c8968a33444949694d28aa993e3053755cbb95d1aec1959021a86cd9b30d14b406d4915e32c2583306525a27463098ad621cd13525b5572ce56423d432ee3069b8a1937614554c12f632a5552b14520432d4d40c27c4fc8f1cc6ec1a84f15e4acab8b12924c4bb95949414e2bd6b1ae28aac98f20c3045792d2e42d68199f2ee2f4d98b10fe27c658d715e1d4c79a63785653733a324cc95529610323cb91032aea992d29a9a8e68479752f41025e90a104298608a34ac1024293a04526cce9971ae534ab92b11e49cba97232e26c29d2b08f6145ea0608f2e53509397a58849d0332417a4948f2bc11e428c931e5649a85d1552e4969a22d4c302045354cc188709b20c318b124e5dccb98513a17a55d2b14327c274c314528c54cd316d28a4ac4f95e0af25a4eb1e28665856cba8b556450d85153524c19771463066193118f25a688a19962de60d2b12b51537068aa6146958cb053524478a995e554204479575acad9272ee4c4772dc514819832a63322f48713516e698b90ae2861cc4d85e90e15c1bcb92da96825cd732c11225a5c902274819860831bc5c8a290e2066984498617a3a8572bc10e5789aa5a30c819451962f4d12b4bb))))
(k 9 34 0xbb24a564c59751ae5dcc18b114e55c50cb5276176418b90b53444f8db0811cc4b4c3095a76564d584089d14e25d2d0832946489f1b65684b45d8c6154c99832ae4ec3395228630c42a0e30e0f64e92d1861c43f85493e36c5da0628a55c968f228a17627d0332c0af554ae98929655c9888111e49ca6b064ed5d1524fc608bd3324b49295511e4c4ac96d50c2ba75b5225a438478bd18a2bc730578de5bcad03b9d6d187b0bb91269813a4b4bbb0a6a4578bd1a65d9973164fc3b87b0af254d714b10a2742593f292624318653442ec831271ae304a696f18b20ccc87307327c664d31624ec758b70f62f4b90969590a5096a6e68aaa4e4629766242f5250d1524b889d1d65349d87b54c0891823b9466d81bc2dc224bd2b4bb1a627ca48aa92d6143d82ec9893f50c6988f13e6585bcbb0ee60d272762c44a94e2a61b61eca68b70b720d3b2ae15a2a6a6b32137564a5931286534ccaaa0b92dd6f24a17b54ca1a9226e14a5695734454d8b14332ccf0b6b1e62cc99ab24e564699490cf54d070b92f61dc6085daa628c318b70f636c9d8cb20e5dd7356c20c518d32ce14d296ad97630c5352d2f254c9f85da924ac1dca68d319e26c9593f4c454d9f0cd6547598b28a8d935)))
(k 7 23 0x27c549351821944d92517259c50d3f08f56cbb1351424493b131524355530bb20654c4395e1ec4948198630e4952b1452ae9c89502dc9b1465d9253462146593b0305532ed4912b274304959121cc25c5b88130c176a48cb1fc16e4da2613e54c529312b61cc4a89b11e32cd1a7e9489581c49594654c5097a25c4a4bb11b2042dc7912932c4a4c32c22249f8b92724d4c5))))))))
(br 148
(br 128
(br 141
(k 7 16 0x51cadaba16730d4931e0f2958771164fc658a90871524244788b2561ec6989554c7185a895952344425471765b43b9491a661c9699e2926b86892b16254c9c9092dc29a968d328e0a92a65e8b52964c46b87919e4249caba27513)
(br 156
(br 105
(k 9 25 0x1c65a8d70e2214468cb155254508a7947146354b11332ec16e4f8cb29aac82d44aab22bdbb0c1aba1adad26e56c21c4a95b4fc2c4ac88d15223c56535344791964b4309091352745788d10a22c548711a21743584f9462546bace0b14ec3f95b2ca4dc9f2dc6b94d0e223ca29bb0b521427d6727e2a496aa616e2ec578a91626785b98f29a1cc59c5890e47cdd9ad15e28c34a5ba7626c468539763444e8a94ac28cc18d10952d428c612122a45d84a99e5683984f85b89551cac8ac9a214727cc797333632d6b1365953514721c5ad370b135c4d56709b33cbd8bb44c1a2518518f21464e8632a616c348870959aa5092d14727634450a2613a5898613513b594b694d1ad53c1ec9506628c578b2b122ca898c4aaa0952745084a95258858b9251428458ab25b89b12608f28a13a3a8952b2284b70a92c45186721221c9f11359c47c478ad0ad15ca28b10fe26c49856a8e19c26c8708759c2dc7114726e26cb38ad2ca969861622a430909344db)
(k 9 30 0x2a45b99e4b49f8973062bc4e94726623c33ca599628c898c518651cc321226aa592d0fa2744788b11a1ec2d4a32262149f8a71872ec5285d823cbb19ec384114e0442985d8fe2b4d504dca330c5395f28e59c338872a62149f8d519e6295b0b71a423c3d99d16e4ac348c50fe588998c315a1264e8532b651c428a322665844c849962d4a295326e61c5192b2b65493e16225a25a588a52dc8f85d9961ec1626795e13b2a53311e1092141cd1f2766a8266b394712e66cc48730c615c6a88d27e6593a28c514ac8750fa234aa8b12a651cb28578b14b4c334416e0b29a8a712e3444e91328e6186711e09b22625c848c52dc7911a2c42dc691161ec186274b7212a988527e3545492a14f2ce62467889aa626c469526b8e308f0c38e610e24c9b959079514aa8950fe256849862942dd331c65784ec8f95b2dc959372c40b74ccaf12a54cd70579a220c5083514a15e6b89310a2b49f84299625ca328e314db))
(k 9 37 0xd113534c2bca321a2f424caf8b119e294a49522cea58c189da9684854909174555591470c32b24f8b75142dc35caf14630ca387736c34c938b710a29c515591465d86189f1766d45dcd116e5f4ca8c2a2651c6989d94733aaa84e9475b4344549620bb60c1d4d34d410a86aca11622660ca79a30e258d3b0fe33c9f9492ce30d2d10d27eac84fc9a8aea764cc1c4a510d5a44cc85146578c528e6dac230a34428eb58c30e62b43f8cf14e17a27c47ca52665d85198a1a6aa843afe8493516717632c9d09d18a45851c458a11264c49995929e5fd5d13b434a595326a8982b4424a59762855d6244249f92e2d62dcb13542dc32425c5b8cb2d216e4a93a594b69b66045381b6a288519e569334ac21d590cb22c32c678c51ae52c53a7e12a58865825cb736c7916710a2c8ae92d14e564418771161e48f0c32668485ba920b74250d1092f47182b50913a4b42e86aa261aa6784f91332c1e55356c6189d2c2969651ae69c10a3152d5fcc6a2663c3588709d4dc8f889a66226b495f19e5ac579872625bca49452565b86592d2c4bb03145e9764acc796360c42884ab22ba8994b2ce22ca489a86192a6d8d71c61b6658a29aa17a9f94651c4246d84291f146284309aa2baa282742486117a6d85e9463544cc4ea1a5249a861a565b81026d90a67828a6d9132dc8689b9474243099125629c9f88d2ce3c86a8db1cc10a4f90917a658435132be54cb5945096a264e97625636cd68c31965249a90d1472f55904a93a30c6d8bd07a194159652aa2b4c08bb12d5a4b134d4d08f9762b42550921a38c6b8971b424e2149f1451069596327e13e368b70795849d9090e355419e429a247c2c45095516e184538e32965e85156b1c6bf89d92b2e66049f8572fec48ae91635cb5)))
(br 132
(br 109
(br 96
(k 9 25 0x4b413ea696a16aa286d0cb254254a2952152428b086d31428a5342b9271866587b2a626c5aafe28a4fd3b16114647862a56153584428a90da4ac90945161224b709f28e30c448515212dc95a3e19628a4f8850ea26c2a53b13b30c514b51455946286109d92e5198124e838a589725a1fc1c8b2a664299528e0b42e94d0aa28cb710218a498cb12a27683865434594a687b22659cad9472da4b48f99b31230c5a8a31961d4bd0a908912e49cb590a54c5b8a29ae1dc9688f0c332c3685e8ea2d45184994b12e54c4787f2fe30c9f93b2561d49512747caf0410c5071594534479260e28f84995e4a84ea8a2a42f64e96729a2bc59d1f095154274a30952d447c7114f4fc254750ba12a62af2152b082d44512651c5b8310e29682d4b98a94b4d48c912a1c4175791b415e30ca997d2564f9611ae3244d8970a92743a8ca9c83289f97a0c2369550931f42a5450bd2dc5a8a2a3e27e27c4349596e2d45488107723c8514531447c5e8a92c2a3847ca94e525)
(k 9 31 0xcf0a90cb0f65b92729a999890c621c2bc972c644ca388f12a20c2dd1f133014ccf2dcaf28e20cad87512a59d5308f41ccd841ca393b0e21dc22c899966799216e1961d4af35c08391e26c578a12a419dad24222c368750fa2546b87710e4343894d0ae6492638c2a4585330972a48f94f27649cb59832bab299b10218cb188b1332dc4ec5722665867aa620c498a98b741c11241ccb0cb2bc3988327c9d1392c24b45083a93947c2dd3b2564fc25d251c63244998609512732c4995e13c95847b0e1863d8578c321c534b707535c4b9470870ee25ca3a4a41c71946314326534b998926652c8504593e26c2268f94f2dc1fca14e49385350763c594534c30ce204c784fa4e5bc5b89e10a30c339272de1f44d8e609d33c8f89f1ec51c5bb020852de959af2421953b0a69132b6b298119e53c9d92e20e4e56108114225c61825c6d314528710c52dc1749b49412130cb72bc29e508b70ee2bc908e329a5182dca107327c4b95209d2dc618c50b719e31492a8a484aa8a935c33c16e6785093a9c91f3445341dd5315e25c6b9452da56cb393f2422a44d94f13f344718654b4b502d4af28e928b29530b547c4388f24e1844584294d089574309392944cc752dc4d844952142618838710ee2244784299e284930b710a2a45a92a16a51c6194616e9d816e9c8fe689a60298b99a65b97f2d64488f0aa204508a93366241ec8708a51c938d708516e4b82bc49a4a4ec939890cc518449862d454ca38c312e16a28cad8670f64ac930934fc938498c235c9d87541c25c2bcb71a424ccb25a314bd))
(br 137
(k 8 29 0x2725d9aa1a25296312a24c4e4cb18a5ccb291f13949c54d5b2be1921522244ea1a5a4ad8c515a2d53b0aca765e84e4cb544434b09391d62d54b0a9196585550b721aa3813e6a9862b6698cb16a3145d96d272564c104985e9a6869892fe22cbd95316a3ac5d93923c51c434c32aa284b291f0d63245181f46aa8e56c4b5530d530c6156732a554b29762d42eceb0c11a63f86093a26e6585eabe26e679395344dc6a96512d434d70c28cf1963445e96d0ca56cca8751522d46ba5a2549b8c54842ba314ca9693225e4b08cf51c659212ca8d83162b4b395b2f42ec6523e1765449c9612aa5744faa62d465cd331e3ac67a8e35c65a4a05ba4a66c468d11aa22ca789d1925dd732de2a4a584531e66c4d9552ce56c3f88d13e4dc5dcd72ec27cc112525c34ca305ccbb2dd470d32aa9da1a3145691b16a4e533)
(br 144
(k 9 36 0xaf9735b55318527c57d970bb314528c91a28f8a9b7218634d9101056d2f28f97a38c6ba8a28c10e61a561533221dc959632f21822e6a9a7e38d1f2de49c5195b13e52d7702dd1b47c718a32f22a4499272c656ca5b562a25359d31e6042b6af99602a56d11b2c6c28b1af232d1f33a5bd4530263ccf0afab6ac830cd49631c628cc89792569f92716e2f2a994b5ac46cb199d3022f4c19731ae4fc46cbb18228c71afe0970d20534c6976b6aa672cb192b2a25e4b732e61c3d96733617646828cbb27c6dc4f99633a6ba8a52cbf9812b238d4f2d20b98bd1a65e4b78cb29a8d95131e49cadb3aae85d8cb4342dd370a59270f6294db98f14656cb196d2a253c2089318a6ac4195f11a2a45a8d32ee54cb9ad6304a2aaa02145a8d315e0f44ba3e344ac96b30c5ad9d29e05396ea995215e53453ab61fc62a8a12b30dab14513730ccb01c54519660cc32be534ad94f152152b593e1962f45ab1e29e575810a99912f25a4a79ab2be56c4589b6945696314623ec998121a294c78a94fc2dc4fd5335c71847c16aa9b265642bc618b72da565a52aa152b185686190a9599d2d6a29690e363c54d5d0cb434b78aeb02534cf41c0bb34c6b8a917a34471a9e30c519912da63c868cf1554dc30d3f0c331454d7f0a699eada5a18a0c34dccb895614c89792a21a4939453464fd3b)
(br 165
(br 67
(k 8 24 0x28a5baa65e8832c2234b2863d530d513abba562369f97628c2dd390da1024f96312a10a12a4785e95e274518498b52b42049f2aa584565390bb3242bd0d10d2dc24cd530c1065d95512a1fc5387b4acb714217a8f8af1924e42eca32c64fc4f9521525145198f33a4dcad8b721a554b08a151c46c4989591f302a98430ce1ec418339866789f84997718646d2b09f97ab58958cf17724c4793f12528a5ec4789b2a4b096718614c6b85baaaa985e8c351c26c548c50fa23cad86915e274368a143430ca695b1aa51c8692ab984ac5193f0832ed392ba2f4d11c617a4aceb)
(k 9 32 0xa384ad2523e584c197b13754c54ca728e28e32c5da8a49cc312b1ec4ac9296e186aa812aa68b9aaa584594bb30c348cb147284368958b709f5845d95e0a3304a389e8689587f0534dc2f54714e102a295b12a1eca98cb57421a9f98f2a6272958869965745d9ae27221a2f45a94651c278971764fc8b0a99262f4928bb13e32c579520a329a5b96b2ce624a38b50c61265d9252f64fc5d032ca326e53d0d2a65753b12b27e758e319e6b97313628caf97f11e30c4b8a72f6236b389f2b653cac98f11b51c998aea6e1534dc4d9953225ccb294529eb58a68ae9aa9f85149b9aa46ca789b12abc85cd5d15eb08a6a720a913e5d85b9ae1733525d93f08516e9595b0b72a66b85b9465e854c5b9768f854d2b27ec7854c6a97a2a42a46314620c4d95f16eb58574bd51c30c7b0b73ad250bb1251269f8cf0f66589282dd3959424d6114625c409772ba2a630cbb8972ba5791f2fe23ca396b29a32d550bd4ec54c9385496135c6583dabe256214538bd1965785b9461ae4b8afad60412bab095518a2553b28e38d0d1e427c2bc869864ec2e87b0af17659ccb1c633cd1057aee35c6a96f14e63c33d5509530c4f97906759c55435d535844ad1f11b57c4b96b11b0c31392dd552be574d11554cc33ccb24e2aaa384bab62b69f8aea6e16e1372bc9f18f59c4296b2e647c1fc958d7236256318c31aa678eb1670d26584992e15526633cb19931425fd2b1834dcb396b12b30c4789712b54c65aee16733c6b9371d63d84fa8e928aaa760c34dca38851aa594b9871a3e13e4595333a5146b829c9f254ad9553061ec5ba9a14232c4a88b1a226c318a910a08f30cbb0a75844b8b2aa62a630cb38975cc32d8f0c1354266658f60a730c5b8a514231427e3695e63c4a95b12e49854c458a30ae5dd2b0f6126618bb35c57ca9ad60a7594938d52fe16e54cc326e1824a9774eca38e34346b))
(br 179
(k 9 29 0x9389ca0e5789b97a618c119c6483396a2d64e8c50c31fc30d0d2662a68d827cd32be1a65a8770d63249c89d1ec4583b8d52ec28a6192e10d1eca710d32c3248699e4b414e47c969812725743589d30c5d8279a6a385acaf0d598647c5ac9714a56ca386594e46c6a933254458bb19e9f895825ccf1962b46086b5645d033cd520e25c27ccb125434565471e44e91b2a4354569392b618618657a561865e85387f4943b86092e0a297aa3861ac24e4ad92b0bd2b630c93abe17a539761868d857a0e2be4585d9521071869f91b29e49c9b89714e658618bd1eca3024e57ad65dc2b8670af4dc4b9532de10a5d9862d630c5d84a9a641ca9abe13ea385d8270d622c3d86310658c968c32e647c2590714a54cd5236174679a238c5141c4508a9192314578b517653c458bd26e1ed2b2c656c8692726633c4cd811960f22d4a688b15e2f53f15349430c51a5a0bb30c9b9391162a55d35c3544b424c1365d9462845a86912aa38a9a3e1469b9270ce2a654849abe5e89d2560519aa5d92518a5ec95869aa61cc3391f14258c4089515a41c4193e324434a70498ad21a344ac92d26e5fd531465acaf10735c3d85d85d98a2244a85a94217a538a38970fe314670f62562ecad11f274274d10d108d96b4e4c0a565849393725a5349286704728c2f49f21a29c3d95e15e2b483881139344c930c2bc6194727e2045389713622c1cca908b0ce498839a615e4fd0d25a27e4ac5495d14e434629aa1a6a689686895a5d99e38c87)
(br 172
(k 9 32 0x17358d2b302544c7aa649cb58929814dce28a8b3a57ca7883a760bb2f46b8c35fc2c6aaac2137354cf28e20e9f892af65b44fd2d12d0c341ccb0e228e14a6aa9a13714f08b224d50922ecbd32a59438841cd32c62ed2b10729ea989b96b2565344ad451961fcb29734944ac5b99eae85d8b720e32ca793b15d4fca38cf13f19e1c54d2c230cc905799e276699530a918b19e32d3b116234bf9631652943f93f29a6a85b9652e65fcbb13b5844dd2d0d535c535470a53245aca9a4a8689b82292563c584c90934fc618354592d43894d4e42ba4ec35cada8a838c90498a7354618810ae25c5796e1fc4ec508c90d32150d1d62ba544ad9652da6589d916322555332f621aa386b8579863ad3f16a1a6434a38c353432ca6937137256ae9550d54341ac970a73ac5a93e19d0b658c648cb2d65b5070af5351f09f98f1164ec6597a4ac5a8752f6554868eb5fc2aa2dca28b524c2565094e51ce094d4e49513f0cb224d1093044a76b58a72ca5144ed5b18f49c15d7f1452ec674a8a4a20e3f8658bb3444ec8b18f2ba9689da9e186b084353725a57d4d04fabe4ec2ed3730e49ca795b4e42eeafa6624a5849c8b71d6a38e18af93e186b19934fca312d052aa641cd52c65ec2d4af14612d272a996e57c6152715d51c24d2535667454d732ca27e106679852be41d5b14751428a9299d2728f8678d55542725789310634c4a8a91d62d65d89b98614eaf8569ae28c594b70892ca6a8c78a299d2a2b597a16e8f94f27e9584dc8fa7e49cc194f28e2dc4957b2b65cd4d1252a653c6a95524e584a692d0bb4fcb996543487)
(k 7 30 0x15d17653c24c8714e2f4b49812c65fcbba56614c7861a4a2aa9b91b24e4b4998a79391864ec2b9252c629c9695f266a288b13b32c27d5b1371070af30d3b29e868ad90d5341372665b84f98616eaf92520e868d10bd5149c91b34c29e2ec6297a1a66886a9394b42ed731163ad471c62b62a4a78eb12a3145387b1c630c9993725c0c25752b28a266548af12e49cad94d26e32cd7)))))))
(br 176
(br 90
(k 0 0 0x0)
(br 156
(k 0 0 0x0)
(br 134
(br 146
(k 7 25 0x2be51ccb18509f9261969998f604c1085176629530cb4d42fa609332be2ecca8c50a954ca3a9216ea59873365f4b595b12e608afa7e44c4cd8b10e33c304d326a54ca4aca0b296b5449a9763142c4cb5dc4fc6994a32429c6994213301795236d5f6042c5772ba27e575531465785458d19e30cdc8db2ca98959)
(k 9 32 0x1d42dd3b2c627c2c4d534c9598729e29ea692718b26632c8510ec19490d552c0a55f0c1aba53cc3887292a38c184389d30e25ca997668849c5096d29e54ca697730221cbb5a42ecc319e32432cc505d8a32a4628c359c16e30a58aba05498f274cb2a6a885d3362ba518932bc11e224d31b43545293f2aa1fca788913628c5388f19e32229c6453f2da49cbb0a32145dd49087314274c18a92ce578c198696833ccb1aa51cc389aa5a52c13b19e5f4ca8752aa4cd5d2dc6889b2a213b544cb0b757cd304eada4b89d8cb28e57ca31471a6618c944c24e34c339b110257c4995319e5ac1946a93b2a44fc8534a5bd5119213b29e5358327e5255d0af604a3a0e29e3364b4a592732cc09071921946286d36c51c9d89f0d8b062341e8c1aca59cd792b2da2565389d9a64281e48990a2281e5650da6f4c696d3425f4a38898ba755a916209f0af17627d4b19611a698beace16261aca44c2e9472d232844c850da1bc2c4af2fa24ca485d7142145941dc7b16515e224c338a4ac6b0bb15e588c29a6d28614b789d9625f5810ba1f4b98cb0fe5b4aa8810654ac4e94d2d20d4a393129224cdb05789d362234b389f594589bd13f29266c5d93b6942dd7d28e5a4b69853143061b649c4b8792aa24c429732d668cbf9771129d8a917629cc7aca186554498b17142e82ea26524b393f4b424c9d82aa9db06674d49a53022a89715e29ca48c1a5a34cb687b31a5182a4af2aa0fa6043d93132ca488d6542c45d8c302907e154358c30ee23c9887d18a5b9070bb25c30ca709308b16249c2788f29e54c3893129a5b88d0ee25cb38c335c34c54829ca924e1f4d7116234478972ce12e4f85b976518a5b4218637898a8e28e41c418c512e59c4b5530de57c6b4c314eb49aa1966498203caa69a95b10a33c6d9492762bd59))
(k 0 0 0x0))))
(br 134
(br 146
(k 9 25 0x4789f0650b10c324c30d5f0b720c3c98f2b61ae2ed330d728cb9b02192b182f57351c65a9610a32c0bc649265346050759c18627c5db025382a236aca0c2bb8b98b12f45389b99654c52d4714b2ee42b06147296b998f332324b196b17354c3397f2ce28c6b97931a899312aa08326662c52c62d372665b8aea924fcbb0bb29c988cf08332c56ca315359caf96309b9071965255115d1969f8c10b728c54d3332a26e98843b06698a98608d752d130bd2dd7311e29c49aa22e64386d2aa4cca488b2f23243289b2b6304bb31e65c83a8e5482ec5b88719eb996b31e624c88619131b633d8126a554214c0aca182658a105e9826042a8d710a29c678ee28e8386d2b25749714b25657c24cc30ee3241e4670c336caa833ac654c2ec1962d88914b5e46996e1a64f84699258cb39522b66789590e12654c2dc2a2ac96354c54cc915d1a4aa95259c27cc3049b026d8a58a8982d28628a59522ca6db329b824c5bb02518609534fcaf)
(br 131
(k 8 27 0x1772a6304b714926632d6f13e38c4dc59d271aa4acc893f3064d44d56930c14934d272565a49fabe26a484a493f21c089525211c61e49593327e4282bd2133c0aa9a633c49a924fd212ce4cca88ce9672149a8659aa5485b9351c632c4b88513e4fc58d3726651859ccb162a38658c48c296257a76ad92b2d64cc6999529e54cb39850aa314679912be294438cea6a0a959d6927e27e429490d295e25c518c336a5e4ce96d30a3152106119ea6b02069a6e30c648c512a67caf14232cb99652d657c5194d16b49cc193b1374ac59d3327e51c6aaba15d0a99514dcaeb3a5544f9b138a549651865249f93b12e1c4a68a328eac85454917a16e4dc9393b256194544850b12dec68a497210ab48a397a608a4b261622ca518c50fe33c4384293e6544b949142c09590855745254d26a294db)
(br 144
(k 6 22 0x5d96b0a730c1dc579b627e65955534524bd0774dcc11521966986da5a21c4fccf0ea27e52830caf5cc52d8114b54cb58772de25cb695b0c153c65a9a44c938d30da2a4969372dc6153b)
(k 9 27 0xbd02a49f10a158932ec8994b09328c3e8950bd2e434c5886912d24c5e84d52d0a667cd132244c5c87d12a52cb709309328e594bb0f652c8f0bd25a5384f85389f11a2c58b17a9d8ae8b92c621c5e96925a1a698835aa60aaa59670a7a5aa38cf20c31eaeabe26e4c4a596711a23c9f8a319e29c5e9ae2e6628e305390a61828d4f26a51c2c4d1039644538e325c26ea598d2aa5b45a5131134b40ee30d511134b4a7a7612644cc0b0a12d60cb495134c5ed2b1472a24dd673041dc4ec2a97326a4c43587324e1d55922638c3f89f27e59caf8c595110627c3f93527e59ccf17a30c589420a4ae613eb48aaabe6095908530ad88519b6095544b113b0a73045d09d30c525c50628a90c52ed733265ecb79812c61829bb1214930420cd32b2968b28a3ad2388d085da5a6a851cad9512aa30a9d95f3049ab2e15930659ca488517669aba1aa20c679a2658e784cdcf5ccb39132ca4fcb182dc57b522343d92b186184594891624c49a8950522e5510a59131b628cb70425086d8cb23c26e4cda90db19649ca988913661432d370c2ae8c2a5610ac882126a4fcb396934c12b2b6b297926a644bf97b2625b4b495e32d990cb15e6486da925541b6a989f0d21bc891063244695e3022d21ae554ca93152c2793f18ad292615e539bf0b735417427c931465d85da261772eca594f12a25d471a61aa0612aa0c2b287f24c2792712e4a8bb08a12a3286a8af11a14427863176204851651a4c309b93f35a1156518a2344e85526251c89b320d53023149328e554b10af0af215670890823544f85956513e52c51b061c4d09bb1a13553735a1aaa3861a7e2eda50db5e498828cbb15410a6aace1aa36d1317716f36cb38452c63544f82a946aa830d4b2ce1743c8b71764c45894e5e8518b13020ee4a8588821b651cb498a2e629cc293a226544bb262658a9893b2aa49825654d))))
(br 144
(br 131
(br 154
(k 9 30 0x9d3265ecc08a709d3445e98657c4588f9b618c23e23cb51ae3986191f1a22f44195f0ee22c4b8db0fe2c4ad0338af09e25cce9860292d4bd1922dc5385b1162a66b9262a471824d1f1b614c3d89fa722c46b89b2ce21c2a4b715e5445dd7b2ba5ac2b42dc618498c34e4294875ccc59671395ec4d86195e152bb85497a09360c45aba1262a4bc9592aa544a289d17a54d6b1c6a78c78db2ce938618ce698a782722a5531b626d4f1532f42b86b34cc793f14e06e1a4499521fcc59c50e62bc528a7a9a16e9c858a4e6993f14e21c6296b12e8f869ace38c5d0932b2694af97d30a59caa96930e544338a9ad64e4cf0698108952d21fc448bd2b42b5672fe544d2aa653422d391c625c6b854cc34fc05b95249aa6b995d46c54cb585795a27c6193f2a21fc29cb513a25c718db4dc3622ba1ed6b0af60c54d1b2f633cc326e09f53c9f8936ac24d7709f57c3b824caf0d2564af94f1121fc528568b527c478971721dc58b0226c4085791615e5b8418c336c24cbd15330621cd198b33625c6d95f35630c8d9ae0734dc9391f27e25d8f1c638833c9d16e2a4af9960458971521fc3b8af53c24c4f9b629c6b8e3236b998f1964fc9b9460aeb062f54f26e47ceb)
(br 162
(k 9 33 0x126214af8a52ba6fccb857a4eb58570e61fc554a72de1dc318a790662c458ac9462bead96315247c5ac314b73ac30cb39a61a659c65a362ba186c089f14a58cc987f1822a4b7a562ce6b8e30d1abe5bcb39a7196678498cf2b60a915b24cd347c674c312b2144ad6f0c330416a8f85b8c3292304d357c56c30d6b6dc30c5783bab69382f4c553c5ac9585b1162a4ad849cb564c33d6327c2f4eb1c6bb81a48907b24c7188519e31403d24d4f30c659591491c61ec6593e55424c4f827cc162461a3e16f66c69a5610a2f48fa4e6d82f4b70732bc1b42a4b729262c4d9a61b64b8498a91ae74c4b8ad21c2dcd11731b62f4df8af1a235cb50c121436cc50b73ac3049f05a97a5cc758890d634c579bf30c33a2b2a495b18a274c99915fcb195530e57c698db2725bcb399e16e33c7595f2b6538e309f1d714d6842e96a2f46884994a2a26d87f05a9264b828916116ce98905b9266086799311b605c70511264e8499a60d288d34c408a51745a8c11a21a6d795213f6955905389730d6f47d53)
(k 9 39 0x36cbdaf260ccb99333a15eae84535e6a453999167614468c9185182ac8a55cc47d8f1d62d29b849a3623ec59632d62f657577047da50c36145a8c54e52b31264415530d2b06daba66464a9e5ecad963236624bb96b09354d6d0ce9a63acbd94f15d224428c313e1d6538e30eb314b198916a5e869b2a0c3554ad849ae62dc698a5336624182b589f2da5e4cd8732b628c6998f3126ad3723658ccb0db1b154d810c3061b8a59cad8a32e634c5895f08512e0969396332a2c6c798211f2dc9b89f322654bdaa60721ae58c535dc214871265755515d29458d895241b638c6b86996eb98cb3363acc78aaa9232431ebd895aa666d590afae669c6997f23ecf8aab16624305770ac8bd36a62cc338a5dc64ace29e8d9810cb1722f464a4e1b654cc09892ee5b4a52c6654b5b1a16a36e1c40f638d8f29234d5d3129b96f0af174b395f2722be58d1f23632ccf13715e22c958db16a66cbb96732a57c4ac5dd372ce70cad8d314a68cc4a92272da8afae617b57cb997f15e674bb95b2d65bd1f34a604b4963236be82b2c795e34c25cdb16d33a54d495449f82bcc32a638c628cf0c317216e554659a60c2498308ee1a6519531ae1a65e8c913e5bd4914925c614214c54fc30c34b2a14e2b42c4698972dc428530fe1c42e8a517213e628478a323e1c4c78a515a59cae89f2f6554b18c52b61dc938a70d32dcb79022a64580fa1487924c4f8a716e5e8a48bd35c10a458732365bc6189f33c7196a1772d6554d319216f5244e4af09534cc315554c2d45799533c30c5a95331454d3f2742aa5e8af996314eb0b909b2d447c9f05aa3e618ad19233c1265a94625c21cd733a0a65e8cb36d4d)))
(br 141
(br 103
(k 7 19 0x56cbf97926a38c256a98c092b12b16d2b53f2c65e45f55b5dc5e54b1355a44fd3947c30d5d0568d154c4d8a50bba3e26c629a733630cc4a8a5bcc2a5a23e5b535153514a8aee62ccb95d2d61535155b0e21529c89b12d44c9f9a616a6b86996d31658cca8d10b76142dd4533623461a922ee5b49f8afa3e35c89981136c38cb)
(k 9 44 0x2d452976a6895025c5c8710da2745488914a304bb0ee6ed7751425da702ec775dcad2964e42ed350bb26c2b5131454aca482d4152a485d95ea28a534c524851920690695cd450ea254c108b3142d46289b2d2574608a50fa34c2ec692de5e834d7730664cbc8579955b4528950b515222c4e89732a21c3a8951a4bd96f2d65a49ca3e17b34c64d893765445b58131a0bab58b913a224c1819ae6654cea8a34428a5d95b5243a86994a17353cc52f65a4cf95d1a55bcc3aa663d2d04d8d392622cad9a31a65d85d86989312e3046497918a224d1a8a136318a7a5625a6891f5dc5dd8f14f12cc1853c932bc9c89515c2eca30a98bb916294b595f12a5b54d44cb18698218c511e2b44a86b2de0a52ec3588f15c14a1dc33224ca87f15b2bc0ccd313aa985a8d20c6b18adb0628c8993935c12aa68d72725886b86b8931a489895939292a98b152c524eb14b12d12d23e254648af2beb98d11366c4c3aa64e4518b12f258c03754d771536dcc2939162544c38d710e574b59a63ad352dc5cc314af0bd2b44a89b0d2b3832a5d8a525c8d029a969a65bc2d53936a6142057701e9a62a54509e15147d350a9304a58579164ac428eb2dc4b9671ec2f44d4b132c71824caf04b8498c51c6578b92f46989d182a285eafa65424cb52f261415a16a2c4ae89d5dc9317a65c3d8c114634c658c28571a63792a0de2ecd10cb44c254be95f29a6554911f61c2d665cc384b8b55dc6095f196a78b3a2613a8f8b594930e57ca98fe5f4718ad2564086299206892e8f8bca7e9a8248b912a304514608811760bc850e223c2bd391531b42bcad0af94d47cc0a9615f4ac23caf2264e4568635743049b0d4aa65b52d1853444b47516d4d46596e1961761bcbd35cc3))
(br 156
(br 101
(k 8 24 0x13b12aa79863045189d9a616b53d7334622cc78b6abe14534c7706196e898a711f06993e29cd187b2dc57c7731e01f2dcb1116aa93f0d30b715527d5f0b722c5ad9b33a2be8f869a762aac791349c0ee69889a766b8a68a3063d552745289335c6293f26a2dcdb02bcad30d6709f15212a5b87b14a1f4274852da25c6d88d34413a698c32ce57c1a6a7b0629e898c18fe5bc498c594eae8b695516b2dcbb0c11815ac648a31262dcc78a93a26b4da9a514a2ec698c531266c9fa6e09d44ccf)
(br 143
(k 8 29 0x10660849c3bb061822a55f2564fcd332e1b6c399b1895ac468c909f04313e20c428b1226344724af2dc9f9861a633869a6e0608a289b92a618a22e4548c90b74d4144cdabe30a3b96f0ce1724193a1b449c5b93515e4fc458770ce2a47f2b413e44cb724c13e60ace13f30c418b124c4e92712a4fcad94b26e59c4f97b116294548c90ee2e4468b11065790e0d304330cb74ec0c10a49f25c6143e93f12a2944389d14f2bc4698a0ce2dc4593b0c362c5787b10e538eb0332d626a6188b33644c27d672ec1865a86189f31266c469a622c5d85d9a2678e3)
(k 9 26 0x44c9f0f64acbd98659c4b8a914e56c304d70bb14e458eb1c615a15c5198334c342aa9932ba624be95932e3ac539452b629eb6abe0c5304a98d336c16a5e4c288d33630d8706996a17919e30cb52dc468950772955d2fa314045886314c08a91a25a96e9a8699530ae33cad97f2de26c4f88f44c44c95b7a25c7585b88d18625c628db3053b0e3276314518bb14a2e4548c91a23ac6d8cf2149b8498cda9a9f8ad861d8330ca29890c66045c8771ae65c4ed872f6186b38871c60d75ccdb24d4f03057324c5d95b2bea586ba7e0b75cca687727e59c851553362cea2a5633c939376ac0cf1a6ada7626cbe8871d62ecaa8a718259caf92b15b5342ec8512e1136654b14d4fc93937302c78618db27e4ac7589313b29c4b8519ae2ec678275452fa5a436cc2aba22cbd8c394f4ac5358112b2ec678588b6ae6af96e18603b30cb70ca26c3b8bb1ae33cc512b185176a796d59c17426cb708f0f65145397f5755309330a4fcbd9692d623c5156d15259c5c97d25636cc119b0cf16e2c475a9a314609793161a6ac96729649ca9b1e1735149d8a733619e19ea999b61c53d6d2d25ec5345c8a319e66c3398a52c54d670c52b69397d0c0a9e29cb38d71a65fc5d8a999e2ceac8b11922a433cdb1a29586cc6497d5146d98215d56d8f6749b8ac869c5fcbb54c316c19b630661dbf31e65c5397d2da18654ce097f31e65cc396d5acc332e62cac9992a6314539cb2fa5e4aeabeb982b5534dc29e2ecc1ae63145cca335662cbe9672f6ce8afb5a2b2ad89b9d6186a28a98a9ae6314a28eb52c52c564b733c5cc5ecc349d55054c0dabd986344b70db49c1dd67192092628eb0b70b91922c462aa66b8bdb2e0a92dcb389f1865da9e19ec7a6a38caf)))
(br 166
(br 101
(k 7 32 0x34c47cc32dc555352741e88b182564c498131a5a4b788514f32e2b4c7af6574525a528a5fc5ad5b49c2dc930b725c14cd29b616d30d730299b66b8afa260a2b4a5b8db1462c4568c137e5542985b92e29cad9b7226c18a785798634d2d093a6a5ec89831b1e186afa9612e5ad3f2ce16217b08113a214458ee20c4792753cd98eb0e62bd5f2a247c2751309f52c9688d27e29c4b8d72ec44c47c58d4b2bccf)
(br 91
(br 150
(k 8 24 0x18233c0652ed130f6564579832d61772ecd310e8f8b998630aa48a99b6574b78c096f58c6b98732e26c5ec2ecc516214a449d738e54cc3830cbb182278b90c109d184d30a50d21743c8610ee1545c8850e41865d8d3146438618d32bc0cc54cd30c511234c349695dc5c869962328a98f615e25c5186193a34a2c4d318a6d8ae9aea78528b489b15e2a64d8af3265d97b306b9a9e292b5845a3e2b415cc096f6241ae4d8d20d21bc9711327c214c10f628c56c519a636cae88fac629cbd)
(k 9 24 0x1810d72bca891f2b258c60435d7330c2bccf18136c54cbb85d98a5e8b18d7356314bb8579832a66a58157c2ee1b6b18c317a9397312654c5b435e428b514abd95d0f62bead9d50771825eda5055332655530af2f427c758ce1532d4758a99b62744b8a312a6149395d1735dc8b0bd986604459ad2bae288f96b58d4f0d718626cb99872ee54d5508112a2745d97332658c4585799e30ea98bd1b6176608d74ac0d21a8278b12545298d17230a4485da3e112254650bb54c2045d9891865743b94f49c248c12aa69a9206097353c932a25742ecd30a793e2545e8d71a619cc395e2a2674ae98112a1ec33afe3ac30d590af14f2f47595971c67830d4f36c2256f16d1735ac6d8b5b06704c88eb2de544679596acb181db614ae99331a274c888f32ab9aee69c6755319e664b196b2dea5824cb59b3306a79c134658c698c30665812f4578d33825bd532baaf8ad97d2fe68cc997749c5454f30d5139e16ac9b2225cb799730636c2bd4b0932a2214cb94b20c5bdab33a304ac8670bb14f38664cc315b52d8515333c5bd6315f1062bcd314f2fe93a3ea28b9830d7b17b5cce587593e33a514698d713a574bb53cd18cf0b136c60d8f0b99265ac1123154f2f46b8c8b0e27474d5d14f3acb495131ea9853cae9768985e94f58c18353c5889d2bd270b996d2d25d9ab32658c2ec2ed852c62aa939a61512d56b0bb33a4e854cc325c604cf043953184db47d35))
(k 8 23 0x47cb506983e16a4385d2d4ae89b27e14a5799e3983b9b613e6496f0b531e30d2705294e59c6488f24e36c611160a730c6d8b90cf14e4088b21421c4b48905334ca30969064b8db9620a719e2c431877146438db12e324458d324c7184e8930d2254699ae19e57c6989d1462943b89312e35c5788b2ec12a15e4fc4d8672142988f30c6d8e31ae5e84acbb30e59c5a89f2d6136514524498a29764b8d729644c958578952562eca5aaa2924ac3883d09e2f4aa8aa0fe35cb501590ab39861ae458a98931463b852cd70c624c4b8a583e63c459670ee3d824c4097659c378a30932bc5a87b12a29c3914b0a62264b9b61862f4c796323e938328be96b2ce63d2734cc1)))
(k 8 24 0x13b1bf3ac624af0411064b93f09715544c5b9b624e39849c9f12e5184dc9dab61844a8c11461fc27c8f0e64fcd30af16e36cc5051589292698850e653830a5153b29244c8f94f2f64fccab122c48d19d312214298390b725c6d926162b3828c5793f2926d9671a65759b0af29228c5896d2ba24c3ca4e6fc2bd3727657427d8b12728c49d6f27e24c4093a1f424e578931623449f8a723449cbd0714b42b42da2dc4693a4fc968a72bc4085697a28c8509d31447c7307124e9a8225550f43145e9d661827cc30730e4588b18f629c5b95b33c13e5884f8931624dc4693f2cec48cf0e628c1a66745e96d15a69d452ba4d44b93766cbb)))))
(br 150
(k 0 0 0x0)
(br 109
(k 0 0 0x0)
(br 179
(k 0 0 0x0)
(br 104
(k 0 0 0x0)
(br 103
(k 0 0 0x0)
(br 165
(k 7 25 0x1315cd3f15e54c1266596e2d4ad9451825fc6286a97a0bd2dc531454ec2f45793f1824d85b87b53c4fd390a796e54c278a713628c5a88517a304bf92a24a4dc43a927588b09f24a65c5c8c519219c518b71aa95829d4d276524ae9350d632c4d89d0f62bc3045c97f1426acc089d1964ec8f94f3548985394613e9c829c579252f44fa6e29a938ad09d2dc4a98625c6b91b)
(k 9 34 0xcb1822bc9325651c9f8c30cb2ecb184994e57489ab2142d69890c51593048394926a34d4d044cbd2562bc9f9631071fc61ab234c5d9512ba428305132d41765444a85d98619c4dcaf14767c4797a176958a896318a2bc4a96a1269f8d71a6438ac9530a141c9d8acafe20e4a8ac91e2b24eccb0aaab242895982624a2b060a789b2e66545b95b28e58c89824d0754d59112314eb0875242bd2b1a6226254b5312c88ad12b14e22c4a8b71ae34c628c915a32c9f8b92f22a539049aba8d89d13b163312674c795f2f24c4568d516353c53d4560c29cc114d5bc4ed5b0a69864ed7f13b52453d6b061a769c853d8349c565372660bd31e3124f9d62a4b589a986564a488533e2b4ce9391a63054713744c0839d6ada8e53ca294926a8d93f28c14f564d50790bd2565e4c09371746a93327e83820e5eaaabf82e8b746c1f449c690ca2344489516e1e54d1492b24ec5b9332626242493f63435465a72191152755551913548d8b731a1856912b136ae82e89f9aa36823e4acaab2264cb19d646cae9390da2bc2f4c50eb16e5a8d31ae26a4ec658270da574c32a6dd8ac89d8d529a57c6b8d30da8385ba360d435539186575ad083aa249c989372de4cca397f186634b492b2a64fc625851895f42dd1b15b4e4aeb3e0f64e87115a1526085e8d51a92b26a8551734acd88d75442dc8b1a62d6c385b8da5dcc09692c629ea68a69811425a9272ba5fd350cb1aa8f8a9a360cb4d45491b15e47c4786527432d790e356c388ad12b30499937262c19132c42949594927e54d25))))))))))))
(br 154
(br 113
(k 0 0 0x0)
(br 128
(br 150
(k 9 29 0x2ea15e29c5b9650f625c2ae26653c9d981584b195e34cdb2642e86129e27c8f9552922dca395732c698cf2fe4345e9520a9264590d22924485482c25496e69a261529b85496a09736c872a616e61ca995714e35ca38c317a2bca4a8615233c9b98f28e54cb5ace0e613f14940caf14e50c498cf3064eca38d332c4b81a64eb325b8659121a4ae816e44ccf90312603451b3226e6dac25485a9671742dc710a916aa984895a588ab82a4a384e94655cc0913126744cb10e4dca98cf0b11861326d9532ba3148996e225991e440d4d09f1462a6a185ba921c4bb12718733a50cb98c2ada5ac3f93a74461c60d85544274a71ae276cb93f2ca0b5a9e25c698a72ae5fd831ae594d393f09d1b65b90e1135ada515133e29cab99727e35d8f027cc30be1dcc58cb0c323cdb98f60c538d72fe524cb97327e595750ab9b6398cf0c30bb34444ccf054a266b8db0d734c5395714313f23d4754c274678cb29a30ac194759d39)
(br 143
(k 9 36 0x16e44c4fae623c539a632c44d5f33e6449889ca921c425cd118a2da5a9712c630eb39772a6332ba86189c9932ae699752ee54c588c512e58d4d112be8c91512725d93a5642b469b0202c4c314a314264b514e0f64aafa4e8cf12e2ec3c8893025645492216a15734c079274d336c9d84e8b53442d5590af24453857cbc94f60c8f4e4a98b18db2ee1ec459531842d4534ad1cc1749709f16e53c4494d1b61866893f14e23cb195321c5285e4b533c2d4c519229a36cab99616e21cbb036d3934c5a88f17654a8a22656481021c4a8891922a42c4b718340cc89770bb24e674e09473225c498aea54c9d2c6be98119e204ac9130f22d56b0bb0a619ca297f29a13e4795708325c2eca51422be55cbb9272f2514508ba98658c3389c92e51ca8a061a25684f86711e4c84394e1624e8c506896a20c538c515a2843089d2dc40ccb1270ce1065b92b1862b43685d2a25fcab8a691e29ca286b34c1474e4998b70e62ec9d97f2d4688672a64fcb194d19619e2c45b8bb11e1b4bf9a68984f85daa21a6b39b7326694810c30f2274950ba9034e4d489727621c959671023489397a28a21c58895224d5040c1e4bb08f34c538bd12a12256aea1a45d48928a6a8a889d5346d84c95e66436d491922a537)
(br 137
(k 7 24 0x1b640c206ba9431a2254498bd2d662cbe8cf2765a82d4c351d4f254999672864fcd316a4f89b2fe52c629034ec32cd11ae2fa6d8931032ec67a7219e36c7314d2b24088905b9324f8db1ae25c678c532c2750309f12a2dc699862d4449651262845e9595442d45ccd54c42ecaca1a35e6482664e4b5881a8e6043988f27e25c6d8a532c4385d92650d6116a4c46795209b2d440d27152224649612a29b953)
(k 9 33 0x519572a204ca8a02f34c57c8b3065ec29d632662d6a896a25451489354688bd3022bc5742bcb517a56ab22c60992d48193b29ea89312c21a5a90c32742ba2ed43324564db0ab96a0f26a8ae9a616c509811621a45e8af112534308db2dc1925b95229aa482d4d314e1222d4c194d1626184f97614e4e8d10cf2a455c30ca295a3146795e0c3132b38cf1c40a2b06594c359caf94f2da69c9db0e14e3d8274b38d513e21c6898652c5d88b0ee2a4a30c303c9aa63cafab231456899099274348a91625b8568b3957274a993309d2dc3b8cf152314db4e41468189c9a21cc3488914a314648d715932cbb96715905396e2ec528b394f16e51c508a329229e5248f276618c51ae9c83baee2b265851902325450a31768686595219627ca38c31a62b4b113b1529b827cab89928e4ec65a7233aa88af96b5d4988519571670b127ca38b71ae22caba722a4df81eca32ae2944b8a72ce162348bb31622c5b8d71122a455dbf192c1851d8326625c53869152344b38b70f6cf855d7d1a264cd78a91926b53b1755dc16265b22b08bca1a4dc4e4c18d715e4cc538631a61045b88b1a2295391396fc3b86195a5449894632caf8ab8d222427cc9292196bb865b222729d8a95149d0c352c34c0d64f8c517a29c6594b57c3489912a28c3789703c9462ecab9991021348685a9223143489513b34cb394b14e0d629ca11a232c5e98613e2ec1a63b96a2f4b70c316a2c4a58b709f34d470a8a066b8588618d74e44a8a716e3065d89da562a2c8937262554b394b2741624ed5915940c8935527))))
(br 134
(br 153
(k 8 27 0x11b20e2bea195527e2ee4f82a51351c29d670b299a51889a7654c3526595328e41ca196212d54cb19452ce28c6589f29e16ebb94b276a480b9a8a604668752ce6a4af5dcb4a5a1f4bc8c92be19a5b93b28e24cdb0cb1770cb2a5611722f4d888918a66c588d71b62ed2705b9b6a685789316e2e23c8c91226c454a4a0b99525b8588a35dcd98cf1265d4179491a26584531e2e4bb0cf24a3d82756157c16e588ba16ea98990d324a236678bb0cf13e29c3389112e65848aea514a792b24e578b392a2a6a585cd472be52cc798117a4aca992513233c5ca9a16e126698cf41c35ca585894d34d3b0b725a6d86d844d6151c6293f2be6c4a597533663c17689a9a53c9d8932a62f45c92b40d511272ce18412616d512865345397624aa585b8f61626793b12740c4b5751472be4ecba89944cd5)
(br 163
(k 8 35 0x5896729627c5e865a4e1325c9d618a354a70a496e19658c759622944783b94e4eccd107236bc8928baa4e2e46a9832961e459c6691b13a5b4a78b95e4bb03b83b99653ca199a3445c95113e2f46a87593a98817a9289399646cbb12a3341967596e5485d9921d62f6525271615ccb6861a6254ca18a912735452c930eb59d691270bb30c5489f29613e989632a6a28bb84aa3667833d250d22546489d28a2ae49cb736c0cb5448d9ab14a2842dc6795250c6a88931e5d8b90584cb29a5d9515a4194b4aca1525e8db18a4ed131311aa4f9af12a524baaa25a4648a309e5b45e8b918a29c3788929e54c324910cb30c9d88712636ca294b19a26cab907286818a48cb2861768d9c50bb2a4b28b59aa1c52d)
(br 193
(k 9 32 0x54cb19aa55c8d97133a5d49d8a320e50ca794b24e1c49293134a0bd26e53ca596249ca68549726e4b492b16930c53c959d616e5dc4dd572ce0b75dd1b08d96e40cc385326e52cba94d11ea98b90d527cbb0ab9729d86a94e0d12c415eac9863ac126588a715e4eca98d52565ca0e19930c4888f0af35caa92d1aa254b48791523449912d0a340cdb1370d515e9591b0689524c85492a36cba94d33c54c9d89f1322c44990344c12640c538550f658c9d8812aa28cb389f2d654913296658665572d658c9b94b2fa5d461a362f4b11aa40cdc89f1b61528994d276256ac94f0b749c1b4590b12e453a6216224e6987d0aa6e4309130f21d4478d51021625842dcd50b133ca6895b4a724dc96722628cbb2e214652d990579525c9750bb2441725494216e5e8488b130c2c4991b631525544176564b719e5344c94311e36ca588d93b29665a8a28a49c9295905886893e2645c85b8951a232c9d0b130caf11b514274a98993145396b1b62a66785da2653c1522c4af0d35cc898990af2e4538a998a514a792618a9d82a4bb2f551061a4e315035e413a49caca8a6485146295346ca596924e286968a90ab96eac8aca4a23ccd)
(k 9 28 0x3ad491321530cb186589d652c5d45ca0635c093245791d624e6b8cb2bc16e658f215e332758579225149905c8d624cd311b4c5510b09965c4cd0cc949334cf0af32431433c254eb544818d319a4c56911b11b296244a9aa20e26686699e3245c9761a66a80d355ca596e1aa679032c617a52d5312759c9daa2334a906597b30c4f86296e334a7057946334db13b16e674a69031bd30c6d9455642c455c73421d4f3544cab21aa628ac8a7aa223d6105896926ea89462cea4830d6726e8d857857aae6d8585573343888d858ab2ba86d93b6852d0a2ac25ecb898f2d23acb198129e4c44f8a72965649d8d52d6a182c2588c335aa885492d684bb5644a9ad186a89aa08740cd09072be28461ad217630c9112d2e464833d071aa3ac990c32743ac698672c65a4bfb3e1c433d4d15750c2a51b0bb18f16e839a526e58c4f94d13a3028d9b92d2518c505acab9535647594f2c6a894d1512742a58115951454d1b286325670b71d65a45d9432ae5dca2a961a52dc6a9612865153112736c20e16eab99e4c48d94b14666a5613f544a194b29e54c54c2dca9aa28d8711035342a6b093f07a58caf9372766943087d186254509312ea264d518a2a64886d8cd1aa93a260b098aba98117a27c5495926203d99e1872c4d294b11e5b8a72a43e9130aa1e43a9751022445e84188f0a995229c1b4d317a5b9670d5244ba8cb22628cbb04497a61828c912840e6589320d515e2f4a92e428caf8a596e62aa236d25))))
(br 153
(k 0 0 0x0)
(br 98
(k 7 29 0x5a55329e55430c54c48976146818db0812d41249d5445a42bd5132c54c9f10716e38943544af46ca794324a5745393b20635c658eb1b63345aa9a0655e4cc8110e2124a69622a222c4f8459961c44090316a6782a636c4a94d1e44492d206a88490e22c860d1b4e423e8385b8a353c47cc91074dc41ccf2a650d4523e1744d8a70e22bc2ba0e204a98b11ae46c5e8578b540c9d92d28619e5b8eb1765ca421a4b0949132354b2947)
(br 163
(k 4 11 0x2e4a99524989d2762f48189523e3348d8b1)
(br 106
(k 4 12 0x28d2523e549391222944e8992d24ec4a8b1)
(br 76
(k 0 0 0x0)
(br 176
(k 1 0 0xb1)
(br 178
(k 1 0 0xbd)
(br 164
(k 2 1 0x618b1)
(br 144
(br 168
(k 9 23 0x1b61526746955334cb714e24c9d89f0b95342e5250c312528a6997a1724949705c98653503049c9f2ce63ca785722624c9d2b22f29d99615e4ecbb8c34dc32c63cd346c0ae5b8d115723c5e86d9465a44e86d8d32e4494ad08f0b909257ca31ae8189296a11f41d7d1255341a656b322061574dd832d657c5b8d332c2bcb48d715f2a669a365885c856a362b4b72ce55458c98a4a548c28a95dc47c9f0895d427c670895346188daba0ad5dc226c8aa65142e5992aa4ed2d0152ba554188c337283846caf13f4943390752c4dc4e91b32c162ea9452c64ec8993129a8184dc8395e204a28674a955c5a975125574968cb10740ca6ab22764dc839571532a454d1f226152698514408972c64c4c2a3e819551e4cf024aa9856a3e4c42b883a066786712529a4f85694e66c9384f996578579ae24a5d49111b30c478a33244942f45e4b725a32c5e4ccb3a124b4a36186a286193a28aa688196b27c15c988d11626c4bc8a92eabe84991b2e412647caf8bd204b582f4c34943b8d12062dc658a92b41571fd251775ac4949b06448f4949b94d674b397906baee59caba362ee5e54513728a6890354cbb)
(br 88
(k 8 27 0x7a2a6b9a4a25c7f20661c988950aaaae334ad392112cc89d048a6eb88acb9a0cd36d9705d91e9f93b12509d2b54d09bab2c28ac8a68a9a6e5bad21a6a78d49a20af1b63ac699031769b8cf0d25f4af89d09fad6b494d29e658ab84dc8f196929c51a25a44e9520cd54c34c732ae0a534c759724fcaa8698eb19e1a42493a32c5dd7d09d2b43ad712d21a656467a9a2fac28a9a4a08f54c4e9528382dcd319e29e2f2bd93a2443b85ca2613a61a7216754c658ad27e6c4be87712a724af9251535e4a6856ad24e51b)
(br 78
(k 8 21 0xc34e45c88b10229c4f8970924b44e41b6be8ad30c184b926e19aa996e2a62e4890579b619a2ecb73247584985c96e4b43899e3445549c8aa93e548aa9572ce58c9f93b29e3340a6678b70d2a688f26e29c758ce13f4e4bf8be93b27e58c3c89f534b89691694dc4dc890db16eab860d4553ccb0a28b7276a796326e54cafaf22f22a6b48bc8b9aeea2847a7e116a68c915f4e465a3615a19ab48670f653c3c8d1066aa65b8cf14a047986818cf12e3443886729a5c85b99229e5549c98b15333ca915324e57c5b8b927c55caf94f06194f40c4b87f14e2bc3388b1a65c94d1a22729396a19a5b45493933e62c45a362aa60cbd98b27e53c4f9963ac57cbb84b8ba9b12ae2a503332a989106c59b30c678e253436d3951507)
(k 9 28 0x2a65a4c294f20e05dd5341ce498b26e514d31d62ec0b9184d314e2ec5a94d12a25c669452dc20e15da928a534cf02a59d19a3443faa64dca2a364ec29c5b87f0da1e44b986056b52334758db0a4388cf09264441cb91a2568cd322704cf98b2263ac9395f36a714bb8ea0cd1855511b2a49dad20cf2b49310e29c7589711b5cc5d507122308952aa33441cb50610e4d89856642365c94d27626854c48a0e58c9d98b26eacb423421726196b2361353910727e53c5d96b26e54c9f13919a648a98204bb0f23a8910ac9729c91b0ac9729b86997a19e4e44d0ad4fc66d4d0b7724668ac9922a5251962b228a159604ccaa6ab93f27657ca79670a296ec28acad614a6485c85cb92a685d5252ce4f85649f0cd30ccb2aa0aa5144f93b0cf54caa9520ba8cd24ad0ab22a4c597d1924fc5654541c2dc678c91868d8ba94564455c8d94d14d54cbaad24489c8499b625c5393b19e5a4b397d2aa27e9296319a0c341d5912526ebb8c985385c99e1a66189f067aea5785eaf62dc30c3d17514c2a47f0db22c2bd9905c95e388970a9334206699022f692a0e15ab186da7e12630cba89713e1c45b8af5a44aaa62ea5ac54d5f0a2564c28d129e5d85556b32c0cf1021265a8cd048912184ad08f15a54aa64e50724e4dc9d8cb3062ecb1a8a04982e8af2dcad11e44c41c872ea22c2a4a29a216ecd8710d125cb384a87f33a2bc6898615a66aa64946593926e11657d6346d79))))
(k 2 2 0x4c48f93b)))))))))))))
(br 146
(k 0 0 0x0)
(br 141
(k 0 0 0x0)
(br 67
(k 0 0 0x0)
(br 157
(br 134
(br 131
(k 6 15 0x2f22e4245495449985ca962a4b88ba8a9514ac82a48533c524cd12b29a84849cc53ac5445c971212564a48cf1826d947)
(br 106
(k 6 17 0x544c19ae644ba89f12a608912b22ba12d624488b924e589a651c809130b733c265310b118218235d2d21249ca59332a41a69694d32c4c579)
(br 101
(k 8 30 0x16e2bc548c14249b8a72c634cba94305728c314c305ba1234d131016a49895116233c30d5928e968690186b09432bc518629822b2588a39093342bcd14b49907315b334bf9b914644c6b88d2fa51c58a665e428c618b726e33cae8c55346494914d18a14e1dd4728a28a8086d9922c240432a12101584d4965322564314db0a8ac2ba94d17551caaa922ea5646d8b731e29836d49296254aa8c51615d4334b14cc1ac4cc9d3452708d05499e3b8c113e0ee58852aba2b6a68bcb221c4989490ad98ab98ac83b952524410c550c618578b134521)
(k 9 38 0x379864dc5388128e29449853a5a484899572b624219e07720c579b61ec64d971a2968c905b484cd0cd50d571165e4242abaa252424d4d12110c4f86324e0b64846d9592ea6194b01d4428d130caf05755c3c9492425184b56519a988525011b6b581869699a1b4d48b92a25e452895242524a696219e4b4939430a3334b9ab625a25aa1a8e2ae54ca19d613155ca710104990114c5e9312ca2aab08f62149389928e52c4e8a714a27c5886310628ca91931165d4a59512ae4c5132dc334334a38a92dc8194d1d64785385293e3345c8672ae22c4784b49095914a254d499e2e456531049242ba8908e225a42927121172a68a8a9225a84867a2615554579055d2b5649691317a344588cd13a6a49897912b534a4a025b9a6067a425792d1b628c55cc514e52c2796f2020b16242a8810d657ca59490a6162ad89598a18cb9a4e202b58a898644c214628da6b880884a4e5146495312e52d3315106daa23522c54d17749c348992c2594162a88892b64852d16106e4f8514b74244b54712d44cc52aa25a12ea68a8b5a54c534d74cc49c24e519224dc9f9552da24cb58bd5245448f0c4a9a5844c9550db4b4a48c921257862527242538968f60950c28ca5886d15e14c9697349c909862ea2a4a485524298848419cdb21267c5798a30d2b05892aa18578c33ac524968b98a92e226c519314cc5c90922624c95985242154a288f34cc1))))
(br 132
(k 9 35 0xac85cd4515930c33d6335a36ca92a258c5389715e604be96535aa9a3e16a628cd41cb78d699f0b2b3e6b4b78d51a625c538a293f5651f4e40aca8a182c996319a5c4c58d541c16aa2aa662469a3e5bd911452b26b5570db2ae564be8ad272305611391aa28a838ad574a181452b4514b71aa2d4be96156455cdb2ee95a020935142b86b20e554a88c11014e4a304e9614e42de6895b2a23546daba2f527080a8a27cb08bd2fa304659ad2aa54ca195b18a49d3702ba5b9452a240445a72564539771024dc16a619aa3ad2b2ae1b65852717ac189f939161272a493751c292614515730d113e2f4b289354c758ac9865449b96b31e2b51f1aa2a69f94f2ae574b0a9606a96a0e25e4951d634c354cb145544d296b31e8f94f2ae50cb08a2a7251c6493719a28caeaea1490498ee49c4e8730cd404db0cd41c4ca3e28a6785ea962dea888fa8e12736ccb0c329c568d52aa28a9f85145256f2aa54cdb15a29d39286584525371465754d024d57514668b52e623c52456865ccb10630cb98db0ee8fa9a2ba698b9a9e4ac55c5ba6e182574c51752f2a98a31452a656d4348423e272608c52ea24c4d89736c678ad06899e838a29a62a65e8a31ad5846a8a6a7e99867854d212e22a51f1464cca19572c234c9ba262b62c2aa8b0aca574a29531322b4c482dcb2873564618d315a1a29c8cb19a6794d0b50cd2bc618a34fc30c69a8e3042de8095b182354a28af1865e868868ab254c669474cc29c68aea0a34ac5e98a0852744d8a10d21cc4b9451162444c8a992b29e0cca914d1a69985493e0ea519750a3266578b50af30c13e8096330e5bd5b05b8a3186ab88b1225d45e86526656c4f94531416e6298218a49825d8319e2bc61893146244698650e62caab95b4e45552728e6d82b45793714ead8d311e54ca18b74852d)
(br 178
(k 7 32 0x2a440c3891e5745854d2d215712e1e54d54c5aa5a5f449d4518305b90254d2d4ac36d31296256ac8959313541a22a53947c4c4b0af280855ccd26251ccf97d143514ad8cb24e354ac94b2ea41cbc91f58c4b57112a2f4d195d2dceb9c935a2d454ca933e51c5746695330a5354310329c40cc514d4acbc91f296564939751aa514838cb4dc54ca295d3225645197528641cb096326e4ad4919227460933)
(br 106
(k 5 24 0x20231e5b98330e2e46190313a67c628d72aa9593f1a252cb8a724ccba91317a3045492d)
(br 131
(k 0 0 0x0)
(br 96
(k 7 29 0x11e18a4682dc5c92e6191309754c23ccb47c47c7713628c54c629852da53c9894916a24caf15335cab86d85e96e1dc6b86d95ead85d52734d4d040aa65a4658a99a65acb797969c1a62bc5a8cb24e31447d6f32ea68b92d655c6b94e1d436c65a5a2a62d6a2a8627230c6bb1609d2343aa6e5f5210a6a421868f8db1525e4b12c2554a3933)
(br 76
(k 6 21 0x40c8992726647cb5296334658db12a698cb2e25a4bc97d28e4dc9989523e202988cd1722b495aaa344628ac9792b65449394726647ca698918a20465971322334a593f51449ca28b5286a4975)
(br 176
(k 7 29 0x4b42aaa99a640c4e5132962a64e4db1928093f2b25f4a686d8af314aa9132c64dc315892de345a116a27254896ae2256be85b912534528b92963255d17d51cba867d3909f49c9b8b91925dcc494d27e3454517d5e41b6c4aa21a29984e5010db624bc94d29633cba8c931e4dccb1451b6a4931)
(br 144
(k 9 29 0x2b627cc513715b28a2a2ab8eb314ac97d0eb12a30cbe8d330a2d4a28691925654d0b929cb70538b119230c4dc9f3146899612a568732242b8ae97257cba9772da324b49a92b254c50cae8d12a61725aaa215b55d7915b35c55cd2a560a91a22944d92b55d6f18516f28aa19594b4694ada622ee5bcb69312f2b58a896f2b2334a2a6e19a2d4d79130972b24dcb58c3514588bab5a192b696925a3698b1453063348983d89534c528c5162126b78544a92d456ca894b2c6314a48d134636ca29132ee9b850c791a96045455722615e68aa612a4b45254516a20c514d30d344c1844e8752d244c5caa628644c6889b2922bc6da6e34854d4515d1261dcbb9a554450d6f2622fe6686dad62a6a49135e4b703995d56ca593f06627cc189f9860e64198b32ccf17523c22c0d7514ad32e36ec58751626a42b4ab96b2daae8a518a3362e58518729a5d48988b5bc5bd3105ba864c57d2924ac4d99e3ac15ea29961b62dc6b8a728c6188f4e412eba9591755c4d28624cd0b72743c9713222945e84e9a62b2658678cb1b664a8a1a65c8d49452d42756f16f28a2b2c395f4e428a2bca9a9a5a4648b930e29cc50b71a625cb89970971a658c9d2925a4538852ea54cb714969419a5b84a0932bc390cb3149f94f2dea685149d5dcac8429455442e25f4b72b254ca897717229c5496a31a315872f21d56d05d4bb89d5144a8c516ac28a6a725a430da90d3524c894b2be3b2b19733165e5270b7127614b7ad64dd1f)
(k 8 37 0x4dd2d28a615a12fa14340416e969855a4938a1a8a5f59d0d09552265b4d695330a544be8b5404b79276c40851b629454d551a25b8cb2fa5650118a56ca2b120cb62451452a8649cd494b1620b54b55d35a5f4ac9552b49982d266a02224a89452064fc4b4ad352254c28b524ea68b5a3e5e4648b911f52414547c0ce668698db35a5ba561b65882746196e5a8a512b31449d5519e35c49ca695932c8193f02948f2aa4acb70b232c5a86d15e40c68a5a24e99865a9613a5bc6893344d0115129a61c6b8b530c4995728e5b4a795b116294968b71a65542dcdb1552c4c48a91963444ad5935a4cca58bea26809492e24fca302493a1b4549711a24b5311729c975))))))))))
(k 0 0 0x0)))))))),
(br 131
(br 148
(br 79
(k 8 27 0x2aa2125b94f27e45c31888a6649cb188725e24e5892105897a55816e97a922ac959171624849a9121263051f06b24224c539061824cc9f8a72422bc5893a182398608b50712bca888508f4bc4b8ab16e145224ce8572e657c9095b29e5193524e28458d170a75642d44b8af0fa21c978a32f4c312f16e4cc908a315629c2dcb11fc0e218c9998247c3f8ab10e1649793524228458a7230c4e8d52e69f94f10e1fcaa93316247c9d899a5e24ad78609631dc47c88a8e25c484830932545186a8a31472c5350b128e2dcae8932a621c61b1a0b29c8a994224247c9989396228c8497a23e2429f8a92bccb)
(k 9 36 0x1170f29585b9451e41d48927a5345b9262a65892f2c61360ea4aa86628a10ee5793306f18c3982144843d0da2343389594216e4998a2c4a305e87b2bcb501d43c98a29446877142578630e6306518570c547c3384a9621f44489b21c116578a32d62143b8a9a564bc7f09527412a16e2f55505e47ca28531466289d0fe1dc9710623c093314af0ce1fcaf88f14658c998730ee20ca711b51c1432a69591716258caf0934fca388f30414e628578428ea12c3892727a0a74ac8d1064449f97a146368b50af14e284bf95f0da51c51869272498518c6256588b70833044788913a618578212889332f45094e1fc3e88f2724bc458890c791f352594b695527e4d55909528c514bd1b16445145d1b14f44ad4d08b494c5054ca18c314e4d57312a5792f23e1b4519814840551864bc9d93f314af17a58830cbd126418b20a330c9f89d1162546292f0a33044ad2111e26c8104997a22c538b51626a807b54caf2f45194714a18c2f4970da58c24d1f10212a3b88913a29c2548b983304305390fe23c45c2c41c49d4845e96e12a2bc1d4bd4bc2bc6a91725e4842aa1e4b70da524418bd2c48f889164d3030c7508b4fc5b97a16e9092f045a421865e96227424cc109720c484af32c0579828b906214a38cb0ba354518970c61064395f11e54c5b8b52a40ce23e9094f13a4bc4293b31420c4b97a1fc54caf11e17a618b7152304ab))
(br 136
(k 8 28 0xa74cc4956f0832a68b95f11e53ca189aa5e4ec4bc518952748921255ca597116a30253cb88c14fc459252663343c8d316e4d4aca7a28e2acac951106554438cb2764bc61afe33e32c618a310e55430d3f11e274818952be1334845a8d5182264af93b2b48b9261214f4a193358c15a4cc9a94e9c8182a390313e4d4998b529c4d8a525e2e43f91712a9584e92f25652ca18592b2304928d312f1dcaf05684fa56539172f44cc9789330664c6a9732da5949a92b12f45c2bcd319a2ac5284f96a14b4f49f935242124bd14b2e51f)
(k 9 34 0xcb4841672d66588128a3352127e4f4ae89b2ca9784f90333e514408a51aa8f8bd19a2d44d9654bc4845c89d2ee99a6a26a2664f94e16a2c45c92f19aa68a312f54425c5a8cd2c64cc51a8e1a647813e8f9969d8578b110228c508a52ca29ca18d51522d45e94721c25e2b4a986732cb193728626c5196f11e5345c93f57c49409f4bc9a925484608a117a242bb9634cc4d5472864ecb70a0a6647d1b0af4ac5544842b4b728a4d53327e25e9c9650ad47ca892b2769380e29085699a2bc5896d2ca4d43d87f34c4395b2062544089a8aa9265fcb197a5745a83f96e23c2bc9f1552746a89b45c22e3a88182442dd554844a92f2da5aca2ab659422d4d2a24f4af04ab1e3543d88722e6048d96524e4cca895723e9a8811591221c4a69412c65e85eabe04ccafa4247c590c628c50a722422f49132c564a9a5622e33845a8e4ecc502be8f8b71462bc5c9ad11e116339491069096527a9c8911525444f8ad28e4ec608d52ac4fc3389126e584a09452762e4a48630da25c3a89325e48417a45ca69251022dc245632765fc8d9472d21a45c98a524a293956c5688f1064ac2f440d414f44f8a493a544c304398a18a29c579861fc698a39965e44d56514113529c5493b49451d5b1252ac51c971354cc504b729e23c4ec9a97512a5645789d1864f89d8a398a4944192b13652c3787f11e27cad86294928a5b95715e8b84f92b0b74cd270c5256555214344ec3d9512061dc9c8a495e2ac3f93d28e21c2f4c51a630ca98b71465749b8a4a3613b2bca589b2be4cc3f8d34ac32ca7051d2b504b795b2ea25450461aa28682bd031824ac6998f14a51c558a398a2d45e94314630c5b95327e5752f10d53509)))
(br 139
(br 143
(k 9 31 0x17616a27494808c9885b44c219574bc9c8a526a5f41987d2f2818530e64ac52c3f86311a0fc4385d0a655c568b3962598b58b123c18ca9059a96539232ec4a9aa22c49a262c42b91116a1f44e8ad28a23412c890de1dc2785a94556440d2f0a6173226929112465649d8750de4bc8f0ba29e274548650a64a859aae0f24598208912a608b52224d4909691422e65e92b2722b42d43b90e55c7105291115a2c4b30a724c4492f256304cd04692f24a22c4e9132e6608b526a294588ad12e5c88505398214e4a8b126419d1d254c11061021f86b12e2449088b29c4688e8ad24220d7f0a7294368a10672265c8609522742a4b10c194e19cb3019ca73044e81c9620f24989527c12a234c10572b49089d1622045289319a2e44b8fe1572c4a58950de0409822b49f12e3386b35416c4b84f952978598a612e4d46a97a12e319a609d27c27cb11aa1dcab84997a3d8c288b1262544289292e224979210f66285e84f8b111222c4dc9693124c515231394a424c59a22609350b98771e5250bd48425a608b13142f46b0bd13e4bc4bd1111e5d89789321c24660860a624949791115a2e44386b264af)
(br 148
(k 9 36 0x478d516a2cc9388b1525cc928d313a44c2755514a4fca094726a24ca48812fa11e508650bd5ac92823a56296a2861a7225e23c1e87f26a515592ec3549715222c4bcd327c3545d0d514a174498a911634c890a908923ca70b32542f4458951524e4698a74842cd1b027c3a8bb3543183f0d51a450ad64ac9c88b16a46cac92312630cb1046cd32f47b0bb08f14e13e40a2234c4e8630fa2a4a489797a0d327c4d91b27230c47923126588b50ba1264a89291617a2ec5388b0794941f8b10ba14c8d9662724bc929490ba2548d8ee6085d89309529cc50a913a1fc939452921744a92d29e21c30cbd2fe4848993925e23c8d8a518a2845a90a0a130c1e4a926a2944385d97a16653860a722d42e8529a610a4e84598a25e4a8b113912f4ac8e93127e4d492a3625e2545491d272614a285e94a2c462a4212a22cc89210ee5643052f23caf0a58ea2bcbf83f8754b42cc2bc950af12648c9398328e4b453cb32c42bc50a960ce9b8628ca0b23b83294e0ee92a72296a2818a57a722948997f2b64dca292d2922044486290a27454a421395941d5112925fc3692528a4b4408a94bc3546297a15d2aa5ad4b05b2c4939312825640d6448c30b623c508652ba978ac94e25e3b834d1128e49ccea6a25ea281ca421aa2d49a9651825545388515e30d390a111234c930b1a9602f554bf89722489a4a0a730452c9326c484bd27c272a7a362e6112514a085d0d6644438b5494224c7a5e1526a8650a734c4bc7724e46c908bd47424a5088926a3544bc9d16a21c25a60a261429c88994a25a1dcc50c54844bc4bd132f4484494893761429c926226485230d52c4284a92ecb7)
(br 163
(k 9 35 0x10e24c3f02d53926a1f8588b5a5a6a8952564345653114b494358bf92b4449f0ae08310eb58de1620e2a78a60b127c9d2361822f846cb130c428928bb3143b8a491b1822648e9691a64f8710d61e4b88c116a5944c93710e2144a8774e4898bb0898fe929452b252c3156f03fa3a3143a8892464ecad95528a2ec2ed2524c46ca29970a653d0d0939822e4a28b398a46c5695929eb08598c51aa9a85893a19a98856939444b710324e4e49891116546c62abe1622ea1252ed130fd3f0b721a494278c326a334a592b0ee0b75844e84f9aa5245082dd4b1429285310621c4b89aa2227e3b92b0772b4669761822f8888cd11249cb094121a3549a93128aa789523634c670b10de25ca58ad25620c69aae1824e44c86aa5a27e4e47710a1825853121a2723051114b0652cd2532e0de2ae59a5622427c378cd2ec0bc5887f20627cad03ba7e6184f8598b193f26255c9a88930c790de13c6682d89f0de12c4e8831160f25988924a5ad7f0792ec1fcad1aa1662726092a3386a8932464d4a4844a5a0ca26aa5a221765bd570654c427cad08128a1122e52d24e55d2507f07927ca493113157c4c4952222ed3909c99a434a29352224b4ab88712648c772dca7)
(k 9 37 0x21a4b4bb12529c3887b11616e4bcaf11a2442044b4629552dc469412d21fc489312464d48892109095e4b4ad0ad29c2dc8730c1224b49b88d0e620ca512e5dab62064d88f10e2145683594e22c8e9313543146a885116234438a70bb26caa91d11e27c908970f2348950c52ae27caa88d12a22c488ad0f6214539115642b692888a5e4c44a88b23a2bcb51032a42dc52413ead96e1941a5691522b25689b10e19cbb2f413e2dcd52c4494619132069c8ad87b25e8d89904793e5acab92f14a2c44d8670f62644291b16e2bc9c85b916206898bd1525c82064b4579490822c4219372ec548548a62222c46316a18623c298b50de5cab61f4428830e61ec27ca727222c2e8ad09796e4d89912a60818525cbb1222b49f9732a640c39ab62344287b10e304888b10c529c4591b0bb4e44a89933415730450860a262d4439762944d8ab95e2145389112a24a9c85399a24256827d7924288862921226254438b914e5e8ab9622648d92606a8a756c24c989821aa2e8628e265c339761aa9c860ae614c494b713622230461867136254af2362b44c96621a19a55c618c156c438608ea4fc2f87f15e11e5383e88f27c2dc670a7244588608af1622dcb90f6214568a90c5226104588a710e254c48a93544c91b274958d3))))
(br 143
(br 141
(k 4 11 0x2722f45692b29e4fcb99371162ccaf963)
(br 83
(k 8 36 0x11d0544d351ca48831570b1a8e5cc95a7a1dc4c96634e57d3911e292baa7a5c4cc9672ae6245c8992d21bc9c96d2a260c20cab0e657c44ad613e8e8698d61964accd2661ed1112b50455ca92620cd55c4744589532c628a540c11d51cab8892562e5032664dca084a90a334af95914a314a493f2523542ac6096d13a2e45d93912b354428a52ea1fcab8cd4452313113919a9189f2523049f8d52bea28438b31622f4ab87b1121a64f8ab1aa3349492b4b42962acd68cd31288a4213210e4446aa8e1e444465a724b4988a91724a49088f09f1524487b11d1125589c8ee56491a6a0598b916a5c45491d0ee2b427883292a393e2122b48718a5043d8cd24248d25)
(br 89
(k 8 28 0x16b27a524a297524e4c4af91d2564849a8d384e8bb05da8e33ad624eaf87311610e3784d0b115c49d930c211d27c7f0d524c2988f14761cbf8772ce8182b4b385319a4f46588f4fc9d9352429281a66a8bd2b22eca491337664c9084e83f2422bc488d30e2b389927c27a4ccb9983122338d326a334908fe06709d27e2eca588751c8982907e4f921312658a385e13ebf80b221d3f27257c4c8ce1848e8bb2b4c093f2764e5a72421bc439631a6134a88610fe1a48e98319a5fd2b1471dc484ab0a623d1126e08712aa388d2822f44991d14740c2e89915a2c4668a3a261dc908888cb4ec2988f25c62957)
(k 9 48 0x44c5d98b2222444289914266c1b9ab2b65ac54a2658ce19831035cca7854a6a5244a92b1632b41da8e15c9793b26612a0e25e89f1765cc9a96309f40c90860a5e28427ccb2bc398ab93b15241858cbd12660c998952262649d8ad18c14740c929351224e48893f25618c418bd14255c9192115a5d8ee2063d820cc117a4cc9da4e0449210fa244348992521e4238af15249ccb27c3f91d2125248192b26a2f43b92314a2548b0d5012cbb28e4f8832224ec299961fc398630af1ecab92e15e354a386324a254509392ae2643d813e8194727e569351aa2065e99614c40d230e62144589321c15a5484f9764784bcc10a619c4593922209ea489790655c5293514215e5e8ad0c11744992111e25c4a95610351cc797d102294b393f11328e4fd550a91e44988995622c4a95f04391315e254999631264fa124ec9491112f09f445210889aa9584bcd52c624ca388b14a59c9d8ab1329a9232ae4e80d615222c9c94f51ccf8a3b126582395614c4985d0af2645682392f12d2ac499821164bc8f09a996909670d525c52a0648c9d92926e55cb112f17a1748990327648c3d86a9562c45488b10a2645689512b2066096a0c14449d95929e2c43d88f26e4c44b92d25e4849183052f12625c9192140cab9452564d4b919a17a24a9798a09293d27c8e9651aa4d4378991424bc5289d1023042f477444ab82725693e2949b9574245c8cd16223cd3))))
(br 91
(k 9 41 0x10d091a1a4bd4716212d4bca692d2ea50cb094b2d289aba262ab8632ce5044bd2312f51cb7857c97a6e5849e9411290ee30c319470e248c870bd32d0913a1424989b95e494448588fe12f30a408b12ae5843286913a1b44b8890fe4f4989252525054908123c1333125852f18a544ba94b27a06e9696d2f21c4b09752c655ca5b128996f2e259caa94921a5e8af13a5043f88f1124c54f149484bb11304b97a9492a21a9d81821369693d0aa409472b6584669752ae494aa8b50970ee4f4a11562bc4489d0fe23cbb4442f45d93e1465149299651c5a8a314a34c4c8970f623ca099d31e594ab88525297879141434439632aa2549e8b112f44c4353110d4849d95217a246af86325a4843792f25253c2f5b72c64444f8ce222284528650e21b46994712e44c3d8952d22149889f17253c908a914e56828c0ea2e52f1a63043c89e0fcaf86f0be2745887f2a644492a8e2a44dd2146c45856909292434949662424bca88a12e6514a688b2ca51c9693b2ae4c4538bb24a27c849114e41261124cd530ee5bc4ccc2a1a9b8908de1294bc998890fe5bc9c9212ec2eca3ab623c2ecaf12f4f44a55111627c4dd1b0bd4444dc9491b2ea3549e95128e4ec5a88b13e5882a699a6eaba3a06993e176aa9454bc5559904953c2c8a70f22642668890d17624c458b32d257d470bb5645c92315227a12a978bb13e4451d0a3a1a6288ea764c44bd2524258c9c9294d42c20954cc5354b16628ca18a1b0a484a71355ccac88e8a12aa2e6196b0a765884cd1d2d659c2c4afaa29184746523c2c54f4344b539061a6a494c527a28e94832d410ee60ca895b2ca314b392328e55c5092525a4bc9ca262b527)
(k 8 27 0x4749596b1232f44b95510a2d49a8a52ae56c275352ca2ec9f1422145a8d313255c5283c97a2e427cc14442068498a23a988888bd23a304950c546c445250bb48432c608972a413913243a3a5545a8c318a564528c12425885fcaf90e2464744349914655cc32660cb1622244aa1a4f89f9562069584f93f26255c528b92b448d431aa2469c8bf93f2669288691e27250c988a9292564a693525a9e8b793d13e5949993926259cac8a527ea089e9234852704d53d2bc628bb05daa24ad232a64c4928811664843150d2764cca3a6e17a10e8893b18232c4bcab2661772bc4aa7e2b69295311e2a417a8892e46c4bd1d0a54dc458811664d4919474a489893))))),
(br 103
(br 105
(br 131
(br 97
(k 8 29 0x3022743394f06b2444e4b509a5244288724c4f4990f25ad9f30e5fc46d772e65bcb096729e12a4e96b09212a329632bcac88e8ad2c42b52f0b551c21c7d05a9aa124a1117204564630872e41444686513215c508850ce0a126a8b9395145c89d28e538508ad17229c4e84e92f26a579591029582748712f29cac8cd22e2b6908af4441644c87d10a21ca28491024445c94d25e2422d4978891212e45d46710a568790730f24bca7056a42a085693a06746c6a95313951c4746f2de1b49796b2b216a888812448f0b912b3349085ca3a8688d8a09264bca387910e1225386690a5644756506526425e3696a16a214b395925e508810a14342b5110ad35509)
(br 88
(k 5 13 0x9094e38c1ed1b0b51c49589d28e15a418a51724346a88b)
(k 9 33 0x1431534d48d96510a2744087f28e2242652f0994248b839aee12c1262b51d07b4842551b0718d5132534a4955474b7a8623a84829c4851f24cb187528e21cb79610e21242b8d513a2053d1355ac21d2f1649088e92220c2b87527227ad983328e53417d8313962ccd96311d26412a60d1d0f643853d4732217caa95d29a29e9a95f2961cc909872de62ca1aa617528e8ea5e0b20a91753d13d21c9092f2aa53445a125ac4bc811091264844c88ea721aa9a8979028f91e1532d6634b786910a499612ee594a3856a3a4d46a89925e1c5172d42d40569261d44c84790e15c9a8a71493553d08f4bc2596a36c31a3a0942d44d2a2274458892b245ca10388a90674bd212941474d44396a2742b443a5e4851104986a9454749796f2c6484b54aca090d0bba3e4444d54322e31a4e4b0871142264368d514a2154109a9450a291e428ad4e43682a5434841b4b50db2421d48b1328e8438db59448488a56282b3890917272242959415744ad590a9286524a289aa422844c8812d6294b08b0b3e504ac9112de594aea5e15924256ca994f24c6d9712224bd0d0475474e46a96528ab1867d1d2ae52c9088108f92f1ccad2ba5648890d13925ea1883121222b18b1a8e14719c498831329586d8a391e4444e95d2424bc8729cb906710d2ca9588692146c2847b13945c1ecb50a923654c5c935142274b186d47c2aa9590a2124c85089d0ca38c9112f17d11a1264483b0914e4504beab65441cd6b049912a6909054a8a248468ca12645cb916b4bd212b403703754c93296cb9cf0925349a83b87b1792b45097d14b594242a291b4f58113535a43813443b0265c1b88511a484cd29e1094f4a88e321aaa8498a11a152c4a93d0aa5344287114d1bc7914b4ac1252f4745048687310612a4887f10d60cbc95b15a2145a890892424b796513a5284bc9d14a4e48e8b9444af)))
(br 106
(br 139
(k 8 33 0x52caba3a2048e94b11d2cc9e96751c5286112a234aaa721b44293f2ba2744751b13f1114e52f11228e244a90bb50453c1472cc794f41949f0d60a63e95d2ce2244e89522c4f54512f28e23a9d91b2c62244e95d5bc29ea396727a9683d8a911a294b90ad1122ecc30a39792aa4bc2287d0e28e88528a284548b92ce30c9704a96620c458b938c2265984e51127c3888928222c358970b32e446899152514588955942721c45693a4742a49111211a3b8599161b41528e92e2224f830972176428be986828b189a94755c3689d1392d4a993f2fe23aba8b1a5a2ae9788114a8f816a588bb29252c2c579099162598811129a98d0b1504309672361669e8c313d51426abaa3a0b54756911b2542ec851351b501)
(br 163
(k 9 26 0x2ec109514b353cb32722a4448a11262545298329612c4ba361525c8569860a51729c8a914289855d0555447c5151b4f48088996a13944c97a6a16ab1830d094b49d89c9510b51722cd2d0f24142ea43a7a1394f5131751134e49695127450c8d850a264f49592d4d42d44eb0215a4b45aa122864589eac627a44d3b4440872ec599131428d88308e27c4051f26a22c4047916a4ec969620fa14f4bc6d05920c4997d091254958b304190eab8a791e13d25a4394247c1b4c32c61222a51308988f10e23644c251530fd392de34eb192b105272ab9452124b42c495aa21624a8ee09630d7f05c94b21c0b912d2f53c2b4c30a7aa25f496875202ba897a3e58c9e8b4a261524a89a922338439160ce1e46189e8ee2c53b02a44f9624884596a5bc25d5750c2d49a93d0b12b6488b90da2c2a589a8911e45f4a19752c2549552de31aa88a5a5627a4e54514b4242a2a5a5a12a4b45489128a2d4aaa5e2922a4704b31722c53b11d1d)
(k 9 30 0x27261c27a5251b282574aa94d11e5153f11b15c338a0a025fcac9671652368690922632e50c5949f97550459483132684a495111e5fc7193d28a46ca686b4b42862364b86d2aa4b4a097729ac785a9261dccf87f20269ca28672568e85dcbb16a2e4174b11875ac848812b252cb3aa60cec1827e9591d0fe5148993d2224396757c1392a28e9010ce54ca696b30267c3f93f2ba5154f14f4b4bf91b13a2ee88a6a10d2c4aa94d2ba4049e9392124d44891316a51488a7611b23a23a968ee52ca294330e4f4afade5453b4f4475550ce534d090527ea784ba3669ccd9492ee236b295f2a6276a08812d62944ac9ca6a5744e9591592ca604bf9772764d51111d5144350955c5ac2d4529391422cacc85d92e1425c84e45369d112a622614cbba362aa5dd5705aae23284b95a16a9d8b5967172524ae95753c4e45da8a11b2944c84fa2655c5493915a848a8859a228e8e308891319c475775bc2a22ed572fe67c238ab9861ac4457706e38c2ed6f13e9585dc3689511e4446190e5349a8959662cac1854b0e5c46a45b1095e423d572aa4750d4bc4d4c78aba7a122a894510252c5285894b0ab96a5095132eac8851521392c45992a12a2e42448ea6a3389aa2627455d090812aa4f4515352262d4475774bc1862d4499550ad19d0927eb38848a992f2ec2b4932b22c45153f2ea5045458f4145dcb38774b51f)))
(br 136
(br 139
(k 7 17 0x2ba28e9a98b1124c4c589ca6ab293b0ca584b91572729e8aa8aa93a968ae85c4b94b4575491894f42484eb02b78969991725249a98b2fa4084e83aaf25249c9220af264cd0b55a45749a89ca6227eb79812ee4b4a3a362722ae8da422364c501)
(k 9 31 0xb52b2404b38b2a7252c59d3d32e544b7a5644c2145dcb596a294829552725fd3104f9392fa10e9e90114a65c459554c5870b52ae2728d96312244cb790d2aa534a89a732e36caf91e15155d3b1692265dc989014d4132669130cd4c4ad065d615dc9d8db27a0fe8696f27296850d2b0b54b4618ad09d3342d5352722bc23c2b4b52e42750d29c2ce9685c8da5a44e51b2a2262ab92e2924c431a958b52aea686684790e9689592d2aea1884a0a16a9e84c56f292554b387920a21cbb89d15d2de9588a055334a1a6a256256274a8ac24f8b198d44c9c844c5c96a614bf95129619a969092724ad1d1353343894910e5d44289c93a50ca891e11e5d8810d22d29692b3121764485d8fa25a26456861a3a424a103b302424b687110a1943492d2a24e44e94b0ea4985a8bb10abb8bb84e95a4b83a9392e41a5050cd2940ec568a10de5445c8cd0cd294c489d2cd1b51c3d813b5bca710e5a84f2d21643f8568b926a1ecab8b50fe02a4c9861726d8618b52ee4ac4c8479021ecab8573342b46d05390523c3d93e1422e4bb9572ec10253ace2bc44c3d88f2cc2e4544312ca5b48e9a910e2a29a9850d4972369890b9524ac92d2125a413aab844c8714e2443293b13d1c4ab96a13e6186713d2ae5d85d91209d51cb913b2b42e4db23c5245255d26a4b4bc84eaa2424b4aee172544b499521215a89959292b3826423276224438119862ec478969422a25c86196a1ec244b489aa5627c2d485176224570b51c48158451c618a88b92ec9c85c95a29497157172256b291315a0a511e2e4b313a30a5a88995a1ad4712e0ce10a4e99f14a0e25991d19b2b4bb15d2a2bb8a49574c44f52d0479762942b8b532e1ac399775bc5dcaf46c2944e9490b94b50d4bc46d21))
(br 141
(br 139
(k 8 22 0x14f4e449840857a7219a49a8a63c3345798625c1bcb10c351d011750a92444a96a1e437a7a1721b543149334335411650b32d4a49574c42929c90a27a51cb14743344b84f0f21ac58976132322a28912825f4a3a7e15a2bc44897172504488b128e214a5aba274978a514913d0e25243e8c31666042cc7b1622e452a7238c1ed4113951c4e4a39654fc66a0a1571665e49785f474a593f2fe51c5d95d4d4474a396111260c4e93d25e5252d05a82a57d2b44b8491022ae9a87511d1e4528514ad2242c5494f521)
(br 163
(k 9 30 0x772cc16a43a3a2d4a8875087284332d618c2d41398647c2d461a5a2249f85a4b52ba534a888927247c9fa022043791e1664bca88671524b4d386f11250c5d91f27e4accd0439522d45d95d09e9322845d8b347437823cb53342a52b0460dc2591308f1d5090a95dc1521524c8bb0de5dc38a3a498254a90961fc498e3176a081d48f0438994746196a2cc2d5770e34b44494d4d45d40d2248810fe5d8912c21c4a683741420ac69572da514a193d07a5dc258a12564b45a93a0b353c2092b09921c5a935112234bb92d29426a4396223a264970a90532d4968410ca4ac4e8e32e40fe8e831a0a20a09144c6191d424a28a909350c53d2b19c2cc529422f644c6191d54420a01e598ce2c45b09313c4e44150919a378488a91ac11c4b10509e9528e95d089a3a30c82a722044e49d1dc2728294f2124b82e5050952828eaee27a19a425412a22c45c84b16a30c9ca3e0da57d3f12b1525744093f2ee132224c323e8088e88e99a30d2d03b89d44c5a9432a624c9689c87f30d352b430c4382d9c620a4788ea2624411c29854a265d8be94a20419c2392b4242ec9f92b25a3b8950ad3344bc475390a9424b508f40485)
(k 9 32 0x978e33365acb28338bb2449e94111e30d0931e71cdb94b2262c44a82944a93930e575971514bca694948423e19c54b2e30c4287d11e2e45d9494145049eab6272595a712150c9705792e2b8121272cba5e4254f13947ca49c734e56ca1afe15a4e53112f57c06191e828ad4e4a089c9765ac4c9492be4c497a7e05da42a7824a3e9684bc9743405d54c970ad1762bce79af33e66cafad61bc7712113f4f486a6a0e30b112abe91325a51497a9e31ab2817647897172214718b12cac389912f5cc25c4b21c54d830935fccd8c3b4e15c3395f1661bd1d01522553d2ca584a69490ce1dd1d10a5148f9a72725ad4f25a504af93f404958618771622d4909352be1725789317f28257ca7a3e5f4b58a52961534d5050a8a82c695d29a50d210b94fcb088fa124c4544b5a5e27ecd9652b42b45d9661122b8594ad16a2844e98916238cafa56256414a88370b62d49a9213065e44895b2e238c8710923e4c49914516652ca992d23e63c4392b2be174408b54040ee2ec334932264bca6a9e63c4387d0932642d4b9098afa599352be8eaee0de17698ade25e25e47847897414a5893186254598b116a24484848ae22124c825d2f26256882a7a212be97f31e18b23d350a8a6a14c3984b0ba5e4a68712fa24c5f48512e1dc59a3a1652a29a99b12f2b42b8770de2044997d31e434bf8f61512b660ca995f286475710a0a3a2d58f2fa4d4cd97f2569081862d49f96b29ac7a9e2829895340415a9a84b94a242498b31096a44bd9b0ad4f45253f0bb4c44d57f0ae4044d52b47d57)))
(br 134
(k 3 4 0x23a2ed1323a36d65)
(br 86
(k 9 36 0xbb54d792ce2945888109223c4ba424142a4592c657ca38994f43495b1724ac9696505ca8e5155150c9f85e50523a8f8a19532ce2c454ccd10a1243493f25a6a49e9891024ad0114123a404a292b27e45c5c93d132b481792a51750c4e8409722b6908a693223a9692b27e62c8fa62058a9ea1ade1695344ba26053a8a8b96728251c8994d105242be8a391e1641528baa617d28e274cc95b0ea534b3a862245c8d228a4c87731622eb78a7a7628a9695f27e4acabad626a51ca09532ae514959051050a90daa392d2265c43b9170e65a51d58417345c5c5572aa282ad8b11215351f28623a9e88bad60db2e56502a4b9484b594b2ca44d3514f2ca8285cabe0619728e8b312a2c49e98d16a27489a8e22e2d227a5aa8e22ea295d58409d45c45d214f41728ba8e56cafaa6147664a9a5a1432261bd1d11d5855109728455c5ad3d2be56ca79532a2594b094725ab388e88e91e44c5898d2a6274969674ec23e3993529e8088fa5620a1315f5172ce2449692b23e9fa721214f49694f2de574a391d14b4e4959612d620489a120cd1722a69a9711211d45083aace2642bd3912e17298a3e5ac0a951425cb90962041d467484428992724fd510b919a544a2a8e1452245c94a28a6744b9392825d4478a50ea6a48e9912da6149582a547544b595d424294ae8db26a0e6515392d64aca193b2824b4ab9172629e82d42a54726a6ed1d2d623a968b2972694474712ce544ae94129a20451d2b58436ca889a94e26ab586927425c5c98d16a45c4ea261b6424a89772761cc8991728259c4e8815bc09129454859a1230d452722fe9a8908a954c33450444a42b58c29832e666ca595714ea39611691722a45288144c47c41a5619a424a0ade14f23d1d4152f)
(k 9 46 0x15353c23cba8cd08e6cc4c8a728a1fc4289712230c2eca123cbb8598e610e13d29ca197751c21c471476945987b2d41183d0951c423c574745789a89611e4f5591b62c4b584f8b329444a5e2a623aa7afa29e65d0104396682827d4f4845e58b080839a7a28496a8a51ca788914a8b81b41520a7a8e29aea6ed1d1b615c388b32d6564528a8a4228e4489914e478414bc8b8652e423c07151d1d1956f04f8a726a62d390d623c3796329621ca894311d1225895d25a5642d52112e24c578b920a424e3054a4225cb18bb0ae4b4a19610ee214a38a2a2e4e89089096614e5a88510e274b796117638c8111d06514a5449e8af1b628eb79591124c4b093520a2742d4e316297901242a689885a8e0a8e5f42a86f10a36c6693d0ca25e5ca3a22490a760a9474b789d1722052b13d25e9f851d1d172054ac254438895122334a18db0ae1cc9d95f29a8e8412aa2249e95d1024144e868d3d262b793f4bccb92d09d5dc8b96720248513)))))))
(br 102
(br 131
(br 132
(k 8 25 0xa69471655242d4851529e8af2f656cc19992deaa89ea961fc919592e24f4a4a76634b694b2de614a69652f61fd511c62045289d242055a462345493d13260c649612ca1eca3aaa99851d3d11e30c4e9992428f95d0aba764850d16728e2de51ca58890c6234918db474ac856ada29a4f5651655744e88ea1a16a5488e94d2b25948695e29a4845299227a484c54bc4f4908528c2a7a8885aa9206ed388715713a23444887242618aab322221928eac216a554449021514750d4ac3144794b149174908c91025acae91f14a48d1b)
(br 134
(k 7 22 0x315450da30ca4a7621cbd88e9492f29a82d8ab2ae51c4c90615eaa8919925bcae84c88b18a1e44489d10a1242d87514a28a57a36152b48918fe26aac8cc9511352bc5142dade274528b115226a64a562222ca64a660fe51ca286723c4cc5489195e3143a9690af4ac3151d16297834841a5e4743d84498a1245bcc912b30c5488f16256d21)
(k 9 30 0x5341566495a2a4ac88733e15aa2949179292c482755530c2aca88a91924085a85295a478524a69432e25144eadeae8e34bc9e8192a892b2ac4e94928a292c48a891e15ead856a7a16254a4608548c48c710ce50c8b12346c2469eac60ad2242bca92fe214ac9490db15e978c91c622cb1a2e266aa97f05795ad8aa615c408ab2a219c2e9d938a2a6a69590ab62c7194517f46c4585692228a4bd711712c454cc34d5212c251c9d81329a94e524588892865bcc782aafa234378a91b614e5a88b0fe12a28e5a9353324bca289aa420b15bd5111f0915bca90ce021aa663c41aa2514ad23c254c911f13d26a515550851343c93b2bc5244c8c306d91e3c8b7aa2116628a10ce32457256123149534489325a4545470c636c22ca88b2246908491612a26c44a8ad4d45149095213224462c571421342a561324664648e2085545752ac27ab099928a53ca69472e22b44a9511614ac348c4a4612a3b29a9430ea5944d4b5123485490b512a2b4a9055a6a4acc946c2f25485d16122411ea38b152418a559b62ea978548f20ce30c388ad48c1cc254ab324651c68e84c84289d2ca4cca71921929a97518a58413a2769a9651322da4ac8529e1342749ab02648a89210aa574c308e94d5449995d5a42147f04a992328b69875644d43252f27aba85452b23a629560910aa559350ea21c62902097b165594a2925a4ae91725e4ac9992126a254528a71565a89e8ab1021d4539773125e42acc50b24588e88b22e48c958479024cc4a95914a3247904852b1924ccc089d0f6558ad0ab2643c88b2bd11)))
(br 136
(br 139
(k 6 15 0x13d5648d8ac91e5d88d92f404b99652e2a485da0a262a385d8714d451c9906910a6486495a25e4c5691592d22749a8b489d5952d)
(br 163
(k 8 20 0x11d2ca2944bc63c8f1422d45297629c2d48b2b212210a568bb2ae48c339752ca1225392b30c22cc918a04917660431a3a27661861a7e44c05c1fa6630a10a50d654ac4c49e95d2924b4c2a5e558ab85531abb84884090a2125685693248c8e8ba93d246214ae90526a0c348c4c94e13a2ea538ad13250c50c8329e9791e13a62848992132134b28a490a534ae85a8d226a4e85744596a4c4baa7a2ca474650c313f09a4c98a14f524ac963414ab58414212a479664ac428559920c32858d0c910a5689d0ad0ea2549906709d2cc4908f19253c8b25a15662821d2f15652891859a564bc52495aba2b49a92d2d455c524a7859a3a3b92314f4ac208c915a4249697610e2b484977093324c48c2a5e48c1dca51a74b45b46c262574408851c4ac8992648993b2ee254ac9350e2474c503f93224cc3099544312544ab274248378f20e2114a510e10a30c458b31925383f8992ae16c5291e1422744748f2ed0d)
(br 151
(k 9 26 0x11e27a324a887b2cc8e9012de2c23984244e95a20a649750ea4d46289e86495a4a8790369924242d9211861e59708f43404a4e8a126a2544ed0d242598629321562b44794a3382b41f42496666caf8ce8d83c8b32365a85a833b161a43a99f1860e2528c90ab1b45697605f0e213c5a8ad35e36c4c96f276ab8c35dc324c589929e4d4ac92d27a474808910592ba5d8479661922cca49352ba484b792d4344045991d13a244c511d27a4c4cc92d16f44ca78bb2b4274524bb16a1e48084e9923141565a8c52642645d8c5245611490852648692b1612844a90130c434b08318e22446d8c30fa2544c8868f6bb8568389562cc6190925a1562ed871790d280a363b8284284cd9764cc6487d18a2b419255a7616c23c7b0c9254284db2ee14a39aae11c3715d2851b24252c4197725a1f4a18732d232442856aa2564b289502496a2849913a0fa5d880ace16686823d1b294870770a48ee4b49091d0e6b38b309d20c2ac599772948d88d96a21a4c8508a52b41dcdb09091d59c4e88315a46c9992a57862c328ab09530c3991e1dc5289911d3140bc851492028689095e1042ac57a560b62449d09515e6485a84c93a23c4ccc92b4a7)
(k 8 24 0x95819d7714a2bc3f93a4049e9331332d22bccfaca08717b1549d2e65fd8713d23c8e84ac9e9092f64395129248c96a3626259c8d9492a22ee2d86d22648c1dd3b1514d40dc3da661fd0d13b2d650ca893d2924ccb295623a524312baa6223a524ac9212c69e88dad6186a690513117686895af61754c5771db2565dd651994d44749892134a48cb096f2b25b44993b2ee9984ec6750d574ad495949d90132e5e4ad95127a1569889126a62415d2d2460ae4aca492315a8d85dc3489132e9592d2624d5990b58eeb785d8b30b312a1b43f8632be5ad6518a24c559672a24d415d494342d436c8515716a2049508b5bc4ad612ce2c25684593a2284e8930e62ca5594e11614e55cab16a236498912641a49187f31a4c48f09190e19cbb9570a496a988568915a4244a705aa125a4428429652baa891b1615dc96856a0a14e868b19775bd2b30d3f))))
(br 141
(br 139
(k 8 23 0xa28e3515312464d48283c8af2243a8a48ab9662bc6d07b16c96824a425ec4d48098a11e5889a8ada0a4e88094a0a14c45251d2d41dc4744d45d23c4985986a202338af2a423a9687126a27a9190551c2142d42c48095d10250c9f98513a5043791e2546284792f41442b124d49128a4d49a912ad97d10a2d452a4226a294b59532fa51cb2a0a104ba89095e4fc9796d20248c5992d26211e2822f2ad9652024c4730892bc7185783991e3d9525680ad5ec5da4215cba93f0ba1c55b2022429894911a2464589125e64838cb794f1354f51d31a54c9793f2d62045292325a1494754712632499)
(br 163
(k 9 25 0x8e8809861a42d4592121d44e8a511241424c16a438866344894506f3242564392322423a49a6a23a9695a15a1583296a11e488568b6514348488f20fc4242d8e255c2e8ee324b305b0872d4c48912ae514119350560fc9686f2641263b82702e5fc318790c90bc2b50913c15aab88113a292488a516a514c48244ad1743192d0e20aa848c92ec2ae4e89912a294958a90c611e4985b4341425d8a51260bc6288495a16c6489909e4285a89514a3b6548c918a2cc1b84f17c21c67c1b8811792ecad0e211e4c85da2617c278d638c17642909025264968a916a558598bb1c630c4694904f6345149d18a25e6344092d26a4143b8592ac5150d08508513c718c5264415090911c61f42a8c50f21b45b0598b5a8a9f92d00e70c3581f1564247195228a26416c4c88718624c5d91e5742652d10a4fc9a96a23821cb5156096478a08b611e488a49092ec648b322d090f22745084795211ea29890933242446308f2142584798615a358bd94515a244ab08f9432c256a6a202968a294a3025143c89d14a244990c3166868e30b322c294c51712ba4d4869233125b4a192b25a424624252925d8126569860c3474ab11f58c4593505e324548e30c32cc8685984610930c808a91662f8478c31564885589311e8284989e9663240ecc303608c1594309512c4c88b1c643aae21230c524b30f20be44c43952264648568d638c458c516c67)
(br 171
(k 9 26 0x498772424d51f24614c988c925e3995a22c868619352624c83ba3a073424b31c604f2645f0ad05cbf89e85990e2d48486351f30c4f456a6213120a39b164d4869210c3474bf882ac617c5591e14226a47cb79632024792b27a30a909970e22cc26a2142e8931dc408a50e24489095a2468e8c92ec2ec176a08ee4248e90513263c17d2353c25e54c43909026478919665dc558e313f30c2cd1f1921c447c7315c4d4398649566044798f0965f44bc810de24c7b04bc8f0de3d8598ae48c4249304b1cc8f8990ea214528e30371664589782b96629424d352465a8c507713227442857126618569922d824d4f26a50543059a822f207d2ccc91c64f42589a87d2de618b5a02978618de1922b49a9632ee6045dd9b20a1bc398872045ac978c34fc53d7d12f15662840897956474379052fa4d4b1abe11e4585357b2be474931631264c46497f1414d49588294222c4c90118a8f8a09212921e44489921a4141085711a314a50328952ccaf91d116154be9351264fc528afa0a264a9064a821862b455a5e4d48e8792ec4f44ad1d50c2d626448a5e2b48086f2fa294648c50b62545487b1c622c27a5692658d830c329e58ca293514f26257c4c59b2e65ec399412c6a898348c67)
(k 8 29 0x15a1012d56d0a515a3288f8e316c458294b52121b48508faf64bc670b51c4474cc91f2be908568c91c622c5d8462922ec9a8e323e24c648a901baf2569431014fc9115b2862449f89e122474990808e323a484848c94bcadb0627a4d47b037a8211215218c7b5144bd4d0af43415a378952be54cb18b51224ac978ab1024285088495a5285e52f2a247ca69051c69095125e1c4c48855045a9652c6152808a2ac2282a185d8ad4c42ec64aea20aae8bc8514ad17664a7e11f484509632e652cbc9012b6584ba8b51514bd090599928690e085324618ab1762b85d83d9529688f830d1f1c65b4b094321a4ac8727e5fd3506495b4344350916a4b4489320268932624b4c386f1ed4f09309a29e5995f1222a47187330244cad18a2c45a8849765bc2a4849455f453c991314d453cab47577))))
(br 86
(k 9 35 0xa984c517514418b12ea6649a95f29a324b295125aa188723e2ac28622ea992d2d24ec5594548498a823526649a97962c4c8538478732624b4a8a8628655854d4f21cc596947440453cc92fa91847d212464b50911d2620ec969992ba2049a854d4128a5445888f912475212023b82ad432761fcb588922e48c968a913a404a2a8e38c3aa2a54708f19ccc865192a18e32d230ca587f2468e94510254c4e8ab8b3a46908a3a122763d8a38ee242b58555672bc50d5f0e645d6f0ab8ce48c5786513a2048487f021a861fc9898d2d25747189d51c4b54b0eeb0855d0919251c408b294717620c438910da2c42c8ab2a22248e86950c71890ade2869a9232c2828538772ae48cc593b15e38c399674cc6648f8553165bcb09231122bc3392d18b242414b78a95a4dc8991c64252b0b392153c3995f2660671dc9a93d2668e8c691e62ca98be93d2668f98722e8986144c94f11e5b4aaa8248c84862c4c9652aaa6aae5843695f2664ac615051454eccb98728e4f45353522e26a98a7e2d6175404a695522621c5153f2ba1749682ea42664b09051a4248a1036a0a27a5d4a093f22e349310952f2174b591f2a210c9892d2260c4cca0247848553092515351352744f44489d2620d282902131242a29a928254cb08632560e68e94723e11e538479b65485788f29440454899a4241455a462a24c421c3d1555d4388a10af48c268a28ab50427455ac21560874849d53c5444ea5614e2ad1f09514220c4094129a48cb5a020955acb3033a4252882a7e0952ac4ea2610a8b9920a71862acb78e61dc2394706119c5445491e2429688122e2c896895089544579320a12f2544ab27a1d45a8c30771ec598af15259c2d450ac229c54c8f90e10244865091a022045a95d25a12d29aa9a3e4f4505130a929c8f090a0a4ea1238d2f)
(k 9 29 0x488af1dc5a8a52464b43f8571922045342bd1d0fa4341dc8e8fe2564748f88489233899a4623a4a8958da1514753d1225584a9521061cc33864aaa244db0670fe20c4e97b26616c424730a622448a2612a2bc648a5152204871c60e65bc0e64d4b59592c4918488a72cd570861b69684eca71c63388eb6e14e528aba7e2742cc58a0a0814148e97624629c408ab9b61b4548b323e27471b0e2021232cd570c3166539794342cc19c5da3a0ce4893b27e4344eca72ac56455d1d15948c7193d0ab4fcb50b323a2922928e96a2ed092262cc77226264368a92ae07c1b8a103ba3a5a83f88711d30c5a90906e52ca188e0865585b04707f53d2314e0ca2345085b10e29c8289514a2a46706516229c8314f36c30c891130ab474988790a11645a8712b213a8494112220ca19230892042846d2ec29498a7a19d54cac858a0a2746d8a91662ac3398747c0ee0bda716655ca8843941154918a723e1062d85988719c1dd1313d21aac93f14f36c44a0238d4723c4745588f2ba23a9e96711d4b43254900663429d7f2e223a2e92b2825ac58495840ade44cae92d10e1750d21219242850d1d1924ac8996712c4ac64ab22b2808db20a3d8cb98715620ca186529e1c48f8b513a424434bb1c690823d452a6174ac8a490527a564aea6248423c9d17536c9a89da5a2ea8e8af1c632517)))))
(br 90
(br 136
(br 106
(k 9 27 0x4fc36e9f93b08350c1b5831595d4d0a5a46c4ec51c8747427e9591d57c2ba43aae27299851cc997f2d61ecb7ab253cc185d12e474ba9672764cd49063d5d53cde96f2ae4fc188812664ec4757525a2d623c3d94f2864cd5914323a5944095931a4cd7912d27ec0a7a27621243a0e13d1e48394948c25c9c9752ae50cc09232ba5a51705ca72524c985f1424ec4e9012f227a8e83ca6627296a6a1664f430c9c87527c9d84f8fe20e3589687920427c8516f1435dcc59592ce2729e84fa9e4acaa957086244830969425d48f13b1cc53c9692e10ea48cc82492e4ac478912ec124508b346c27a508c30812ec690b909ea5a46d392b44f49713e244b89912c25bcbc9551660e4569330e64f49d88f0e24d45d4795749693a13d272ab9171935dc969490ba27aa386307f1ac3990707359c27496a760924b88f2944b427d492ca8485249d04f0e4388b297228e3590721255a5e15d4f41e436a725bc10e4bc47a8e53d1d1351942451b04635c3d8368d723a284bb88126a1c8a38a3a721ec9ea662d235c4bc7713a0e43453d3124cd2d13d0d251cb288093927a344ad8f22045289d3128b89c861942644c48a51022749991d25a2481b52f14a62caf86ba662acaaab225a1d44fd391ae4cca391d2e427e9692f42513)
(br 141
(k 9 29 0xa4a621395ac5c949332584849692462d69089caba534b792d13d212524ccaca11d5344597d3125c491aaea7853d1d14b5954314f12d52cb2aee29655ca494d2d64f52b13d4d45ac2aeb5aea26abb92b15742491a7e2e62ae9e92b242cd88e8b2aee404ae94d0ee31e9c96f1ae66c988ada6a8989093d60c4849c93557cb297944c3497111658c3b9851a255cb790112a50ccd94911d53c4e53d1396244d53f149296848c2aee2aeae82445692a6ac84a4610e4752d04727a95a8e0924e4c49230d230616b29255d4f6253d0a7a7a9689a9394841d49c9472e5170972022ec59593139326524c892b15a9e8ab8ad1cc5958d0514240e23a9211668e89e99360c4a8a788708611c3b8370e618c3583897629e8b8be22e53cd395f27e1cccd95e2ba52ca798613129eb2aee27abc84c85994a21456a8e0bb53c9594725a2d28e84ba0255cc589ea6257c4c57707d4d4a108f22e4acc99212964b48993f0a151cbbade2ad2f)
(br 92
(k 9 33 0x26a4d4539635746b91705366c7930a1171e46ba5a2b6b88a38724acb383c92d4744b5a912d0f2b284d12d3144754b12d624c685d88f5241e55915a22ebe84e92b19741c9f94f4e445c83a42262204c2979143485b104d565286575612764fc57533246484a3939604574898ada2e1b6ab8871354e48395f139171272ae98526244ccda5e262918575654ac4fcae99b2be41c91ac625e50cb194926244cb29a951c5d46d98a08b4e44d47516558c57a3a18a4bc8b91327e58c58d2325656cb089959c6144e565564149564bb8391a2274da99d1b65e43daba45c9988f1322b4b08aea262c29888bab65d58d1712f2575810aba6a30cd88cea2e344cd98510a48c9792b292565210318971662e24e92b14e9a9671650c46b852d5b45c18d4708722c21c3d8a725e45cb398f36cac83ab6a09d1ec569a21a2c686890a0ad1d4810db10a44cc50854852d6640d74ad6122660c9d9492ba48c908485a92924e4a7a2e2eaa38b2a5e5e55508baae4ac41c4ad4f4d421d4915b36c1e443917272988a7a462ca5746baaa09f56ca5a7e2ca8985793523a4852f62c55c484d703c93f15d2f12145c45d1306352cba890a3a2ea329470908b64bc3d8cc9212ba5649893f29e51c42a2e242b18a798a14e2483a8ba3324c89091e9686353f22e51cbe9752aec085754941d6f)
(br 176
(k 9 28 0x8392f13523c4282522e48c9581d51322e4ac9884baea4c82649d30c4d5a91352ac4d58104bd7923cc988b1b65f4b38751352ac4d01c9025d46909a8ea2489a98a25e8084783e8f250c9994b302314a6a3a6342eeae9472ce4cc6d969102314c685d13211e9a94d52409d26535156525650c2ad22d29a8692ce634a69655541315e55d2e2226aa8baac624c9190122e4acc684923a6a456a7a0d21e448d3d23ac484781dc439021ec9d98522e03945c8f30648cb886d264106b4aea2ac52c6914e286274b895d2aa60c9a8438ea52c9d9334bc6344d57129e474aa9b627e6b98927a9680b28f2cc9630ba7045557119930c5947b099124811751b4594d14b43154d2921c4a3957564344a489d27e36aa688712656491859d4f4b427a8e868a7ead81ecd144c4f4978a71632ad2b09ea3a4b489aaaac94d2d236cb894b2c65549d96f2ce6bcc187b2562ca5bcac8db0eaa79792be35c0fd3d14e55ca39072465248113b20e55c9594961509)
(k 9 27 0x1a49e8ad2ce24297897aca20e1c853ab22aea481c91e0af4e4b193227a48c9893b13e4253f0922ae4ec9f8af36c09555d3d13c89813aa183f4fc9d8958992729989a9315a452c9ea0e2ee27a839832f230c3909ea62398a49312041a521090b1291890ab62664fc48443a5648d0909d1322ae9191e09555c598ab9b658c50c9722629c90a3abe84757d4046b82929aa722ec488aaa426645255d06956c2648f0990e51728e1e44b4275132464cc55d2f20e4ac4251d084a5a45cac96923a41d4b16961423cac92f2464cc839572ce4aca19791b44588f4249d8a10e2534be884b524c442559099244624ac8af124344733aa2b2b8896b0a50d3d068a5a2b4db12b25a0c4988d213d23cbc84cab2144209071423446d86890730a2ca368aca9a4f4398851e4c48688921a57508e91e594c488ea76564cc8ad1226041c92305241ca19331020f22752f2561a49505391e5948b92d2d241c51cb492d2b259c83a5e2b2c48ac8924ac56aba122124a393f1760924786da12214a68aba3a22eb4a922aa25627d3d055d3d5e4998f2664ae96909d4b4ac94908f4bc23d174842665248eaea27415521083a7a51d0904aa924855d02aa7648c5696314e6d835a5a2fe50c47a7e0ee4c49687b44c15742453a7a51c89899a3a4c490834aba4b52f2ad6f)))))
(br 106
(br 128
(k 9 34 0x9fa46524c0a2e57ca7841ac61943d8711325a4aba7a5dcc8945149272978204991042c497ace11b4f4529913025e49f9951025c47912f13c498979472b659cb08d72baa588ba3e25e22c28a8ba7a604ae8935944f4870c2a5e8989e89f8a54bcc49692e2204bb89c90e52c4e5451ae51ca495d06222d5512f50c08f4e52312625ca2a7612f4e46b95d2ee52cab91f28a1eca1897292ac89ea5611f22e5b4ad9572465c4188551165757511f09f53ca193b122ac825d1f5e4aa8baa9610e12e10c6642889f0d65d58747c44ca7a2e50c17d5505362c61d5315948c0f22fac21131557d0b322e23cb095f2ae55491a7e1632444c89f24656889a760ad45d4b11729e52c8b1c69c829e5cc7937e978e32fa4ec4595b28658453d4b5149e8c1835d635d4b5845a8e57cbb93b286564bc8b310e5149791f52425e8fa569a817c56452ace12ea3a8a22c3d840ada5bcb19692964fc64d1b12648c6ba12286142978b09632929a89aaaa26a9d8bc9492c45e51314946c292b4a7a132918bc9551651d)
(br 174
(k 1 0 0x139)
(br 139
(k 7 29 0x54a8e1ec839354f45a55b356664a4851d391495a51b1691c45856f0c28e852c898ad33a9a9772a65f46b9672de63563027a9c85e1158f29256cb487150c0f28e96322656ca9a3e15b27a09f1a29e963272baa3a35d3b1755544f5451390b151cb09b52ce4f52d27e4bcb596514a27440923)
(br 132
(k 7 24 0x4d0e54515a2449990712e5b4c78812fa24c8e95509723aa38b29595d41354b0a5868a925e4c29332b21e449a3e4acb288eaaa35c838ea14b2ee474c7a3e5642087712f134be96b11d51c6b88725aa693f2761472f255c23d074bc49a4612b29421d471262729193a2725242e91d0ea51c918d746c1ae2d69c97f2aab38930d75dcad95f29651c9987b2365e513)
(k 9 34 0x2ae48c14d286d795b44d394741c87f2465bcb595711352c44d352664ac474a49892464b4b795733a614c892b46caaa8e149474c29910aa97899ae20ea29a0870e6535392ceb68c689e5dcab89cb42674c88552aa8ea3e564268a58575941672769c8b6a5e624b899d32224ca5a3a534999652aa47c59c53549186162a798932226ab89773025949d9331354bd2d0aa56497050962524d7015265d433826a4adb1e164a99832be0596a4470a792eb393323e312ab87314735c9792317d525393224d53d00f29c87725ea38ba95b2a659d1f0ae5dc51cd707912e9994d0a1a7245858ae25bc4e43c971126ab8ad0a3a725f445971356644bb90e28e2b6898d726a5cc569772e25bcaba3615248cc085535a22cbe87137a6c44897126a6343ca7a5551d2b252d79026a58af221cc093d0b134256c4583c8724ecde94d2ee272d5989292a386ba4630e4f46b83daf22e4c494925e162ccaae1261a2a39552923a8bcade1492de5354f4b51d023c9aa8e64cb397f2ee5bc9d93d4756311d4ac269655842968e95541c13d5851d2924cc8396b10229455d2305851d29297b320f28f89ea76152de9ab09e9494756305d22c9589e9612764cc9792b23e2045296b0e2a585851d29258c6b88b10e9a92d09a594aca8a13d2c661c4f53310e26a4f4a588715341d47058c7951d132561392c5ab05c952c68751ab2c6a48a3a5a2961669ea3613551ca48754bc2c452497896acea3b321332e46113d3224bc4f49314956c969550f2184c79335c51d2ca5656911f4fc1e49d)))))
(br 131
(br 132
(k 8 28 0xdb1029798f2ea5f44bc9f09620c568c52d64f4ad8b3a8e24cb18d72de4ac28a9789798636c4996f25631458d2148c5156105e5234846daaa099a46625211d454d6511f0514bcb093d2dea591b03aa7247cb79b531a514484c52f263c558d688b2fa28e10e49b3609ca6849a562bc1741a49309e1dc23c5106211423c590e21b96514712652d49092045a8e479a131e6b4959832ca485810a3b6628eaf859092534b28420542a6d697d19b2a4a484929a1c831e90a36258585532ca60cc785729aaaa7a25654d6712b48c51c51d454bc0f2628a127a6d8a48db38d1d0ba96129a5c46889eaaa60c2a55b0fa48c62a3a59c9c8a5aca19b0e2534918d14754511d0aa6d8a59c62044e92b25e4cd3b)
(br 76
(k 7 24 0x306718b92de514b08872864ec1351b24c9551c578e323628ebc8b0a8a21c46d492aa11e1c4aa8e32f29a821c47a72534738792aaa196f08f0f25551f47451455d3564408f46c174b183b13e9ca3a2c645c9a906236c187b0c78792c28e92630e9d91f15e2753d02b8f29789a93d2c62749c91b4ac9996b10229460cc38af25e2c44e963266918db)
(br 144
(k 9 24 0x3c8c34d4919455548d9632e227a1ec4f453c8f1535e43b2c60b91221d98a08b4d4b38e32c40f61d8ea11b45cad4e44e4718ad27c9588d89ca462364f43b11b2e44f4ad13d5240ecaf03b1c42a446c5244b254c18752f2382568ab172be89cac623648ca29991e41621e4c08a90ed35056a6a7186248b1c62ac3c9b62c695a3a2461c48bade29a45c850e329a2c49591d15a2a4c4a5e08646c27a3891659c54848d3d6a4578610a9ace4d4458b11354f57913931446c1948b2ce5c89a9392462f29e93313d5bc7513515e7192a2443a89f14a36ca48c312605d2ac398f62362c83d9520db1ec3a94e13e2b86d89f1165c8578a615a7189a8a1aba24c9199b15a4780e23a48d2b048c4e5175d53d29650cd59991531562e53519b2b42fa9e8538f22e4cd96b14a2acaf1352728f8a19c62469985f491a3a24ccc9331332b56f11b4ac3b69c27c5685c8ad076268499a230c7389aad6172298a51391355e49798929a3896307b4f438c3a8530750be38d391e45d497a9211f4d456d232924bc3896f1162e45691e1534e55510227a9593a0e34bcb895b13948c5e53332a2f258c5e5392ea45c128ba189574c505a49356d1d0b928a1c45e48f15a1d42e57723a38d3512f26a48c1a46123aa6811ebca726246154d2c448c8ea5632215a2c8329232d62943a8815e42083c8e25344e8e8826afa48c48d4508f2941a49d1b62ae55891abe1814754d4e473855a6a9e8aa0528950ca0e44e8ad2d247861a721a45485315e9e8408f627ca185c8a51065a4aa94f2a660458a6a23a95841a6636cd7)
(br 174
(k 0 0 0x0)
(br 142
(k 9 30 0x5bd792cab086d12a27c36c5b1e4278d106e11e358c30e611e498ab4e427c49b0e25e1883c88f2c2a6829d612d22a48b8e303aa722c54718b47c6284394d24cb7849a8a458b395e28a0a74e4b08ab186a38af13e10e49823d63254c889c9b6be8b19750792c651c54c30d4722e61c61c930965948f2ce9c8459b62a6585ad15e9e827a60c8f08b51c488af2ca0f649a72162cc991024d471c653c4895b4e54b13d332a689e89e91e644aba8a29a03e1d4688651c65bcaba8e3ca3602448f4f4689ab3321474f4b496525457a7247c7194d05881ec8f03724ccb84995e9e8914e42c5991a28d99113d59c1723c91f3325a45399727a6d88dade08f4f4a79432de46ca69751b6abb1e08f2c4bc99928a272688cd95a2e21f47513d10a4989eade0f2344690ad3324bcb794562423c558852a5231ce1472d29e91f0d74eccc8950af4bc1e54b5542e52b0bc91e35cc893d28a2c230e9c94b2ae36c9ea8625e5c9690488951426742da72694a2a2e15b28a2445093b4e48f8ad12a2ac0ba9ca3655c53d4b1615a463ce327a3d8a28588614e45695227a4982ac3d89112647c5c8951429c9831b652c718254488a130658a361522d81b98a3e9554d427aa296512a6b45152f0e20951752c42d9650726648f1a255c2780ee4796235c618d611e30c8708b27c154930b110e24c4fa96172578358af336254bc8b108a21c2a8f611e9789189359c594db4e424c5e4589652ae5a4c892f28a5bca19632c247a9a39c95b1a1c62d22966b53d0c24792b28a254b8856c7b0244b12aeb09871875942963c926184a284392a1623f91e6ac71827c388c35856309359c1c4af4e40f6b093936c0ba25457a726649a86129a48c6d9892f21a4489551395a4b79450912a4499560554f438d632b5810d105b0a915625432957122654a18bca6a8d91e27aa285595e0eaaa89e87b58c6349590a39d49)
(k 6 29 0x236b6b068f87b0e357c5d55518362c5356731e2941ccdb3362da97a722a423d4317254c4296f2c251446d172c64ec998870e24ac9193d))))))
(br 141
(br 128
(k 9 28 0xa7a9e2e95b16655c2c4a52da20453d47139286a2a7a27a5acb897728e9f89cac616227ab295352c2ca9e97d5841621ec98a7234aa795b2ae5c4a99432c6a4a2e12e0ea9e8bb15e1ec1762bd3d45c07a98902342bb89e8ae11e52a5e1562051f0625912924e452a7a5dc871171394f435c7b3222044394b57451d2b2be0a4aea4e451d631491941adaf1391c4579314f4438950652b4cc9832be4bcaba461a15142051728e624ad84aa8658445d4914747c958d72be21c9190a16209915a91891322a787315624c5994b2ca5143591f16d28e978af2ee29e5dc8512e1ed2d09728e5dd130c8a8a51cd696f2d210ec489e8d629e899632b627a9f89eac212e9c82ba5622cbe8a3aca142bb839abe52c6ba1213235c3d963166514b488b8e66442c92f0d11044bc3713d2544292b2860932a4a98d725e2653109eafa624ce9431324bc98a921265d8cd9470c6124488712562bc4c87b25e3c88496148c524a38d74b45a42de47aea4c42ed2f1ae4acbb847aae1ecbc95f22e1c4b114f44d1d)
(br 132
(k 7 31 0x12e4795734e66c388c30e62bcc18a395a1ec90a7a1474f4d747423c4287d12652ca68af0ae25cb887b12cb28a38f23224ac8700b25486ba421cc5784936a9e8572e25943c88729a1f42a46b47442b1e28e21c3b8d729a344d69452e2614cc94913d54cbf92b3069c97713957cb588114a44c2ae439770a151c5bd1d11d1f44ba5e2725acab8a927a58c4bcad25628aa383b1268f89e897a8e5fcad94f28a55cbb94b12647c6ba7e23a4e523)
(k 9 36 0xa689aa7245c409452be15aa383db2229e45d2f12f2142c4579792ee4a8a3a560eaab823d1714b1ec4e42b68b9312f624ca195d53c53d7f1725a55309e94b45d8f13d2fa48cb497f1c448c45d390e266ca192d2fec385742a54f14564c598a7ad22965a57d14f2d2c7a7a2629697f5c454c871394d44f57915347c1729a89aa2eab8688ad95abb88b92d2fa4282622da9ea2e318ba94966c58d4b1232c4ab9435bc4d49cabe4ac5149a9492724acaea5e2ae4bc4d56953447c8b84095a214e348451c4bd39296b085d86b9210adb1213d21c93157484a692d63cbb8b903b292b292b17d2154f3061729a84e4a998928a0c4ab9212d2166549312c63d83d93d4d43446902e8a111e9e81d8d62424a9491161f49302545d24458b1a26a0d2be8c227224d651212e4126b2824d7528a6246b8952864e4a994f4f4791491d501c8ba50a725dc2489ea6a594348498f2272588ea12642a2e2b601430e47b4e5172ae2ec558494f57d10e35cbb96508f2e4428e22925841754f45d2a44f4ad0e221435d2b2ca534a187925a2e56f13508f05d5f51729a51423d392564b4a796f2ee29e499132641214f4b99a70ae2c4a48ba18f2c244c5d35c24d3914f5d453d6533660d7915b16f29a9093d2c25149a9832729188b84851724ce301d53554c8b85d31a534bb94f2965bc71a5e2464e44995b57c4f44c8e31862ac59a6a22cab9631621c48b8d725e1f45d59b2965bd611a2694c494d28a254a78cca8621413d1fc3e87934208493186664c48ce8c207216847aca3141dcb10d21a22a43e8920aa4589a8d10be1fc438771622ccc488b1d41acab08f38c5c8548392144f4994e411e2acbf92f2a65844394d2fa57ca59690b15d4d28b928a2da584b48bb0e4b2a72c689c8558932de34456a7a9184c8e329696856a561392ca1653d25a38c1d4bb2864ac9788534e0f54951d1d)))
(br 86
(k 9 36 0x11f09909317313b27a54d47075155752dea18af13d51438d1f14329c595690a3a7a84a3a2623b84251d0ea5942c2a1ac628e809452ba2755711320447c6dad62624f4b489d45c4f415d6d42e9751766651728a5549694d10ea18592de60c4f57914d4ccaf91f1172a421d091029088ea560908811ed43132274848952ca21c9693325644ca385b0d62865d96b1866b8e712105c94550cd495d2d235c53ce32a6b1880a2e4cc45caf11d1c69688b93a4ac8fa6a25a2029a9094fc4744850948c2a6ba89d09d52ca7a7a63c5093b45cad88715536c45d570db47c2488b97257c44c27445cb92ae8fa6a2fa6b84fa66594484431134fc25d472c218647d2d0d7534484ab25620210c9f92d23e2bca28b913a35c6da4625a848e702c8ceaf21cc4289eac2ba8538922844c8b9131594594b0ada156388a791f08c2a5451220594f4898952be514428e71ae47c39032634a7a0b4508855d44c9353422e40d2ae1730b2a38a713d47ca986127659c6d8248a72765582197228eb28e722eb18998ab42412a6895e8e8b284aa3e12e90835a2e4ac7390920271a7211f4b44e4710732bc4e947226554a695d0b25e45a491a4211f28a55c2329a4ccbc89728e0774b490ade15e1c53d424514275394d447825c9a887484b915222e29ce313d0814244e94d2de48c4053117238caa95d26a13a48d210f42d22e4398af10a5e4548814844b96722e634b293d2264fca39b615e0af70c6d9722ac808a92124ec508e311e51d1d02a8a954c1d4b90538ea57824a8a28a12a9094d2d2475670b90aa558b587505d4b58d05d24624247a1210e7542a8a713e2ad4706d27a154a113d4ec27c4a8751422645c9b628e1cca28b91b65ac91a7e11d0e48b90138c0db2e447da74849d5d52f)
(br 149
(k 5 21 0x578a54bc55d351725fcb587f1165bc4e9632c24ec9f94714548c4754d1ce35c96943)
(br 151
(k 9 28 0x12e5148b93526251c8e92318613d514af08315c1063b8971ce5593f1232ce09a84851d092aa8f9170792124b48e91f26a48ca38873268096623e4049a82cc7712e9693f09744c9d9173141064f8ea2842cca28db156254404831611e4a182cd0926aac94d1094f42853115945c5256920414c4f9721751e4578a3a3a7184248fa5a1c4a196f22e4c4aa93527420c5387706e1acaa88547cc3891a3a12a1b82fa421ac5727e246484bb1932ac474971652e429d47021d5315c4b87717629c750a55bc2953b1092de89821d2314eb08ab9c639c06e332808ae4d45d8970b94744a847d4f484166515011769f89d2268b8c30b10b34047310108098747ca396d13a1f4c596f4245bd212762028b8a2a6a212898c995658428a2b8ab8ee51c7391712e58450a3a2121647511d2e41668b88728e30cc9884a269f8e209c85b54cb08751e41e51334a634b794b28a1c4988f25b4b994323e5341c51d2265a4c6947664405ab06e29447c5d91323a1d5092ba10e2ed2d0754841d47311f0e64748992e2024249091d4ec40461a7e2b271b8623a2b28b83caae14238c2da8e33245d6f05d2ec1e47f11725c4047189913e4a81e5351c62ec5592d29a1b830d2d0544d44b94714e3587185e49ca3a2a95d25a1f4b107123e0d1404419492ca5749e8bb2cc4b8e718651d6b1594ec154a50e72ae1863a82e8a938c9a897176475210a2a3a28eb088b9c6484528b91ce2581dd570f229c73a4626a13e8f84051d2ba294acaa6202919210ea1cc1d56121c4041d53912e64c4751729a4ecb795d1ce898ab88f87b2843a99315328e8e9130a72ac285611135bc9d88ea428488f8751c64f48994727427a8b850a2651c4393114e274a693b25a30d3f5d48f)
(k 7 25 0xc31265f49a9ab12e55c8f0b991e39cac93b58c45ca3a6211e39c9aa464cc26a8e91727a9687388211e8f93f13d54c7723d2312e4c43d88513e2460e943123104b2847a5a5cc0f647a2622ea791f0a7a2e4f4b395f28e4ec43953515011990791ecaf12313b23c23d1d4244043b89ea3a1ec739560974249d09109755c3d9171ce718b9))))))))
(br 93
(br 106
(br 132
(k 9 25 0x2ce514a693f30e23aa39690fe23c870ba2ce91933236063294b79470b230c7710e5ac998968b28f87f0a52ac5d44f11e23e6882485f2a21d48101fc87294b303327c2045151f14551cae8b8a5a4cc9d08f837514999521222a254a3a2664ac478cc89f09e4ac478ab12e4488d092152a094d1a21d48ea1a04bace8f96f16627c9599309f1243aab20b3a9e3f93310661c1b8ab12228e2785748d2f14905290e51d2f2aa56c2452312e1fc9991d15a5d51112335c4fc54c4b4875dca697d0fe083294548549020fe5989d2aa24d6713929aa38a6896ace4453308da8e6ba2611f12b28a9792317b4e4478a3abe2ee9f93313311c4bd6707761c204912748e83717f2ee4ac4cd2f10e23eb591b0772446584891e5481f547077274ab056d232264cca89523f8b388715c23c9c9ae2b64fc9704bae22749989311a2444fc9797710e5489f92f3444e4448b223e4bc8114748c4fc919ae28e8895a1112b43452b5a505)
(br 150
(k 8 28 0x2b21229f848a8e54ca683b8b94bc27d610855442e4972822268b8898752824acba95a3444bd1b24647ca49671522c412232c112a3a5eb38b311e27d4925e5544ad6122250ca68a1b122ce9c8b39ae39c4bd1f097af62cc498a92e5510568dad483689117c524ad91f1264ac549751ae5dc2f8b625e5d4b4b6214d53d3315b23e898a796725e8b83088914f154998d71ce1948b0b192244c2e58f16624c569113321147508708f63c308752464444b8ab2151d054a5e44c999bf1ae2b24bc4d16264c4cc970b1286a885888131e48d671331165983c83912e3a85493f24659c930a09523080772c46d58c229560a910ea09231064444b8ab21444c2929796d2ca184959412a43c94a8681224188f1562cc569514453d0c6a5e534b096b2ea22c9197f23645c308a52ca4f54509ca222263688b2ce2c4a094928a2449d)
(br 156
(k 9 35 0x5516767c58a7a44c319a525e08e439526341a57508f1623681f09e19c23c7f1861221523693e0ee23c2387913e4984983c93e5c82490608f2c44192e0da152489560b124475474162488fa1562444f88b0ea25c852565645285549e93529220cbc94a1541e49f09e1748982c922166268392a25d44787d0d22ba3086d1a22ad1108512e5444588f2565743e8370925243684784d4a50565241646d28a2148988f08b1f41485887225ca88ee2a24f852a7a0aa2492b2441e49318b18455c4f96612248c69156345010a094a184368b323417d1dc1b5670493441b55f25e2344048708e0668889e90610e5481551d25e444a0aa22222c933244338b3aea1d4ad04389eaae4cca894744436848a3627a8b9bf19344cbe812b520a4b084111647ca28a92ce2c49d0a4a8e35ccb8a392f4f42464895a21c298e70b1a468b8972862922a4568164ad2449787d46c12c9f26606b1a44388b1062ac4b8750fa244a4a3a06ba9246c7710e65c2753d31627a8b92f28613e899330a9474244ad0825880a24889d28a17caa91e1223f86309d21c1a41d09d22c474970912acac8930792341b89793eb08b09492e448d2b0ae8ee0b25696916627c9992b2b28882a49d1725941dd1b2661b49589121505)
(k 9 34 0x2928d8a3a565d49788b1268e9532ca59ca1851d05286a28a3ac223ab18a09ae5481bcab89f474cc88130e1b4b1a2e14d4ad3f0a79632ae5254143446ca2b022ce89897905226204a4a6620a4fcb191b29a4bd1f054a0a4f523095859a3e5e49e933414a19131624bca6ab2058ca4945266584958672bea39932fe5aca18664b155c21c8b8998da9793f5a4409592a5350ea2ca05b2c65e4a28d71ce55d050a94bc4b84f1661d56922e47c5892318428e55d1d1ce4fc978612ca2c48b91315747c8d90d0548be28e6a4438b918624c7394f475350921d4a68971e415a1441c89f11f07a0c4b1091184d49492ea8e88105249122505149624468b321a12f15a2cd7707e5f4c789328225e63cbe83694151c0988f86e25eaa95b0fe8284391a25e9994308729e4d44711f4f429e99a1a27ab18ab94711a6452b10525e9184cd1d1234f4d72a42a4869721524f43f93312e50c9789f246ac88e84f9525d48693309159c1752f05890e8f854a4615245855ca92ac474971061525684393d5144ac8fab20da308751661f44288111a3125248d96d068a929792315a6145055908d9529e897a86236b490d414434b90ac9223c892a882668692f30e1ac2b95f1065d45894d22e4f4a4ad2528514911662b48993d574256141514cca3e6a455d790f250c282a2923352978ccac228aae8a287d24427a91b024cd051052c635c458b129e8b9132745e41331e4c68ae89f1124d41c8412aa1a5494bc224a897d116634cb8ad27e828a4b5220a8b882b1227ab189e9176044f51327421c225511262ac8990a10e664c492328e45ca523a0dab4859172565110a50432b49a8792f225e4f856aba5d4ac8591662c501))))
(br 101
(br 134
(k 8 26 0x123274a18652664d448c58aa22484e91a59c4f8a52226a48e91332e6146880ed230a24046891b2225a43faf22c296836896a8a504a188d56425c528b22620494bc1aa4646cc9097a2635c5884f8d74b43394316914222cb38792925641a8a528a4142c2b4a3648c9696b1674bd4712f22619c370898b124646cb39970dea388d1ae2386b83ba462043394325e565571312264b4979a2548c282356f2ae9794948414d44d2f113149294c28371a258caa9752b29687f16f4844bca12a256c4bd2323a35d09)
(br 141
(k 9 28 0x4bd0114a584b197f2ee57c8f93f262325452461424bccc9432923254710150432551091534ae89d1a92ee0814bc971ae10e8e87f0de48d0904ba7a48c6b91728e2346493113a27a488ea0a54bccf8ae9228884753d4d40874bc3791153c21d1d23e96840842881284b286511e234548bea023444450905491e198b31921224e824487295130a910127aa28c90f2274aeaae08f15e21c45c910d28e8353121c4a68ad0f2234509311354e4ae89d091294b106118f23a3254f26215151429eab8af2149ca4629ebf86bade14127a624b49572e26a4be88f5d448cc9941514515310a54e45151d45c2d2d09892e258ca1843a822b48e9514b4143294d7534888578549ae2aebf88112e21c3c9394d462c5294f4bc55c55d3547c2de97abe908c78a4a6a2a2979231474e447c5bca55a44847f18d4f425c97a1227a4bc9a9412d22148486728e4e46495b5142b4ba98910a28a9c96f25e62c578a3916484a918526a2e6898d723a50cabaee2d2634c595b26a4bc4f56d0af514258cfa86242ab97745d05)
(br 78
(k 9 27 0x648b78f25345283c91748454d5715d27a2b54523e242128a996710a1543a8ad2c29c83188311647c330459229f856a8229e44457a4629e50c9e8752ca554be9611573249f94123ec48a28755241a4d723ea288b2a25743a9652fa4d4468a095348c4bc88a8661cbb8239ae44c3e93f0915848715209ca42528a290227a899a516b6143693f266544514569752e6918568ca3242a9650ea2085448894d624b386d26647ca496127e1d4899394b412e978911392fa4396113314a88859d215541028fa8a0d2514998a7a42918899ae8487055718d214b993f1ae1a44f88730e5dc2792d0aa5044fc754c45745f5352c44e44b47951c0daa894513148ce282a54508d4e4a0a8e226d585056157455d7d2ee242848a0aca0caad8472660924f4d497d0da11c55d8515a4cc54a3e14115a8f8ce2262bc3189f11e51cbbade2c62aea39452425bca09091166b8225212e618c9e949266a1897890ade88832857a8a5f4b59531520e4c095b28e5048f8ada4235c2bd231614c45155745d05)
(k 9 28 0x5148b9421dc8128221c9e91315e4d48e8474234b1a0a4fc3c91f5149892d08120a2248508142445c3f942117414b08d725a102809092824595206b4f4a089190e25cac840a121d4a68792ba4b4898a12aa4d491023a978631024b4b58ca48cab94720a10a4689727a285452626893909794244c21505085474328470ee82901066226415392a222ec38a1abe5643f96f0774bc45d5727e2a619d1f11328a23a2298f23e46854d5722e35c9790148ca91312724b84f91d4b44148b93f23e53c415130ea4b4b306f4244391e14123a3248521221c5786515c05792f514a195244c9c87110625a47a2e2c611e2596f55c246414ab9525984b49793945cab92211f2bc8714535c4744f88727a9a8970ae908908978970654d4b993d27e4ccb58775146b8998ae2125152312f50c4bd131214c42044397d2621dc2b94324644c428d74142c6408d713e4fc809135bc5154713f03c8a9194ce90514224442a8a8b9392941020cc8e95728e4d54514a1022952f2264142c84142a90123e1ad452342a4890ea0fe5089727256850c489174749191f2624fc3c95d0754e42a5051055bc4b48eaca11a908548c2284b108f04924511))))
(br 86
(br 132
(k 8 28 0x9f8a0a7a2bc4f55313d61c415611065d4b794f266554ae8a38d728213f415395344e5231414ac968c29392a25ecb498f30e4ccb795f29a1528291f2aa8e8a2a0a5a53f1265fc6b9792025bcc896128e20cad94f306574aa97525a5ec9991d5dc5340de5f43a90523a8d8270962945596311e4f41262ad1f226554478d725c9992b2bea088eade4b4bf88da469083a885102414998a513f30d111051531415151f2264ac9991d59c2442342e8af46c5085089606346ca993327a59ca514548c21d1109e9011425bd5f2664082348723619cb3169102c384cc958712421247727a244ab0872465bc408b315651c1d53327429451c5290e4445583b88744c8308723e20c99833a424748991110a1569690125c48c30d4727a5ac4b985011b866a4ba897414898c2a22b0820c54a8e44c8888123d2f)
(br 156
(k 9 31 0xab054a8e91847a9e4fc4151726640425e8e95522e4cc8284284613c1b45591d24452a2623a17523a8991e5acad90108e91e9a855a5a4cc52b321134bc5951762c4bd2b12d47c23c828be952a28a28c18ab4153d045c554d4a192b23e1a4968a52661b4b10a39134149891710a5746891f25a2a49d0a79171ae4d461afa8885f54505260c5897913d1a4579432664145288f8ea2c62c81269e93a58d5309d35c50d5b484414124c689f90a54411d3d51c0ea4692f45c414d714a1228890e104bc96323e534528af2be45ca796d34a5d4b287f0ea6c4590855744449792b23e1d4a8a6a0914749a9510ea4142d10506b1dcab0592c498854852922968244a2a0a2bc989172745150111729e56d2106d050a6a2949112f214165650854c49f91f12f4041d5110754b44148891d25e47ca3aa20d21249d25d1b08502691a548ad88d484418711214c41fc7509d13c28a909a21522e84294a2429a88ea5a0b64851117327e1544852f13a4b51f12d2c422e4449d12e08aa284eaca1c43f8551560ea428a91b421417511544b9)
(br 92
(k 7 25 0x5ac4b5431350bab385d23e3688f19963c9583a94a57c5449315135c8b95b11d5bcbe89aaae2d622e499a29088b92f1264145288d27e51c2a8b223ab084388fa0a12621d212a420a978baa42295130a916f485230a3a0a54458818c8708d25c959431262825ad4f2460c66b833ade28a1ac5488d2a64bca189745c6a4a54844b467d135841d53146c234a196727e51c5452f2c240843836a5e44c18c752662ac40868926226c084ea0a29511)
(k 9 30 0xa28d1085484414490930b654c7514223a4446149e84755127e0f40685115e0a28893d20a9a8a52440f82a85a5d4248ab8a08a8af22a2a191308553c5d54d1694f418ca546cb3a4220a2140ec2ad054841c45506d4f41556712f4b41b4495142ac1dd216248912111e236a296615626a8d93d06d09241491164414448750b228a21452a42234811211941145454514259cb2815121090a6a8d9170924ac46d6b061b22918a8a2209e558349022450517928aba822a5a2f22a8850490c6128228811048993a2421691d44856725e448a7a26284be9512c21932f29a828489214528478ea5f51103aa42588284a891b2ce2c4a994128a44842a425d5b901d56928e4fc9998925e4482d13a284a897d2c2d482a28887528a4487224298814a8dad22749e93f2ca51ca8933262584491116655d0a292f2ae4456912d44c5283490223c8b897af22c43293540448447c90a5e154544908494d49593d30e35c4158912145c35c9786622ebe84cd054c4578332fa5944296f27e4c43489329e555771ae55c9988d0aad484d458c348909572861a44290e8289329e35d1b2aa4c42a8a15a42842da43963544b797d0fe5549993d2564c48ba8e0d20cc4691f25e3284bd1b4b447c10e9792b2d29093d25ab38545452aa51c9892d11a624ab96f48c4d4989210fe35cb3917090a36a09330854b5132c225e14344c21449a4227a8292f07f28446a368e83b86524610a15e35a3623689a023522faa2825a0a47c1252f27e326cc913199404b098728e10525e2489a9052aa908979312821a4339354756925a32250c9081b99b4bc5d51327a4b450d010b4a3a4d491b0e0ee4884711335d5111b11b414979131ae4b4a123ca9))))
(br 179
(k 0 0 0x0)
(br 136
(k 9 29 0x245052d244c308811260e4598ab24213f262544a3a0a22e4f886a5e4e84e8448da4384e43a8f2c282449f12630c4b91d156aa8aa9a213515d5449d15d4fc558ab9420b6989592d211b275395d44bc9caca1223584e491172344b2a5a17d1169c881139023272828b612f4153315d1554e46b83731ab68a885b0d21248b9391722048da262362e47f03452f55c1b91b2261a4498c32b218c4089715e27c3f90e07f2946b17d1b446d6912f14a21c21cc9244594ba95547446c565332461aca394315e2ac2e4478af15650cb4a5e21c9f89d0874ac48a5a15710e544570d62243f8af05725c9c86918624c55c8f03ba5e8b91d0412ac4f89148485157149284c09a91a25f45f5392b205092216aa22ac96a7a28e13a3689ca8eae91d15661c275651ae9987f25655c26a4ea420f29e88109d25648850d212242de90895a7251c9e8815544d56909f25655c9085c93a2241ddbf3521d4b78631022aca51131223485c88909e0a43e89093a4f42a8822aa1229096121aac822d7321a204479171124f46b0be8b911e22c368930f22249d0aa5348e8690d6204b48ab34444c8b99227a2444f87713d484871c4256509852ea594578c914a2565544cc3ca8e4e49e97d081242388a394f2264f4a509e4fc4849127427c408b315e1fc6492121c44c97b161132146495527a2942794f24255828442a5e4f4d8847b3e344214c913a4851b10535d0912d055a5a4d4ab9592843089110e5544b4a510222c648544a114a8284149123a9e8969a21723881dc9794a23c6888148423c508912cc5d48292110e24c9e95511e156528d14245d)
(br 153
(k 0 0 0x0)
(br 141
(br 66
(k 9 27 0x2d64acaf95323e474558a112eab94d2d618c40a5e2aead8ab8a94044bd3916f5745ad2d05f0ee5044394a2244b8912562746482e9721c422c87484545432c2404c185ca6212e21c795dc47c2829092b2c657cb09432babb91d0fe5bc918d625ac38958a151c2a48e8a559448d3f0c9a5e25c082908792742a5750b1aae918a896f3121e49f9652e421c3aa8e28e5085484b2b650ca894d2ea17c918b928e524c39631ac4bd1d4342023b87908e1421f49712f57451d3f2b6524245870528ee5244e8794ac9c84ba3a29e9189790e8489c88e95125a548a514d4249089d44c10e24254a824e4b5845a3a2bc53c5d0d6594475471752848093f35c14156c504a504127456cd125e50d2127251c809611428b8899691515144fd5b2ca2b6a085b57347c1b49314129248c891974842bc649872465e4a39a25bc2e6548a298d13a50921065324528b09722c230c3a87f22447caf07d2c24b8514a115268a5e2ca58cb6a2e24213ab0a8623a1aeb28a296909d21c4898d51cb18b4aae28aa685c8d710e909394ad05)
(k 8 25 0x9d08b9211748084b8d65042f82e9864c44852d13d51c468549662ae4383c93a0931e44086b366684b48b0a8e15ca4a1a2ae5044888d27e51c8086535d451210ba4e44486b1d40ab484b08932624b4baa8a5c83a89ca421741d52d08a4042a8a92c44bc4754744c16b4bd452421d50904bc9116650d1d33e21c5c93d242514245571ae4fc4bc3b8909ae57c44c4705521c205171414fc3e93912d0d4a90a947c484bc93933e514c393f28e5248989125e4ea6a05752107d534598ee424a29222348f9572ba249172c25bc33ea495f25e58d23141484a18a2a6a034bc81ca722cc9d1723442724e92613a22e588b90ae344970772ae2e8810c328e122ab9562c603baea2490e13a21c5f12f45c9e843a7214289848b0e5480424e887524a196d31a50407569161714d893d0a96a45053901dd391125a53f2de2cc1b9220a64b8489a2152908ab1b505))
(k 8 23 0x2a25897548ca78692ca4f4a387112147c9d22628e868a8ad221a9685e4b10b14851d0b12ac40821d215640ea908d108a154c4947097414b0882a3a2424297216220a488850912464e96b23e14c8b92125a23a689594e4808489451561fc245972428489189114d4e48e838a8e28aae855a6a12e45d2d04529a55d0d1352742ea102a2a8e8482289d212434751450d14248091d25a2445f2844e49e95511d54435823421d99154d29130ca2ac4f9591a514521d472f2ba889a7e2745d5212822429684395728a4850d0870fa8482e9230be1a4508ab2124e4d496f13e4f440861551272245471470cea0a0a20a1243289d2425bc9690d2c44148e840ad6484b795945ca9))))))))
(br 87
(br 131
(br 144
(br 113
(k 6 16 0x9a92f53ca68cda8a2aab78a290a15a0baaaaa65eca5897a7229e8e8a598f46cb18bf93956c4d42b5550ad574458714cc5aca99092da29c6294523a4d53d)
(br 101
(k 8 26 0x6512a2c436849155234234a907b35c8e86f222152648a2a6a58c4bd3905d29a4d53307b0ca2f82547310e544224c9092538378a5244a786892f15a9189793e28a10a6493515d26a34453aa61929189195208a4a899a221090723dade2466186491a2ba344a514d2c418a3d85310662c259451e49d11f0acaaa4cc5499f28a9788f9514d454d89133574167174a8983212978515550aa2346195d54c2486f0ce53d6f1335f41ed8f1492d6888688a90da3144e8b112a5e49a9390ce514a48491395f5231892720e2a08492124453d13d474ab05156f13e246a78870f652c8f8ca574999160a09ae2b44294a246a68a7a9247462d4514f544295970a932448cc51974d4bf848d7f22e2aca69412fa52d390ad1928fa360a94cc2941a436992b795113e4448e96328a46d0d)
(br 61
(k 8 32 0x5695d5bc168490c91cc5bcb90961c45d50d23627cbc886ab61946291f0a9aba75c8d9a136617486aa20852740ac773666845885d18aa693915d05a1d44886529aac85bca88a0aceac8452a656d4509128a274b3a2e22c2aa13a20cc91561cc5c864b0a19486854ab2096a29175044585d1534e458afa1672dea195b29e2b69c8a1a565343290d3663142eb1e07f13a086418ca972002655750b946c1a2a28ca28a8686b09d245410ba1e4629260910912b4bc91f2664344ea822c4628de09a1225688baaa1e4458b10a895a548ab29a9e8e70851121dc2245695228a3781d87229a2589c9a22c4314c90a912454c24d412e41e49f12b18a86842a5e1924882e8c92ad1d0a593a664868ad0d10daa194d27a53cad9330f22aa489394440893249d2725645885695213e574b911f53c2b4274c556c1e4a709f15acc8418ee09d2c4549562d22a4a691115a564cc88324465c47cacaee4bc7396b51535)
(br 66
(k 8 21 0x15928a27cbb96b1224343294b2d68d8732aa2e42490d14a2363b8c3504514aa89f106958e70448e62e52f0d11264e4a68c512a27c3b93a25e888a798329630cb3a2e2861231548d91d29a24452a8233e978978772565ec488a5236568564a5a825e497897a2e294a482a8ba50d4509d14e244274951ce2955d0ad13a6189794d2863cade1532aab79493061262f639ab628246c2596b28aa190d12328a1e4aa96b14a958ca92b068a36a88c52aa434889835dc73852a5e30c6b0648ee244514a90a925486835895534738aaa220824f8b3a3a22c475792725585555323653c628a530e5eca5839a5e0c924cacb1658c46d391720a55049789d29a6846188bafa2e45691b14f1bcb1a8a8f81e4918e6041154628c92ac5048b0953443451115a068aba29a56aaa29420c792743286297239d33)
(k 9 28 0x9d15513a1fc9105520c3a8870b11224584e9ae1221b43c93e0da1e4418911ce27c93179162ac822c950ea2c81d49d1a4275090952341e44e86b9671221b49306508e4f88d8d611a2484a86d1741e4b118116f55417d6b23a5587531412a124ab0ab0ee3089d0f252822c9f083274688448b12acb90a281cd45224a69855ac4249317d4e41b84eaaa093272a28753445543086d2545545905d5a40aa27d55324033555532561bc1cc3f97913aa28870d6244449522a21124e8a8a8a12461a6a1692540735443b0ca1fc5d13a6a4d797b0ea35c358499221dc24a360872a49a8418ea5c88494a568236328c52224d5512c627aa58a297f2ee46c7325e29a0ba548b395a2468d92f18a3242a4a55bc236a092f22e8f8568a50ec16724c1985f514ae9a9244434b38ea0ee24c4a8e70874bc4689f27212a348ca9521e49d03c89a9124e86b09f434538978e66181ac910da1064e85284e8d24a84a91a1434e4a92ac514d10f2b785914e62cbe88d2721dc3a8439864d4b491b0e627cac8c90ab3142acbeb0613e86841a3e2a4490ae9691525649515a1942787518a1569a8410f239d330449520824e8870f21b4344832e467)))))
(k 9 32 0x6b2463448888b12a1c4ab302222ac832d510444443b12359c2787910e4cca58492c64887317212a51438c3c92f214ac9332aa0e69a89a89310e6242a8ad266564b914a0a5255110912c2514bea569c8428918711164ecb295b2ea504629350de59cbe93d2d6294aca8a3281b51106d21471969296504a99455744d44d44755152c9e92323e5bcb58a52ba8d84f511066d6113d5bc568a51568894d4bc2922aaa897d2466246194d4442081dd111fca994b59c2ac4e57d0e26644287f0521e4719532544d51b2822a68f94527431447545139594b189ea3e272ba9832ce28a9d8b92de48c2729aa5e5644e91113d1725bc458332b2504359692a646ca2aba8b81e4368d12469c8ab12a5d4328730e22e44e8a52c41514754b14b4ac2552301251d4d52f14b3244d48d87912f59d7911d05e58cb10c924623a48c872a22c41a89522e4ac4751b095344474bc9352a21fc558c906abaa7223a514b198d272aa95915126a254a58a2b3e58c514ad25608a8b88711746c2ad3911b63d3d13a4cc5295212a12b2deac94923a2564988eaf2a298304aa464e84ed452de324c19792b6524c691d33e5d56715109d5149d9434cc25e54ad22a2594b4a6a46c2665497b2c448d11434474514534998c95649595d2d65bcb0a5e13a16b1615bd4513a13a658a2a7213aae839a3a978a912622c272a2891256ac8acaaa9188e8648932aa28a9191d0ba282a8a564ccad9754344ccaca7614d23a5bca095d2d6979392762ee95a96049a3a284c595b2d61c44ea8a4cc6296f2c25753d133276244429732ba718388a891d48ca698f19227aa7891a722d6b4852aba246a0897a762e69989d21a558b793d31610a2e8ae8f206ebea222565ac4f4c523e27aba90d13d534a292346d09))
(br 115
(k 0 0 0x0)
(br 101
(br 139
(k 8 23 0x13926a4f5452625544bc4bd5312f5bc4f441a7a12d6b29e4bc5b56f12a48c9d16f57450c504d487729e48c9d56c29eb58850d7224b49592923249192f194286a29160db50d1d17d2869aa421451429794b23a48c48498a3e56413aa29532d25754f28213a9a856a7a25e3243253128227c8e9520daa1827d3d06e24636a728293f1352d6564b488b2622ccb29391534f4ad8571325852d0651414bc8f9392624f427c711662850103297d514274a50715542752327e0ad485412b24d4b4961071404911212ba5f4649771325949892d4444e4a289caca28a979112ba0da4e9530a948c2b44f539414444a2a62116b78a493d4b427a528ada822a6a48ada9e116a58b8a7230c65d1d15b12c888ad96f15a9189ea6a116c785292e08b53c6f02fafaa192f4851b)
(br 143
(k 8 21 0x9520a17b5054526613a13a828a693e1054bd450ea096488b5a722ee244ab052a5e808488750de4045dd7d46c4bd310790a92942ad050960f24e88b23613c22c5d0de84848884afac392e156918a289747427451436a1255420a4b56726a908a28ae48c54c2b4828592461d4b8ace4c4564528a14252f10919241450a5ea289ead25d44f93f26213e9692326ad3890b0e25e1b82c6b39351b625ebba8a48c91039a424bd391090b34bd1b1672364c4344731454e4b59872465f5011670e648cbe9394748712d25e09d244568b3a424044593523a415851536a49c84052f2fa4744908920219c3a8492fa4e45712161c48c8297d4f4484485535aca7)
(br 151
(k 9 23 0x918a48808b10ba60d2d12a4d44b47510948d0d2a21454746952d0e24e44e9092ac1b6b392213a266bb94f23a4c4c59592125a45250d2728886495914a0fe91933122a984251146c554324aca1a0ca4352303693a888648cda62366a7a364384ea8a54c96997336634b7853c565451dc48aaa0d22c44388e15abc868a8616f324258952f286865d6f0d6434998d12862cc570ab474bf839a72b391b48412c4b4908548c911a294b689523a21a998969062b42ad3d0c92742ac90a9e3b8b7922b391b2fedf84e94214547443852a3650cb588ea6610e8880b94215c3f92324254c3711b20a5acac84f91d09d4b49c9554441b5533162e650ca995543432e5555148429a5583587b10650caa92d242cb9220db2d6cb8a8a3a4e4809a727e5645290d5142b4b494f342534c293921a5646d9652122028893d15528a5342e88510621c399214756725c51456939262594266bfa3a112a88868ea62c5088717f424515230ad23a4e4b0a2214a4846491110e284a8ad228acd8a2a7a2d228a8e9112468088e89d244a7)
(k 9 32 0x2ac3587912a564888ee594ad95320a0dc2b92131e5fc9a931046a464848497f202474a296526a4c46711d14f2221569cace29ea697f0ab63ca2a661514fc8096d0f61ac3c8b10ae1629692131e60ca99052625949ab6e1cc59c4aa1a46c5044d53f2a44e92d30e5fc9997d28a564b384eac211b4846526a0fe8688d19f4044850548c46d390f62b23996b14f44416226a3a6b884891a7e4c4bd9211674048e95b28a46c87086a4653847446d112821ec558c92aa19cb09872ce594ac8db3065ac9aa9e1ae96b2e0671412ac4690121a124368370ae2c4ad95314f1212748693d2223b99f28a9190531e46c988b3a6613f54cd72d665d6f0ab2022229f955262254b790d099a7ea095920abb89086187346c8e8a752c4448293114f46c3988d95666c222969b6434ac86da825ac9084f4a0a9e24496aa61ae5056f14ea18889451014e49085734e12120a29e88a469e85bd232a62ac9ea1252ca18b0945474475972821ae23aa2a6a46c398869095dd5f))))
(br 136
(k 9 27 0x13327690a8657ca89bb13264cb08ad1721725f53931e4ec489091773265c4a6895aca36c9d0990fc618a892d5ad67262033a1a9084cda7156969631a7474809552124e44757d1224b84e9211652e487048861a4215c9991d212b38532fe91896848a7a67cae8a193d484c08a5292534b29310fe57c9592346c3144aca52924d49889905dc854841e49f2aa264b597218a4a90527a4e48489090546c1ec9135c1610f29689112a2cc3f87127430d232de1dc59c489312acb48ad97746c1721dcb096650c458968772acb493313e46d2b13935c30ca712d06d2b24389992a86a7e2560b95845ac9f93a236b492b1b44f539109272c58b2b326d420c55843aee4884ec2954f25d330fe16b11b2e4d3a9e1c4689432aa4ac9d8a54844cc4acb929c2f2559774040448f62b49d1325648e92d262bb87f2d22ba29c999432b2908b90d61c4618ab5bc12e418958ee26453898992474aa9010fe868aa85284e9a2254bdade29eb2901042a92545330855849e8a8a7e10a2ad6910d2642aa908e22aa4849693b23a9c8a493d4241dc6d9990ea5bc4a8c523a1745388512e2949115127e4f44e55512a294ad59d2f08d93a186a58f69c92f28656c448aeb1a35c5299b2628da7a18a9688d90a23664864b3214f2aa9e93b10a52c6b96315a6644ecc90924fc4f52d1494c56f13d26a4fc42931292328969325640e24e90518a5d42b8850ca1cca4959132b08adad22ba52d0108507907b1fcb793a5a45386507f5856509a89aa86564348851a2414a4a42594918ad94f3264fc9d92f2369684e93215a989392e517)
(br 141
(k 9 36 0x12138c5ac8f93d25a56ca18791ec4858f0e32149889790928247cad92d4e447c2b53d272be8909392b650d350a9a724d4ad93125e9f820a5d439ad61c4ad94311690ac62425289c9324344bc63c930a9a6a3c8991a266cc19633028e8a0a022564bc5293112b2642cc2152132421475286095a8ab59712be22c3a8a7afa52cc796f2a650ca08a54149697f2c60c92563da6a2a69a8c910a29ac68953766b415243ac62423385f52167cb28a0b062d69585c8a94b454c95a122a621d751972d653452a5e8f94b2de03a98f2a630d210665f46487b296a083d8b34bcb79651215742e52d12d5fd4f12b584595430d112a9895a08b4140ba95a1254cb795b2864c49692110a2b85051f2ea57c7196f2f2584a195d162264979352629f81ed2b4344bc5289325a56ca195d0a553c3c94d12a2c42c46f40448450471a562c4d09531454bc1cca51322429892d145434b184889595256c9690d4d448447c7b5c40ab264a51621ec42a023b80c50da4b8d12124989128a324978b1156a797d14f4ac52d352de25654c773028eaee48c3f858ca91122e4979610a289548424c9d0711e4378beada242c792f27e48c52a7221427256aca20a294b29615bc9689904484b95a9089925e4f4b282686f0ee5483d8d112a594628a10ad0dd7d054a7a1a23da722722a49086712a4bcb794f0de1dc790791322243a96f12a284124ad1c424c2e45d2151d01fcad56ca79313242845acad98a4d4ae92f1522d22844e5051525683dac624642890a5a3244c8b487925a4fc978a518a3244cade4889c8264795142649510a0929789caba324918b1405170b103da6a545211920da324c793512b5bca8a0a09ca0a54d175ac2844f48b1721dc7913d2b62b4808d622e414a50a5916bf89095220a2653f0971523984292a48cd7)
(br 85
(k 6 11 0x9c92f254229528091d10148c5e50d2144b4b19234fc3889c93a0854e45294526a2ce86a9a13312e474918654bd0912b23aa1891)
(br 86
(br 128
(k 6 15 0x3712f3454535a294c089aad622e3f83251f53445d3f2ba23a8485491d27e1528f9091cc46a3e4c4ae94d27a6041b8a529e4fc4892d2569c923)
(k 9 31 0x2b6a191f63521302294999350da5e447d410a93129e96910a5bc3b9a90ea2ce8f9330baaa658ca5a769095f12f504731321a22d61a2ba91f1324d44853b2be242a083d2b6a298754426697aba16b14a25ea28e696832422443aa69092d132a68a892225a00520a8b931514a6891302574a8ac201851748497a8a594ad9a927622eb092d117414a8a7231a25e8fa561451529788fa7291827a908e65ac489610d65bc968491b66b8649210a0a5e5489925aa782945e4548972a2978a727a2fa25ea98e68f8b5ab65541d92b0734749d93914548c47439ade08e8caa2ac235d0908fa8a11f514b2a2e5bc59c534c90c913b23eb5981134d6935016112aa8a1afa064a2e27ab5afa56c9d9354e4554554c91d410e978771ae5355117d22e6889791729e1fc448298449554bc7b12f4ec21c772a421c3a8c327a27c9a868842134829810d22a4448db16624a422645f4688a90da4ac55491a8a5742aa90ab61d49e83d89f2b657c618731264f56f1ae25e9ca1208725e9096527245c48d1f1b64d52d059a0a2ca9c8db29a50c9d92b25a56c99ac24e8998830a908d484b7a2e0832661ed214bc2868baaa14e6bd2b08312f36d1f0692141fc25e8ba0aca85391d28620c430538c20f64d43488907b47c3f9392a44c8751745ac4bca8a6a2649ca5a0a72a25bcaf9330a947c45d8b4844389093941445c7f24c0a94bc9aa8a4b4ae9392564cc419312be1544eac20e61b5232e44e48491f04a94548cbb92f25635d4d1b62aa8b845ca94c452d2d17250d3f09d09589153454a4259425621cc993d26a4e54d414ad8b5aa61228e88f8da0fcb7843a5e2d69d89594b2aa5e4b795d2ca0dcad95326a4eca79975fc121534a99772568fa1225e3f84ba6625eaf8998934fc4256112129ce3))
(k 8 28 0x5984b2964cd1d14e12442819c7b344508890fe6489113a2945152314536c48d394bc4744050d12f424989632b652c8712e0c91b64c4b4880a6a979232b68b89789d2e4202a2aa235c36c849352b658c9f92b2aa4f49991d034465212978731ec5989312230c5153113a8f83449a9412b2868b3a3e63cad88729658c246809661011b697a7e0da5092b13547447cb91ae45d2d04ea462ce80ad609d1b610d1ec9a89d0e65543f933324529391229789a9864fc47436d7f10e14d232d622c499771ae45d5305147b0894d52f09d48c4a821d0d2cc4bd090d11126d8d710145c4bd7f06d21a5c884ad624c45a9e23a4d42454d2ee29ce302a4730ca2747b12a36c9f88b2f6244b482663da5e2449593f4b543))))))))
(br 101
(br 100
(k 8 23 0x9084e89f51455c9091354c9790721225e5a56123a1324842848b4342948686e22e218338e623e3788b92a2424d44bd0d12f514408912ce564918732ae1741cd0512a3b8458772c211c8691320e4bc218731ec4744bc56a425444848693335c4bd470d748c5156327e15a8f82f88eaa28389a91d06e434919690e68089089923a2c68f907424a7080a46484238ad10a1ccb590725e3f81846709a21a8994928a54c9087320e109484a789f14251c8ea5e4fc44d0112f28e21884905095484808b088a31697a4613e1bc2fa3e559350449527e294ab09a564aa8492964c42ad051ae2743c88394e45c4f84ccab0ad5146887323a4d5210d723eb285593f44d3908b246504ad91f29e5848493f2624048686f08e44c21a4591725422d2112141c978ad46c5a49c91f1234248e92116122c132a293923a8b91b15619c5088e92215646c8b90d2542041fc39414b3)
(br 88
(k 9 32 0x2a25e455c489173543e94121a134b288d0245871aea88ca04a4a8328924782d85515158c3683d2ca4345446aaea124370d52c24bd2d13546c5446b8fe59c0323788f1331dc39839a3e58416d170954348b15108f1ae2d895047916b183788e2723fb1e8e8116488a88ca5f49c8692ca29c86a3a1e43693f2622342f06d0491a52c65e4c793313223cd52fa4e42688b4743e93127c27c9d17b26629c3508a0ba1229a9130965bc0d21742490d23cd702eb3a4485f57525ec48790da2344e89c93e4b4c2a421211749686b13e3544f53926647c9f92f28e41cb387309aa724594a06e0eeab88d2662441dc7f21a4849f96f09787f11a59c4587322e8eac211e5389d2cc4b44689906a474ba86d0ca1244b48d97723a47c238a764c4b497ad259c86a0208d8ee1e49187b27a1fc2586f4e423cd52de4344e8471432724f8a783547726250cbaa8e1cc4e96f24247d510b35dc1168eace1174e48d94323e4f4b4b1229d051210730d50b23fa3a28e178838890f44e88e93e06aaa28e94326627496a1a47c9f8b4967404ab)
(br 86
(k 9 33 0x41424a86a891327e4c496889a424bc4b25c12c1c93a54c082448c602d27c258ca09622567035a364884e90a2261fc7304fa42b58a88a2107274399b61aa2e82747f0e62546d8911a40895441cd6323664c9fa8a2361949faa62141bc7f0ba0de5acd523444c54c258c1ac6244bc8d62549912f17d135474ab88947c1954322e2fa4e87f09d44c3552d0730be85d0de4b4972bea29530d62663f9131b6224b7a422a2838f604b1ac398b2a2655c5a45d09f19c5151703a2150108f9395ac3548295f0ee53c83afa34a9693f09744c1bd1b07320a4e8854241044851720a2426b8db2049180deb587b06f2044e8e651cb092311735c1cc1cd534741012c232a8a1b94e13a23a6a86d86d10a3384e8ee1a44a8911321748093f2121cc1cc6f24610c8d866020a0a3549892d0894749706648c6d85d1351546b89110a41c468812025081543791a4049090913a284226408652025048e8770ba3382e92220a45c3d891254b3)
(k 9 33 0xd15440645284d47f4744f9590aa4f49c88e85e2547731e47c1cc20a4f489a3a4049688111a01a8e54c47c130f61fc4747358c5053f11d282849930344a2a3aa39591022343987b2ae5dd6710505ec7844c914bc1dd4f0730ba59c4a8a892264c9885914a1a42a89691327e47d6331e0c84051d25a4bd0d25c0ca4d49728a0d68285926655c36c355670aa1ecab9350561ccdf93306e64cbca3a48c198a121217c4508eaae2722248e8952f24244cc5d27a4ba4221a47447c9798b26623a3e87f08a4349f8730a8a3a808b1a5a11d4143991f27e4bce3a362721752125c198a10be2180aa4b8820cc2f905274634105450f6244899332ea04159d691674b423d5108511e8084a81609211465101074404771130d64b89e87712aab891a12099aa28985e2824744a8db11d039414192120bc4306b17c5e43b822a66198285471574e48493a13a2547312d13d4249a8954fc163262a8a8e59cac92309f274968734344f446d3920a1ec0cd1d13e908ce23e07f2244848d0ba2644aa3a2f24853512f5dcc783383f8670de3587d187254545472444e90d13327d0708d933414869210cf9130fe3787b0ce8e834865274174a508e9211471a43d8b7a2e4248f0c2104528b21aa19c7903d93a5086a90223a4c88291a0860fa3388e8c227427a1844e93f242338fe55419c5321a4a83388106e2343294e12a236204558991743b8a524451445d312ce4244bd1b2465041dd1d07919c46d6323e0664d4244a544c2441048111e53a02598d7))))
(br 100
(k 9 32 0x16d2b514a889f10d212899394bc4044ea620ab13a9793547c4347f16745c2541450e4b31094043091707329c27633aa26352f4742549307b01b68b967405432de594a39410fe5449986da5ea284910e48c2022052f2cc1952b14547c45c40a2625e2cd0914510e29c9d9172864e95a438932262448485514a4d48285d0ad14cab98710a0be4e84984725e3290d09912425463067126508248935dc3e82f8b32ac0672ac9582b51c3787f1ac52c27e49aa2074178850c6344c98490be1265090d0fa4bc5b08715a3988084995a8b815666d2f26250c49863272339130e63d8d746c03d93a3392b46c3585985d0d6308d70560dcad93325e0ce10e9794e1dc12655cad16c2b47f09d2fa1fc6b9176342543908513416c8b93e11b2664e8b34e42b4ab8490be544c28870a657c9789f1661dc7321a2ad211492765a4545412724bcac96113e2a22549992b23e46c529212ac1288113a1841f4a098d2b21844e8a114e8480aa1843c88d32a2943f8ab274428b4aa29096128e4ec4e439856a462aca5a125e4214b08a706154c5684d47440aaa04c9612aa8e89d5444090d1512b4bca6a838344931352cc46c990d60dc6b87713e29c8b)
(br 92
(br 106
(k 7 22 0x93634a08a8a7244c3f8a3ad2a595728610e958899ae2928393308716644c83ace2269d93f0598894743985511a204a096b27e13e968a54bc52c458b325e8b8bca4610e10e89829a9286822452d5128629699a3a4ac52d5727e2728f8b3a8a3422688eaf20f68b92325e5947912f2c62269689720e48cab9492f24cca293923eac88e93f26610e9582a86527c51442aca6042c8a295a2560aa2b4614e505)
(k 9 29 0x20a8e89c91d484204850d129447459a262ea968b49130671172749da724ace310e29c4786b0e64ecbe91d31a4e4b795f28a2aaad89aa3e90898853d0522e9c8620671121cc3f90a4d4a2aa21174e53f12123a96845cdb0db11a5384b0651741e88128e26a4b93f2269780db2352f27656cb1899a86214a79670861435d49792e25e96a4214e9588fa2651c552b4474275051214bc344b315622d230672425bd0d10502089738c469450931ec8992f0da56882a8e28a1269aa3a2724588296617c25cab09d0a49414151d145234a8833a421b49f88295a4c42a8828b24b48f0532942eaa3a1a05b05f484cd93f0fe28e3c87190e44c9325e1125582246758c851051052143c90d2a22ae9092f1564e52b46c21436c2148f08521c3c8a7474348428aa0932b5350ad2729688114a2864f90d35c23a9a9330fe5ac8d88124624c9c89c89c90a1f49a8810e61b49d89f0fe45c4746513548c4e9b610eb38350aa5644ac9c836a6a1341543985f11a4f91d0f210e4d51b05522c46c59024d3515446c850ad2342143d11b22c0e56d0f21146712b2044d4338450d222c8d96f35d210bca8a5d44085533a4cc9d93525e6244fa1a2f20be185210ba2428698f1121ecab09792119c215391ae52824c20423a422ac8506a2822a89d8db1e446ca513956424d0d07922c2b47b08b08b2ea1e4db28e1564745d12f4344849d4d48f41c10e0db215070854e43c92d1232664b48909d90a1149595b15a25c558b331e4b45d1435945146b08544c514ab844c935951b2aa10a112ba8974bc1ec5993311627c41c651754bd354741a8988aa27561))
(br 66
(k 0 0 0x0)
(br 89
(br 106
(k 8 24 0x9792351c5049f89524621286a560ceaa84e90d0c2cf83395760c4d5770a086107e4e5474b40f696b0e14119d4b06d0928d8ac8a3a3e4ec9189d0e6ba8254872b44b4591471414351312d28e093514959570ba094c495547c91895116b384e5574f4255171512c44f4a28ce919490735eca58b3a7e0dc8988d92f13d19d1706725e2590d0368ee45d1f1450be52452491a2e2d83d94121c5ed8712f5a40ce9198b2269984e93908746d2b12b0ee2ac458790ba2344384684abb8b103d8a38729c93311b4f4958b28282d93d0da11f4f43d96f2464ec2d84a0fc8984ed755dc55d4f1234141b41face0ce3983394f10e55c7f07f06759c1f9772561cc2d88e12a3369e94b2261cd1b0308ba0f64a8a397d2ce55c4595b1bc9d830a5a8b844c1ec950931e44c8ce22c9e8734cc116a396f2ee59c4a9172362f62c89590e0b23f9332c428e479332ee27228ea892a4ec1e8a14bd1d)
(k 9 28 0x48c2b49193b14e4788eace4cc9894f0924254527e4acac8b113b2ac4049aaaa0ad5851308fa2e9088ba5a41447c9f92d21255c3c84512a2c4a388d14e4e80fcad25a4ac998e093147ce3101294478a71944e9231424843987f11a4041943512220a5685d0aa08f51c4890120a2d2ab921294295170ad1ec405352721324845391738c0f423d752724d4b08992820f62041e8fa2949989d08f25a8696709929d5508e8ee4046a45090951c8293924259cab0479175bc4e8339564345392a1c6474b28610f22041e87d0da4344a89914a1ec3f8a121c07f1ecb987927e19c1cc995ac558870908928f95928e20427e8094a27e4b49104693223c9da121324849a95927e29d2b09928e8688fa6604951c539390674352303c8ca4d45585b0fe11e4a88d1221ec5093b475454bc07a0f610a3a11d1744a91f0ee488490b24e49f8a2877246808339232a24d49fa1a2025281aa122ca8984890161c07b45c1c8594e422e479225dc9597b4144042c84e0912de24d1712a1228995f10e1fc2453f2562389689aa3a41417545067122ab8a7916434245130fe21a31248a7e10e80a8e26a2124746507d1e44382494a23a2c83e8454044d4b101d2724341292a2560d23451d12d2d2528915bc9905d1174e48e89c9262045586f0a799b23e5ac5d0b5a9e9c9131023d82454f48c53c9c8494bc45d7712f4ac4e41d8489172ea44c344731ec959231175dc354840551dda324652c9e94f1260ce2892103e2264789aaae0ce2083392a2a2242474128a8a0a08e1988626a55c4c92248c3d81bc6d122284671452424044921c3f8a09512ea61c98921077244ab87325ab789090527a0de594491264d5172b51b))
(k 9 35 0x2ac26405e8da3a124488ee21c6b8891c601ec4946c4d4911164e44382488d9222aa3a2643f83508a1754b49d95710e0fa9c87192a27a15496a36808d723c1f44793e0f638c23d39073194a70164552c21b41ea3a2ac1b5751ae1224f9332de1fd0709f2744d44d48b87746c96823a348795d4ce8890ca47c1549131a4bc9d8448924b4c296f11a478e313a11e4f82cb124ac6ba4209aa0e29c45aae4ccc298d27e23a9092d1ae4050d16f09146c9790d29426a9c84f891a3a22c22c3e9232264c44f8ab1c69c89d23c95a0a2a247c4f89d2ea122b48122459391a21e5470915e42984309123c8f87325e23e3d84bc8f41c1163ba464cc3f81788e0690e6ab9331221b43fb1e0f62445b0970f64f84790e8e84780ba48a3a48c4b916274ba96745c194474ab0f445c2e91e5fca18630e61ac9791b2de0b424a3a116a489906a1342283d2ea294bd87f0ca1b4998950772ac839591642aea8844a6646c9183d25e8683ba5635cd5)))))))))))
(br 115
(k 0 0 0x0)
(br 107
(br 128
(br 106
(k 9 27 0x618792222fe59c3ba4653d3928a21c998a51164744293f14b1994749f95d26e17f4d48e92718655d4926627a919670a4a3a21c9b93f28c52443af226e66499a2618626d1b1492bac485d5235645744f4794444fc4f92e16246cac9671462ce9b85648f48cab851a4e11e2f891850a2e9f852cc357c20c9d8b208f45d1304b0f64582645087f3061653527a0e444c7907f4dc9f8a32b256c9f1134cc46c974e4b508d98648c5883f8f24744298a2464488e89b9390ee2444f8b510e52ca2983077504c32de53caf9332a644c378c542411e9197f13e514889132662c4930378911bca091d26a8b8712c46296f0b51390cca51025146182d4c328c2448ba7e23c21c5f11222628c8512e14623c348891024d44d92608d10e204a342413c55c9fa4623c9988b96f29a8d87914617c9395318624c0f29ca264249d13d26a27a9395721217c8e8972b223c999165d85191b0a318617ca389d11e1ac50a461269991d2a64ecaf86f0bb2d65c4a69352b255c8893b2a657cb49452664fc8e86f4f446d4b11d21c4faa209f2d4bd)
(br 101
(k 9 34 0x655149e9524e45889117548ca3a724ccaf93f29e4c4648bd23a09e946195615441fd5321a192a2a6a0cab288e88a46c8889a94545c28a329555a41354e4b119252811e2c52313e2a2325350e22949d1d42266493d26255c3084094521a23cdb09f274a691123615c3695d0f621c9c91611618c274db31429e3a8a118a2942b8619b629c889130a3434236588730ca52c4e91328abf851ade13f28d270de1ec48cbd14729e444a28c517a4f83faa62a645a5a13928250c999463249f94f2a619428d4517a53443a1218a434548b109e20c478870de1ecb795f2ca514a988b13e45c7906d97a11e9191727215cac87b10e3148506d9522266291b10e274a992e13d5142c26d94527428a4e51727e49ca8a6a2baa594d06556436d0914f4cc96849d454744b4a59332123989ea3629e3786d89997d48cb486f23a58845d6b5bc49c27a359512de50c3c8c92746d87f29a4cc9691d27c23d11023cdb53c5294b2725bca191b24e444a321a578215230af294988c51522464c4ab8851bc99843a5a2465e82052357c48cb10b113f29e594a986f4e49693324e9a8a28b156456496a1a10e8481bca94744b49ca2227e8997609d1024744393545c5e88b96251c96893a124341bc54a36444d3)
(k 9 29 0x9894726e284539412645294d2664b42d41dcaa85192a36cc314a4fc12a4fca33142ec850de918478b59468989395e2a42745653728e44c378932ae23ca094d25a698b59272fe0d65788711a3143794312629c6d93b29a54c528a92662ed454e44090d0bb05da7218aa489caa64fcc521a588628d22928488948c4585290227ea385193216a4a85da8a11eb28ab9452a4a0897012a5a8992fe434c891e315230790511b44490912202a4e8271092042f90d18a5196f28a594272574438710f2204b49452d46297f2822464ea2e1464b98613f28ca095d2ae5eca888f2d2424b288b12e54cb794515ea68b38a522e5342798311e2d4a29652a62643d88b28e254a58af12e4284e4b527e2bca08bb34c27a48cbb1bd1b0a7945034d172464ccab8a312e4fc30c9d2d4990df8a32749198a29e508a714a2bc48cbb4e4a988126e434434a91129a80f21315d452509092132b08a78e25141fc9b1714b4c3106314428a92d44581b4264cc9492d48485a92d5fca098330c5488528c0872d48f186544b287129a504a188d0a3514629130c322e5885f2ec22e548de8d8a71172bc4f95f4742360fe6191d2664d4498db2765186f13e246578a73244e425a2ed5112a5d4b4861a721a42b25195e54cc52ba34c448790ca20445c0e4698a31162549a92d28e4393b04f047a9e4d43ba7228ca483fa3617cc309927a8e825c4a87f2ce284c318a3d84c8e630a2542551b5fc34c750d357c57829c8711e2545186b0ca0e66293e17925a474995bc2b24d434cacb32524992bab0830d5d20453c478730924ecaf86327e284458af13b27c574a71372ec236ae9611314744c937246408751e4b502c93d4e48b89f132528c94442a45492346c5283310644c4a8c31421525d8a71624ec498db23c44454912162388478f6534424428a713c2945f2be2264f8889092bcbc8a8ab2324bd)))
(br 98
(br 96
(br 79
(k 9 26 0x14953d47355512c61329997911d29ab48cb2ea0994b4408d54440b94b54f2fa32ca6ab21128985ca0e57444ca1a2e31e485275352b5acc09652f25d48992719641cc28512ba1a44ec444a6969474a5a9222296a1a14925a6a9214f41321b65ca3a1b4968852429c8908d50814f44846d94b226868ca0d52728ea1229623a9c93d25a534731892b24ccb495d2724243894d102664b69072922d24352b24e45d3f0a4a3a204205552e21b4ae831a1a1461b8a49630ca204a994d2d2604ae93953cba8a69624fc4752d2b245d6110d1394849693d2741aa9e9471114b44e9332ca234ba94d1b61c448499afe222a191712b0d636c9d94b30656ca99812fa27a6a8b794e50ca68f6242204cb0afa422a696a1222eae9271492264b46a8cb24e869614dc50c1cd1d137484484b912b4fc2a29b8b94441aa9391d2429c89392129c485530a71392451711144c51c4990d23a54c3997d0d21aab48868965885c91d10d4841cd3d2bd05)
(k 9 35 0x31a36c9b9c319649ccf8b513a1e45d95748c5c8810a311b1760bc9690932607e5389d17215d15c6311a2749128e4b4d792b2da29c5890914d434a309b67c1464c8b12d4ab93348d3f0a319c26c14e318db13c2c4772de49c968b523a1d465a2e0b115c868990a61d43886d2ae19c938cb13a2e45a8a320c32c8b9160ee2f89692e02b94629c338c62046d8b10861ac458972de20c9e91d4ec07e51abe10d2a2524b093d2124e4828538771329187110d5941aa234339692ca56c8492d0fd371132ec4b8692a626c5886a93b4ad3f06747448c730a72044e8a789913a44c8e95f2e42ec2fa2e4980aea7a2e2e43393312e29c1993b0b136c28c934840a19368ba9e36c6589712c21a2a29b94658c5a9652964aca195322e07748c349174f44085f0ce2e41dc8b0d62de9d89319625c538f62862462c4b78932a24dd4f0b21dc8393b12a2642186711729cb58539961623d84d9b622c39824d6f2744dc4084da462649d8db57c2766d92e3784a8bc92d312484b492714d2c50d12150c54d391234242551d09341c1ec772365ac2b6112255374f4aa92d16a4751712108d1225bc53a0a3282342ba464142c9650ca1143484f25a22c5889ba561dc9387b1534748d96b1cc4848e86b0d211427905072174b59232e4af))
(br 93
(k 8 33 0x9b12d2124cc46937226294a328c9686a8ea54c9b86b13629c5285d0921a428c5717222c408b54441fd21111226474908694e44fd431672428d8424499462753d0a30813546704985aa223f8961aa2da15148d3f2fe09130c8ea72112b789311b5141fd370889332de56cb293d29a0e53f3549094328c630c30c3484a396513a1469e86923a2d4a983285d16a475134d44343f86342c9652b651c8681fc63256594a3a364dc899274fc072358da2e4a31022944e884ade48445a0a13d1fd1705f2221fcaf84285f24ca1888a2e4cc6a8e207f092518354389222d45c87913a28e5dca289d23a48c8d10244cc30ab94f35490aa650c13a6aa2e12e30c4b17a2788892324e4b48691d2b21fca785d22625c5287114229c908de14a21a4e4a321245c8296f23a0deaf9130a54842589713a6588d8cb0791bcaf)
(br 90
(k 8 33 0x6189d4e45ac555392468384dd214cc1ccb110259450c9910751c0b92c249d4326e48ca34b489856c9e93254c30c4f8918e683a1208e8ba44c908a11164d47f1628d81fc83946484a98812b24244749f5bc485171091452368e83f91d51c9b14e2369f817c2795720e4740996653f1774aca30635fc908969215bc46c9b30c3a8690990571865197f48c0fe17c248a120e5dcc32463d8154db57c4188b0b94ec09515c9945c538908cca7e5c8992d2244ba97f2ee56453d331864ec28d3713f44d2d14e25a3d899abe2144a844d375344d50729226a4851714f554226564aa972a385c92129a4ec9a87b4ac53d1d10714e1a53d27c1a4898aa9724f4814444cc8487323a1944e8458359721945889d4842e92312146caf)
(br 139
(k 7 21 0x13d4b4a498d3065e4b79592ea50c3885d1722c43c9072ba274a28162ad8f627caa825a5288517a8d8c954c37865ade56414eb39114dc46c9b1260918f69e9711925649aa0e2365c8a1a760f646c528ce9084e8cb4141e44291b26a27565)
(br 81
(br 109
(k 7 24 0xc79ad4354f0e629431230c7f20a5c88398f0bc4e4a71055942753d25a1728889301f8fe998939052224b45f14f52cb78a7a6e29ea1832c7f272a3890a760794e41fd2d2865f451d6f05c8fea28bf8e628a2a8a74741454ed0d20a4cca59370a887d2444dc9d93a2865ca4221a58893a8e2148e93e1222229190728a9f86183f8a748ca194f13e44509)
(k 9 37 0x7712d4443d8b928a274838a3a3a414938a1a422ee22c86886a0e0dcaa93f14a53422d110ee5784e849a1ab585784ea424a8399450a517c8291d0fe4846309e0b14844a88d2a22b8972665dc15d4f10d4fc9a95d33e644a593d2fe534a29431324e44f4d50e648896a2613b26e9093a121434a193f27a44d0514327a272af96125a35489a4e272c18a893d2fa24cb297726658495a0e2223025c90513aa38ac89d2924acb293d0e65449c8af1725144ec578dab589f82ba7620c4690724e27464896a9a5ac8523a4f91b03c8f61fc46c572be32c4dd3903e0fc295110af4746a8498760da228578be0da9f85890d51c435330af23a4a86a9722a24d44ad2d2764f41c9871224e42c53f2665dc4e4a28b951c4fc470445774fc7718c1223187715e5541f89e9189188888b26a49c4e94512b4353f29c16b1269196527226e8892d2662229e91d1162468695e51c4c8868c63550910d14f51446d392ba4dc9d89d09d4143c9092261aa044a362344c9221e44296d2921aa9c86a8ce324ab94d5443556512e4dc1aa1dd2324c44d5b14e21244c3a97d2965754706aa122f824523276564938a72565349a94703e5944448489e868b911b26a59d4509ca464ac938992753f027a7e1dc2289926e1ec51d1b15b1114fc51c6313a32ca8a1a1e4848a74b44b40eeafa7218d1d1111724e49b93d14e46c9da4209691d13d4730656ca59572ba44c9b92720a0ae908932d61e44e95f276b789591d0851aa4a95908d1144ad370955348993d0931722243d88d2de88849a0a0ee424790a3a724acb78c62ea2262e51123690818c8513d0f291a5a0f64e831a6a1aa4e48292106b44451c850634b44d488926222b78da3f89684b50920a4e4a68310aa4d44b53d2ea8884492b0fe1d43e94b1964f49398329a57d210b59964e89da0e24ea281147d13a5c8869112428989b8889094b49c90a25a28e8491124e4e49a93d2262e51d27cc3))
(k 7 22 0x10911d122a486d33e1acb296927e2a299a224d42252d2128689aa862769c88ead609993541c65aa63984d5532740794ed070d6274b90cb04f47b082174a49771722543387110a88943266545214dc127286a887330624c4893b27c5c86727e4acb2a0a46c0f2a894927a32c1dc5e92727a20c6586f12a4ed212c2242aa96b01e47b54448a0a2a24345c91b0da88832c5ea6e848369374e411a4995f24e4dc6591d4cc49c65a5a4fd23))))))
(br 93
(br 97
(br 168
(k 9 26 0xbd4343f9311721e4b59570795549e8ad1673552310d54c4854d08142449d6f14d5641aaba891ace4b4b48792de60cb59572625654722624253ca48d54d49c8a788d9214dc485231cd4fc3557514f2f435460a7a0d54f428d830de4b49a8bd10e146568aa14613c379422ea46c9693f51c27e42a268884f49095a55ca39651621b489935182af88897529a49cab94532259caf9310f2bf89a9712ba5a44994129254c898565231b44d4434a494d1492752331e26ab4860ab224e899314fc56493afe31e2929fa221623548d8fe5bc4d4afa4211e24c3a8872be2c4bba6e1aa2724e8be2224248692112112c988c60b29312723692355cbb860abe06d26a4792331e56453a4e13c318368fe37a0a24e1822289aa4211e5c8a708f2042e45f157284535451214b40fe8dace14f48c4f13127aa98a28811791b49aa8e0a31fc630c123629e3f94d4ac5acab882851a4e17cc11425156f09e92723ca797a2922f50913944d1d)
(k 9 27 0x508c1050b52554b911a2445685a9aa8888105f3049394513a424be9461d417c508ad2720ac5e8c159c43541042a223782851116a898ba89ca262244e9454d41025193957c2b51704f12d0b94acbc939262272525272122ae919462725bd1317a22637a3a16a1469c89d122304569620ee508b111a478479825d4415091092d43184248f146b78b5a5620a9892d2aa11123c538a14dc2d54f1092f42d4849020f252423cb52124e4a695f4841d535109272a28608ad14e4c45a92d2ea328908ad0a11469c9091393049693a1125741dd1117a2d49693528a274d51471275543a98b1711fc46d4f0b54842057d26a212a98afa92212328378b535446d4515f0a153d391212725f49a8d545d1d4f410a2348b8fe15c64c908bd21a2c48b90e5f444482afe09208928c5aa9e4b8568a32444989093a29c15c8693511b13a829472124dc415271394b4515174fc0811fca30a31dd5f03f1aa1212b51b0fa25c4e8a71bc2be51ade13f28c4488512657ca108288e9395148b8710d22449a86d284588424a110e164b517227a4e8568ca354414c10c11aa1a4a086526a2365a85c95a42444c4f5494745889d5f430448d091490ee828ea2122c41991322e968a095334e66cc191308d8da9b95907f45c498a7881304358330bea2eb78a7a4e57c49c53c495344d424a229086086d43447445d4f24255c9f8829174dc84b26212242538a126a594a286d16a222ac90d1aa5e91e2be4e40192d21a64c8281709e45c48c8bafe3041fc3f2d655c51d3f59d5b))
(br 139
(k 9 24 0x15d1413042226084485792750d211112d43b94f56c52430505594414ae9215bc2b56b1352a44854517528e13aa293529e2bc3f8b5152b082423aaa62b4bb913063594a09450ca274b599311659c58a5a28a27e13753c53d452fe50c23d351415bc54cbfa0a90ab62824d54915b24eb38ada2209aa82514a396b2ee584a48a156d2d1052ceb2a362c226a889413542be82852a86524525310b48912862496220abd8b4ace2d4b6898a8a28a9a94f25a9c823d392de3069a9550b14c42c52d1055145a8478fe12131e2344093520a49c50a3629c304a292d5844988da86ad8a3a268e82363483a975224244a50b152432c7911b28ac4a425acb08d51420bd5145a55508f4d451445032a722bca9abe29e2d89314128a54d210d51451aa23d391fca90d50a54856f1211422b4b584f14a5a8c7921304ac93f08b1024c45e8c68a73045747526a10e2d452a421025086a88116a1b454d212b51114327224c578752de19c608a527415e1624785e2fa2d89308a21ca9856a6e524658438479626a857af6272538b0a8a2842bca515cd79431a629ca08910ce4c43a86915a11e6a8c114a24c9a8812f212235479274244568fe82835489139294588529421b44e4b50ca14ab494513a524549674b53d)
(br 145
(br 142
(k 8 24 0x1391751e45088d196304a917a2e4868812122ae8da8e28ea292d1314e46ab1e5043b8892921468492b26a6449694527aa88a09532f21dcdd9852e65349594529267c9ca4221a57c9086955f2b45387f49c0daa38b11722d457c8728229c279532562b8af2ee15116aaface15b57c9ea6618c23428c8909323c242849361a44393d29217921cb51791e442496942242578608b52c451410eba8b527a10a40832af28d8c12662ceb08af0b52c42f22c4192ee30496909354a908711b15b3062daba9571fca31824cc468b12e54f)
(br 49
(k 8 23 0x5545d4b5212a4a7e15128d2b11b67c53d8f0f228e4acbd95326ea6884884aa2a085181fd4f424cfa8a111545390a094611c1f9632baad83a8a92c44fd351114c42364fcba9471828693909fab28885f4b428ca893729282825a5347f2ce26d1b484236a08a6a6e304aa88110d3541f86a8ce444a28de1451522d46089329253c9690917728c58a8e161415110b10588fe519874dc424829362b64e4968930ce1c46a8c115a58cc189b59c6a5215fc16d3543547f0b515c5c85f2822aa609464e437837a4227258a6629207919690953182a79591525849c85693f3543552d08e51c504be88d1bc3293528a2926dd051214c428c5f4f40fe658869aa4241fca30be146998bd0a329c349412424f527)
(k 9 28 0x1844183a851a822a45a94d14a54cbba4267d1b2564d54f2b2196b385f1752929f86253f41454490abe13f12b414614e42a42368682793a48482aa22f42e87111c2926445e8b92ce5653f242d98b085189fa0a67c5a94546c4fd5913f4e4afa8e14f20a8d8a9146234a0851ad627eb08aaa9a19c969352b29e85e8a90fe2e42f9612b2534a390527298816a9e89123c5287110a5645c95b14614f51d7711a54511058a421729896720a23caf95a1721512241e4770ca2f42e91e0ca27e51afa0f23a8830d51463388286650d08e4b4849462f45285e284545670d52123f89c81e50d26a20c9c91e58851851a1a998870a2abe1b4a797f29a504998b126a4c49695a0ad55c99899a72908828b129e578434a32fe1c44797715e54c348872424cc5f047060a723087f26a2bca08bd26253c968a94f428c10e28d5723c2047f08f2f44ccb90a3122508518be2941b48295e889262724ac56c9393521226e9094525a2420f91e13c579670bd0ee2042795732c55c7f32619c57c9a8870ea524bb9672824b56b0a2ab68d857a1a14a242428d526a5544852d28a64c509112cea782b4214d52122846092b57c8d89cb1e292988bd15256455c5e91b25651c47a224b409b23d8f4342a42a5574842bc3ba82292274968ad1965549a94510e28221c658b148488a9ea889b8478af49c4087f06d53c53d212822225e8aa9522922a52d28a9e8828a7996534388a112625a4144e9353544148d28a21a51c8d93766c234ad0d54444149b10542428a6a9021454358904f15e59c358a71364dd775fc3543550d2fe21a658a114e21a5789d15a514485094cc6f)))
(k 9 32 0xba0baa6e25c86a422e49893f1420331d53d0aa12123d1312155c2b4a54444dc8d1620a8a6e11eaba4227e96a822222a215d2141420a11e9e93555caa90d28a15a30496aca1c41fcaba6656cb5a3a0fe27a8e9452a2274848ac9054fcd514521a4dc1d45e88b4440b83f096272a9888a7e21466c5f0a493d4fc95ad669c2d453d41122294474b10be4d428c9fa2260d1b08da928285190d4c44745d51b27e23a9898314f3065052b11d0fc5888da0a5688d90d55c27e9691b23a65828a548b10ea17c2796b27e4344f59b0fa6cc96a364c45d45f4b1212a19372b21463529e8b915a5451109f93a4dc988912222e50523c2861aa9e97b11d4ac5293712d4449a9310d52c4ac983196a79051bc1833549e9594ac8293713a5146588f272af81b5051114d49888315747460c6f35e26a659372be27e5190944c15116d311594b4bc887282172828b7a1227444489a1a4d42a29693121260cac90513144c2d289a7ac788892225a4447f2a217c4289729a1f438967142c79111221fc2c8a50ee2745c8631164b53915757c44496afe272444aca9e5145fc8696128663ccf905282514af85f2de3553715721a284408b91462b23f93f07f4f48293728a2752b14323a0a350c3689126e574a290d27e274d526a1e4a493929e4c49695908121a53ca986f0a3354a189b44426d7f4cc544286142479528e81fd114ac23d45040a3a2142085d12e4249992b3044f4535054fc2e49ca6a0fe968b113a56926a3927))))
(br 88
(br 130
(k 9 23 0x3368d98627c8b8932de54ca395709934c21c8b81fca330c45c9f27414e6989313f28c731471868684f8e206194624c348991dc4a89f23c4484ec494840da1bcbc9861464e8990d2568909390de2944989f2a651c9dad22724b8d51232ae1d448d671412d28d84927624e898574b09431aa6153921a46c909234349081515e50c4f51b13d6044856926209348d3909327c89af2a8893a7212caba7a50cbf94f13e5a44f51b23a434b79216851d26e2ae918911aa26e348d6a4e272c284ab325748d90d092484b795b5f4282868932264acb489f30a4744a93211e4341bd1b594474938753021e40757b2824c4b48b4a7626424a2e0a324ccd985286224b794f13e45c4e5412a211e8e8ae9395a45a52b04da2e8d89186d4344dc8696f09f246bc9172d298a8e03f4fc2542c89323c48cb092b57c578918a0a2e5846f08a29a8683b93f0de2bc8ba622ba5456f09327c4c56904d372908ae9515958930427cb9)
(br 134
(k 8 24 0x9d982182a089da5a25aac860a62182328aea9a2929a9070a49472648992d25646c618934d446caf29a4e8439aa06a548ab86f2f4224ab8685231b43098214e26c4b8d3126182bd88713e2bc3f8c31940fa6a89da5a3c848ca914e0de4d89711a51c4387515e30c4b49312d15e6d94d1a629a5e922054a4646c16c6d25627c489822644ad7b15e44c9a89d255510608ab9790fa27c2a46d2f66a87f15e34cb294913221c61875172535514742543297908a1e45c8a31b6564a088d86a535211491525349894a28235432c4ac609aaa895d2922929683fa46196578a50c141c5fc8e95f1464ed2109925a6d86089714e182b78a50c14fd5709d2e533)
(k 9 32 0xb08369393542466a9675240fa6ab4a54c4e471132609350ca1124d411e4e535282254a78b652432c8daf2236b2846d6934a594191a62ce968872a436c16cc12ae25ca992318628c6986d1cc4b47f0609965782d82f561092694a98712ca6092d1861fc6991b1e435423c8b8ba5bc3325249f0da2a413e3c97a152524550fe46c1c52d11713e318d308f0b21942853930c11e6193b2c25d43c8831a6254608baa388d8d50c3584a495f17a34d35047a2e304a188b93e3547315e26a30cab8a309f3544c86190e2cea6853a763d84f5611aa4b4a494f15e918db2d45d44a8872f2694ca89194727245cb529216a304a911b0b54e4650b51869a92d4c40924f86a99527c969310325f54727216435495132524b298224e6581266085eaf84ecc11ec304730fe2bc8d86092d17a11e46c5b48c304db05e9aa28d4d06a9524386089526a6181fc5799630c60aa6236236609a6a883046f02d54f1826a95b2e60ac989432be5bcc98ad0c128c388cb24e4f8db15e9986a83686a8650c225c4caa24cc3888d9a645d2d2e423a2f29e92646c91860b122742a4b50922b42f40ea9e85d22e11e8e982292658a312346c2a4b55d44dc55cb522e48c2d50728232cdb1375644dc8389d1752a28d94316a4ed350a4aea2d4cc9592fe2b4b7a5a1c42745a8792b236c9aa9a2ce24c5aa7213d26e608cb0b7aae4c4a4aea26eae8aba9a564388ad0cb30a50ca69574e4149254549414f4a68651491d4275851235e4545350e2565075f449cab8a713625c498ad16a3043053723a4ed33051a862865cc5693110e30c5388f4d42bd1b0a328646c972560a34d49d92d61441c6505d5bc24cd32e413a08ba463794328254c5694d13a15e6d8a310e2624fa7a658a0a5a25c46cd30ea1724f5352761fc5a94a9093f)))
(br 90
(k 8 38 0xa993704c48f2d60ca8b8872d236c792920951b69ea7211eaba222145186995a51445c9193a13e4dc919072265949591b24e53ca296b2be84851a6a0db50c888852ca54cab92320e26440972081304478a32ae4e4439232ce36c5c91147436c538fe09ea3a2a69e9612d29893526e2e48e9670822551129c4745d2561dc2987105393e569132ae0ca918971092224d81e4c10c20cc2583f2d655c2e87114a2e48987512e48c438be13d2924e4a98ad25648cb3a229f829cc14cc21ca32be53c21c4449f24e44c9994d21212c2b9571fc2f4db13241c8da8e35411e9c93b1aa284b589928e4d4c3)
(br 83
(k 9 28 0x12305d52327660a224e4d39210a989b9b62e511146554b088d2ca5149c9431212c2a0827e9193924c4e86f4249a93b2bc36c5252355c36c7f0c14745bd2706da4e4449b93e11d4245490509517236c3789f2148b847a86152424a29122441e45491720a6589b04084a8ca8e9053241865693a06332cbd111434169414bd9412c24dc328b62d28b8829221242553324e1274150917f48c4dd2d12312255d0d0cb59c2665351d10545cab90952c204254c328c10528c9691213a4d8ad05b1944149104aa1a9989699655d3f3054704eace60ca59050b622cd396b056104c10c12e45e8ad3424cca18a193e2ae8e88490d1fc9b94551c9093915e9582bc3ca421026188b92126a22c4094725a21c4d4c327428a57b3e15ad786f1114fc20a9192d24254c1f85f0fe45c4986f14a4885792e1868486192111a4c4939170ae186378870f2294458af13a698424ad1171b648cac97b2c25a4a2a6e5e84fd232864ec969171311465a4a4ade4cc9592709d9532ce2ea8bade48d2112142461a76b792a0f63a88127e264bd9332d2276ab9412ca179605051235642bc3d16527ea684ed212725649fa4e15e4ad0916557418c32a5a9b84086f2124e830d172a6312918af116594ab9332ea5249693117ab09820a1a122a61d45bd1748495888a7e222b2961091414c10d313926e5bd212749987f28a4f84dd2128249c9a92328e4fc4849c935246579520d3424196154a39691451ac848672f44c8af2a4888579461e416f4ec8f15330c23d9f20a24e408126b791e50c9997d0ae67db72ce48c8b85e84f85b1d5611322bcc14753d)
(br 153
(k 9 34 0x5bc4e457d412ce152a993715f50c535771351d440a421b6b093f12155c4852b1354b4988938db4345fca0a0e3543549694320ea3851c3c9212be2540e4a315e8e851cb94c411d485434b4ac82e46a93d475531224dc1b69093d28a4c4a9a8219c2f50d06aa3aab86493226e55d4d27e17221a2a25c83927a0ce54c9f89b93127a4743a8a650c4697a4d42e5652bca39571023551108894d17a50d4715e26e9093927a958504af19251c9f86f0ae355071211471525185f12e36c4886f0972f43b93d44c35472d1d09ea22222535471b6226ba850d472ea28e8688507e60c51c5cafe1726d886aee3243993d474a097f224418d492a21a6d8ad2b25245c9312b64f439937272aa8be9771b635436d4f69c4dd2d13714350521011c5b06e5bc5e93d26e4ad4f1374859327c5449b09f0971aa298951225bc4d9410e6a98594cb895444aa9410952725d5212bc2bc6715341c5355701dd0d1aa19ca18889128993d2a62fe44d2d1114ac83a7e29e17536d371aa51c569071bcc115726a26a9c93d1574242e4a52c215ea689aa0e4fc3c84249f44c22686a8e2264c828e60a1a958b2a623549d24c21aa6857d112261945091d15a23a4d4b29552e45849d11d2a43045f0b08bd434b2a7e498b6911242504968a50fca280be8e9722a64ea7223a4849a8a522213c9c8499722f55715d27e44c3194715a55c2785f13e4f49a8a52ca554378ea13e0fc53c9f886912504a305f19c27cbd27a27eab84f9061525689b09e6a8909390f22946a96149c83a7605d4a315a4b4a98bd2625149a8a52fe41c90861ca34443f27247412a8393f122294988ad25a4e48885ea123248e8531211925495916d15cb093d146302368a9a6a272a289093a578b097217a2f85184a88e9465690713a2449e9411fc9304998228c474b90be13cd51960cb0cb424af36d23)
(k 8 36 0x14929a1892bd6121255d051451465796b0a211a308692ae82a7254c418971162544089f109096a089c89f2921e52127e20a212534909232925d4379b6594b595322e6089090e21227c9312744c3051b1234ac09528c3484a8fe1d44c8a7a9228a9f89f89e1bd2306f1b684828d0527c50513155204a991730c4e48b94b0c154ca196f2da4ac9f91b2ae5053104f887484a909b861a2641ca994910946c9193130454a8e20a2643a849262304468871261e4a488b9022a4d30918f609310e828db1022b49887f2de519530de44ca391720e5d4698a90a9504a11232429d832d512425d43493f26255c27ca94d455484a5a22e27c548570a22349a94d0f22ea4492d2361d44c94a2461466189f0de45cd5))))))))
(br 131
(br 113
(k 9 44 0x145102294a488712234c4985ea7a146a38b9266564ae93f26e5041e46285ac3795b2964cd5515a474a28b684f91a224ae837b361a4564675545147109a474bd32e12c1bc791836844783790e10a56a5e4e4af0a32725888eaa223a5c963047a5e6988b0bd0ab5acb504998a4b82b493146be8814844e55f0ad1569389c9472d65644293313911d2d52f26e574a09a216a4fc9b891266294569270f628ca388f9a221d0905dc4f86f30657a3a63ca8813caf13e8485e93655c28a5e9221264b949102294ac95d0c628a2d49c8ad2ba4244b8810d12125195931e5585a8f61462f53d1452e4a09372669d89f89093d0b54749f1a220c4792f15a2e4a089110e6d834d2f2764cc484a32925444594112e4f45593f24e36c489092725389085392f2d45ca2e16b27a24447867484438a721228c9d89c9a22b4a39172824e84bcb884cc9798d09aac89316aaa89d2a24e45888115a4f46da425484e4c514336c4395108e9432aa6288f19f47c9ea5e4dc9f857a6618a9388ea7620c28d471522b53509b10e23a8ba3623e2f4d5)
(br 109
(br 132
(k 8 39 0x27a29a8e97a4ec0b8312a619454a5e2442f57f2e258ca889914a554474d308f334534c92721fc4e8ab196538c112f444af8a1a4253c25e4e8a521a3249093e25e2aa306c08952e26643984d14a54c9f29614f2a250c9e9562f51d0ab29c4bd21032a3aa28cc89551c51490a1a1214bccd11d24e4856f31425e9c97d2a62a4ad94511e1fd3f069a3a15693a8223a09f314a293953c9f95f2de34c5494111e24228c5a93f29c9304792129c870bb88f2de71cad8cd21a59caa9630a95049da8e67caf94f182918338d323a05b4745e89130c24e538d32d42d4770a927429c7f1a20852a4c90ab152658a08aa9924f84f98a27e2f462cab3051f)
(br 134
(k 7 23 0x11e58d4f334b79430be574499450fe2466297f2d226a4b81bc51a3a324aaa4e26aaf8315512921e4b495d27c48cc10b150429c9b9654445449187f11e294ae9272aa524a694123a51521033a8a53c4b96918a52c325272224852f0a321c1ecd3)
(br 136
(k 8 31 0x9f2c2aa8b595a0fd9729658cab84f17a4d53d0b94744bcb50a1aa2b789ea462765acb19672ae48c2b56f23a3789d9672960aa94627c3598aa88be67c5557f0c557c0a329d2f33e57c7715f27a4984dca760c0931469e89f4849192f53c17253cccb1e67cc58772c25fcab94b14f27a57d372de48d5b04e93916a9795d2ae53caf9630f256d650c54fc2d4908d112656c918fe050986448650ea1244a8691562f44c95912f142564248650fe474558994e48f0c329e4fc870b516153c3787325e5a4af95d2de1fc4388f1728b89a84ea426986291d2ca2d4419692fe274608791922b4cd)
(k 9 30 0x2448f2922e42453908f2a4a68951a6276272112668b130c3388515210a5e85b13517a525450815fc3349c8692b43f8cb19204f1465bca485f51c34c8508622c5e87f1925c864956538698cd1861cc5c89329e5a85893e12a52458c731562a4c10ab9824e43c82a2b089f2e4a70b956c2ad3d0672441e4650b52045156f19a6285bc4f8ab254b0935172214a287f33ea081546984351c45935156514938b50de1fc870a90bd1a64e46194e1b44f8c91621d42a44f98218227cab18a0a929c7f0619a6172548f21824e477060a7234cb51412724386189c9a608534c498751625c89109f32c558619a213e6494d0c921c62aa2186544448a90ab3245a8c108f2c46299a8f83a91d08f18657d3529a624ac94916a0794dc9f1922469c94b0b126aa189a9374bc29ca511d24ccc885151029ca34bc9a8c94dc9e88b0fe15127cab10254cb184f58b2de8e8b515b4e46698a2de26a2b5232ba53448d3912e67cbf8c92b2be85d4608b51524f88311d23ca48ad2725c84dd511564f4418cd1a22f45688f11d2a45c8b789d26a4bcb51a6a2853d3d0cb5546086514e5bc429455041821524e9894f43c963192564a493933250c9a99f2be13abe8771025145a87f1a65fc978b945c27c498bd29a5045389d30c2b4a914e524ac94d145244aa8ab8de20c24c7f0ee3445e8b51626984f98a13e65817c8f2ac11e6199a0b517ccf8ad11634c4e84b5fc2e4559a710257ca78b515b514a496f49c5549aa7a27220caf95b06e12c3994f19616266a2e0ad4d466992056aaa6189f31649c9c8b916a314c147c5d4688cb19a3244594d0892ac3353713e564a9866aa204693a8fa821863c8a32c629e335230b52e46991d21d21))))
(br 105
(br 134
(k 2 2 0x1262e51d)
(br 132
(k 8 29 0x25e25e0ba982a9a7a11e3d8772be1263999f2ee58c9392b2728f9111a23344d85149ca3e28a4495d2ca55cb39550489450b61cca70da23ea084797a9e88fab615a4bca2a4228eb08d509e95a2144c96546c959370a749c4d88ea2261823d2f044a5e60cbb98617aad98f24e4dc6691d2d6444af03a91d47c9592f2d6514338812b43c84a90a23ea384512f19429ccd13625cb093730c30d111aa2a468aa207523a484c321c29ccb12f15e014e53d5331e49a7a4ac579770f660c6a8cd25e8ea3e46c9396a12629c7f)
(k 9 24 0x4789326a56c3915e9793523c3695754cc5826a721395146516226a3125f5390de5dc6093a12615a5252f2041ec5f4c30fe2d4588c15c42ae61a3626a14b2da8ba7256c2d5530bbaa6bf959141634c89492e45544d4a293924c4e57d0ce2da5dd2f2b2a68498534c32729aabe1861392bc15aa9a3e274379492ae2e2c794145c25c7f0c11025ac274af1864e42b87f0de22ec79695545248f2be29e54cb6a6a186a6a7a2725345a8930ce23c5e93521c4bc4bcaa9862aa4f53512f5fcacaa222eb1824cb5a824f4afa5604ba9e51447829cb928a29647a5e16245a8e2a2b7831e47a5e57c8d94f22e6684c95e1ec14b51c8714730c2a43fa360d52d4658c32a612e608cd45c186a3a721511bc9c949116a2a7a236354a29430be18647857a2e52c3d95f0febe8618b51824085785c88715e52c39860a7a3552f1169582bc8d95f4f49788f28a90857ca79210d63544094519a61ab628e3548d94508f18657858aa22a46889097221429cc10b14ac5e92608f24c5452f2ea5f45792b26a14e508d116a22e9c82b8fe2fa658bd0812e429c49a961722a45a96217a30c8b92b25e182589aa0fe28e4d458a9266a3e8e8978ab8608b09864acc58b115e2e4bf94e1ecad861a9e2a2afa3a26a4e9771122ee274275832c646c6a96f47c52a4e3020812d2618b792f45c4bcb50fe1825c88b29c45caf0b90814f51d2be13d16a9793f26e0c313aa38c61ec4487f12657c8f0b6a2e24d2111d56d11)))
(br 97
(br 132
(k 9 30 0xad01d4954ac9796127258c17881244519530b655c4b85728a51c51c919572de25e2d94d30a28e49ccd13b5948680ed4725e544558a39635bd1d14721a3241d4249824881e56f5fc4bc4bd47274554668a34ac28caf091946a294e1462bc930932d428d1b06f05bd41274368bd23a579454844acaa82d6979474aca99690ea4dca29632369ea7e242af858449c5797b2c254c9c93f25e1949d28e25c1d4672b29e89eaea256254a99852b212442951594a2890a3a4346a93e047a8e23651c9d4f46a9592be4fc4ed272fe48d5b0a2967182329470911d4aa84393a256ac97115a4749e96b30a3249c95e15eb48a2aea2cac38a289e978a28910ae204370af0f2538550a711b3442b82b4af0e2498c91452f4508811560af50430a57a5e2046494727495025497a8a23c8d95e089514aa963272324a38755641dc7913a428305591266144c8a114e274970564a68a74bcaf19213a9c9550aa1d44086d28e15e8e89216c0da8e99a19a23aa389d2aa48ca493f272515570578609512deaa8bea8a2aac784e94e25cac971192a08cd484304958ab2e246cb196919a49c9f891a724bc9096a16a6aa3e11115655ca389314722217c2793f15cad94654c6a81c4951264e99915557427d4515f28a8685152f484484888da19a146514b79474bc4d893284214518992d415cbd05193e274a994723a1469792e46c4f51f16f48c27a55897a8a484485371554fcae85592f12229d272461562768e8bfa6e0432ac6711d1d428c909920da9c879095a423249d93923a2489154454491a1a0e65bc9d90d23e2464754556c4fc8f93d2222de514a992327e47c66aaa2468693a2b654ca89650ce574bf97723e3249b93f11d4e51b2bcc5)
(br 134
(k 8 20 0x151514a312b33427c631375bc4b8c091135ab296b09f2229f975053a565149d16f06f28a5d4c519a23c4b9672c6a38ac89d09f2444b97524c17551d6f48c5444aa36246438ac8cd0578da1643184c8c513a524a399a4fd3533e1493358d12323a25c57aea254b112b0a288919251a8e5248daba1912b213a91a8a5c4c19792aa2e4649492222569a94112e47493a5e0af48c18d1111e554a092f4842de28e9194e46c9396915e2144f8aea5e162ad8d50da484c1)
(br 136
(k 8 26 0x13528c6a9552c63044bc9e93d544ae92a25eb485455552463d651512ba4289f8ae2d2ba85bca32fe918165470ce6685bca3534256489471945449fa6a32ead8518aba8e56d3909106691ea3a2e11226a47a42538908d522e58c91844982a781e48f2d4139554ba8b52ca4e828c5693a2642c8ab2c2958bd2b219c9a8772bc27a4ec8f0ca5f4959390cd584558b90cd4d43357f15e4851d09ea5e284b395b2c25f4146539694dca69352ba484a78af1263545a92e15515b5ec2b64ea421225a8a329e61428d3512b14945c9309d2646a95923a9e93e2b62d41475452f2b258c8b85193d4e49095b27c2ee9b97d2b6584a715924229d4d2461472ac218d54741bcacade15122421427d210b2124b78a88ee2f55506113ac08b58da2de1b84eaca2569f8ad8d21565a84f53f042214224371942ac9d8a11222de6143693b2c2285515a4485592bc27ea691713a14e9a91d29e48436881334c5)
(br 144
(k 9 26 0xaa93719d4acc50e6448958f257855959126a78254792a61626694e12a438d115aa88690554ab28cc903b98a2b8810872e45a824657b1e9c851abe1514dc5c8810e25aca993922e58c5793e075474c48972b258cb692f29a4784dd350c90c92bcb19795444b91719a21c478ad0ea5045a93a5245a4c115329209592a8e9172c44e491117274057aea9c863254ca9791562f4390c10955ac8916b5341628e89f28c668478ad13e5341269c89f5f4b50a71e44e4b4aaa14ea286091720422e57889146334c507523a164a892a1b48f0f215e6589b2f22acb78892aa13a5688117a2721d4b798a2f212d9705aada6bc409170ce5bc5e8891224acca9553044accd0cd29d231b114e24e4e97d29a9aa7a044aaaa08b1126159504c10ad4d45549d04eaa63c824553182a489a96a4e45dcb885aa5e5245395f1352b5451410b54e57d09a94929ea98a493a69c4d57d0ae49cc59391d4282b78c53161e44bd452ae57c5aa562b224cc59850fa1e4b78a70ea15c9a8953245245a90215b2a24ac6095724eaa89795a2d45899a16f554c6989256524a29394f44bc9e99b2e61a43c95f2ae53c4f8409223145884495a3244bccd16a3069c8aba6a56d1704e87918254ca492b2d4b90b8a6a3145053d13a25c5c93929259c609572be4ac66a3658d1f)
(k 9 26 0x13514e19a30aaf93d1125bcb294618f0e25888130425e28cab9824b8ab8ca1722d85c8da0b15448d9222d2334a093915621c335351222e54f1491324e41c4a485725e2644d8972c45187925424429cc124c1249f0a992a12436891a36114328609561229a851951334af060aa21829792715e2464f56f0c1504334a9aea182254811515f49c8b947c47c15a2f53d2824ac4dade1825588faea1122485e94600d4a31549a93d19a5395351d551813541694bc6a95547cad93b0914ac2bd410ab4e4b084094642822e524a696357d472762d2c796f2ca4bc07eb094913c54d1f0910ac45c9713928c8f0478f653c3e89e8e24bcb58c12de1dc95049a7a5bc8d9611cc2925bc9a91709524c23c7917a9e95e589551022e44f96a0512bc20428466aa2524a711f25c498b90a71469c89cace2ea59cb523615ea0a8a28a14e668669323244f8cc9834e4b189c8ca0ee58cb48852de254b509c95e28d1b17a16a408d50632e4c5)))))
(br 132
(k 8 32 0x952752127e15c4090d0a74dc099aaa574a2a42255412ca4342b5272ae23e9f9372ac4dcc52720c10fe5cccd96513e1acc19392ae484ab4743c88e99a23abb8a32e259cb09370e6504428a715a5798f2da2049c9652d615a9e88f9921d42728f9452ca3251d1332d693847d1d304ae890a1a14e51866d3d4441568e8c128a4843a9372de574574c91aa434c511d06f47c6299a9782aaa987312f514ab96347c9c95b27e204b08d526e25e9385721a12227c4b9451928e897a2228c334a717a4389ea3619a28a2b23d852a1a29a6496d07b5548e84eaba5791b1aa2045e85398213a2443f83698a0ac2bc3711f20c2088e99a2b4338c12ac514630ae0c514e579461752bc9c90e9182428f9524bc5193f0a3314a68608c5444554cd23648d5f)
(br 134
(k 7 20 0x11d28d2114a4d4a291b19a5bc9f9270c148caf8539471fc544750b18a52c48e8c92bc07648c458ab13e2a25891d2bcb595f1ec4bc970b1a8e5e80f69186f2bcb58484c94bc42891ac61a4b487523a3045649915951c28e9784b0ce58c409210a71eccd31427429cc923a1925585292727cb18632d6246a395f27e2664b91b2a42a249c9f97514746cb117a48487)
(br 136
(k 8 27 0x31a5a44842849514a264a48570c60ab5b4a728e11a6088b1474d4305592c69e84e8978c12ac1f97711615ca386f26e14e66a660a9a7a4e8ab2ca614ac94d26a4fc24229c529772b24ddb14cc458970fa584274a39392d24d4b0a2e4f825421c4aa7a1bcaf0ae51c458c148c0aa5244a8831561144586d0ca4cc919825945293520418c559552de634649812ee29ca396112f304a317a28e8e82665595e5349f9350c128c4849714d664be80c25595e4fd531161464d5531824e4229650da5dcb586927e29ca688b2fa51c4c89527c3193a14d2ac730909568e96111d3344e44f52113251c458cd2c28b84e902628d5)
(br 144
(k 9 30 0x26a2b48e81514d4652bcb188b0c91cc6686723a629411021554dcc123608929a48cc4aa258ca28671062b43494127448d3929225e2de2fe27c3156f1122c49a84faa29797d0ce29c9b95622c13e544be9690765649189785455d144ab0ca524539371675045895e1f5530244ab2bc4f88b1bc48c5799a9981563043c86f13a4dcc54cc5e87f14e5acb195b336504418ad23a19c970af09f15631460af22b44b8cd08928c54d1d37223aa489186f4e4b4a7a26e0832c49c86313927c2b8a71022f42bcc10a55253d25e8b8aa923162194318a72920fc37873296204275372de46cb591728a15a5142b49d11727c20d1b057a2e4b89c95615a9aa7a23615e559454742acaa86b07e0cc668a72b21cc48d492ce1945bc810c61bcd393723a5152f2a44d48b8c5061d8353c1fd2728ca299757c27229c4488b19a1225ac4a962474274a888b2d22c4ad05d1cc4085f0de15c2747f18f2acaf8578ab162518578ce9e9591922f48704e956324338790a954c27d8b4bca084fa2e2342a44486722e17497071624122558715c42753908d1925695e13913a558e614a1ac630ae15e2a2a295b0f25f46f09aaa62a6368953141552d6979565f45689d5bc5e8a48a9272588504af0e62f4a68570c6458a289f24e15e4e94e0ab2b4cd0c91561411921543194d27a4e87911615c399271534d5550c95c422d391392c45e8a721c15a9a87129a45c458872040cd554ab10262c5893924e608294a92a6314aa92f2fa5346696f0e6af9630c146d1f)
(k 7 23 0xa989e8a49391444f8250fa1512aca922e5895512f5142468d87f12e27d5b0c12044284389f51c6a8a584bd2317aa29631aa324525350970e65344383995e15e4b8af0ce124568d12461789514e5346695615264854c6a9522887d5442a466a4e15a19a559020ad15ea298b2ca1d48ba7215660a3e10e2aca39651a25544a8570e64bca2881182214a30990c14e43288926a2f43348112346c4e517192354c5)))))))))
(br 139
(br 83
(br 113
(k 5 16 0x2d49693712651ca093d2c60834bca91a6184458b912e1fc4889d)
(br 128
(k 9 24 0x27e6495212a6695323a2244289124e2645889f17a0f66685b36c9a93f2c21125683585714a18c4787b26440847aa619a4d88312e15a5d88511d2aa5ea5e0925791e1ec508930c61642b8732a62c49f89f116294428a94e423c5e966314194568a11622a4b495d10a2ec6688134c4e44f87b15e2cc628bd2d42ec254c30db554334731313244086696a2f430cb315926e264d30479372d5691371a62ec978794d43149aac28884493d1571122ae918c5286ae8568ca13ab8866a22057afa47c9793a9c836c9d2a6444b296909d4bd610651645e89e9952fa334b296d0822b4a08938ca5482c430c9d27a56469ac29a89e95d204262a9a3a15e4bc308852ce15c408230e6122285271272a41745f1162fa2451d08717654c9fa3e1394f4ac9a60854bccd13d4c44f49a854a5e1324886d90a1769c86495a2725f47313534c6183292f11e8e89f8b395e8f8a499a15a9884a2d221c4bc9d09d334275411271762d931050c9d2bca9a7210e118228be15e399590af3141b69c9860e6274479661522b25d88b32449514cb)
(br 130
(k 8 26 0x15b28621c9e9964f93f5144fccd2222de4888109f27a5a48e85daa6594ad8930f632cc104f9764fd3714527254c4f9371cc5c96622c4a96914a2848893f15a4f44b85f0e62a42ecc12762e48f14736c05da469e91d26a5244c8771362145693719a489450f632cbf9861861a66596219a244c50bb11134c7f0cf986514458b32ba5ec0c4c12de5d4b48851523346496b2862ec30cd311d32c588b92bc2ec16ccb0bb27427cc111e276889350bb2043f8b919213b4f4609865d4428cd4bc27c6d8ad186908484c106695a19260a5e214514910912bc324b30ee5ac4384493727a30421d450c65d8698fe36c5fc658a0982618618698b9305730d34fd1f)
(k 9 32 0xab9a61bc4f48105d0b3204c10f62bc4f48f08f96a22c5796719430c9a99a2f4648a28b091e52c9c8619a621cb18c92826d85acd31b65886083048f30c6da8e14b25e6997212a54c2dab618227c5e8c92c65fc3d95710a56c47a8610216a4794925a214b7897a3e56c23ccd09f25e608c912f2e4bb18a2ae4bcba92d12f5a45157d0c102aa5e304b684695e548b12a6152b28ba8ea214ad97f0af31496ac228228a97a3e10247d3104f42f8caa28a11924b4a985713d1cc608c54e450c5156b2ae6699607b0de4e56b26a5049b95e65847aae2de598c916a2f44f4c114921415e9eb7e2722ec4f0b79965882149c98261832caf31432c3a8be13952c32d5326a20c9393b326204abb3e2de0b5a7a659764f84fafe1fc9781a923c398830f644a5e19cbf96309136c9c97d0c30db4bc30cbb2b64d4b196b2b4304b31394f44e46485495a2d659c9795e27c614c117609e2a6ab8af21ccb0c3272b9a3e0cb4e4408a90f2604989492b25dc608bea7a2b2bf82b545224c98659571826348e9771025fc44b1615ab189c96265c4d92711f2ecb993b0a295747c5889f0fe2bc528871264e55309f5acd3061861a5e15abf8a547c30c8f23a31447d6b12f19c578569b61ec47c851622cccb9851365c81521bc5a8bd2ce2ed9f26a55cb48db31e9e8c10bb23c628d7b322c45c9370c55fc97a86908618872624d44789d2722d44a8cb2ce52c6697325e2b6b085f2761cc32866936176598d305d88715d33421d8d1722765aa5a4d432c950b558547083116242598bd1361fca58952724bc3d89307b30c698b52bc4bc9f9b628e554c68890f627c698ad18d26427c399822046358126a52c14a48a5a0cb5e43055967c52d4904a922be85256f31255d211492f2b083496a1962746183f91e2cca492135e63c5d8db18a5b5390969962e2609670ce25ab78ac8aa33e669750f62725552116a132978aa99f25e9d89095a51d374f511))))
(br 87
(br 128
(br 141
(k 8 22 0xa486696f4f44e8da1dc4c91d30c4e46693d2d23c83690a222458669a2294474c50a51ac0ea6199214a11a378c918a4444c8b50f69785286d09c9412621643597115b3444594a0cd45097a8264864a3a30c4c5110cd48ccb0791225745a96224624c4c9452825bcdb9630199223f898a3a4a8bd0a29961cc3f8bd11e0d64294b19a2543d8b310e5481954502f2d42283d91d1d42f26695a29e6589c90a196438358cd08921c2d49907b2c56b0cd13a30c2724c4932b495181444d3)
(k 9 28 0x11d1162ec698c519412459c9c8a5122358bb07915a4389393d26a4c4baafa2ce23e979923142b92e2642b8451162a44f88d1592ec194c918a5745287927e4c48507119226489089284cb12a15a24cb50950991e49a8c51422d432c7b192618194cb0652941cc9319230c5a87f18a2ec2b99a1961e4b3036c938c32c615d3927aa28cd1624ec11aa28ad12a5bc4f4cd0db2a458a5e2724bc6694a24c91836ca915a2ec4d9232b22c449a6206d56b4bd454742b4449490db2a458a6a02f32c588cd57419a4f4aca8a6649a88d086574234bb2fa2541ecad0ea28a498b105d9969ca860529a22844a8ad514498a28a130c589322b21866d8752fa5845993514a574918931323f856959057126b095b2de5a8b097a4784fc4ca622945e9354441231a69c9594f4ad96f1765049f856539286b29312c62146681acb19862b4978569b62245488509891e668aca864fc378a509cafa684ac8572ec2d456a6a15215c3c8931662ecc918aa2868868932334548851923145e9431a62ecb3aaa09112330d3926256cb196f1122346d8a114a2b4648bd18a4fc5d8853324d4b48cd4442d4a2aba9b826a658c189a986488951352ec598a517d3444d4d323e1229b8c54e4448c9135524575310ad1fc668aa899634428b086d4bc1fca90a95bc06b2c297a6a5ac9897d15250c52c8f94f2aa0d29f8770c949c4f821d3513227c32a5e4c4cb098a5e0f29c91a0c9186a09a225e9e8659611923444689f27a1bc49b2a1321c4a512f25408a61966192094cd18a11e2b4528891934d4378930a52a4649760528cd30a2652f272234ba95d12a24cca8bb504850619322ce659a60669b625450883136314598ad4bc7f5142642cc5692f12a6196a1354e42d461a9226a4f8a59664c41a4951a231413cc90912ec36c9e8a5286324a5b1a1b6978cd4449d))
(br 130
(k 8 30 0x3691129219611132cb28da5ac528b59a61bd3909f5e457427c488d34e444ae230630c528712aa6244e4d32923a83595214a418489112f626c41943152498a2ade28630cad18d2c49d2b214ab484998215a306658584791120c4bc8492f66084509c8da2956929215a14a2b4b6996a284e9a64d45a4528932a65046086593e244478872a4bb027c950ae8730de19d3913e5989b1062b4248489122724c8771624e88b1422ec548fe0c35a4d10658bb24e9c8489825548e9890fe224ac9493153d10a3349089a8124cb169324d08b4a6a2926189b8d0a8a5dcb48bb484294732e6322a988f14f26a4f44cad69784c97225e609592c64fd1f032c9889ca8a2949f95535e624448889225249d28234c3fa7a50c689692c6474648b9182484db)
(br 136
(k 8 31 0x668ea48408d1b43f8911d427a60aaa1820ae5e93925e30d212ca2426691e166528ad89e8cb1922f4428892940cd2953d25e90a361691d56117b0cd4846496125e4e53505d8aa84526a2e213b23d5532a272baaf2234c30a5634344490a50ea3d830d396a40c49a91259c9ca426246884f8da2aa6189092a5944e42ed21312ba8b787214ac685b5211244848d2b631a989960a54e52d4f4cc81fc90a7aa48c69323242eccd27415d4c4a79ab4e4b5090821a724fdab089234a192d19a32815cbb09106548456c908d62f43f8931369b87b10a5944a85c4a492227c5d8852aa594c31595842b64dc4a8b312630c8d9772862149d9354849686925e4e88d99231a6688d96a6289c86996a32cb787f2b6224669491cc4d4ae92d3022ccc687b10e67cb394b16a4e4b90d39962726193f15f244ad94915f634604d32c2574b7890912334db)
(br 109
(k 7 26 0x9c94510e8f86189c898986304234891d4be981126aa8a7a5a4f4a28618c117d1f08f8ea5885699a22c5acc927658c8ea4214927221d1f5940a29554e55f484b799324615f5f4ac99712a4d49696f4f417d4f49893525e475211624fc968c95ac2b8752ca6582b521112ad84e49d50cb0899)
(br 144
(k 9 30 0xd217a3349aa7a224468a52de16d1532be4c4c79895f450d4f2829e8b59922725f55d26a4b456c59d7d2864e459c3357cbb08610ed78c529e10e45857d3d15c50c5f09d15a66a8a13d59ca08c52463346f0bb16714557ca9a7a53c448cd4dc1dc2ec655bc10656c448711752ed3d13d3448e85f2de1065288b152479961fc0cb2eca098f0721a2528572763349a93a4dc3a8a19262f4b487f16a69809f5f4378c695921d6b26e2545f457192504cb16b10c3a87f12659826e5bc8eace22c2488f4f4629352c45bc4f84eab624c73032d7153c8e85982c4a532c498cd17a474a19530ee1645496b17a5289314f23c22c9198317a56d45075334bb11d2541525da6a0f2164b5058a72dfa7a1766282e86588d1a61ec588de2549a88f18ad78a097157c63d6306f10e1cc5996b0fe1d44999225a30a5754126223a5685d93a58c3d93721417a4f41269e94a14a9899b2ecaf8524bb4dc575630bb32423cb112a2d4a587b5bd1b0468bd18a4e4598b512a1263d8479624d51b1960b2398a4823c6594f4e4aa8bb1129e8b113e4e856992564c30930ae324548bd13e254aa88da7230c3387b2b22c45a824cbb23c2489c96616a968618e618ab59824bc15a53ca5859dbb032ace23c59cafafa65a8a0deb19730e65ad3918214b514ac95b182d396f2a62c444847a5a024a6eac9712ce66c4b86736627c398831a6274244418c513a1cccb27209759c988c334252cdfa8a28a5683125d971514aa97313a3785697129e4e437ad60ad514c90bda6e9aa5e04eb0a53cb49a12b64c4cb0cb224be87f1624d4399a711e1d4488659865bc498ae15316b0e64dcaf97d2942e9962e6618c12824d53d47c28a214229232b25bc9a88d192314339763045e89f06992621c62a721ec2b8b51624bcb9)
(k 8 24 0x26a2d53d19a23e30c2ec8d11f0de3445a8854bc4f8619262fa4c865a822f44f56151427a9a96226a6284998209c986629412625d4438cd25a5a45486f2d632c618bd0ea9e879162504988c10b14b4428a299a14556c969632729a8688fe31453c9aa5e5d86296a8d85d4304b4a7a8d89923eb7833446d354f4378b32fa3985ac4ca3647c2b5a116b12446c4f9962142ec8dafa0ee2ec571432729a9a61a611e9797225e2b4499272864ec9a9412de1e4b09312aa5d46087311b334c9))))))
(br 102
(k 0 0 0x0)
(br 79
(br 113
(k 6 25 0x2d4549431722ec4084d8a1a5e2244ea5e58c1b9492822344c91f2cc9d83ca6e102294b509e1768297d1472f45c9aa13934c9516248429559085314498ad)
(br 105
(k 9 33 0x1870ce50c9d9130fe58cbd8952965746192712e2cd3927e4449b84bc8e84746f14a1c4b126e1d423a548950e29395d35436a7a27a4084d90551427e9b88112a264a286aa0a2f5651454c44f458a5a1cc2be9c963342524be8812a62729793f2de294b49592624dc2d45d8bd14a5649892d5151f054a8a4d4ae899186444890888378892942a8b126a9e8951861fc3a8b50e64bd210b51022a488921112568225050cb28a4dc2ecb0892504988390448f22cd114f4514690a3a0a5486593947c514850f628a484ad15323e1bc4086d25e1662b93227a484a38fe1112ba299861322ec618b1332b78389212d427a8889ca4247c484c324e27a9a9312862c5491131324852d2741d44dd311050bb20a4886d2d222244a7a0ae908950569054bc9ca3e12f26d1d1212d404113647c249aa379592c4222cb96b23a3998209c9829e8ad0e647c5d8a1a6e5144286724c26426e9c89b89954c0bc8f94324e3d95d2d44c56907f5142d4811121392744e51328e1d44c91f296214ac96932c2048995216a618bd0cb2c42c44e4b51122a4b791f12654ca295a10a2d49514904b13d13f51d352d43694b0b54dca086f12a28e2728995327a624a5af60dec685d94b514b782d45ed394d4a398d27e14c3686f2822749e8851fc40844c9b93b15a9ca2213d51c429412f21c44394b28a2ec4084b222b48bd83d96a514c49912a6204a5a3e29250c2c9992e2504c49352c22924c9794745148935501)
(br 101
(k 9 33 0x404588c11470b14041ba72162ae89e9012c2134ac93f25ea28589224b43048f88f88f9821e4588851242c5434841bca28a510256c3589aac221c6a92d17a45823d012842f24e46092d1925486aa3e25cbe9452428e8448b115c2c44f01953d48453ca0aea5bcbf959484492ca0744e51f0aa12e9a987145054949484898a19132da614a995d2ca4d5392744f5315f44d53f1556fc4d409126ab5845282908812ca6249d0aad489a818d3d50ca791f2de4589ea6e24e27a092589534e4459453540de9e89e9aa214649134744fcaa8b7a7a9784e44291326a295012841aa57cb295516b4f5392a656c508812d25146488508f13a2852f2b24dc98ac210a608b795b25e4e46a8ada6e2844f4b792f2725054512f47c5bd214141055852723e354b793526e27298822d05514214a129e2a44893f51c18d4844b84f0f22754f2aa594bb91324e4dc9f97f37e6a4a096125e294ac93928e24245a5a5d86081e49e9524e8bd2022842b89e96613c6a8c317c574609312965243551d26a1769690110547c7506d27a4e4a78391021bcac93f1394b42a8771822b6d784e46d51c2056911a2644a88912d0aa52c4a9352425e8b29010234f41b8530ee2242a94a1943d853cc59132d226a80852a425d89aa8e1824481dc9d0e223c871423241824b48f192294298972f44a865132488c315a8889b8bd89b835a7a27aa19274842ea4e85528e5949f84ea5a3049a9054444f49fa5e2223a89e89395d4157d2ec1272ec9d10a4b448ac22226a8359130823048294b4746184dd212f430a2244893a0dca78772b24b49f8552fa5288995d23a524c2877404204a112a2c4c5)
(br 76
(k 6 24 0x9783f0723587f1114c4790791d4628972d258c3153f062304b51654b48f88fa3a202274a29023242d5470a619c44905)
(br 61
(k 0 0 0x0)
(br 130
(k 7 26 0x13a5bc62847a6e1240da4e8962e458c81139324cfa725fc4483caea5bc0f267ca1a8e2046f2c22e44f48e95f17254cc99435a4d51435642e4628fe27aa286091d56c26ecfa9213d4e51109e98211ea3847a863249b87d14a2e43f9454c49a84d53d0aea7a888a510a978479425d82ecbf982908479410fe4fcd984923a54c5c9492621aa549931424849793514a58871061a5e8f8ad)
(k 9 33 0x56c752628992f0822aa8f890b4e27ac9888a5a59411e3049bb426cc24d592762b24d501060a42be8908ce16ab295b28e13f2d49796f17225c3f88909fa6a11e9c9632422344f4ae93a4b444847aaa5d81c53d64c1c4aa8a627a568608ce5b51130c4e409d26e4fcc30ea29444a265b4978654448f88892a2b6968b315a4857f0524b520261959142504b189ea9649c28444a5a2cc56897a72b081d5215ac242478b925e26ca38652625954302b5832969a96f0ae54cad9612764f44087f12e51c9089351415c15b18226c75444979310aa1948f16a29423c592ca1a48f9450e62e4569012f412d2428889713a4eca48b514260c2788728220ca5ab61fc9c8ad12a294b28aea8e5148090a12f2765142b93d11a214a38a10ea9c9411115245e8ad0a619cbc83e92f0f222c9a86530611eb58851669c86f1025e44f54903bb26a284dafa26a1ca02234a082494a222388bd12f304bb13d4b40ea64c8089b4f42f88b2c64ec9384ea6a514a087f14a20c508ad23e4489c89d52c4bcb912a6a84589d28602ac98892d25bc9b92126254c968978ea2945c947126284b11011825485941d53d2ea2144bd1f2fa2d44a8733049a854a021fc26a30c3aa5a2d46082be9a9af25a5da8e23eb78a391f2cc3057d28a25a4094b12a169112ba9871022f46085d9661125883926a504a5a7a0f22ed013545849c9262b51d1112024749a8ad324226404ba8b913a5d827a42324528a117a2cc2422e4b087f28a404bb104ac8b50448909821374f5391375641c52f0d54044e56509ca7a35441040ab20da5c89aa4251c50a5a26acc8bd2ec30c908810bb2e4a496a17a16aac8c920251ca490a8894b12a2c4c5)))))))
(br 113
(k 6 18 0x5295a214bb12d46c629050d66a87f274508515052e44b4b11260b146c7b13209913a699662549085c95223c5a959)
(br 128
(k 8 35 0x9a96a2743f96a618752c24fd3512437835916075354b30b5162c489a8e22cebc8588c35a43541249d1e4174588b213a4685a9892ba5e41c88d2261c42c88f0f24084098f22446d4708d91e4c89304e51b25e1e4449692ba618b30de1fc9f94328426a5049888116626c4493d2ba478675641649511d2d21024d87511a2243494b2261e45989516251c498993443548504905d90e2349d84d53944c9e89130c4f53f09d2ba348591a31e43589511227a6888544413a8991d13523a574bb2b22544dcb131425e47c872b2234b483f1421bccb0429351e42c8b51021ec588952e623c6889d13226ca50274368b521c2e9470ee24c599654e48988f0913442d58912a1d4468a52761ec294851325681e5452a42248d97a1452b4689b623e4e4244b31392644a848a9e11224ca99520833542cc912c42ea52d3f1961ec204a38930f626454a9e2ba5889a8fe4e8ac8a1214264c311b2f4d3)
(br 130
(k 9 28 0x3725e59cc13260ad3057d116a388126223c4394926a249450fe2e4428989355fc24d1f0b11b46592111f294214a11210b92b4d108f23e304c32eca786248f8ad27223c60976284354b1044a3e32c2f93b1421cc528951162d89f93126a5249b1452cc47c630bb4843d89313530c4c88f97253c3f93a0bb058a8e274b314a157124b91969c82044930451c9f8bb0dc2ec8e89d1964d43f92f67c17613a56a7aa281d4ab88b0b224c2e8a51969c89915a30446c91147272248a7972c785f06592f514ac97547c182a389d112234529570f624c408d119630ca285992f1a25dafe2364e4ae93b1824bc8505695d4f46d06f18658cbe87b182909a60b49766088110e1626a86b24215a688428fe13aa48731065645089914a1692424fcc11325987b0c126e4994f0d547c274609691322b43d8c314a65ab613a24ca191b0599a65684327216347d470ad4fc4d84c8d624420cd111e56c3f95213d1224d48fa5e13a9086b2b622c2f9471391829f85d8ea0de528a10fe24c588c30e21ec4c94f3142a4db)
(br 84
(k 5 20 0xaa93d34c9a8bd14a26cb31823444a9210be5544094517222456a3a5944c88f2b607b122909962d49f87f)
(br 136
(k 8 25 0x7f24230c44c43850aba2b24844e93525e3a8a495525a1e46195926a9e84e9720ea24490af20ea3056512f0da5e42295b0bd1e4488aaa422e4242ad93d4d4ac8ac8912ae3045513c4b4618fe0d29e8790c62b43893a0b6609592d21fc9089112630c18ca510a2e430ca126a9c88d89c8da25a908b91472144b4a526a3548b2ec06b04944c50a7a56c9a85289d136908930c117409e908d50d64d48b28e5d87b13d30c4c8953142044bc278772d22e4d524230c1d5830aaa9e214568b90ea51c2f0d60872ed5b05d87e5985f0d51fc2e48f13d2945e87b1262644a96a16a1fc5e95b19634cdb)
(k 9 36 0x4bc0d2489624b4a486b4e43887d17a6a95511a1aa40848a8a284bb0b223e5c860aca11f29e9c87d0ce594468951022f4508f21ec1fc8513211f2cc618469762f4162254599aa1ccc110259451d3111f2e42d66a8da176429a605696329e624b48711a25d8810692cc459430f66a8b92ca4c44c8bd1825a84f51f2363041629c85ea8a58c5688b25a554be88d10a28e608c794110a2d4d52a60753551f12f44c4bcb92ec8f05a4bb28a8d8d52922ea8f979286ad8254c12922645c87f2d650c5085da5e5148904c8892e4ba86f0ce50c15a9ca8a1a68d926139096a724393122615ca488111e10a50976304cb0bb11b4f4659131626282d54716705a96b1125542f4c163ca9a7a11ead8810c12e4bb0bb24c51c850813142d46092f0b521c2f86f1265984e4b4a9e4f439b3e0b118a4e54f4b42c44d52f0be1b4428931726984e4d32b63044c99625e4f5455844f44f49d26a4dc6198f2b21ccbe8b907516313aa293512a15c4987b14513a4bc4dcc12a6698589860cb5d4a547c1764e8870f2174ac88112a2444187b07e1845284f1122f46185f2ba4744d87f2144f49c91f19611c3187f1362948f049a3e56c5e8619625a82b64b4939770e2379764d4bc96b2e62245ad3d0c624c5e88523a2e43f8b11361ec5a8c33142a69e98f1262d4b495929217ccc97d1724dd4305f4c34f40d30ad224a4a7a5d8c353c428479960de608b59661826285f25e8da4228e11d47c3996726e54c4e9554e4a29592ba56ca185f147272564b089d4b415a90a5e2764d88d89330c564b517313651c8f86f31428a8f87b29e28447c9d2ca51c6199608d2ec5889525e5944d49d0f626c3191ebf8568a39626d93f))))))))))
(br 143
(br 87
(br 141
(k 9 29 0x28a688b30ce2acc94dca79532ca0a532c8729225c2cc9b9a62d43ba5e5f4b689319a5ac2ec634bf96309312e5692b1354bd7712f4e430c8f18230a658670c31824d4ab29215f28a2e45e45495a9a97d27252ca4a6e0ad4dc65939182524499920c9694c68b938a5b4515491524ac324a494f4e4cc864af60ceb78cdad21a2274958a915a1ed5159c2ee9a86725e314af94b2922ea4289a8f64ad6b4844dc24c6593921c3b9830cb25c11e4e54530c698a5afa5ac9f8b5404156312618773065944c8cb5dc338b319a1692eca89492a652c9c8b528a11c2b89736e69ccb843996978658c34d44d45292b1325249c9a62429ba5a28a59ca689549c15230c9729669ca696f0f61692b56724224cb884ba6a58c95895a4e4b53d02b5355443f8b52e64e49596327e524ad94b29e594a089314b06497697a8a2eea992716b4b49ea620ce0969b8658d9aee22c4a8b9152439830cb11e264be8a51923444a88b0bb2cc238770964fd9b1375fc1769792e25e3249104b8cb11e4dc6093f1a25d8b30ce1dc4897f65c2b9270979824fcbf8c911e49c9b8a9a8a53c4c9352925589aac6292958979a625e3d89a8730c1132c284516b2b45dd6f04e13c6145d82ed6b0ec4c8ad0ab1fc4d5451dc5dc570c4ad61e48494926a9582b56b1852de60d370f228a9581e1695442797d28a0da488d149c54490945182424c91212821dc4693514221c4c9452cc4ac8494526a4a8a29211820fe6489d11e1824a84495a2885981955f28a9b89509e1922444a8b10ea4f49f94b2a26895324c0bb3043db0a2544e8931661b44c92e61a0a26a21ce3)
(br 151
(br 113
(k 3 3 0x3697a4dc2ac8f)
(br 128
(k 8 25 0xc30d12d61fcad0a662c668a28cd1b65ed371372c44d4b50db0dd371925641386f2463445887b2ce29c1d90e0f2324326a28ca619a25acaa8a2a6614e528438e215a5a86186e2c46b0c913a4286dcdb09657cc18a52f65aca788723c4c4324ad1a22541b45490a1c413a4c889124479750ad5a48e9092724b4488ce29626e6d97a31413a4d44795a30ca29761a22b86489b89906d1dcc3077214528b51372f41dc7b18a26e5d8572ac2ac8308f0bb4dc9985714e5989b89ba964cc4296718a294970ac8ab10e4b87333e48c344439331061cc6d8d657ca596b0655bc295b714f23c29c61b4e0fe1258908ea8a4d49c89c9a22a93114510e4d4ad09761ccb)
(br 132
(k 8 27 0x1564b84b96f4746d8a70c13242652b27218a25c4e97623a0915bc5d95f2d653c3b89761c5a9390a8956cb9b713a4784e89e98656823cc32cc1865389f0de19cbb96734c1665d8791423144183b14a15ab388938a52c5090e414b785d1521a2378c315148ccb04f93a2b86592e0be699a1097196398658a916a2f4648bb256344d39bf142ac8659b61232ec6d85d9663382ec628a10f625cc31dc25cab13915a4745d91ea286146195917a224478bb514d49410cb15f2b2a294a15105e941544b6adea29a730e60ccf8b52fe15a5c55f2ce54d2314519232cac87535267c5a9514e45bcac8acae29682b4688752a62eca51b54b45396d34c57c699594f537)
(k 9 27 0x4b9765a5672ee194a59752f24d4568a70455149c85596b32c2acdb07319c2b4214c19230919a25594b2d6144cb0f22d49c8671524385397523c59c32ca712e12e608ae2ce388a585daa6988608438c92b4b90db11e2acdb99704792e4b4558ad30e6181b6b69452b4619391532beaa86d982182c1a6e2de234589a70ea334cc8c90f61cc5145c95a1826186d95f0f62aca495925a9baee06f29c28a4b92d30e2acc36fc54c5584cc7736cdf85d91e25d4d14526e1922ec5887b12e618a521c2ec628791622d43a8910ce4e42b87b14e2545c8ad26e29420cc928ab38aa82ec9713a5ad6713e36c12ea9a6a12e5588f16d0ad59c47013ace1982ec8f141514371675bc29e23da927219468844a8a2b89c854ace2eca71bd3422b24d5851452b46894f54412d345672b2a68648164ab2de1ec64ace2f89b9514c42ec4e9a70ab59dbf087176669969085e983192344a694b23a4c4bba8a4cc5296b2de6592307f30c2b88f0871ec14b5149b996538908ad1d42444e96b14a30c418733142d4c11322e4b314512132c18644a9612eb986f08f36c1bc4b8e62c415a4b8db0ae4e82b52129c2b4b925615a05f25ccb1351ec6d96754c2b56f10a264d30a6912484274a916b5249b84c4c1324344648a951411e61a6a31a51499044a4232ea28b59a2153306448ae15ab493d056a6e23ca695315f69cb596730e67c60a4653c27c1d92e2d6c29962e229c4c92b2aa15623d6b05dcab26e5152130d41015d31324a286728220c39a9610e5c8658c92422ee9aa662d22ec9e94f0ee3445592b0cb2b44787f1225281ed45196334a88b133254c618b934d05))))
(br 113
(k 2 1 0xbb8db)
(br 156
(k 8 27 0x1cc4d4db0db1a23d85a8c327c344c9061b26849310618f64292d07314e8e8908ce1271015044d490afa618b129625c2b8a52b22be8493d2624b449d1d23c1869086d2be2d4589af2f619c3b8972ca4f464909262b581869ba022a4b586730656436cc92622c49e93525a475230d126a25c509092621bc4f867192474ab18a0c2ace4d448527514b58314588ca2742c5010d64fc254972ac5644e897266a28575044054b12a1e43a8b1097484db88f12123a939873449892d0b3a8a49cc395f15a8482ac8714e56c9693f1674252312315929c9089d18a5949892d4dc24e48d452429e9962ce2b49093d1622ac8089f2ec2429b8c5262594a691d3042b45387f1324b45d8c51622ccac92b12134cb9)
(br 92
(k 0 0 0x0)
(br 105
(k 5 13 0x7723cdb25627cc3856a4e1862649d29256448449a6a4dc30c6d8b10f25a4a49594045a91d)
(br 166
(k 9 30 0x1944e89f5042123785d02b2ac4382eaa614e499a12b23244b986122919351354041a25a5b12029b84e88f1924043f93736c1fc101244988592b48f1562544f92b19222c499322125a9331210db1829b8c51064243144889f2ac9a87f19c30c669352022d44186f1162f44b92124e59cbb89a90117a6d8a099227ca9a8a555092e24aca492d246594989012de2945a833a8a15abf890a6a2121fcbf96b14a2149893516a4c8b10ad0a72646889f076564958b14146288290916a484b592b0fe25c9315622c4185688f2a65d82e0db1125589332651449c36c4994e47a3a1375049198d262484418c516a242124448448e61fc9684e8912d68086d91e1b69382d53748c2c86917d42427e52c9ea6e4c46d8a2a0226e648a2b1a2bec38849055dc5a844a6a26eb49210515ac4b4414649356144987f54cc312e568a2a3a298568db28a1052aa474489862949a96923c5887f16a28a0ee4e9921824584789d344424809351a24cc5a87f2643044e93e112558c51ec30c12648c3b9352426185d91e26a8097712e568672d628a4f8c50c32745151d2cc59caa8c915a2ec5bc55855a6a514c1a422424b8a7b0e2d2688b3a460a0a424e94e0ca52c2b8ab1a227c99a6e2425dc45848c5d921424b4a8a4dc4dcd126aa982663393714e6d99b13730c3254b10e20c5556b17658c5152314f4d4a98544909124d4609591a22882ad21615050aaa42242c69692b2242559712c64d491a7a26a4242286d9854842ac591414f44b8a092a22c414d11354dc969631761d8909332462eca98a726e3445692d4c441428861ade5c41d92d2b24d44cc6710558c558e61ab2b25c4a48d12c65a48729629c36d3f2be4c42452313561c36c370ad4cc4ba0227a28a9692710a10eb58c112e8e861c8728a1fc4243f9564dc138bb20a4744b85723ccb)
(k 7 19 0x21cbb84d48719b12149cdb0ce26aaf8a912e4e86f1872aa54cbb93e47427c8e8b1864a3a564bba4e23aaf89eb0e27a49d6717d424ab1090fe2452327e23a162558b3a421fc6d92306e61c339274b42749a89aa5a8084394e30e2ac4d48e95925a4fc80a4e13f21cdb12e4792113e5dc969312c64fca7a4e65cc387311e30c1634f52711c1b9230de54d6f))))))))
(br 141
(k 0 0 0x0)
(br 83
(br 101
(k 9 25 0x872ee1cc668b12aa30d2f0c33041bc618670ea60cbb965564414c92ae51c6d9230bb16280893ad6153535350912ac2ac618731024cc939354743345893210e32a5a5a4ab83288551425d550ae0314b4c31320cd5047324e28a28a968c30cd22cc38a9ac62f6938598ae10e2087347456449c8f2d262c4b8570822743989919a30d351355f41cc5046525e1b6b7a0a19a1542a4894dc49c978970e630c9693710e9c8a28632c61ec6d92710e5345bcc312e2ee5144798b27e56cb188eace25e208cd12e11e829272ec55c534a512236c9d1234e50904487341496939292474c112f0e62244389f2b65acbe9270c130cb1a421221fc5289528a19cac9510a54249b88093a27c4b8c92aa4149a9390c1484ab61451c378a685f2ae1cca291249c8e9a615225e4f8979232ec2948724e13eb58570e60c10ea8e99a19c5241e8a9982558979a624627ca394527430c60897aae9b89188713a36c398ab1864dd390a5212182618db2d648d6f11d2a69a84ea6229619ca9a4231649cb194724696a7a2465ac9892f20a4d44e87f11606f3046188b14a264338e651c54d1d1094b41568eac60e61b85592e0e6a288708726a2444481bc730ea0e42892a51c4d49d11d48c504aaa6e1126d8848a51949888b1526686d94727e4b4be898a6e9c85487324e30c4387529a2944b8ab4041124089d1524cc10ea284649cbb16334cad)
(br 61
(k 6 24 0x20a4ac568971564b49c8959664743b88117223a2498227c16c24a464d4a29330248e62fe9089d10627c649050c61662d9b32665143389710e9788b2021fc5a8c5)
(br 96
(k 8 21 0xc589e8b58914143151d2124ccab05b24e4f89eac61632ac2d9372e44bd472ec4589b86e19f2aca3821aae1e44287517c2d86b1061dc5697658d5305d8558b927d2f2c65985644e93e39855a461530ba1bd2f1055fc5645daae3244dc9d12f26ea388114948c5c85cd2f26214427c9130a4f493a3a3329585c897b0a9c84089d1221f4bf95725a0774149c92d23a424852ca5582e89784962c26557172274bf83791e0ee176ab9652964f49f8990771d575090a9a648535214c45345552f212a48909554b4554810a68a891e489310be1242cc750b62e51d1b323a0eea6a46b798607e1ac9188b0772ac4189f1660ac2243289f27220c9191e19c23d2f15c3664786496b28e4cc30d3d246ab9390ad2e43392b1662ac93)
(br 84
(k 6 23 0x1761bc9889f2e64b48492116a2745c88b162132698cd0821dc958c90371a611a2644a9012ee2444488510223c5e8b536cad12f1769186996619a82893)
(k 9 30 0x1764741e44e84b46912a17619a969121445d49d1224cc2f48326223a5bc9927213a5c8b79925689f1b619a5aa5e0514953352f2aa4d41588b16a808969311454744295712a4d49b9862ec1b9211024f41ac9f13728e15aea4f48e84f0aa2ac9a80f2020dc2e8ad2f45c85e96a20d2f013c8513a4b4908911122c4319874bc5c8db0bb3342d87327e4390511658c9391e12f2ec6706f1861ac5889520a20c458410ee19c4e8c51262b49702747325652cc19534bc15a3352f12f25474d210ad194b2935020a425d93110a0568c62844b87d10a52c5da5e58c588411022e51d0a595a808a2a0a25e9587730c1092b52f07d474809051b620c458a51624f82e4ad2d44bc670ad172499a60a997a2ac66880832a3a25c9c8a117627caa8bd26a122969211591424d41e8591225549e91d12a0ca669126185e8ce2ae20866962324628c596a18634c419570ce0dc9b8ab1923145a89d17a6d9774bc3b88e86684094512a84931175102909864cc418931160851022449f98622c3709791d30c809312422944749313a2c4d30d336c212474c31374bc918b14e430c8096b0de48c4189314a36c55932116274c912e10e5a8670459565145a92d2fa316b390913e4fc5155b26e51c98a4e12d2625a4cd1023245888313e2f46992158c08733448a8247455c8113e2c499897aee2744188b12e2d41596b15648c338bd14a3984e5211922ec5ea6a5680634246994526a144349312b4ac9490f226a4c8b112e6185f11619c528a119217615a4387911a24c4c88e9b61ccac9491922c44bc2c9231264fcb49092821748e8bb26a564a485690a6199a05698669a7a315051010a29a651c588bd2022021865148913a51cbb0cd4c42c9231925685da721a6338b54ad4d13d0669764cc408b506520c3f8970cd1bc2ec490ae1220587319f34c809212560fe5597717219c20a5e1dcb3)))))
(br 151
(br 113
(k 4 7 0x28e2eec38b55ccbb2661fc628db)
(br 128
(k 7 32 0x1510e24254f14a1049c97309d1dc589370d644c244870b32d4d525a2a64786a8665d8751321222d49689d28a2cc3a9a911e52cb48cb30c3546dc8f0f215c339420ea398830f60f21965284093a0826284f12a2643987b106324851392b42b46aa8e0b54dc528b118a2f4648cb5bc04b5449c92d16a1a4bb0e21bc4094712a2c4628c91322b4598cb14219cab03592e5cc958730ce1dc568872a4544db)
(k 9 27 0x18a5443f84082786b10e25a9c97505f1e4d50e207917c35982332b485591e0b925d651425d8c91971962383ea620d521c4b9520e6186a99a615334c5705d9a62f48996b0ae2ac3d8950e628a4e4b908762c62891132324568ce2a62a45985dc2cc6d0fe2d4958910e25d94508e254d518a3247706595234c51cc136c2ad6f0558ad2a44a86b1625bc618d64dcaf96b2de64cb992b0a65d8b31b62d42b46598734cd382386b1061ec6d9455dc19853cc119c3147314f0e62b86186193717736d551524d4a28ee12b30c5dcbb0c31dc3d8a516a36c6995326a5145f044996438438bb23c3046d8cb11e54c4ba9a90831ea9aa2324698354a28b35454730e1fc959732be0d35454f14726e2385dade18228a69a42316a58730c91a661851454aa23244a8710e620c3d89914a2cc32d2115a2e46194b21c51c5ed372de5cca78a8a8a52c3987b19c53c60a661aa0d55dcb992b51c648a51dc2eca1414186325a90a512e29aac8c930e316b5889a8e12e6184493728a4f4872665d81aa6594b19221da908e2543388f2a22643d8831665154f1454ac1d4ad14f1aa4e4a48a52d44dc186c785d8ca5ac4a8bd16a4acd511323c4c8c90f620c56b2608291e2d4529390e2314649764f4958ad10e508a78972961fc11d5307f0c66185d8be26e5286194769c478afa26176b78b78d50ce5dc89ab22f625c6f054cbd224570e66988284dcbb0bb5dd51156176508830651822ac528b525c51c6b08964c438732a40961bca296f3425d8c512a20a0ea358b513a0cc4a98213aa887f1512a4508732b2294648830f6264568ee11e15651cc136d09)))
(k 9 35 0x9b8a6882a422049b93a4c425d2d15a514c38be9b615c24e829a62ac2d6a98db15624e54a3a658224ad30c3b81952723a0ab23a1e4a893149c62d210e623c5884e92a564498c51132042ac618cb1a62ec58d5f16224d052a60ab36c4995937e0fc299510bb1494756b2fe15ac98571662a66983b98632c4248e92ebb84a8d08db4ccb48c9092314ac9492624b5375343a8b93045dcb51212d6514474479524dc4c8b54d41625495326a2bea69451b634c9ba0204b8872020dcc393f15a4f43387932c609c35ac4e9451454149b9091722d5470af95234c4fd3715a304a493f2d256ca693718634d272b2544b28752e669cdb16261c34c52a0226e4b88713528aa3860947135404b3099156484b518a4f4988a0a5a2261966498f2be2cc478d30ae5ccd3899162126619870ea314314c14740f28e97212e51c8490111d2acbb4e4264e31450a39860f25d9374e44d4671564fcc6933069a6aa98a299628aaa94912a5344488993328a8489c84096a5dca38c5112644a9884a9a4885a8b10b125497133212a884a98218296858a964f40bb2c45c8c54e48096f256182a08bdaa20f6c69452661392ed2d0792665145a8872cc11d533062142f49502c4bb0ce2544396351c5592e4242ec608b530c27a504b58370cea383f90e4cd4b0bb1724cc4aaee2924e44a9961352d43d8cb172304b58672f65bc4493325a89a3a1131a630d0112a0b534cb1867196a38752ca202aa8892a25149594b27a4b46093a0b12264cc4095312717b51c5a94513d5f4a49533262e4bb1135dc84a3a25cc89832964dc5455911d2a24f4c9a5a05f4748994134c224a12a428a5ecc198551c588c51722442e65da7e06f2ecc313f3040dea09532a29b82ed3724c51d2b093976998a2902266a48aca7a8282ad7710e2544dcb338cd5)))))
(br 73
(k 0 0 0x0)
(br 147
(br 106
(k 0 0 0x0)
(br 83
(br 101
(br 134
(k 8 27 0x515010bb11d51c978a3ad6414244b112f67c0f69198a20ac9897b165ed612420f6999370b7ac259cb380a17c9aa8a4749094912f5ec30c9f1476bcc994d3164c49b8a3ab618651d510c310919a9797729a3044e8bb0ae4dcc51231ec21c4d45152331a4757725e5783da663b83f89d26a4dc4fc3f8ee484ab19b2aa48ca499f2624dc1ed332c656ca88a4aee5fd57066ac24149a93763c5ac156aa93129218a6493710e3b95b07f5442bd63077474c78a38c55fc4f9b613e19a9799714a36ca292d24216543)
(k 9 29 0x568618b117617cc5ad628a14a8085156f4f4a69392c62aa4149c94517a4cc98ac215ea48a6afe56c2bca2862a5e9085150535e2c44bd0111659c0f9632b64383192109d4058b09c93a294baa7e2ae20241499a5e9a8c79bf27e04f2bc8707e20aa2afa9195128d3d1226bc3397f29a524b997d048a7a525631769189ea0a10e9f9652864c4ad85ea8a4784c52f27c32432497887272908c51624fca29b609d5842f4439460c6c596326a6c52d1331623986489f26a58cb088f2ca4c45953927a2c43f90125a5589c8cca8a5846089114555cd19632b6314a49331b64fca092d186a384f49f09f4bcb384f821a5e0a94bd2309e254810a91029687312f4840be548c225a6685e49098f16662cbe9524b86d92d0ce17ca309e9012ca56ca38951322854525a3346d81f2fa438979a613e6082154519a304c795b2fa36c571010ae4f4c31351b626a438c326656c919af2bc2f41ac5993e61cab9cf2fa15cc78a4a4658ccd86098614552480b5e2d6ad84a95e17a5857f0ba147334548c118c0d2808f60872464e56b2b658d8b23c544334a394533e21c47aaa292809432fa2ea9e89f2ad1d0578ab8572c22c4a0ade58cbfa464fc4f96525a5dd37051a465d4b291d0814cc414c911d544ad8bd8b0ab29e89e8c9246618c504ea465284cc7b10e2049eafa2aac58698bb2b22949f04a95e2f4648c513e6d899852a0250c4789112f4f4ab0a8a4655c505334dd09))
(br 113
(k 5 16 0x23c51a5eac97d1022d49593d26a4e521156264528b90fe4fc848db)
(br 109
(k 8 30 0x648869862f45c93720a1924dc23aa1a7a5fc988c492f48c4f4ab1432e42e5470a94b4ad1924f4c29490ae1525c9051861d51d14734c9a95d19a4dc5589796a2742250d2624b5610af21a5884752f24221acb93d3144bc448be0af4848e8654e410215e8692d282414aaac262cbe9394242246183b98a23ac2857a1256c314b90de4f4439051fc18a2b4a30ad26e9ea7e1864f8a39492824c4969552fe5449c905147224a189ca7a2729b8869022c450cb91391945489f15a34c99)
(br 105
(k 8 29 0x50d6b306978264ad08120ab09411515242b87751c958478c33341529c8911762d4c597d0b530427d4308f1745784f89918656847a6a9e82869784fa0aa382b4a3a762344c8a12ea1860f24f97529259454ac22953d1055f427c5b0b54e41226196155c5358b15e848979592724fcb582496616c9a8af142212568a516a3985fc8f4844f45693a13b484a6a6e2425c8478a2a3a1d41793536a5643e9990ca2d6a190514a4b48f1721cc429314bc4e92131656c9f93721c58830d514344e501)
(br 93
(k 9 26 0xd26185ea12284528b51525245c89d0ae1e4ac901192b788e89134252490810e5485aa12194baac20691ac5bc8121498884a421512a43c95926a4c450a8a5e8a28fe063544b9040ac2424c902f2422b48493a978b093717c5d4569494fc1529795e1431525ea7a9ea022ac3f95726a284a2884a862449885ea425241e4549122d45c89d4bc9c88b20a47811e6186f0b26145984e8a91dcc593310a294a18ab4bc4bc4497a86837832a8a246424338c327430c9a84511e568328b2051c7726651a5e186508508ce48c32a1a4dc5285695613a294468ab26e4288b334284618b31020cca493e10d1861045ca5e6288e84e45450d091475050923349fa8e5645192108311254451c8f06b274545590891d427cc506f1566484f88907d1ac811a913a4244793930a4c4b0a0a18a0832acb0a663346486e09d27c5588f0ca174ac8c51661a510ab088f156274812724b48492208121a3b946306212484ab2b45a4848b31052746284e8ca3345955925a4c53d1592665ca5e2660de2c65593125a4e547192174b584bd6f2565f49ea4228c5c9375042041bc669552244bc8f08321a274a48b926e5044494622c4bcb789e9594149102b2489021d52f3149c8c910d4fc57a4623a54467c9fad656cbf865212334485051214e451d7b1214f41e5650810fa1e43585726e1d42444e8de2e42b48f2725198623a0ab18a214c1a3a979652724c4584c292b4342b48f0c31024c53d0c3156668bbafe0d21d49b89d0be0de4086199223c4bc331522465193d040a5ec786188127a2b840afe8288b55cc1)
(k 9 30 0xa32ee0ad405231094bc5e8c909d59442547017a9787715a518c94244f54d0ca24459ac207748c571092723d8808919464c88497d26e5948112f25c558b928a21405e4e947262594848851011923ba1a21a23cb113d047a1a2c4989352465196927e5acc28592aa12a8487912210460d3d16f5cc9194d51c19c851012b4404488950f2274c91492cca8a5e4149b99a21251d5b10d0a308923c558518ee1945999a10926a5144c91e16cbe8c90ca2acad13d1cc23c4a8570ee1cc868ab166204649632124885452f28a214b595e10d284a292e2e44f4849011022e4790a327a324c78ab4e51d0424af2b49ca4227c0ab3242294d2925655525611ead83aa5a25432873262414475211234dc4acb19753062bca396b27e04a92284ade1550f21a92b04a5d4348ad13e254448de48c15a47a0a13f4dd390a4aae535211052ac988b09394b420a488ca9e8a3884a82414b29511925ac9892d13d4bc4f5612744bcb918525e58482a1a23a21231e8eaaa53451c4525a212329312422498207f086244771492424742785929a28ec295712f514b989d12f4f4a317a4ac5c86510227cc5))))))
(br 113
(k 5 18 0x27662a625844793518a2ac419491322369c8ad27a4cc9d848a3a5652f2fa23a2c4db)
(br 128
(k 9 33 0x2345d986334358851a22551b26e10e559a10bb5f4589591bc8695511e2645a825e5a80a92a544c31092b42546f11b2ac1c4912aa20c458a91092f430cd112f0912f49b8792140ea0ee5a89792a4dcb39bf2b66188d0bb4b442a729182ed493142ac4bc8495b1512829195528a11e4756909e2aaa4811c6b162378b49092724dc378f2564c314521c1fc22c569761eccd1972b646c9694521a60c5ad1d2644bc504d1214214bd0bb3144b0559761fc1d44c90e2a4629552b21523c99212f514a502925049e95148d612c653caa8952b62f4be93730d35266109324868b39371555052316f076b9848d6f32e64c8697353c9583fa720875ac9b99b2ee344aa96528a5655b12f2b2c186893919a2c46292f12f5bc6488711a3788d97a2125bca28c92b44bd3528c21a4752f50c11e8d88d95a19a2f5590c312c648c514a12e9a8b507925e2b4be94526a29462a7208d96a619bd0a26345285daaa186a285a932439331465984748687f05e4ac568bb2b6618bd1622949b87b10a50c9f13d37e4b4a49af2125fcc789d2ee13c9993914a2125198b2865bc57d1b0f22c48689696f352104c48651a25849884b31e65c4f4a486d31e5849c951424425430fe27a2ad6b09f1922ac86a3a21a9984f025956a081999729e2ec1947f46c5846489723609cc34bc27aaf8cd13a6bcb799b2fe5749993129250c9c98f2ee46d7d12d122434c893d1925749c89d4d42ac1671c49a8b34bc668c931e4c4b195b2ba5450d2725f55904e42256b2ac528d61526685591a22c4e4234ab2c425e4e8238ca434910559223348f18d0ab314c302ba66434790c51228d84b51b0774bc6896b0d15842346d1614d41acab0ae438428a50664d43c83f0da0e24890d16f1d44689a90e08758453d33236d78b311651a466586589d11e2d4379432366981929789930caa8378d63141aca30962d49a8572b62944293324650d3b)
(br 98
(k 8 28 0x25c6686488d88560c289552d605128c7f1761ac5e89eade2129189f11d0c18bd4751b21227c868c94bc53c86ab2618474ab246608434bb12f5bd21018146d1d2aa2ec648ee2723695908e2f44f92130c4b97711620d5b12f50c1744ba660570e21fc5e8cd46c258730ba20c4589712a28cb314a324a127d2f336174ac864aa258cad93f27a4e4be96b13348c485351391553021b4b99394848693f2ca50c212aa8970fe65cc093f4f448482ad60774e4952ac434484415092a2558e627a56c3f8bb4b448c518950ab26a4f8bb47459c5fd2111d435450a51560ee9993f1764e44246712e50daf1211450f64352f24625c9112320a485370c91394bd1b12d0a32b68e90d064a3ab288e8ae2b2545350912129e864ade35e4f4cc90d26a5bd0515112228a86937484c332c4e44249d10a089304ab26a56c2ac5d88b17a1951d0c148c3d9370c12cc6f1832a25345e93727a4353b)
(br 93
(k 9 32 0x1750cd2861e51d2aa2c448c4753914a14a4250511662cbe93708497d28a8287908f334ac9869e8be95227a2a49c8a52b24dd3526219a59c849374b40c348c52975286534a487126a9e93a0cd4748505ac8714d15932d7d1414dd232ee5fc9798b28690848448d3d32c5e88b0cb20a8d92d11b19619c5e88b1928e83452321456ca12862b84bc4148e8439521d43f88525a3351b2622469083692f20a4e95a50c2b8de0ca15a11e979492b211cc319227a5288d83625e198850c30fc2b943196b7823d371214f48d82b46d0be5644b88b09223d053045c8688a19592ba48c979092ea60871292334a289d2724c49a92d14a484ab13d1692ac469432c229ea288508e8c146c9b8de524bb95f14a5641c8c926a4b4c6931594044a0a4744885f1069783f0ce558ad26a27465a662b24c49a93d28614ab595b23a2faa28a104b4dc6193e0a94bc6692b1624149b92d133524be93f2861d4a28a526a26a65852a3656443a1a1965a44f430c2f44891e5490e2cc245090911e464a5e2c4234cd0d11fc6c4cb47442442a9a5641122a4a49591925fc65a8a908328754c4484514659612364393a122485370d32e432c32c60d2f23c6186f15c4f42120ba688b123c668c94bc4e8a286a236a69312ac0961bc55808aa290e1bcae98f484b48c92829796f2125f49b91b0aea188483a8a490ac689d0f24c458a7206d0770ca978b127a124989564e49b91b3040b0ad650c598d33069794d0ae5f4af91e4d4379591920895bcc593d11e534458b32c25f4ac9233043053713721225eaa9430971b4194a913a5685558d15a9c8689af1a66585149f96f4bc659394c5050bd1625144397715a32c609391723352d12f156474a1a6603523a32931143414b092d18625e558a127225e848b927c48c8e9450c34d4909331965644f94343551)
(k 9 32 0x12162459cdb35a242a8844a9a525230cb24657c5254d26ea09352c22647152f1214c415cd125660c137484c91a21c45093528a2642850d2c24e44a85852f2dea089115a5249b93d2fa53caf8a49515352115f2469c89084693948c67123282988989055dc43462d214d4cb2569984391e15f0ae908b789f36cc488f1213244c9832ee344b094356c48c56a760cb1452fa9c93148c9589f27629aa493525e5844c9860574e4194cb46c36ca49513064acb593914530cad941276b28b5064a425c88e8a930a1525589c85283f9524fc1fc8f13d65ccb17abe8b084a1b15844eb0627a4855b13d08e9826196527e27a9786f5bcac82ea861062de5fd214c465c4856f62c4e44e49d12a1d44c9b624232d3711d12f1b64d48e8b548466891a62584ac8bd4cc32c8e8a6ac650d0d1394ac5c84e57506d122334458b91a25a50502245130d650874d45294315256c9890d46cb105244d53913a4dcc294132a624a6aa2114ac8c12d226a6c4ba8ca5ec528b52c52d11d16a2e42fa8e9322145688911e4c44f93b28a0cb25e5149d48432d0d34c1fc19cb796b2fe5eca0963236244cb12a2b4a495b13e2d64e499a422d6518b513d334688b925a59857c9796f2ba4349f92d2924844bd4d105544519af1226586f19a48c1b61610ea658951529e86f2ee48c9c8832a2aa92f192a08979662464f4c295d25a5688f2364ac2545ac2b56f26e5745197d4146888f16f26eaa92130c30c978c94ec50d5b0c32d509)))))))
(br 113
(k 7 28 0x4845556708329d2125a224569462844e82563c9469b89b9664d452896962156688294c54145d8809370b11dd1b09626454846cbd15628a5295934252c2595326a264870772d45c80de4ca366980de9b97a1345a84b172414b593f1762949f0b136c29c8f)
(br 128
(br 109
(k 8 26 0x668aaaa24f4989350ca0ee52865a7e14e9c8feb9ace5493948c9d94f13e284434c307f3444d8584b294b4343894f42419686a6663ca6a5a0264cb4b44da1a1ec730a91a28e89c95a23a48c448ad23c23c9c9651a2244548c323a254b485399a588968a92a230c475092622b44b48f65c54426c4fa3a0ee294a310d424c909199610a6492d11e11e6695621a11e5397a0a32b29184315a2a29895f33e50ca294b32e5a4a793b4dc554544cb33e194c68852d20a75448f13713296865a7e27699850a1a19a4fc71095344334ab0892f43349998d2ca2148e90d2d2649394441332745289129a26c508ad4b46ac9994b15a564bca8a54432ca8a2262c5453709d30c588a29524e497)
(br 101
(k 9 29 0x52812c5dd5f0ab11d3309d2443c85594691884a3a1124356911a4e4434b79515143249197730c09e8eb2e0794349f12d33413aa888d2b21e4b493909d4b486a2223a444730910a348c0999b3664444694127e0d62594f32e20c61a362b2444418a2a5a096918fe09190a55842ac22344184193e13a4884361c294468c911220c2ce48d830a62cc0980f06e20d7704e06c8885f2d63342b98709e65c4e9760c695510a4d4772a22c45694b24484a3653c8e95931650c2494b2d623a64a8a145274588c91452644f0358bb1923b8b228a9c8545453441b59f08d14a6687505d857294b5959192474588ab19a1b5691420cbacedb94631a234518911fc32eb387f21a598868d5a2215aa293e0d3a1a4897519a5a48e93909d1225598b0e628c4fd9761c870832461763591e14931221cb28bb43452567212284b49512722f68d8a59432661795dca48ad122b093944460c488bb0d22340d8430ae1ec999970f21b45989f09e47461a8a5649713d21a1672d61cc4294d474528ee0771ec37a460ee888e998623ca7)
(k 8 26 0x1521522244d8832f4cfa365242593914211a46ccd1a227412479214ac85eaaa19a19a5594d13748c5384292e2348f02928d99ab58a726e3154504b2c42f49f0ad4d448c435370a75dccb891ade1a24e48494b28a1a2869322d64dcad0919564344b17623a2d69191e2c2634cf90d28a4245a96909f28c8709ba46124b094b09151448d09176ac86459735663c2ec8712a60ca581fd235bc28c1b17a8d84795925c1b4a489518a2aa3144a93a156b489e99a2d423c9ba723328689cab217a3443286892e5bc86a9626e2ce9e89929252cbb89746d1130c0ae21cbd28a314a501954521a5945187514a8499b0848bb14e554c348c2b4cd06d4449988e90a2f4549920a546c1fc4ec96a6e46d1121213a4c886a3a1761b437a4623a4f84e8f628a2eca593b132df8618bd25c1865695914a15c4f8995bc21a244c311e5384ea6628cb3)))
(br 158
(k 9 35 0x1452ec4893914530c30d4f48c1768dad631ac3843ad227c08f29c29c8732c29c65857c5cd6b21c8f13e29a21d1b2ec5142accb15c2a246cbb2d25544a8a3122514670cb4cc196b59a731e2d44f8a2976628244304bb0f2b58a934e4cc5a92e8e93b1372ba4ec5a93f2661322ec6689d17aa288e98a5a44dc61b1e25c13ab38cb10e8d8608cb12e258b6b0e27cb316d0619568e8b5a36958a8a821515ac9d94f2865bca293f2ba46d31098a725282f4b2859ccb0fe4aca517b30c3da366cc4f98704b08d97632c4c87b0e65056714a5bd6b26629d090bd18a4141050fe514bb18a1ac229862cc12c8711d0e41cc59cab30a5d44796932c5a4a9b0e1865382ed0962c46d2b0bb2745296f5ac9b85d93ecb820a588829764c45a81bd6b0be15ccf9b731e84a3623c4f85db0e2ce9596f0a295329a2c484857174a726e69825c539450e68e98b26e6d8b494e30cc29710e24c4b295533e28c9997316acb97534e504a695f2925b4d194331653c9f93711b48cae89d2569a95925a2724dc1b41225590914a438c6949274cd84e93e1bc53d1b2ec1dd6704e1222384e859d052449a98619617617630c914dc4dcb331459c6594613727427c3892228cb38990c52243d8ae1963144b47713e13e4a89693226e568658ae29428ccd0cd13a122659595ecae8b39a218ac68fe01b567414518a50ee2546893a1245e8c10c309128c5289f092304c519c2da4e84e9094dcd31372aa344db04395615c3287313a13f2742184e9762accb0791125648493926e698244bb0913151b0c68d6b38359b64b86286da6e262698bd2d418a1226592e5bd3309d11e0fe334db18a1225994309266c32e3d99667ca9848976176998830a534c36cb529d11)
(br 153
(k 9 27 0x4448683b27232412e55a421442ad431220974341564ba2210632855ace32c198ad2ec176b384323a2aa19ade25a0bb4446489913655aa628625a658ea29265ca79550f23d8a494f17b196869531a22b44c89b48c2945089b0bb25ca68bd0e250c5247b13228c270868ee2382ac4b9823387f09f17604f9965da1a50cb108884b9965d8891462b8294849430fe4fcab15a15c888e60224c925a19c279432ec5285932e2f45193b12a8694e0418365d84b2760de4b96623a176414a48538bb4344b83b9565644f99628d450530b3a5a10d4b45490925c2b5232720ad59cc90a210d5dc56ade18b53ca29774142b4444c929ccb09f28c3246714921a3793a246156889720c929e50c569552724e888ace5645490916a2864845499609d09f25c339215c44d8ad4b4444cd1653045e89d9720ee8e886a8a15a14a6493b2ee0aeb085ca92222a98328854745350910951455467c3255d28c328a50a2992358970c932d0d29cdb)
(br 109
(k 3 3 0x47a422429a891)
(br 168
(br 93
(k 9 27 0x2ba414d8810e42843a4629d0917223621ccb15623c66d410c92cecb864986565451452922b58d0cb55432cbda6a2de5ed3128608546d2b09ba8a414bb8b115626c479351524c569131304968ba85690e07710e2cc6889b59c514ad12e4c51b11b5bc594c111b30c6d53514f63c46c5f30e2865d43b94f11a2f4b794d24647810a3687f25a2a4cc8d4aa62456b09132cd985e92b2aa9a856b1e304b7b2e0c10bd23d6b26a19c508a91a24ac1dc60ace5346495608f48c688c11962b85683b2e44d4548b929d1d09727c5a45e81b4bd23c648750cb274cd84893e36a32c5718d48c4dcb48da89aa3632c9131a37850caaa6e274958214896d4829562ee2720912f5554dc2148717b274574aa92b6344909f2e40ee4894e14e27c438911962b48d8b931a3fa220c1a92b394f25610e56a92a28ab282414588972628d955097236608ccade10e65ad60a92ad59065a362b88d88d92ec78558659a2a986086590e54c4d8c3324515351770cb08520a4b51b5aca9843a6a2c46096f0ae5659711b12e8885698d12e5c8a289d0772ac9f1350ea414aa91e2462a4468bd19b23c5c861891aba8d8c918a2462decd84782a08c2b96734225ca1a8a2920de438c90ae2c44795332c1bca193e4b448c6494929e336ae94307654c414649564c45e92d0c930c478a192e2e4c118f24630c62955172182558b49362c45e8cd91e25c968ba2ee2cc9689b18a53c6992b17a156274648b320a2864792d5545c8cb0bd2b51108f18254c9591125aac8658bd11e5d49895915d674a9a6a9b89b8871921e4ac9492865ac3a8891364accb9531660ee8885491e304618b929d21)
(k 8 23 0x2ac852a65ac2aa2543c9614dc9185328ab39371421bc3c8950ea2444443d1dca313710c3294d04727211a0ae4e81e9223b89501ba6e4f996044aaa4fc3c9964e48489125c0f2358912f42423296125648c4e9662e41674ac489391fc3d94d12a1865999b2de4b49a8bd2ee25c2ba3626a07aa294313e5bc6092b2a62443c91b1662e45ea3a06532c2469b8ee20ca192b13a3044d8b929c53c53d3926208732c485492ee11e8d9430d125c344c30a75bc21cb91235351d0cb11e29c8313556415c9a8972d61ac9f11d4acb1))
(k 7 19 0x3065d8650f6888ac98242446a225746699625a8d96719225a25a88a6a26e5553929a13e11264a0a0c3334849392ce95825c5dad22f4598952ce4e51d13f19646d4511d2d4192414c791159cac935077474968bb13e2947f11d1922ec5293907b0ee3245da222e44189b16a304a7))))))))))))))),
(br 107
(br 105
(br 134
(k 7 27 0x1074cc9b9521f44689713627c27d250e223c4885b99649c898948514bd11a244aa97512e1c533224978404b729c4751b12f28c342948a496e24a29e999570de498949210ca1bcab94f2925057d22613e5198209f4045184998232d6b092a523d85e8a5a524385b8fe12629c21c979630a5a665655312916c225212a44b8949361fc2b6978752aa494b59012a24897609f2f4c3)
(br 94
(k 9 25 0x9f1531594cc30c4989f14d21cb185512d4cd4502291251c5b0c10932b52b0ad12454ca7a420d692a5209f15e23d292ae44c938492364bc4cc752dc4dd7507921428e958548c315a2843792b09228a578ba8492dc306a28b62ea5758f4bc4ac96895a4e54c8e93d5041e42dc9589b15e9784b90e28aaf91324e4dc3aa5216e9982b5512b64f4618a1a525f49392523a20446c654844cc9486f28e499761470318872152f26632c2a4b71260ea908a289791e928399425d89f12aa4811e6187508f2bc439330aa11e2bcb72ec4f86511d2044ad2920e55d110cb25e494308408d619411e9e8cb24c8883c92f1d42a51314548448425d2f04a0cc3b835aa65fc4bc2b86530611c33877116b7851d5d10289847a9e59c2095a11e24c4b92a0be9589383aa224ac928910821cc9992929612ca284792a24a52ca394915a3049318d44c9093e8584f897a7a1acb88650ea21c8f10a59c459763048992711b25e60cb39592961946088b4a417d2b0a121699823cbb48421c9b20e1ec578952d421c5b9590922ea5a88513e44c24ccb0af13e50c659591264b4a58b552451d7108759c24d0b12917501)
(k 9 25 0x11d254a59672b216e9784ca1628c9982648729c29c2d08ea5e574aa90b14e4cc2a8a306a3043085aa7a4084288713241ca7861282554a990b09e2545190115e4684093e1822148908117624a8592609794e4f89504dca74f45d853ace1bca785d89ea6e9789eab2574810b70fe2a52520a5044dc329251261c453c8b0fe5acc89672b2414a0a8a26e9386192f13e3984dca722412aaf94f1491029788725a1dc5085389f25a21c5693225e0a74bc9530c4f421d2f2ec32655c5d9028884aaa613e2ba161822044f9651464bc4385b8871464bc2484594e5084a96a2de21d0b0a12a44bcbb0ad286a785a95e94826c5b95726628ca946d2b12b13d4b45195110726e1529799615a4bd572924441165d8ea1222a52512741421624cad26e1dc3a94910723c951250754a5330bb2bc16e8893d0bb1a43b90b0a75144447b15e5a90b25a4dc838a314e524be87b10e2bd4512608b152204978aa5b87d0bb1d42b495055444329051224482b52f09292f2dca946c2ec9695712e49ca4893a16618af9371112ec126afa162a697865065a164f8aa8b524e998be8a7ae62ba8890b25e4b452cb50812ec27d274a44a51b30521)))
(br 96
(br 133
(k 8 29 0x969125e89095247847a5e25e9285692f0fc4bd1112115c12e4bc7329c4bccb0c62220c22744491e6189312f04b91e2742689352c5f1431b637825c930e632c6184b96a29c7f14f09736c3fa5212129c4e8d52c268cc18908951aa8e94f252af8a78bd25e4f84f894a9ec38539451aa5bcb08db29ebd813e92943242a58c322218c39ac612d28e4f49725e899230494732ee52ca7a5e18c3797f2be22cbd89d14f12925d2116152436d47125604275570a935412ea796f2be55d530a91251026d9452523f8b089f44d3309717a0c92f49f11e18c2795920a44d3709e92126c4a8d528a17c3194725253c604a74ac214409212e6152ab83f0f6534494a48951b6658548a4ac2538b296130c4ac3496a15a2a4b2a524dc6a89793309e30cb78a48921b4a78911572a45749f16a4844bd292561026d97a93852cb792525249c95a5e17b515210bd145174ad2a61523f82b92123c09e2e9162744851308b414bb)
(br 98
(k 9 30 0x2ae41c25694857822d2154d1b2be2429391311b2569b88ea660ae1f96e1261ec4590517c2546f0a33542d4379320fe2bc888d55ac12b296519272dc4ca5e15ead89384f12f28c5a8bb0ca29d470a315e9f8a991a12928c4cc95054d3d4444fc9994511294899ac6958cb0a089eaa69f9635744fd2d28e2a64b8851334740af4a52b23a32c9b92d52c32c9692949c0ae9b8889aa274ada0a222a4850c4c95910a5bc4e9932662d43295314e9f89993620d2f0a31968986583a8891462551108912c4bd5d16f4742bc51a7a26637850d2925e444b707324c4283793a25aa29054849f0aea422565ba460af41c41c1ac2696e5248da964b4ab92509324412a8e8ae2644688d8c62ca3d86f0998632dd2f2d616e2bd230ae92625e5b8914842a6579472465f55b0a715eba8968a583ba4e5b97d0b748c1cc3193232c2544c94b28e22c5b94f24c25c9102eace19c2f9813060ac2685b12e1842794b11618c97947234a3091a5e28ca59762462dc4a92513e89a1a0948fe434472fe1445a97723a24649c3b9472662654f09919c24c5f07b4bc24e2b9130e622c8310d18c428690931d4b784a89d0f64ac368b528d2929262435849a8e44c1dd2f1891cc3496f12f226564a0859256474868910ea969050b54444293e21a4686f1472de5044b43793a2ae1fd330a352c9e8418b614720a938830c644cac84920e4948e91613a949112dc25e5b87b0de2344993609f16a9485d0911ec3789b11a264b7885226274970752ca3284e88913332c369490774bc3289924a48c4888d2de2ae5a85b90a13a96a8a12d27c489450ee594a395d30215c4d87d2962244297304526425eb293a266a48830b755c4cd0d0f62346589354cdb)
(br 93
(k 9 28 0x1234cc8d82511e4acad87f0b728c9493f12511e4984bd3315b48c9489ba8a504ba865484524c305b94518324ca90ea9e821422a4219492895a8e3549f88d22c186909290814451307712d2dc0774b4b711a30c4883b8548d628a408c32ca25c539255241dc224b728c044a8ea48ee27a5e1022dd210c352c13a5192d2ea67cb298f0de5bca588f24c28d130a7a82458494930aa9481bd2f2a66583288d2bd0d08f0852d229c5ba5e17c2dc3f0c315c398a285714529d3d15248c29d5b09b4cc2a4af14525c1ac4b14926c9490d4bc2e8a915e4ac3993711e0ea918b4abe53c5b8832c649c1062e8974cc458de04f1251bc2fa5e2bc2a897a961d4910c19691aa28ea296505d4a493a5e24699826ca2a5e61c278ad24e5bc3e88d0ea1542f8a712e3588b12f1361549285b06b1f44183f0be2144596e0d526c3a85f09e488c624c23c4983aa46514c68b713f4f429c9e84530c94a420be2dd132f44844dd23136604938d511a30c5796516e51d05)
(br 148
(k 9 31 0x146a192f2825b4a2893a0e4cc204a292f2c25496f36c514ad04492f28c4b986102918518ba18c3787b1211215152d028c951075143985b29612a9093e09d30cb9a5e15c2e82da3a8998a3224cb1366d9472462353f15512a868548d24ac28c9189f25e534d792d2de23c3287b26688820497a8a4dcb19850ae49c3d84593e30c898952465e89984597a4341a83baaa5b844c97a661692f5270ea1dc5187f27e1f44a84fa2214652d2b3549282a64fdad2426d9472d43243a9431452f4378b5065a5e1fd2126607b0e437a5a25ea385d11609530ca305e92122cb70a327225cae8b2a5e888938bca7e4948696125a918a394b0b74cd2b29c0ca0c252ca2a665aca189789223c4344cd6f12e53c9395d11e6d8a286f1cc27c8d0a1a5e3d84f8b71b65182dd4b24e36c3089711a43439aaa44813e358379b6104349391946488f16e54849d3320e4dcaa85d11a28cb98b70ea3f82dc9511a5149587b48c1bc3d97d2d63245e92307623cca93f0ca5692516a5789f8c28d507312b30d6509f2a4a30a94f430a3989f2ba19d2129e5bc1074fc9b9332c2b38fe13e4b89590709553c51d8f55451d7d13329a48430ca3a5627e91a8a2662ca51a4a1072429993724a23cb70ae9214fc9e92b2aa8889fa5a28a1b46a97a051a7e4e54716e4843789713e45839828c9513e9585d12e29c4fd2107f2dc4cc4597a27e918ea0bd4cd1309985553c4f4c29610fa2a492a7e1ec1414fca394528d2b2de12a4d89fa224b45e91336c16f254255211b627c731934340aea99330d2084aa8530f628c4f9160aea78b704a49436c4a91e1122b44697325a0eaa99652be53ca2a96579260a312a48c890aa49c9f8449861863f9470954442bc658bd1d42f4d516a4951b)
(k 9 30 0x4849785aa9213d09e20c9588b13d254868cb0c34841bc8549c51ca30a306194627ca19632a695a2210227e484479632965e84b21a1bc318a386f0f69386b13d28c4c8a91164b94e1611861352712a6d84dc3f89f28c9f92522236ca789720e498aa98125a54d1303daa65788888324e1a43788517a1ac24c8148c4ad1b036d2123aab92d14927c47457cb794925a86a8e49424d231571650b7554acabe4946d949272958a9a0e1aa499525942596f0ae36c2149f27a50ca6a7e22616e9686d9965957f0930d54744493f2964e54f07f13e32d27051a4e978107504934fc4088911618cb797f03ba82224db23a4bc7309696e51c3987725e48c498de1aa0e695a222268d86a845a3a5e835854c932b25486d946146888850ca1c424c7d0db5fc36c6f0cb4bc4a92e19625c24ca48cb14629e4bd212a45e90613e2742494d29e15c2194703312a3f867112444978b712f28c4589726c44412e8891d54c3184ac9351c59c90a4613e48cbd09193a3792f2b417c3f89f2d41162182dca30ca2742d8cb12e1ccbf8be1bc9383f8c60e651c9f14113e9f83786307f4fd23027c3189926c9f9230ea0dcab85f1cc5b8cb11128c4ba5e5384ac9195528627c27e39a2231a2a6ba93d174484a310d59448d6124c2282aa49aa648c7516a2a627d451231bc5cc2b9b62dc248652364bcaf4cc2464948891b1b6958972b627c428af24232d05)))))
(br 93
(br 94
(br 151
(br 87
(k 6 16 0x112299230662442b5431244182d0ab0ec3281d94e10a2b85588090a2b42d91e23410a5b84f06a29c349250852444688f2a40ea5b8f20791bc4689b11e16c73)
(br 91
(k 8 18 0x1e4438770d648459421aa28c63140c26a892448514632142425484518a09848ca131e6dc9591b10a118a986624293848c8db3e16cb79270ee47843a9608f2d43395d0c21bc428871124845385b20c3b87930608f67ca10de18c1e4835ec5ed7315a18420c5b39e4ac338a623689831818ca90ea1e4890a620c569bd0772148986b0b64853304f0851241982490e4a4868ad15d08550c998a7252408751420d250c2794b2a663c3a96a0c61846f11e20c9b)
(br 106
(k 9 29 0x50c09e448318d21f4858731025381741bc8904f1a44286b124a982f2965948593617b16ca917b1862793642ca592727e214398a90ea57c19953256488122cc82b0825142e8672ca2149b152224168610a61cc7706f14e41825c4925648c3b89117c898790ad1361cc3384f1520c31245487309ebf9650c30e650cb285390a19c4d84a44c418378ad1522d94b21c0d609242827922594549360ce2888306b2b448c5b21649c1bc3192729c3f04b8488491124dc3392b2ca4d98614c398378a70ee16d2324e0e6a58279060de549130dc0de4d88522649c8e8830aa16c1dca914e47821ca708726c208c689e1443583728a44c3c8ae07510e0ee4092e122548408fa2a653827a160baa784da562862b8792d425a2c2a487919616c4890b48cb284dae614918cb512e0dea391115a54d330851734cc4784924a2d418c1cc4f04f1bc5ec3b08f106a992b2440e41f4448851749706f594224419330de1dc92a261114cca291a1860d619434b7a2343e88522620c5a96521cab)
(k 9 28 0xa4a4625a5d49b94d0baa992919d5644f45aa7e11edb894ace2ba858bda1a06f5ed131454ac2d455a4e10a1742d4a5b3a27e2a647a8e0ba9689e88119c30c6f19144c434a49531424b52302d82c90a12465142ac8ad49426e51c2d4baaa65648696523c3182d88e8922d48517b42c10a3b8831bc475671454ad6916516a2a45145a897152246568b9b122d2d990e28a1b8a112353448d3746c2b4b98b532a49494849d236745451b18a42d2108715302a5bc86aea15cb291311d28e44c9e9272ba59c9593f21a46cc312116a20830cb56345ec90b161861521bc50a3616d4903591e2983a97927a434948ba0c323d8512142c2149e9a911a2245095610e16a214c30b528454d9b08760c2b90b0852ac214618c60de909655a45a4c563c5ec4791b2da474c288ead22342298d0f21543a8a10a10f25a84294e242628928b54fc4845aa5a24256853cb54a49ea2231e2d5510ba42c2a9472da20c54cb6a921c94112153424a4789a5d423c750832240eaa395b4b423d0d12b2164b54510d2fe0aaa2b1a1362d5010a890a284c6891a9a2d4a2a3624a42d3d08510e10a4d87d0be20c548750851746118a488858278de20c488ad29654c31244c4189113c8d90e12121ca29494fc2447711325ccb0484a695346c508cb48c628572ca08a2b54712d2ca524908a11964f5250a9a462422b4ab25232cb89494441bc5b0cb42d33))))
(k 9 29 0x54ca28ad2ce5244384f5532de1444290d12248c544c7a460cebb92946c2dccb12e2a6b790b0ab2c68882ad1b31521126a7890a5a28e4852b0a09292924f42ba425f44851131e60cb599325a61c4992b2bc10ea7af616e30ca1a9612323d250be27a504a294b1232ce8595314b50cb78af57c28a8d8d605fd2d282a3a4650d5913d44c0f210a29a8e92346c3c8932dca18814844f55911a51c658d528a5954f14d5fc514d1a5217ca589092b57ca091306f1ac85a662465640e649aa607950c2ac1e4b524250cb1aa648c3991b23c1cc1d986126b786303312353c8712331e138c78af2464444f52126618c6a8be0a9a424757b0af4ccac94957c0c3444a68af0a6bd84f282354a5804c8f2dc438cb24646c318d6088af6908632d651c8d95d29a2be8e8bda46434ac8de2be2d4908ab28625cc397f2364ccb784789e89863c398de13c898872d642c918a293324250d5f1432442bd5312332c5a86359c4f423442a4a244a296b31e53c53d1b12552c5a8d510e2852b4dc32c8d8b72822b4558af2b24a432c92a4219611e6a9210be474bf89715e46c928d624253c6312116e32cac9431aa48d490a5a52484928af43448c9096524a116858b559c5ac578ab4ad2705b14d44454d130854cca386a8f249c1564dc509655051b28a252b3824cc30874446717929a9089494522216ca3933242568949651869e861929061a2224c99aa651cb29672962226a865236514b5a4a2264444f53332c2342d51315f484a09591453146a8bda0224299a461252ac99941085444485232bd3f))
(br 134
(br 98
(k 7 25 0x26625a618ab12d154238b2a7e1fc8912e1e42e94625e24896a4222cb789b1dc2462ac4d87f2141c8459233121e4388d546c5389d0961bc61085116354bf8c314e5244d0b60ab12e3b94b2bc4845188714e274910919463542991d0de25c5393732c354930790de24c3f88b234156244b191b2a23b92714e28ca587f1265fc48d3f2524dd25)
(k 9 39 0x1330cb15c4293314613c229524b43e8511023b89711e5a5652e208a578592ea1242a82d32a25a2e8b2ab214631896a42242c781854509e2a4ac8af0ba1bc5186314e658548811952f18608752c678b9a8e16c9193326e4842149b0ba32c2aa3a25a3a8438851966a815e4cd2f5948998f1461243a9553023548d0cb13f354909261523545784cc51aca164ac84f2e2654908490ba18cba85191a2c292a5e11a538b09652b649c5394b242544aa9254754902263b90135a4852f2143a9551c41aa195610921c44087d11a26e9289295e11a97969047a5e3a9214a44fc8e94f1aa44c9391628a0ee5a41dcb2a8a63cada5e5ac9b947332524aa8a70ca24c9488b53410a106558870c2b28af12625e658258558b710e624b08af242474a905a25c2284399624c46c651dc28e52cac857126114308d52148b0d54dc2a84912f1741dd4d0958a3a66b28af1264680424e8970be164479490fe28c3188b0a24291d0921744994d08a154468d50c23e8658999aaaa822c7110e30c4986f26e48cb5985071624288eaa082d9130851fc9782d8ee15628e5aca885baca60c919aa16c4fc930fa234a30650852dd4512d48423caf05b90a28c1dd670924e8b09161162bc918419131bc3288f14621c22625e5590a48457842a460de3544d0d51544757512f23a504958ba1aa328872a46188d46c0b70de3b85b11e2285514e13ca58c30a2194438a35341aa554a6a92114810ea4485d52d07711a0cca59412424b4484812aa49465a9210e4e8548d524c458af0a315c5245795512611e6a88b0e2534ab0ea30c91))
(br 84
(k 9 27 0x12f24a94848a4e1e4b394b22615658c9ba822b48d88d8d531e44d2312f2661fca59230f257829d732ca63c478911aa408919332264f4979962662b29192f07f63c4cc9292959432c9125a25e2acaf08f2d4cf12521c0ab4e4b0abe594a297525a32ca18ac91e42c54d25085a4a9e93308ea6e678b391d46c24d6f05b8612aa5196520233c8593327a11ea191b2dea089295e16e33c85a962b246c9294b27a24d3f2a2c289d24ea89473545457532621c2d56f3164dcb694b2ca46ca981dcd50b718f21d6119e2ac4683d08715644a3a30a48c8ea8a1aa49d0b0caac2564b28a703d42c93a4a11b5149288d1462c2ba96d1411dcb788daca56c93a6624633a46c939251964b43090128c584928d505e11e4196f16c2e6518a6274a98a0a66d488594513a04f594b54f41bc4284e98f11e4394126d2f1531b748c46cad8a2aa25951d2c616e9388b27e5044754b0c290a52d2d1655d4215590a30a34bd5d12f42c5153d2dea7a9208115629e4fc852ce10a43a3649c9292d123125514c797314532c1bcaf4bc2f2544851964a49e94619e21c21d4327a49c99892aea29e8595a0579121dc8987d2e653cbe91d544999251454b49e9292dc57ca995b2164f467929554544b98650ee1349e8ad2525a810a8e923216a1926908a792319e24a594a18b74bc54d3d08516a1fc4687328452d3312524631e9794625e9c8a4842acaa084bd6542c4949e85ba8a948559434b428c43840a5e568b38b715a5549490b2462849d0ad2363284dc9f90b0fe26c5d15a274b28568ca53c9092605648716ea488b2524b4498c60824756715f13f17c3592f28c5444892d2d425eb394e16ada83c8a30a324d3312d146569aa27e48c53d4305346c9392f2bd2b)
(k 9 38 0xb719e1c521496844d3f14f4ac9498d2da2869691b26605b9021d4b511e0b43ca7a27aae85aa5e3324b4aab2a88853c2ca7a2149492f25aa6888aea10a5343ca8a1942050500aea88712ba564a69491064cc810ab4f485a2259c9691b495210a9a225bc9f94951c564569052966a827e4294d24a9088f14f0fe4885525a51c93027936b2821424d1122c890518674848119e1bcb897d2be4ccbb9652a6584a090b28e13c0de8d9aaa491327a4a4b59390e224c5692d12d1512665546192d27a5046a961272a496528e44cb711e4e89083b88b05ba424ea929386793303a882aa25693325616438949112665112ba4f48e9294dc4290516e5549693d2264a4999270e24fc9186908742ca093a12c2744594e25e33c971275f44bcb79432b64cc9493d23a5051b08118cac91108b174ba840a4a23c3e86506113a28c930de24a2149132c53c3787f19e4683f86a8de49c428a7111156495211474fc2f8cb3142dc0ba8e90515a5049387919623c348cf484af13d1434143394929624ca1))))
(br 87
(br 103
(k 9 22 0x1252e6414af97b2aec98db0994bc4754912b60c4fc498b73064949ba1a2569086da2221a3b89f93d2964848b056a7a8d8d297a7e55446949121125564a7a1a24ab581a4cb4a4324838862523d8b712613f4353711b192458a789e89321aab96b2725043595525220eb7a561214fc9f0908e64a4a0894a7e292978b752c27a8d89593e828a295b0cca7e9295529222c2a54b1264e44bd1d29e2dc8294136d530790c915249449a4227cac860d5516a594a2973296495071294fc4a4928548b54852f12f2aaa485cc42a5e24a8d89798a25d0d08db062529795f44416a4a57327e2143990d24a21aab8930cb25c25c9913912e889b6998a283c8ca60436c1f90a1335253905587e4d86dab6099136b98b524a4447312510d4fd5d13728235854886a5e2d50115a1362aca890146c4fd2908d89b2ac9487116e2a6ae8650d229c3a856c85604164c90a92445a8ad48455c5f4a69390ea208310b22342a45d24c4bc1acdb35616c3c893107434c1a5611a82a460854344849d20a48c9c9250c54445a88d12228483)
(br 98
(br 94
(k 7 19 0x16e2549e86b0e64fc5389724a2661343993f23620c4b8a74bc2dc7513724a4f8b29330212149e91d12a5ad0704ba5e4847b01b842a7e524b59561d45bd2926e13e39a2211227e42a4612a2148d07b1e412a8887914123a48c9493d0ce8392620e46c5ad2311644491)
(k 9 25 0x13725e50d4b1375bc27c650b72745ccb791133e63cc18a325e275071332ac47482aae2de3b84442b93724c37957139266444ab9052ba5592a11d2ad2712f15653cd597d11a324a896f28654c0d87f26614d1b04995627c36925157444949430950795648287b5bc978535ac4bc0e62145fd3727c45a22274a28978574959071c49f2a652c284cb0f2948518665041229797349c0d624c3f9072a60e21ac1c495142398651364f87920a19cb985d19614d6b2369f89b836a52065474854748b26e25c5d24e4fc2dd4108a4149295613f2ad2f0459565a82e8b71ec12a518f2129236214571d415c9d13325649c929070da266978790ea25c2987b0e6378910950a32141b4974a49b87b1462dcae85720a52c42927082a5e559122442155f1052742747324a4f85448526622c3286d0575532149e86d26663cc1a0e12a9484f93a4144892524c27c2c95d08a1acad82911d1943b93d0da4143a87926e274948413252115d2524748d88d28a2a29f905202918518418648b712d27ca30b70b74a4abaa64cc918a72929785185b86f192224539494bc5906b0b72663244189fa46979512924e84a52f24a5244686f2461fc498d2112308949451262251d0a30c916e99897a4624c3709f1465258115307726c4185719646c9286110a4742c93f14e25c398931e44cc2352307224c9109f1330a890a1463896e302ba91208a4e86124a2446488e926908449452924b49393f24a32c4cc85192244ac8ab946458af8a30a325e4dca58752dc648910730cb1c49788d09128caf93727c22c5d13348c2144888d1854112f12f2461e4b72a24a42dccb0b715324c379232a28389788527c1e5752550d))
(br 90
(k 5 19 0x2548093d0951dc4d91b15a4e8a10ba1652909d1d436c9911e214418bd14e47445911)
(br 130
(k 5 26 0x2c25f49d63cd78652ce5bc3993f2b22b4b991b11e9385f4a357c9b9492a64448e92511624c4192f)
(br 101
(k 8 28 0x5b8b74349d27e16e9396b0f615237a5e28a9187f2ea5542dd4b2b221a51823c4b86b1425d4be90a0ca548429232aea28abaca50c25e35a4e4f4db0a91491ad1d0ba1b616e15d48cdb2b28093709f4f4ba91b1924747522209f12e08a3d8ab16e4e9110e20b28a31d45493a8684e9421642e8834a40ea6d9160a914529a12e429b64e9711295744889494216449c6d14946c3791d11627e52c9996f11646c4bd4515d4a493a0228a2e9110ea448286428b7236574c487b27a4e836d295143688b2ea2452104844ea524f84f9922dcad24a08927a1452742444288919533222474948918f66d8732422b43248b29c2a40ee3487f0db0ee1c494873106284ab038a524f8868ea24eb593a444378a706f26495)
(br 100
(k 7 22 0x26e1b65755324c8da4a43424d2911d1b65489790d1bc494b71332ac3b89993e5043690108a2744048e90d29a5744bcdb08d4944e43f92b1b614e998a308a9485588f445650cea4a918695331374a436d2313a1dc5589f08a4055512308f46c9c93f2561b69486d94e4845688b06527c234bd0db24c36d2526e0db24294b3aa28569072724449392b0de1ec5b8ab11e2226d86da5e26649c9d23657485)
(k 9 34 0x9192736d330a628c4e55d03f9b63a9370a346c5052115a23c4352916f4aca59430762ca3693a4f42c84cd0d27a474889272521d49f09f24c27a6d82754353cba8998a99334a50728a23c485372d65248684eaae15a8d844ab23125cca295d11e24c8d8850b21463c82752941ca493906915a9e95126ea69010a58610ea4dca895710a146868939b65ac9d11e4e4a495d2564f52f2221268e81844bc6b26e0d62796d2a646c569452ba4e9392569192a20c4844991605bb025057513e534a187312e9991b25e236b590a2d63d93f0855942689791e2669e86d8248478da9793d0b6254309210ba4447508508546c4f9531942548d0b71e42461ed1129c24d4512341c126998b725e1ec2696b2362463688f2b402e923674c897927a20c4a9121b63c92d5149996513e0f65685692611e1946d0612dc2b58912f234614690ea584889014a4bd1330f652c4988f0ba1e4908ad28a4449e8478ea48828c0794bc3094b15a41c6b236095330e24e9370b20ea3688f2864f42152b13624c458952642140a31dc3f92a22404c8515a46c9d11e25229899aa627c419420978db254869210791061a96e2b45146509d2644cc4e84513e3f84a9070ca8e82c21dd232564748387911e5b95d23656c2752f214156b086d17a035849a0e4bc9f91b2b2998912ac852b60ab2dc32a5210a4f88d27a2b48908529ca902b5572f641c5b86d10a4844881e42b51d2ca524a290d1565344189724c9193f2e249c48d0725e5fc3ba6646cbd14628525)))))))
(br 84
(br 100
(k 9 29 0x1331421b69492326e57c378b721627ea995d25e2b4399964842dc6d9472464a45192a26c28d2b29c23c398c214eaa83f8ee19649c8512b0952ca9f89194e44c8588513f1b613e8e9472e242c9192105354c54c83883a5636c4c84a9462dc7f4cc930458db4cc938a32ac8d819490a4a22c569812e614c5b93d20e42c8e96525e2e60aa4589b0cb0e65cca08ad26e1e48525e4e454d07107196558b74cc8984fd251215151b0ad09b25e48c8515629d2b13f08b32c979131420d4438ee226594a091d1b64e49588f16e41c9333c242514475254cc9391b1334bc33a4dca099625eb2a521264a82dc51aae1749392f236a3a1a14e51c1dc65a665ac17d570cb1bca7849d2523c49c65a5e1265b9072365e850833d1b0991fd3f12b52c4184291642c899272420ab4845153f12a2369e8b710622c538a1a164e48992755c41c4c9b613355d0d08508d8ca114a194f2a25756505a6b49b97d27211b4bd3d13336c4347f0aa226ca89faaa48c555270db21a4a90b09510a909964e85050d1332f4a28932861466d8a2854d3323657c4ca3a5744fd2714b43449d1304fa66859964a501)
(br 101
(k 9 27 0x25c25c92a4250c318952164bc4a4db141435332fa5241334bc2292e928a789119c4f50b07712f25c3e84ba522544e94f4841b6ab95f29e10297a3a102509560974844e92f1212044a8631325381cc9f9292ac4fc6710b18c5394f49c2ad23099a7e4a4408451421bc8e92714e3f88981991333d4b06f1334bc499062f64789f89fa5e47433d0d2960fe908331b61e46a93e14e2164f8b614f2ac4f98f1b6114b59650c64bc27e558d54a44c9462fa25c9f87f06350441855a5228c4a52346c2421bc9f09e4584f5412be20c4985b2b248c5d41fd0d0b64f4b29591b6504899270a08d2264499451aa5949d1560fe484ac8811564f49291310624ca795360c19d7713e9988d87f12654c4f9254a42ee43483a661b649c8d8d54a449ca722c9796e14627e898790aa4f4a285b98f2d61546da5e1469189793355c10a89aaa28a9490b2968085588f09292e2e82594e1bc12ea29254a41cc6308552c57cb70a722c0ca4493e12f15649d291aa9f8a79070da244a888527a49449521097474ab86f22663c8588f24c116429334043552308990a514a593d46cbd)
(k 9 31 0x3b95611e22d1b092a5e9f83ba5a0e446d0108b134948ad12a28433c3548729c4183f93649c51845b2648c9d2ee2d4a989f1235140892526e1ac4091d1061266a82744089f4cc4494308522c6a93712653926484b885b0ce5f4af8a125a5dcc184f25627cb29271b65654f06f20e1acac9532465584589d4f441c6a93715649c36d2d4a44849e91e2661169692b2d625617c9b95720e23c1fd2124c204db0db2844754952c1292ac6d90d102355332c64dc918870d644ccf0a1a9224c6d93910e44c94a0214910a458909134cc4f4a193a24e418a114948c94a360632ac899432a64ac2ac4f2524b45389f11e224a58809069789682049992925a9794103f90a6a94e0fe49849a7a12655c9e94910a13d4f0999264f84bc892ae5591b11b2ae49ca883f2aa24c3f88d8279272ae50c998b514e979555244f95d252808948a736ca32dc524458d514e26c518a124236c9714b10e1bc9b92915a25c25c9f29e4fca092307949c36c4ba5e1264d8498c215a448ab0730f252c44c9309990d2ba1cc2d8b50de2acb58c7a5e1dd2908942c1cd2724a4b8ad08586f21a48c499124d82e92710e539aa25e1124f89094b25e47845a7e25e4286a8ab10a19c4f89327e27e45a6635811e53a4e4fc25d3729e2be4dc4d86f08e2aca793f55c24c612660db29d2f12f224a0a7a0b9a8a24c938db242949752ae4749194b16a215070bc94510263c1aa5221c9b92311e4bc9095716a4942d8850a19165396e28a4bcb085d2428d89789b04288f2ac3788b2ba3589f12e55c26ca71b613430893404bd)))
(br 128
(k 6 22 0x16123653c4d842c8125c4f88d9222369488b2e212e6a93309f4fcbd0f21c44c863c858870e24dc4ea5e9687f1464e4a2955)
(br 109
(k 9 27 0xab84f92120e13a9392512f204a30d627249c7f15654c49c8b0a14746043184d0eea496e1cc284970a125e244329132ae9f8938c314e9184cd2f25a4c85088383d92710e518508b70a31c52d1072544bd214a42dd53093a5a8e838aae2ac54d4912224e0e6918871161fca396f12f44c269320b648c6507f0b74bc4bc4b9334b44bc50a521c41e4508c30aa1c4a312951cb889c92a4849d31421c458ab12f092a5e5588b0fe51c3292d0730692ad1d12f132b798a428369492ae2429293d23a558510fe114618750ae1294cc6930629c28ca10f6244c50851944cc44c918a72a24946192912a4f4a6a7e252a787b54c4082acc52dd1109f0ab0c610c44c7325c508a710621c156ab93f14229ca99162dc4cd4715352c265450972742845b92d29654d290398e22643588310e2444e88b1fc2dd2b07f48c25c7b20e6784f91125253ca389b18628a314899232644e92742c0a74bc2b95f2149384d0e64f4948b720e53cbd)
(k 9 33 0x25e1d49284d0d22843b85b0ca26c4594b2da222898952aa51428c4a93d4a45392731414688895296524a392720e4f4a69451323f8ad11e12c6a89782524f94629250d4b2ae0a110a4956f46c4a4559474fc2d657c489494445b9332e653c13e99a8e514ab953296ac827d3f4bcc508d98a1424fa4e25e2fa560694a41c89724e554a688b1274b4b8822d29094a5a4f8991b4be9132ae4e829c8e92f10a1cc61a564083c89789687d1aa2b49710e16c9587914222c21d6b0ad0e63f86711e9f91d0a112e44ca492f52c3d95723620ccf0aa94728c28d4548c274274772221fc49c951361ec33d290da12933ca4916252215452e609711654ccf24e52d3d09b19e544a28770e24a51d10e10641ca587b11e25e539431462749f02b53333c91a5a14d27a4088328a1dc5b9430d6564af8752964bc9491d1365cc5192725a27cc311112927cad87724e26c9192f071254a88651222528391b1235141d57527a2221a81d5114941e45d08b5244e98a9084bc4953329a50cb992927a2969689b1869089d1571fc25c7b26e51c4bc950cf2b44ac56a4e2224c8d542c1165246152f2ce859212460c69992b0be12e5649f29e12e26e12ea989542ca1a7a1474bc4a87910e22d3f13f28e53c938670f64ac90a5212f25c438c325653c4d89f27e266508ab9224a51114709b4ccb720e46cbd))))))))
(br 103
(br 105
(br 131
(k 8 27 0x958668995f449842890a5e0654ad1d27223aa494106755471849a1a284a90652944ac832bc3188122251c6d88b11123c484668752960ce6d94909b8a91c6538a991e14e90a3a1294ad111492566a86a91f2364dc5489ca3a3e85482f9b6978498f61c423a47932094a3e908710ea12c3f88310a2848895a2965796a25638d2b32661caa88f2de53c9782c94a4cc45a523544993719a2525488893246c9087195e0af0ea20cc08931165546aa56494514a529a524a793324246cb88cd43452451c549b61528d9372ea4bc4bc54a1a292264cd22214257854a428e8a58cd10a4bc8895a11e2a44093929a494e794b2c6214c59450b9a52cf93313946c2b8d50ee8f96e12b4748692f28e2944088b1b628a9091126c2b45a885236474a093928e2bc4c92b11d334c3)
(br 143
(k 9 29 0x224a90b3414499671862bc5b84929a1c4889390bb2142dc970579110948d92228e0ee2793215250852c790de184330b30b71e4a50a92b40ab86ea98b715e5988d0ce23a4c846ace2769c88da222244299a28a4948b04f4a42e86a9472965fc9d96333e2bc618b71390f2214a38c326658c19c9f29c378930ee1764a49c93d4444448294562c4bc5d2fa14b2cc49aae2224e48b0d509f4bd531051262bc509512224e49494b1864bd1b088a3666a5614924a46c828958adaee2bc56a5e15eb39525a4618d644c11e5a8b712612616e8884f204618970da2bc4dc9f0bb1dc554cd08f46c2bc8911a14125e5d89f256204a90a909f2cc468971ec5f41353b25e1d49692914a1665b8bc9672a6409a90b511ace8be8932a261d3d2d217128a97aae12651446ada28a55d5505496ea08928b512226e40a221662dd0506520a2cc999410aa1225a96927a27a3a85994a4951b0bb081294498a716a0e24883b93e13e57897534ad4840f65482cc674944a4448a12ea4ccbd95314f67c52d252dc3262dd252665ec668815f42a4152a2a4ac389289e11e2dd39097a9e16e1baae166398928b52961d4668a914a27c46893122414ab873132578508a7444db)
(br 151
(k 9 32 0x8f2a42496721c3d85a8fa1b46a8615249e8710a510a13e5a9214ac294892ae112484b704796a4885a9650ea59c2dca51aa55c8e88527a4e4a39114b41cc47a7612d2ec929612de4749c83f1221ec6a8850d251c830a925c16aa48204d516e958908e625c4489b29c16e548bd8b723ccd08894a2a48d8b72bc2a48d08f14e2565a9321022224a49984196a46c5b8810ea90888a0a24a414cd22610252896976222429470a75ccad11101cd7123a4e4a395a23c8288d12221c9f1aa25c669861520e25a85d2a607a5b97514a59c4ac578bb0ba1ec5ba4a102618990572b4a112b0f625623a3f9332de25a4d95a25aa991b2e65944dcd510604d3349c96528a46cb58b51063555711151c16a4f52b1221ec9690e2365488d0a5a220b49d9512824cc9694d23a5d42492530a2a419c9b95a5141d94214a5383a8d519a484284a992d0c248454975294b704d19a474a39110ab9373353b20a44c8f02b873236389451521ec4ac5688320a54c9f11126c468a72bc1228880e466a4a46c8884396a4782996e23a908bb0349028282ba561422085a93b2b220c3f8b70fa27c3a8a53542368889e22257a92102296888b29111a42589b0620fc2d8a127610e578732de10216e8d9111e48993259840814a5096e1fc9097655c3891b0d21cc5393b24a5c4668508da0c24d86a96625c3548f0a10972146a8cd4742149586d1d41d47b08716623c3487b2764f84b8a12764684acb715227c5295e13e1b4c3434050a52418672ae4845391d2921f49284a4412144ac892dc2dca903687f082224999490924ac9085b14e5b8851d4328899221524689f04fa264c814e4293e1ec1529496e244b512b2522d511092a8e474888a116a16e9599a2de4d819cb31cc25c4486716629c4d8a911a1d44c87313e244af0cda565ccb494f2821cc3087525219c3d9212f256c9994d29226c4b85b885474b882ae4296e5292d434db)
(br 109
(k 6 21 0x1394a5290ca5dcbd94151c8296f29216e8e953149272998810ae1cc4ed0d11d28eab8868652bc9089d9472723345790528215c214654ac8890b)
(br 137
(k 6 27 0x5698544461ca52ea5c4c08cd11a9b90b28226e9d95d20a5ccb296f10a5845091b1373544c88d9524949c947)
(k 9 31 0x25221c4acac89116521cba92d3549e95721a3345152112123aa684f5392642dd050514b74ac509292962d4a9875132244a693d05b8d52a4ba95720a8e89b07713952c529052cc20a95929204474958b548454c9712b4042a4958b32ec4cd0d46c27a8d852c8da56439292e6236a4892a5a136998a50991c64945288533438c4795512e4a45392d2662149ca82236408a4859a565d8928cd27a5c447a2204b8f23664386752c38d3d29253ca693911e4589988e93354c9292d5d423666b0627a4f88888897b19c5d9752a65aca093929a4f4b79631365256704a4a29aa9592525a4f44c95728223d5912908d33438c9494530655c6a9752968ea760d523a1aa948a7a362365d836a221c44da5623c5d0548b51028d92d17b2366a911054a36bb94d2c6358538bb29e6a84d07616c9e91258c4d87f12212426c6510220c4b85b9161a4a68710b723c4f9110bb2942946a96682a8e0ce6184140a941452a42514408aba5651d4f09e8d8851424b44853b0e615294859a722aeb386b1aa5742cc8295d34256ca69631869289f2225680fd110a61665b86a952102ab852a9a51414a5b8a94f42729e93223a4798317b1aaae8a3aea13d4454909ea3a574525452ea5051b05ba3a1529488f1864445d0ab90e444a38a516a5749493b266928c795a16e2b4aa94d0b72ccb58892b24944945ba76256a08a52d22141a511111204cd18111256cb19512ba54c5281da723542252d2ea504ac96712b4a4b494d129204888d612921c284cd0a94750d1592c623caf8cd2fe4cca88bb15e54c8e82d49295b2a4598a2a3643440aae17955c5aaaa2765294925209eaf213e5f5550824aca48b70e25a89b09f2944b85299a16626c6693d15a9284091288a429b8a582945a87f3544785d2ea2ce5da6e5049993d095a6ea486b20a3344b88295a142444568cd5344dd1d1864850b))))))
(br 102
(br 141
(k 9 28 0x2ae0a69989b16e204ae8298528ee17c9f84b15e4989989b16e2b8430b718c18a498a12e2438b7867282b18e34ac8b12b41c478ad12e4dc9192f14926604d4ac9fa4a6244ad6113a24a51d650ad154808959925d45944cd4927e4753908ea722b4b512b5b45242986315a154ba8732264cc9fa7a15a4fc5ba8224a1ec838ad5742d4a52a42948e95d18a14a5b85288d11e3a90516514a48cb897520a2ec8ea2211a9c88284445b27e5291d137544445390a55242a82d8ea14f4ac8094913d47c6491d0a52b4279372dc444c55ec2ae9191d49415a23423c5b4149e8569115d416d490aa15a55d2509e20a1b4495570d25b85245b15a3a8bb1493154708ea6e1265b9110b752427ea8aae24a5253d4cc0f68e91f25e5244dc9e91e29440895a7e27a38923123494b687d2d4b309c83489323a3248f23e2bc4e8a113f1025690511d26e9283b9494cc14947da32465749c9330f64751115327e2bc8fb1213a5b9662244c86b20e2154d13d0e64e4888a127e1412924e4b32bc2ca578da14a2a85989e31411e599112ae8285b8c915a409010bda924ac7186d0f62ac628ce16e7053310a07b4f45286b0fa30c558b72462144c96a11e1ed2507115a5d91d12e2485b821541474a48c327e0da44ca8a8e1f4478979422045e4388429375042887d10255895ae22562ac57923274b18a388f2cc525750558b70f6634248b30f262a020ea648a91571374cd2513f0e25d4928b319224cbb15703b96e1cd4112b2bc5245b966282b18591924945d8492950d0c913312f4443d9712a626d3f24a6d4c899d29648c97875166ab83888f5b4578972b432422cbb2144bd5d15d4aca48959252342b4a892f2a4112c294926e5749594a292868b50a52561d53d0a915a5348389eaa28e8449912da6243892332a2dc2252b2fa574a484b90a434b19571854746493d50422c574b710a5243a9892fe58c919111662d45292531521)
(br 93
(k 8 26 0x2cc24c9692d24a4d8831261024848f2ba2e619c479471244b4692cc4b8892b4204a11792142cd4910514923c9d14f15a558a99232da24c224692dc4dc2e64b44295a40a5616e2565b52f14209796695a4a0e48e9410ca11439965292136428c62fe4bc338b711a2784ac810a54844b97d16a5bc55820c8110e1024d8930e62741c8972b4478478850fa285494442b408f4b4ad26660c2792b0a5444b989708f23426e56942594810b316e5f49b91128e2bcba8a152410e4088d142318b20812142e92b0e22bc6484da4a554918b31265d48e84794286888853c5a91f32e42d652424742664e8ab5dcb3a5654cba94d09d2cc3986511e23ea090d22c0734dcad11e5244b88516e2ad39)
(br 87
(k 9 30 0xb084d96b2f6484b325e5342a4774dc4bc9d20e5688b056a4aae94912b43422c434a9264434db10d2147189281fa0e4bcab0a5a6e325212cc368830b257c4291f1424bccb8990f2614ae97b2922944b9070ee22d110ad2565dcaf92525e41c4bd6119c4849590d1522b4b709781d49b0732953718629c4489b92625c4195a19c4dc414ad274a48db09d21436c9920e1322a49b8830f6444ab0299b65b8959532024b4498570ca5cc4b94113247c6d9052222cc5491626620e3243f1494bcac8b98ce4b44b84ba6e1528084290720c23a62852192ae89d897aba958b343471aae0b524a21a83a3a5ac828a988b48c1525ba5a16e0ea45a4220e25641d0d20c2dc9190d14a564a989d20a2ae9d9412d63249c90a2468084c9072be52c4e87319c38c91a9a0a9264434b70da2943293715630c83a5e25e13a449b61054841ed252ea2d43a885106294ad12f1214dc7196607736d115bc2d421c284499410c220a4ea6e13a2387707e26c9d8671521363689711214a9795a2a62e8db0ad2641cc8512522c36c15d1115225c9786726e558e3021d2f2650d1414053f)
(br 153
(k 9 30 0x9294f17151c6d89b21a2749f85292e1d421a5392b0ae4844345592b29659c919212a6ab94d16529aa78a093a4dc8396e23a1472650d4bc1c64587d1262849791324a27495a7224224a4c992075274b308e835132114b296e1169283b1024fc9b8892562828292f20e38c328a113616e5a95205351d2dc9ba9e284a492b07e2048394120a4b48584ba4a44c978f60d22a24fc4297d5949c87b16512b2dc564a50f6a4845a420ae4f4c9095a7e2d43d94d42c9784b9b61428e9374442cc18cab27e5542d52522626c10a434c50ae38c9f8810a61ec4b097a1a528598b51d451c95a0e222264838a521a6481ed1126e504468a524c4b4a9024c25e869664e86d10a2d47523a1322944e98a1166488e9521644b84e9121574349789716641854a0e2562a4812dc7f096aae28455c598ee2dc2a8890b71662244c8c21025a8978b61663697709351c4288288525a4e8a711141c4945a9550de11c5b87b20e4e4538891265491f0651664444094d28e48ca0859a1629453888a7e142494ab90714ea989089647c899774dc7193b2b44149b0c60ec6486123e24cad096504468a51122642c89714e22c41c4848387716a22c8fa4a548db27252441c750db0ea62883826c812b4830994742b44d8db14a5845391d19288892a1a0a51022a48e90d075554b290518a1e43e88d26c349492ee47c538831110ea4e88b2cc73)
(k 9 28 0x54c49454cb725a60c8f9212dd2f21644c971c616a9b84854b2742966d94212152c9b08f12e538458e31cc4ed070b75ec4dc978831c624c8989b2f648c838fe1c6474ab1074ac0db2425ba7642c929370e624a8f87f22648c4352f2024acc50b7324484c307f29e584b30b28c49664e48591d15636c3992323e459214441cc55c4e8812ba31460d112424b9011c6554b190b0754dc648275114ac484c30b72cc4eca9a1a25683913246b78398b30692d415626c4989d2cc428429921664788faee1663993744432495ad226e22c990b316a38ca70c94341329191325a4ac9d91f2f62a65a90b282548478b528222446955192294868a71d428424653846926458751c626c9b8a509d2cc8698a222494c31252261fc8588f1864dc8f98d152434b492e16a27a11e64a222a5210b31391b611e64a2221c2ac850b343432499139314538648b32a4908a5a5612e16a5988914229cc34bc22659a029f83b8909252b24ac2043a89d2aa15c3093d2e6224af89910a27a909861574955313d42ca08971232225dcb595928e50454a5a4ed3f0e347c44c828772964949e96910a44422223c7f0ee184c68932b65449291334220d2123a4ec8fa9a11e5b84b4444b32024f4899731574ac54840abe2653f26e4ec8fa5e1574849291122651c3b8b641cad)))))
(br 93
(br 155
(br 104
(k 9 25 0x1494bc5689794b2c64fd1f0b763c9e8478b716613c4749330631285897a465a88ea660ad24630d2f51423e4392f292208244870ad4bcaf11d27a266a492b0b763d0505325e15e5b8e223e2dcc78f2044a3aa68792fe5a4b588521a4ac4e52360427a999451452eaa49691492d51b0b720a48c48c5ba5e2443a8712368984b52f09b2ccd593f17c8f91d29a544b7b4223cbe8a2ab260491889ac60a6c793312641423e9782b0a6a489592d52c15d4154946c23c448790ea2043e87123e26c4b96e10e58c4997b2d24cc8d98f12944c9184d15541444d813064acad3542be63c598b546c63d232a656c8e93327a4a4388aeb025552105b90e26c564ad13d13a9793f12f5d49985d12b2844f5130852928284284e8732365a92f20a908829212242d48f1928880aa8e90e2d28894d2ba4349491b0f22f623e3aa5e1aa236488ca21a1269490a2524f48e85d14214c868731240c9474c190e1e54514548c1e491a6617535456850a9a324b08549615ecb58a2a5e15a88a0a1aa5745eca921a284889051221d49193d44c1a454d2f13a13aae90d25a1cc2b85f5454749e92912f27caa911484cb)
(br 89
(k 8 25 0xba91a444478b528e154a2856a5a0e24f87d0f207520a8893a043a421542d95a2368987928a4cc2989d2941c413c4451b2265692609d2662b511204648be95112d494528b50be5482bc828a392313c3784695224c4e8810825688f23a8f82d4db98711e1fd111290eaa988d11347cd5053492945296b592d2b5671051522045a9452ce2de978330f2508978d51221243c9250e2414c784891e4fca298b57423d0d0829525342491126653cb486527a4844887505313c5a8a515e18450a920a286511b4848713a528438ea30a8684e91e23a4987f0791f40d44390213a6a85795226610e909452ba505050928732445489e12214a54c4990e4144095a24a2948285506e54c248d513e274228590ea16c1948f0fa14a868319521984f8578f22984e89e96141440a9209f274484810ea1943787f15a2bc6488710415c3c89d284cb)
(k 9 30 0xa54bc929331865dc9e94b25e4cd1111a5248f83f99624a2249712519625ca512508f4bd0d15e4752118525e494a4a9a24a122494ae9452b24b49995313a32c9490511a194a690242d3f09d112a0844452d2f2925348113c5ec14a48d7b434a294b10d4cc8f9112c624c4946916d2d48e9411332bcb70498b514a4bc8595311a40844a921f4294af4ac5142148132416ebf9992662bc65925284b093903b9964b4d50a51412521fc9094524a2eaae90532c47857a72216a494723a15520a4ea222341214444991e5a8a089294a22438a1a24a4442951f2921ac9691d35425a444a526c444a491d2821e444ccb06e5085ec6484e98690a5e15e09b30c8293d35668cc989329688a564f863ccb25630c469252ea47ca494d12b4bc828911923545a8ad14251c8e9112964f51b06aa3a46c9e94114954c56882a162163c8a49421429491317548486816d0d14262ca89132ce5149599d35646cb79234bc4fc9692f49435246d491495ac9c96715a282495212264bc5ba3e11224a63c9f95a584415390499125b84294224aac88d95114f484ae86b24659c809612b24f54113e1124b5531394a459d2f2bc5149993d2164a4e39770f253c54d2f13d4fc4fd1316b0ee4945acb71250dc979134842243289f13a578a48215215048592f0d544c9132ca9)))
(br 163
(br 104
(k 9 25 0xb38692a21268e92b12b46ca489f2d423c46c9141452496b1a29a2d49e90d5a45d4be95929659c959132c24348e92d2722d5330ad0825691d29a57cb3a3e20c4996b2c24cc2b4a691d4b4ad847a1a2ce9c88b5144fc2851b15a2744148521a3a85a88ea0ac083291d5942e65248d8c94bca5844a3e0729184f226246828b6aca2a646c9698d31e414bd9234ac5d4ac999149414535132729989692b2a64e44589731e24c8d98111b5241d46960cb711325e2a68d8832666041a4b712b594918e207f4f4ac91f226266a69231862664f52f0b54e45757525a2568e84e9132ac4148f25288848cb5156414bf88f12247c9995321a5149faaa28a0251224e4aa92b5151f31e63456494a5a5a44747f12d0c4c0896a6611f21c2452f524152a5886a5e4144d04490d23e4a4bd96d122548831331e44b96921424c438832664e88f8852d21fc3494523a604948ad21a24894a2623eb284e95529222c8ea2226654c4bca894b4743596327e25e9184ba3606924c35923266949132d4d5)
(k 9 33 0xbb8ab27a53c67097b161420774fd112965242566aa0a53d333061aa4983bac621cb584e8c6226478478b5111284899864f86a89d20a5b84ac4298327cc914b10e18d1b08516e62cbf9132464b425a42a5e24a4b44723a16e418d0ad623cba93954c2444f88f25e30c20d692c646c899455745693327e284c4b325b45a89128a504b59832ea5649686b2c223c2724ccc68b725a2748e96116a53ca0a92918a49331aa2dc8e91f4bc9484cc4e8979652825b435b52a498123a65cb094f16a5148fa3620a27e9791b57426cb192d10e568b1a7a24a5bc50408e4da668288d88f4f446d1f0d50a8aea97af62669f89995aa994b1512ce3c88e84e8a49aa5cc5691f414949610499aab394f10556452c1b96b1565bcac8d51ac274494b294954c9693f2f69e83191f2de9789794916e19ca78d548d2b12f0b08d52153316a48c9c88744ca909595328a9781d90e5cc2a5050451524e821cc59332ba4943b88d2b48113d5943c88f93f23c4442488f11c10ea993f1029683f897ad21d45aa920675cc684baa3e2569785aa220feae89789290e9689588d82b62d3f08713e2662a4408874154903fa9228a8f91a05913459c792665288f899a7e899aa5983e88509d224cb93d25c1e418426ca90ea0b75248103c94a9985b85587929416c670ea1524093f10e20c4d89722421c9f18614a59a5e10a4682d92605b541102429512d2b2a261235254d16525a21c9d11d081152275491862cc46913126494c7a361135949586b2aa63c928872465d49491d1c4524ac91e3242ca89846949236204bf86952b5942784d0ea3242ac8993a0791dc535990ce1d42785b18c16e4092e10aa08b28e210a5488f13e2cd2f2850d))
(br 143
(br 91
(k 7 19 0x7d15a2844ac77076124274ab2263384084e8ce10a94905484355530372942148d83386ea088304bca95b48f01a24989d226cc8810e42b44e933112908a114a242a084086f0ba19cab1211dc24c8367c23c508891a25041dd1b26652c9588301c54c102a9a4247414c688c6504970851052f6558710f21d42d88712e20c2495e17714a90899a565b44788316a0ab4ad1127248c8e89c9a24948b)
(k 9 27 0x152514499411aa4a4808c92ca4b48e95511b4ac3456327a056a7a909871a28886a84195a534c5ad625e22c4190a1332145695e11b2ad25099a22214209551aa564949632d61865790b4fc5049e91125a4bc9f8b323a4789982cd05354b1a9209e2bc1596312113a674a28a7ac61a2ba9392461aa9586aa921a2c38a5ad22729985ac9f256978ce24292832d772d62d4a492b24a4e4919334fc2b482922b3809e9491d282184208072f61269f86b0a086e478af125294388792ce366898959aa24aac842992bb840a5ea9819d9922648c998490828ce4acd52a61054ccb5963196bb84f8775b4355111252ac1948f1532568d854890ace5a5411061aa1528d9222382449f85993f5dd251290562ce244d55ac3445493a1965145794f1865cc15856aee48ca4925056ace5244fac629673d535342cce497144429a948a2977116969712462c695925222ce8b886916b222bd91e2ce48c9f97b2d64455b0b50b547491a721715149f96b1922949e8b893a29ed792511d0d144459a921aa4fc48d492a419c27d3f4a44fc56adac385157b09e4ac64833a22214479ab33e11ec38204d55244e86aa2648c619534bc27e569110e20dc328492d232c478484549051964bd772224ac2a4d511e0acb3192274104b510257c4954946c870d11212221128284991111a54c9695a19650b3227a093344b594910632cb892d5ddaf0569af4149e93965c3546188893e4886a8ad0d623cb9987088b6e174ac89f24a284529731dcb388308352d2f1332228e82245691111e90a1622216a1f49f5b42dabb9392ce4748588d121494528a122c1169088750497))
(br 151
(br 91
(k 8 20 0x42a665bc8e83b89b33244c4389714d1835144f2ca129284a2ada28a4cca7a820aa648428999024a41e4a510e4ea1a14f17c102a493621cbb8af15312e29911484149294509022d48302ca9997759c812825749e9131335cc2315308329e86886a46958bd84aca954d4b102919132662bc388972ce474a58c92420552144b9134a4594a287543425cd510e2a60e48f10d2a44146a945224d11210a4b0e4f4b692111e6bc5b490b2e24291aa650465d2b15e2468885bdb709657c9086715632c5787f12e5cd331135dd1b)
(k 9 26 0xb9844c929412cc634ab1255c4b584895e9f98317129268889a0227e31ab5a362928e827d111112bc42a561a22b42852b30c444958a2a4a5252103f9662bc3e8409062344f84e8a91292265989b0c32bc2cd2511a27e1966893e1aa1acde96f13ea486aa3a0a52b44e86596627c688b523a9092b08128477065ae66ac9081724a196b28b51c44949f8c190128a494772a64ac8e89595313a918a791323a565330774848506593e2349188313a2cc3895319d4844d92b325670d508e90a0d627c4d8d11561d4d51dc4e84906e46c2152111e08f1dca10b898d1dca689b29e3553301fccb15e3b99286820cad04ac812748885d10a0812742483f2ba1fc8287920c9289b0b32445088885d2b44846b0a12ca4b48889e1968d8b388d1222ce568d12bc770a52ac1e4658af08213c4d88d2921ac828b51424940731dc42ace14c810358ee6491127c44c8f15ca58a5226bb8c3242224468619a21665497321a20c4d88893a2f6cb84288f1a22344d9451521fd651490d144c525111492942be9fb2e4743444f8a94ac2950d354578578d10d1444274851674844b4a92b45cc4fc68966222898370ad1fc60d2132c4846889b11a2a4c98398b32ca9f92b11e1a28899215a495232a60bfaca5b49c92d15a16a9ea7e60c5251120242c8e8b292d2e69488318616148c9e9a2166a79691732a689832c7f4344a444cd510a16665834475444295490752a24f88985f2a4919450c94742ca96a1abdb0e0cb27a26ca094a2448888d10a2244789d13f2b444ca90b3544958c324616690a364385b55316a5c44889d2ba59c9f911068b424fc32e4fa228989f9672b44689f90e15b14c9f97310e59d4911b5ac2742990d085284478b530c2048691120c13327c5a8912228994a1aa2145a96725a4944453f142222568a518c09e508ba2ce2ce998d116a30c478ad48497))
(k 9 28 0x618b4a2625ca588b13e434a0848d4915a5a45a8cb12e50488a3615346d211054cc43529094b0e2a4599332428592b12912109263c4894121a2d46192b46cb281f45fcad4acc3a222524aca11052564289090d25cb1888a92252ac82d54928a5045248512665c479aa2424f4b9a2628a6585794929a4048695328a4a52d090a221562cd2b2a636e4f4ac96b4b465a16113091444a0929111414770ad5fc9585692b2c2494658792bc6aa66bb8a489486a961555232ca2ca9e95b21a25a898970afa26928a08d52464143ca660771fc5a9711225bc57c919aa4cc9e9212b24b4a090b4ac0794a4af12b57ca490512e56d3959c23a5b9672a66597515e15c3b9931062cc918a4a7e2d6969830b72ea998604af292bba422445252b09d1225244792d23a2b48692e1493458708d89d0410e41052b19229521122889611674e46a8b685356d12d5ad232ea23c5950b0d54348e806a22574474ae8854ac53490b06514116484b7111474ba96b27e42d4b10b23a4340e51125c4448ea72145484999390b34ad1b08e9115b4266329969e827e23c7744491890a3a488f20852749695515aa081551dd215dc5355330e2ccb893f17724454c650b312e4850b12127ecb8419332ea4fd671532229c8a6a1a0664fc90a820ee2ce504ae8912ea4354d27e91a2616e44c0b344465865216a585bac69494521a5044454d05252b5dcb594d19624c90a7e11eba8af09fa264b8338b721a2bca49752d660cb293f1224049e9454b44b587088a568e8485292b6514a092b15243488a461294ad3909311128a32c5d0ee0cc9f8548772ccb082a521244525730862424fd13272252c389721a48d1b21d4f)))))
(br 87
(br 159
(br 101
(k 8 18 0x10e2a649439855d4548d2f282a08a708e0a6a98b9a660ce3983992e4bcdb0971331dcab0730ab11221c48a5e4053d1334444a48897746c3242952328a25e429252665550d13b1b6a585682289790a435232663143444cc911b619c2293d29429453153555210a993924a0d6194a51b644421c3389e2993e2465144bc7312f46c4e53d276444284194a08ad294998a94a40cc97a1a15a15248a4221a2523293e091a364c8ad10414a3b87f27429c48c8736cb306510a1d4a593d1112443157115a494495552360562cc8da462362b46f15515a9084fa1a174c3)
(br 86
(k 9 26 0x6892613c9f0ca0f4b99230b22448729612413c8296f0c252c948764cc2e8828da13a194a596f484485670a5092414a29730c221448921246358494c325e08cab8a51122341f9410ae13e338e61861864ea3616b4843691b2ae4b8564490e61fc46c9109e4842e88d1dc1a4978a993e1acb985d1322344989726c53824d1b11b4a42643489f1cc415412c257496842a724ecac8b388292ea584851b21c3252f08511b26c9793a2a6275551050b44cc9188a5484389126e252b38438ea5545292112d0ac3788d0825149d80f55114d31a4b497a4a4f43a9290772d452813c775146512113d4e55704f15216892aba0b524a0da82a364cc2d8548de27c5acb38fe4ec4bd570ec24a55c48a423083b8870b21c42b89f0992d421c7f1234143a8671364ec308a51cc4bc0e697852a522d44f539282438410908e64dca89010de09e228610da26545046a4a4d85292512d52c8096f2721847f0871a24850512424c46c2992f0ee828611222649d2cc17424d052561bca0882a9a2424292914d28257d1b1050e45ac9e9252be1bc9493b12c1bc5712129c48567121167534b5121564e3)
(k 9 25 0xd10914144dd713320fc1cd210b358464c6b09326c274db12b252ae819d672d636d6f08912224d1b0732de9988b0c32ac1a4948574b330c99a462364451124a54d370ea23413e4494a1654ac9b29a044b6a829110f25944eaaa156ac8b50571534dc929593244848898a21a21aaba5e13a4bc8da7212638d4b0d136c222498911b62a44f92f0710ee6190e18625e4dc494c30d65cc9ca5654c3451b0828ee6485493a52c1362b9b638ca112f2ae1ac918c90ee0ca6891b06b2ac344a907336c46ce319c85091a4a4bca69372a624c39839a7211a7189d29c80814e868531ac4988b0732cc0f25988504c48c8698647c1e511059ade5545288526647c459811524e5590aba5e47c919252728d880888a7a9b82cd3752c31a929110e62ac719b625e4e44454b2ce29c28a599861864f8db13a438b784f90a4dca58c32aa29643873224990528b518a2a432a4a0cc8c33441c4c51424f8a72aa888332cb96d27c999412ae29c549734bc38d1b09f1b62ac628d12442449b0db40497)))
(br 131
(k 9 33 0x13b0da54ca28a9a6ea58a9a4a24ab789ea6622c4ed2b22248c528b7a5225654c9b98f05a1d4338a5192644428653144d8ad24c3b9331861cca696b24660cbaa362ac4e49d1451c65549496f2ce52c568910178872b401351d4952b46c339412ba38c8910a0d621ca71815d42155506559c168ab13a0ca3c8a524c224568e60f299843a46548295334bc26e504a793b29230c48d2b4bc504872368688e89588516e5acb28491422954515727671923123274ae891ade444475371562b28682ac88ade2744390d23a2a429a5e14d47c8890d4cc30c4e97326694895a366885ac9d9612ee2749593726654d4b06521cc383f14529238d1d13367c4ed5d12b5ec20d2f06b4445583ca524346193e13e5044dc7329a54c4dc54d330d6504e3116222cf899a4633e558abb122562569192527a524a6a8a13356d0d15324667c8893d28ad282ad5b2a260c4dd4b1c68e89b95131e53ca499f29a514bd8ab31a5e4c39252224f4a9aba2662a639a5e34a948948498a28ad54ca929a634b88398ee26c26d2b151434344628a525645886a6611648c5489d192344339450ea4cc5a8a623a7192546c27c55d5d256314c3045a824f43c94526e14a4898313a04995a329251b52ac659521563394b059cad2a4732224bc2aa568591563145a88b2565c48892525e9988e8a4a1a2747513728205d54d3338c32c4a42c8a724a548790826484bd232662b4a5906256244c30a2a461d4a494d14a60c888a9a5e26e648979520ea1145aa3a22c8d84749352c398554ad4ccd15bd21)
(br 143
(k 9 26 0x32c32cd11861965994909215a26e5655324ac08bda221a20c315c3d92512625c9ea6e9c8688524b3153414cb1494943b84b8a94bc3c849a22c98a484395a4c8a290536c5b92b06492354c414db0761bcb989318620c24cb30db2645f4569054445cc972741ec54c731322dc8b0294b7344415491234ac9084292b54c3d89909732c4ac831865585693d282534928db0db2642b45baa6718658c32229083307624c9f0ce4e45395724a15c2b47304f996444509395244c97304e92654815c49a6e5688d1421cc2b4a502912c618931524385692919c324a712f10e4c8c2a924e42b44ea220f6b9890a9e2ae959660e62b43687b16a2a421c9114227454c850732224b83d9260b225e948ce0c3444891295ccd112509487b2cc2e8751162a497848aa6235891325cc429b62dc2dc828990ea244548852b20932b49f0764744e4b31163829584fa4a2ae2dcb8abe03b25d3b1b654ce352c0e65052125e514418ab09d2dc1dc929c61c632c792f60ba45873d2128a5992b0795cc2249588536c1e4990bf8c92561e52125e888a98568a949454d4d0ee20c32cab16e16e458565774442a49d0ab5ec0ca928a712213a659b61a52ad2f12f24a26e889662aa15256a8a2fa4448e94114e5152b0a9a4a36c689c682a662a61332825697f15656ca991125e22c3a8d29929092b12b524948b98772ae4dc4a4b31055d44a5412921262149151420a95aca26e1dd251250e625e3387731a5249ba7a4e45cc929371521ac4dc931111cc9c9291c6a583449312b38c2aca90ee4bc3a96e0932a4458d12724b852d2b4051b)
(br 151
(k 9 26 0x594529731330c32ba949a215a3988ea921864e8534cea9626e4eca699b29e635531862768e865a925152104e99653cdb98932e5dcb98672ba5ec5984b8ee6d8598db0f25ec4e85726459c54a461669584952b27266c4b87330a59cb891d3062969085754b5445c48e95130a59d6112562ca492327a88832c8892e5586d8264c92461d4a49412fe4b573434969b6144c29713062a49188e956574a093d0ad19c3a843992494a48830a94341d90126e4acb71371393446d8ab0ad1b6224558e624a958688db296888808535234dc5590a2725149d0ab41426e8e91125c64c998c92560da1fa1a36e90848c4357359c558c5a421566d8b3a8a15a298568cb5ec66c475b719221c4e8c9a1a4845694b54c132cda56165194b592110e4cc9283994a599522b644432cdb1a226e91864a422b64ad0d5755709f0f625c25c830b7246ae8659251ac48cc315613a39814e398a5434bb83b96e4dc4e83c92e1b454d971565ac6193241421420c9f26626c5b85ba5630c8ea42266346958a544456c6192b2662944195a10618688880a1a4e48ea9221a25cb89291964743a8b50a540421a5b8753245486513e24425a949332b416e55897136214b3a22086224574792742b4a28cb30c2443d8ac95a2d4648a516e26d3734448c51432cc94349089f2224f44351d0434acdb19711d1e4ae8d109948cb59291292b4324a6a421232b4b512b23a4349494e13a6282650d24252865a0a04889e294c92d648d252cd6f0852ae5748e94b15a23a2de474a5aae6883b8ba16614a659522425ad771511a29c855c86899157344b33264f49c84395260c429920b348d3302fae62952b0d127a4cc9b87327226cb78851322251102147713a3243387f096198ae9561ec4392b2dc6dc970b713d1524744f4999a124630d6f13d1524383b92e52d5754d1b)
(br 167
(k 9 28 0x444aaa424b4469652822428e89daba292c99052cc4188e92920ab088b15736c2ae889294ac32d451372ac2cc9913b2565b89b95738c4f490a9a272b98aa94d28a5648292d15d4dc80a4654c27424d3b1372cc4450511111116ec19411329589092b4a44f5532e636c15a0ab55cb71961e49b95d066908a69665cc2745741f88628211864a8a2a4599b62562350548c5349c93b38d6f0a6865a726d8ad16619c63d3711d1e44dd3d055a3aab94914d11d26e12e9496e67cb38e32969088e93216e9584850516652cac9512ce584be9652562de9693d0794744dd390b54a5114cc5144e93712123a0f448cdb26e0ecac84292610a548e355d0d0870d154c948852e238c9185282448b15a5c41254b12e34454b4e1165586f1575ec4d85586f2ba25c1d8ad1dc2a6a09372f64cd7f0d11526044e94b2ba2942a5712245dc4bb1a11671a4218a614a29812ca64c7199f2ae958958d11664f4a48b59265042cc95b262565b85b899a5645859aba23a9189589355c4e57307110a4e4e30e325c25c95aa68288e94929a294a28c94351b)
(k 9 26 0x918b3196b39590763562352b24a4752335a57cd188d25a564888c327a495211672424b84852329aae8918b350427a6192312e345490b32564744f4d125aa981cca913a5748884ba42828909831554f43992d2b659ca8879132718a98a693b554b895b272344a4859856aa6132499252fe2dc2dce347455cc197111d1ed2b2a21a22e247493256888ab8cb1a2574a288889595738d212e24e4a693b292ac8719552fe4ac628a52d654c4c8b724a2729e93b4b54b15124a54caea1a23a2dd010a5196214498c512144430d2b12b4945b84292538d290ad0cb0274b32b5212921ac6f0cb1a24ac3da221252b4c914a0ee2e88890a20a30690823a562aca694916629c930619961268894111a22435939091495231231664c85596e05ba421cc4c90125a495573061ac948c323a5350d0278ab821ad69590516627c564b7494af81d92112616e92a3a1e4a09c6b78688a893d2aa474a9893484949610ba48c23a82a9a2565494111d2529c84aca287f14a4a4572dc2b4a995738c4144151d1924f4b089f22210a9c9292ac25c990ad282474294d12ee5ec9692907e25c8894d2c24e4cb097256a486587b0959254144892914a2ee8892d1261dcad14b55c4c9662ae86a6627a514222c1a92294a09332b6544b88a4aea574918bf8ae966246a28bbaa252ca492b0a91665053d0bba3a88a422ba514a491157c10aa094529256ca8a1a1572be5c51d21a928ae8b35342b47194d1112442b454912474524568c21666295d0c55e452459aa21964cca89571d42cca514d23a648a4a7a1515342b5212922146495d14b2221c6afa56294d14151b))))))
(br 90
(br 141
(k 8 29 0x870e308751caba3a5c439897272524b98a4a0e0f251ca6937166274949a224a12ea9a3e2928889497f2a25c4808a11225b4a49470b34453f14f10ea98b3474c196b29a624bb9331862aea597b1026143c8ab8bba969582525dca94756512916f30a5ecd15cc2b49c92529a61c61a3e1292ee51d4b2f68881669ba3a39811d2911127295a7e11e344b291123e4fc974f491847c55d531a24fc9186905152421ca10f60f63f85691d444b79662dc2a65b8ba0ee5583b92e15635a5e16634488a2623e2743a98f2de4448995b26e4cc25c58c63d1d2da514a88a94dcc191f2a69e88ead24fc4449e91d25e2154d11148c2569e8a910a23cbf91d12b5152904787654c9797510a5fcb193f52425c3c98a49521)
(br 153
(k 9 22 0x1a22f82f9b620e4f82aa421f40ce3e9521322a44f09d28428e2f9020ba569b30db58c0793544e9a22049f86a9522dc718db0a909936cab12c1ec524ab1c64849b8650a1204484ad2142a44445f07a494908ad09e59856853d2124c19cb30f638cb98461661942052527a5cc4e4ad0812dc4fcd51472ac49a26a393b2160812ad212ce284a993916e3151310224c5b9672a61f40ad4bcd120c4f1215245384449289f0c6558979210d2524831dc59c204979374841698f1221f4ab95316e5247b0ad2642ac4c95216e4fc429111062645d13f0b7272a7858c3ea22514558b75dc48825a8e29c19ca38572fe9d859d1108617868aae0f6498a78762264c9b627651c9c89913953ce30279566a92e12141c94883929444af83c92153438c409592144a5250e320e2ac204a92228f89093d0e29f82146885515238d212c21529e94f6d42a438c795cc2224752124a4b85ba8e0f29c89487716e47c6889127a27e8887b09f23a2454f13b16e408d99c628e4445f09f95638ca6881264db1073548b10712603d94e90871204ac84f8813449c9731214bc9f8979aa0459aa3c9212cc1dc6a8a91264e497a2613e20c9794923a0cc279532641c42e92125c2ceb89631a225c9e95508e0b34bd3923a6d8839251561f462883272474978db21422227c838a710a9783d8570ce14e558531631dc1a48309189e5989e8e224a5483a9c609e41d2909e98113ca593704f41c9d48431a3b9552724f49493744c0ea2e8ab15724c972b473)
(br 159
(k 8 24 0x5994725e4f8912561b44094b21c544d105993e2943f15619c548b38b352415a2990a09e508e31210675ac9312323c0ea888e3246494b394912d2be48ca4a4225242d2b4dc25e9c8851562a49e899186484478e31391e5570e313921ca2896a525349d94b0a49aa2ac4ca160fc48c8f07917427c6b0ab47c366888ab2169e84392311e0fea593b49459c5988f4848b08f1c62223588727a5388889da421514946d0e355c27692b162d653438a6e2029c89cab22da55d3d07510a628719321c622d0b1534bc2ac6886889324a1746d242204478a944c44c27a8998a1749094b11e6184bca10fa2a46884715a438538d135497091925264544948731f45994d0328d12c64e49e94f0c64b85710e24c95923166166ab84f8a624645a2212e55cb68911c6508408e30911949592f29cdb)
(k 9 25 0x2ee474b98e315541ca9a5651453cbba520fc28a838a72922cd3b1735345dc9d8e320213c3f95b14e968bb9534941c68fa1616e1fc5496129a2645252513b41c9c9011772529595b0d162455d534f408f4eca916e444909291aa11141d2b2165bc7187f1ac1a21a294a965d4c888e8822ae2e8a4ade23a1ad112b24943b88b14942c113344458832161742dce322230ca795752c3443456313e44c619530a620c8590e1c692a3e24a4745488b18654c7188893b2a238d5728a2aa2aaab8870e25d4a794928a2a288a3e1c64450b12544c274c525215a4b494a9a9089489f2aaa594d18666ca98a5a760ed21292564c69011370d155d1d11d2a444ca4a721294450b04ed212d6b195929a4a49c9652265bd251329e92e04985f4ac5cd5712b5c44ac6b08b18c3f8c19065ac47895a0e58c41d3b045a5241cc3971106a98a888b13941c9584b38c2d671a6e30d4b15952489a8e24a2222e68385713938c51c9710758c25c710f612e85a9614c318ab92123e474b710728e21c5bc930f64e4d99872b614ca790b54c598ab043a3e398858fe4ac899b648c29e2522529093d24a59c150d52164942c96f5248314e174264db0d51acd588f3ae1cc21ca93362ac89829ae630d2f))))
(br 100
(k 9 27 0x6727a13c208912ce27a8284592328253c3b9531661cc859964ac9b89295a1163c85294524a9083f93d2644846d05391613b1952516626c9b8538e642c958ad52c26c4283715636ccd8cb4bc48c4722613a1252b44292f1fc8713910e126928f641d611b62cc9e8aaaea6342143e8b332c46844c7726427eb088e27ec08b09254ec15665aca1565084dd2527c26c4847f15a0e66584ec774346d87b0990772b4b318b2852f0cb13ea784d84d8e60bc1b97f08e0ec9489d13e2d84848512149507083a422eeab93b2265840d4790a64ac242839362642d94f1662846d92624a2ae4fc7714226cba9161964949b86895a22c6da7207e2048293926e27e569072565380fe4a4a2893076564299771dc958db2769293929e24a238458ce4dc86907226a38428cb47d3312b15a2842ac7d12f2cc1f4d12ba0ec8688f2dc16c3d8429262ba0934ac1b4b35141555311f4944ac852dc4a4670670d12dd2306596e26d3303f91f4ac6888e44c21c21c47aae44c4d93d24a908264b308713d55c509262ac2b49b0afa4a53ca092959465a7e11e126ab8851cc1962cd210aa1945288e92f4ac4ad2527e2822391f4dc10aa092928e2848f9332724f44a52541c5d4b292f4351b)
(br 89
(k 9 26 0x20a9b89b91d29e51c6dd6b0ad27e898568b74bc13c912023f82723fa2651ca28a103684ea661f44110247d0524a294488ce14224c3304d55c2464987d25e204508b723e4ac178211361051fd1d096234808f229c2dc8f83b90514e6a89122c1fc9685693332c198a514e2dc4587923a9082447f36c0fe0b256a7e438b184892110b3548b1b64bc569130e621c8f06726e1b49f913202294438ad26421ca4a7256d0525228e9992511d24a9e84f09e8a9a7282929296c088e93909e1ec94aca20a302a393d2e695821c935dc12633a7e27a4941393550553c53c8f2661ec4144f1321cc9f8871dc4ac6a8992b654c9487328a52d1f09e90eab84144145f14a4744788719c4e4528d52662645908713a2787313697821c8f1324880754508a80843a42006484a796f0771264845ba0a09921d2f07726c21c732b40a24983c96e4fc9085ba5e21c3997715a23816c470e62dc6a85257b25643490a3a28e285510472b44e90123e059414ab8611754844e89095a23e808871dd370508a3a669f87b16e4dc948911a243490a2616e524b294b28a4fcbb92325e16e80897a3a23aab82dcad48413c9132d1b)
(k 9 31 0x4fc90a8257c3185f0fa42c9492313f2163f97b07d2269984ba9e28425c7709092e4f82eaae29e44d051811a22369085f0c648c24c7f23e1f45083b8ce242359a313e8e81fc974044cc54c2769b90b0ee37891252215210d652c4c86313327e3664ec8e86511219ca798d2529082aa7a20a4e92627e2429290544c1ac8591d2ae414d512148c0d51fd3f20411d4849309752c4c9231aa44c4dc509252724f4a0a0a8d95a1e444c9292923a12eab9b62ae2264fa1a14a2262b29f9392d6122ab89c94a25280899a3a60c4044891d03a53cb389d5cc5092e5ec9b94b0c61028d9234bc4dc5694b29e242339332ba13c236909a24e41b89f21a4ec978791b658d0706b0ba1bc898a110218c1992320e2d841455d332522252113e2648386b13a4bc4095d0c648ca708da725544885f2760ac199771b64044f84707f10c4b91e22c1261ac2c96311f26e414530559a252486a8e1c63384991636c9702f4ac1169c9752ee38cb587f1454dcb08cb0be31849af60b2839231572720772ad472521e4214810fe1b64e54f08b2a632c9591f3541fcad1392564a440a6e23e4a46d9c643424653c7197724a29c9d8a555d2110d24283a6614a1b60ee4a51d272354408a795a4ec14d930ad41c18d7714e9992b4bc4cc56899a728989792927a4944b94110548c20a50471a8e4a448d2f2963395321a1c64f44cca094223e6895f0fa13338c2c62587b18c38c6b06b1645289991624c68a0a54c97a5610a4142ad4708520a498a59aa2e6af83fa6e20aab882aea2929181ea5e0be99899a1a8e83395d44c51422c3d9332148f8a284588f2144b9120c64e84494a0d4928e3226908438929c655c658d12461a2474349610065dcae9292a647c9293928e41c21c8e90a1ac6a92620a8995a8d826ea28c6434499671b60dc29913404b7))))))))
(br 131
(br 113
(k 9 36 0xc199906291d27ca794624ca794b14f2dc4d92525c10608cad89914a4fd4b2bcb514b1474a4868995b4254ad01acaf52caf9470ce1bc319631b620d1f09496e4949da6618a32894a821463147b06d1834a49291d2ac18a9c8c216eae86291d26e47c27d3b11f2bc7314b06296e579392661cc339411361d4af9471b61ed6f16304f9b69f9330952ac9e95924a2943d8ad28245836cb555c52c5b91e1292722b4a09470b613cb70c607f2dca327e22d1b0ab11f36c9119933663c5589128260cab90e1b63143988b1322bc3d957292294869252ba4f4338752b220c52c970c54eca08871229384f93d15a4e8a70ad869d392aab391d11d4dc9d95313d4fc5c447d390f2ac85ad1f27c2442b46d494af12923e5644c89da7a276205272362a64385b93a13eb194725c4a4939b66185145083891d3145288d0872b45a95e13233813caf23c45859c55d591322d4af0ca1ecc184aa66294851362b2558ab8751fc539470952b229c3d88d0e62044c8a51560ec3189b0fe22c999222ba4e8db48c2bc2d4a2986504ae93d24e4ccab8830af15d24a564a989f07a50d712b44958d04929c0c34dcac94f10e24c2796729a4f4a093f2bc4f9330af2dca5aaa1272dca29575fc48c8b0c336c2bca313a58d2114f163177236bd85795f12a53ca1aa64a490841b0623a52c8dad61492caa7a8e0fe2bd672dc2dca488d13260c90b1e14a378a38ea55c3389134c0d32dc56a96564628952526a82bc52d1f2dca9)
(br 109
(br 98
(k 8 27 0x4e4ab12b1561fca393e9f844a9609a55d0d10a1dc1461dc4893e9384f8ca13927ca394b25612c3b8558cb49cb995727425c9b0a1a4e5b85b93f5bc4fd5b21a2442d93b306518518ee26c2186b28e18c3a9570d2214468652de50d6308893e4745b84f0b61dc3a89125658d530ab47c918484a2a7e53ca3827c4954c4288b12e56c4a9452724ecb685087924c27ca724251d3f4a41fd1f12b13a4854b11113f4949091f4bc4848f9111941fc4992b242b78518971111cd5724612e28cb0a3a2724a44fd2530628ca19210a34ac29d2f12f5bc28d1d24655828d670d61cc4f52b17b30c6153f25e49490a4e5a8aa93927623a97895a7e25648cabade12e31897a9630c53d6323e23a21aaba8e21a328a5aa62564bc8e8e613b19ca395308a48c868b712e4e85950d1d4cd)
(br 143
(k 8 26 0x15316a126539b333e5cd4b11e2a65b9872de4a4558630b760c6485599a156ab8608e630d9d2422a411e5b8b61d4255692ae1b44ac9c8fe23a688990474b729ccd0ce2440d667ca72d417c8b0b5194608214a72962a4379411a2052608a50fe498549292f42f411e9c88119a5c445955037294c98990c22a4b7122a782947f33e4843d86717a254c3865102259270e66981564f98221c5084997a1bcd98cd060aa6284668fe05327ccb086324538631869f923)
(k 9 29 0xa712f11e6992b0e627c9086994624a2d44e8ea12f34c7f15614a1d4c912f32c28cbd11d2242f48e9260aaa429f8b73044fd4f18f2be4bd3b0ab13e274458ab85385393e25454957274c1a7623a3f87309d27e4b95910e53d270aa895274528d350425e27c4e94e4acb78891a24fc09791e554b895d34c3b95f13a4ac2f89f27e5398625e5e89317f28a2444e8b513e4aca78b74ec50cab13950458d0d182a3847a4627212632c304ab28e4f87713623c25c891dc550be50cb685b27c9294714724c5a84f89316a5485910a518c9a561ec5281c48894710a4f88f1264ac3d9a21821249087b14a3445189d2222d4a392b2dc28c32c8893e4ac5b89da4e6bcb78651a21ec4d8a51d432ca111121c2845b89b0de1dc4788908f09527225c3b8939124f8b71421644294610643893ade344c312b12b24cbd0bd28e11e4fc889532ca2943a92b58caa9390fe2746189f29c02494eb298133225e5287b1265092112f24e6044388916c348938ee14e164418750e2184368892544d8554b7344378a908f12611eb191d2f424caaa9e2d250d11067d2f10e58ca392729cb50b528e5bc4484da5e3f83a85494724c24c8324e1fc9792b16a609a60a94ec2e95323a1ecca85399624c5084a98653492830aca0ee1fcab10e1265e84f94a1d4c94a447425e8e96f2be4fc6689f1a225e649571254ec29c9351c23d410a748433469a2227e4ec4b9822563990d09d49d4b)))
(br 105
(br 83
(k 8 35 0xee2149491f12b12b47c518548b61fc2587512b22c9c9251291242b89391e5b9570b74442569e82b2958b68f9472221bc9311f23a23e95ae203490224cb718228c9b92f2b416e8f9572b219c468652566685295e15e6588f94719a4a4939865340853552b2be1fc2b88f31e56ca69472224955d0cb24c3e8cb0ae18c468b514a2dc555813563344b99f2b2534c39270c356c2a5630a29863798325e282a592547c32d1d07f4dc564c7aae27aa485bafe08f30c5295e26e4a42aaaf9870ca4dcab99f2ea494c697114a4749312e4bc468cd15e30d114845dca694515e15297897a52256a3a6612f2ca50ccd88b3065b97f2a616e49857d29544ad84756530c479712c6244a48cd2ae2bd0d)
(k 9 30 0x46caf0354ad08f494428831465b89515d28451cd121a594958438be22253d5514726c28c9791114260c4ac4b0ce0cc1ec514bd2b42b4a510e66c4695b2bc2dc4294711e444285252c612aaa8d530c2b44b94f1526089e92b12b08f5552112b24257c4b88516a1e44397a16a09620ca788510e1d4b70ce25c5f16f302214508bd1732d4484b996f5151d0b723a2d423cad1366084b87528ca3302574ad94126e5648e90d1822844087927a2d42ceb797a4843b8478b52422f55f11b11e4389730c2565b9214cc4f45189711e1a261a720bd23ca28a32be22c9992b2e6a392612624a5b8578930ad2dc9ea8a23c1b4970892de5285e89204992a4bd4534451c958b716c23cc10b743416ebba6628c254498a914a304256449632b64cc9398131e1d4bd222475211bc25c26e498832ca58c435332561a42b8d508b474b70de29ea389c90e21a51d2f1fc4cc9393710e12a51443a4229e8e85b8fe29410e499a21bc5785ea5e4e4868a332d2905683d97a2445089914a2a48d91d19a578d51023045a88b04297a1dca48d10d112f2049524e334254991412a40ee18c619271a25688317a47897a7212a23ccd897abe51c428990fa8e8548a2a566a96e1211520fe5683f9a25b89132c0d52dcbd28263c3894d0ce5549c8910f63442f47518625230c4a52f15219d2103b4749702e8a392e5b84f0b73449789916a2b856897272264958b511613d23c25c95a522562b54508946c2f4d512b4bc345392dc0d123c9c844a525b85b97a2444a4c31321123283b8bd1ec3995e2a65dc9e9550ce16c399632a454c5795f182264328d51161cd1d04b97a4ac97a8e3589082dcc09592de948634b88771121c4abaa62142592a568792964cc555110ce5245049112951c4a5250d14e415252d3d3062046a9290e25c51d0a6a3a5042d8712aa1cc2a68d94b122909490de4cc889392bc5dc0f2618af2dc2d9470af1fd2b24d1f))
(br 97
(br 104
(k 7 33 0x4acae93a59c4995916e949230ad1b49b9491224a88fa7612a198b288228a25e9489e12a3a85d14d1e40c9274aca5224cc79491224382d86d4444bd0d15910e2755504ea5e47c9bb0625e8e82b4648bd23e5552923a4aca48792b22452713928aab91b12f04a820d452756f13e49c8e8c91731d49b8bd4a4ab981484224475553344fc978932361ecaa9462764bd752bc1c48f84a85584fab23551f13a4488114215c4ec9311d46c5b9631464b947)
(br 87
(k 9 28 0x14e1d448d2b1950ea12927a1d56f4ac9d1572b647c979672de2aa2c98a2a228cb39232b64bc8f92227a2aec2a76252b2856863d85274489512aea68948831dc4a57f09e92927539027494a7a959551514e4a084ad295649da7e5c42da94a3a1555bc2d65dc734ac24c8326e48cb895718a25c48939083474508b75141cc252a194d16a27ea283a93a4f4c183a96e26448ade4dc23a9095d29a20c488ad2825ec2192323e5dc1baae4e4c9aa606f0b53347111220c2e84293a23e1acc083725e50ca98419515bc4ad2927e9085092228c4c95631e23e4ec7133a49c6512b04e93b16ec791f3323594d2b64bc47d2913d2aa5744acbfa521125ad410c54ec65ca309293d2723592129a5152f0770de19c2f9370ca1ac4e94d1322b4488793244bc584c92ba0d63795528ad5818a9085756b254731221e4cd98f14636e9d88924c314448651212749b8991d53f27c2de399291295ec49d8f1554fcb887723c4fc9e93914213e95895aa658453895a8a2729b88f91e0e61947752404956c4e846992628891b449c771822544acb713f24d2924612b1ac9b95d2b6bd89fa4a13ea69490c524a4eca4a3a0993248e94e5d42524299536a684c6889182524a697513a4943a9794844fd450bfa7e48848c6d5c427e4a52110e5dc9d8a324e24221ca095327c4caa22425cd5516f3350d059c932524a94913a5fc9c8c90a996b01bb1e2deb595726e6cc5045d24c9f8a325466a5624617a3625211a2245248d87526e4f49512649c368ca252908a3044a3a4790d1292ac11a5388f90e13c55897146248b502592a29c468670b628c3a84931431446d1f02152b46cac97b4a447c8f1112424b890a4e24a9f824aba3c84ac8921a23cbc94d2ca4bc6293d31e1d49195b12e348568b791e46caeae211f09f8d6949124745650d1064f4568931464f847d1b15623c5695d244bd)
(k 8 27 0x1dc48465a4e302524c79532e62529093b195444254d509f494aaa7e13d28c9595323a5bc27d27594242398b5a7e16d1f094a4e4bca985b2dc14e4eca315f564a091112263c2d96b23e54c9304b96e8d81469f93ea381964f89b1065ec33851a5e23d290da2aca489110a5bc4a49728a5d429d2116e46d0d05ad212de4fc9392aab84a49384388890a2443496b31450888a924749f09d09d25c93885484484b70b71d44fd6f13f55c04f98a1d92e2443c9390d64ec9591d2465d497a3e1212769f98f23a48c1f91f2de4989f92b46c4744f91e5a828c49c9f98a869211214f45a8978b62465bc4785b276ab8214a724221c4e8ce25640893a3e23a8d99a0a312e4f4a304f51ca98770da26c8f08f20c1f92b12628e2f85395609557d7f16a60860a3e1214a49f0a74bc2d81b729ca30a35648696713d484558b52ca12e29c9093e47cc107511295a7e146438509221e410e94a36314bd)))
(br 102
(k 6 12 0x2424e94a49539157554b896313315a9185592319c54c91a3a0e6294438ab29c4dc2dd3d3144949ba1a18a47c75)
(br 96
(k 8 22 0xa307315214c5195620c338a08572de53c3797714649824d3d57c2148b10d09095617ca70ae1b4b388b1fc4a44ed331164a83f8ab18c4fc938652363a84993a093434b19550ea22cc508113a2accf8c525212c868a09632526cccf8ab30620c99a422a6a7835a3a2a6bb841a5e0cc1acac95f49c25ea592727643449893a7a2a4a48bd13310d314912ee5180aa4e88928c2d8a70fe0823a84b97a0fea992a4f849c9f03faa61cd3f2ae13e62ad608b4cd230ce2a4419391ac428ad0ab24414c4f12928c4589492a1d42662249f1bc2e87323648c4c8c914e434af)
(k 9 29 0x5445b9212664e87524e1641f92515a4dcae8998a995d4fd2927c4c89994212147cc92364e48e856ae229a484a595726e10c2aa2889115a27ca28b72b219d3324e09d4cd731291d420d5d0ae93a13ab3a46266266979592a21743792328c8d8a9a3a68847c68a8a2a68e8a30ea4dcae91b1b446c918294124b748451a524582b48ea42264648751cc6144bd6f12a2aa5b8aaaa21b4a5a1a0a995d1921bc8887f3469f8485554cc2ad2513f49c9f2e61468e91b1450a50ec378b7121564929292668686493910c24486a460529222dc4aa1ab784a8ce1163247331448c484314872f64fc3313a10c4c91f10d1cca70d113e2743a9272724dc3985651f25c8d92527e474ae97321a29c51a9213f54c9c94934664c2186f25e4cc518b78832dcbb8a72769e85389c8c913e16e27ca2a825644485d12e2469d897a4a28c58d3d0f224a5e8ad4cc4cd1b127344ae8379414fc19224c4f8ad1025c53305a2f42b4450aa614ae8a524a5152108913e2ac328353122943c8d52c22ba5e8a2a7a4944850d09f276538b185325e5cc398a74fc4ec978ba15a2dc9513d153554930971565181e4934e413a99927106114558850ab0fe4f91b15e15e5299294828a9092f1464344ba52236b189493e2a6ab94b2468e827a568d519217a92839aaaa99770a7a36af93913f4ec514909712725544ea9624224c9513b27a254af8810e62ac9c91b242a48a993315a1755152127218d2f09d1531fc4487909d2bc3385d122324d10b72ae1124a56314e2f497a3a1a25552347ca9)))))))
(br 143
(br 91
(br 113
(k 8 22 0x998948c311b12e1a235a72564a4a9a12e554c516d1e40fe688974b436d2514d25a90a725343680e4b53442d4c6a5a256308ab98a0394e52928216a93835a66306534ab8494f412e628ad13e82830d392568d84f8b510692893862a72558a6856ada27262a3a5780c248d392aa54cd112a58c3c90528e20c5691b0f6494a508f13e25c2b4693542d446d2b2664f4535392a658c9192d28e2946a93a0ad2c69986701629ebb9291255e4c894713327c258545052728d92b24e548448c329a2ac4b8ad0e21dc4e8a51423145044e96d28e48d050a14ac4149988f2568d85ecd521cb486192548418a3fa7a344bb)
(br 109
(k 9 26 0x8e98a888a52ea55c3352f1a207e658aba0a2024757d09d2d423ab78a706e27454c751574043f86895227c8b0750954748093917c06e29b6615627d7713b13e4049c85f256344674ccc5854a520924385495714e41866a2630c4a45bca0b6a624af9574e48299b17b51cbf9825f420c4f53909d44ccd1572f44f53307730c51c4849f2245ec99a3a2526884e49d1865acc18b528e4ec4198b4ac2ac4e4a932c19cab91d29e27c998d1152204c58cb1062d84498b4952709d94754c8f0c30a592a5bc9d07613a2484a53923c30d4512b07f13923cc312c2566188b24a2a41984322423c4e8d619c0298fe21496a963443b8a130c9f1392ac0ec52cc32464e42aca90ab4b411e61b2619c23d6f0ab08c30c431291ad1d0b98a0a468e84ea7227d7b06592b2743448f0a6514558bd4044ac4f8cd1524948e8959565ed0505553d27495a4e11127c9c9012e6344958aa982101294bd08929e1d48e92b182cc88e9452de9184eaa69995e474a29212263f861166554bf8a7a9a4449d86f11620c338a294a11d19a5547f29a4848993b2224783088f10a1126694e27a296449470ce1fc9f08927a928408892a4514a398d053a8abd89f15244c9da7214229c4c8a913b23c44d412728085eca58688929c95303d2041592b33e276c984e455113204538408d623cc69473269784a8da29a52c8908511229d250af1428884089530434429c9510651c889250da224611472f4204a90a91a22f50119f4852912149cd3)
(br 105
(br 104
(k 9 30 0xa114a1ec4f9210568899429485513e1769b85d126514ab9270a594249c428f20d2668970a5184811671429c83b8979532aa5949588b28e4a4618fe10a509450d649c570814ec2ec5545292e1a4b893b1164740fe3c93e24c7503a926294978a689244cbd04bd2b28e27ca528a2ec3682505d8921ec4f9420ae4b8a38f23348915212f1fcc29652e2634aa9492661e48e8cd12e0fe5a83faae49c6dd3b2fe2243a92a1672546691d2ae2f4248b519644cba8a9272808978bb1675350529a25d5314a174618ad0c65dc4a99d0d223ab88b4a8e27aa292115319128a5d97332655ca38a99865dd2f13d0e2294428528c2968a29214ec9384ec774e407527a5087d15230c38976152498a52764844a87641412a4bc4295528ea98978ea49c549394a40fe1b9160665984e4952521d4249211164bc8293e2521743a95520a444b89570fe448ac89b99a8091e27a14a296a3861a7a6142b9134a4ba94912b41425c7b10512a4dc751055c430d391530c61429c8a2ae22245987520a4ac10a5692b29410a5d48294d15a23c7f2e24a854d4f226152b3957186a3a5e4051b)
(br 144
(k 8 23 0x9284494f1524f55325a12e16a47a8a1162489788f14d444a514519c6184b92f2542b49293d1162547531a6553d2b269ccc8bda8a5f4ba8af15249c928930ea4b49f102979112925b4c0973089534cd98d0ad23c3b86119a4b49393d15c2ae52c97a8a1d4112a2a6ea084dc9f2be564458409824cc9692524e33454895332534a2aaa2c65ecaba0a152444308cd2da4149392d4ac2aaa997734e6749d96d05528a2ec4b8a513e2aa3c8415345786d1662f4c485348916a978c08ad34a2d41e97b08349cc486d0ea4ac951529482b48f0f21a44b822505204a685288f15a5d42a8612f45a85492a2563f85dada1524987516617929aa28a50ea2b5530ad25688856a6e12a4ad3d16716d54cb495f0ea5344ba524951b)
(k 9 27 0xc63694514a24c538bb057a8a1b44984a25e998ab9162641b42ed451320f53d0b61765a8cd0a795a3f8ac8ee0ba1acc10928a52f4569411322d43bae225e112358b30ae1dc808762c610429cad2aa5d455d0125423c5d9012a4176978a90965044a94b1471fc2f8cd20249461a36112304268a70ea2ec4c86b2aa4443786693d17a5c44a8531124789ea8a28a4942f53d46c11e6694512a4587f08d92a404b308f28a2243a87f28e828448aea49452f49e84295a4742f4630bd1b42f4a50bb2043d87708f3044189e87714229549272554554cd2022645381ad4522c4bc5296a44c8289209797aa982ed2f0de09c3381bc832a43d81795a2a64789310208282955224298a50449555245692a266808a70fe2922c64eca295a414b314916a1fc772266a8478a39250ea4749693d1764cc9b9012f4578571860a7952828b509230d49082a924082ec409490fea99051dc5691327c4042947f0920dc498c317a4445393b2c60b64f88b16610516c1c45d85b4bc22cb314562c4bd3b0c32a6b190229646c4ed2f0d630c5702a44a8c32b22d4a494b4bda515a2649d9bb0ae4444f95e0814bc8291109212c578c315358c968572aa51d5710549c20c458a73165f4939631664b4829115fc28a97a722364e49784f957514b691d05b2724449794e4042722d92616a2b4710892f4304b325a6a81c4448a5204ac97d2764444ec8b25a29c249052aa4e446ca93352b)))
(br 101
(k 9 29 0x10523a92a7a282af882aaa20abf83548914e9d82a63f97625d6b05d53c5152312355c0aa29cbb2464144c89714a2ccaba5e27451501272a4952094198808f244ccb88715a24a1b4154a914a46c5382ca5e1521328e88514e1d44e844a02a48a7a4e20a57861a722eccd0998a526e4b86a89312e2044192313d1534bd332ec0c54a4978b351424a3649c4bd570bb2463388e8da2ae8997a0571863f94f18a29c5589995524ea486325222c192a9a3623c578a493a2f495013a4ed331ac479392a4428330bb1e454c8b0bb53c598c315e1529391315a2549f09993a514224c30fa2044796304913a2a64096315625c2195a08a898458c615e274a507f2cc27c4088f2360fcb19062a620c9991b3142545692613e5e85689329c10a5490524a5342744393d24a2ac408952b4629920820c63148908f20c29845b0a312bd8ba8a52b4505a309f2bc8992714d4cc5153d0c558c2f5110bd4942d6a0a0a5d82aa4a8505552744984487e56882952186b18c508b29c4bcbb335210a51761864a8792c644c918870c6236458b30fa1ec478d51562042bcc906b28454c4b84b96622c4bd1b2ae1122183fa2612118c578b34a423cbb27648c4bca2a025488d8ad1421ec2b48292e22c9304f9aa2b44288f12644c9097a14223c4a957116116b88930bb25c5e8ea26664c2186305a0ec249632f619ca592729222c548af1122048d8a508f2368084a9562aa908bb334d1)
(br 97
(k 9 27 0x19a10125c9509218c4288910a959490da51cc99631021244c91129a324318c10b64e8d503fa569389496a2ec02b2722ec9695e51c40a561769385a4a293b0ae58d2b414899930b625c9f15309d1262563f8c922625c9514223c1784189d0f62648920218c5a8bb46c0d63543187b10e54c5a93a0fc2c88514e09513a95a5258c9b88119a23cc9859a3610c2d95a0ad0f23f84a96a2bc4799308616c668ee0bb4ac514308772bc2185b12eb884f820c2549f3043689316a2749709746c2aa5a95a127304c90ad252274a48c525a494a29050a64ec978792cc2824bae60ad49c668a728a5c4968930c23b82251b4ac1ec1125c49f256a581309f16c2184a87667c27d2724a12b2755710519a1fc5688346c12b46c951dc1849484925a49c928c91b41124f92e15a4795e12629c4f8c112e46c5789592d12658c8d8af2221d45693a5d4104c528212b444928c54142524fa4e5da421121fc2364a41fd532422b86b09523c1dd050571e4a595e12a3188da5621c11e3f90a05715a1643588f20225ca58752bc93192192248d51492045349f0810ad4acbb0ad1ec5989388712a25c4987b284d1)
(br 104
(k 8 25 0xfa17c9312e12b4449c92f15e21c7113e4141ac959aa0d6918790ad2142aca905d1aa448498ee2566485592914546c579422ea898ac93725e4e4bc85b2e22ce1a8af0b52b4a484d28a4842287720a1854d0b51921743785a90a2b4559211166bc918af08644c3b88708725c49066aa648c4489f23d2f4cc9708651c298932c64449e83c94222c14c8f2462b45792726e1aa9485792b2ac58c6a92721c44415699a5e1d5690ab28a4bd1b05096a2e85352927a898a6929484bd)
(br 144
(k 8 26 0x67541089534a497a2740b52f4959634f4b6875444505852aa14e6484cc8d88f2149392b042a82a29371024f4c1019a222144b97f0ee674aa98a0c522c2f545085304b88a088a252ce9592fe1089e894a9a204a093e28a54c2159b31e29e5342e8792f2af88106a114214ad24e4dc9e87d17913e314a50ea08d90a2b5451a5890691415356b0ab0bd5bcb897f2e65ec9396726e304af955225410c51f414aa6ad6236568791111a43a8b55d428a24c9996b504a915528a2d4c288119a96846c8897d4ccb58811068289b89baa617a9e8a913d23c2292d28a46cb5a4a23628a53c408a91912942ad250bd2b5531515dc2942314e50425c9488f1332057314f4ac252a993e4dd2f)
(k 9 30 0x9785313ad498511e21c3b96d1334f429e17c57a5e57c1251d28e23c4cc1e49ea9a5acba899a220928d94f4ccbd91b2de20c568a914a29d2f06b2ac0dc4291e25e53c9e94b11e0dc2513313314caf02482486ea290ea98a593d24c29edba4627a2661b84382492e20c21c249012363584b0660922181b9262bd5315348c60ace2460ee3588709c8997a1531530528d6154a79061aa1422044907a50463046a283586612315e25ca5a8a0987714506e1285308724cbd19a4148987606e0890dc0d621c6126e24ca0821c6104aa59590971262aaa619c4cc7917523cbd13a41489ae214b1692365244793712ea285bd2f0d22ad2d0854945351114f19c236a98672d252c88a7a2ce65c52d4f47421ca7ae249cbd19a3145696a25e4149293923623c418b52da1a45089327a1f44f4771fc14523606e9e8b526628a559710ab21cacaa62e28892309744cbd13a1fc9c91607911e2961e4d522624cbd20a1fc4093e1aa29c5b0cd1822b4558a925a23682854a824744f49f1593541569e9332824746a89f20aaf97f17b5ac58c8d8d51635ad3911b51c19a9c91d48c152a297b2e697843831a7a1e4bf95f292564a391d0b5444978a2a4628a5788ea664b4bd13949d2b))))))))
(br 87
(br 113
(k 7 31 0x2b423d1b2da09c39847256504c393d0954e45b54b2ae0ee4c89292e12e47ad615c438929572d65bc3b8970baac824a4e61830d4d2ae13e9c92715921c52cb5a4ae2813914c9352c9589ca7659cbb855d3961cb788f0ee1a2438390de5ec9992712b46c54b4206b4e4939332ca5244ad1b2824749e82d44f95a1bc3b89709e214ce97111292afa2b24749990548c2b446cd11525d88d0992ac528670bdb0655c8d98a1322d4db)
(br 109
(k 9 34 0x1290a114a1d46991109794a1ec6991118224646829a7a1cc8f17a0fe5584786724d57023cb30662f432c430cb4046505291e668d329c55d2b24a11e49457272284429512664b4be9830298a51fc5089517a3452313d504214890ea10a48814cc11cc49577256404afaae28a0cab3823d4519a1c4c5a4a4043a8a71a652c671674ec57c4fca74a44a56b13a182193514ca97516a4944e5712ce1bc428448e62423a84795662c66c8e97154c04c6986eab844a5207b122598aba722f442859a7a538428c95dc2252b20297ae611e06091e4bd5711261c958ab1a2b98230861563387117a34c3047303b44413c7b2664a4304a2ace404538ee059a8a54c9485994e2f58922210c62493152166398b5111202474b999a43899088ade2d4224870874949c891a5210e19c6688917a51492ace09d54c4f87326610c4796f32c1dc889a611124a4989d0864ac3b84c84e9929989496a11e6685a9a65384ac891331dcc10bb90e558d613a1fc449a33062144c92513b1a299a4e24652ccb8bb87344448d8708e2228e98b2763266992f1115bc0c95049691d272112a294b0de1cc808918d15bccb16a12a274ba95509593a5a839a7e12d1113d2723b8a2893494256a98a2a0210d2f55c2144fccb0a615c3d90132e34c5e89325e23c9096f4a42243a91d09128a2f48e91e484aa852cbd494474a103132423c4e93225e4fc9285b2969e84c88219223a9ea2236e3b84b49d4ac284d329c5bc14b1fd6b2b64ed292424ac4f444a82474ab97516a4952704491e0ee224468e64a49384485b2a652c9f0770dc49982618474890c10c99221dc918d323c3989d0c91823aaae29a44464ace28a2a62ac4f4c92be48c90aae658478c929c274558775ac444558889964f8ab93f14e27e4e92110a334cc9410ce2a4499732465148715727e07f324ab31627c32ca749430c648c149c54c15c64aae29c4446723a504939454ad05)
(br 105
(k 8 22 0x99827cad1212a53b1324e4b795705d8329124fa5e1769491b0ad68c5388f0a90f62d429455c478972364989f2f43f8a7097255530951114847711b25e5d8569264444297f0f61268e9012f45a89f0ad1c466939142264c30978349761fc5648d8ea618a5047496aae25d532722543583b0ce13c930ad12615a4292714a4f8488a9092294cb34446c29c4a49291b30c4989ca92236548939334ec444cd068a5e65ace0b7a8a9d9210fe4cc9f132378658194cb24a18927d210bd55c6709f54c2be8891e0852b45a9890d65248284999a40457132242538338eebd83f83d84ba5e19c9393e46c3089914e23c2953b2cc2763789f22246ca9824d1155c344c30ee49d2b)
(br 101
(k 9 35 0x49c655ac9c91b614aa8a593d0cd091182328410872945089909f27a4e9662962e21ccaa9862eca754c13a9e8f613d4fcb794b0ce55c2b88f23610cc196753c25c488a7a7e9d82143daa6998a90c31bcaf84a89b8a91224444789d28a53c5d91b2aa20a52966266358a983a07f30c4109f4fd49043aa65582d64f4aa9450964ec52a7e2b227e9e9752ce2942baa64f99f2361ec2187320257cc19050a54bc8e91216624e2585da221a42e8a51921ec378470ce14c448ab20c13e4b95712a20cc186f2be2cc5388722c2e214953105028a9f96f6243785227454cc30c3524b313f1ad8526622523186274978490ae9b8270e646c9995f30e5dcab93b24e4b41664399220c4b88912923657c2b86925e1cc3a896174378a52460fe458529762a421c6709f4042747b14e56811215322453444a696b25a4f9850ad2cc418a9a9e1251949b95729ea28a992d29a49cd9a521663788f2361cc09692552c9727c4794f0e61ec14a4f83495a254870bb46cab9334bc0490f655c895644e85d0ad5f42b43da2213a598a723623c254569226185ed292221945d8a5152494a293b09f4cc3691b4f421c9b95724e4cc6182c95a18a514528692761e44288f1064e88288229cc904f53314c8d95711e21ca78831862a25fc950431fc3995627649c8b48404a4531fc2b89154c9f10548c0a6335531c348c458598ad2ec5285720222454d0521c27c2392f4cc5349188727e338438d649c26e2943d8ca55c4449d2de49c9f865c438a615cbb96f24e9490125c4cc2cc4892e9d85d92313f1946f13f0bb13a5991e12e404938672461bc118872724a44782b0fe62425dab2ac48c4313346c4cc7307f13e2448e8ab159174be92310a27e4791b04b2742551109d404274c91112ce9089f98724e5bcc187b09e15c6b0a293a444b31231921bc3991b2fa44449d6f03892a48c9d87b564ad09528a1aca130cd1)
(br 93
(k 9 27 0x5e8770ab2fa4145d12732496986564bd91e2942f46f0732a4236a986f0ee41855a660bd21c4b9262d68e85cd2f19c5d4a9a4611e24619226e47844a429788ea7a23ab39272664fc9491b2f52516711e49c4188d8ee29c919162521949f0a9a8a9588d847a5e9c8b58978c924624c8f24a27c7104848290e649392924b421cbd19a4fc9389713a0ee53c68a4659830c850ea27c2146f133344345710855ec4bc671061224985ea461a22d85ea561fc458244bd0ce48c4188b0b64384794e14a16c489332cc4bc398a52562442f4388d130c998cd03589727c9d0d117a334529562ee41852a3619c1c44f86f0ce414b311625e53a4288830c958bea8a2945993315348c19c9310e5e905087126668a68328c3244499112662528d86705a1c423c7324e0ca4b8a134430c2e843a4625e5293908733404a488a134448c9fa021862943295520a1d49f9250e24e466ab211e2f45648d14a25c5386712c490b308a4e824443a5e46caa90513a4e45095206524c8b2b42ac3b85591b16f2b261837af611e498929654fca597a26633890812d6b091444892ce2a43387319224c9f12f0c327d2b0a91229184b89322c53445890a524cd2712308f30ca71110972924fc278de324488831162a4498cd14e49c8d88f2ccc1)
(br 104
(k 8 20 0xa98488e64fa6e5bc248fe1ec4bc8f14d4fc508918aa8a121cbe93a28a48c2ea5a5684a410c7f0ba2843d8870b6568ee10a1cc5545b5dc55c4a97726e4bc80a3610e59c9794b1ac23a979012ce21ca589f27e4ac8904f1664ac4dcafa365ac1389f10e2d654c4315716c2521d4b395f2561ec8d95aa58a6aee4ec9304e85723c970ad20a5c416630a9a1649594913e4f44ac8912e5d45e91d0ee19a126b395314246c9d92129252c9c92b10e25c4f92a888254aa9650ea948892724ec8e92b29240527)
(br 94
(k 7 24 0x11d13b24d5352c52d2f049444c38ab15728a8d824b1a06eb884b4930852b4bb98d236478a590611e46cbb8ad55c97aa62344182f1660950f2a992f0ea2a64194e4dd6f04925c11e8e8ad1b42ad2707512a25c3088508eaaeb591b52446c514959110d24b4ad0894944ba4212a5a84a8438761e449927296236958b32440b3b2652c892b446d2b2ae25c93844a762a6539234fc5c44ac8531425c2542b8794dc438c524e2ac3989327c53501)
(k 9 30 0x5bd6b19a4a49d94b2362ae4151b5ace295f1116cc539272824a52b1115944a58d0128932225693b5342be9585714e6097f28a256d0888a3a48c10e9493b28249c5389d1829c84adb510527a534a2879246b393729625d2f1454045544fc949554ac938aaa6e24255ab202ba2249d2b29aa488d92f24e1e4558750da4c85355330e49c8092d306324ba93913d14d2b49392b1824e45bd490ad05c4c84f54d02b4e44888895615a328c11112d49d8c54fc8ead6090a222656f10e25d2f0244c131a2225a8a659c64b264f85389794d2b470d1123c64c329831835ad250f613e13e334468c91261841d89921ca288f13a126bb84e9ab28a5bcc995b2962b84a4875cc19a4992e12a6289194e1dc46ca0b2e12e9d84c83a8478970e6368c5029a3a544a295925452d294f44e9712de27a31491a5e0a115d1b0478c95cc3d99713a1924c911236182352649113021cc668416146149f1941fc539572363b8ac8498871426689f2765144892f0592b2056c286109e0d221ccd25ea592d2de09c3b95aa984bc8889e9829c9050530ca8e84106523a4193b13d27c474329811ec61477202132aaa9209627e379830f6325271712aa4b4489452822a68296b09321c4449f12e0ad55d730ee20a648928ea31a0de8294512e24a64a362229d83fa5e091444c5092a7a53a422522ae1249792d2b448977142334b79010932ae4e4488a10de15ae1a361264c84c94e11a254c10a727446d274acb3))))))))
(br 141
(k 0 0 0x0)
(br 83
(br 109
(k 7 28 0xc90b61fca385eae64cd252de55c2b84910e458b329a30c629271012ac1266487513e5544194d2722cc4392718a30d3d1272441fc9913d10a11620c649472e6484cd27497823c90957252074bb9522245288524e698328d313a5c49089f10222c5e95525224444a22085444a38ab13a4fc668bd24e5a824e4296a274771111a6244a2840a5e102548bd2522d52b)
(br 105
(k 9 24 0x3046a89127251cab9051291222a42ec32c4154924e4f9472ae9e8a49aa176b883053d1bcb310a10a10a659122163b8cd1471aa67cd495714a3343585d10a5a8608d524c55d7315a28e6a929304508bb2be13b4bd531391dc1aa9795225e5688b09915c28e2d94b079154b50979824092717f58c49849aae10555c21494a5e1666a86a97616a3549495220abf92d24e858cd4ac41427c30427c9517b2a697a7a2a427d7119a598598de20a448932e62b48f1571635fcc309314b1125684494a55c468810cb4b44ed3d25604d3044ec8f15925a2ae0e6929330ee2d48893b1164ac932b459d630a52ec468bb8bb8a913c3b92b27d530ab92a6182ec204cb514cc92d24a102608a58bb1864f8478cb2cc4ad8f19a15a5484fa22978938ad0ea234ac89329621625422545282af8830cb54c505a725a15a9d8a69861769782b52f4ac514a94a454c5fc88a76182978cd11a2cc9684a98625e5d93d25215a2046687712a2a496ac650430d574dd21)
(br 101
(k 9 27 0xe620a9088893e30c2a45d0a99763185d8f220a3549f90e13354c8e94112e10cc193b1862f57d07924c2ed2322c4492727e10cc98649260caa6983156304918c30792cc2ec97121112828488893544fc67d492d21fc648c520a4848709f4443249d1494e41371662a4b7976a99672424e4bb93b34660cc38c3246978449391922f44393f55d85019527304458932461d4828c91274744e95525427259875126474aa9012662a4cd0a49662f4acaa6216a698f09f444bb04b25c2cc6f0f628a176a9a5e60c9c84305d93e9989991624a938c493313e4155f0a49529d8459391124fc930b31332f4ab037a3a554448bb3342c6858a531e13e42c3188714aa9885b061529d83292633521048ac6224668c909747425cbd30d3d05d97a57c2ec1fc4a8e625c52a421ec1998329610c4593307309e18c4848b23a42c439261764cd2f04598154ca292915c4bcd51052ac2a49f0c108127622c732741164dc97a421fc4e8ab10e6684584b48c1246698619a42c9f9752ae24a548d52722ed270d5404ad)
(k 9 32 0x12109798614513c2ac4852f08321c8e87e56897b5203f2b6a9b0a0929564bc8e947246568ce25eb4890a920f219c97a2218664d3d2ca10e5a97a2cc64af630c8098f28e22c599050b32421ccac86f4f48894104f986448c288931e50488ae249c488929422742cc24a599212229e9922462a420c8111656854c27888ad2514bd0b22a4a092711627c5989d20aa488592d296564a295b0fe48c548731922b459a7e4784e8978a29860ac9388b266274ad4ac2b2091a8a5ed534bc5cd4712f52c5ec91969524938c2a821734bd1d12d6a450452c5d4f4484a293d15348d3712310e5f4ac8b529261c93947534214c39472964cc21569444bd5d49c84892531448c48ca98a51114ac21c890fc1583b828966444528bd0bb8c6918598de326b9897185256c3854d235bc558448b327c4acc302da9299a5e0895246184497a4785e895a4649c619051565686186721648c2fe4cc9194b0fc158672cc2ea7e6a976264ab8398ab0bd05697a244bb12f1944852714b5fcc316a16c2f44e8810a58a4a7e484b992e618ab2cc48493848a7e5548e85b27232456aae06f15690890a5e3389795712a25e5ea562421024783a92a1bc12b30cbb13a55c4aa5e102218619063544c8618b32ac338fe1530bd30c9c97658c4c8951534fc938ee0de548a38d39564585e8978de22c959372a64fc59a6616611e3989097a9d82f4a49762cd2309517a0fc908ae176176274650b62a45e8b51320ca3f87710a22422416c5987f3064ed850ee908598ce27a45819d3d4cc2966197f28a5ecb19390c34fcc9947073132204b31164ec93a5625e4a89395a20c9f1266084789389c92e4a9250ba2b4242398b312123c448631865d89096f192444529670c62ac2e8672ae4cc4492b1822b52f0c11163b8991526683f89712b55c7b))))
(br 105
(k 9 36 0xd11020fe5090511a53c658950d104b4844988104921442c4702793925e3f91329e124b5276568204b32942cc42a9226410224c9720a166979653265bcc084d22657c9d88529219c5a9393040e690aee1a26183c8952f4344568c32c625ea98bd51c3444452128e53c828852de26ea491e15a2223f9052724bc269133541212ccad326194898909960b344c828913442f93b2ee23ca387918628e484568672f4570a397a2849c8671a2524a909c92a2cc89a021474bc619b611124c52d2f4ac304a49251aa51c494a920a4ac42939079344898499b616a808530ae2cc770aaa4236c8289ba4a24a4286d92526e158888db5bc4c8cb07f19620a3d8264971e46d89528ea98948b51b69c89b98629248453090a6e0fe9485f2ee44c9d8569862425e9054bc52c68839a5e4e4909872ee1dc8f0971550c61ec9b8b50f244c7f3542f5011d44a527056a42484458835643f8910ad18c3883c8ce14c898690de2544bc852162a661890afa4b87712949c4987b12123c2aa2787b1252226087d0ea1dc488790ca254550929453544993d0f632c2a88f2aaa486aa0a18615265902097a9658c899272f54713212650852d2f4ac2526092f36c32c8887b0e25546d85520a2044a9a21965291212e4dc5149484490225e548a516a9092b097354238608ee1829394710a10a082948a90653446197523a4e4a392b0bfaa64449c9aa49c1946a87f04e1c4599270ce928771e425c1124b87d1453045089e30ca384724e1dc42a9224e35419d2f1823988e95327a4bc57d2124e5248f0b3256444be94914a25e25cd519649c68a0a25e4449c9472665bc6a97144cbb)
(br 93
(br 113
(k 4 9 0x1051e4b50fe284b493327a48462887)
(br 106
(k 8 21 0x998b518c408aca262ac63c6f152059ace495592f42cc870d144439a5e49c4e56314a24e2cd2b12b326524afad6087524b899720a1ac3b9870b60d123d6324e24e958a91122ac48a8e2ee64c4dd3324c2cc44cc54fc4b4948b516619623c889a210e97849b265dc4142d54b4dc64c77113282444b597725e2f57b1132eea78a694511e494b5a7e12e41497ade25e52c2f9052821cc345774cc95aa6282414675450fe58ca38870e20d110e1949110259d4b0914ac6089d12f31414ca4a7e17a5a88e949226204414d149cc3)
(k 9 27 0x1370c912610e415491dc8991e25ca38c5047524a99861fcc389492e41444cc514a27443867102448979210bd54c4e9411929e8978e2292296a985b2422d41997b0ce61cd10259a2274b191308754cb31974cc23c99a4e07365c828c28cab38619974fc5c4a9a9e1523453925610e4a4af83253d153614508a50e62d49f89e98a9b8439b529e2cc4492b65c21c97b0e11e1cc958d641454c5e9130ce4fc2acc5126a383893a2c61cd49075047a7a4848e86b15f4a41f4ab0e65a89eb0a5544752b20a6881c487226414448a111e1dc8107714927e42c2785a856478b68e2242a5847b2e20a68843a56056a383b93913a4a4a393d2a64ac43a5e1a22145e88f20a4acc392f0d613c5330d1104b047121222359860ee398a995207330cbd12517a4fd1306e2d63384dd534cc1ad2b1261c4474b31113140ee90823cc32a61c4998d651ca58b34bc1ac598851025243882e2264b8a4a7253c26e898a917a5242594f30e59c3994712605ea4a51d3727e5248f2724bc19cbf92f11e5992b186278828ac84ba2251c9986f03a24c892da16461873272112978978ca12e49c948550be0745144523a4dc3394730a1644996625628e59a9206710a448930e65e85595220890861a225148e864a8215357c88a0a226388c52724ac30c89a5e27e44d47038aa6598666084989d04a54b23aa99331635bd67272266888275535ac2754906b22621cb5aee09d25ca2a7e1532750506569c25a4944e94d27a0e2608484972243129486323a1ad4b54c999450ac8ca8296f4dc12e3043587f192a98429422a45286509724481089a6e4786711328a4cc34433882899a4a4bd214dcbb843a9212144d6f57c14c49b0e1294849ba4e26e4fc9e90529221c4a56328a5ec58c90a4e4bc59c10e5ac8886f5ec3b0560f2408438c62d6938532cc44c8f0a697b59cba89120a23ca292524c4fd8742ccb)))
(br 113
(k 4 9 0x2d625cc31b61326287b2663444388f)
(k 9 33 0x15309c8b588b27e5d49c8d12b42b44716b4044148909d23c6a8bd10615a0a49391325ccb16a17a9795205ea4a5485e9aa196428710b54e432cd10cb2742b4c90ae5348887728e23c2d92600fd3f2a65692b1fc49815a298bd25655435a7e8899314b27e1e4489451325246d8bd326928d525e284479860c30ee8892b09d1164942b93262823aa98db292484958d10cb2749b856a0a2d4a90ee534629114cc19649c8294716a4bc4b87710e2046a8892a4a504b9334943f8d12022746d889ad61126a829a5e1964188f11651c3b8870b1927314358bd15a354899331163443d88f25e5a9560ad056a7e49493ad6354c31111241c5931324bc688bd0f623c998672cc07713d4fc1589d2fe2042643b93d14cd796d30c4452b1aa294498499272b4b511e19c9987b1161874449992712e354d125e2f47304a51358d2730d6b2aa5141cd3b11e19c62a7e0fe2d97b29e1ec18690a96186bb89fb260ab30c9694520c4fc933060da24a2d64e89da6e5552113b5142d84956b0b5a4e9f84b92623cc32cc494a9121222998504618ab0ea4dc998c549ca2893222af89091322c4cd2f15516908122224ccb0e612e44945192a58851565ec1662424f4c795932c971372b447a7e15a54897a9e0889962ac54a7ebb861b4e26613c359132fe4bc448ad59c25c30cb32f62a4b396b25e1b88b54c4fc9d840a4e12e8591d0834444792f2d40991fc93a7e23c244891dc25c59a8e0b4a6e3328898620cc58d528a54c32d4b0ab53c4980e64aa7e40820a6607f2cc6707f12e548598ee0d64594725ea48b393b25222c6194f15613a2824146488d2164746247512a5985590662c6288b1521292cc99905216474418c332c5257f2ea29a448c1a4a9381dc628a929eb38890fea289391325e27e5594f51c4783f93f54cdb01bcab2522b2b488ea6620c5a94515951c224a91aa4b87319219c30c930932ccbd03f986354515334acc1))))))))
(br 147
(br 91
(br 113
(k 8 22 0x2bd5f4e4959a251d4929a4a4b294146ca190d09c95e4344b96328e52813ca114729e698772565a8688699422a82844196a23d2d0d308f20c524af26e4ac868a5a3a2ac85089141294990a523a928a89392522569295728258c4c8971662526d94328e6285a8c548c2945594b11e1fc4b84aa726a86293a2be20cbb88f1b648ca909695e354ad09e91b292495392964aca083d88da566651d28658c4ac534b527416c6d8491121e459d1b24a48c908de29c58c9728e6183b84b90a0ee4e88915a34434ca90852842bc5b16a0a31dc1d98f0393444b8a91fc30d2d089256a782f97718c21d2311e484bb)
(br 93
(br 134
(k 9 29 0xa196526653448caf24a52453460c9f133594a48811a223aa7894a5a1c866913242478519422425449989f04e2bc5ad7f1215bc4cc25d21106174438ab2262bc3d05b23cbd08e97a44c9694914f48ca597f02322c2f48e93ea3810e5ad295a45ad3725a524909a62de0de1fc892fe29421cd524a23c5594e0a54042b88f13a08c998d30e220c508c50632f2286b994f15644c918331062bd3314a2a44791b2f45249488f4844e8a31421aa40880a5a10a6291208910642825cbd0ec508b9a4a1342d8d30891423181d98a1525782a4448451925ea020fe274cb104102318a608912e5e8af16544c9685b08528450cc303b34c4cccb1c3226298214bd28c53ca18a329a495850bd23c1544b89d10a6284cc629121f46588f4845393e142022a662f83b192314438a322648cbd0891fc1fc2fa5a16c27c1c8a60c64185e91e6bc27ca751c60c2f5291492ca274b08a72de9995d2b2266a68c909d149165534b78832b25ac9297a23c2244e88f13e30c390da9735ec4789d13e968b9a4630617ac7b5e2f653a8e1292926ad4f112274b088f0fe29c6185ea2627c4756b01699928cb792314e30d2d1494cd0112918a908ee04b8c292d28c850ea2ea4388f0852bc2a8ab1425e8bf9a61fc54894a3a484668c93452f10126651d2b)
(k 9 33 0x28e63c3196f2f24dc4e8519824041dc872661969e83064b48091b26e53c7704e17c6094652c9e821ca32c65bc3a85190a318a6a863324b82f83b0c60fc830751463544295f02610a13844cbda92c19a32e64b4b593d24a46c9b90128cb796318225e17c1f9633465bc830d23baba10a092b48b0844d2f4a480852a7a4948e83f26e17ca304a52f23a4041bc8128c899aa1789e87723c12f57543224156584a19412ee5cc2ad3d37a9794b26e2c291a6608f29615cc698b0c62d95a2ce16caf2f418c50c2044188711e25c55847a3650ca5a5e5e83b8fe274628cd18614cb50a30892f45393d0fe1464089d11e1e4948c320a44c9f09992e29446c6a95214e2d9a326e2bc4792913e414d30698b52b248d491aa27c4f53319a1e48989d2524148b04f88910e2f54111614611222d412966a8a10d54949c89ea361065788d8fe106192354a909e9465e8cd16a5584e8b291b2721648526e5ac46ca11aa8283f83190a6189291b1aa4145247f25a13ea597f29e334c18c311d22cac9029582866095d4a4618d32fa54453d2f0c2a9e246aa91d2ea33a1a42098d2f22d68e95d2ea41499a8634ccb0af4f44f4ce97a15550c7517d2d42ad2b1335244a4998919962f5371511232d630c5752f14e949052561829e98a26e2ad254842a450c1c9632a221c04d3d2d43a8c92ba94937266046a489795e0ea9188928e5d459ca894735408ca960caa91d0458949424cc3793727ac195a23c35429232491879202474a193d12e27c5743b28c4a4a11120b54a48315a0815245088315a4a45b2262bd2f0832464782492f097204ba8d511e348355290f41468ea6e12f354b29754ccbd08f0721025758312e5545088b15e5589b8b5252555210a1072828534a58874a4aa8b389f5242d8a92ba414909a62863545e8a14ac28c51c5a4772024e4549b14bc8e88f33e6349e8d30a1414474b50bd22c5252b46cd1))
(br 105
(k 8 19 0x30c4f84f9b620a6a8408d224a9089d94e535671672f496840aba5ac4845a95a2c2a384fa3a4e46aa5228e2525391d27297818c268a52044484fa5628ea095f26e28eaa9215244845a4908992ae4491e1124acab99b2925344a4db0b9a669d94f2d65fc20d2f11e60d0d13312a578a3a3610212a2154115705b5048f14155455ca48a34744dd3308e9752545d4a9322284a78abad659cae98325a44caca1a0a314ea18cb26651c9c8ad4a44a42554109217a518ad23a6a8a48a329e4cc9d94709555c969391aa554b39292d501)
(br 109
(k 9 35 0x304a72aa294a192d24a484a494f2a24f44b91316628cc693e66ca39631022645483399a4e4254ab06709512e6084d03b8feaa84cc7735e66ca18c327242894afe2caa78999460ea3352d13927a828a105fc890ea618a12665784f4b32942722aac695e224cd92f2fe13ea78550cd13e22ca504f8c32bd051393362596332c2c2a390d0ea538a389993e29c598a11392544e50529e5493a19a2bc5913d055565304a4957132294669122848300d260aca63c4094727612a3a8cb242948a125a55ca48cd474304b50c10b34e4a092f14213e2421dcc331a32c0aa25e9c9960fa608908a358c9d0854b430ca116f295291292d455827ca929c4845495112a16c969492ae264528a127228c5a9060c32c6534ba90512a494658a11564488129255d1d09c93a66b0a0773048281fd332142d8af14215ca88a516a62c2244093320a6692523a4352b02ca44a522ca57947474d29952ea494918a52262cc2248316a4ac0755852f28cbd0a914a554b19473441854b4af97f28e25d652660a7ac2c296a12a5092b06f334908a1a922f46589caae05a9464e894ade29c668c32fe55d3b12d48c18233a0a49416a9e88929e252609132464cc4a4a30b22723a8539062f4909254bc15d1d092a8e474d487731a05a9988ea564844755112d48cc289693b4a50d03f87d1dc4291d10e0aa9824947722c1dca727a25219c9514a32c5e8a10a314f474890cb25c29cb797f27420a504b597724a3b8692fe2f45093b06e2952b2acc5)
(k 9 32 0x8691d09d15e434a694f2ee4bc2bd250a75849c8979770eaa4a661529e84a52120a5949eac61292bc3148b21a594b08b5a7a1d49c89f1335254310d2c65944f93d57427c4088f236434830a19232ea4952133246c868c6056a524ea260fe2b4b304594e434bd04bc2d9432c657cb292d23a48c6b0a91fd492aa574898a4ad225eac8b314e21d0102cc0d4a9404a192529a12f2a539524209630a91328e83b92a2e6908909014f418a90a9e13a46c890af2fa5699a1922562d49f0ec4f93928632c9686312b1dcac9bf23a5349188ea029b84acc51244848133215e4b56506f2cc9785949ca562cd490810a595e4eac22de2cc8f04a8cd4ac47a363541062de4f95e60cb98c914615e97963166205290b31aaa389d890834a564e982102274524cd0b61814f52111e35494879202538579470cd40411e2993a2024483b96129c27657a565344ec959821b425450c4f95e2cc2795114e1dc9b84aa9a6344b93b08918a29cb994651d290aa8c54a521434c302364a49530c418c90af59c4f89490a4cd011662ac458b39520812948ea921528686689710227c3c8c92ea4349694d20a2844287f60c33265a4251c958a317a2d4d1)))))
(br 83
(br 113
(k 5 24 0x9295e5943287712e6188111a2cc4e89914a3544a8a927628c858b50f610e918ab0ad4844e4db)
(br 109
(k 8 28 0x15527a4144a99b142224cb0b25fc8e84ccc51465f44a875061a5e868af16615c1d4cb0af474cd13e19a2ba9e9921961922942252f0ba1649091d25a3a8854a42744a47509d324668c51322081494e4af0fa21c4289909d2442749711258c3190b18a27ccb194166324ba89ea0a2142e89912228ccb2a40fe51a5618a4cd251292f42749e85f15e27c2096f19a194b509796a05187d2521ecb5474ae85f4bc6496f27e5e92b12227c3487f09299227ca18bd2ba48c5195532c828a513ab088921a30c810a3a5e55495861a7262cbe86513e5bc929a60991961bc4392127e48cc50c62d4598bd1922444589f252224ab)
(br 105
(k 7 22 0x9f5849c9252ae28d2b0969aa9788f08f33427ccb0b08479661553046f5242e83b91a548a3a5a555491422243b8cb0ba216528478de2b6be8b0abe4046690e18208521cd506f23c5087710b32cbb1572b4948a688ea5e908b08859aa23cc312926655c4a8979124aca884498640427c77133196afa1a176095434c306f2ccaf)
(br 101
(k 9 30 0x166aa96529a494ba95920a25c4aa16176258c12ae04781ea48991fc2469f83312e3043f2864cc11e318bd03a9824953f11627a4a9462162b8858474bd17314a18a91885952a48a493a366c597624660842cc168c10e5ea8610e94859a661924aa5e11e2922f49b89d12e5a428cb3092859570ae2921f8a52669d96f1630732a428c8708622c99abe17a42cc307f15d2f47b03b8a95245299a10e2026192914a174af95e10b10e2ec5293b5f44ec5f27e50c1ed6f25e3148e8409862164dd3d15512f204618bd1925749b93d27642c628a54a430d750c927a30c4392f10a3345d90523c4dd254841122cc62885304474bd15a4e4508279222944146693a0ce4a8872ac17f5bd210c54fccd98f0b32ec5289493f36668c528d511e2743ca5e0f2bb89292157c1aa5da8620a4286084a46728630cada421e452859a5e198324999824bcbd097a4257c40899a76548978890ee64cb189915a1ec428951864cc3f8b60bb4cc8b27c48c244872a2314219632661a43f831a7619c398c10c116621cac8f620210d5f11d3344b86695630c6246195e2542ae8e83fa025ecaa96327e4cc334ab10e0953049f09fa4621cbb1dd0d)
(k 9 30 0x8e84a93d2b4479572aa1fc488a115527a9097d0a1494648990bd242599391391662b4174bd15d6d42f5992aa5f46a84126e2242b4408d625482823cbd4840fe4749ca5e1ac4a92121427c2553d1661ec8283da423b8555214a4484b08254bd342948d5132518244b317a5784484912f4949d85d122122224a330a4850d3042aa2cc224bd14327c4a84a95e60860a1a30627c9da723552b04a89da5e2ccc120a13ebe832a4612925440a4225686857cc13242545b03795e518a127432460897897b2e544bf87b11e50c959854349089590d10d51c258ab2543145988f0a351d6109548c4dcad2fa668ad88597f494948a395d292a18618bd21613a559821524ad3916623a3c86099a13e30c50a0a08f1868ea1a15a9184385e88730c2e843a162ac3b92335428408f524a394d4b50b10a4f45685b17a56c3b8534c128e4f49490518a2b44b55b0bd62ca19254fc304928d52164ac54abe51850c92a9228c3b8ad0869122f2569252f52109f0a94b42a451c918892661a4608214a308521ca68492d22445a9026a96f14a3144e8428c127c21cc30b362c2fe6a8ba335491434a427ca11252ac294af0d491e2a2a186a8ee4fc5997930a2945790127add8b62023495b14259c92892a6630448c23cc30d521c998c528c08f5854924611e5596a29a5745791d266ea828d7523a2d499b6a08f174518a530e2928589f62c24a324528651121e42d8af10ab088f20c574c796727a2d4ac933192295292f414a156ba98b23a4cc4197a6746695a13e62c2ad2517930410ab79232ba2954931a28d210cd14730430d8f29618c649230ea284087594535971dcac98528652c5ec929865186193e2f61948f0c34fc274668518852f460a5a0ee524618c909d284a594313e628608c50ea2846686713a234a589f11e5985e94a2d216c5a4bd9861cc3b95b0fe1522f5230bd4cc2a45e93305e518519666a85e88f2bd0d4bcbb)))))
(br 113
(k 6 21 0x63c6f0d25f4928971b65944c84c96a618928ea2ac468a50b528c2b2295390851bcc515f15a5d84389915622c5997723c2b468a461234e4a493f28223ca592516a1ac5288d1468d8d3)
(br 93
(k 8 26 0x30cd1124ac90d2fa50482ad22741fcc914a2344fc8f13a9794923634c468a50ee4e42c92521c46c608831243b87113a2846695523ab4861a1a414ab0c31a22743c843468a5e3b9411562d21865ea7e08f4f5052442b44bcb297a4945644ea1ac686490a4389d0e2404418ab18a3043f8a52aa09c3c8cd20a918828bd069b52478b62363048290d4ac344699960d148c8b0c110e19c5698d13a1564791b19616c699520cb0c492246d2f25225c548ad0de19cb48a525643891b0627421ccd18216cb301ac869412245e8d130c4e98d1a62842d8b30f221a21c9b9050fe6593e0ea17a4290d12f2a49588b1662521865690e282be8a899230a4bcad9732925f49ba461869e84293e25e6286889f1665bc9e8d332c4bca5055afe4352508f19682a4212527a182c7a5e5f44bd5926e25e948868bd0f28e8d11434142ad2315a4ad33)
(br 128
(k 8 23 0xb52aa5bc6295927e27c9b92911625e10e52c61852a9214a948488a55644cc5191d27ccb9960ca13a628a53245251b11253d0d15a1861869192913d25a2952f0a55941d51d26e46c5a9a2266529592d65f44cd2910d334ae97527a6591b10d266264a89921a28e8b528222cab0a3132474a08ac98669861891929574a091d10a234aa8990a327c46d0d18a4fc5292a04b2662528684fa9252ccb05289e8cd2accb2d60d66888d142b985592e46cae8ad1922cc4a8872a42ea1493022d57548cc311a1a42585715927c184449560a3096618f62149993f192294bd13921a1868d8851394ec529334ac0955749598627c9d92f1564b4869492aa31421a25446cd115a4ac3d88d0fe4e4c310622c998b328c4c88514a4fc6f)
(br 105
(k 2 1 0x5689f)
(br 153
(k 7 24 0x2aa6087529e17a4b9210fe294a493d2ae284598b519a344488c92724945189d860a9a1d55518a50cbb8a327c928ba8c54bc2ac8309f1b68287f0ba18a50d5909d24491886ae629a1222ccc53242424e95a16f4bcaa8aaa5250c928c915a4149195926e505390db29e584688b321a25cb989115a26464a3a6592b)
(br 101
(k 8 24 0xa18429861e45493e1162422490629a329af13d2d614a3249da421b48283592a0f69184a8a09461949086d1926d93a14a0f66d9660b79b6bd95727648c82a7214d664a0836cb49214a4568c92765049193a494aaa7e0992b436cc90b213a4188602e94d484649392ca11251a5241492aa212a06190a28c59a5236c5cc65346414ab86d93920a5cd412742144aa464947f1390db5548d99515a488528ae9924ec4a9231468684a86889c9b66645ad551462aa44896b5e186ae8b0aaa6d92f142324459b11825cc569391ed2915f4145f5571221b65549c9570f64353b06548c929411d450c418c31a22845692d4745954904b13d25264859a3a1162e891aaa52427c9d0a31660f69194a19210a27c52a42242474b094f20a5fd375ac13ea192332e28c27cc309f25427d3f2922b65988e8ae2b6aaa761661168ea3604faf66353f4e44fc868c906509643456cc927c2482bade10c3f9392acc5)
(br 96
(k 6 17 0x11d4344298648caa986554bf93d246908968ca3148929a1b64fc918ad11e2a42f88b0ea3f86d94646c6493916a2cd29)
(br 183
(k 6 21 0x9513e5f44293a4bcbf9590850d148caa95917a59462a5243492862a3a25e2e8db30c5a84e99a13a478aa89f2b22945e91d256494b308f15a22c599920de3146d8d107b4a41b64e90a15a488b52a255cd89254e436c99)
(br 53
(k 7 25 0x28615a8e93d2ba535214a4a497d2c24e42869e8b524247442a561743d88f1b66184749597d1b6554c3434458a9021cad0d2174ba96520a1d4c311e0e44891d292434958ab344528244c315a5e8628ad3342f486a4a1b64c91b)
(k 9 27 0x334414c921a2d44283f12e2f49288d9552b49d2824143a92519213e6288d95524adb88692947453427c3f93a36ca490d12e1d462b361a2495570c54ac5342741fd1b11b6153d0ad4b4acb1a16636c958d10c2a5256a72584ad07660c3b97520a2928d862a3a12d4a54d19218a2ce9e88e27e324b59491a21fcab0949925344aa1a25c435254bc13a3252923c1295345e91d2b44f51b2925d4ab88698a41456ca690a5644f4b3894a3a524828ad91b4344ba5e25e4ed2512123d79023c9d24a518c197f37e3244b851a4a5052f1250c928c3795613aab86fca321abe8448951562cc5e94921a4ed4d12b07f3151b5945f456c9495a18ab08ada361292b4959551b6c289eab24344dc86a4a12913f4bc5e98a2b4828d12aa5349c89594d27255c9d2146148f544a189e89f2521dc519590c52245e90d12923c46d250ba36c2f1410aaab2948284db09cab64f8949a22c2958bd28c4a4770db55c325250bd25655c6dafa1b63d858492ab61fd0d0bd13d344919590ce4844a4db0f655c4fd4321abc88e827c9490528255ca6889214508b512a2f45fcdb28d6516617a0ad60d2913915a9e89c8ee1b6ab9250db1ec24651a1a18abe8b3544314919291a22b51b13d23c5704b1b64c98617d1921430f64e8b52aa2f486a522561fcc50ba36c15a5549ca52ac842a4a6186d9322a5ab0a325217a1fc28c97a4224abe9390a34ac4782b44893a214559052ae564b091d2566889492b18a8d827c564c9314a894d3365550d1ad2646d94330c2f4688890ba4346d9571834944a51b11653c2f09d12909f92b4f4948892424345e9462364a4ad0a32523247511b1741b49d8bd24255d7d0688a625c2385e2b246c7712936c4ec4ed59494c30274d12424349f95930c969250763f84ea5e13a478991162b8378a3236264289b125a5644388f2cd97))))))))))))
(br 151
(br 133
(k 0 0 0x0)
(br 87
(br 93
(br 104
(k 8 22 0x478972d2284274c32560ba9493d09e25c3492d2848288919a5b84a44ead28d9230971232740de429422366187127a1a54508f2ac4146482d93a5d48e92d1568884142dd1b256a283790e20a3a8a2ab20b6919110b714226c7f07f1944e95a11d2ce46c652b24ac4e49592d20246c8513d2d68288d92e1868692213f5445b8850e256c8885b9110de4fc8291b1a648cb795a30c1252b1560599964a4870ce444348ab1362dcc948428a2249fa364343a9292b21e4b28cd1922a44886513a9982cea29962666486f0ce50c698b70852842dca910d30c4f5051564f85bc4295b484242a89595249692b2224348093d0a9b0a1dc6191b15a2cc4183d25a9483a8b64cc21d2317527c55826c851921441246f06f1e45589f21a4dc9e891514bd)
(br 94
(k 9 27 0x48a46112cd98d5249289723c2446f09b945085225512b429d7309140454ca896127e6349596928a4055918d2425bca2a5a17346c8ea7a2469983798a28a10e244ad29446d65003546c6f5448509110a9192d27a2468096506f16c2b5332b215a48c5394a24662b1e11b0ea2145490123c9996732430c2e8a2a362369089ba464ccc10449861524393711a4846142341bc97514c38929864dd6b12126c21d8f085324565331333140b64848724a5148f15306f21432933295290c105b08529c488671512429b98d0914f44d8c514a248ad3360de30c9292e23a99a222ea1bc23cc3041ab690842a660de8d84b47730e4dc9593f1366352313319ca288d98a236528b3a028681ac970690ee15325c124c319210a918511ac2791e1bc9984398a19c1848d0e626e1bc2e9432661864b98211e5482e89120c494a52ac1840771bd7530a2cc2d96563c4d8330ce23c21d590a22aca285904291e16c4d99215a528628b311e2ac9104695a50c5389b12254c479822b82a64794f236106b38a2a520ea2782522434c34c851065685b09749420c3785b26e25c3c94a2ba2a6495454f423c438851523b844a4640425c2a4ab0971242ba6604a52150c1991b2244848310d4cc484850ee48c438c90d24dcc508315214c628ab0ea1a42a4850ae958214490ee16c3788325615c9b2dc0ea358510d21dc888a918216c558970ae1943988d06730c494608b71a61cc4d90a09e5986092221c9f)
(k 9 29 0xb704930c908508ce16c3086293a1063c8429961123f84292e10a4d85288324414c570c5234648619821cc3146685d1921944687112e11a998c12ac10a29850921111314489450a1524c30c52741e50d07724213c2b8230fe1e4949672864dccb05149d20a26614cba91124a1d521224508a55849d2224741993d2ea534890892848286904b214490b604e3f89b1923042b96e27a21a294a120a69860842825982628a109b4cc6986990d1e45289d0d63993e0909124dc3c81313e3242d8692dc328998ee1fc2dc830d32363389b13f48c4688d8c916e27cc10771cc2dcab2a40ee214618830f21c4608cd2dc46860a9a16c4e8910b71a4339b50ea2b62485727e25c8f0b991a274968d32b414a23c8094f1222250d32660c9582323648c1984788650c54844a222dc2b26585d11a25c3391111e4194b09f34c5690e0b984f26e63c8298234c66837a3616430891202468530f203b93e468d30a61c4668794445949984fa8a2225cc9118a648929422745486093f1422444789d2a64b46695a12221a1068d90125227a4784512e5643f87919a15c3994921c325111421bc5499613e338488658650922b49e8388ad57495830a920ca86865a022a41c46721c4e82b89d0ca134a48a106659c8d20a5296601f8770d24442794324665846a7a1044e90e2844d8890ba1964292b0872a4608c30ce2b4a7)))
(br 109
(k 9 41 0x4344685b84a96e584d29121d43c844a4a1fcb68a90ca56c29c8f0e628c298b319614e508b51a28e8b7b36574a7a5206196e1362ac3992d1521e43d88f0da164328c32425e8a10953444f8b314a2d52925c24a4c95d1424444799211e9c814a478bd16a1244c8a329c88a7a2ce07f1864796708626c5a93328a48451885112539230e62ad3f04c88f12a2d4448bd10aa28a31861d577010a59c892428e8451a2634598754a4bb93f13d3249c8b55442222dca0a7a4cc19d7f1332ba4b4ada865dc4a4528a929c5754907548c2dc325674342dd212742c2444928cd16a2f44b85729c6886593e2ac5b88923ab884452914e11124a648d119630466a66092a528e912252c48338732e26183252929248491aba3b82351d2526989281fc8f474c990d2a219a2144e9231865649094925a49475085224a599f13325cae971055a7a4b48e94f14a5153936eab80966589f1a62f460a6621a6484e8ae5745488511e21a8e84792e2664492115648829c57561444274324b794e94894a4a32654c4fc892de51551091ade3b84e9322de6082496e2ae5590d0891822754b0388bd1521cc4d8b5166949a65dd2b0a510d32629a56c30aabac22f69cade54411eb0a7e918baa860864b9650648862cc369854a4252658e6086b0a67d233264fca3094aca6184b8cb0974a44354d52c434ab0ba8890e2504a6a1a14a3994b11a2a4558a690d1925a4852b25449c86893915294821a218b34b4a695117a26c971495b5330a914a9e84285294d4a430a949a228c9f95712232446a8a08648c2853308f324398b3186334634a291a0265182348f11216c659292661c4668a11d51d0d28d1534598688bd2dca58a903f146434cd05ba9a5249e98b5d4435451294e49513d16f5142154b4ac214919ad30a23cb29b72a22ac5844b8772be2244d8672b24ac5b8c312d5945d54910d534a8ade2542ad390c3192a58a92d62c29f93d26501)
(br 153
(k 8 28 0x10a274ad841352504a997f13e4294b0c214ca1a1a1cc2dc584695210f220cac88e9124f869ace5449710d23a4a91b514a592d2da254ba9652b2544a790527a4945691d2e25488d95312e414a88ad23a2ad570b784b98f4049194b10655c314750fe09e5ba1a53c9e88915ae485050d15a2a4cd27209694a48d01222564435293725442756512a5d43a93d27212a8e89c9013242dc7f10155c829a212e3142f686a024e49291b2ae59ca8a92252202202ac92e3243f85293a44454d6f19a48caba7e20206f264a910d254a593929ccb13911b404ac8cd24a106628b50cb2548e8c12462b420cc912226c3f88d0ce598bd)
(br 43
(k 7 27 0x8690112127ca313725c28d490f621a91939051887156325010f65744b98713e54cd11015bc55d3d12310c2ac4389f50c2363b89092a398d332c1dca7099404628a32921949494a132b78d30fe25c908b512a26c4689113e2b44049d0c530421cd10ad13e26c4a89d1bcb30c52024e434c9f2924f44d8a32dc294bd0a713e21c668b51669593f)
(br 105
(k 6 22 0x445530ce4842496e9594f26e29c890731fc29c870ad66cad8cb16a2cc4ac5a8c34e5291225fcb8837a3a1523d83f93e06726e53c9d8a924229c5999b4ad0d)
(br 101
(k 9 28 0x2cc0c34fc5993a20c508c14a4929230c94842c86d2ae53cb891d0650194915bd0d1822844285993a1294fca490d26e20ca18b712e4f88689f4841464f956166398b5a3a6285989d46c19246d292ae48cb891d2a4192948a72b41469f87724a5c44894911e4dc9187308646c9e95714e4748909c98a052a425694f26e28c628ab23a949710c527c27c528a9272272628912921294f5112465c53f1734349504b9772fe4e844a6e14a4f4a18b31224397124661c5b95723a688b787b48c9d8971063b83f0961ccb99a306b2aca180de518eec79872f62464748d98621a0d66891b0a648cb710d08930c7f0430fe13c270618ee10c1dc6f2cc1231dd0d29c1dc16c5992e9f89f8a92ca15625c6f28a5acac8da1a22924fcac8b70cd55cc387f286868a70b99a29490e16e2de4b93e8081951d08692e12921c9d16e514a787f0a321a9b84e95a2a2a493e10a294568c93444fd3909f5c4ab8474b893e4e4689492ae53d6503592e8085b886202484404c915a4e46892523a36854c9d2025ccab87327e5486194e18a252539111a22b44e94f0a725cab8832cd4b)
(k 9 31 0x14b27e959372965344f89b89256d592723244dc9d0ad1944fd2516a23d290a763c274b70a75240b290e20c448711564e89b8de2543b8972b2948b7122414d111d55c4a4958ad0c25ac8e9660b793a958bd05eace9484a8bda525c4b48ca2d413a9493e2565994905f14e56cd292d24a3243b8bd2ce1944ac5a92514e16c648a336a9489e9669f84891e1a2224490ae8924b49ca968892316f13f2745bc9b8b710e26ea58d610aad9b50bd6944b8a716a9082dc9511d13e428c927e4b432a1a23a2ce146b288523a10a52c3991227e9285989d32429c9716a9485644e94eab9231d42751b15d08314e164ac8d159c3088f0b3053a225cc608b54ac648439a29489699a1668e8b8a4a13a4a4428cd13e5c446cad92913eb3a6e26ea59230995243249ba4209211b27567106494a496e0922645a8cd0ca23cb88c92722cc77095192868595292b25c48ea9a3f84a84f90e2443284927a46c145494850b593e5e453844477324488952469f8539112741fd1b09f1956709521a9b84fa960922745dc4183fa1a1344293e25251894a365449e96b0861e4b71671c34f5571290b722227ca5a5656c9f88726e55c53aa6222124d6a9210a2ba5bd6724a2ac5bc4e8922ce2185194e296338b79925cc4a50d16f2362564e96e634b8a4206d10a948f611a256694a30d2224a589f12230a8d9712f42440e23f95b12a888a72cc2428e91b27227c27d2521a2dc9731412a4a44e88d5bc669652924e45189911e0de2dd1b11b5c4918b3a5a16e48ca49591921cc969292caa684e89595a4f8379232f448ca708d929324a492d09548c3783596e21c51a1a1924dc9d92d04b524ab8a72e22f54b0b725d01)))))))
(br 93
(br 104
(br 94
(k 8 23 0x5146324620c1982d8810dc4390a1063384291e4d84f0f2154898909450de59c2086326e4a41d44f10e2048992e0c2a52404418c38ae4b4852962369987923a4f4a307908127a1f49685d1541a9132844cc8995d1454ac15c332d6226a988911e51c9e9491421e44cc7523a5d5650852a6404cd8790ea4ac5353d14d0f415c8f2ea5c4a484d84094611e69840a664dc53d531614051d04b8ae5452103d48c54d1309b29e292cca365a8908492665d49b84291e4f43a92b1420cc2e82289e44cad05196a4848987d12e5581444b891a9a2664086f0a344c439452142788911e10a4f828c850ba23c791651d48e83a94248455a1a05f1ac9b94313e48c2e87706329614417c9990627ca30831d417c8f0851022baa896525219c1a49708117c5d46f11e20c3a8968ba4d8278b544c50c0c64f82485d63d331755143b91311e44851956102568bd88515625c8091321cd5)
(k 9 34 0x852a618c4790510e4b87710226c558bf93928e44c8e879173094414752222221e4cd9232ea47482949614868a2a7a081214a391d28a2ad652840fe658ab31e3083a87210621c479aa0d228a4293324228c439490851468d8a29564f4569520a91065349c8ad10e47421d4507a52c38a524841c8428c2134a485685d072808548fa1652148989f09e484439a64f52d1052ea6688097103b9467044cc51a5223ab889e09e108ab11e266b78ccab25ac404a892d48c25c94906252b989b92928a2dee0851a925645cd235b41aa9697344c29226cd997108d1b11d2ca535530a489ea582849e97309f67c478be2b489887152544d303ea922ca1f45488f13e0c4ac8a322234ca484d4b4a887205d28a534b98750ee94951484b51a51771652e626ca985d0fa949231454dcb515110a8d84294543490887035aca6a84a56527aae86a95a2ac515050b53344a4435652a52b05952b29248c8994d0461749090a11e968aea221dc4386905a2045583909e1562a45249595d0924f45507a23cb492128a2141c8d341447432d7528a10e3b9652526a8750e233489023256575291526142290a1841e87131e1e4ba923236134348cb11e1742a90d2424748893d09e0aa3a88713e0e45584287d414c9))
(br 94
(br 47
(k 9 35 0x10d5cd331b72d251467d3329250c19aa62a626d3716910d4cc8902dac2418b9a421365184d8c5ae6b38a9a4610a5d41294514a2a48914e13c632d660cdb83314648c4188f2babb83190e0c628c62d6711e138318760a318c90b5207d133225611362144794327c48c61c44aa6c98584a49465a45a925106c28288851121844357309b4844f8ee30689834a75ccd9772a24b8a90a299831e4b8a518a155330971e44287d1335cc6307916cb589986612e3783194b50c2191324628c25cab1b720c4384d8ee57428c3b26e23d4f1012229e8a28374ac4ac28c771563244b8870b64dc4f8ce2a65dc5293327a10224a4a48918f14c9b8a2a7a5744cd2125c4846f08929e15c8309721c0dc33a56266899a603186e2d49b15d20c16a4d90e0771e4a1037266094a90372ac4781b8490ec33e4d8a10661ac4783b16c67ca70771362849e98b15620ca782d0ae06e1d86128c21a899773162d56713e12925a6acc192314f434a49330f2db8772864dcb9a420872a42d923242224558c50c20ea3589194e16a284630a71dc2253304927c11ec49332cec591313628c4f10114329221ced98f2965449b9c317748cb9b0e53cc58d34ac4dc5382d8a11dc4f8419461064d9332e62acc58cebd899840a7a12e574a487d50c4188f0a192927aa295d1560cc808831494cc89031a8663c9993648c4cc770a8b5290812e9992163ccfae624248ced95f02f1aa2ac3e88920cc99731a69580974346331e16c19a66c5818c852f627c0d92b2fe184278430ba64c648673961dcc585aa461f43c99b09720c69ace10a38e3188f0ea614648610ee10a2e99f1496a44045b1064849984a58728e4753d0834ac405230492861369093309b48c9eb6e19623c3313d34c4847954d6f)
(br 137
(k 5 16 0x4d89e26e1795327a124b395107723c1dd5d13309c06c3b13327c59c3312e12e69923)
(br 197
(k 5 16 0x51c8db122d4928d514a4081d14b25c25c9f2de04913c5493713e4488509f1e426d732561364188f)
(br 167
(k 8 23 0x2d94a2243080ec43a8a294a9083104294b50830925cc298ee0ee0dc23cc92845ec418230ee558319432464d816a48c2f19c548d500f23c790174d30ec418cb30650c3c81304626c2999f0b62d4c392e04d8ee1783708d8c648c8314d54c54c530412ac6983c86664d3305b1361bc3b8d511e54c1b86327c12b102018ee4dcd98d55ec670ea67ca188518301cdb83b24664c2ad33019d1b0bc9b13e2664b94603727d4b04a5435ec2d5890b520428cd506e1124f81b91e5944b8a987d10e25ca198334c2a64d8658ae2ad3306708925cbd88f52c4dc4d8cb10e0bc5684d0fa34c218c628a0ee9995348c4f)
(k 9 32 0x24234c2253314664c5253d13d2b459d7315d1974842792110451c772be5ac198a510632e8d851b86236d98a890148d9f2e626e9e813d7b0dc1dc5ed232e6295670538a526ecf85b246a98909232861ac4197323610644b261064781bca534c484bf9232b40bc9721c0bc50c519373264385b09e34c671af11b06e03a2f6c489e2b44486b027886a9891ace04e18c8302f34c1dc8f21c99b0e2f61a62acd587714e544808338de0de8d90e05e50a561330dc48c4389e61ccf87708f0ee8db8e27a2244bade24a05d18c298a285b1115fc9b9532ba408770ce0de5d4ae88908a4dcb29252523e8871066a813c351840922044f1a41f4251420de11b1246324628c3b88310e6282795a14614c75057294428428538872044b8830a61bc1b8138ce1061dca98ae10a19c0f8c60c61dc2e8a326e6a81f44912e16c568810815141e8a124a2784a48509e2526a9591b7524ae93d31e6085e05b48c48c853563b6c39690ae64c8d95310623651a560821f45083489e1dc5188310e144528752d409754d4316a48c8f26c18f204568c509b18f2d42a86118a2a426c971f43a879177224d58439961364789e10d26c418a32ee14e31973286d98518764acb5a962a2404a38691774cc3598327a4dc2244294750c478770f254c9f)))))
(br 134
(k 9 26 0x18214726c4849f23a42823c4187d14e428b609726c310a30ba21c174a09820ed4f07d1e413e429a6182564908428b61fc1d88f23a6684cc5b13c13e528a6252052a9e4f84f17c3588f10e30c208cd30a20c2985b0622c830d474ac18611d215654a4a0899a5a5d4205251655149b84293a5241242ca4090a5d49489d51ca116532444c25a1791d0824dcd50bc9aa4189690221c188790a625a4dc4392134c5088f059485304408a513e21c298fa1429589d19254825c2984f93a324668d5092a5244c1c48504635481584318a50a920c5388f10e6583884d08226ca48852420de518429823246598a29246c124a119a13e20c47887071214cb0a932444cc54042d625a2952d2ea2a59960d7b12d30ca691d0a344c51cc503f8c34b46294d2bab985ed9929e535231691245bccb0608a494a6a8c546c44c96aa61992a6a38cb514908528cb0cb664a98ab102335331710629124a49094d1521968094a13c8e88f2365b42d04b57b51c8096f1733148e9421331023345488710a0be5a44396b29ea3a5a25a808cb2ba28eac89697b2d2575530a74944054d08513e204c31873262eaa697735e29ca089f2d22e6bda9229a26642a2628253d2913315318660a3a08a0b42491d29a16c128a710244c3e8618ea294a159428a35e28ad0a8e18abb92910e494a7aca95847501282134668711822ea3a8c532477)
(k 8 33 0x1051ab2944a4a9a225245a8c119234c51ca0939274b09532be62c4d87f28a958c51454945951d11e0c66584482c90a948888cb32448418c82a225283147d14e23ca696a11e67ca78c134c8993e0cb91d4444a45a8712752116c13e428b51923346292322620c438d511e2ac4b8ad196348a495314a304648b546c2b288892a9253d330d30f206e214c320a3143f94229e1fd730cd16d29e949371a630415cc54b459494a021492048087f13a4453d1511aa4dc54414644a365cc20d4b0a534c5588f0fa49446cc11424f54913a4043546087f0fa4dd29092aca6482f94f2364dc8093d13a658558429aa9984754736653c439332029684dcbc9410d21dc2d89d30a6cc95a92266509731925bc5250110e91817ccb2522d49289d14f214608a799232eb98478d24ac43a4244ca9))))
(k 9 32 0x5bcad1863242741fc2786b2ee594a914a524318be2cc2947506e44c43a3608314a548529a24b8c31aa2550110d27c5596f2461dc4089d13e44c888991aa4945287515a254ae9964484aa8e2023392b086a0251817d3327251c4f8672ba4aca494e21a51d4b0b33042752109991b29a2952127a494b28d10ea2a6808a10c14343386494651c5391111b4ad2909c99651c2686913629c3b933202274254a319229646d2b0b319c948a514227cc51332f4274b516527250c26c4488893a628448d24ac5e87704283baaea397f2724ac9099a23a408598b609d0f61f44185912a224ac949434bc91d14f25c9c94d2de44d010d60c64ecbc93923a20c8083729c27551013ccb87f52c0f89728c669532d450c5195216a2753d09681dc3ab2a13cb695312d1fc25ca789509262975404ac99a52c44c672a251444c9f2224849289693b4a49e8428cd27a4043c8d11420894a49547448c25c9d22654844c9d16f1fcb507f17a404a71012264f5394cc25c514404c50c255c44d394cc1028693a10a9483353315c55c518d119c1644a51d30428c8095d1022545483f93a5ac9e9291a22845ea8e2724188e8c522416a2a51d25248c41ade13a958a72ac21aab8a3a264949086b0c6479b60528e24ecc79451529588da7a25c21ca129a4b4658369452562144a85f2be1ac3d93b1b65e8a684a92e1fcad1674cc2945ea4209f4ece6a6e27a12a2c29da5655ccf971292222276948a92e24082562d4a192554c8725a27ca485751c2cd3307f0924489484aa7a4e42cd2b28e55c3f840b3e6d84a89e9b66189495a1024ad2129c1122b4a91821d42488512e1b45a8c311d4842994f0872f46887f23c2762d221c59aca16c908bd4acbf97119a25d0d14744cd3))))
(br 113
(k 8 24 0xb50b5534d333e1e4574cf9464f52909552451c8e8578c28d88e91225252827cd350c2d49914f19d2bc51cc0a365649e98a09c95e8da4610546c8ea5615e908242c08d30da534a28bba964b49e95e46c3e8812c6264a3a4a0af4e4c488112e554a094d12a48c48c4b96a2566891b55c0ce8d93a1252421268d8d128a16c2484a8a129a25ca896a11b28499252578a292113e37855caf10c24246c474d12549495d1022cc5389912e3f85aa5a2364e94707f58cc309495e15e5e44e93d03d4844f91d2520e29685794215e219630b661861aba4cc4b84f2b4146a489d0794b4d51291aa4948d854d2b55c3f89695a48ca9)
(br 105
(k 9 26 0x2ee4ac5dd8f0d646c35440857366af8ad05715a5798312b13325a908a10da2a45e83f90a254574d512b494a68a192d2ba1dcd487f13b5acc08a117a27692a1a282152aa92d26652ccf983242ceb02444a32969d8a916a25c6199f25a32c17cd10a5aa68e8a1a4212b27cad12b21c2a46895e498b34a44f48e9630894843f8b323c2365ad2b1a223d3906886889d92a44c9f0bd2764783fa5a11e54a525c45994951cbf848486abe4e44f4a91965dca693b0c62762544a5211962429e93e1024851116f222a489489eabe4783196f0febf84fa8e0f21fc4c88711e2a4b329c15e24d5526653444d5d15d544b897f2725d48d8669212f251c9c8d10c28e945139052ad69095d4f4599492aea786885c4d14742944fa5644c15f4453d48423c90a3627a102999121020cd444d15bc27a6884497a23caf2ce57427a958a2a3a4cd4903c93e6a88989f392515410a2a7a5482f52527a534ae87f30e5143345aa42345510b5a82534bca1a0bd2245685e99623c2223f9a222653d87125434434958d12be14a8994213e484c107f29e4752d0a78a14ac348d15bc27c8691d2aa2a4af4a4bb057d492761fcb3a8223c9584cd134344089f1a24e4a99551694b410d2f468a9a2ba9d97d1521a2aa92d27a1529ca525142529e96a2a628a8d9811574ac5d9430af236b8885055ca492a2a4579a24ac248a70ae668a78aa9753345e93b30a3442a4a343412a8693e12a6aa3a0fe33455c792262ae9d8a32cd01)
(br 101
(k 8 27 0x52c2249993e0ec9d18a2528e95e296b1975082952ab8549561526492511e27a8d86299a19a40a424e42bcd10ea2f446c53c48425c9f2a4b389d2921d464939246998a48a7a666bc43a9613b25d6f18a49862857a6646c478972fe8689194e27a4842f52511144c54d4115f52429ea98d12926bd2d11d2ee8d8bb98f5bc54d6b11b57425c3785c52127cc516b4341423f9551520fe908a524a286ce8b5a1a9483f890ac62bd232ec46c1fd3318a18a8e8c92764a4378a711e27cb3)
(br 89
(k 4 6 0x335212743051b1322844f8a7)
(br 104
(k 8 26 0xa498320a484a294710a3244a44e46ad494f42ad2314933448d1308e91327a548ad414bb08d9762144a8a520a2a43f92958c4cca287f10e44c5e8ab2d24a45a9420cd0754f4aa96d19222623cad1422146a855a0a5c4bb1125a410a9093323a5d46686d17a5c44a8a516a2acaf0bb2264142ed1b27a2944a9675351102849096a30e5e88f15e1124755512961447486aea222828a9a9227247571149544a2976a5823c6a8889122923085b28a5bc4cd2109a5d84395e3342ec899474042225a8bd4f452a5a1870750f29e834a2648cb8844a0a0f2a289ea425d85a9752aa414528850925a4d98ab12a1b450d33444444578851562244a9493349b0af1ec2365795930654c4d8c912eab9712221c4308ab15d57c428948fe514918a28de292bf83c95209e4d8889924145dcaf94230cbb14a25410a4b4a187129a30c889764488899a55c5794609f1461246a8c9404428a128e52d3b)
(k 9 28 0x9d94d20a5045544ac4ea7a50cb591312127a5048e87524a4e49f136628d512b1246088f060d433521fc9f08895524a578c11aa574af93b4ad2904f92e3185192b58c29a9ea360c113a4ad291365248da1a04aa5227c4c95e24c18a4aa7258c478ee25210a1bc8d95728c8102bd3d23a46c3c92a23c3697f21a6688d90d51c19a3b94e1772aa888c324a324a29432d660a566287911227a51c9d2ea2942d45189d30659cd5272324a18a3ad64f81475252b27d0529a5045252313d04ac9f444be8ad14a18a9e98128248cb591d4852904f95309f4f4cc96929a4e4a4a222225599d2ce5c4a291b11151d5f1112525149190511127c8f111062a425b4c19672265649f15651cc08afa7a414a294d11148ca0aa20a72be5bc3789f354256999494b49488f1924f4569521333142524ac2d9391921d4548930ee4f93a48c4d8ad0852ac4795e29229291892a424b4b494557425227a8888f27c224c50ba504a694323628c91913284294628c12ea48cb594528e53c8d862951246a48d51491aa29ca29292a2284a925618a29a8ea4a2de3248116b30a96a1a090a3654cbc98733eae891af64349996f14d28e8e88e9332d4474790d552c51c28d412de23cac92151446c4cd8f2563053d0cfa822468695316a8988e88eb3a928a4a5a14767460d712ea46c9194f125179675592d2614be8b8ada2ac4b51d171534a4853c5304e5bc8d91d13e7242ad492429e84b5211254f44f8d53044f5134441335652b21a30652ca3246504b38a58d228ea193d1252965ed530a329e4b43496915e23c448850ba4f4c10ab26689827c6930e23cb5111485292f4bb08684354f28c4f8b523a5bc3c95515e4e4a293d02d97a2d4a92ec434b796327a4e4a492b4b44744b8b52544755708d92a5849c9332a644ca692d3343354712b4ed01)))))))))))),
(br 144
(br 131
(br 143
(br 86
(br 92
(k 8 28 0xb6967066134458d127e2c44092f2fa2fa0f66d9671a21fc4585390225c1b4274449525b4459392dc23cc30a90ca414a88b71164982a4892564e42b89309a1fc4593f2da152948d12340da2042a96d2a4bd09d08b4a49c8970b7504ba95117a5c4acb6aa29a914e1ed7127e5b4259272a65fc418690fe19e338af33625c5e8b118645c9486d93a1521164489d24c06d1eca99290d2548b51162748b88e9a86886da7249c458a8af620cac94b1d42dc4d4a729415ec09270a924e3087109319e468a518666cb189aa2e1fc29c8b1791864d49397a2b23a854a722c52506d8b524c5e8971a222c939590432754d)
(br 148
(k 8 28 0x9c92b30a504889894f48d9811555a45e43d2e6302b69530d2674038b1aaa8b12fa2f4c28a94f44099d0d25e5b518501f554c098731649dbf13956c9f9512b21262d44e84e88d09d1a4588810321fc39897614c08492b2a689c9171b64fc5e5b52da544ac98229e54ca08da2aa9782e8bd2be58c5045e97d2a464cc317923424cc106a14133c608c34aca689598111458cb519b0658cf62d5f25e9c8b9a4e15b2e60f8dfaf654cacaaaa2830c6793f18b45caaa72564bb8a92a64f436a6a1874f4ad92f27e504a688935e4d4a5)
(k 9 36 0x2eead97b1774d4a590b2aa68445c9a93a45c4a952104c198129642cbd9751416257d09aa8a2345aada14f5153d0a94acb184d4a788112a114895c4102bc8e231230cb18cd49433a53d4526adc96918914b1792a4be9672166d416ebfa4e6e4aa96d2f658c9fa8a4ccb492b41414a859695345e4b4a2226a514928bea2e4aca0abe30e59ca5a5e0bb9124f485905514b69a926a5a42746925e0a44912f0cf12e2dc6348f2e258c57912094da98507f494204710622f5591a212625423cdb1521fc468b715b4d4224810578a926a25d792b28b826895614b68225174f45915101457923c4e8950821c42244e90218256555159244112ac99a11a544491a2a289598d6245654d36a6a4c296d04b2b22f52516a5a59906d08133423cc119e1c4248668a266c5a9b70c21025051709a62452cb10b109ac089d3264f423c23c9313a2541cc66a2e1511cd5917a0a745cac88f19a2dc8114d1715556914522e66c578bd2b29291219a2ee0d26092603a334cf17a2ee4f4b70cd15133c2684927e57866a4a16e689520e6126a88a51962dc2a49d17a2bca792ea985346d8c31175149d13557cb893d0a54bc5895922216a3046689716e30c594e4031514b18b5266bc9b530a6744e8bea72272928a9ae21a2a693d0bfa6a2545c424cbf8db0cf6355316e2749a8592a249cafa8a13a9996925628a9c8a2ab213a5450517926a9784e905344a90a2a72388ca057aa623ca916e2feb493f2566342be9aa7226a9e852d0526aa68498fe25d1b)))
(br 149
(k 7 23 0x9333ca69723055f25e339390de58c938cd0e619e5787723627458822ccf1c45e81f4732222a4458bd14a534979630cf2bd531812a6204af9572a25649f94917229ca28cd25e4e4c30c30cd1525a8b10a9222604aa94d186499271722f50b0db1823f8a6953282444aa8a5b2a2e424d4524e106828db2be15e978979455ec4a4a08ee1724582bc951fcb7)
(k 9 26 0x1a524e0b74a44d4b164c1e41124b96e184688af5e452839a2214f25c9397f33a24cda9570fa4e84b8d2982a486092769c25c93afa2a65a8dc8b52faba89f92f2ea58cd39352824ccbeab222e4bcaca962b24fc9e9350d266845a4a36e6243a9170cf16e252619692fa5d59313d494ac8c0a9a116668c491752c2528597549c4a449d85312252a28a92ea2749520a4cc49c305412225345e53d0774d4a794b2f64cc979690a913d514ac8c9a5e24a9a8a4a822c69985799ea981fc5494b1861864baa667ca08af0ae49c3b8b12dc6940ec6d94528242c4b8b10ce3052718745c0eda725e0ce30c97953336c98c19262a5295544956320a674c095754cc195b10253ca594d3122a6a09692224bc999355c452c5553324e504a693515528a4bce4a92624b48a935e1957f20cc582045291129a52c3a8692d430ca70b524c3f9591123443445495e49c4b86199a32c1024f497925266504448c30ee254a70931bc254cd24e2746d88d3041124b8af2f4159304678e632c578a92c49114b1521829489d1625b44cd0524e534b90c10f623c604c346c1265cc234970af29d171411822c43d88324e1fd5f09324e6d87d06732c5cc4b8af0f64785782d4b120c20d411725b8a28679b69783a9860cd11e3a8c31b62dc1e94534420d1b0b710619c8d8b51622e64fc8b9632ae564aa92f29a334538b528a5f43998622ea492a16e12e5c88f0a736c3f8b50b54bc2d4c30b90ee2d4688c31264bc6d8cd2ea494b10c333c152afa3619e46c5058f0b75144a5170751945152f2924a91116430c23c498a92bc658db1822c4ac91124539)))
(br 113
(k 7 23 0x8e96e474b727204a5a88d2bc3188b1022a64e49327e17a564750b72e44e83c93917a3884bc938951165e8f618154c9cac61065ac7709707f2dd170bd25e3385caae0bd20d0b08f15e4885495709caae1d4b517263c3d89d13623ccf)
(br 133
(k 9 27 0x5642a8750fa22452a9e2ae304d71065549583f8c10de4a4a7abe21c1c45c9a21624887716a27e2a6a792923c2792612e6684f4958518a94fc4b8791061dc489b308f5dc4395513f2d49310d3344e92909e1fca70a295a2d4cf02e53f28a5741788f09e498cd19e49c8692930c27e4998d12e28c28a5a92512e274770cf2c46b85388b94b35c1a48f25628cc10cf1864fc518b61ae23c23c9314d4acb906721a49c9995319e30453afe047a964ac93b2a29c4b98528a414aa8cf0b11a51d09120a494bf91d256554688670c328c52892a485a8c30da9786b8a785f0ad4bca692e0ba4389498628a5197d31e0f22ea5492903d91e24cad0a9205550a3254434548872c45144793f2e411ec78db49428c23c930d22c4b503aa1a0d6948ad1722241849325652825686926bf86b94509514694847aa61465c8478a32b424ca50ad11e5486ba5eaf97a0a72d44488d19e23ca982d53d2b4574c117a27e4b8aa90d4bc4bd2512b25e4fcb19590de1fc4e87314e33c5694a27e5c8928438b55544fd6323aa588699a8886081f81cd451bc1bc930f65684f1062aa2f8a78ce28a29c4085f09215c398ee14e5183389724a1b43d94f0933047f0ad5fc2449796214643817d5317a5fc43a3a1521dc438a50872f48e92908720c33a1a1064e8498ad35ccb)
(br 148
(br 136
(k 7 22 0x64cac97b2c62bc4192e24caf8cf1175755529a4cc9f85545b8b930aae8c1186958aa849aa6234658d11866945ca7215a4e46515f15e615810da2ee29a6055d0a758c4e47b0b74cc4e48f09330c2753f25e5a82f5531552dc978b932a6146186d16a6b84e4cd9952f630d431172bca895d0fe33c545372664fd35)
(br 101
(k 7 20 0x14f14a4d53928a67c5558d2dc3989f94e30a4382bd332366b86b95566c9382244a96e5142dc9d2f628c5ec8727e1fc538ad4bc61493ac619c0be1fc930a961497a3a0d7254c112f23a35c4bd5532646cb19351263785692f35667c9395b14e64c6086f1264fc33ad62a653c4489315a504a48d728a29e8d858a7e15e4fd351832f6378a79674bd17)
(br 94
(k 8 20 0x8b93716250c35c529522b6a78a1a662d429a9a99726e56c6d8b528ac084385c95a1332bcd716a266ae86f1b61ae478ae8974dc8d926054926184a09ae9f89a85a9ae15e4b9860be5145a85b8b52bd2b18f0a92b4588db29e4fcc18b50b135c99a4e61c9510e23c5189b15e5a45495d0aa294d793f04786512a305975145a97b05491229451a569785b98326e4fc6194f30245c5a95b58c4ac54d172da56c579c911e46c9b98f25e49c45d6912a58cd797b0932d51d)
(br 87
(k 9 33 0x1772d44e51d0e26943a9592a6654be91730e2d4bd9772a66542288d2745184991e5642a44a8ba272589a51531255513929426656458aaa35c9b89ca36272d282b4a91249f99b0ad1b5350a08b118426a46d5311219cbb8419ae504cd8a9a56548308e24cc9f84aac62fa4d55d0388d25a854c6796e1ec3798322e8e89c85d15a272282a291d1624d4b719b4cc9f8eec08254184b726a66cad16a45c2b5630934749f867962b58ae91d30a544a09531a515b6d44e94133a2b42b65b97d5148e9636049fb122d659c398891ae16359d2b1534ccac8498d72a259d770ce50c9fa9a0aa5049f9632565b4328872ba272c797204b15a564ada8a474d28b532a126479350926182569f98658cbd98331e46c3b8b909509330d171451ec528a78478aa952604a6a86514a0850c8e92a224ca8bba6a126a2a362b61588bac65b8a6a66b982ba2187f11a21c588a932a174d292a194398a71394744e4b527e51429d5917229467a5e16323a1ecaa82793a5b93f0ee23456cc30ad24c23ca714a4b869433a9a0846b8b52aa515491370b70c31ad670c313cb182f0b74cc2d59717256c5ad3f09529d2709503aa724e83896a1065886d1522723f845ca9a721a4978b2139274490aca72c689ca9a6241fc4eac61064494514d5242a69c94d13920d2b0ce2aa2d454a3a0b524c5c91724e4bc528c32b4d106049533c548d71264fc32a54a5e0e23a8a6a92614554d11721266186d0d76750d)
(k 8 24 0x5341dca92dc4686093622e4b88d94629a478590c119c53c750b722e36c518754745552b09d4bc2742dd550b11a44904793a26c518b616e998a553ca99390c1a3a3f8a7b3e27235d8f2b62723784f15b25c164a491e2725282c98723625cad99f4d44d48e8c26546b83d5cc398a512e4349e99f1d450c8e9062ba5cd2b043ae6694c594d2b61fc95aaa0da9b93324c2865a82dc26a9cb26b98d71861c44198f26e4cc369262be1759f1494ad811530a910622c8b9532f661ca188f02faf658d2b0b66bc3f8390d26754925e5384d4a18da4ac3795506d45c9995a02725c8ad5cc8f3162e64e4a31532d4d396b31e1b43890d27a498a492b304b18b9a2e4bd3f0b103b2d4ce88d0da64ca28a914a554cf)))))
(br 103
(k 9 32 0x4741a8830fe5a9390b556c4e5170e20c22743489ea721e43892b1dc99827a1268b93711a54a3a4d49593308f274474697044d42e9332e44cc2b4cd22445c2a4932563792509557cac82b4959251b649a9a28657cac91725654c56ccd4144f5411532944f4b107b1392c4ac879186294448a71721a49b0474a913a204368a28d25b8c315b2e4236ad96a29a4e52b14a1262a4528911862d4a2a4a16a3389c89345d4905492659c8e8630924cc0ecb516226666856a0a2dca594d54446c4cc754e4a68912d62d45285d19a4d4274ad10619c3992a22e335890795e46054513d5242483ca3a5641124e4ad56c0c29c8cd16229c3c92526a20c449590da4ccbc8b212a2241c5331944741344d47319a1241bd7b2ce26a3295920a3721bd172b44754911d0892b4b70ad4ac5045049a95a554aca6628a56c10c93274a90a0a66106a691d0ea86854ca091d2a4419170b24acb91432661e49589a91b24a634ac963286534418cd2664ac8e87963ca494b544af1550d2474a8a5e26e0b94dcb193d2921e42c88714e19c418695dcae93309d4ac2fa5cb361029789b8ee2b69c8568b9474204910b526a6689794a0b72748b16312f4ad0d08115a4d8568b530c5ad1710d2bd11)
(k 9 30 0x15e29e8d96e1fc5dd3511b57c9292712b4dc9f815c8d92b63c4e91d2be618af8c327e53c669270de2255710d0ad4d5590a79266d94916915e0932bc6516e1fc3182485b9521e4ab8cd2722d46093a195274c307f15c32c4991614e6d8a492b2864dc0de30ca755c811574fc14a32d410f615c2bc7f1162041951d1b6c086586051754cc598f2ae0cb45d372b6a783b8a92724ad1b141292a6832cad15507b2bc2b91b0ea20cb71b62d4618590ad5c43c94d0af47492a6a2f445cc785915e32c950ea244958ad0922941dd350af0f64fc439529b8c08ad26a4e94d0a91821cd411b719626a625532b66aca694123a5dc3789babe25cbeb16049b6a28c56abe53c37aae07327e4a9350f253cc30ae27e45cad87b29e1243f8a996e4583b93f22e6d857c9322e5e85e8cb0bd47406f1acaf14625c3d8871866b95706ba2ea485a8af1fc9586ba7e2d25685c4a59690ee578cb2da534be9254e51b2c53d02a51d0fe35c3b941112304930af26a164af8830f24e48e96e26a8d849a8a2f48f09322e1269f8c30b536c2dc618811261e48b8492742d49fa922a6578bd4442744dccb4bc474498db1165c85f4a993a286868cb17a16205495e19c6f434529590af3442bc7f09d32d2f09d0fe9b9572222a64bc8112f12f4442e4bd18c256579110a082b5352e4469052bc164b113615e5a87f12221a1f8c110216e658409412f42b2579ae1962b857a920b76051105ca821ae9a88136e304a5aee26a5347754ccf86f24c0fe32d0d2a6538958bf857a0a5dc4089ca6aa989a9ae15c3186f46c24c0bd2bc932b415cd713553c2e49d16a304519c904baa6db8658c136e538cd1a51d4b192b4fd33))))))
(br 107
(br 133
(k 8 21 0x9793e0a917a408948bd0ea54c6905eaaebe9821fc12a348a697d2b44386097b1bc8f09d04144aabe29647895a8aab98227c8b9262921265fc5491322e5d44358f4ecc095517a5f5b30c129a968a689520a182498aaa8a434a9ab22523b82b49310e1ec958b12ce1fc24c9598227c1bc4993b45c5652f49411e27cbd16a2ec4994a14557cbf95727a1824e8ad33e21c3784497309d173514652b663d2f09d44c57c93097a1a9987f149312474ba94129a24c44a9e21a23c4f88128aa984bca53166045d2aa2b4a698b27a605270ee1fc4bcc0abe14acf9453265f4499532c6948b989d2fe61c4995345ccb0b511e4bc2e4a509e18c9e87712f434368978932f43049f1334a511)
(br 148
(br 136
(k 7 22 0x438b71265d8970f212d2ecae91225c4189b2943287315d4d44fcad11e5e8408aa1025c8388a72724ec568af0a723cb503d95357cad92b26623c9d91607b1361fc4788b2c6aa9173042f4c303996a4bc9c89717a272aa8a50b22bc3889b87914a4493e17a554770af08f1267143d95a28c4f84092e64c8695d25e6545c8710f23046d)
(k 9 42 0x868a78ae80aa964cca8a5e182c989d0b715a578870feaa8a59264fc4bd4512f5244bca4b1209528a2e9ad0ca52422c75117294bbb0a17a5a8a5a6a13d1268b945292e485158960445ca493e17a4345393330a2da434cb15a56c95b5e1822ba2d25cd4b1364ac999514bcb1897aee25ea98932fa21ab6886b2629e9e824d495146258105d2d49ab2a0a7ad25e4a994917361cb6a2e2faa29814740baaaa9666cdb98b332694ca98f2d28b85e98215ec38a1aa64dc2bd852fa5b4a882f4715742ed3511764cad92b2666045cc63d2f474d7852cc1aaa5144997d0955b49b9352b64cccb292286c4b3a24e32d1319508b893654ae9892be03cd78bd0864744b9824d4899861dc4bc4bd5521a62c4bd8930222ec29451264d52d0bd12f4b49f96d2fa0e2ae9853026743054919629c5a93d28a4d48e87f0ee24c5691e09f18229e4bcac96e2e4a48a992630c24cbd4345693516a51496a9a0af554658aa8ee30c9593723a2ba49860a7e1d45a94526a2b4a197728c26a498578af93e14aa986f2749f865a5e10e5c88f1461266085b96a2be2bc5c93f1fc22e5293516a5d816ebc89312a8b84f8f64ac4d8ad1765645cc898ee26a088578cb1645c9531822d4be94d146588c305aa2e5151d4e45142f465a5e54428c9516a1dc47432d490cb23c519770a94b4306a28b52f4b709d1d425e514cb0ee25e5e9830be54c5aace0892943d88f0ea45c5189b12a30a1c49d0ee2d4af0968af45c7f05a84b94a57860a9225ea692d17a5884a9861172953f059d4b45caeafa2869aa361626153b))
(k 9 36 0x27630c4f892a0a534a9861a360c62243c93f2a627c5395513a978a693556415b24a50c9393f2aa5e4a691d2f57516a29225e86a0a11b2dca903790d16e29c579054bca50cb16e2a45a8c115a5343b9432a2ac8872a44d97311e55cbd9812c64c43b9993165f4aa94327e4742d21dd5b26ea994d24a53c939594d430d131161534149babe5d82b48115e10e30cbd0ad0bd0ee308c12565b84096a22d110528a8a1a5053720a20a9d92645c13a1bd430ba8a553c5a92530e2a69a8a7ad211e9b87f0951e4b382bca50b12544d87b26a152ae85495a49460a2e14f45c45d534fd1b13f44c2749babe2a64dc9f0b10c1274d496925a62ca492610218150d5329c24a8b94f4ec4dc5685b858c57aa6528ad26a30cbb13e14e5aa229e85485cc9f8bb35a3042c4cb05aa62a98dcb1249c2bc5a97d13ac09490951965245da3a8b824c5691b45cc311e55ca685aa2244d3d0874bc9da7211746c5242922bd1b54c5ed5f2c65cc968af92614954d252b62be9b8a798622ebb853d8113a23c57c9f1865cc96a864ac57d271494fcaba7a414a684495f22ea08eba5e0a95453515b5649da8a05a95a8892d14a1c45788292628c3d93b11b2f45b88b22e5c82dc54ca5444548cb11d2a24a8a896216ea694113b2742949f27216ea183b89f27689827d532d429a86aaa0b944421a9da7e928528c153c29c9da4e17254d3501725e4a492d336cf95e474e49bf1021bcdb94d22257495aae4e49b8a346c0d24e89d9112042eda50a32a42dcbd1112e4294b12721772dc93833a9e2444b9391362957509547425453cb996e3045189d46c2dcb524a1551bcad05ba369a9594bd33)))
(br 103
(br 91
(br 139
(k 7 19 0x29e57b1e418ad28a54d29262604505570af1625d857a4a1552bc6914358c0929e835272a4857a5e3128891312526e9d8a795a53d4505f20c515630ad153282aa97228abe8bea6a5fc8993b17d4442bd371454f42e42e44495a92857a520752e422c9d1262553947c578772621e51b26e44cb18752aa524968b310622c9d89ea8a2e51d0830834b4e3)
(k 9 28 0x5554922268c5994b2722a28289495a22cc78771770af5ec999574ac23a86941252d3886926076c09452fa12f53c95aa62562928e92f1410b62e49294d5440daadabe282c083baee31e126a99331510eebd88ea565793501b4932721c456a9e23c9a8bb4a441497902129524959973022943c8ad2cc43495a228d82ec4993933e50492a665f4a694529650c29e97911272a48979054ad671252225049a8b928a25e29e56a3614a9482a51b2922a25aa3a2a65049a94b172514ab91d5fc4bd55256969630c993328a86a7608ea5a948c39354e48691b44c0934ac388b312e23cae9792b64751b30e58ca9967262494a187711b55ce30a0aae23a5792d1025549a8e32769e85554f141044a1a2944aab6578bb94524a2c45995a18323a57a7a1351125ac9ea36969590bb4bc474e317b31e9c89ea9215a4ac9a9312b25fca9955292a889e95b2a213d46d451125fc9295510e54c529596cc9d8a4a5258c8985dd2b0c09b61fcad0a56243b8a499a2aa9c89ea3a1025a85697616a49a229b894833a9a19a2a45053926a8d85a9062365d93704996a2745d88b1724dc528bb92e888a791152c53c5d9591065fc5895567c23689a4a15b236bbaae0d24dc4a9351525649c95728a11607c9c9251625147b336b184a9352e2a9816d4f0ce68cb38db16629c2585f24a20caaa5e292544ac8b927252c548b12a653ca092d28a9589a9452524dd3b03ba822d43894d0932543a9352724ec9787b12e58c419552bc19c5dc5c92f0b6568538962c43a85797612b2aa4c4afaee6cc9299f5f42bc2b90624c29e548af10652c7b0458f62e5634151f))
(br 86
(br 136
(k 8 22 0x9b0b923d7913e25c12e448b536c4885c8d21550ee4f896855444aee9b9b630c8589a8db4bc9d17941430c4d96946c2e452c8927a46d17071093205b905c8932d44b90513e45d9911726e26cb331225e26e23c9f1666348e95d23645c9a93d4e426a155371661a4c489f0ca414590b55641dc368554b5204c692b27216a5d85a97213b2bc5d8c32a21444089316a4e84fa5e1552d47109b2cc30c978b91022c9370ee4acaf99323e4e92f2da5349f93b30a2041a86d12e2ec6905ca6a32a52112184a506d13e5745d98916a3344899916623d25)
(br 143
(k 9 25 0x3262ed773764ecc3a5212f4a494ab22cec996d27e53c4e5572c62d4328348711124e93127aa28ac94f27e58c528891021d4a9aaa1451524bd394d51714f2261cc5392d14a24c1f9590ce54c5152f5d45149d95b29657cb492d2b2276a994d5fc1392a43887b45c358470da29440833a9a5c85485e42a5532e28b88b8d2684a895925e63c6d95b2be3994d26a112234498b114a5ca4a1762525986694e14e5483b8f60e64f89488915c3349703dae2634958b52aa53c9f895252295530a912e5c8928449722545d86725ebf827cdb2750b0a28db14a8592f12e5344488992f2e444c9d17712e9493530e24c9c8cd23c2049281289d2e4c28184a9a4a5489797d5a4514a9ab28285541292e47b2a44e8570da30c4bc9f14a2ee6d8bb0af2fe538b193b2a61b4b48751524a49689d2cc0ae3d8ee14e4093527a8b88f2ae9b89b8af29e5a5412a41d5530ae234588c308d2ec5299908d1864084b9451245145f5051a42052f0770d2504b31694ac1dd8d0a0a6e9c84c4955342a225caf8b52ae549250da19ca692b14a5c8be9852d22d4c394b2b64d4529394a51b)
(k 8 28 0x24a5c9171433326244089323a534a78b913f4acac84c48e96d29e9ea7265d57356172ce8a9aa22d69b88f2b605a945474588ee4aca994d20a152414959792fe9f87f06e6642a4bc9051665fc3f93d0b229e8e92a2d6338b90ae2942669c8b514a544449250934d42550509253d413365749a93d0e60cc469392a64dc25c9323a0423d95223a2343687b2e42b8672bc4dca79020cd2d21b4a995e2ae5483124a204a2a2e8d84fd4d1528591305153d1cc9b95d2969292b2fe4d4409632ae5495b23a274349592d22e44795f2a253c9f84fc3b28619c5389327a514aca9a4e499a7602591b5f41ed6711e57cc993f29a0eea884963cc093521644d2915111d46c9989f1b6204ac92908117285a5e1452a45c8b38aab2629c9da525043a94d27e36e959332625444fcab87728a4955b26a3129e8a687744c9b91d0545372ae53da91355a49489713d45c2e4750cd29492a3628244c44d2950d2d)))
(k 9 34 0x49a9a0a9255390921c49685484b46f2c4599361c64e43a9720a91dc5a92f15e1368b8b912c448810184b313e3aa3626c4386506a2994d1161145d92b1024a446c9594a1b44345505289f10e9492f0d625e8d84fa6e5a85549b524122388770fc4a4958521022c84a4b530c272528b52a20daba97229a0ea8691d25a2484d95123e8284f5372524e497859a3e9a85987708b2e5850408ab94a4144188b21a598b919c09f4d44187720a2e44393a46c868388e625c2c86310224c45848936294294bb0a519c369120ee294a48833351104b9524e42e43108e1342b8870b63343188111a29e4885a96247c1663c8cd0c24b42a8751021b4185750b96149a8c303d92224cb54441942a449a363381628d8f63b846c7b22447c951740a90a5a7a9ca361b4a98db1164bc3290d2c638caa8831ec444b914a27c9fa4a29c0ee1a4829970b642c216aba3e11ca919a0bb55c618b50e242c8f93a2545285d92e15243443ac661c538528770b54b49f0949352ed3702369a89f2a44087129a1d4469292ec6689d0fe61c4a8a716a294aa9260b34bc5d89328625e3290616a9d89a92f044a3e1dc4d52508961c348cd286b8849477414c68a710b55453c5051b12a29453a9225c274c310b27c29d6314f4ec9102e52d17625e5997d2be8d94929a6044f8a71b642c9da3a05da3e8d93b44c27a47d1b4e44fc1e49c949102ad8bb83887927d3712e1026184dd391164883b99a2b62484e82212e3f84e8a61224d88594a0cd2cc5904d93a29c690a74bc30c458930b219c3a8a72241b41b48e93926cb94448f)))
(br 139
(br 113
(k 6 20 0x5fc9513e1f4a28b31121fd4f26e20c13953d5555c3792f0972ec13e448952f455c494bd58c9396e1dc9f93b)
(br 133
(k 9 26 0x2254520a49c9d97d226172a793d2ba1222b4388a516a2cc5e98917328a27a17aa995a23e25c891cc1cc7f14552429c4b8a295a5d8a488915c06d0fcad0a62f4b911f63d2509727411f5c4a4a8a0d229cda9a731e2942d9764ec5ea5e1672ec27c9399d2c64ec968a7ab25ac4e9492621d45a95d304b697d27a408978bc92551449d592a64f49faaa18d514ae86916a30e27d551552f5290ab89724ea28ee27a8e88727e4c4a496724e66cae94f514aa93b10615a2ec41a5e13c4ec570a79222f8a793b19c29c6689516224a5e90e14925a9f88330e49c5884f2763b8af93f5f42f4598a50ae1dc4395f1022f29f8952aa61d5309d9555146894f36e6a4b494927a292cd8b155c15a8f8279764e85ed291290cfa9ea28955ac9292d28252457d9312547c2625248fb265049498729e555530a79495ad3f12f4ec9f16b1495144a4a489527d1d32c274328cb0ce614378468652e4409312764fc4fd6b07121c298d125e53d7f)
(br 143
(br 91
(k 9 30 0x1b4ad0fe1acaf26e4c4538c122236ca48bb0a2a5e4483f8ee25e26a6fcc78aaa5e525290bd9395154114b56430c9aa22248a096313a52cb886d32657d131454ec3262753928252c97ae62aa32a6d4a093528a4e93b4f4554a285152f13a94aa60b6a5e4eb122f6514cfafe38a304b99811665544a91322236c3a89ab4eab85280e29ca8230caf84fa2214ab49491495fc1c4cb1411844e4a90a966c57d531396249d5f40c35c4b395912f17d452d25b4308751554a4b997d0bb4f4565111294d466c9aa262924bd371135fc4d53b12926ab190228a2949e89d26a1d45553725227d2d0ab94b0f227c9d92f1824ea0a2260ad4dc9733e5ccdb854aa66044eca71b655d7524a2f2664be95924a03fab257cb496d13a9b8b158c4a8831254e4a494f16929e57ca99952b2524b1a522b257d3517112a2ec8112d55c27c0d25d9125fc2bd251894f45a8cd0b893d5ed390be24a498a986d16a304cfa524ec614cf94e25e568cd9891b64a4a78c10f213e9a8890bb4bc4a5952a62949d5140722ed45414650a595932e5a4a29292b425d3907f2a66354f2da15225d2f13927434a569574b44959503f41420ca50c0a822c49b97309d30ca997f15929e97aaa14e4e4c115324a20d110ad34453cb189d14a4e4c990526a14a3386d1d4b9)
(br 83
(k 8 20 0x54c2248114536c4a95a0fe4f9112525552f1534fc1bd630ee16a2aa2aa889ad0de3665d98225e9482b94a234670979820bb2b5592fa4d46d91155caa98d28249488a964a49d93f3165f4c98a58ce4d4b1ae6056926295450ea2c461856aaa444b993527e55d390608ce204bb91127e2c46194927654caaa7a0c992912f2ecad2044f88d14a4e89c87d0ad1894e4888bb166398b89022c459ca98571662044f8b11934dca4a762a65157f1b3296aa89da5e00f9a924c7355c24c25d5314527c338412522f8bd8952bccb03f1162948897713a58c5d89c91a2c46184d4ad204418889393264ec5282aa6a4b430454a4a12657b5207f2b4468a915e49488a5e2ccb9)
(k 9 26 0x3049e8ad039a2215a4987d12a0ee4f55525e2949aa6e093305450ad2a43443397614b4445493d15a4083291115a448a294f36a54c1c90510217a9d913162658aa939312714a28aaab215264c56a5e02b2d57d0ad4b4555490ad2229a8c98951b529056926272659290731862aa898fe18644953129112978278b1604571e444839a0a624988d125e524378889764b42cd4526e1fc1c8659260791ecb512f30c4e4b1111272514c11351115a44497f0f26244a8ad2041868898728a4bc9b865926222608895d44d4a905d9962a44487f16a5293a25e55c4dc5712f63cc29390e21a45d0ee344b989329e14b4955327a2b2ab8530e21f8abb2619a3042b8b319c182568831ec4953505486d17a234ad0ad4bc3f9391665c8514ad1bc2e4418530d65142449329427c8115326e4e84484485314b4bc41957554c29391394f4cc85ca6a888528b919a4f44489f12a5144089c8b9274a484e9521262ec4a97a30d7d0bd25a514408670d21dcbe8932c64d4c4852a7a25e88a520e60c2224ad176204a7844a5e13e2b4529492aa60c358de2fa4e84bcbb4a41a44e87d26e2a43c84f88b2ec358954e44dd130931352b4aa94f2261ac528f626a15aaa88124a24a5e92f11355c5708893e599964b8a285687f08925e1d4d38831662d49f0ba15a618db52c0fe2754b5cc3785692615a24a2f48889122432c2b87516a1ccd393927c1acbb92611127c3b8951226246d8cd0de2e44993abd84ec9e8571b669c54989111294a09450a91969c92d0894944447f03595a5ca96296b98f61964ec2257d1b754cb99251266043daea2524e492ac626e2969c96206757c27d2f09f0cc5c89322252c4e8e1a6e67c4bd532c630cbb1112a69f84f46f0fe274a991105912a618568ea13a444571452226d8a297a13a498b10a90b3344b955caf)))
(br 148
(br 91
(k 9 29 0x568e23295a30c57d4f2ba5b46053d25a0942949d5142958506a0ad514a095d1621fc9789d1542b5b70ad6a489937292304b18750ad06592f1265693a1745e8568bd2941747f28a33a1d4658f215a29c5d9a12a41d45e9825255507115a5a857c57d530eaaa8a9aba614619af31e4bd1119d0ad09357ca7a3a5e4a99732ce13ab688eac6504b488eb0a574db9a9222c481b4ad18621cca98529223a2c43b89315230cbb093224db9a90ea15e5aa3612e2f4408569122740768e92f26e0eaaa8771965788e8fe15a204670ad27c1fca70bd3044bd492c64a813e1e89327a1dc969a967cd794f24e2f46598f28a46cb5a6a2be32c1536849353c5d8a515544454d450659452952f1851625b4b19532be1d4608bb4746d85887723a27ca283595a1742749317620c4f42754525e0a48e937194294d11721635544187f22226ac099d0b90931962e49d106c295923a13aa28588f22a95e1a22da2c8772c6574ac95328a5543592f0e2106564aa9622e6538bb2d539)
(k 9 29 0x4f1761bc2ec2ec5697aa28aa8d61dc3d853cbb32c515390368aa46c3292613a20c8e86523615c5f14f17a528528bb444b185d84b5554bcb19391fc524ac96325a1d49ca7e17a32c9505691b22230c3f9769a8b980a4bd12620c2b8b993a6087b0ee2ccc092d02f54f2b21520e2608ad09a2256b51415c5f17d0209492aaa2ad62b49d32c3f8326608658ca17a56a8a1549c97323a17cd48968ea9781125d8f24b4458a915a2f4a512d44c5a824d3935e67c9f86d3021e45d8bd2c69a82ec790aa96a2ec9d30a4d42cc7b089126568cb97a1263680cc3aaaa2ee9793f2c61e45d865305110398cb24c5e8a525e4a834415ccb24c529631762d4b127c0cb27cc99895cc2793931e2aa978248de0ad4bd2d093abe3b8aa8cb4dc57d810fe15a32cc59812724f43787f2da13e9aa222e64e4c092d4fc25a9b8afaaa474a2ac6097a8a608c592a0895547516a2941c93d524a70b593a4bcbb14aa2852b5265cb989b1453449a87f0bd2cc2a8c31622e425c7b0612542ed630da2a45a87507b46c139275451621765292f1521662e89caaa2545a8b90ea58c2187f53c32d1d21c12e10627c4b8aab1a2bab393552cc287734a6049e93f15f155275391552ed1128a53c4a8a709c8f60fe4e93d09516aa18e78a618959d6b143222cd897152124598a197a2969681d4534bc50c6d0bd29413a59c248a95549a9762a64d51b024ace4b5452b416a568b137e2ed1d0a5a2258d4904e5450d21ad672fa4d46885d89f3125485d94e0872ecc491b07715c53897a220963493a13a4a854a3a28a2943d8572b4cb1110ea19624c165114e43383da3a23a4f82491214a5389517caf))
(br 83
(k 7 20 0x54d6b305ab162af9bf32cb98b8a5a6bc52425aa99969f88e955153186399691124b5571714ec14aa295e1570caa2860a866bc9693b15e5a45709d93e2d4668c308d10233461b722944483116b2aea98ab8cb28a9f8a2a5a5a4ad0ad0812924e4aa92d514b70b70e63f8448a515a4e51131e1114e4c09771114ec57c6715f52432caf0c14742ba6e0ee272254aa8469025c4204b728255c9a9962b43793b0bb98288801b1e16e3f8488ad2bc9d)
(k 9 25 0xb74dc222b896b0d65a44492d2762a43042cc5a8c144496889292a993a1734e51d0aa939274ad13955c2dc93a4a13e162294458892222cc438af16e12e358ad26a4e8358920e68e99608e8a52dc9f8b51669c87b1822b4ca92526a09212a525752ee444a09b532a4d49d04e4b72ee2d44d92d1ac5e9570ce304a78ad2a427eb895717a5248917111d1a25b9110ce2f4658771120ee4b93f08916e5688e87f21c9346c13e6591b31213e568b70fe4ec8885c4af1523045b89f3124484f8532824d4608a9312248baa92be85b89f1265248113909f304488491121bc10caf0fe2728d82a6529963343f8b516e3593f08915256a8a23654caf8af0488ad222578830fe15a4f9571392beaa89c9824e8afa9215e8e88890e13924e55c41abe494c491b28a19c8e9490de658ae19622545514cb26a5c44da3654c498b8a6e2723f8c30af1e41a2588ad14a22cb70b72862255f0790652949c83d0da1226689b1625c46890e09732c570a4a8a344aa93516e06532ca50fe4f8b50972040c2568b526a204498bd25a126449491cc2941025282244697d624aa9712f215c4985b8e213e5282484f94a13c16aea16eaba8a4d4cb0812b49693a3125dc124a518655c4e5530a52b49285ba922d5110569114e43988b1021024985153914a2049713e2d42d5491494b4590b3a8a0f4a095313622c4e8930b713c9a8b524a03791aa2abe63c5044689b1162c4398a615a9f857a6e18c089524c092d286575450a61cc9f11b21c2dc812a42741040cab592e5c42e8b71261ccbb8c329e4749ca8a12e3c86594323655c92b56444c784eaaa5a416e2046528646c4998f2ae554a9304bb))))))
(br 143
(br 91
(br 130
(k 8 25 0x1945f426a1dcaa89355c9d19d1724495a28a504bea5615a4acc302254555c224b90b2478a097628a65857857ace2cc95a5e1792924bd4531e5655114d15a5885d89325630cb18b13042e45da2217d2b525093b323344b8bb24a4bc750274a94ac3a8b4a923043c8cd12e15e1dcbb08f2e42b856b1a0895dc8104b60c18c7b095176618af9668d8444af29e64ca686d2243b824a4e0eec28792743389309d2b4ac8d10893041485903b2a43a8b124a4f8b493325e28ab184ba224953b)
(k 9 33 0x29a29a4e8db0c792756cbe96d1395cc4e5590ce59cc492d17624ec683f2a22b6b1a521634e57533e2b6bd85ca6652c5f42547555c1122554d2f416a615632aac08bb0fa56cac87927a4c4999575345c8710bb304cd9710b95fcc497517a52c668a957c1b65d5554dc4a45d9572826582552b17612e14a5da8a2c4d495b0450bb2944a94b1774ac3342555154c2a58f0c292a54d3d0bb6554114b0cd9764f4c287d1822c4499755044a85d8c23359f0a9171152bbb0619a2544b4bb1d4505390a517659cafa26272334a48791121292552b1822e4588a08ea1f44b8bb25a204c315f2a6176bb96a12a0892554d106304534b310215a5297719a1125499f1714b413a1a48111e2a4bb0524d99764ac4aa8a5e8608b912b274c30ad13a2a65da6217a304b69692ea2e44785e94aca89583f89d4e4668a92d44b4b105d97a3aa5e17716d504cd95a4f4978b8a8a67457d5703b25c2eda317718c25c5d93d2523444aa9a0ee59d8319a29a9c89c8bb0bb44cab9311a25155b0ce94517c5e4c354c12c9c86319a25c9e9512a64bcb3af62ee59a6a8d84e8a5a7231e94a7622630c5d88b1b62beaa95927658c4f92f28a2e2a9a4a29c1764a4a500f24ba6ebd8d1a9210c5ed952aeaa860ab227a9583496a2922a25a5772b65654d0949894f58106552b26e2bc9e84b2ed5f0bb13d25d1304f96a618af9893369c85386126e6d8c08751b69d89b9b53322eabc9690fa564d285290299860c9eaaa4e4a493b2be29a555a519562415aaaab258c89a962724ac5686514b294b915b2ea2d51b0493345dd2f06715e55c599131a20af6a44a4a9ae62529e8d115a2ee899761041e45545793a1648d92914a6141fc4e95a4b85691b4e42b4b90b9139274db16915a46c2c8a5335351a51720f223c2b4b92aaa58a71532ec5285d96a116308c32260c2c08cd49511))
(br 87
(k 8 27 0x5e89513e112c192d2b22c44e8a91772b20892b43d95524c548b313e2549730e13a9d852c8d926614a48a9aaa2eeac8951524b4a29414dc4ed3913709354caa9892924f4a288da9a2e4ac88da522a4a5987276af82ec9f19c444152569391762cd6712a4acc388f13e5544dd594bc5fc126c08895549593929a1fcdb0db16d2f44489d2568d9851622365a9555a4272979662729e9891555e4335411552c62eca08b15244d45dd551625c84492a25e548978568cd4d4a492b0ee96830d4126aa295955c3444e86d28a55c548951626585c8ac9632aa2ecbd15f1dcc08b519a6142ecb323632ca093928a2a5250cd13a2d45287729c9385482b4669b649430d5555ca296712e15a6891b0d12444192f12a0f6598a2a4e25e234668ce58c2b4978b32ec4f8b10a715327ccb07b0ce30c54d6325614c658b6a8a256978b14ed05)
(br 141
(k 0 0 0x0)
(br 79
(k 9 25 0x4783049732cb38712ea1ec23c7d444444970e22c45a87b111304bc8ca8a64e814d111cc182478ee222224ad0970eeac86d8974e4548b38ca92e23c96a5e272938348db1862d4478ad44c338a98aa8c104a9963045ed5558c5559d42c9a89e9552822a4cea2614a9d84453b4e433660cc097931a939b60ad49cc30c122632c499871c9444368a91b64783b8609110772d54d14e25c9d8a95dc25456b1229a97829a85ace96a5211e2244ba4a12f049996858a517a5246192e0e6196a59711665546193f27a53856b0210b30438873085982524688a916a3397d26a5d82765692e3d8979055d4304194bb15a294aa8db49422497afe182565770c113b42c8f0cda4a59cc994f1865e44e95b3065dc9d8db2fe4a49a87b2aa2b5270ad08941477272a2812e9e8bb0c3344554b88512b4554b1a7215a4f551051126a58c2a921b6ac8554790922b41c4752f42b256ada12e3444e86517a448aa9390971ec3998913b5fcccaea1121544b8ad294312448a71962ccc08a98fe57c5d8c31b692a2249ca292d15250537)
(k 8 32 0xad09510260860b125545488d162182619262cc5d89d095097292408672aa6cc9485a8d095911e254c10f22aa488568c65fd4d0ad5f45347704a98254824d450920fccd1572cc4ac9d9592d49387f096194228490aa25c55cc124a30c3795a2ccb903388f152102379824f43e95519a5f45a9252ec204750458a92b4938b32c62ed7531e1452522e4ad2342a6ab96211e61c668790c6254a50ad2750b0528c311a2c43488f0812d45495a29a3b93d2564a4489b608295a398750c6494478a2a76182ac8cd0812d42049512b176104aa9252cc4ec8d1992c413aa29860ce9a8479b654d2f26e4e41828589131254c9b88587e23c2d463129184978c69861bc4a4479b606919c7708125c30d3908b2ec2e4252ea15a468224ad2742b4a513733411e4088d2cd1104ba222c4c395711e19c9396330a27494882849a8a244888a91314942eca508114a23c951712cc49c570a92c50b2724dccb)))))
(br 158
(k 8 34 0x57c5398f1064d45d99f5accd93714555ccb14d5244dcbd24a4e4888444b736c2be898a9216a586da5a312578e3094b625c4aaaa633e4984f8a733e95943057a828d8222bc969292505372364a4a294329a57c8598613e1115c4b195b126524b48a916238c48a6e5353b05c49a9751525a49495d12a256a093b24e19c899331825b95529258cb5a6e26e6d82ed112ea4ed5f28a42ca19575dc09f16a2b49a89517a5b9390ce4ccb48b11529b91331651471856d372925cc5e93b2ee54c9699b31a4aca296b4a4a690b286d78929431bc2222aaa99632ae4949c8889865045496b1b64ec3f9134dc7186f28a42c970554af9713124e5372ce50c5dad624ca68db25a5249998b28a38cbb95327642d4f0888a795257c445391961624a95513e272899294dcc193b1b662ca29531c628a85a3a31e5253f)
(br 147
(k 9 29 0x578afa160b92bc8e8632761cd2f1762042ec6708695e618194434af16a2a45ca5e10d2bd552c630c6d8672564385ca7210e1bc7118225232c4ccaf29e4dcad0408790e258d0d10d4ec3893710221a9494d19429d1d1a24d46550529e4e4cb1862d40aa409822b49f0858ad2b658cbf99b27247442d6b26a5f49d88b26e53c4349f32c9704f94619413e32c9d4149293723a5147b10b1554a44187510b4743787b0a63446189485d98622c3186f10227cb59572168694f15a0bfa9a55c3792f29c928d126e50c3a87b1869d93923c1822a44390b13a1c43d82765393e65a1a2165d88595a15f23a859491b64ec3d8c15149b82b4a728a30c4b87b10e36c9b87526a2d49da5253c47899a723b86588e8d093a196608569724bc3aa1663c2e5331624dc0de9296b2ae21c979434342aa292a29964e52913b4d455cdb15e21a388568f63485d9252f4898266be92b274a18db1865acad88f2b2474a792f27605da5e5489d2622a2af94f29a2664bcc09124ac57c414b130623c7712f2625389997225eac89997531230453d4d14e564af8775242fe20a8e9629da1a50432d13133226524a798326a4949c96b4dc1794bc4592b434a695d0da184348b52be5f49a9412f432c4a8555b126e544c09a930a2546099d0ee196a6a1a2b453535155524538b52764e48ea5212f2be604348bd23a22ca79292ec2ec9f2fe2e49c9492564ed452dc28ce3)
(br 133
(k 0 0 0x0)
(br 113
(k 6 23 0x4748d8b32dcab89114f2aab382f44a96e9585b8ae18c2ec9f1025652f0b54e42547714f24ca1849a4a2363d89727654c5393f)
(br 91
(k 9 32 0xbb83a9512c618c3f8c32b22a4224a515b2d454d2528a23654d4129e5d8a0a26155474988af957574969112925645055311d694444b505da36a7823a57a3625caa91313e9c8c0a4a9983047515b2d4a289d2822c69289f226478aa825aa9976bf89d30a21a554ad8b930a494c7ae21ec55492a822266193914117656ca493957c5549f11124a8d85da9e515830408a5274589b631eb5864ca594334660cb58ad23a30c888810fe3444f9765fc4451308129c5c95929e9a84ac61296544c994118515a32cd7976434a48c134a254ce98f0c30bbb3e5789537e2c4a087f0af54c659331b66943c84eabe2228687725607f224af88f16a4b43b982aa8899522c6b5896b1253c28686a3a57457ca9a72948ad8baa1a9d85a8a50a52bc888cb46ca19312f26149a8d120a5d8a312a27cbf9252b211220c32d491524942245484f94a14a5e95924a6142743107d16c2cead9965d84e83a846d772ecac9121a46592530a21d9b05293a598414bb34432c950bb4750d0cf81f152352a98572b2998a5aee4c48e9851a2266bcaaa26264ca595716a2a68d94f23c12e2745d93110e8da720a795356c5a9112ecaa94324a2a6989591624ecad044a1a32c9c8b12e65381965892d2226345ea362ea2f29a93120a5d93b105524a195924a27c539555442cc2748ea1a414408bd15223a889720225515643446250d2f218cbf96b5dca493115953c5a51d1252a4565392ec9da6e1a25eca4a8a0cb12d2f4598950bd27ca50da304549590aa1961a4a496d17a1e4ac85e8ca8f25b51119553420c3a92a0ea2e8611a22ee568a95546c4568ca2d4444588954e49d82d8bd5141545aa3a948a495515517b444c394f3261868d8a70d9863445770bd95e4446908312a5a8a6a8a0a921a448a32f52908da528e853aae4ec929054ad2f)
(k 8 29 0x2a626c4cd0512a2f4958ad1111bc4cc8929e2945187b15a4cc5aab61ac3f89508e2742b94926212e9c92b46c44456cb397713612ca78a92ec95a1a1622a24ccbb27c21a4784791b25c9c8b520a11c4a89f2562b45198611b5acbaa8a21a46c5989f19c1512244da222b45291b2564e43da6e1962ec4ac274599512ce574b6aaa4ed111552b4368a928a14a14a444bb46c2a48692b19419c9516a0874345d8972c425c5d9372b210e58a7294846c598a9162434829764ac5ac7b13e28a949874744cca892927219c6188f15a444a715711a4944484b8a719a56c589852ee51492957434db)))))))))))
(br 141
(br 103
(br 134
(k 8 33 0xda2e4214829371052624293326a2c565312282719252c260483a5624ab7836af256c45d8317f5d42bc50a3a17610a97861162a4895898a662c952141133474449524a84fd6544c20a254af9452fe2244396b2865049f92520e4dca90af2c495aa210e4ac82b1a5c43a824a4d42a9521a45b88f12a2f238a3a0f2428478b61f44088911d284214a50b725e2152b334574a298912f4c4414e333e6444cc5b8a4a622e49b82dd2b2a426d2f04923c2c47106e2cc16e828da5d8ba8b91d453495aa22569a84bcbb20a45cb89355fc5a5070f64e85249999a5342264eaa21643391d44436e2e52f05d45c56d570266369766a8a12fe1844e9621ec4bc67040a9266a5a19a12a5b8a11312cca98c31760775951311a2ae2dcb10854b445d3f0b74ac28254945414a6866a2235501)
(br 84
(br 128
(k 8 26 0x11d166204a396111e1745244a55d2ea1268b96a12ac08a49475448f859a7227a9685a8a4a3a1bc250b52ec2929b9292dc4dca89473020daae9492721a48f92d3341ec5a96211d25a2dc2997519a5a83296247c2dcaf33a19a3489222e12a8e9220b495124cab9312d6204b6975272a5843a5a428255752ae47cb692d17523a4884916ea082841cc9311d23cb5162214578579360e65994116c4e46b0ba23ca195b11a54cb995727e2649ca7a27a9888e90e57c8f92d1474a445c8f8ad11d2bc4789752c27a8b97613d4a5910b326e4fc8ba821411b4b284d05a0812b4450f2224468650ba12b2b51d149584cd5148984a8429121024d842aea1744e416d452a225cab8b72b45897916614545c5995d2924fc9ca7a27251c8f04504ba829f8b147c16e9c97734657c5991f1ed05)
(br 130
(k 8 22 0x2ed351268f94f1722c42b4b708f95a1eca99432bc181505353365153d0a9a3e9788fb3a624ae85d8773542a2a390a13f15e5696628e0f65692f176574b288519c4d5170d53125745c99115d5c42e85b95a664d28a0b0215a9a9570cea82294ab9812e22e4b693d10e2cd4519a958124af12e41ca394306715a9984e90a0925d8a784a10a2c82c92244d390abaa22dc8385699a5e4318b322e2ae505472a64ac6053949430259448a2e55c9293319a54495a3a16d14a4f483a566044e4950fa126355470b725c2e53f0a526c234b306723c2cc910b715e26c349621aa27ac0899843a56a29350b1494515392ec2441e94113a2cc318f627a4bca892502d90a5449e88d19a9c88b94f25e5f54547549)
(k 9 38 0x2924f4b563c56885322145474a8a5e60cb5977097a92a382551d2bc4e58111d5d42a6a3ac211d4e55f28612a9985251d5044bd2d037a7a5dc3395f2d651ca08791722b499a0e0b54f4a28552ea4b4a8a6e0933428e87718427a2d4a117655c978caa922bc4289e9753421bc579412ae2b497a8a2923088ea5a8b88913a0382a496e9783d94545cc08af11a22e5157d1392d2498a28de8e9334a45282e51d33625c4e4af15a69c4395f2ae4cc0f24bc4a87d11e21d1d3365c4ab951076524b71395fc24cbb11214f5246f2d611d4e4475753224bcbb88951c54d2d102294a0aca1750c09492ae64d691691ccd2a7a69c30897a72272a58b0973173154309332723b81553d09216c129c936a1f4309335045d4b2a8a13d41c43aa21651662bd3d1bc594a8a5a8e89d1124a53504a8772d4a08af053ca9a7a2351d10e5fc5294116c4294b12f5244e88ba525444f52d26651531036a7a1542928e9511022254513a0ee5a92d09b2a22248509502a8a3aca254a8a3a5cd4b21c1812a29e87d26670d1d25a2ecb592928a9a8a5a6211d21c10e8ea8a274a888911a5ac40a5e122c893914a9589c8915740a10ee2dc8f0932b48b82a92e26c1dc5096611e328af0254af4d437917136142598b70ca3ca3a0b523c5b8990425144087d06a1549ea5a5ac2dc4acad0aa0d45a89a274448a5334292354348da4e4998b50b6274838b30690f45288d07b136488af08e8ee3549c8b304d1644886925a2d44b96b264448bb2c428e0e619a8b8a390e5a8a8b022c44b89b26e2bd1d2ba2a645ca395d2d62954511d4c44f44f5811125e451c3353d0fa2145a8bb524a98a3aa24c42b69a8a52d6545372baab88ea664b52514b14151ca895f24a1bcb9a2647c2453f)))
(br 89
(k 9 27 0x45d111222229a88d4e42a86d0735dc285510912ec2952908890e294cf8550c22ecbb88d172264d529e136988950911794f4949492620d22648f9512da4a4b7a5615e9c84397625ea785792a5a85a93928e52c8b8d52ca1a4ae95a1220f65aa8a13514a488b50712ec1c5811110f6bb86915e4ac51cad16e53ca088d12a514cd2a60568ba2729a9221aa444a894951c6a91152c4c86122e2b4a78730792bc3b94925223c2bd6f1765a82ae9aab64c4958a3aa666cc794f22e4a52d0de27a2644a95729223c5696e0671eca495722e51c3a88891e1424a86f11a2dccd4742b44c8790792843889e9aa4c4948a516e2548f9620c38734d41f54b1760f6ae83c83ca6a6a89f8b51b418c690b52e44e59b139335110912725a44a8d56044e48ea62504444b72524b4a7a260790794dc4c87716e1ec4d49108215d4f439a722729581ec791aa2dc208992c21a456a2e1765a4488496241ec89972122a4a224a42b40eaa3a724acc094d2824c45d8b729247c9489e04f4bd2d162254a295327415e55ca4a7a26e6682854730e4a4a990e09c6cd131491bc5b92d2d62949f91f4945242ec1c5390812449d113294468951352b45b47310e0a5274af0ad1aaa2866a3e15e2d22ec48a22474568595dc17645c9d2e5051111392bca586923e2341244e4d512a24452c990f607a4081e8da13c5d94209e4445d87315e524ab8810c21b49b14b23c0d24a95a0b521d2d13d05aa8e9ca26122828b10de1391c410e5a8f65045148d0d247c2a8a4a0a0f65684d8de16a578b107b254cd11119a45c4088f15a5249691f2dd01)
(br 146
(k 6 29 0x1394f4b52824ac82a3a22442a2e4a424d310cd514b58ee4cca195b29a57ca58c09574dc2ed3f0b2a2e9a95d0b921c8f84e49b15a1142786314247cb10af4b4a8913)
(br 139
(k 9 33 0x4e4264284b72ca5a92f1362c46a8490b69c86f28e584a08bca922caa284d2ae1aac08b9474ae89d0a515a0959261d4b710a1242d869162604618a5274274b941441444a6a14a30c588b51264885794916e4c4468c313a244528b115a1f4448a12da5acae9053345d81265b9770e65e42845a9775d41b45a95a52c53c9712226c618cd8730cd0ec4b9812965792a15a8283f8af2c45da0244427224415c5b89e95e5082495a13c4dc5d0b52c413d9f0b5644a0861056a8a2d4ab92b16e668668da0961bc38cb72150126a1734e4498950da0fe1b579147244a08b2b1e1490f2215395b435436b020f2ab89ca8a32219a4ca562729a8b28b2ade9b85a94558454ca394f31e28ac085a945524ab8855a51d15d1494f44883d96a1a45e5773024dcb09691128889e8959310d241c3d9375744d54910a2b4a095329e5144a93a13d2226042ed692ca5bcc78c34ac6697915a25c9f84a8710f629e5689318612a5b8588fa445391474d5051dc2d42d4588a58a12bc950b50de67cc886d11a2b4428931122e5452921392dd2f13d16c8885a93a29451d354a415a16e588991474d46a8891474444294513a3b89ca7a0772c5292a64bca5a5a0bb16a63461895302a4844899142444444cd4f44453f0bb25c4448093d4c416a9e8cd2229b82d55d0f2515290a12d24c4334991724a5350ad1122e4948b72a6514a79494b481)
(k 8 40 0x1572dd2b27e24c3d88d12d26c55cb11324140c65b8730f625c5789b2742bc9111e20240857824d2b2849f88f2d42045b8a116abd8828650ea3545a88528a24c4488f27e3b8a28a394f28657c6731e4bc2144e49796a63cb59732de60444a56164ab8a29295448987528254c9893d19a3354d2ea5f4a99350a65e44285d29244c949810c62343a86f04f56936a4a47181b88a614379454acc09132f25d49a96e25238c870770fe508958b51c42d47b03b1c69c82653523d1d07b0de4895d0af4fc4e4959aa2724b88093611d26a5784f0de1323989a8c61ecae8d51121d43489b13525cb10b51264d43a9810838994749b96b25e578971365749f98626a828a50498694748288e93228ebc8bcaae574ad056a0a16e06e2bd051021a4588a10a6544618ad19a1d52b04b2d4989292749504ea0a8f911))))))
(br 91
(br 128
(br 143
(k 6 18 0x59cb4945504b39891625452b26228aa993725a20aa48b52721522d49396f2f6594a493128212a9c96d25a948a0a2620a888bd)
(br 107
(k 7 23 0x2ea2a4329572a64cca689b95e4a48e92a2ea4cc3f8790ba534888549429e89e9572224084a93228c8982a55d2c415286aa210a2c454d452ca504998a32225353908e9529688994923c5e84a8af0af11725454a7a13a2bc410ba1023c84cb060952bcb122628c1fd1113723a59c9488714644cbb9272a2514969332ae4445f2d42bc9c8c329a444b29770c2474ad9432ae5442c86311e25505)
(br 139
(k 9 31 0x15d09549c19a5a8b315a162508891322749c8335650d15254512926e3f866b1612721cbd9750f22c49b94325624e9496d33eb3abe15f334548a4a8a5a424e5255f59d0d0a4a56322b094306f16c1ba0a0b24c4a093932e51c5d8d117a2b43783f92a24c4c8a293a18167d430568feae8c196528e5242489917a4441789cace5a850d4528e1a52909d0dc4b0afaea4141fc9919a32c888bd12b284498970fc0ee1262f8a12c249ca38bb15a55d5f222344c304a86f1a2a28a2a0a28a8e84e86e0fec78414ba92757d5d15f30c2b4cd07f2c42d89e0fe30c3346192a9e89c8e305095d1e44e44996a2ec2b5651fccf85db222241fc5144c96aab83089ea72514c09290925844089924e5c44b8bb112a485a8ba0be2043c87721c574a291d2ca6b4cf99109d1fc691751755246f04a5495140f2508fe2642d98d1a22b41e4b12f66443096513c0f29ca0a1d8751761942382f07e17c37897126224868990892740984a89d0f61bc2e88715a3b89c84a28aab84e8f21aa3488290212a6883f88712410eb391d07e49c178792d48505b28e5145a83795a66827449a8a658bd04192a2842788917608938c508cb292335450952d45e8155812ce32c568bd11225c17c2f24ca953c105514439522c43c83f8a4a8a30c9d04c9528e83faba141142a2a1a1525bccd13d09925458971065164ae8cd2d412aa28cd0b21fc4b87616b6ac3704e92a4343486f15230c3d983106514668872862d81e4b50a916c358990791c427837095434149611124984484b87b514498370fe27a9c84996a434d10952f4af)
(k 8 27 0x2822d9872f24c46a96560cb992b28630cc682dad6434ad95f13d2ea12e66a3a12b25486a0a0b644ca493d19a574ada9e20a4ad4505155f125670a7a8a2f4a48898922c52905f27a51cb592d13a4c4c295d2ce4e42f4a4850962274c89134a4b504a47b2744b88f17a1b82758f2d6434958a481bd2b3464a8b316a2f45092d04e56c868c32ceb78868e32b657871a8a61ca3089952544ba93d2ee1fc4f4b50774b49c8cf8a4a7a27aba82c89644cc1857d8f2ee2aeb7939504a1af617563cb58b2aee44cc188972c13a86a222be5acbb05ad1d0f65245dca4a8250c8695e13c1f9110fed18668772722743c986099a92499b32d668c3583b1411fc61983226a389684aa7a44c5d55f2f42ae2f5412d623cc091335e51c5a94529eae80ad2bd1d0af5053d28e9584757b0475472a58f11d4b4888c314560c958c602f93a2a55f19a28a4796611116a4f4a49390fe254a295e19a2755f15249cb5ace9b953))))
(br 130
(k 9 30 0x14f24e27251c67c9d165304ab8568de4d41968b90d26a2b4958a349cb111e15d2752f0a79572c22649788f274a491d1a215c1e4932bc2de8387515a1fc5249d21a3055b08e9391072545189313a5886709d1d43f98d10224e868ad182a880da588d1504a495109a19c2a4ad1264484bd2b29ea2820ea38ee24c578b33342920cb24e30c8e8831329ca7a224319250da514978a51028b95726a23cad95121a6b8850a2a2e4ac2c87d10a25ead8c127220d5129267c3c96d2262043e95b24e66c8b91d2722940ee4490e5488692e12e4f49594d15a6884f58f23c274958772ca6dcc798d14a55c8babe11757ca496f25e0fc319670874ac27a8e21a1b87f0af10e23cd713d24cbb11728e2cc66a221521762782792a4742ed0d0c6444444b314951c3b88ea9e24cab92b4cc4bc9382b4409a512a16caba8e534a4a6a2bc24d2b0959524f4a697115a344b10bb87b2a49d0832cc334750cd63420c790fe08315a57cad98d2da5e4a8a8a59c3a90a1526082c5350893444b88f06630c25d2f08a13a958549021fca68cd1825d844d470999574d55f4943051147c2ca2a52b2664949a9511494e45788f05495e5d849ada1672bd7720e107214589770da54459107474e3)
(br 134
(k 8 26 0x24a4cca496911260c6188f05dd8f2564cd372ec29447aa623a8396712b49c60c2a2c79765aca99072669a8635414cd8f36e62458a5a1245e85e982334548d12ae5d9450d768c07a524d709d2a44b8cd1a21fd7b05cd4928a5d9371a266ca6ace2cc95a5e1354dc2ed1d306498619530bb4cca4860a3a1a45c95710659c6b8a3444282534aea6e63420ea0935222a892728aaf91712b2922542bc958850de16c998418fe1ec3e8b311e2552f2962f28e8a316223aa884e8651aa4944a88f2be5448eae241ce3)
(br 142
(br 113
(k 6 20 0xa29424cca88d11661945e89a9784292a4d4929072ca0c8a5ab29251514e57512f5e44bc611454dc494b112712a2bc5d4612864b42bcb10ee0ee4bca328e1628393712625e9c8b594752c49cbb12f23cb5)
(k 9 33 0x15e2e4688504a90988b34a4659372ae152a482b54729a504989374b5692c212ac085a8a9262525652ea2521524a859262524519ad15a9c8cd175182929711070cd585350a909b9490ee1e4b54e4c88cd1726896213725e28e1aa54a2e4d451d911725888528abc86ba261422645a8d10b31e4898cd07928c1dc598cd15e9588512a3a82522a4a58cd53d490a92c29a893ade2a65789796a0d11663048999f51cc088515e57c3b8fe55c4a50726e614a297156c17c810608872b654d8f0e25dca38d51170da18f2928ba72654a692a1c46086d2d4b106114d24e57a5607e30557058952c081b87f5d41b4518de126354378490ae3c81c51751426424c951d46681755c4ab97d282534a386f2b65dc3b2520b4c09272c4249453441946a87919a2a52f145204284b3057ad25d4a18d515a284a387f1662d53509492a4bc4b8870e22043a94532c88a7a13d0a94bc3a8b30f24b42a5b527230466868aea1522cc608ad25a1dd65149494146608a915e4bd2712f0b549c2bca32ae2cca38cd1274b444c7f4d42a43286d25a28c248b915e2b43c9250ea05e1fc9a9326b96221440aa2051926689a312d4bc29ea99662044bd470a94d48989c9ae16694a660d524a4d43a89531a2d53d2a22e4ba97a1524784bc279522923488129a1c43a82525aa5e4dc9688f08f10216a3b9522723f84089e5083c92e0ee4284f40ee4796a508af0de28a4b97a17a292479820bd21423ca90ee5444b52b2722d42a44793525668847866104ad09792b2ca494a115e588608408d11fcbb8af13d17c4794d17a4983ba2622e2d45699a0a593135c9b86f15e494a92721a42092d1aa1943a8710fa2143f95f0c6334898b125645c9789721cbb))
(k 9 31 0xb391759d39282534d693316a4c54f0fe6ecab937306162b797711e26e5798f08f67c1bd9107b1395249a86116254410eb3a5a224408a492a04e5786d0a123c4e4a91672f44e44f0a92ccc79574bc4e44bc2c89328e5aca1ace5eccf98b0be63c598989525dca304c52f2925054f22e22ed999f25a2bcbb8950dab884b49a94d302594a38932be2bd3952c16aaf8a30de65c3f98d1265aca092f27215263d2926629ea389788545c45d2d14b5bc52d254ac45c25618ca110217c2147f4bca38998de0fe4b87711e5d89a8478970ee574a79764cc3f857ab650c21d172e24c42ecb11272549b859d2b4e44bd771464e8988ad1726349c9672562044c87730228ca392910e30c4a43353916a3044ca2e44c5a49494d1322144bd390cd6044f4c32da594a88c147c5986185693d44c2048991f16a948bb27425296852a2e1764e91209925217668a5e13a8f8958891e421c8f92654c4accd0933057744417359c5157530649d391522f4b597731e67cb789d15e8382243b8c12ecd7)))))
(br 107
(k 8 34 0x4a4588b91520de958672a44bd4527a5f49484796a1366186b0ea1c42a52b1962645090e19654d7f12f1ec518a488998659c3d8a328a8082eca490106f4ac9c975474ae8a35bc2f85d95e25e304548752542c47f0c32249f860a0a0d24049d14a10e9289784155120219d4909d21430d7909d2e4658809461a43c8a51522bd0d02d4a88770be594c30b54f45286f1722b4958c120a5d861a022a2578808f61fc519394441d45d8b526a2044a97d0b54042f5251672149f8429014142a49799625a2e4a489909b3049ca2219625a2b51122426a6593a26e86823a94936404528b50d63d8888be0ee4a4ae89d1220ee8092d0995f42ed111012a42f4a50b11fc868952bd1709d17a4d4948b117b47533)
(br 163
(k 8 31 0xb11491492c4b296f474b38672ba55c9a8d111231e2c45a96f272718cb2560d6182938b320a50cb397722624e8095d644609530b12023453d02e22e829670ad8de202a2a7223a3352d10520e4891353cab88e88728c22e5898623c9a92e11e54c9594522e2cd2526611d1862744996b53c9386b0b121c4898326a494a595720a5d84e4718cb17a49cbb893a0267c898b353c2de58927183404ab8cb2ce2cc6192d1bc525331764ac9aafe0b90d52ec568c11012cc5aa2e2f46597722630d3f02c42cd050b3404495571424d4948a7a5a4b8b545c4792b2263f88093f444272588a910a5bc6694b0cd4fcb395d1a24aca288908f38d5f053c4f166808c325a20e09e88125d691fca28a2a0238c5a8a319a52d1d0b167c9583fa6a1c6af96724a444999134dc8f92f)
(br 143
(k 6 21 0xa4a92688bb1494ac608b92222944dcb30c34e42cd310bb2a4c7863057a0a4fc9302bc9595a9a97d1575245f57131e2ec27a66a222cc98aa61a24450109795e948810808b52ca29458895152514af2f496925)
(br 175
(k 8 30 0x214d12622742f52f12a2a4598a5093a3a9a844a222229f8931451454e493a02a78828c331e505491a14c45a97125e2c4959790ba26265c5152920a2ca9585a8992c49785d2728e85d466a3ab79110cd29221c0ee24d0115c97895a0a32ccb8a4ace16aa78549622e55d111080a8a32cba91a2644156f28230c498618b51224a92f1625949d14a4d51717d1312522024a92615c2d4bd22228a2e8a526aa188e83ba22a984051d56c30d2508b91129653cad94d2825142f4934050d0589865048b8cb17a574a288518259c4894b19a2748296f15a83865d01066a3a4c4931665bc479411012c48694d24e204529352224bc519252a244d370674cc152599573422ec5a87b2d623cbe98f1021dce3)
(br 131
(k 6 18 0x22e4e42d4a92a61fcc892b1a23065e8c30bd2d45688b99a0ee60a7a1fc68962224bf93f05a8a912a58854a0a4fc9288154429e618a90a932ca893a15e4e53309ca5247828c6089d29e12e45c911725893f11e868e3)
(k 9 34 0x37a5a24ca48793023049ca3a142344548ad3061ad450ee5ec4489d27e28a9896712a50c2c4528bd1492726088899a1624985895a1424c8668da272124a786d28a24c9b93a20a9a8ab8bd1424fc4995223a2a4445394c40c11251d1422a4ae96713a1b49fa521764bc891394b53d1710771fc9fa4a5fc86865882a2219a5886695a28a2b43089913c0de6690a27e53c568cd1262543a8870f626415ccb1420de5893a162334598812a40ae21cb309d4445f0b130c5ea020b3176a79372d61dc4996f27e0f65890538c2ec82837a024943484d5512924750d2b64a44a8214e32b632c5289c90508f4a4b295b30613c9f96b27a4389e95a4c449c2d6598e321c19859b6660cbda3a11e2f494854966a98569350a938c890674cc2345e8b125c4ac7184a8de4b45685d966344988572524e89a8bd1522747b049cbb474c305853d4d4b388914a5444ea6e13a15a5983f8d117a2442cd392ec274598f68884882f53326e4d423c61ab619c56ccb14f54cbb1624ac3da1a9789302e9622244e9492562b44bd5d2ce254a2935091222234b30a54442786d1523c85daea2849a92b0b3514568931a22d4125310b217624d290ad12617c5a8a14746188e9393341b52d10505b334969450fe30c4393207b63c32c66a6a1745a85a9264a41ec7f14a4b4b10932f42b46592a1052ec894f424c0aa4995a264b48910ea2d46187f0b52724a454861a0a2c44c9a21325989c9312525245695728624c4ca222f415a3345e93123a6045886724c4392a10e2b45087513a264178571832c4cb40417a63c3c8cd0a121c5ac4992a1262b8378fe808808cd5bc4151111d4bc2e97d14a23a9690a20a32c2a49587f0da2ec529622f44292d112574b3a4a0bd24c588cd22228a989272fa32d0d45caf))))))))
(br 147
(br 128
(br 106
(k 8 23 0x518872fe5985993e0f24093510e4e9492ae24409d27c9fa8a5a865a9e081292624949390220e4b293e2b4bb0ad1660fcd39650f6214348de0f24aa2e1422745a82993e56cb109f2761e44a9860c351427cb54741024ea262164784ed55282664a884fafa26ab298d29251c958950955142c48988511e0f24b859b5a162c2967296254aa90523a5257531226aab8812168f816c59d4515f5243092a2b49d82d9621352c4491394cc478588ba92a2145688131222494a3e22e2c4b50b11422048998f1455a4bf84292a2cc2d88f16a4384d51f0895155902483c94351455c5b08b2d5170c24ecad93311e9e8a31494741845091d306584a196b282574448ad13aa88a28588492ae1c4308812ce56c53ad22b4124892264cc5188f2a247caca0a5b8a491f2265746186d21645c308891622b43489512e5e90d)
(br 143
(k 7 26 0xa089caaa474d120a2b212a548f24f91331658ca099916755cb715932c3a84e93216a4a4b14e45655125a4dd3517a28a57cc9a561a31454ac8996e1865389717a2cd7715728a4ac94a8e1860c28c35f49d26e504949452b29c854aee26e5e8f6272525890ab8891162a4a896926653c2555f296a289aa6e1475156517d5dcc792d17a5bcaa90523a2be505675d49f90b)
(br 101
(k 9 28 0x4f85245893e538d117a2b44b94f05d93e4145897d31a5d4968852d2334ae96b2bc8985a50d26a10d4742c286a0a5649494129ea296e13e564c78b4ad64f45694129e44d4305788b4345149e93157cb3889132524a09590b72929a8afa2653d570b70aea264fa8e0258391022ec9f3125a4a1a1a9f8204a704293f2cc8288917ca72b21b56b146264509471612b429d7f2fa13c4fcb10a723c23d572de27a27cbd08728ea485692e53c68a164e42aa4e875272214bb94b276525551422b45e91d0ba092868732fa5641248115d09ca52aa90d6145d4a58b106eb285950d1944e4a08650e657c8e93133225c5683495234486a0a0ba434915a421a549350ea2d2b28911b45f45250d1226684e81b59d2d65249e9432965785d2b2204a790b28eab842d5f0b317d1664088b16e0e4414a926a2849f0a156427cb5a9613a6682dc2b89957ca78bb17450cad09e27a16e4d444943414688ad2923353b09f35c4fc6b01acb72c2524650761cc868ab93a2d6a197728215c2454b13f4d421ca70cd234af51517)
(br 133
(k 0 0 0x0)
(br 71
(k 6 21 0x4eca747441535132ab8a116a2f42c2515574f43352d1575744356918f13c3189f0cd56455d132dc10d1dc8296b26a5b8c32bc12a9a95a4fc27d39)
(br 159
(k 4 8 0x129564b5a865249684c9ae4ec5e90d)
(br 156
(k 8 26 0x2d46886187704a5787d16c1b8b52746885bc951a22a44b9454a4bf8b308520a4f44389506e13a3294529eaf85097622cb728e06b2dc9494e1352ea0d2b785ac9d514b72ca23494821c5b11a2ccaf1bc64c16f4ed6910e4f4df95f29e4e84e96a2842852915e0b71a4750972ec3d93e2be256a29c619a2524e8ae13a48a2e09515e20c248bb07922c2748509d2851726655c2b9ae22e5bc5385d12e3985145987509d1e4428912b244c4a84f362226244ad04f30c30ca10b7344588a386b2d4514e345c999321a251937)
(k 9 31 0xa28a72b409d124525450a7474204572b6ab92917a4b42d28b9491624f88b89e13e2f4371574cc13e409450766149a9462ce5a8e314515d2745bcc189d14251c5a905146a189f36661c9995f2b6a793705e5450ba4dcb0952524438ab94626223a8299a344ac8ab9621515bc4fa762ae5e8a11492de279291574b427c948a4a2e286b59752c2b4853c53a861b8b793529e27c94a66868718c198920a564bb94123a5fc3d8ac8b129c1dce355c1665399a2be45c2d96b19a4756117a2ee414b395d2b25049494928a998539172d455d2d09d4ec5184e87184e94e66c338891761492747b0cd28aaf88355c1a44aad22769988b96a2be2c4ac93b2525085144a94f2824f4689492ee38c6f28cc3ade21a4f44e91726e4f8be5b85395906f2b22f49695d26e5685b13e4ed171125fc4c4568925842ae24a92264435751575ac27c4e90d26228a4a9614145655109d4f42ed3528222e514aca52162968aba3a2ae10e3596a13a2845710d1831dd5b03b95526a4a50d17a264359772d6344a310d26a27d3717726a2d44c89f2b2504a29294cc4d4e32dcaf04b50d0b7a1a2ccc78920dc9a98329e5b9470da2d22b4a39611325bc29e38c1b4bb50c3596f26a51c3b8b35143165baba16e1b82a49d27d1705ba3a9988b9221c6518a725c274584d125216e86894a5a264b793544c28614f45c4fa8a28c999471574ec9694126e21a898b4a520a9435350b5524b707930cd7))))))))
(br 113
(k 8 31 0x8b84ccb72de494afa562561bd4727e02665ba1a1acb988159c9f8b328e5da5e17345c9108b9760af0c6494bb2964cc5c8b30ea2445ea5eae8ae90d25ab192d4bcaf87711625cbb98315e5345987517a5f49a88111a51c9e8b11228e8a293229e14e9796a25e9d818f4bcad95f24a5351d0c655cac93d2ce2cc3b95d1122945489d0de5b8f625e518a68d529e4fc968972c624459cbb5441225d87b23c1250a510e96a8e5f42144c93d2044fc3f12f63c2585f1471bc1a55f12f2c4a70b54ac5ea1623a1dc859b72ba53c438af2ce22cbf93f12e2a44ea0e1490aea2e4289d1572c64196e292598428a72ca5bc48a5a16a51837a4a0de25e5397610a8e8b185cc4e8b32dd2f1320fc2dca297d26a20c9995b57c9588b14651c4b8771765088ba7e25e9d8b995e23d39)
(br 130
(br 143
(k 8 22 0x26a2de4d4ad504528730cd204a39b61023355910726a4fca395227e2a427454a6a28e4f8915f455cb11452ec2ea4f9aa0ad1aa164bc89715e335512cc2dcab883a6a6886890726a2cc6a96328e4fcb90a289f162335352de6591d1514941b42454d1b667c659332ae2dc8e9251722a4839821522ccbe8a29b61b4ac96331a4cc4f9252de304b48d54c4089214514a92dc9a83998628a4886a9762cc3549f0b72bcc2828a53aae988751620db55c9d05c89d41cc28d550429c608a293b28e5f4b723a27ca6b022622624e8813352b)
(br 101
(k 8 39 0x4c45aca1854a5e2bc8394d275690f212f4c4a195d51442c6a90a182b385153d2de69ccc97d0ea53ca38c156445ccd01b5450620b327c3a8832824e8c09761f40dca516229c2daba33a63cb7b322bac295f29e1475146919d4c48ead228a9a8e588ea16428ae95e8b9891355642161b45288535a8b98515e2c4992ca335612b628aa88274988852fe475171aa5f4ac96110222c6684b982544ad94755c518a2a6628a6882c289a6a4785445393b2a427cbb16b23c4392f22e2a2859970b741c42cbc8d72c6634a18a322e4ec468b12be2bcb2ac21522ec6b982072176a8ab22d62049a8d28682de29ccd9a332662cb39592be584a38bb2860b6ab8c14f41b84f45c0be2bc6699926a53d172ce22c839735140772744a88b45cb38b314e1ccb127629e12425c5982725ea39671432ec9f26628cad9510bb23d39)
(k 9 30 0x13306094d2b2868d128a56cb7aa251cb72ce42c4b858a0e22642c2825848688b1bc9893957c9a87b29e8b8869b61aa618b798f18628c608ad23c51445c6f24a5a4a59430c15049893914554419b4ad332dc12a42ca736c12e4cc6f53c36cc30a94bc4bd5b0bb23c2ecd113f0bb2a49581b50b30445ccd14d2dc5cc42d2b4cc4cc66a4a2168e82a50b2d6a08a0aba4e41252ae35443a1a4c4af9612ec5189915a24a8593925e3355114522e688584a70a7434db099a56186518b923a35c4792f2723445ba0eb2855ca18c11528b88baba1529288b89e6a45957313f2ba53451a1618250ca695d0c12ae5a46aa8a504669254aca78a2a5e1524788b90b36c2dc9509f4cc2dcd151c8506f04491d2722b4a7a2e20c4c83f11666cb714625c2dcdb08b93a3d88f0b721c8590708f30cad8d709d4d468a7a1821bc588b929a4bc4793f26a14e928304d5504ad90d0bca1a4d49eaa21626683b8609470b11aa4f94d15d504bf93527e594af92f186334c4ac256ca888f17228c9d08912f12527cc31462e4548b10928ee668d115f2cd0b013260aae2e4b4885a8a34442ccd584548d227e274959174e44d45e50d4cd3b0bb098a7a2ec248690e216604945cb72669c93a20e5886193a1d44689f27636d51166574668670ba1c43489114e4bd0d02c551434a304496e2b845c4e4b31b61c4448cd1464e9332642f28bab22e44f4334b74744cc9e9451764754115d2a228cb291d1a22148388e99a5645cac20a927262cb088926a5448e95d4f46d8491a24345d8b910a398245511b6294ac8b94942dc434bb23caf)))
(br 153
(k 9 34 0xde2046d8344669632a22a44f8bd25614e9294605295e58c8989527c8e8bd0af2c4cb09f1dc27427ccb25c1946591d0ee608a28cb14a196588bd17255c4292535c2941bc852ec304d50db4c413e0a927c6ab2aa49812762925cc5d98126aaa8a79062e45bc9d88314e6a57913b1dcaf85889d09e22c3287714e6b811260a922e49d8770f2a68afa3a5443b8832a4578b10a92244bc8529e23aab86baba354a18c10bc9522c5251795343862c45193a14a2c4d71062cc358db524544750a33342ca5dc5dc9f36e56c8e8bfa9650caba5e53c4587714f534bb17d29a57c6daaab085d94d2aa0a92c55134418f276b994b2ca56cb48ae94e19461d4f4bc3058115f544554d10c136c4bd432ee10a53d1d4a41d466d354ac9896e0578319065b8a11552f4274cd4bc4887b12f2c4b195141c0be14a4b88b36e68caf83f09e6b9310f628451951044abe2eca71a24ac57cb306f1dc20e58d67262474af94d36e4ac598a109792e5ea9e0a51e45887b1462f49f15f3346da16869412b251c9c91f)
(br 134
(br 133
(k 8 21 0x5f4bc2f44bc514852ec618b11493043056327c9591d18d28a4aca4a621615154f12f55c12a608de0ee224549aa18232c8ea521633045c8b32aa12d4bc608852ec65848b1a09510a36c528b9224224979aa4c4598cb5a40ee524c68cb2ed450b14748732cbb0914b49d89516958c1f8a287512a3489b9456142945b1621226a832d2f11eab84a8ee1968e8ca1b632c5548928c214618969aa53428cc14aca70b905da4a23c278529729795f0f653c4a89f1862744944f8979315149598225e0792146f11eab84b86593e589ae0c10b0a7e658aaa5e5396f29e668a48b10a52f423cc114555c5c8a29422aa3a8a4ab223a948528319521d45892935c1469799631e9f8aa8c319a304458bd1ae284abafe2a23046695758c28c27eb294e5ccab8834ad07)
(k 9 28 0x8f24a07925a4f96e2ea9d86594641c4c4a72be1aa16b2ec14b084bb2a4a7ab658c9599d1ae49483a6a2b6a68b298201462dc6d2c4a95445252f1866245c9791b61d51d22e04296e4495f0f62cc578b92761e44e8979421d42dcb5aa2254838d704905089264cb38c7a7e9795d18654414e52d2f29e5bcc189684f82105b042209524d4bb12f574124548f21352744a94b1123a96e53425eaa9aa1352750715530441c60ac62264bd5f05946a8712c25db1a3041768bb362549a90712d35c6d0aa92d2745e9b6b48978a10f641c4a9632c432e2988714253d2f2a241c4b5430a130ca68aaabe4d49d09d1b41dc6b9072a435ca709d25ab18554d717a2846588535266cc69970da58c4fca75ac53c3449f1122f4508770b219c3690736c27c8994b25e5a46588925a2c4c110725e21c5094310a35435ca960ca305bad22845898112a29c9b94d2924ec4bca33221d46da3a94816697ab64745092516228c2bd3b0a94ac8b99a2620954eca49252b25342c46d8a32bc428cb1aa276af82c4b70be5385890e0db4d4a1a9e26a479075442bd2f55c10228c4fd0711e3044a92d0c324a36ca188f564304bd1422142c4d51a212d2c49d1351aa54aa25a41bc4f86595e3352f22e488a68cb13e60c9f96f24a1c44291725e30545))
(k 9 45 0xbb1021bcaaa5e3042d2608a925c3b88b0b727c07c8732e51d2912a2865385d8ae2863985894929e05ba8a3452f2eca386d32cbf98b1435f44c8a2a725042c56f122334ba95745c92829e9786d14b4b45258d30a14e60939139345292ea28c66ac20a90979522dd4508714e4087112f0d62bcb50ae1ec29c249820b725e27ca91824c8538c216a4e4b1040ad224a608da0be8a14e452d49514a08b12444e45956b5d429c9d99a8ba7a06329d5102a466ac2544814d408b2a4a71a2ad82c49f12a2644884a896a5253894a8a16a55ca494509a9c82a4a4ad263465885142254ab89114e4b90701ec5d149204a7a2e4ec3794718612f12a5396e13945c5b8b36142d5352821529484f9762925e85d8f20a745ca28bb3053d1170a0aae244c896252c978852762aa968c20a725e54aa214e4bc4bab628cd5094a2e2d251cb12ea28cad9512e4162949451868f852c25e9698d28ea7860a92948948f21624c93b26a504ba9252864e4ab89112a5e45244a46085897a4ec4c8cb5a4354911ae17aba8af4f44bc5897241cad95123e3347503c9422bc4295b24a22e378978b4ade5897f0b52d2a78a897205c94225448ab68f8730b94d4a388713e6d84f86f2fe50c4396510a2bc0a92f44295716ab09766644f54912a15e8388b9b653c36d1f1072e45183044a86d32253ca89aa5892d0813352b0af25257c6895b4dc4f48f831986478b585390228a3794f0b11ae5c9790d54a4a6829c668be6586aaa209e94ea292927c1bca08bd41c31e27ca69020ee3794f06f15258860ade13e428538b328c5a86aa5aa48bf9292de1828b9b62562c4bc8bb26e2cc3c94b1b627cb79410ad2e45152917a334baa3e1aa06b2f50707525a3784fa8e09c5d99114735c8f09f3450b))))))
(br 153
(br 107
(k 9 31 0x13d26a1961969a94d0f250d1d1223049f9392924ac2dc2dc204a310116e14c3486d2925fcb527c2253b1472ecab86097a14a2e82f49328e1fc6b0c160c27a5eaea16e9a89f93744c2144a4bd05b93e538c1176248948de2b244d0b444094a168897a224539391522544a53f4bc5649794926a44c5a85497a5c88ea8a09727e8993a14a55c19410b13e5486714e5294b0bb204afac25144bd3b12a22ca88770af1629f8a5afa658978c609d2c43896928a2bc3389524c495370959622fa9f85d10a684a286f0cb23a4a92f226608429732e41e44bcbd172545110931295f54f0a90954ec9293709e1fc26a4f93a55c2e91113b294978af10a29c5c946096b62388a729a13a2a59d12f2544a44109da526093526232d7734a52c4988b2a64c4c19952765344084bca522622c368c12faae8658ea2d29aac215329e5c52f12a24c9d90110a4c4a68ca252c08a0a8a14b2922c4a28755845c90126a5e49894d5d45347714d2c225ed29952625fc9a97510a5155f1751628e8d2a22544224a597523a2a496a6e2c26452b12f162928459352a25fc968af29e68c2c5772ce5249784aaa616295852a22ab96e8683045152f4344e8ad1112f4a593d146093304b126a25e2c4529592ea4d43094b10a21a9594527a494b70bd51c4f53f16a4e507)
(br 103
(br 130
(k 8 30 0x2154d47c4b8bb27e26cba89f0da51cab92f16644410a355112862549786a96625647cb7088a0e8684352b1c447d312742dc5c8bb166164ad0a893d4445983a96e2b51311f16e58895a162a28e84bd1120e47471a720ad214af96f23e4bc9e8890ca2ec9a93f16e2c46a92b0ee2cc368e34945052b29e544588db1162cca48592c625c9f8910ad4bc4f8bb23a8f8a0a7a4c41765c89d2f263cb79471b64fc4d92f1c6ab88e93142c5d4a88b32a64fc2c94913e2ec9aa1a20ea1841cd52b24bca3a4a27e41c5b977102274a094513f4345794f0f64bd5d0772924ac578e34e426c868772728995223e4745d85ba1a26c50c8395a20e92854a5e16e4bd411252cc2ec5b8a72f251c2c8db15a2f23ca221315a4448e21452055927238ccd)
(k 9 33 0x3549796a5644d8891322bc51c9693b0f64e4b327a26a8f89a92225c3ba224dc8594915d3344284c96e10a1b4979572564d42d433216ab8a6e4acaba5a1e4a485c89b5744bd3517133444a220ad15c9128e6d84dc4f96a5d48e8d50914d42e49492b26e2344d96f2cc4bd0b0899b6968b10893341dd394948384e45a93b1322c47927a36c669162eea99450b138c28617627c449390bb26c264ad2de4a49da5e28eaf87729a4c45244e4d8a6a3551f066a8e958544db4dc30258c489b92d24acdb10a51c4bd3514a354449292ae3352d04dd3936c9a92b0f29ea2212b4445a916116838b127428e25c538ad26e2b64f43351f26e599290cd524132524b516f4b4ae85aa5255c4b9b60d52ccb90db25e25c6a94723e2dc850b30f2354a50cd27a36c8b4444445b92925e2b44da0e554a290213744c539672ba51c9a92b2ae41c4994915e5484dca3a3a4a84d46a945474a98852866044dd2d1262bc2dd1f1291dc9895d2ce55ca4907256a781663f88509b8b35fc9f14e1372cccd0b32e427c9306f50c1b6539162ba2b44488512627caf17f08b15cbb09b14327c6692e10242c77444a28a94fc1114bc8527e2ba4e85fc9d0f6474aaa2610a0a490a8897620cb88a728a54c9d9350794bc8e955334a7853c9d2865343d8971164ec9492528a4bc41897aaa13b334a50b4a566d89b94e1b64ac4b88b2e44991d2dc4685b92f2a41524b45c96e4444589311a12f2dca50a91e42155f0ee29c389510a955c6709796e4744f8bb27e2229b9660852dc598549312e4a89373541aa55cc0945474949430ee5c4539491c62245294d13a13a1d4669730ce67ca29914ac4196313e4fc9504484926e3552d19a19a9583a92b4943347109d1ecb1866a3a1769f89f2c413a9589599a42cc19750ce1d45c92f41d0d))
(br 131
(k 8 23 0x17a978869250f62b52f04e5ec4a8912568f92911f4e4af11128c3388b11115e5394712b1dc2a68298f1814953f02785f4fc3f8cd18c554928c127216d4bc9b3164ac888de0a92b45795312f4344352907f029d6f414c38be2a61b82750d1465649e9052bc47cd510d2c425451a524952b17751c62d392dc2b2182888970ce1dc3788317cb784353f2222d45e8232eec592942c14e958c790d444bb854d2b17a8f8a312b2a650caa95e4e4c19410b74a42dd47136b1859d0d27a4d4083435294bd4f)
(br 133
(k 0 0 0x0)
(br 143
(k 9 26 0x1771e4a597d22610a52ca70cb5bc4d46597a19c3d8772ae3349599a1accc9692de0cd2752b2b21592929e93535454d4b3062b23344b0668be97866a7644cb709594e5c8668992b24bcba8b93441229d87719a17c2d49d8cd2043f91336c5a41ad5112e224488568ee1b66684e9a22f4af444a28a91350d514e549312765645999614ea684e9224f8244b31763185697213a3d8579260d527427cbb1262149fa2214e928a29b61623b89793b24a22c5c8930a757c4ed3f0ee1ec6d9821662046d99a15e2e46092f12a35468aae0a6a629584995260cc79511661322a45ca6a5ecb38bba9226a9d8ab9960fa2a4b7a5e167514b892b2ae688958a92f659c60b16172524b783c99a3451124a292152a89aa5ba0a0b18db29613e36d2554c36cad19957c11260afe13e688b199a2ea2645ca3a1b615a8ead2888a92aa514a0a6e23a1725993705397216e9b8b7ae615e9898f0af5ec4dc9f10a294a79b626ea489aace2544bcd51372a4354b2a5655436d2528a9c85ca5a12e0f624c669751b62ec5a87f2be59c9d0cb13a5382c4af55c3384f89c9b69b8ab89710a54c4fccb1a25bc5e8b523a33511025cb326a1965d93727cab89517a4b46d8a919a4089a8b30ce5244a84b97a1bc959573541b66694914112b5150513e19a3c8409a219a1a23c8ca2e29d8669552ce5248292b5442751114532c5e829abe9452cea89572ea6a4a08b14d444c475112d44d436ca298b2b629c0663492b2764a949274688a4a6e9c84f9590dba7659ca4a722244088517a6a8668b509d4d52d13b2a641454d35141514a92dd01)
(br 159
(k 5 11 0x3792d1b65a4a09512e24a4bb95915a0bb0b327c9d17a5642ed2916a33511)
(br 91
(k 9 33 0xbb94d5c4a99690cd15255c5c9b68e95d306304658d529217f27c68971292334a29752ae54c3a8355412a6808ab8d12a65dca18d51723051d1132eaa792d4340cd3448993d29615e6d8c14742f55d2b260cb3931292b084f51d10155c949672b25752b0a1a02535470db4e44c52513927a62ca39772b24a4b395124a13e9596905f27a6083f99a274a484acbf8be57c6da9a09f36c9ea262fe2ee958608bb23a4c45c92944c68a1a1a21269595f17758c92892b3e60c9c9475bc27cb49292fe2ec358cd3062e4a3a5a0cd0d154d650d12d45c94916536c2e50d035a5a4486da4a13e2d4bd0d1294af44417c8985097a33457829c4eac251d2d12a2ca688890af1a236d532824e4a69551521795449694738628d692e64f49695116a4751338e67c12c99282524274b929625a6693905dac25784eaa62a4aca6a13e588448a729a2bcaa9532865252913523a928b893927a14e8e8ad29a594449251a25544a8a917a9d89aa9e26a8286897713913a538a3a525544a8a924a2cc58ade5142d2b09490f22a460813aa4a5a634b88588da3545288312a2f45087918212d05e354dd8a1584a92f225a2ccb78a94a42a52527c5a4a709d282a28549a212a29c5489489db2e5c4bc8a72de2d2bb8bd30e4f94914204e9412764f91304a1ac2ea5a5bc92afe25a588948b11645245852d5d427c750b093ea291204faaa448831665c4671691434a4cd8632ae52c6354909d53c5755326a2d265c60863027c1f225771525bca983555d10225cb9a9e968414853442ee5496929e1e43897933e53575161282a28948a9494bb1450bb4b44a9410bb44ccd177252182a492526a344ab8b0aa613a9d86092d2525b4a719a176418b94441615a4a90fa1d43f97129e3044a8b92228ea1a1792925a545282152949712ee21a8e9472a22d4ac93938d2f)
(k 6 19 0x2b925037a4a538cb0bb4a4bb94f07b47432ca94344c8ad27213a17cb388920a66ca993e2b45289b2724ec5c87b0968f66689125c3384e8bb4a48e85994e2525ea222522d559))))))))
(br 128
(k 9 32 0x9d26a29c259132dc0812745d8b312e5c49a96e2f4b193f112a686d12216e6686596252c2749309d30c2dc6d91315e4fca58b4a9a27c61889252568a48ea1632dcb394f1322c547042aa65357f0a79472dc399512c652c658bb36225ca698d19a29c5794912255c4a4668d11762c4598912ae5d49aa8230d3912911d55ccd0ea2f49a86b10e51cb588ead253415e4d42f23d5716227c1294f28e5345189936c5d47f30659c4e8429434a45ac55ca919a8693915b1752749a8d115a11e274498a30b2434cd17a8884ca7a09723c8f94f1761fc9aa265b86d1229b8102429b655c9f9350a9264ba949071a865349f9672969b88721a4f49da8a2ce1328f859cb755cb58a6b2223e588a31374e4cf8a6a9626a8693f27a50d2b1452a65c43594b0a91322cc5e92b25259c9c9110994f413e5ba8e52c5194f12923e57828a762224ed134dc2dcc327e5a8588cb42c11e4d44298912625cada6e51c5d82dc6695516a9b89aa2653d431375ac2b55d0a922454d1f06da764593f0fe12936d4d0b09522b4b31292a61645a94d2ba55ca393b26a9c89c8334a11371b4408b733a1fcdb165584aa86d93b2643025442c8bb1029b8a72ae2dd350db5c436d5d03b08f4fc2c95d2ee29c5b95719a1a4b313f2244594744447c26e5b952a482253723e1024c94126a5245493d0854e4a1a5638c6644d436d1d2dc9d9692924fcb593d5144dc9d9531b65249491305b9454dd4327e18436a1a1662562ccb519a2a50b33c444ae96715726a898888a31865149a9294344c94b19627610e88a7e276a3889a7252432c5aa1653cd7)
(br 136
(br 103
(br 139
(k 8 23 0x15514b26e3f86d2561ac6693d1654fc4484dd651392e5591370594e49115958c19a9f93516e8683689d5a452cac897b324acc19392c6c68664b93423349a8612aa2449c88913aae8aca761722cab08a517658c208cd55c26e3684ac9d25ecc9891715a45a4451696145555d52caa963302134988b2ae25749d84cb421842b49f9752742496a13aab8274993342653d1371642ba4ecb68992964e97530a58c9b8594e41fcb48b4a6e55c4dcb74356f01dd3944c598b512f2765d5690b52e452c6b0494f42e4410d4a2636897aae6a8308b521a6142d9612da4f45ed372d26042488995526e9c93f13d27ecd8c68da2aa5646189f17620d634a426c9e86693d30c9d97f16627d47)
(k 9 31 0xb092904297613cb389915a2945aa6e4e4ac8b392f1421aa8984e4479325a84494a51c1b5291372b53f09487b21c9d95e26e264b08890af4a45da7a10e584349890ba184b495912f3548589104393911e5a8ad1b51744885387d13c308af13a9f848a7a06923c4093113d354a389ea9610e2789d0f62dc5453525e9b84385aa7a20caa89d226949660af4fc5d9375bc17210a2eca14fc25e5d9632d65d46a93f15e284ad89fab29b8b4a860fe5293b0bb55c29c528b312408530c9f59c4d48315106d5a4ab8490aa24cb38a72aa2945d0b92b29584286d1850d05ca6e4fc498a70c259caa8a5256358165390a5434a3935132584cd04c86d23a5ed851ad5842e4811571644dd352ba2aa494b098532e1ac989b92e5373025744b85ab126849e8cd0c2b884fd7730219ccd863d370ea59cbb86733660ca8af620c9589b93155c2e51d6644ac55ca767c172ccb1a2c227255d37564604668b510a284b09a1256564c995d27259cc695115d16a85ad213f4dc56d634a45550d0b49552b20f4564b92ae56c85836a3a2b2b19290920696153921a0af55c5903d96a16c9f4dc435755bc2cc264aa9394fc4dc29139284274af13755cc48adab2488ab9671fc44c1a49d2ee2524084093213a5c8538b227c4e5a52b230a36866a162522645c9661574e4a19252bacc8ab9554dc2645789f1375a4c293d1a95542a85691e132599250ba62415e368b52e42d5395c45eccc9430b952c6ed6f2a26951d05c93f2aab896923a544275394d4286aaa1a979b614705d96951cac90e27e66a564ec3d88f13b4f44f86aa6a1726d9290cd4348b))
(k 9 28 0x5d8ad1825c49a821cbb4344e91d2561392eccd14e14e5984349d27c4f5130bb2262744f96125659c668b31a2bf84e9350da494428b52ae6d8a1a864dc68a5255c54c24a7a1762b4518b527a6184a50d6842ec690bb274225751721069c894aa22524e4b69b62642b49e94e14b5559f089a52598aa85e8d12d21a413d291725d8aa93a59c2d436a7a13a9c84c966034ada15c9d0872eca88991222d49f13d29c4a4a887f2e26d95e1775a44e56d1729a82ecc30bb21c4e868aae252cf844896264598a751c176ad9431292de54d3d4fc1292d5930b73445e90d0b552c3697112214eab93f2fe9d83441a5692ed1d4bc1bc2445642dcc129c2449313a1594bc3705d8b20e4af0911253d33a1370925653d0771cc5d9352c243436c811391826a82c9263f89bb3226e368b516f1a44dd691130aea7a4e89e89d21a2845eb122de5a89eb3e1764bd590d2214369992d224c9f0a9a7216a5854b0b7a6e26e978b19b616a2b45e89d13e4e54b05aa969a8428deaa99b1632ce614979772b2296b98c0ac22aab499d2da2f58d10d15a5ccc292f4fc32d470ae87259cb093f2a624c5095928e5b4c08688522242c9851762f53d07f1765a45bd8d2da24c4392f27e4f454d9b13751c6d044c3a8feaa9a92b254ca393f1554f4b48b71131b4b28b51b660a5216e1715653d2ae5ec4fd691a24d4368b5264161182a593726a51d290bb0dc4384d5392bc26e94a7e124ab972040ab22625393721d7f45c8582d251c256b48a142c32935224cc97a27a8b87f16a4e426e9790b21a5385393222e4584597210e2647719b0ee22c2f50b22e8985b89ba7a27c3489917229c930750292942086b0ca2e45691712e59c5388588727c498890b22bc3f8c68b51b445d130894d486a5221a4d45a88528cd7))
(br 158
(k 5 23 0x12f2a46789314e1ec9c8d10e22c4378750fe2de4e85b93e0e25e93f12f17a48a2e23c29458a4a50c578a3)
(br 163
(k 7 35 0x55c0b72ae5951d10e3053910264416e9ba961a2554a29b62deb583f983182a788913a0b12625fca29572aa624b5895b1a5251d354658122b59626442e66aaae32c429651025147189d1bc2d6b193b1755bd1d09e24c2dc718ca21c9a99f14a1aaaa8bab2257464553296589651122044e94527c2968e95d19e514a49911693552909c96eb389cab22ae92a2e2964793f0a5a2e4c45e9912924acd729a50c5192f)
(br 113
(k 7 32 0x1570872ec4fa5e58c4889709f15359cc08672625cc8735e24cb589b027a5ea799f085564bdb0615706ea796213b4bc1ccd55bc2dc6f0871aa94820cb71624b813a3f96521c6b0359aa2dcc796311625c4992b13e2742dc4f33d1706aa2e2cc4fa1605d2b26aa7e04f27c679392564fd4b0b725213e5d8912724fc8f04f96e53c4b94b26a5ec9f8a72ae10eac8912e258c498b125657858a9a0af0b795e4fa1a5185b8bb50c5951d)
(br 168
(k 7 27 0x12f2722ec4b94d13e5c4b198b2de574c288913a8994514e59c6a8d726e067537182214a1a1a5b9771860a933c578d128a23c4e9a91132e4b4a76264a493925e535570cb42c4bcb509aaae2dd1f060a1a44c2dd2f4a41ae86a961374ad25)
(br 142
(k 9 26 0x2525557b12f50cc58bba6a1aa0db4bcb72e6205612d629e9d84d54f58c56d4b0975bc2dc5549a97133ca794d2d6204a58bb0fe9b88f97126a6886aaae1765e8d714b1610ad36d2f0b71aa9c9830de4d42922b4389411bc9c8b528a214174a11161162d46d1aa22c3b9390972a422ca72c429c8508b1ac2cc5390e2845c96e152304cb0651a21dc4d84130644c29cad1964081b460a5e60cc4941272284439b60fe514368970b74bca98a291627ccf4a42961826da5232c930d525e36c354b32c654c66aae1711725b977302614399690d53429a86b2aa296a48abaa618f52498a6e0a74bc4f9021026689313731a6d8ab88526a204658c130a554a9aca12f5254508504292e514a48d50ad1bcaaa5e0b73ae9793e33c6d84bc972825489794e25e1bc548a71b66085b99629eb185a91624d2947d171492c236cb58a59aa958a30b12ea54c27d6b126534478870b11821bcd711733429d2b1a21826d86a99e28d0b)
(br 133
(k 8 22 0x1aa2945388b12f494a589308527c294958c214a6b8d10d72f43d8a48bb142344cb0b92cc21c17a3591e24c9f8214bb1264f89794e1263d92b1661592ce29c9899e44c4986b27652c4b883354a904b9aa17627ca907535cb10979762cc478978ba1d49593b36a112b3854a2622eac8b08d509265c348892964ac2e9621252253703a9969f92225212f2ecd7166204428c30d22245c86f19e4e83785e8c335c4bc9f0912045051311714c2253709f4fc4786b9264acc10c119666853829a5e6d8a3)
(br 72
(k 4 10 0xcb24a4dca784e9ae11e619431822046a893)
(br 103
(k 8 26 0x6d836c515652aaab96e23c55d371614d44393f22609d4ac9f9352aa21d432520815a414a5485496e6c4494611552ca334baad210a948bf93a5d8214b91626d82a48f2cc13a36887092cda5e22e524ab9652d2185710b709713a294252b496e124549254bca293b56c4bc6d9132d24a44e8b308f2ec5893e11e2e4588f62ca564b7ac6134b925256c4589f1861a44985910a29c308b7166154339550921120895d4a4821caba5e45c599631294dc498da2ae4bc4788712622c372ec55d550d25482a4438b71160c42e94f2ce094898550c25d8ab8825281b4b91fc0da5c89727627c248ea10a508584b12b20da978b310e4185bd5926e4c4b48854acd5)
(k 9 31 0x658a7941171664aa93718d52c524c12dc1b53f172978a7836a9e5a4aab1a0b6c99765ccad9972ce0fe6d8aa8a533ea48bd8d52ba9798b1b652449a9e5cccf8354850da5dc1b4c152c9aa2e176cd8368c135c52ccb0ac86d10a5ccad9672925d88f4fc0b75552f4dc5ac5845293e35c658c314e56c479372f636d634a406196e278634bc5989307f27ca583fb061a2b38cb2ee58c4bd3f14e5ad7f0448b09592ba1985930a5ac9b8b327e978b907f354b39315d456c047af6c69492fe27c6dc4f12e5d99b14e67c3455529697a8614f554c697b11e58c5393f0418db554c18a73364fcbda5e5185652f4941ae36cb389316227c8bb260274588db55432b269796e674b082155552c9f83f84e96e52c429760949350e25ba5e36c498da16926ed899d5c4b18bb82796e30d7f010e4f93a979612f620c499353024fc6594603a96e55454ccb0c2978591691c45858d137214c28508fe2e449aea08726ebda4a5782245496e3045d4d71aa4dc89860835cb3973286c684fca19776345886d16ccf8a49775552f0b3976c082a659d2f2b2604ceb1abd8aaa9e16e6d85b97b29660465cd529e62436a6e0bb1b59b12f12f2da32cc594f554a19460f635d630851aa89a524956f28a1492e2bd96d12e2cc439371ae4c4a193f2d6ab89b864d550af60c538c11aa979432c69d92b)))))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 := by
  intro c p hlo hhi hc hr hb hs h3 h16
  have h1 : 111 ≤ p := hlo
  have h2 : p ≤ 111 := hhi
  have hp : p = 110 + 1 := by omega
  subst hp
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact one_case (by decide) closedAll.1 (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 135) (hq (136, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 133) (hq (134, 1) (by decide)))) (blueAt (p := 139) (hq (140, 1) (by decide)))) (blueAt (p := 136) (hq (137, 1) (by decide)))) (blueAt (p := 142) (hq (143, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 117) (hq (118, 0) (by decide)))) (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 129) (hq (130, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.1 (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 132) (hq (133, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) hs h3 h16
  · exact one_case (by decide) closedAll.2.2.2.2 (fact_or (fact_or (redAt hr) (redAt (p := 112) (hq (113, 0) (by decide)))) (redAt (p := 105) (hq (106, 0) (by decide)))) (fact_or (fact_or (fact_or (fact_or (fact_or (fact_or (blueAt hb) (blueAt (p := 118) (hq (119, 1) (by decide)))) (blueAt (p := 116) (hq (117, 1) (by decide)))) (blueAt (p := 135) (hq (136, 1) (by decide)))) (blueAt (p := 117) (hq (118, 1) (by decide)))) (blueAt (p := 129) (hq (130, 1) (by decide)))) (blueAt (p := 132) (hq (133, 1) (by decide)))) hs h3 h16

end OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1.H4 :=
  OMA.P_Green14_W_3_16_R3_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1_H3_R1_H4_R1_H1_R1_H2_R1_H4.result
