import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H1.R1.H2.R1.H1`: cells 110 and 127 are blue and the
innermost unequal reflection pair is p in [44, 65]. The pairs inside p are folded.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1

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



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem closed :
    ClosedState 45 238 (0x100000000000, 0x2000000000000000080004000000000000000000000000000) ∧
    ClosedState 46 238 (0x200000000000, 0x1000000000000000080004000000000000000000000000000) ∧
    ClosedState 47 238 (0x400000000000, 0x800000000000000080004000000000000000000000000000) ∧
    ClosedState 48 238 (0x800000000000, 0x400000000000000080004000000000000000000000000000) ∧
    ClosedState 49 238 (0x1000000000000, 0x200000000000000080004000000000000000000000000000) ∧
    ClosedState 50 238 (0x2000000000000, 0x100000000000000080004000000000000000000000000000) ∧
    ClosedState 51 238 (0x4000000000000, 0x80000000000000080004000000000000000000000000000) ∧
    ClosedState 52 238 (0x8000000000000, 0x40000000000000080004000000000000000000000000000) ∧
    ClosedState 53 238 (0x10000000000000, 0x20000000000000080004000000000000000000000000000) ∧
    ClosedState 54 238 (0x20000000000000, 0x10000000000000080004000000000000000000000000000) ∧
    ClosedState 55 238 (0x40000000000000, 0x8000000000000080004000000000000000000000000000) ∧
    ClosedState 56 238 (0x80000000000000, 0x4000000000000080004000000000000000000000000000) ∧
    ClosedState 57 238 (0x100000000000000, 0x2000000000000080004000000000000000000000000000) ∧
    ClosedState 58 238 (0x200000000000000, 0x1000000000000080004000000000000000000000000000) ∧
    ClosedState 59 238 (0x400000000000000, 0x800000000000080004000000000000000000000000000) ∧
    ClosedState 60 238 (0x800000000000000, 0x400000000000080004000000000000000000000000000) ∧
    ClosedState 61 238 (0x1000000000000000, 0x200000000000080004000000000000000000000000000) ∧
    ClosedState 62 238 (0x2000000000000000, 0x100000000000080004000000000000000000000000000) ∧
    ClosedState 63 238 (0x4000000000000000, 0x80000000000080004000000000000000000000000000) ∧
    ClosedState 64 238 (0x8000000000000000, 0x40000000000080004000000000000000000000000000) ∧
    ClosedState 65 238 (0x10000000000000000, 0x20000000000080004000000000000000000000000000) ∧
    ClosedState 66 238 (0x20000000000000000, 0x10000000000080004000000000000000000000000000) :=
  ⟨(br 88
(br 114
(k 7 25 0x14a689723846a8c11262f4304e70ee1c25384d8e111e6b89d09d16e39c8d0c11725f8284a333c26c518bf19e39cd919a18e364c90b51c239c354568c133c4b8cd14e3245c95617a384738bf1be324b30d518e3146787b0c53344b8b31826d86b8ad16e21c498af1ce37c6485c8d73541ae4991e2ac708739825d85c8bf1b620c60887192314e30ab16e2644b89115a26c5c8d113a2946c8b517a2fce91d61263446c8ab1821425b8c5192334ed)
(br 117
(k 8 29 0x748c5186304739021ce5e86d02e11e5989f0f61aa4986b9c62fc24c678e921c0fed985d31c24c5f8d711a5485685d9ce31c498e919e2a46c83e9ae30c6684d9aa6586f86f90231cd092e0bf32c638e7264354e107198a35c3a46b98e39c709721ce24cb50bd12627c618cb0cd2246c8b517e38c5c8df29c1d4458a918e30c628e316a15e7086a8e11522cc7193e18e28c8d12e1c22d4cd0d517a304a720c0fe4386b1022ec548b91ce17e4b8638df2bc37c9f0df2b4304e108b15e37c7089718c37cc504c9826b83389d1822b4579261966c85e96615e2ec4f86f19635c569aa18a1d4e9254152658df1d23345a8d71b2254718bf0df2b425c5998a6483a8951423a4518cd1826d8ed)
(k 9 31 0x1ce748529ae1966a8b30e734419c578e60aa2bc890e91aa3e8ad05f2646283a4568b311a2745a9ce1f48b0328c510621ce92e4274234e71d439ccf1421ce5e8738e930cc70950de24c268a111a2b4628ed0f61b44489b1222dc5f8a515e35c970c7132344468a118a6d8254e915a3544d8bf1961945b8c50fa35c7689d32422c579461e47083a4c90e735c6a8578bb3841c23a4c722c354a30579ce5b87499e0ad1ae738af294254708cf1aa2ec7d0e91ce62831ce92ac2bc6a97e11e1f4178d71323144d8bf15e2f4679961d26d8738bb1b63846a9da608a70768d118673828caf3843b46d0ed27c39ca90e118228cbd0a11da3d86a8e61762dc688991861ec368a714a2846d9962cccd0438579ce30c4b8c50af1b63146796a2ecc10b51ce33c628ad3242eced13e234558b91a235c59889142718304e11161826786712614a5b897172344658c715235425c4e8c70c12d4558ad17a354459d21c6648718ab186344348b91363545497e11e2841f4bf13a324608ab097244538cd1c22d45e9da39cd905b8d117a29c5f8b90bd28c38c7d152136628ed1b61b6738718c530c638f21a44a8971320d930c5e8a51aa314688db19c5d82fc689b230c628e719a458334a510e14a5f8911122a46d89b07930c7386698a6584585b9b22845a9921963445f89117225432c619b22642e4bd1aa1aa5985c9ce16e7186c93e1aa30ca306197a39cb527427c688bf1462d47082a97216e7186897a254324c51ce3546c95e3a4df)))
(br 94
(br 116
(k 7 25 0x6899a204368970ea274428a914e30c3587b15a24c3984f8cf1861d47186495e24c5486f19a19a5598236c628b90d118226c5b8ab13a354518b919a36c569b219a5f85f87532c204388549963344e87914a2e4648ad182728304a70853444d87f19a0fe4e86f0a72541d4831961a24b83a9523244c8c516a758668830f624c4f8b5071304e1)
(br 114
(k 8 26 0x1c62e4cb1b64e87d1322a4528770c329c32c7f15e1c65b85f91e17e194659662d432c32ca125c2dce70cb3242cc6f9c2122284598b51b6314738c915e384890a71c238c578a9354354709b205f30c5195a18639c5b8d91922d4708d51b635c6f9821962fc384c318228c6c8b71ce186628af0c1264638658ad10a1dc518b71ce2fcb30933242fc509c61ce6d8f618a172294579b63844b8931522cc364c31da17e2dc3e8ed11e25ccb0a138c2fc5c8e7186384c70d535c35c638991b223c4088512e3843e9824d8eb)
(br 117
(k 8 23 0x499221be31cad13e26c5f8e719e13231c678df1c25c8a71da1826d92a31c628c90e21c2498648de0fe4f8b509518a6c8518b336c39c6289333c768358a313e25c6f87d1c25c84687913e538920922e45988d15a31ccb09b1265489d0e11da3546f86f8a333c5a8d11ce1c23546793e13e2bc648df16a638d90c136c1a26f8cb2fc66c498d11be32c971d414e608d50f634c7686f1222ccab09318232c6a8990bf36c3045490e25c196698ea1966f84198a13e708d11da5083f8a7146304678731b632ccd0a11461dc3087f1da3444686893618e2fc4d96a3242fc9d0c72e4598d90c71da4f8ab1c2314e3)
(k 9 31 0x4d89f0cb35c4c85694a1ec41850966136648678d61dc618951b6698b915e29c36c6099a19a688638d312e1e43387f12a23c5c8cd1526c9da2fc3b46c8db2d46a832ced166628a311a1421da6c8b909120c1c4bf0b316e448508b724c578b503d986548448d93243645994e1ae11e648cd12a28c388c313a18c4386197e11a2fcb909329c2e4cf32c284284d32642e45f8b30bf1aa10c1c8651ae618c90b934c638d90d533c6b0bf0a134c6c8991a43343a8d908732cd10cf12e2e4688a114a224ad37c3346d87518226c5689f126112112304b717e3446d9a60bf34c6b0ab21c19c3c94e11216e319b51662b4689be19a16e698ed1a226c548c10ee21c6d94a1822dc568db1a25786f97213e37c6d8d3364629c209119c284ad17e2cc3e8a50ea1e45189d15e2543284887119e1941aca1091254658871a216a5183595a2bcdf04e986294328508951a20c4368692d4518ad1326084f88d17e6c86c9c20fe2fcab0a1324e30911463445a86993e1e4558d70ab354678e3186274388870d10e32accd17e3241e48f0d331c1922ac6b8a918626c768cf34cad0d319a35c6888f0cd28c388950c215a2ac6b0d32741fce30ab354649820ea1225b84115a1e46a89d17e21c3e8e311e30cb318a08f30c699be384e7))))
(br 116
(br 118
(k 7 21 0x9d11616a294d309f14a2ac6487b10221cc109d17e34ccd0c51662244a891196384608db0d326c34ca70c718a3348b0e109b304bb2bc5799a304678a504a1c45a8c31362143a88b126314688d72a42445d87b0ee1a6608d511e2cc438c712a568b70599965c84e8a516e234698498d12ac538c10952d4d9)
(br 114
(k 7 28 0x1cc558a919e2fc448950892442cc7905325c2fca709d21c2745f0da2ec2ac9b18e314cb1462e42743f8ab1923ac3689119a33c2e4618a918a5f867976428658a917626c6a9891a214c5c91e08d2ac478b91d62fc9305590a334448eb172354ad16a0c9264568d51d62ac418a71522fc4b8bb1362d4518c52bc3ac598af08d3143987514638c4d8cf0be30c688bb16a2e44996e1861fc5b89d16623c498b915a354d9)
(k 9 28 0x19e35c34ce70d720c35c6b196758b70e731c718d71a64e87599207531c678d724c31c690d317c39c6b8cf13a4885d8eb1222dc5f90217e518678d31925384e8e72cc3ac6d8c917e31c57834caf152114638bf1843acb30af1d634c9d354324548d722c708214d11ce4f8468eb12a2fc698811ae0e634cb71762ac518759361ae598548811c62cc478610e625c518bb1922fca70853544f86988d39c7097215e136678579761ae1dc930af19e4f87b0b922c17e698be19e648698579765383f966192718e11a25687389312a34c538750af1267584693a15e658db1321a63aca904698e6746a8a72e434c578d51662e43a8d118629c9f0af19624c5c8e714e6485796e628498c518b15e1ec498bb1c26386108b3ac6882ecc918a3544d8a315219c4f8d314e35c688e11d6428578e71a61d49d18618e3843789513630c738c91ae154538b71a228c4b89d1fc6d96a126344678a318a32c378bf12e1044e8a90ee2cc478d7192528638bf1a22245c827ce73144a87392e14a348b51b6324294d71d633c5389b04f8cf294408c51d61ae2747513632433c7d05f1ce35cbf1c22ec22cab21414e2a4d31b633c758c70ad3249304f9c22fc21ce31923ac678db2bcc10a50ee2b4628d51ce1cc1a8438b71ce234810d51ec274ab09d16e5486a92616e2d4568c51aa39c6f0a51661a4458ad1462e4408ab12e5383b8a718a2b46a8c715639c7f09d0bb354538a911a1a42a4c711636c568ab1ce4783784e96a30c438bb08e1fc3886911625c698699821a6628ad1ce2ac354c727cd90d11c23543f89f19e38c3441d4cb294648658cf0ce344719321aa192678e11c64a8708bf19231c7195a0e72247191e19627c678c71761bc5b84f91e1323e8468a93544a8c91c634c9d0a519638c758ad3142a432ca5176204568d5364364688c518e2fc438d5146224344850d92d427caf0b73245d8e32cccd)))
(br 86
(br 118
(k 8 27 0x364698e518633c2449508726434c81314618cb1121c4408530aa19c268851324984e9c60c3284a916a1b25c8338d33246086094e18e10e659a21824789f05f9b218e6989f18a2a4608910c910e7386996a14a72831cd335c34c548c930c35c738a52dc31c5389f0de5c86c8e53448b0cf0d3364728c705125c31cbf1ce1b23945f89913e29c870d92e4628639a21a64088f182182718f61a61a66b8a511e29c6c8688cf3247186c9aa1865b8b91ce1425a8498ba142608688a716e2849726c35c234df1ca3645385292e2a45b8c711e27437c699860f66886998212e5a8e309916a67976176136608e51162045385d8cb2144f8729862d44b8b71322fce1)
(k 9 27 0x6184f83499e14a499923643149711228c5d89519a2fc598f66494e21c4d8630cb25433c770cd3644585392e1b25586996628c6186c96a19e37cd10a31b26282a4cf12a30c5188b1aa314538d91562d49f0cf23c2bc6c88b0da1a434c629661666886695630c548a32ece10689c23346a86f9b25c85d84e9922cc638d119a1dc478cf1aa2e4659ae0a3384318c515227c3c8ab19229c6c89510e30c4989d18e344509821b22fc17e678e108b314c113e1b2344648b519e638bb0cb264324b70b316e264529be15e32c5b8c9126354b905b9b23445a956718234cb16e2ac294e306130432cd90cf1ae5a87191216a38c598fe15e5487189d0ee2ac498bb1a22946c9aa11a2cc4c8891c66386798a19635c3784692637c4c8b518a618578609862846f8b71522cc6a8d938438c6b8e11b25c9ca1a62e4548df0af38434c7b15625c4586999223c1b46499a38c35c408c93042cc770cd0cb3046f8c91aa234c50609c605213630889324314b51563344e85599e1a6518c31be638658c1152124478df19e2bc7085498a31c508b9394e70d31261ce6b8cb0a91a635c4d8c92dc2dc810d52bc39c5b91a18a608a307d30c35c8f0cb2642a4b90d307d3549f0e72ac34cbf19a1922d4324cb142314609c60992bc438c31aa0b4668ab1426887188138424c3f8e31562fc738d13642dc628970b615e708b91561f44c85592a37c384c30b92a4688c72eceb))
(br 106
(k 9 30 0x25441986106598db0c92fc2a4578de1c63e8648e32942a4718db13a4f86d9ce13a4c8911a22e4df1ce3a8b90ce2047183d0c2244528b518635c6d8b709232c5587d0f2274bb0ee1761ce5c86b1ae184378891a230c324e31be1c66d8738df19e508bf0c929c2845c9361765581ccc90c910e558db1be7686d8cf1be2dc618d717e5a98217636c688ed31c36c36cb315e15e718738f21dc2bc990e71f42946309517249836c8515e5385396a1066582f8db1966285b8cf1ce36c629220e72e4648c51122dc608b51b618c658ea1725f82bce710e3145b8a719e548c318e6984689d1be3b45c85c8e327c34ccf0e31dc3b46f0a11fc30c8f0e32d429438c6193e1425a8ba0e31da274a116a324b305c8b518634c488db26c658df2fc2d4bb1ce6c8498598c51722d419ca91226c824cdf29c4189909517e2d4619a61ae33c698c31be2fcc1156344e10871ce3146b8771322846f84398623c638599b2072338ed0c91f424c638ed2ac35c558ed16619c418768d72841bc6f8ed1e43e8d9174254768c71b2578648ed1b24082bcc9344314314b715237c7687d1324884a8911963045489d29c3b46b96a12a30c64881182152738d706b29c3a8af18e3b49f05b92a2744789f15629c1d4991b230c548d12eceb0648890fa2bc93122364678bb0af3442846090e1067086789310e2a45a8a71764d8608bb16a142708d12dc37c6b8bf142144768b70bf364b90379726d85f8ed196274648c10db2dc244691762a46b8548892342fce10b71b62bcb509b1da384c708933cab1d67284a8851861744087115e2946d8df0db106274438510e2204ed0ed39c1b276952176488579821122a4738c61da5f8739561ce6587698e1ce678679ae19236c759ca3842ec758c31c24c830c678f6384728eb13a35c30ccb1b627c2cc639be39c3b46d90e508338e51923043b8bb1662d42cceb1be1124f8b919e2bc7694e38ccd)
(br 96
(k 9 29 0x14632c32c254bf0d61143c94a31432cbb16e30c1e45b8c335c1ac3f91e18a34c5a8af16e498658659a231432cbb0cb2545785091e4c8628a916e2d4508d70d73444f8cd15e4485a992738d905289f09535ccf0b939c4b8af17e3341065d89f12a1f42bcbf0579065185f92e14a26c518d91e428ccd3143145f96a708c52944a8850a31f45c84995e1944789d0af18c2fc8713629cc88c796e14a2bca10c51a629c7388710a18c3289b16e4c8528528951967385f9722849109716e5d85b8e717e31c5d89d3242dcd105b9920d4708411321744a8bb14e6186285093a679c61c6264688c31a627c378a9156224db0951760cf26c6394a24439cb909b2040be4d89317e308478cf34430c558ca1c22a4558cb0ca33c850678852a4890bf1ce2e4688d728c24c6794231439c3f86111e33c990ab13630c4896a0be1f45c8d117e284970e721c1f45594e14e0e46386917628c5c8a117e718738e318a2845486f1a233cb708910e30c558390ca33c509920de23c679b619630c6d8b71a2384548e3334e50850cd33c4582d0fe30c35ca11a238c6584a95232473839ca91ae36c668830c632c618c913638c4f93a38429c930e709f35c648771863846d96a2bc35c678e7314eb1be0af38c264d315231c5b8df1b210e4785d19e1a6244ab04194a3c85794e0f67085086999e2ac9b0e72d419e3c9120852dc738ab0e72642844c87321c21c4493a2bc708df324364738d313620c578970ba37c364a727c39c1f47389f2ac4d8a5344096284bb19214e698df0f238ccd0ab19638c5489b18e384b90ab142142348c9112264708a918e2d45c8cd3942ec1cc548d1132578b919e27c2986f09f2ac448d336ced)
(br 81
(k 8 22 0x32c4e8cf1b638cb91861be758b30b336c36c6994a29c36c6f0db2345f89f0cf2bc1e4a93142d419ceb18636c810e71725586b8df2ec1c62ec5c98a32c6b8ab1862a4738a51b6638758b51a619e6f834c8d2dc34c758cf21439cc70e31322aca50d303f3acc50e71d65c8759761a637c629b630cd109d1d6116718d11b611a528ab0eb33c2fcb518e2a4739b20892fc578559ce344638db0db2cc2ccb70bf25436cbb07917e6284b8af29c2fce30bf15e15e688d91ce24ca10d90f231c228b30ee1fc538a135c36c344e715635c6f8bf2e4759ca0e53442cc5c87537c558558b935c7186c8e51c62dc6d8d1294344c31d61a229c6f8d70da25c558eb1863646d96a0913ac5984890e36c38c7d176234658c313235c4f8bf14a629c20c53847388f17e33c538b31ae1b633891089196758bb13a38ccd)
(br 56
(k 9 26 0x2ac1d6679721c632ce70659ce4c87384c9964387383accf1c6394b91662ac638ba1ce1c66f97e1ce4a9561ac4d88313e21c5d88f0ee34c5b8a113233c739861c63ac728bf1be39cd705f8c72e46789f1ce2546189b0df29c2acd711e2dc419da1962dcdb0b919633c4f87592a2ac528830c339c5d8c70e534c4c8d72a437c758af1ca1665c87f0913b42dc6589519e3b4990b91a65d8698fa1ce6c9c21a61065c8791da2647586f97e3842747f1861964685c8af2ec6b8549b20b7234528df19e31c9134432c688e31a636c758e11b239c6b85f92a1ca478ab0e72dc37ced0d333c16633c3a8a13944d8ab13e37c7586b1da2dc6b95231cc907b19638c38c5f1b633c528d3037996638508cb274324af0529c6c28708b71c65986585f18e2bc758d70f22443f8cf13a2b832cc71ca2bc5b8eb0fe34865952196394e713e1ce294df0a52fc1226f89d14a2344c8e1344c50cb17637c768b715e1da5f8658ee1766384b9c235c3845d9b21866484e8df18e6d85b99e19629c6d88713a1fc5c8bf2ac32c5b8b917e478658e71da314689d638ccd06c9c23ac6189b17e39c37c709721865985d8af1361b43d9321d6324678d90fe3147311616e698739563b4638db2d434c618e5126166628530db2fc2dcbb0e519e1544587715623c698b70a631c6b9520df2d45f8e52047187386b9c61dc2989b17e5c835ce31be2345f9891862d4298e736437c719891b2274638e70e3294628c30a62cc769a21a636c5f8cd186624718d91a2314299c213638c558b91be2bc38cd10da2fc37ca90e323c528e51b631c5999232c85)
(br 76
(k 8 28 0x4e8a70f624c578cf0b734c7285c8d736c2d4508c916c35ca910e2cce11c62245a8bb13e0942b86f09a1ec438a1126194598d71a62a4c506296e688a51da0b719e428b918a3b43d8751522bc688a11c6668578d31c62ec5a8e10b73944e8eb10e2943d8cf18a2a4e717e31c35c5c8e314a31c698ed0bb3446d8294c907f39c5d8970de2846b8eb0da26c4885095e3b46d8c716e38ce50bb1c63b4738e11ae2dc6798a16e3845d8d70b73145c8c717e3ac7199a658384b917e38c508d31ae3b47286b98636c13e598db0d72947687f1122e4638cf31433c2bcb918e3146b8a11c6688498d114229c5782bcd12e4618d71da15e5f8368c71c22246b8ed16a4f8578d133c15e689d6648338a1334df)
(br 71
(k 8 23 0x5c9ce658658b71ce7587597618e2cced0d71961be7694217232cdb0bb1964485f8931423b4678bb16a7085a8bf38c3b4508e716e6186d86b9d637c274e312a1c6638719662ec1f4ed1c22d4739b21b614e728eb1ce3b44f8890b91ca3b4448529c239cb70b72d45f8658db1c22a45c8e71ae6f8578cb2ec7199a16a156768729ce19c618e11ae27c7186b1b62fc32c7098e3ac3944185d9b627c6c8d714238cdf344851ae39c4384d106144498e30e31522cc558791162bc739d61b42d8671b62fc528cf0d732c728728cf1b63844f8931ae334df0578cb37c5b94e15e2ec528bf17238c708e71ae334a10bf172384728e712a2cc548af31cc9)
(br 66
(k 8 20 0x1ca3ac22ce70eb35c618698d7172234d10c925c548758559a65a8bb0d71d6394688e736435c628d31b2394cf0eb1ca7086c8db1c2156728b31ce3e82a4679b22bc4f8c51a238c358e71ae36ced0d31ce3b47094a6d8ed15e1b47088318612a5d8709a61da688ab19e39c20cd70e12943ac598d91ce2ec558cf10635c91334b717e548c50a52cc6b89f1da15e36cb50a525c2ecc31c61c6284708d73442fc204c51a22d4679221c639c628e613a2cc618e712a314768910fe1b4678e1364c50ca3443d8db1ae16c7286d1762a4528bf1c2648538d119e274488c50da364598e32e418a6d887172364708c317e244738971c66686289d14a2fc618ed16a2cc368e131c1e44a89d0952e45086498a30c368b31ae244769d66f8cb)
(br 61
(k 9 29 0x2cc6c85499e38433c8d0df1c2738810df0e538434893152528548cf1cc638658e7186254288fa1ca7186f93e1b2384db0a11ca6b86c9761b236c769d614a2bc27ce70df35c618e51b231c758cf1c229c718708d919e38c3a8db14a5b88d0a10db1426f8c70a135c6188d1b234c70996628738af1ca0f2658c717e1f4458eb0a137c37ca70df1962acbb08d14a36c358c718a39c7695218a37c9f344cb19e25c718d11062243c8db1ce26c3486b09a1966c8d3176234758d713e1ae5b8ed0d10a51f44b8731d635c508ed1866f85b8af12a2fc4f8b315639c8132432c22ced18a20c6d8e71921ce5f8658bf1b6488a70cb1b25789f0e6184314738811b22a43e8a52dc324bb0529c627c488d90f22a45b8c50b339c708d137cb90eb1c2224718cf1921c26b88b18e34c3b8ab12e1b46c833cc51b239c4483148d19e37c618771c2718a52dc6d96a1663b46d85f18e1d42a87d0b31522d4d91ce2ec558771d639429c3c8e71ae3845296e2bc384508d71ce2942e4d11ca2444a8578e531c5d8eb0eb1c26c99638ccd06b8e71da38448881172152758e319e2843b4729a61d62fc678e71f4394548a11a6628738a512230c6d8a11d66699627c5a8758e71c23b42d4750c922c364b30eb24c2cc9f0b51723685a92e1ce3e86492a0ed3acc50b31a22bc539ca1ce528728db166294539361ce364e32dc5d)
(br 111
(k 8 20 0xc319636c39cbf0c338c4589f0b91e43aca914e21c2e4438a5142768d70db1d4cb1763ac548659861fc30cd716a2fc294d30cb2e44f8408b93b430c36c811da34c4f8b914a31c5b96662836caf0bf32c5d8c70af18e2745a88d24c32c6d8529766a4a10a10ca614a90a534c31cc30b919667820ca9116176408a718e2fc7693614226c448a719e2e46d8ed27cc90cb08d29c36c9f17e21c418cf1ce38ccd03f8bf18a33ca912e16c458a117638c5c8498cf10230c5c8793242846d94e35ce528493294538390d225c2cc30ca119c1e49f0ed1ac2849b1521922fc618cb18a27c9d0c317e4685392a33c2dcb90658b3314618e311a2fc5c8cf19a458e7364204548eb1722345b8d919a2d4488d7081284638439c60d6234538d727cd12a45d85295e33c34cb30b3142488509161923f86b09f29c33c950c92d433c6910e3342dc970652fc688468a11962cc6c97212a33c5f89b3ace1)
(br 36
(k 7 22 0x294768cf0e3394294c30e529c598db33c738a10da2ec758d70d631c709520ea31c950e31d64d8234a90c638c4d8bf09e3ac508c20a13947688d1a64e8509021ca1864e8a50893b42fc610b717e4085b8de38cd90bf1b23945b8ed0751e4618e30bf2e4538db34411a254379ca1ac5b8cf0539ca4e8eb1ae6483781dc9d3946989308d31c7198a12e1567384b9c21d45b859902254528d71763645c85d9d634c7199a658b5)
(k 9 25 0x528d719e548a115e36c284eb0599ce3b46d9721d65386b8a51d64d86d8e71da3ac890a51721527393a0af2ac758ed38c3942f8e70a922c4b8db1c63b4358871ae3acc30ab0cf1d63b49d1a61bc394a51662ec254c71ae38cd90ed0b3394698af14e38c5d8e10d31b219c728b31c230c468a92946d9a20870a92ac7386318634438c4e91a2ece517234c758d73241864e86c9662e45489314a254294738e51bc698af0e53b417ce319e628728e70ab31c6287295e2fc5d84096629c528509ae2e4698d90e73ac7199a2ac3a9ce1e4578cb0e5284344cf0a11a221c6d0b31cc2845f0b5364364a50c519a36439c629162d42f91209d3646688d18624c770668ed1ae1dc5789f314558cf1c215e5a8db14a338b90eb1da1d6738830da1427286b92a1d67086c8771a26784489d3342746689f1e41d43149d12a174578e52041ac448d10fe22c438c30ee20c4f87919e1d6334b32341da6c8e72945ab321ca096718db1ce3845c8fa1ce1962bc4a99a3442f8751b22a42e4e50e52ac1ae7596a1ce5284f8a518a39c468953b41dc448d111a294cf0db0953b4728e72746f0a91d6344708e70ed294344739b227c498688d91ae294a11c61ce394578e314a27cb90d919a39c418d13241da658a117239c718e51664e833ce31c25a8ca0a5384738c919e2e46685c9ae172498344e717233c751523ac2ec668e11924a8db1ca698334629ca27c698eb1721dc334e70e534432c599061d65a8698e51b239ce30509a232c708571562ec718c53b4294364eb14239c5a8c31da384d719e488718cb0e3324688b31c2192738759b630c4f8469ae0be35c739b20d1394ed06b8db13e6c8ed1c233c7d0cb16a4a86d8ed1ce33c7094a4d82545c8c51a61e4619d61a42f85d1923445086c9da17630c689ca29433ce10951b233c448a5106668728e31da36c668fa0e1284498c51da3349f29cb7))))))))))))))),
(br 87
(br 117
(k 8 24 0x638e3043b226883f8750d62fc649a224c8b13a2ec4a8689c61ce588ba1ce15a37cc91d230c719120ea35cdb0d71be2746a8c529c05d1e420c59354718d30ab35c1d4db08932431c991dc37c4a8c514a274b30b10749a6628ad0813245386297638c8d17a0a52c47489d17614a688bd33c19e2c48b1be3443a4d30c12dc618bd27c76835c4f96e1f4458d11ce0d12b4c910638c538649be18e3448f1623b45e9721822445f89916227c568ed17a2e45389d38438c768c915a1923b49f0df1bc21c378fa23c2e4568f61c25b8569aa13a7486a98629c679960df2c4748b915a384598bd1a230c658498a7354254c51da2dc97)
(br 115
(k 8 24 0x5b8e911629c16e4c9461d40c27495a1ca5284b91a0e931cb30cd1ca558911c21a22245287098a1da2049f0bf2643b45287531c56982254334748c116e2944c8ab1da6186a828c651362d4d114e33c468e112a2ccb909518e2b45a9c61c21c25b8e30c516a7487487511a334528d11c62548b2c43442b4cd1d2132618911ae2fc5c8e11c62cca90c715a3545393a1ca6d85a8991723a45b8638e2112558409a22a433c598c72b4528679aa698354d30b11d238ccd1723845f8e52ec354708e90d52e45b8b518a2c4df)
(br 113
(k 8 19 0xd11622f4768b90b9354344a70b526c35c689426f8a50fe7688d1be2942844898619e5888f17a14a2e4ad1461b65f8e13042b43546f97232c468b316e2f424c890e91222f4c3394951ca1aa6f8cb093142224870e53a46d86097e182478b11ae33c708d125c354748568e9304558b11ae294708db17a5486584b9aa1ca6d8791222245f8c31c23b43f8bd2ec3a4468a10ea32c2b4c10cf1862844990628c7085097e18624c8917a638688e11b625c548ab1622ec9d0d512a3b41a25188f2d42d46a94a2fcd3)
(br 111
(k 8 21 0x1ca324b50fa688439da324930ee18c5898a126528688a11926d8e90b518a598708b51923445893e0c5204b70b50e93149517a1d23445e956192344708b31563a45e95217e35c748bd1a23245a95a1c216a6589516e2cc698bd1525c8648e90b3314518ab17a618224369c216a688ab1962cc528598a914a628468e12e45e8e933c3443288d0ea2f4284c51661666b8951b619e558344971665f8648db1c2658284b319e2acc30bd2948b05d97234430ca111614230c698bd2ac1424f8b92a4284b319e132284b50a1294d5)
(k 9 28 0x9919224c478b90b9354468b31ae26c5e8618cb2944a8618992dc6286b9560c9186658d717a4884897e1362ac648b528418a648a11723445e9120b92dcb10cb172354528659561a2618d717e2cca33941a26686695217e608e50cb2ec5886691a27c15a729ae1ca508668e52dc5e82ecad19a2f4518c130c2dcb513a708418c319226c478e106a9ca5584c96618e3388d0fa132224558c312a2cc5c87916a2f4a30e12dc264688e532c2dc6587916a35c708bd0fe488688e116e4e86a9521aa20c2dc3d8a3334648cb06293e2e4e118e21c5e98216e264668cb2eced09718a35420cc116a2f4618e50c90ae3b46287b1c22ac6098e08f31c930e52b42ac6496219a3549b04498a3b44c8ad1622a45e97e1ca1c2638669822fc324770cd25c394c313225426cd50991da509661561146a8c31922f4368a9122394bb0e1274394668729222ec2ac9912e18a648b113a2fc5499608b0fa24c5689d1da6389112e6b9d21a21ca648bb15a30c548c10ce19a09a6087914a2ec599c23541366484d9aa2a46b8b71627482b4c132c4e8394cb1aa5a8bd14e2e4cf016a4089b3b4a315a2dc6582c4b515a2242b4cf1ae26c2cca717a708d50cd0cb3146a8308fe27c224bb1622dc26ccf1ae06d12a638931aa23cb53a45c9a60e133412e669da2f45c8cf0da24412e7687716e264388c916235c5e8ad12a24c35ce9186608bb0e91da3445c9a61a65f8698cd19e2f46b9661a65389d09d1c26386894a0b12dc618710f629c478708a1264598cb394db)))))
(br 89
(br 117
(k 8 22 0x930e937c6b86a96e25c3646b8b112220c6d06f21437ce70e71d25f9223a46c8bf16230422cdf1a638c6591e1be3a4c305d16a16a368df27c37c6b89f29c37c1bce916239c5f8950fe27c5f0a536c2c4354c50d53245f8d714230c608db1f435c508c91d22dc558e11862444f91a16a3a466cd71ce36c468609621aa6185b8b532c23ce11a64e8ed03c9b227c4a87d11236c508ed1060b26186c8a11fc244cb0c3112324528d71da4983e962186354768b11ae3044194e38ccd17a0c5124738430be1624f8db13a284748bd19a38cbb)
(br 115
(k 7 23 0xdf17a2c48b16a2243689f0b52d44d8c912e488491463b4448bd19c398338fa1e437c8512a2741b65a8469922f4678bf0cb16233c8b394184408e905f2c4708cb0e61d2558a331c37c429aa0a632c3845f1b629c36cb91222546a8ed17a5d86f9521da37c518bd11a23c5389f12a2b45b8568db17c718719161aa2f4ab0b51923545c952698d7)
(br 113
(k 7 22 0x9b12236c4a8a712e30461876972384931621cc5486f8c716a1e44688f1623146d8cf21435424cb935c518728c51aa35c378df17e33c7708d2ec37c6a8c7091186608e10b52fc4a8a50c12346794214a182508b91563946b9a61aa2945b85b8ca2a44b8b5156156628bb0b72045385692a6c8bd)
(k 9 26 0x4d8658ca1565f85f9863384d8c319a458328658a26986186191634c830c519e2f4538be1723145e8c31cc2f4ad11a2849f17a2942c8a912219e5685b9620f2244670a515a37c658bd1dc1dcc908d1aa5185e92a1b26285e97e1be4986c8519be4b84e87915a619c21be26c508ad19230c4a98e10a284658c919a25c6c8bd12a5d8458670da1cc4289f0539926088f0c52a40e66a92a192698508c925c19c4b8c10c13544a8b718a2a4314d33341a64a89b09566c6558d09e61413c9716e354ad09519a384c709b142324668912ec364358bb1a64e8468b71723345e946067364668d30c92643246697614633c4f8891564d8e10b71c227c9718e5f9da0358bf37c670f231c4e88b12e2ac648d91a62f4b50c11be32c5e87092a0b937c5e8ed01d23432c951121da384648fe1825384c93a31c5f9862945187095a0e13b4518ad1be4f85e96219230432ced1b22e4458df15a2c4ab0ad1725d830cb917a37c668c711a32c558991625b8668c9196679ca0b9234348630fe25c648c503c98a668628de1724c8488d52d4708668b51c25284997e0ab334588a310617c4b8b91c22fc6796e16e33c6a86c94a3347094212a3b44b8cf1aa19e25c609921ca364b716a3843343b8853149b05088d31c678c11b225cc33a41e44888d12e0cd23422ca11a625c3a4618cf12e1d255876cd83d8748c117a2942f4d9162208208910540ea22ce507f1167486f90229c2f4248e53b4394769362bb0a0d93942d4e91da2b45e8d31823386c8b50d937c698730c62ec668ed18636822da11b2142c592a0c73a4c90df1d21d26c8e50a72c4930cb1822dc3b8931be0ee749061da39428cb9196324588fa0b1394748c92fc2846f9aa6b82ace505f0f26683c8831cc1cc6f0e53843347092e1be5f86684b8cd394244df14a2fcc30b90ed3347094617e548398792ec1442147934c3a4698df19e2ec3b4cd14a2f4a10e91da29cd70e9324db))))
(br 85
(k 9 28 0x6a84899636c26cd90d9314518c91762e43246388b1b223c5d88d1362c46d8d729c15a658d91b62c44596a0d211e658791b61425c8a318e2ecb70659b2192518ad182619ca3444c8364b70d111e668d313e14a728c31921ca5d8629b618a14a5b93a2b436c2ec85354314b10d5196324c70931aa34417ccb18e36c5b8ad1865f8bd06391a30c5b88f1366b9d25c8c116221c6285896a264478c909518a23c518728851f4d30b924c33c8b0d529c508438d314e2544b8a336c28cbb1a21925f84c8bf1a229c5d8cf31c3046c89911e5b8678cb1723245883a96a3445f85f98e4d8748d5196618658b5172314648d114e2ec508b71b66b8bd3b42e47286a9da35c334569b62fc2fcb109b08924c6687d16a2e4d109333c34c19cd11ca658659521da2b43d8a91361a233c618ce294d917a3a4df06b8c918a2fc5885c97613a619ca1ca5a8a30648e52b45a8a518a2ec5887b364548354a70a72c4728bb1ae234d303e9466785c8d116e72c2f8ad17e33c5a85f8cf24c2b4d91523a4df17a7186686c97e3142dca70629b23488d12a35c678b50fa34c408c118e19a33c6b8b916a38c5686298e428df0ad0ad1ae4d8b9112182538569c634435cdf24c3a431c8518a29c668bb15a6a8ed17a1a2354628bb12a18a6b86b9b61be5c86b8d50ee668ed17a509d618e1ca28c2c9961aa1e45f9821a231c1c8d712a4985388d3ac31c4f85189f344388e534c1e4c50bd36c24c31ccb0932b44f8951be5887597618231c5e8609622ece90bb1d661824c658c718a608bb09139431c688e518a5a8539161ca678eb0cb37c2ecdb0c53545e91210219a304cb0762545e8db0d116a588df0671a65d95218a0b11e4cb1aa2fc5d8339be2d43b4d315a18a6d8c30db3ac990bb38ce7)
(br 83
(br 117
(k 8 23 0x468b721c6587d14a12c629ce20c4c8ed1aa25ce31862e44c84c8ed2dc3048913e1324687f12e3546599a1965a8459be0cf32c628b91da25c6f8992c42c46598e1262e4738b114a38c768c71be6b86b85b98a39c678a91a23846a8ed0d11da5a9221ae39c658629aa3846f8cd18e1ce35ca513236435ce30cb1be5a8ed254364678c30e22444189312a25c4c8ed18e344588df36c38c6184e99e3b46f84e89f2d4528c71b614a3b45a8de3447397e1523146684e9aa2246d8b91a25d8bd)
(k 9 26 0x5285b99e30a698458be19427cbb0a51ec35ca903995a448294d31522444b9aa1b25a8a30d916a2ec8f0cb1863546b8cf1522ec6993a1b65c8bd384638c11a209738425cc90a52843248f1a2354106428e109f2846c97214234cbb08f35c0ce6c8d117235c3e8e11622fc5d86894228cc717a0a519e338b92d4354678d117a3643d8971ccdf0df07d2dc4386f9421764c85298e16a5f85f8de23c37c9508707d3244d88f132294ad0b710a2845493a17e364e10b10ce274468db14a22cd70d31be1fc4b89910636c32cbb15a6a86398619234c6f8b51aa30c708d733ce30be4e8cb17a35c5d8db1421c24489316213a5f80ecc117a36c5894a22c2fc344c3192384c709f0fa24c35cdb122284588bd11638432cbf194334618e11162c4b71be0fa2947089b16e2b4669aa1b220c52893162324b509d16a2346d84e9862dc30cbf1162b4499c60d51b66585f8cd182508318df24c2c46198a2f4648d125c19a508c312616e6f8718e10f632c618df0ee20c5d97e0fa2dc5d09327c38cd917a1a26b8618e11ae38c6f95a314730d51c236c638c114615a6b8cd1c631425cc923ce502d45691233c718c70e53546f9261dc4886d8d11861cc698cf1c6428428e110e35c458911922d46893a1a66086486f9622ec5f8c316e1a65a84b9ae384a10b518e37c3b8e12e42fc4e88f0c134c2e4c70a11721cccf0a12dc25cbb3645e9da0d117a2544287f0bd30c6298236c28cb90a51722344286091230c6d85c96e1e45689b11632cd30d31a226c518db11a1e46293a18228c6592214630c6d8d125c32c6096210a244214d09821823286893a1925f88b136196528973942fc698c916225c4e8891ae28c4689b38c0c921c71982234344d51961a632c6d95a0fa618719622fc628d717a244a90cd1ca2f4bb0c51762c45c8e317a2545489738434c5c8a937ce7))
(br 81
(k 9 24 0x9b0d333cc50d331c6b86b8bf2942fc5295a1ae588529a209d364678d12dce31b618c618b913e0c13145f893102344478a909338c2c4718c31b66987196a1a64e86b8c11522b4274b51626c8669761b25c9c21b60d66885c8ad3843849b0c932c17c4e89f11a6b85d8fa38c3447096e0ee3846488d0e11bc3644293613a658658e12b4c30689862846499e18a182678e319232c364c30c32245297e729963945f8e309d38430c708fa0c12fcd105698e15a7289723c38ca90e533c20c5f932099394db0e10873445c86b19e4f8548d10bf13a2e4449ca31c730d31ca3448d0b92ec6b84c8d719e3445d8e333438c678db17627cb539c5e8d50d50fa35c1f4c702698e3783d33e18e368478d513e6d85287d2dc3847385a9ae36c5b91a05b9b26b8e71c22d4324e50b73146a8d11a64e8648e11ae3146a9860c531c729c617638c6b8a51520d21ae429621265b85890630c6a99e10a3147381b8d124c294e31aa1aa5083990618a638d72fc33c5f8bb18e2e4648d51c6668bd3a432c6384d92e2b46798e5e9821ecc58790c726431c6507718233c8934c17a638cb12e478910cd1826d85f85f1b6234488b7274274609c210e7185f8ad12236c628cd1cc384b90b710e31c5e86995a16e468609722fce70d91ce334729760d932c38c679a6314708db17a5a82e4e11a633c658b51b6244668bd30c38432cb916e34c458cd1b620c628e716a244d71aa768508e71963a45c8bd17e3b434c5f91e35c384738c91120e63844d8be294324cf1723a45e86497e0b917a3145f23c6b9ca1ae32c6c88914a11e6283d9da39c638479b633c1da5c8cf30c294768e124c5f8bd1d2458508498b72fc6b8e915233ce31aa2d4df)
(br 79
(k 9 23 0x3046c89d12a32c6a86a97e17e628bd0d32d4364608bd30c2f46296e1962245f88f16a2dcbb0bb1aa2dc284a90a535c19cb50e11ae568b108f14a2c4648bb2e422c668b11a62eccb37c22c528cd16e30c698b91966886185b8ad16a508cd16a37c4487b20c479a224c5f850972126344c90d516e37c608ad1ae274438a5186708678c31dc33c6189b1c22946b899364354628bf1c25d8bd394394344c10c11622dc639961ca25ce116a0b132ca90b937c32c5f8990ea2a45b8cd2ec384659ae19208e6589b1322f4678d734ce702a4b723c6b8bf10e264698699be2b44488108111225ccb0bd10e192738cb15a37cc10ad1c2304658bd33c6186c8e71be30c5e8931ae5c85f8b71522e4214c318232c629aa768688589a62b4768bd0d33142f4c311e32c5b86996a2e42dc658658b913621cd7182224628c317a39c569b216a6a82148b1da32c6199e14a11e6287b142304568b91aa14a678bd33416a39cb11422b435c6916e1965c86b926162398cf186354284cd1c26386a8cd14a34c618a11da12e3b45296a3845e97614a26c5d86199e132638628c32fc30c67922729d21aa1721bc20cb535c6486b9521aa3245c8c10de37ccb18638435c7388926c698748c916a2844b8751865f86b8e117239c5a99e11a39c648c33446685b8d50b72b46688d1c22545a8731ce6c82848d1aa364738cd2ec2242b47f1a637c37c9517619635c6f17216a7085a936334b117a3b4eb0758e5192608c71521ca6b8cb0b939c7083f9d2172768254eb1d2384698ed2fc23c35869b16264708e914233c769620c13ac6c8d5162344768689be1da37ca91c21c2728cd2dc1d64689919239c6a8bf1da344bb0690d623423cc918e1865f8729aa1d63a8cf1963b44c85889d384384e92b4db)
(br 77
(k 9 24 0xb92b4e314a3ac2fcdf162142708719ca2f42b4ed05e8e131c718df39c608d91161bc4c8b52fc758a91c2314568b91ce38c5e9aa18a2a4768971d62f4e90e90eb1ca214d50c73b4588e11ce31439c728a115a3b4488e937c39c628d538c1c66a8e916225c4486f17e39cd917a334bb0c91720e30c6568b9354588bf0b93b4204254b10812746a85c94a1623b4ad0eb17221c4c9122fc718c939c29439ced1be38c648a93442c4648e73a45e9961621e46c86c94a14a418ed0e939c384588bf24c31cd51c61be354658e33145e9ae15a142768d718a1da5f8768b1176354629d20bb3146f8a119a2343a48f16a182768589ae438bd0c50c12845698e0e9354b90e31be31c768ad17a738e534c3a43ac8d1923846b8e50b9334528529961726a8c70e91923441dcb91aa35cc109d0472846497e0e92843accb182334b11c614a32c6a8c93146f83acc11963a4718c91c21827685d9aa35c6f9522f411a35c589d2324418e117634c658d509739c39cc70e93442a4e30c937c5e95a6787487499e3346f8e50e531c2ece309d39c3a46092e2f437c6c4971122b4698c717a5a85a8d519e2b45e9961d2394708c51ce38c5e8be1ae196718cd18a39c698d91aa5285a8cf1aa31c688bd1c2768708ed1ca2a46a85699e2f4b90a91aa274528e71be5f9861be26437ce10e518e3c85d8e513a32c690c518e2fc768973ac1a2728eb2e4334688a51422d43b8e11ae37c768d530c25c758bb16a344508e11ce35c619d20e117e728d119a11e31cc519e35c6189d0bf3ac1a4ed1be608bd116489da6a8d118632c74860962264638ad0ee37c6b8a50a515a7585697239c3ac338c71726683c8ca8ce5d84e8e52d45e9b20d524c2b4b51ca25c5c87717632c5e8728fa1ae4a86a94a17a2b45c8d51ae33c831d217a708ed09d0fa618e738cb7)
(br 75
(k 9 23 0x1c6196728608a938430cb90d52b41c6659920e532ce90a91c6394e7055196394498c537c3a4314668df22ceb08d192264418d510e1aa6186294a274749b61b6384738e33b4588933a4668ed14231422ce313a1d66a87194a15a6d86d8e930c186748df1da354c10730db324498e3186738d91c2638658589723a4324890b91ac2e4ed1c216230c830a938c1165c8a923c394648b12843145c8a10d623c7186f18e214588db2d41b2768db08d384528549d216a658b12b4cf08316a19e6487313a13a748930b93543ac748911c25687289d11631cd91ce1aa718758e32c4d71a21b62c436c2c4831ec3b4568e11b6498608ad0ad384cf0df1b633c488a10a11c44e9921b63aca50e51c2748658d51d2384990e31c23343e89d16a294c50eb1c6394708e919e3246d98619216a6c89d18a3b430ce91222c46b952344bf05a93a32c6a8c51422b42d430ccf17e35c738ed19c3ac4e94a13a2e4628931863a4488e738417c768e111a31439c751c6284e50ed2c4689762f43646d8df1ce142294c31520b922ceb0993a4768498a118a3a4618e7384122194d91b63844c86c952304588349d25f8748619b21bc528cd0d936c738e1172264384a90bb1da7584c98e13a334638c51cccb07299636c5f8b51222c4294d911e3b431ce70c32ec678e10633ace317a344b7)
(br 73
(k 9 20 0x1867286c9da1ca6a8cd0c138430c688ed3ac3a4568a51da354e31621da394db0b115a6b86798a19e35c588911c636c4c8e11a2192608d51d27383388b19e1165a87498a274688d5186294324618a51626098e1d63a4354e718e34414a31ce71aa36c6691e0d123c678db234254e30b538416a569da1821fcb107695a6b8e534c2d4508db1ae2a4678ad1a66f8c31b6768d31c639c2b4df0db29436c5098e2c42b4e90c715a668508629d22644e8e714a37cc108b1da2d4619ca1c63a4588c9182708608891a62743a45d1c22d4648df3443046a8e915a36c738e114a6797e1d22fc5a89914a35c23c728c71d618c748cf12234cdf0e92e41d4738c71b6244294bf1a235cd506a9a22a44c8a1172314698e127458835ced19e2fc6a82d4d33a434ccd0ed11a7295a5d8bd0e51ce314758951723446386091a3b43947586c9da31c699420d316a509c21822fc3148f1721da639321da384488bf0e6274408c10b939cb106d08f284758b91322fc679d218233c408611623146b85a8d318233c631be15a758589c2132688e91da31ce30eb0cd3b4688df0b13a46b9522f4b7)
(br 71
(k 9 21 0x18236c588ad0c134c5a8e50d716a6c86b9aa152748c90eb16a738294c11aa628bd0850db2a45e8718e119e3445e94215a3046c8e518a2d4688729d25885a9ce06334c6d8c519a394a50c51c2648708eb14a3543ace7264bf0b91d62643c8e3152274348c519e768c66b8e30fe39466852906106708b50cd22c394d121439ce90e319e314688e91ae0be528ed19a2b4739b21823a4678d71a220c768e12845e86c8c10b533c6a8e71322546b8ad19a2f4729a65b84a8b517a2e46b8a51a6284768e937c1b25b8529ce214648429722f422c6a89910a2f4b508b1623ac33c851a21a44c8d50bf364668b71b62f4ad0e31d234c348d11c22f49d0c908b0d2758a51723641d2418c934c668e10d31c23447317a5098e1422fc568509da33c438c50a1334708508e91a22dc6906731c2c4d71aa1c63b4668df2141aa758b51da254668e11ae6c87088d1c63146f8b716a264e517a5d84e8739722c4488a90a9334ed1762dc628e7152152668e56c43849517a1721d6738c71625a8d889d2fc17c728e70c722c890b71526783245f1162c46c8c706d254668ce1523ac5d8d119e2f45c8b537c2a4688db1ca3644889d19e2fc5e98216e6b85a8df18e116728e11a6364448d11622f4a50bf1d63245e8d138ccb)
(br 69
(k 8 21 0x364eb1aa34c314851ce0fe364679061b2768bd0609aa12a5b816e759b219e768d32743ac708db2b4274509ae2447182dcc139c5e97e1b239c688e91b635c4689919e294648e33942e47488913238c6b8d319e354509be0d11b63946a87d19e528df0df264648ed0e535c5f82e4ed0d28a9214d117e36c4c8d52b45a8678d717e3b46f9422f4c306497e34c9d0ad2fc619b21da5a85b9b61da7185898a1d63b46d8c51c66a88d14a16a3ac529ca1d634c718c9182254628b52a42c4758e50e5294314a916e34c748e139c2b4d70bf162294cf17a17a6f9963341d20e26a8c90c92fca10cf2e47685306b8d5186508c517e3b48516e15a658e31b606b254e717a0b9192748d51a638c2c4e71b61426b85c8d32dc5e93a1963946a8b10cb34c2b4739c61c66b8448ea36c5e94a0cb1925c8748c9102344870db30c2d4a51821d236ce30db35434ced0d31a23145097e2f4991c2334c7)
(br 55
(k 9 23 0x1421426b8c918a1ca428d917a11a6786b9ce334a1132324284e31ce14a3ac850e718c294c31b219e3146c9220c64e8950ee3545e97e1ce1ec2f8e51be354678cd36c2fc738171823946b8cf12a2e4668bd1923546b09918a2fcd303f8e92fc364c317a36c1fce707b33c668264bb34c6a8d718a398738ed1922c45e8d70a91fc4a8cf1866585d83d8631724886a8bf2741ec6b95210a274ad0eb1a64a8738d718a18a4291a12211a3e89519e3443a8d332c35c628e62f42744a8a51aa2b45e8df19a33c688d619e384628e51a2364748631b61cc5e9420b134434c951523ac2444a8c636c628d91c60a638c358c31a64e8bd1fc3ac398bb17a2b42f8cb264b703f8b115a5b87385b90a4e8659321d6508d707f1cc6a82d47f1621cc6a8e10da36c6c8772fc6498e1d206086d38ca51722d45886931c668df1aa3846b87196e162324728d91be2643949119e6586f8e91963345b8b91ae33c628e11cc1ca4a8c734c5e85f85f93a224718e718e2444c8d319e32c6a8bd36c2a433c689da274568c90c136c39c8d1c21b26a8d71962f4c305f9d216e628cf0e12e42c4d10cf1ca6581e49938c2b46d9ae33438cd32ec87)
(br 67
(k 9 20 0x7395a2744c8a50a50e65085e9061d2668db0a114a758c90e92d47084c84c9c6106628d11da0ee548689621d67087084e9da3147317a1aa5a85a8e90e73ac528d51b6364648e117a304cb2fc1963842c4e31aa338731b63a4729be1521e44e8c506717e3247f11a1ce5a8e10b51c2728264cb1b2688bd0bd1ce3946d8911d26f8cd2ec354354c11be3344886a9763b45e8738e90e31745c88d0df3b43b4db0c13242789117a5485486f9da384448739ca2545e82f99617a5d95a18a37c768c71ca36c5e96a61832ce51d63845f8ed1be334608628e114a2b42b4e31723445a8cb21438c2b4eb1723946183e96a16a748df18e6c82c4e30e532c8d0db1da3a46886718e3946f8b12845e96e0fa13a3645e96e176708e51a21a2314308e1244768688ed1c26383945e93a618318c70d930c5e8ed284294cb0b71da384728e7234394df35c3842343e94a2d4628e70bb3542c4cd0a130c6b8ed0d110a314768e31ae2ec6c97e1426f85887f32c729a60eb2fc38c4187b1925087195a1424485f9b237c5e8e70810b91b2548bd30c658428b51ce364658bd19236cbb0a114a3245e8ed1c26385483a8cb16e758569762846383a9862f4708d3274cf)
(br 65
(k 8 19 0x15a628ad1726f8c719218e4e8910df35c32c6999e19e274d10e51c636cb514213a284739da2f42f4648d71a63b4a907094a284748e711a3942945e96a1c2638628e91ce1d45d92a0fe39c568c71b22f4e30d71427686388d1ce314528b50e918a2e8bd0e73b4294ad2642a4528c51b63b4638d937c3845299e5b96e31c394a512a3ac31c719421ca658e12b44687496e16e2f8e318a3b8d50b5196678679ae0d7214658c72742dc3b8cb3b43a4768d72a41ca31cad152314678bb0852e42a4ed39c1d64c8c512a2a4748b71ae6f8bd30c16e718e518e1ce658cf0e32841cce90d33b4488c503f90a284738d938434c708cf2d43b4569d62f46496214a1c64887d02894a1863a93a16e314b10c516e318738cb25436c738c516a2c4590e718a30c3a88919a3b46a8b72641967583986d9d630c851ce74830c5a93a6b86c85296230c448db18a2dc6499e2f4bf)
(k 9 22 0x699be35c35c9d17a324688648748ee508990d12c428437c7394a3ac689ca0ee568cd09113a39c6b9da11a2d42349d1da3347398e1722946a8e70e734c3c8bd15a548668e733c2a4204a50d5254508768db1625683c92233cbf0cf0f22a4768d11b2384284e916210a384db0a538c17e758b51b22e4669320631e4294671326582b4790ed284748d119a5d83349934c2b43acbf19a36c5c8468ad31c2f8ed2542d41d25f8ed3ac5086b0d9304638548e92ec6993a2f418a4686f8e10eb234a119e32c768cd0759422c4668d119639cbf0850f234c548e51b238cad0ed1822c45c8a515239c688cf244244618a51d639c5c8cf1a64e86d8771aa35c2143e8e738c35c719a632c18ccd2545e8f65b8d91ca2c4678c50d51ec688759765b85d8cb37c2ec2eceb39c2ec4e87b19e314609d21ca39c708e91d66d8bd0cb1822f4628891be36c6a8e519e718c90eb0852ec748399b616e678e3196324d70e313a32c5a8cd1ca37c678d71c23245e98609930c758e30e317a528d11ae394628cf0df22436c3b8eb1c23a4628e51ae4685b8bd284659a61c676834c6c96e2844c86b14a1a639c529c6176618bd1aa35c768c91c26384a8ad1120e61964490a364718e71ae1023546d8699621f4688ed1c616e6794212a2244896a15a1124a98616e3ac658608e333c768e91aa31c2dcdb0cb1d6588d3274394618eb0e738c638951aa1d63a4bb1a2102254d329438c628749aa2c41ecd112a3b45b8768d11ac174e71521ce2dc289961ce5a8758cd15a34cc3264648bd2fc7f))))))))))))))),
(br 92
(br 118
(k 7 17 0xaf1a25186d1222c424c36cd519c24c79334166518fe1a22bc718e12a424c618c91c61dc548e91622d49d15a1ce2d426ccd0e71cc508ad14619a3544e8ad19e2ac7492e1562745686a9463a85a9c2608950649862fc4f86311e2bc4c8579561cc598a30cd29c749be0e72cc5f8891c212e27ccb1a228c2cc498ea14225c4a8b52acd90248930c127c1fc7510e3288f13a1262c8bd0752443449b09333426cb112e314e5)
(br 116
(k 7 18 0x334790cd2741ec4a8db18a6985e83b89f33c5d8b118a7585b8bd17e354629ca658a517a1ec7189b15a35c5f8e518a354a90bb1a632c6d8d51ae5a85b85e9ca1e45f8728b134c2dc7d25c2843988517625c5a89f17a2cca70a514239c498db11a2ac628669663942349b0cf18a26c9f3043141dcd71aa3947385296e16e34c9706293e4e85b97a13a598739762a4669b218225ce1)
(br 112
(k 8 23 0x7285f0e43c8931ce2143b1a2308a10a916e1fc518871d433c6f8d70e22d45693a18639c569b20a11d44e95e10a2746491a0b216e1463a8a1214810d10ab65c3689516e2a47586c92e448578a11d6718729b60e517c20c8915a1bc3a87292636c37c9d0a9112364c195e3286d8d91aa2bc5f88f10e3447b0650cf2ec344e51b61ec438c91465983e87b11a33c33c9d0ca13a3788731430423c5f9ca2bc648eb1424d837cd91aa26ca706c8bf394528e716e16e6786f8b73023ac9518a354b10d51b219c658810871b24186c8ea2a4364ad0d936c688729922bcbd)
(k 9 22 0xaf1a61625e8770689a64a85e8d528c5284a9762d46289f166738a903917a0d517cd10cf176344610811a20be5d8a10a532c548ee1aa334b30cf05f18c952ac6f2f4738c91962942ccb70b31dc2f4c30c91a25d9621a61a65e8771662045a88316e3223c98a19e15e5d86514e2ac6a8b31863149f0af0d12ac4f82f97628c2c4b71921565f8cd0b72cc8937c6b8354d313617a518951562a43e89f14a2b4669b61aa1922fce716a2ec418b106b08d2c4618990bb284599be0d537c9f06487534ca50bb3145e89315a718698a334c6b8bb25c5686996229436c9b1061a64789f1261b62dc718bd0bd19e38c990951f41f49f0e319e2f4418ab37c36cc319c2546b9523442ec37ccf17a1be628b70cb1be2b4a91a23c8b50bd0ee1225d8e312628c39cd10bd1ce5887196e23caf3ac33469835cb719e1bc618b50b73142dccd13234c688bd3ac3245e8a506b18a2f42f4a132c5485b8c33ac3ac648c51cc418a70972cc698249a26f8758619be2fc538d71921d4324ad17634c6d9c64e87185a9ce33c35c739861a2354678eb24c31439cd519e5389b0e719a35c5f89b15e33c539321b613232ce727c34c6a8bf1b627c658ad1ae33ca51662ac6f9820a335c658d517e27c3acb117a304408b309705927c468950aa20c2c44190a186488588b71424e84e9466f8db14e39cd90930932ac6d88f14a274628578d912636c15e5d8db16424c4f9a2274568d18c316616a5d8e21c8418d71ce38c5f8c318a324650e717630c718a51822fc2acd526c38c5589d166334688d704d96e618db1ce3246f9221a23146487d1262bc668579ae4c839cc918626c598d91b638c548d71820fe2746f94a1ae324ab07d1be6a8364ab1825f8608d517e6690a18a18a4d8479a22b4344629323645f9620ca314618d70f23243e97a3ace5))))
(br 90
(br 104
(k 8 25 0x6a32c5b86f39c438a91be384c701a89b64c5b83217624c4d8a23344187087490e18c6489319a2058b14616e314748e11921be5886a8c91f4e30e72fc2dc5f89318e14e718ea16e1a67191a1c65e81d4df16e3346b8d31ce314ab09b0e6284428a908b34c39cc717e18e6a8bd1921aa5d8a315611a2847199a368718ab36439c438811c63846a8739561b25e872992598598e717a28c548ab27c35c32ce715637c71834c9f0a735c5197a13e22c5e8ab1d46a86a9ca6082dc3487f3a44d8e718228c718718e71b2578579922ac34c578ab3841927398e0e120c599ae2fca51b61aa27c7384389531c6c8cd17e36ceb)
(br 114
(k 8 19 0xe130c354870d51c22ecab13e17e5b85e8b71aa364529c636c3546d8ad1c63645f8b30cb23c6b8ed2a427c15a4988330c558db0cb1b62fc6f8fa1b232c6d895194c104a8a51c6618db16e4c84a8ed1c6648eb0ab1b2324758a51b6588498991362bc5b8bf13e22c5e8bb1d62c4304e11b60c2648a539c32c32c9d0db17c768df09b2ec5f88d16e27c4786490e152538b11d6628578fe1f42889111a2bc3a8a911e254cb1b21b2628c10c529c30cad1aa1aa4f8498cb2ece9)
(k 9 23 0x3b4538d72ac3d86c89d3ac4983ac6517e35457838ceb26c25c6a8bf1b23e8d72dc194329c67687d12e1c6648479d634c2bce11aa1265f8768e21da6b8d930c3ac30cdf1da658304e31ae19638c549be1c635ceb0e334c35cd90df1c6324708d93b49504e8933ac708e32cc27424cc709d1d64f9850ae1923f8699323342545997a0e634c368a31c25d84a8c11922cce30c70991566584a992334718e12c41766588d1ae2fc4a9da7383e8bd0e11b21b2698eb1ae1fc234c923c3b4498eb11e29425cd90e727435cbd07d1fccb1820d230c648a91aa304e309f1c62143e9761823244787b1262ec4e8d51d619a5b8991c64d86389314a2dc26cd31822f46c811cd31ae2dc9f29c24c24c8d1362744f832906244354a51c638473966192304658d71b22a42ecd30b738415ec99da16e538e3254e91b60b31aa2ece90a93ac5f8c31ae1aa638cb0cb1b2648324c739c146648e11262646a9c61a624c6c8bb1962646b8e13b46d95a0e931c7088719a2942cc588bf1c228c930c713a2c46107098e3a8638b127c19a748e70813545f9b212639c568910a225c32cd53b43a46c89d17e254658e10d53b4384b71ac3b4618d51c21bc3d8599ce28c5b89f0b73a46b97a1be3346986998e364a904e8d339c6f8ed19a5d8658ed1d21d24f8748ed34c3b4b118935ca71b60759be3a4c31662ec5f8a309329c6c87b1aa1aa24cad1ce34c6d9c650838c669161163d8668e71ae2ec538ed13e2a4254409be36c670db1d20a73a4b30bf38c558a31da37c790671b638c2b4e70e22fc334718db22c7692e0df1da339961566982848b1d638c538d30d32a44089f16e35c6d8e131c38c2ccdf1b22ac204468ab1ce758418c31926b8a70d71d6708db1a64e8708d709939c7488713e3b4658a715636c588df304c5)))
(br 88
(br 114
(k 7 25 0x334528e719e3a46d99a33c718d51563845f8dc94a31c7908d19a31c678a92442fc708ca274688668b318e1a2738db1be314730c119a36c678709121ce5686a92e2fc718e917c1ce5987097e2ac71897122314950cd0db39c5f8a32043847397611a244ed0db1aa25c558bf14a19a738c51464d8638bb1c2146688cd14e3647195e1b6166204e715e3a4bd0579a239c6f8ed18a648eb)
(k 9 23 0x30ce317634c23432cd311e2046398a1c64e8639a21c66c8691562f46689b0509b616e5f8bd0af09526c648851422dc639a21362f4a71661122dc6d91a0a132c31cd11863244b8e333413a6d94a12e146528c71662f46198a6f8718c92b437c26c4b98a1844889311a17a33c638890ce17a618e33343347193a2dc37c6690a08b31cc90932ec578668bb1c637c30cc7192214629820c531c6f8b727c334334b717a689ce0bf2546188d06733c36cdf08d21437c568db19e2ccc70831261b6478a10db2cc6489f0993045e9ce0ea2b45e8d31662fc3d8931b64d8698648df39c598cf18238ca509318e54831cdf17e30c5e89314638c6792e14a39ccd0c11c637c738b31261026689b192629d609f3ac22ce71421560972ccdb12a2bc25cbf37c192738db112116359830e72045e8cd0da388758e724c3aca90cd0b337c698891525387b06f95e31cd10eb0eb39c638a71562fc4f8a10d3324c516e33cd506d9be12a28c37ca515c33c5985f9be6a8508a52bc628668a315a2f46f8b318a5386a8cf19a37c568c52dc1fc6f9ce70833c4f89b16e16e509a62bc4e87b39cc38951a61b44f8750d32b46a86490a1a64e84e9520fa5f84e9323147087089d1425998e1422546488515e33c5289b1aa2645989d18a758bd07513a1ce568bd14a15a6789f17e2cc628384e71a62fc628eb1f41dc9b3043545b8e717a6c9d218e38c28c638bb0c534c3f81c44b194cd13a1aa5081946925c10a698b712e254910911425584e8c118e7385b9c215231c6c89713a2846997e1be1262dc2dc9d10234c4598e2a422ce30a31ecc30c113e2ac618911ce3344499212e37c5e8c11962fc6a8a91a639c4a8ab26ced))
(br 86
(br 96
(k 8 21 0x719d63845585297e2a46d8708951942fc8913a1dc21ccd0bf19a6285e9b21d211a254a51c23147188733c21ced0d31361e4628c919a36c32c508e117636c469da1d233caf25c2bc5e8d91da38ca706791a2f4768b313a3242fc8b1363144f8d11b630cc70e30cb0c230cc71c214e32cc50a33b425c748e11864e8ab0c71da254d31d6738638cf18a39c5e8cd1922cc688eb1866b8538830c321c4989f1021d65e86292e17a548bb05f23430cd70ab2cc35ce11da38ce5)
(k 9 25 0x156708b717e30c2a4cb0ee314688d70cf39c3a4c904d9d2344b309d36c7199a2544689f1da08b13a2bce918a32c6d8508c92f433422ce308d2cc4d86197a1926d84689b142628cb39c36c6b8e925c2f47388d12e7698e11231c6487399e29c668bb0ca2fc548368a90c61842689b14e22c4a8bd3842bcd10c317e334254bb18e2a42eca11a27486885f9d2196458bd0bd39c679220af3a49f18a0c512e5089113227c1ec5097a132659da698528d318e32c678b717a36c488bf19209f2fc649c617e32c3d8698e629c4e8911a224ced0cf0bd1aa3b49711e2945583994e708e736411222c4a9aa0f22bcbb0ce1aa4e8ab0e90e92745589527c1c4548b711a1844499217e6d832cd51ce6c86c9c61aa38c1f4d70ca30c25ca91d21ce638d331434c6a8ab19624c5d8639b62646c86495e38cbd0c715e1c62f49f0956543b86290626431c8f0af294468db344204368db0fa30c4c8831c6344cd0811aa2fc5b8c5186708ed3ac5d8a52343d8e91262646d86d16e27c4e8c50679122945b8c7152274c30e31a232c6d8c53345e8eb0eb1e436c668c516e35c7586725c2a4ed0e9196558d90891223ace7075b2625c458b71563346d8d912a354334a911a344598bb1ae709ca14233c364c91b6354558c31a60bd16633cc91c624c6d8d539c36cd10cf186314548d11c63545d8d7394126548d11ca3646b8bb3b43146a8e70439a230c6a95e1ce6c8529c635c3546889b2ec364bf1da758618d31ca3ac628d912a1a2364c90d936c768bb384a3))
(br 84
(k 9 26 0x32c29cd51b619e5f8bd1762dce10e13443888f13e31419e2dc5e8c51922fc79186254c919629c6889116e1f45983e9c22ac324a50d92fc30c8d0bf18a354950912f4670c508914a6d8b314e384324cf16e1926a85393e1c2688bd27433c658d51b22f4708b32bc33c6d8cb14e354598c52ecdf05399e2946a8c511e2f4d308508d32c26ca118613e31cc90c923c538354d333c2ecaf16e14a6c85b9c21766f8648e12f4e30ab1821444385594a196344669860fa2cc6f88f11627c669920cd3245589f19432e649221aa34432cc31c64686696e08d19a6194e1562dc6889f136324af0db3843146c8df19615628ccf0cb26c30c9f0cf3045b8e12fc3247097a728618df1761a24f84398e1a24783549f18e22cc909f1aa3846394219e354718e125c5b8b30a1112384688c32fc284688bd36c0de1944c88f2fc27cd518a3445e9b21aa33c913ac6b82ac668db2fc488c719e3142fc3b89909926c4588739433c4c92a1862bce30e32dc2346386992a18e628d929c34c66895316394578d91163146589b14e38c8f0d90bf32c5d8b718a36c478e329416e31c6299a26c5789114e4985b9c216e2ac33c7199a3ac508c514e176304e12f430c5789b12a31431c9d095186468bb08715e5586294a176689aa35ce90e91c61f43c8c513618a3a45d8e51226984d95e15e364950d51c633cc30951b64683c8628bd34c7288d1b21b234c3c95e448468c93446a4ca8cd1a616e1823559725c25c890cd23c3a4668f21a64682ccdf1b2378c509b12234cbb0b71dc2ec6499e19a4994216e37c1ece90a125c678519b236c688c72fc204748b713233c609c235ced)
(br 82
(k 9 27 0xbb1ce32c2dc32cc53a43a4d30b738c38ca30d71d226c6d8b71ce2145f842966284334c31a638ceb15e14238c698418bb1227586f8eb1a6738cf0c51d63344f9d26a833ccb1422fc5d8eb0c539c37cd70db2cc3ace902f9a6718738af1a6618ab32438c2bceb1422cc3ac698b31c66f87592e1c6668ab0a10d626c558e735c39ca71860e72dcdb0449be33c558c313a6585d8eb3a4bd0b312a33c234c90c61ec3546590e27c3f8488cf14e39c6b87513e36c35ca330c18c3d8871b67186d95614e196618618d22543e8310fe26423cbd1761764e9d20f239c5d8bd26c759ca0d70e22ec6586118e38ca70db264758518739ae3a42444e9c6196578cf19a3ac6a86b9b6618264d71c61c6638c91563f8748db1d638c658c717610a7291a1c630c4e8bb17e35c7593619e354638719ce32c3a8cd1762ac5e9a618e34c658bb1563ac6a8d713e3a4668db19e628df3042dc37cc10b70db25c3a4ab3142acb30e91ae618338e331c2dc23ce934c38cc90ab1d236c618e32f41966189513236ce50c31423246b8cb0c92cc7d0e92ec2dc4784689535ceb0db142234658eb1d22ec7199a16e1266f8eb1d2394d51ce6c86088d1923f981075244368890bd22c3049d1321f4c68b33a4718a30d32bc6a8698bd1aa428db1360bf64c3b88d0b32846a8c513a1d47188b136758749ae19629c6b8af3341f45e8610ee3144a8db14632c4e88d19a39cd90af05b13a26c5187112a29c288c930c738eb0eb334304d71aa7287583a4eb35427c748bf1b6608d71b232c9309519a2fc698e31ca3246b8d51d6639a219212a628729761ae7187196e0da354cf0df1423647289136c688668329be1be538e70aa314314d91ca36c688e32f42246c89d1a2394af0a30cf2444d89510e1b25d8db1ca324688e92cce1)
(br 80
(k 9 22 0x59875996144368a717634c6d8618eb1a626c6d8af16e6f82ec28c5b9a61a66f820ca3166678d51ae5e8a739c5f828cbd0bd37c758d338c18634c4d88d16e6f8cf17e2645d9da1ae1462f4df13e38c658d30eb2ec30cdb14e3b437ce70bb17a39c559361da5f98a15e2745b89b0da1ec698eb3a438c5781ece32f4678bf1a627c5586a8bd3ac6b85f8d71261f433ca717a1cc5d88b13634ce904f9ae1c66988b1562646a9ce1ae2fc7389f17626cc505d81594e6989b1aa1aa578e718a768df304132678811aa3a4488df0991be126748c30bf11a6a9da1da354538df19e598749960bb1a62acc116637c304d719e3546585d9d21327597a18237c4b8b30ed26c234851961da6a8cf36c13a748c314e6399a1a61d2618c51aa2fc718e70cf1ce354748ed3ac3b46a8c31be39c7d0e713a3144b8891861ce6086097e0fa5d84e8c11ce519ae1561f46a8e91b62eccd3642fc2acd91361aa2ac5399a0d929c33c668ed1ae6193a1965786296e3a4698e70af37c3b4678bf2cc1d64a86694e1be334791d236c5b89b1a638cbd3843a47387b1661ce6c83a8953b4658598e913a06085620436b32768cb0c136c430a33141d22dced19636c629761aa1aa668769be364298669b627c658a30ed3146b0cd1b6558608599ce36c518df1963a4bd0bf0c1186638d90c734ce30e70b319c629c21a61a6638bb1b21b4518e715e334658e118a679920870a313c629d61aa488e7146278c51ae608738cf3641cc39c4f0813ac4a86b9b22a8d313632c2dc628cf1da35c4d8c3196368758ed0ed35cbb0d71821aa538b31362ec6590a1d239c518d91c623c7687394e32c5d89b1a64e86b8598bf39c758d51966384e8d3324708354eb1da3245b8e11a6364af0e915639c3b4bd0a72cc29cc315e31c708cb334132558d71963846a8c715e1766485399a314748d911a0e631cb737cd1)
(br 76
(k 9 22 0x31c768b71ce112698cf0e730c718718d713639c6987496e28c32c7494e1ac35caf06b3b4bd0e72cc558738d336ce119a34c6b89b09713e4485d9c617a518c718633c28c7097e0c3394768e929c1766591e0c3334638bd2dc274086669d22ecab0ab2ccc50e312a31c618bf16e1b6518af1663b4eb0cb13e1965d8ed0d33146b84296e18a18a408731964d86b9461d61b4950af31c39c758729da27c6d8d718a598678759123346286513e26cab0b31da314678df2fc27c728e719636c578ab30cc90e319e1c633c7d17635c4a8bd1d21da33cab0e90852dc5e8c5156698678cd16e648489b60bf33c6b8ed0fa36c748bd3ac1465d9c239cd909f0d732c28c950e71c233cc50a330c38c7d0699da38c6f94e14e2f44f8c51464d8758e31c237c4d8c914e5f86b8a717a31c768df1b2578768bd36c2546d8c71be24c629661ce3b4618a719a2cc7589b1be5598205133439cd91be0af1dc628830e229c9d0d9194334628a706a364729020af3b4618d9192384cc98e1760da2f4df0ab3644e8a718e4786487697e3846c8e91ce36c5e8d70df2ac1d4b72242bc708ab1ce2fccf0768cb39c538bf1be394678db18631cc10950df2bc0925e8cd28c468669863045d8c71da758518a738c394394e71d629c3ac8d1c61ca6b8719820d239cbd2ccd1)
(br 74
(k 9 21 0x1ce1ce2fc186738a318e364a71661666d8518c3394c116e758e51b21165189d08b16e3e85198634c4d8db0b73a434cd73242cc7385f98230c5b9c21ae32c26c5b9ca558749da1b235c3046188d33c478691a62ac5b8bf1da394af1be1b62fc608a7186156698df16611a2ec769d6176214648ed1c633c65922192274d908b13a33c698c118635c728e93841ce4e8e51a65b82dce31a63a4304cf1861d234ca70e9394768bf0e532c6c95e6a8648428b33ac3ac930e330c324db196186304d914e08d3ac6d95610a29cd306994e2ace90eb1ca2cc28cd90e526c4e8a71d27098a1a616e6f8cb1821b2748579c609f136698df1c63a4599ce1be2ac5b8d33841c43f8df18e166738db0df32c2ace11d234c769d612e31c384c10b734c3ac749763643aca3324bd06493e0d25e8d309f2dc6089b0d317a6184f9ae18e304e70b719628cbf08b1a62fc628a317630c6394e1ca34ce10bf1ce1aa498a31c632c6185b8df34c34cbd1b25781a46b8e13a229c3989f1963a4df1ce17a02c738ed3ac39cd92acd1)
(br 72
(k 9 19 0x6686d9d639436cd70b738ce31d62bc468851ca32ce70ab13e2bc5b8e53b453826cbd0bb35c768274cb29c2bce31a6194d50af16e2cce924c5e8e314639c658d311a2cc6d8d715e708668e71a638c748e12fc3346a8cb09d2245e88d1d236c3b45b8bd2ac698e718e6c8394d91c22f4638db1da38c698669be35c749860db2cc5f8e10890ab394439960bf2aca71ae38c35c448bf13a334718e53a43346587d1ca3a45f8e317a35ce70ab13a38c518af30c6f98233c1f43b4ab1763847185596631c2f426ce31021d44e8e11765b83e99617a3b46c8e51ae38435c7198637c2dccd2242dc598891da2bc6a9ce1ae32c6388d1c62cc394ab0ed2ece919e649ce5f99a38c6c8eb18e3544e8bd09d3246985398219a1ce768db1c23246f84788510e5e8d528c3045e8a71d22fcc305f9d617e6f8c31a61be6b84994e3247685b9b2558758df14e274768bf18e3949f0bd1aa3b4608a710a1c23b4599ae5d8cf0cf0c13b46b8bf195354478b70759aa728739a6384354698bb0ca29c678b311e4e8d92bcd1)
(br 70
(k 8 19 0xab0a71ce6c8bf14617e39ce517638420c768e93ac3945d8eb1564d83ac850eb31cb30a315e17e728ed1aa3446d84f9ae1366185f8c51da17e678cb1b6558429a61aa35ceb304214718eb1265b8df0e90eb3543acab0eb3846f8559461c6538748e52fc2fcd905398a6b8438cf1d635c5f8e31be6086f8559a227c608d514e39c759861d23acb70811b23a4af1a64e9ae3a46f8d31a23845f8698d11ce3ac6a94617e608739961b63a4698a326c224658c10ee2ecaf0e931c3b432cc51aa2dc688df2cc16e32c3887b1aa748d11ce25c758e10cb36c5d9561862fcd90c30e73645594e38ccd0ed1ca16e738739c21c26f82bcb33542bc4f99616633cc10ed0ed26c618c13a428cd91b6166166738cb1862746d8bf3442dc478bf13e26c658d51ca344748c138cc9)
(br 62
(k 8 17 0x1c61da394678599be448394893a42cc4f8af344224e10448ab3145d8d11266a8448689666683b4c91ce38c6d8e91aa35c678d32dc34c708eb28c224384a313e1126a8811a239c748ed19a6c8a70e2758c50753b4708c31aa1466785999214626c678d11b2728bb0e70c524ce924ce729c7689b12e156658e90ed2bc3b43a966156648558c91c25d9121166d8578d91962fc6f0b31da314324e91a21925f8db0af38c658e11ce364851be6082cc931ae3ac3488b0471064f8668eb3247385b9a61d23ac38ccb1822cc304d50cd2dc194608e9394618698831c263936668d31d61d66586118e30c2dc810b72cc398599821d22dcd925c39c2ecb711e34c4f8eb0af3443b4688bb32c708c71e419a738eb0eb3a42dc6691630c39cc11da1da579561aa33c658224cd3846b8729b6166578c729c39c24c769a2394628419b22dc718d528cbd)
(br 68
(k 9 20 0x16e5f8cb05d9ce31c5f8db15e10a6783a8e1394c10d737c364738d318626c6f8511ae768478b31da364214d70bf37c3b4810d638c5d8cf19619e1966f8d91ae30c2bced1b61ae7093a1c63a4598871da384759ca64835ce91ca32c26c6b8e71c2608708ce1c6498608d918626cdb0e118232cc70c11962dcd30d71c239c749be19e1926f8e11861fc718c7097394384d31b25797a658df1c23a4608ed0e124c6c8728bb1b24f87096e1da1d437cbb3ac32c6489b2ac27cd309f1566b8428e11b25f8658b713624c758cf1a6618608bf0eb30c768d318e2cc4389b28cc50850c53ac5f8a71a61ae728559be166638d90d92dc2ac708b316e29c4d8d31ce5e85b8b3324d50bd16618e1764f98a3b42cc850ab22c2145e9361a639cb705d97a578e514635434c738af29c39c2bcbf1d623c718ed1c23946993a16e274708e70b32bc718bd1aa10a768d7156649a212e30c38c9b0ee2ec698a71ce1362cc931b237c68826c7094e1d229c31c9b2bc3b4931663446d8e32f436c7489b1c233c618d90b729c738e30bf3442dceb0e13046993a15e38c6a8df10a39c499461c21c6384931ce34c618d9314cd)
(k 9 20 0x14e728bb1921864d8d30ce36c37cd10971ae6c8eb0e71d625c678d919220c7688f14e2ec6a9460e70f25187599637cb309b1d208730ca719e2ccaf09f09f39c32c650be1fc598728d12fc3b4af0d133c6b84f89b17e2ecd50ed1ce32c688d71665e8748651ce3446799a1661d64989b1aa1ae3b49f19e1ae39ca73146f9821d213e4d8a311e1d25585d94e33c5b84d8e11d623c718a719423c53875b2a334709a21a2598cb05d8ed26c394d10ee33c6c8cb1a62fc30c208590ca31c678d31361ce26c678d3344658689265385f8e71a619a4d8cb2ac1dc728cb2ccc10a314e134718e71922ccdb09b0de2dc811c23646886a982538eb09b1d6668ed0ab1aa34c538c117e4b84b9be16e6786c8a71c63a429cc10d92ac689261ce17a4d8930ed3ac648a72cc3ac598a715633c738599be4787284b8d33ac6a875956384638bf1b230c669461360de2f8c312e21c304d31b12ac39cc91da4f8cb314850679d60d73ac38cbb314768e50e317a618cb0b718631c538ed146668668eb18a1e46f8d514e38cdb0e71d61ca5f8af0c53345b8ed1ae0ab2bc758c51ce35cbd3a41965e8a31ae37c35c629aa1762bce919e7086682599e3143845f86589316e7288f30c1ca3d8e135c384db0ed3a418a6546683297e214b70de30c558bd1c23b4eb1ce6c8d30ed1962dc718551463546d86d8af16e4d8d90771d26b86990616e5f8418cb11e27c578a330c37c478d517e2dc7084118628c146618c63a46d8518cf2acc53243b4718cf1ae27c33cbf1b61b65984d8bf1a6384769d214630c418931d238c658eb17e384e70870e72fc6786114636c538ab1d6628df3043ac648bb0af3346c86697a19a608b30bd15e22c5d8b31c6708768df1b6538708a717a2cc749ce1aa29c4f8a30a33b46497e0bf37c24ceb0d52ec6c865192334354af1c2558d33449d)))))))))))))),
(br 93
(br 115
(k 8 21 0x13232c7289d0f21f4558ed1d23842546585f9c61863c84a8a51fc3e8659ca2ac769820e32e44a92214a29c388891562547489b1da3948b1b618237c4d8b90ed172658659c636cb109b1be384538db2cc32c588931ca2ac708639be34c264cf0993b46b8db2d435c608df1ca36c598c31723a4679421ae34c488b916a1c26f82e4b532c32cc709d3aca90b1132254718ed0d31fc5a8c70c130ccd0990831325b8d710e29c6189b0f23a4718a91c22ccbd0d31823ac548d70d719e4183083519e35c990a932c1dc398cb1f45f85b8a91d22645393e12a2645386912e27cb90b136cd5)
(br 94
(k 7 29 0xab1a623c438b11521ac5a8831c230c638c913a3346786b99625c4f8d50c913227ca713628c6c85785792a15e6a8a70d619a458b51461e43387b0cd2943446a93a2b45b8cb19e284e90a12cc6d8438d51c2093284d71621ae6d8b315a7286a84a9a2324708cb0d10d92ac3c94e2cc3a49b1061bc508db19e31ceb0c91ae20cc78c309a1c230c891d21d6568b306a8af20c6b92a32ce3)
(br 111
(k 8 20 0x152578e51c22cc3447495a1ca2b4870e91a23b8254d12242a4224e11d25285299212a2ac678c31662b4748871c64c95a2945987711e3a4708c91361ac538af22c36c648e92d4126458b52442fc688b50ee21c3f8a31222b45996211222c538870ee30c3f8a31222cc5a8ad14a5c8488b917e2d42fcc90d12c435ca515a16e768b31c6132324c31d2428244db07b324748d10d12ac618579d61a6598a916a2e4a103845f90a458ab0d21dccc84594a2dc2846731c394cb)
(k 9 27 0x1a638434c34c4c9362c46882ac8114a17e679c21d25c86896632ccd1b2126196364668fa5f966528850e21f43b8a119623c27c9b3a4304d107706f2143d8a333c2945f88f12e559da19e344768a11566b8748cd29c3b43b4ab1422c44b8b91a22fc538d725419e2fccd1b21820ce698973b4688d714e116294af16232cad0ed1d23346b8699c225c0de698a327c3a4768ce1b26789d2d408134c4c89b16a17226c8b04a95ed38204bf136319d21a64e8a71a22a4418cb1ae6a8648cb19e0d22bc5c8d73442e45986f18228cb106306335c990c91ae2d4529da1a2304e10b919e3a4658589a22d4709361ae32c6895a72826ced1d234c508d916a32c4e8769ae182384698b51dc3046b8a31d26886b94e1c22d49f0ed1b23d8364ed2b44a8748d11c2728729aa5b8728d91a23845887289d11e6b87494213a214509da13e2846c8b90fe23ca70ed14a29c6a8b12bc5487699a19e2bc5c8d51d2304728cd2b4c30ed0711c23b432cb50fe16a598a314e254e90a71362e44c8a512a2a44198619a4486c8cb2dc2d4384d933c29cab09d28426c5b88f10e13e2fc708ed11e2045b8d51d233c851967298e0ad3a42fca51ae334418328d10c12b46b9da1425888709939414a608e51aa34c438d70fe5b86b952324639b60fe1aa578d717e186768618d71da4a8324e51bc35c910cb10a5c8ab04b90a20c558e11722bc9d08f095364b50d91722ac6b95a7185f8c707935c4d8cd1da0f227c588a93541e4a70911722c45f8a70d51b24a89f19e1f4708b31da5783c8cb19224c6d8b312a438578e917e3346586196e38c5c8e116635c7693a1aa2dc3f8a718631c3349b0de384688ed25ceb))))
(br 89
(br 117
(k 7 19 0xe71920d616e518c91ce628649562fc6686698618639c4c8ed146334498bf20c6b8738b727c3b4db0ab11a1964f8db18639c638fa6f8bd1a6334648e31ae21c4987f13628c334db1c22fcb10d716a39c6d86f9261be5e8ed2841525b8c10c113c488bd10a31c4685f99a0e3314768db28c588e7254314608bf1ce31cd109d16a2dc6188d18e1b2324c5162254e9)
(br 115
(k 7 17 0x32c4c88f0bd2dc13a6595a15a6785e97227c5f9ca1ca2449b0c314e2744f8e92bc558a10b10c9234708429a22fc3a4c503b1d42fcb50fa192578a931c16a568b7083234508559521923948510e2bcd33a45c9b63a4811c229c384a90c72c42c46391a22c5b84c8a91d4508d30e51625e83784c92636c418b717a2c4ad0a91c23a4ab37c244d7)
(br 113
(k 7 20 0x2fcad1b633c5889b18e344538e117a182628578c71c26181e4d918e28c748e51a216e568bf0d117a328b135c384b90e51be3645190a1be35c768a50fa2346295615e2e4708d715654862870982364548db1621b26b8d125c3642fce1146294558bd19e36cb508d1be2d4304c51da394d3)
(k 9 27 0x32c548a50a533c4f8951b226c6098631c3c8678c691a3342548f0c327cc91621825f8324cb2d425c468a72dc324bd0a32e4e51561b216e728498af2fc508a90e52745a8a519e70832c498af1a2668d91621ac508990950f630c5887731c15e668e12fc1e4b70af19a2e45f9ca0da2bc5f88519a4b87283c99a2fc27caf1362c4508e1274314428c712a384a70931b2394458a71422dc6194a12e23c364af1ca18a4c8b117e5686c832996182648e10cd2943244c95a1c26396a0c331c578cd33ce90ad1d233c22ca309b14a2e45f8e913e30c628e1122338cb13a17e33c648cb394394708cb0e1314568a91426084a8c91b22f4498c33341c2192668d93a43e8519721b2508629262f43a4c314a578708c319a2fc274ab14a639da0a1234314c90a12ac688569b23345f8a50659da578314ad33c638791621dc5b8a70cf17a708b5172394d30748fe1d24e8569ca1d2394c104f1ca2e46587f056578d315617232c588d11821f45e8ed0c11967283f8e51b4558769a62b5b10d11da668728ed1922946187d31c364728b11962b4768cd28c2f427ce92d42ac318ed0e2172698c70fe2fc588a70bd30c6892e19233c5c8b713e2ac608bf1623447335c334384488993945486f0e51825787695a1ca528c909726c558a117e15e284d30e51e4749b60b9156328771d21063a45199e19e1dc33c3b8f625cb70e11ca3347491a09134c66897314314678cd1ae5486c8b903c9722dc831d2334c309914230c549b617236c708e92c43145b8e916a36c638e11625f8728bd0d31ae48876942364558b51d21ae668b10af1426d95a17e2146c8e90ed2843a4990cd33c3a48d18e384284d30d318a578b526cdf))))
(br 91
(br 117
(k 8 22 0x1aa12a538b90b918c1fcc50c337c314618d51b43646a8c917e1aa538e113213a4a8ee1b2254af06d0ee568408e90ae1ec738a7172384658bf1823549b0c523435c748ad10e2e43d8e11323048f1b2204ad12a1dc448488df214314b90c51fc4686f95e1221c48f19b28c658971867185c8e712a2242e46a94e304648d30d711e224ad14625c2b4e30a73845093e1a63042b49d1c629c4c8bf1be2d46b9520ce28c2fcc115e1ae408304951be3b89b11a34c7499e1c239c5489916a3145c89531c26c6b8e715a6d8ed)
(br 111
(k 8 18 0xea294689d236c518c3126508a90c90bd192508a90c31946892e0ca488728a52c4324688d918635c538931ec35c688bf1a61a2578b515230c4d9c60aa30c6498e18614a628a717e35c738e91a64e85e865384324708d916a678688bd162364738c51423a4618cf1c25c81ecc908738c588db1d218a344244c919e38c749361d226ca70e31d26b84185e8d22e4748d61b6738729c2408448631362fc6c8cf0d117e35cad05e9b2538db06731c3a49d0b91a24b8b50e939c2f4d30e93b4ab)
(k 9 29 0x529922d45e89908e27ce30a536c5086297e17a344ed0cb214294d70731ec7914624c38c4b8c917e1d2558ce15635c38c9b1021c4508518cb3b425ce92741367489d1965c8749861da678e73645785f8c508f1c22c46d8910db2344385a8a52fc28cc90c90c636c9738c558d10c90e61926c8851462c42bce104195e324973b433c6a94e19e1e44387718a36c5a89514627c498a717e508498c517e3549d0e330c384618a335c2546481348f15e7189d1da284558d139cc10e90718fa3a4678db2d45e8b112a2b43049909d1cc24c658bd10e468850d908f32c679221961965a83497e0f2488d11321263545f89914e608b11b63a45694217e3544c8e31822c46889f28c1a2658db1b238c3544b97a11a4282c8f628c25c992bc18a5185e9b22c42bcdb06b34436c8f13a2fcb90e31b632c314d90951ec688ad182234c30c30bf35a608d50bd25c24c5e90e24436c8f38430c688cb17a29ce739417a718d51a21c65c8cf1da1ca354e114a25c5583b4af17e24c558e13043b4478d51261a2528b51862e4d91ae5481ace912a2944e8649362a4558a31ca33c5e8db0f63843844d86b1b61ec4f8cf0b50db23c7d0c92f4438a314a394e30e312e3a4708d92e438c5a8911423046d8e11d2364c50b915e26c6c8e31ca3847399608f39c719a21ca6a8528a91621a2618bd10e25c708748cb1a2559da638364e90e3304638509c22a4618528e333c658c908f07d3841ace9156324658db2d4384164e335429c344af1962e44289f1bc27c5a8e31d2244618db39c0d6738db1c25e8214c116213e5a8b91562f4d715a394d3)))
(br 85
(br 117
(k 7 29 0x5e8af0870f62bc3b883152628e72bc45897326334608630e634c648931122a44f9aa15a23cb50e931c314314d50d139c344af1b631c9b0bd37c364739321aa618578438953544086f13236ca10b519a20c4c99e3843446f8e70c9254678e119a5f8748af19e2d46f8e115a264b90ad1aa37c698b51723345f89912e31c6d8cf35c334304e911231c4f8d31223845c8db17e30c3a4d9132538314ad16a2a46185a9be2344c8b914e718ed)
(k 9 25 0x993b4658d51c239c628c90991c2354648649227498e24c478ad028caf1b632c708c919e768c317e1b624ce906894a24c628cf19228c5489d17e27c638c32843a4ad14e1a20f21f4cb073294618e11aa1a2538539621a24783449718e29c9f0c52d4569ce608d5132658930de2944e8a71c233c4a8ad0a7186628658c1344518c917e07532c6286298e2543f8c914a23c5e8933a4344d71b6668b90c312226c4389f18e24c648a119a19a708639da2b45a8768e119a2b4cf0ed10e5f8e73643645e8bf0e72444e8a312e18a5a8d71622bc408c317271873824c5a996314ed19a324528a718622c314608a51ce334e90468cd39c5a8c919e478628e71d26b8628a52e4142314cb2f419e2c4459da2945e8cd192284a30cd1ce568678c50c53b43a4c70ee18a4385294618a6b8b519a2e4548c91ec1d2588db1822f4548a5089152738c93541966282d4ed28c468d538cd30739b22f4718890e115e2444d84597e2a4d10bd34c2a4cf0bd07515a688cd1c64086b8751ce6582bccb1b238c698ad1c23549d0bd0e12944e98e17e384579320d12446b8ad13631c6d89915e0ce6c9421962f46b8d51c66186888b17e1a4508790bf2644886899a25c3846590e0e65386a9a61a2568688ad1aa5186598638cb106399633c4a89b1c62b46d96a13235c6d8258c32c45f85f9b217a2546b8a1244ed0b10d51463b497067254254bf0951da488b519e2942f4528d91aa2d44390610e2fca704197a569723a4df))
(br 83
(k 9 21 0x668384d33546b8709b21c2354a317234432431cd11aa17a708b50972b4324a50689923347099e19e6999a3846989b12221c5289515a25c4c9621a23546989119e5c82b4c911e11e31c6794a244708d11aa284658871526d9be0bd33432cd917219a678a918e34c568d730c608678689a6354608678c73242b46c97e1be2b46a8a913636c4f97212a2b42bccf17236cb50d5384619c61aa3842bce30bd35c324608e31c244926354284e10f21265886f19a38c5289d2fc3047193e31c37c528d719a6889b0c93142f4528c518e6d86589d0ca2247187d14a27c26c528d930436c628d72b46384d8db1c2344a30cb2fcc3394324618ad0c913e1a2658d53345c8728a512e6d832ca91a236c458d714227cd31c618ca91ca2c43149314a1266887915e0a911c4787d30c2fcc90d125423c6b91611e3246194212634e389a30721a44e8a10fe344698d61263143e86b0ee3247b0c915a7198219e32c698db37ce706998a18a384698bf31c314d108b122344ad0c725c3d80e66599227c5089317e294569ca0da2445189711636c7187b13227cb90d318e6b86d86d8c911a1ac3098e2944b8951ca5a8508439ce1024287393e31c5a8e50d111627c930b50d327c728c312a2fc3e94a1c6294770728e727c5f8c71d439c5298a608528cf1ce35c5c97a1ae31c6189716a2643f8bd0c314a4689b0f62e4568e7364e90bd19e17a2e42d4cf1865889d0f23443046a8c50cf28c7392a17a1865487098a1824a8d11723a84c8cb1c630c2f4e10e72c4478d533430cc70b91b20cb1c46c97a3444388f1822d4e909b0cf254688c31ce34c638e92fc344708b113233c2e4d915248833c224cd30c5a85a98e1965e8d90d525424cb10d53841cc499ce2e4698e327c33c7389512e24c4c8e31b23345c85a98e274628df35c3a46c8d10bd28c6189711e2c46f8a917e39c3e8d736ceb)
(br 81
(k 9 29 0x1962bc4588311e3143d8bf18e19230c688cb11e6785f9521a24f86194a0a25e86595a17e5c8b10c1116284d70a115e35c6186191a13e2649736ce51a63345a85a8c11a626c688a910e09b2e4e50e536c13e608db3142e46b92e18a274cb0529b623c548b5192668608c52fce10cf16a3242f4d11c216a588c30cf1962fc5a90a13623c708c93141966790e17e4b8324c51a222c4388f17e33cd30ad36c33c4f89316236cd73ac6a82bc8f1361d4394c31a63846a86a94a18a498b517206f3ac478b91062944b97a17a354db0b119223c5e8d50d120c6699e19e34c6887517226c618d51c25f8438c316224c5f8b913e274699ae7486686695e1ae728344af0ee6089d0e516a658688b51ca5f8384b930c2e4d90b118230c458a91221ac4d8bd15e1ecd306d0b93a44a8990972f4688bf31c1266b8e1186126578668c136c2b4609a617a34c9723c26c6d846986304418e91323646b99e354ed0bf1821b232c478c91d6214c515e1c2688b10c91a25e8548af3b43b44a8c92d43145a8c915235cad0b115e3045f85a9a6324548699361f4438c71ae678d509315e136728b53a4384db38c3443ac5f8991ae3b4c51aa3842fca919a18a5a85a90e36c21cb103d99236c324e11ae2643ac731a61ca4b8d51b2508628bd1ae38c6a8e11ca2c4a50d71a238c5f8ed1621ca698b51b61266695a13a264478eb15a2a46a9861962c4688459da2645f88316a294708d519a5c8698b515e16a758a51322a46c8c31966784e8bd1a2224274950b930c30c5c942087344628c30ea294431c633c6d98e3a4df)
(br 79
(k 9 21 0x1ca192718bf1ae34c34c124b11360e26c8d11c636ced0ed08b19a314e530c36c718b51361c6578d71da2f4eb2b463839ce114a3b4578769a23342bcc90e526c1ca334bf1ce344930d71ce6c8728e118a3b424cad1a233426c50893294cf0e51c2638758d71c26184d8c912e2fc708589ae314508d118e126344e734c2b46b8a51222642b4e51da6d9820e1394738eb0ee1823acd70c91b2768b91c617a31c668c10f62d4588a515e17e3849b1c6678758ed18e35c7198615a2e4588cd18e394db354c31ca698d93b44c8618ee2f44b8a1162274758608e112e3646198e18e2d4e70c338c14a668629a62c4708e51c630c738669a219a7583d9da5f82d4832e41cc588eb17a136668b90cd264304c70c730c768e333c17a7687918639c568eb0d31d6448c70b12841dc4d99e38c18ce52bc294378d306f3446fc8113224c5c8ed1c66b8498a115e3ac718991b231cdb3a43345e8970d519e2e4eb19213a3acc31420e12f46a98e18e364c50c91a22046688934c334c10d317a33c6d86c9da1d67195a1d60ba6387717e3042fce119a3446d8c52a42b42b4c117a6b8384a91323b43e8c51c626c648d31ae33ce70eb0eb1827389918e18c388d11a63b4304ad0ed19a31c910cd1dc31cd72c412e748db1c22c46a8ad19a2a47186c8d33b43b4d70c533c648d12bccb)
(br 77
(k 9 20 0x2fccd3042c4df15a15a768b90b93ac6c8b50ad39c5e8728d91be324768e71d62a45e8ad3543543b4d91c23247385a9d62e4c70e51b225c25cb915a39c5a9d21be718548588d537c688a50c131c2845f8a914a4b8e317a1422a4529b21b25c86f8c117a294e530c12e304e51da36438cad0ed19e75875972172638689ce1ca3ac738e33342e4768e718a30ce90c71823345497e1be152758cd0ca354b10931423a4394748cd1fc39c971aa2e42c4a9182364284ad0e93146496a658618c919e35470837ced1c2528e90b536438ce70d50d533c5f8d918e38cb90d52f43a4658d51262f4b108f19e3ac748cb12e1da738df0bd22c1ec748e736439ccd097314ad1ca69893142102569be3b4334d91ce35422ccf1961be5f86c97a0ce354c71d218e39ceb0e317a3ac528c7394354668cf18e3a4758e52e41aa3a4b917a384649a60cb37c728a10e534c708e90e73ac679626d8608cb142354718950e32b437c7098a1d637cb10eb1be3b4c90c918a2c4708bd34412a668e31ca2c45f8c515a3ac699d2073194699870ce3242a86491e2e44a8d112638c758c736c334418e10c5304728df0853ac3a856996324718c706091a6a8748df1926999e102102324758b933c768e11b61d24a8e51c6344639ce364af)
(br 75
(k 9 23 0xe30bd3acdf1223945a8cd1920a131c6f9821866a85a8b11ce7486f8e519238c608d5314768618bd1726c85e9c21522c4db15a15a30424cc914a2c43046c9c61be618638e13542b4eb0eb1be19c608e336c3943b8b110a7497e34439c728ed1d2344294e11d60c3294509b217e718718ed1a25883645e88b3a4708a5106334b50c117e31cdb35c5e95a24c6f8769ce35c438bf0bf3547487686495a1dcc10c130c2fc3acad2e4688c71c21a2718db0529da2f4618c119235c2f4c70b938c6896215a304588e11ae1dc688c317e548e534c1da39432942234348c70ee1724c8c11b22fc2fcdb075942304379860db3326f8eb1ae548274a918a35c6d8c71da7386d8699da3045c86290e264648648d51b66c8768eb2f4394d72b4354e30739ca3346c8c69923545e8d71b65a85f8e71122f4618e33a4689960c5384318b11aa35c384d30bd162384eb0e532c24ce308f1d62844e8951c6304588d31522f4c30e10e124ced0eb1c22a4698ed1c6738668e30c939475876996254699d21c6182768e51ce3ac194378d73340de4c8c3324324d30ad3a4db1a2364af)
(br 73
(k 9 20 0x668e31aa344768d70e31d2354e50e91b63546886898a6f86a8d11921ce628b91c23b4eb1b21ca1ca6486a8c51ca608708ed1c62b4cd0e31623946a96a18a6d8628a11724e86d9a21aa274528ad1c63a4df0e30b93b4738718a1264688569b66c97e18a3346d8eb17a354768d10b51d63344785693a344768bf3941d6509be0d12b46086b17a36c708eb162548728cd1722c46f9ae6582945e99a3ac304d517e3b46b8758c1172728569be1da37c6a8951b2294588e70cb264294c51ae548708eb1c6354768e51be364af30c0db2847396a3ac628c30871ae548df19a3646d8590f65a8609921c66686698619a548bf1d235cad0cd17e35c4c8e11964283f8db1aa2d46f94a1065e8728b51d6384738e91522946b8cd22c22c3a4eb19a5c85e83246b204458db1d6384548749ae1826a8b91b25799e19e3a4628cb0de2f45697e2c46586f0ee204448e33b42848f038ca52fc6888f21c15a6788f3543a45f88737c2c45f9b61da38c5e8b13342f4768d918a2fc5c8e335c344718d7162314678e90bd3b46c8db2bc2bc688ed1b6738438eb0e7334488b11b63b46b952394d3)
(br 71
(k 8 27 0x1be2a43d8b52c4438c510237c728d70b936c508728db3b42446697a17a3b49d32c6a8588b53241922d4cb0ed28431ce714a2f46d8573a4354528b536432c5c9a21427083b4cb17a7185e86f1d624431ca917236cd315a07b3b43b4588d3344728ad0b91a27586a8d13141ae294d13842c4e30c9116354628d31da3845e9d21c23446a87b0892944c8c90ea34c768e339c3b4738c91be344708d30c73a4204e30c71a2759b6364af04e9822b43b4639d61da6986094a1ce3146587f2f42e431c75962264698db18a1fc6b8e937c2b45299a1ce344354ed0e731434c639d217a448429c232caf0e70db304d90df1d62c4e330c2c4528e518238c568438b914a22cb508b0e2384718c134c36c748d11963045a8e128437c608e93ac2b4d90a50a12b4588d72a4cf)
(br 67
(k 8 19 0x1622844c84c9d62746c8e91c216a5c86c89d0b937c728769d61b6354768d917a142378b11a235c2f4b92a43144a99a1a222c4286b9823ac648759be3546695a618508b134ceb1ce32437ced18a18a3d8d11aa1aa304db1c213a7482e4e720c2b42d8a112237c7599619e1d66c89d18a36cb50d91323a4708c533e0f4759c619e3846a8b534c0a1254549d63b46a8e117238c748d12c410a698cd294bf0c313a1024c9d25c84e97e0e73a45096a1863b4950cb1425e850992244708648bd16a3144887d1863b4eb0b1186284d11b21d27185f8cb34c2846b8d1132384758c31b2548db0769823646d8e3294c7)
(br 87
(br 69
(k 7 17 0xed1321926d89105f8c6688e11ae12a7386f97a12a2c45c8d70b63846599e106224678eb1aa748488e91922e4c50e51d23ac354ed1822e42646a8c3172638648eb31420c588d133c394db0e51d6709421d63543ace50c93445e85e9121aa5c8738d51027195a15a3047381f8618c635ce31be314a50d51961da384738d518a608d72a4668d9)
(br 65
(k 7 19 0xe31822c4c13a4648ed1a23945c8748c319e2c45c9d61d2304718c91ca448758c11923b4628c323430c4a8c51da3445c8d72a43046494a1be6987484e91a30ccb0b91ae3a45a8eb10a708588e315235c4a8a51923445c8bd19e488224e317e2d4658689aa3a43149d08913a6495a1a232c728ed1a6324708608b51a63b4709d2508d9)
(k 9 21 0xe911a1da2c46487f19e35466b120ee234a90792643a49d0d119e3382b4658ed06f2a4668df6246243b942294449a61321fc378d11722b46781dc8d18e254728a50469963b4738a51c24c9b61962544e88114a718d50748fe2046a8a9196152379a62f5810e319e4c89d16a132659d21c4234d30cb1da34ca11622f42f4e104e9966886a8e11a67383a495152284699b615a35469972364628e61ce132234eb1be196508d114a1924e86d9da1ca3b4608bd1cc344679521526a82fcdf1721126586913218a609c218a33c6d8ed18e2246b9a618e36c204ed0fe2f4678a11ca748d91ec35439ca512a688cf0e52944a8b10eb31c33c8908934c204c11dc29433ca1132338768d52a4284748e519e3ac628c71ec37c549c611a3849d081152304708bd19e38c688689ca17e5685e8a136c628e618a294718db17a3b4708d31923f8d90a11d233c5889932cc3284588751221da4e86d8911aa3a4e306a8e67284e95a12a6b8d906f33c33cc50d10963ac4889d2f4348678db1a6284628d92941ce718bf2a41d23983ace9254344910cf2b42c4cb0e32743acc50a134c38ca91b23b8254769d219e658678bd2b43a4608d115a508509aa1aa2b4a50db2a46c8c91fc3ac324911a2122768408c5284284e519a18e3b45e93a3646786d9523d85c8e90ed3ac3ac588ed1522b4db0e939c378df07b1cc32c6a8bf13a31cc31b24c8c61ce344678ed0bd09537c6a8ed30c2b4c909536c6c8e10d518e658648e11b230cc50e519a3ac30ced0c339c688cf1823846c8569b62d47b0bd1c22046d8950db38c368d92e439c768e11822e4284db1c6364628e60cf244658df34c6b)))
(k 9 20 0x508b919e2c4608d11b2314708769d610a698950d330c7186f8cd1b234c508eb0cf2547495a11a244db0e1186264384ed1623146786f8619966886f8c635ca90e910a3945c8c31ce2d4244e3152528c90708a91fc1fc5c8e307f294648e106f3b46b9ca18a758352589822f46d8b931c234378e318e3546b8ed17a3b86389533c3b46386f1ca2a4628d11ae698548ad1ae1c63d8eb1d23246d9be10a10a758759ce2e4608ed1921ce718d10c10ed2c4568b5112244678d532c122569b6186234d30a9364bf20c132678569da35c3ac768e5192508b10a939c3ac6c8c52742646b8d5162324394758a912a7086a9a219238cc50d5192738588a11722646b99e1d6102548758f62e4db2fc32c728cf1aa234648e71ae294d319a1b232c628ad1ce36c6b8e919e334df0a91ce3b4284df0df2b42946485295a1065c9ca15a284678d717e344d30719be34cb10ad1aa758718568bf37c7585f9623442846b9da34c9d19a618384658c91864c8c51ae1ac6881eccb1864e86f92a0bf274e70709d23042fcd51ae20435c5c9860d63244a8d71c26f9421c63546f94a1be24437c951ca3846497a14a6d8cd31c8b)))))))))))))),
(br 94
(br 114
(k 7 20 0x14e14e548509721e46389f162304648459c225c758759d210e3a46d85495a31c628b732c2247189f0e335c29cdb1da2b45c8b10b93a438caf1d638493064887204588a10af38c1bc9d1d63847385094a5d86d9b24e8bb0d738c758b114e2046d8e90eb3141bca90db294768d90c13844b8508971d25c8e726c5f82dce10c13246588d1ce36c5783295a2fcb3)
(br 118
(k 8 20 0x39c558488fe2142ac9d12a1dc35c4a9061b238cb513233c35c3a98e2a431c5c8e7192284678c51a24386986b9be1fc548b5166334748c91c22e4689260b3334608a112a24c4e84e9be1c2638639ce5b8658c11421826685990a12236c6b86b162334d30ad0ea2c4a90c13a4244c90668ce5a9360a52143046999a1ac334911ae182738e11721a635ca91922d49f06087b1ae748870b73446289b1662e47195e1b61a66089912237c498af1b23a45884d8e32d4628d10d30c52bcab172518324cf1462d4658d71ce2ac598e915e0f22ac598b5364364568e91722d4629c234497)
(br 116
(k 7 19 0x3c94e27c368b10bb2744288904f8ce1dc7399a07329c3accf12636c5598207335c7396a1970e2758c919a1925d8758a71022ac668f211a3689d0db2d4af0c90eb33c688b91ce2ac4f8d528c35c334cf14e2e45d95215e0c66788916a2745d8ab0bb354548cb1a24b85798a0ce29c5d81ecd71763c8c13643346c8b914619a368a916a38c4b89d1425b8668bb182708bf)
(br 112
(k 7 18 0x25cab1962ec5a8771a21a2439be36c668c50971962e45d8e316a314b70689be254598b11c62e4930cd26c37ce717e1b23346486a9722cc4489b1762dc628e71b62fca70d91b62dc668ab13a1e4548b11822fcaf0eb0ad34c12a759661965b87715e2ac348bb1c616e4d8e70759aa5384e8bb14e648bf18a3449f)
(br 108
(k 6 15 0x5d9ae3c8d714a6f88d07915a759663ac71889176324cd0d726c5f8db06b9c619e758bf1f42ac6883118a2e4568da10638ca912234c1e44f8cf1b63acb5)
(k 9 28 0x1d633ca314220c4d8c721c638810de2645a84399e26c528ab32c538759923345b8a91122fc6b8508d71921421c42b88d15633ccb0a31dc1eca91321221a26b8990651a22dc5a8c7284679121a234cb10cd0eb2aca706991235c8317e19e2ac588711322dc5f9661560ae508b70de2a4678991a4df0eb14e3445f8b71122a4db0b706996e5086d9ae16a688b30f23621a61e48116e31c31cc90db294419460f21746694e2a4294539be0df1543246b1a235c711622fce70eb196264698d10830de32c5789919e37c739661ce1ce599122fc344b70e736cd50df19239c3accb1322d44485d8df2dc2dc679261be0f2658d7192508659561d61962dcdf3445983f8b53545f87595e718718d10df2443a87194a33c37cd51362bc38ccd1a62fc37c6996231c3e8b30e31aa27c678a70a312627c529a22ac5f8b50bf34c639d616e29c5f8891aa6d86f8bb09f354598698b32dc4d87117e38ce725418e18e4d8c90e61944289334c34cd70d72ec598b11962ac35cd117e3546d89f06893e11634cc709f354344771222ec6f8bf3ac1dc6a8b708d36c4d8c91661cc5388919e35c548bf2bcad0df0b738c408569362bc2b422cdf3ac3ac750df17e35c568e21d6538759262a43ac324e728c35cab06d1c639c116519d627c37c698d71021a4538b12b4678bf0b71d437c9d34434c7381596638cd507394634c5b8ad19a31c6a9b60ad3ac7d2e43243accf102334658659a629c6a8d71b614634c254e31ae2b4539ce2241d6498e30931e456889146688688d525c354ab1be1aa334688db0f626c698b715a38c6f96660834c678a73ac354ab1522647187593609b33c1d4328b137c368e30fa2ac5489f14e31c6a8bf13a5186b8e714a26c4b8a713e5d8678758851a2698b913a2a45f8d71aa5785d96e0c937c58881122354698d70fa2dc4c99636cc5))))))
(br 92
(br 95
(k 0 0 0x0)
(br 118
(k 6 15 0x6185994239c718b32844789713e6f8db0df28c708508e73641266c872942558729ae16610e394c31ae25c9d0e50cd1b66089b1ae3844889313a28c6c95e1b26784985192e2d44a8911b2384c7)
(k 9 26 0x7486d9ca37c810a730c388618d30951d2409ce1d25694e102738a1186224358748811dc36c5d0db5fc39c8f0d26786d8e92ac1827393a06d8e926c6c8ad1be39c812dc3ac204e73442dc23cb51a62bc7284998e37c558699ce0b7394d10df33c304c32cc36c568ab19a3ac3344d89f16625c678a73a433cdf0bb1ca2cc628db16e28c609ce15a33c6f8679ce1ce478609361be628a314e619320b715c3484e9d225c3045b8e918a4f84289710e2044c8ab1d23d84f8e924c3ac890c133c1c4698cf1462dcad1a20d9304c335c2841be509ca2546284f8951b42f86f89f1322dc9d1162044486f87d10e2045a872891264748ab0ea36c850b518e498274b72bc304e70c51ce39439cc116a3f9c61ae31c5b8ab18a18a698d910227c548568db04f9ae608a911e728b31be1be33c5b8ad0df28c274679a2738608db12a17c5b89f1be7194a1221a2728c50719be6189b0a33ac6c8428bb19a2dce70d91ce568cf0e518a364518d33a4334688710f63145b8e90e518a27c9935cb103686293a748890c71d65b85b8fa11e528478e52646784e8479622643c8a50d21ca508a316a29cdf0df1d63944d8b31b639c5a93e16a18e5b8a71be668428d113a19a588a711236c4c8e712616a24ccf13e568568cd0591b6344eb1762847295e6484c89111e25c2944b8a70d75f44790a10a45879025479214649661662ec6b95210a3043c8a92d4334b70851c6618558c11ca3345987f19e2d42acd716e5086d8159c639c2ec609663a4378d716a2249f0e71525682ec9f12e1ce5b8df09722434c9102e96e508c33641a22ac5a8c9394608c514e1ec738b30f2364af3542dc518739be3ac3e88b0871be33c538b70ce25c1e4eb09b1fc2ecd71b628c5a90a2a41f42c4df0972b43a89b1466c87286b95a19e758d92bc2dc678e71b22cc578419ae28cc10479ca35c6488b1b233c689263a4e1)))
(br 96
(br 114
(k 8 19 0x20c598619520ad2ccb50b32c439c4696e1961b6598e31aa37c950a9166438a108f1663326c8cb112284548df2ac36c7184c8c72cc588469562dc2dcd10c91d6508649523846f92615618c6d8eb1c62c43d8c31be528628e11da15a6b8df0c33243b4d50c329424c5b8ad31c9f0b70d139c598b515a31c6b8eb0ee3146a8ab1be5385289f0fa2ac2d4e319e37c5385598a1b2284b7162156364ed1661561566185b92a314e11d64d8bf06696618e468a71c614e648549622fce90c933c6f94230c5985992635424c9f1562dc5886f94e34430ce70b32b4748499c22fc97)
(br 118
(k 7 16 0x32cab09f364d316e32c3c8ab1d2508658a12d41666995a1a64285483d9462b45889f1422dce70cf15610a698cb1c61625b8b51be156638a926c2dc5886592e13e4d88d16a2844c84f9b62aca509f344164164751060b4194a30591a24f8628f60ea2648519226c748d92bc2cc4f8e70a52844e8748b30831ac528d11c6264af33432c3a4628b72bc568409661322b4a318510a3348d0af2a42b4a51622d4e1)
(k 9 27 0x1ae5194a27c698c31921f4498cd1aa32c5f85f8c31aa6886195a0a517e428a10ad30c6589327419a6d8bf14e5b828c528bf33c9b0a709d27c5b88f1362bc5a8bf2cc1426b8b71aa20cc53ac1464e88511a16a18e2d4cf16e648d515e18e36c6a90619e438b30d114636c438ea10e2dc6d8cf1964a8658a116e20cc517e7186b8d10d61a4658751121f427c9310e26428c8f09f28434c20c9f1161a23c8688d324c4b86699230c5194e12a0ba3a87d13a2bc5a9c610638c4c98a2fc254ad0578cd29c5083a9c632c528c50a5344448d513a35c24c6a8a51ae2649517e5486586594630c408e31062b427cc917e639ce19e1d627cd512e1ac698c71b62b4658a914a2fcab1be19e35c35c9519230c388b712e0ea2bc4c8cb38c38c9316627c638599aa2b42bc4f87194e35c1dcc30cb25432c628cd22c1746295a0fa3247f0a735430cc716e738bf1be2acb10b7132294618771b624c4d8a712a27c448ad1be39c559b219e35c4a84d9b232c5f8e70d919a568568e72042fa58873b523243c8fe0fe3a8970951ce2b44991611e2fce309319612a738e3274364718e71be324830ad1862ac738bf1f433c5586993e4484a8479c62fc4d8ab12e224b70931ce35c39c4495a2dc718bf2a43546f8bf2cc2dc578d916a16e4187d17e1064f86c8a532c6a44f8bf0c62dca3314e10a912a1b44684d86d11a18e408d112a6b8e10e11f435c5093a24c2b438caf0e119238c6b9621ae4e8a10af28c2c47093e738708e31b66286d8951a238c3249318a1ae7386b8e318a58838caf384b50689ce21c6184f8ad35c578e30932d46484f966314314ab29c39ccd09508b38c5384298f20464825caf2c42849d19a1623b99e2fce9)))
(br 90
(k 9 26 0x768e91a232c5b8d537c538bb0cd30c6b9121d237c668a21aa3b423ce962c3a57d0d51ec35c7695631c3b43d8c720437c639ce0ea29ce11b6192334618d91aa2dc708a71b6528264d91be30c768c71ce718748749aa38c638c91c218e738db2cc166738e31b61b2658ed1aa35c32c538b32945d86f8a71663448733c790d119e3844b89915a2cc33cc510a35c334a10589be314648d119e192668a312e738629863a46d86f86d99a7686f8ed38c0f6294a10ee27c588ab17632c6d897354670568419d227c4c8df192638eb1761d6618ab1c219639c758bb3143ac588c9176678658e11d639c748c9146142718bb3445385d8e735c38c7387198633c6b8a1192384ed1b61c630c6d8b31962ecd52745f818a669d235c678e71a23846d8e317e364af05399230c6788f18a1d4508d10e7126132678c303d8ca23cc90cf2a415e4886d3623644c89b12433c751a21364a84b88f2245083d8c32946d84d8912accb0e718636c6c8a71c22acad0bb2c4758e30cb1422a4708df1b236c688eb2dc2cc264cb186192718a11d61a21fc3692e1865d86195a19224c758fa18a4f8648e315a2cc6889f1424e8b13a414c548991c23ac2bcab1d22ec6d9aa2fce5)
(br 88
(k 9 26 0x33428429cd33443549d12e2dc4d8b30d509f324a50c92b43345d8d70d514e6786f8d5344618678d10b22cc4c89f1b2569c219225c618d11a6354558d73141922b4668c531c4e8e113211e354a904098e6189b1760bb354629be1aa579ce0be8a52dcd308d364678e703e9a26f835ca3314e30af126196618458d508737c5d8951327385d8739864b8718f619639c3f8cd1364f8a71a607b35c738df2b4174354a314e1b4668e111a2547198a0831be738d3132196378c50a22143d8c312229c498e131c0f66586592a28c628a514e34c6399e758698d709d1c44986591a17433c9512e3245987196e39c1f4698c31321ec4684e91e13a5987396e0d32748b0c3324c708b1a6116738d119e568698d11926a8e10c71d628c648b7314e90830a90f21ecd10ab36439c6b9262644d8559d21d2384688cd13225cb31be1be3a4c91c6192344708e33142bc6b86f9c239c4d9763ace517e34c5189935c34c8d0c71f44889f18a1e434c26495316314689560da18e699020ee2b43286f0d220c7b13623c35c970971ae508639ce38431c6f99a1be1ae34c418a911a244c719a384c317e1262ec668e5050996698e11521a66f8c517e5284b88f16e2b47499217e3a4558cb35409532c509be28c5d8a938ced)
(br 86
(k 9 25 0x354d318e12e6286284899a2649b09d19e498324cf28c19269966738739b6364328ab1a21b21461dca51ce2a4698d11ae1326188d0851a2364518a109719e498a9085204368498d119e35c538d3274619921ce204b337c28cbb0e70f6528e71aa30c1fcb718e20c2dc638c3204c50852ac26cdb1261923549d04e9aa0fa6d93e1aa204bb12a14a0ee6a86498e37c4f88d3444c84e8bb1b6294688688f26683c8e718a2dc489b2758658578c31ce3346b8d526415e4187d10a23c3f8d21ae2ccd10e70a7196618cd1ae498658f21ce14e234db12237c890e70831aa6d8cb20430cab08d12e35c559761962ac738d714a508658b314e34430ccd13e23c29c479b62dc678a11aa35ca90e7364759ca0a131c254cf0de36c20c6d98a0e72446d94e0ba1bccd0cd34433c618e718e19e6687593236c6b8d1204334ab0db24c3546c8cd19e25c688db2cc33c628c31a229cc90d114e30c3e8eb1421dc2cc831121866b8db0db3143144488d324850af1aa18c3f88f16614e4d976748428e512a31c3b8698db18e33c910d318e37c9b12e18631c6789535c2844f88d36434c4f8cb18e36c6793235435cb718a08f08d2cc639a6314e70c734434c628c70f21a6658d91aa1aa4b8e512a39c6b8489861b2688db2942a4678791aa21433cd911225c204df0df274689927684e88f0d539c428bb0771965584791a1cc0da559b23b411e338d312a27439c9b0d92accf0d70d9314658d11d24b8618b70e22344e89f12e28c6c95e14e2ac548628bb1be2ac8113e1a63343b986254768db1961aa5b86c8df3248909b1b232c648d31a2314324db0bb28c364324671a6344750d32dca508d0cf34c5b89b0d932434c9d1a2394204294cf2ec618e92cc2542dc4b98a364769d6708bf)
(br 84
(k 9 27 0x3f8d51c61cc5188d12e384668991a623c1fce913e19e13a748d30d53b433ce31ce5786f8cd3442bc669b619a538729b21c639c6584c9ca37c4d87299e3b41da6a8e31a2668668a115e6d96635c39c668e30e70df0ee1663f844956264678af1367289f32c39ca10df3b41ca659a235c538d30e728c254394cf15e39c769d21da0b66f8d314e3a46c8cb1a235cd530c34c284e51a236c7487d13a1dc518990d32946c8ed0e10e13b4748499661b4538d9132668669be35cb70618ce354668a50db14269832ce91ce38c7693a14234c769a20953a4ab1363846b98e1a616e6c8df0b73a4738174d319e30c39ccb1d21cc688ab3544e8d72ec32c3b87495e30c1a43b8af20c6c87909d1aa23c354a715e3b44f8c717638ce70659be39c39cd918e1e46892e35c3b4718a30cb34c38c9b14e35c6d94209b19633c4a9ca132698971b22946a8bb18e3441a4db1ae5598a1c22dc0fa6287710e354418e114e2dc688710970ea314478628fa204678d514a3387937c18a4f8cf13a7181546a9a63345285798625c628e139c13a33c529962046a8c51c672839430cd512e508e7136314708d11c633ced1ae648bf)
(br 82
(k 8 21 0xeb1ce27c658489c61ce1ce32cd31d633c559a21a23ac7389b1be2eca30cb1d431c759b61a237ced1ae14229c6b8b709d16e758751560ee2845389918e6f85b9a232c7199a32c718ed1262346387695630c37cdb14e3c8a30669da35c6d8ce34432c6a8ed34c739b20af18c678318cf2646387198634439cd90c311a37cb31d67283343a8911aa27ccb0cb2dc758e30e31f44d8e514e1da2dc678d11aa394b30cf1be2dc538d7156394bb0e539ce102a90a24c298cb1b22846b89d0d225c394c31ce1ca354738eb1b6364af0971864d8758e11963646197618e7199216e37c66464863142658739161ce37c9b0e71ec2bc648d93ac35c6a89d13231c5d8df0bb32c19cd91b65186a8d71b639cc31563b4274758d91da718648d51c63ac6386493e29c3ac9b1863446c9a6628bf)
(br 80
(k 8 19 0x3c9ca31c2ac990cb18e5984a8e51226f85b94e39c394cf1aa7692627ce915632c7285999e1da4c8e70cb35c5384c8cb2ec3a45398e668a306995e0e710c39c6b2cc3b47493a1466789f1b60a339c7494e3947186f8e91962dc4b8e31ca5d99218e3546b8cb19239c768638df1ca21c6b96e3342ac6b8ed1ca3ac518cf2ec2ec354eb19a34caf0b71d21d66a8cf19a24cb3344176768e90c32546d8e70c319219c738ed11a6f8598e933437c5b8c718638c468913543544c99e18e39c6a946394d908f1d632c578ed19e29c364d51c615e32c6a9561d66386386b9d637c768769920d26d96e628bf)
(br 78
(k 8 19 0x29cc91b639cc71d618e748739da384698688e91562dc758b33943ac658b719238c2ecc318e35c30ce10e1196394748db1c6558598951da3447195e34cd533c748d10cb27c619d2204768d319e59871074956384c70cb19e488738ed1b6354388c318e34c891ae13e4c84d99212a27c688e71da1aa598558e71946d8cf1ae5d86a8e11ca31c598cf1ae344a70749d62cc6a8db1da39c32c9919229c6b8d32dc7199a0eb1aa2dc6f8db1923845190a10630c5d9961763547189f39c6b8334e90b71d2758c90da25caf1a6628bf)
(br 76
(k 8 19 0x32c598ed0ee3247688311a244cd3a4324748bb1b635c759ca1921ca598a330c2bc649c2166638578e50e924c428eb0d2254a71c60c939c27cc30bb33439c691c21dc1e8cf1da17634c618e719e1c4af08531cd50c309514e6a8e31ae36c658ed146558768708ed11e29c6599a35c4b8db1c65b837c708cf1d6558bb1921be33cb316e35c7385d9aa1560f25b8d517638ccd0b3394d90d31ae13635cab11e1ca6187299e0e92ac718c719e668ed1be08f32c6c8cd1aa37cbb1ce628bf)
(br 74
(k 8 16 0x38cc71c619a7682ecdf29c738718289da35c89344679a6344678c70ba19a768e31ae748748d11c635ce50a70a730ce10cd11e37c749b60b3196668e10ba34c718ed3ac5995633c538e11221b437cc31ce35c718d31ca6c8578eb13628c7184d9c234c768db19e1da1ae5b8af27c31c708eb19e53831c8d0d13b46b87499626c6d9566283945d99636c3b859986156628448e32dc22ca70b739c1c2538790ea204488bb16e38c729a61d634c30cc513e32c668b31da38c688749ca33caf0790fe3b4468e51b6224738d31be244629b26a8bf)
(k 9 20 0x768e50b731c738e11b61d22dcb31761566f8558af354678bf06b8b71ca38ccb12629c34c408e32cc24c538e31c236c690b71c424c619121265d8448b315632c618d714e384718d51b2578448d91c2638bf0ab0d53941a2728ed1c235cb70e91ca37c738e10e226ccb0cb30c718cf1762fc913343b4578e51a20e52ccc314616e5389f0e531c2bcd70eb37c2144b8a72ec32c6389f3542cc7299a33c5f830ca715e14e5b8e30db39c30ce50e33b430cd10a733c26c6198e17631c728ed1361263b4b706b344678e905b8e939c3e88f19e3845d8c3204b317e469be3a4718db19614e738738ed1b638ccd0da2ec728c319e35c5f85d88519a2dc758d71962fc6c95e17e2dca30e91da31c728c319628c4b8cf2cc29c5f9aa449920f62dc518650e52bc618d30771da34ceb0c91b26a85785796e2ec538d51924b86c98e33c5f8518b70cb2bc3a4e10c727c3244d8c31d639c6b8cf20432265865936558728c715628c3b8eb19e37c6892e354156698b7192334718e73b45f91212e1ce4f8ab09f30c518c71aa1ca488cf09f1aa2446c9a61461aa558ed3ac3243aca31d22ac6784f9aa32caf0639d22dc708cf1aa34ca717e4284d8728c92bc2dca712235c39c2ec4595e20c769d616e2bccd0eb0712bca30bb27c2ec6a9a61d234c488971aa32c519b219e638758e519e34c19a7590a38c658394e9364364db1a2558bf234c5))))))))))))),
(br 97
(br 113
(k 7 20 0x5796a3b46a87d0ea2f45289d12a2c4659522c4638911362bc1f4b514a14a2d4418a716626cb703f9ce438579aa12a5d8cb19e608c50b52fe27c1f4c917a274398d712e728ab0af16a5f8428c1196758254b11d22d4176588ab1222a4bd13217a20c3f8850d226c5f18e354df)
(br 117
(k 7 17 0x528689aa1aa1b6528e72b4354c50c525c1ac3b91221c20c748a12c41aa5296e19e708d5344638db1b22c44e8df16a14a678cd1c24786a8e127c2743c8e91c221c6d8cd16239cb336c688cf0f62c4284a50b520c1fc9713e21c2c4851122647085999a5f84e83f8cd2cc39cb119e658ed)
(br 115
(k 7 16 0x3b47284a91236c2248b0e51942745197a15a2fc4c8c91461eca90ee09534c448658b712a729020f637c8f0cd1da15e6485093a2a47098e10a2a45789514e13a728bd1ae5982e88109937c518ed14e146659561623a4234c919a2a43a4a70bd1c2508d70df1326292e1a62c4cf0ad15e1fc558771121c24e8bb0cd394658c705723c6f8648cb22cc1)
(br 111
(k 7 16 0x4c88b15e2f44a85f8c53643247b1763a4851b21663887b0ae5ec308bb16e36c7495217e364ab0c932c6985f87b09d3b44c8e918a2b43b4ab0bd1d2598559522ecb108f16e2b44e8b511a3243286f1a625c748ab17633c91)
(br 109
(k 6 14 0xaf394e10de3394a364638f218e3f8d50cd0a5394b30c71da458bf0c734c3b4bb0b32a42cc768d5162166708bf1a631c6b8e619a1b2728d525c32cc1)
(k 9 26 0xd118e23c21c2745591e354468833b43943a4bd0c717a688d927c224478cd1064b86c96e1845d8852944386c9822345881592e2641f46a97a1a25585e8e11ca3b44788716e419ae0c135c638d513a3345585a8d70ce2dce10d33b43445e92e2a4a10b71d2394688d917a1da4f92a16a2f422cd714a3243a4d50d91c22443a889176324668a927c6384a8d917a294559a21022ac508a51aa2f4ed26c19a518d50b6604338b70d50bb3b44b8519c22a46b8c12841d22b89d19219c709b25383a4d51a6274688699da1ae5a86a9c22ac608a719a568768689d23845e8508cd13a304d50ed17a6b8a92cc1da508a90749ca2a46b8971a62644388f214284b50cd04d34c418a512a2745597a1d2588449b25f85e8d319a20c4b8b51562fc2d9810fe19c6c8e133c10431ce90e915c2f4334a13b43a4cf1a22cc2dc33ce91661d2688610a535c55b0a1da2dc16e4488f3a43a4a102b9d26b8d10e52cc568a208f3a4688d70b32b4364cf19c35c214648d134c668669ca2ac830389b2344768cd0e93946485996e3e8748971c219a7688b1b22ec559aa0bd19a7287498e4c86b952348748ed1821da10a688d739431c8f0ab2fc3a4768e517e698608a91ca4b82fcd31ca2fa6b8e613e3445f9b21a227c538ca1b2678304e51ae324b303398e304698e11b23b4d50ed0c1384648768d31766a8d10e939434cbf19e418748ad1aa3b4b71dc3a47086c94e2344d86a8ee2b4418b10e505b9ca4e8d11aa3a4588d3214364a10d32945588f1ae33c5998a0d531c4e8b712e2fc5a86a9a63245e8c519a34419e31ce916e728ab0d11aa1aa4e89114a1425b87497a2d4ed182364364b12bc3643649d0fe22c518b311a2d45e8991060a71562489917a2742d42bc912942cd7d0264b518a248af1b23247b0491b22d4348c522433c3d91608e1bc418be1665b9ca07f394c10e51823446a8d9334cb))))))
(br 93
(br 117
(k 8 20 0x1e43b85f8ce17a4086b0df20c3146f9ae0f227cd50d51d23444a8cd2cc2b46f9621be6586f9c60f21bc6d8d11c63146386899e3348d0548c51e45c832c378f2ce8e31ae294408c295a15a7486b26c344638bd11a1ac658df0b90f2738d519a4c85683c9b233c4f8a91aa334b70d91622f46f88d1663442f4990773141dc3a8d718a36449972578668d517a2645485f9b62c4254b30cb23433cb918a38c9d07915e3145b8c71b638c5f85b8af1c64c8d125c24c4b8bd1be27c5f89d156708ed)
(br 113
(k 7 25 0x6a9964689d1d236c5b85f2fa1bc314830c727c27c690e62f42f4e10c526c182628b717a2344c8b11b6738368bd0fe37cd706293e31c4e8a711a394234d513636c6b86d25c35c698e1172314ab06597239c6c8c51665f85c86d9ce2444d8d32d42e44f8e71a636c408b11562b4488bd1ae5085889b16a2b4629da1ce2c4728d51d21a64f8368852ac2dcad0d51824b87297e1ce354698b124435cbd13a364af)
(br 111
(k 7 18 0x528b31621ec29c588588ed294d307336c2cc3a8ce21c314b72244c8bf122384688a71da20cc28db22c2a4af09f162234528d31ae6a8578d11c22943589533c38419c579a217a6b8a50e72d42c4ed0bd2b42f4a7146559ce5795632c3549114633c4f8698e51ac27ca70699ce3f86594a2a45f47708515e568b318a5c85a8a517a2e4708db16e638e9)
(k 9 25 0x738cd0ad3b4448a90d90e725cb70e729c294698cd27c3b4738d719a2245bb26057364668da14a3a4548891ec15a16e6687f0f6234769a63987495e1a214a659ca09b1421425b9da32c5887492a196528739ae0de384748d115224c438af1ae568688d71d2728394e11a235c394b10e52345b8e66083b85b8d31c2448a90e134432c831da0cb2945e8a91d23b4739361a2468728e919a234608a9254384698d719a1b43387490e2d45795a0de2947388d16a334698e6678708930c132c5e8b50cb284588cd15e3642c47086795a24ced0a514e19a658349c215a1d45709726c729d24086086099e0fa26c4089514e1d25e8ad1961da5b89f3341d2668cb1622b4af16a1963a4e51a64e82c4549ce26c4c8d70e233c6c86b9ca0fa294e90499d225c468d72b435cd135439c5e8cf1aa3447086a8cd1a66b86085a9b2569561963846086695e196698669ae13e3946084f9a635c708cf3b42b4d506a9a6739660e1304698d91a21d26a833cd339c3e8748e727c5586a95e16a384e50cb284394d70970c139c6b8d31fcb90d31c22646b8e509d19e224cb0b51ae528d50cd142294568991021aa578a70ea2a4e90ed0ed19e698b51ca2c46b8f61b23346a95639cbf0ad1823444c8cb13a2e44d8d91ca0ad3045c86713a2cc528d138439487152182264558b91662a4e706996639c6887b0e1274548a11562e45293e1da3944f872942274b70e7354c50cd1c22fc5a88d0e12942fc728ab26433cb90769d22a45c8ab1c24e8c588d1fc274738e11a22e4910539d22e4708d122c1465e8b31721d2658cd1b2344529421da568458e11ce2846892e1da384d731c35c264e70cd3b45881dc6b9823945b8651b239c58873946508a91a21da39c728cf14a598729722fc1827695a1aa2fc3b4ad1462e4598bd3a4db))))
(br 95
(br 117
(k 8 26 0x17a4c8c91a62cc408a90f24a86d90a1b63888f1121962245289928436c718e11da2d4548d31ae5689b09d1b638c708ed095324598d32dc2c47186c97a324768810e61d44d88f1f43b4a30b51462b44788319273835cb111e1dc7187195a31c6d8508d61b6418af14626c5b8e71da3d85685696e37c768e10ed1664c85698e1923e8378e11da3b85b8df2a4ab06b96e34c418338e718e658a31da4f8294b719628c3c99e0a339c224df1da1be5a88f19e1d4529a217a3442a4cf16235c36cad0bd14210ca516e7485087f16e2d44a89f1121ac2dccf1c616e5987193a3b4cd)
(br 115
(k 5 12 0x1922845c8791522bc5a8e315a21c2a42a4e911e27c4d8d11c22846498e2642a46d8991d22e4df)
(br 113
(k 6 13 0x16e699725098a3245e8e1166638658b73943945691619e2b46d0b71b618e5696a17a22c658b31ae4c84984595a126388e916e1164487b0fe1726587684c972558b537c1f42744b96e3142d48108b1ae448db1422acd9)
(k 9 22 0x354e918a33c5e8ed16a3946b88f2c43943e8df11e2a46b82c4438993b4729166c822cd914664834c8b1ec3b46a82f48b12632424cd537c528699d233cd10771ca3a4548a30851ec648bd16a2bcb325c728771661be498689a61ca3c86f8fe3342dc5c96a17a5686f93212e5486a8b928c22c678730b124c3d8a313225c1cced1d23146a90a708b1364598d30d31ca748768a534435cb70a50ca2745e8b61ca4786999a1d2364698b319a2dc539aa16e364c90d317a3947b0b91aa344364699da2243b49d1ae1ca478cd22c24c354d30f628ce10d31ca1ae7487b0bd28c5987496e1d24e8c51cc710cd0a3364698769aa2945e86a9922cc5488f1ae19a15a699c22dc2e46c9ca15e18a668a917a344538689622dc31c669ca1d4448639661812bc9d3a4810e517216e2646a9261ec638a51a62b4688518ad16e1cc6a86a90a19a478750d32c4378b93845986488516a2bc668e116634c628598de2945c8d13b4354708af1321ec538ed13a2c45e8a916e35c34cd10d3294334b33a4a10509da34427cb118a1925b83b4d916a5c8bd1ae33c16e27c6b9b231ce50891aa0e64b8b919e27ce10c70df384689661a2394678d72a42cc5e8d11ae2146a89713a33c378669462e45384b8c51622cce53a49b0d91523345b8cf0284d5324599ca35c3544c8a7166334e106a9ca588bd15a5e97a5885f1362bc4c8589a21ac2f4a71521a23a8d90891b24986c9da294384b709b274344c70a92ccdf2ac17a6987f11a20c4d8cd12a2242bc324ab16e20c748cd3941da4e8d30fe28c668a711e394d90e10ed344508e90d92e43b4ad31c22429ce11da1a26484994a14e1d4529626f8284679da1ec4c8cd1ca2dcb50e91da3643a49d27ccb18d10a2bc568ab14a14a1924e8499aa1c25987f0a5254214b70d522c2c4ab1526f85c8bd1522b45298e15e3a47088109318a2bcd318e2a4688d725c25c368ab15a294a1087364db))))
(br 91
(br 113
(k 7 22 0x658db2e4e51721526d8568d61dcab0b92042ac990e93142444d8b31323a45386521c2745794a12e4f8950af3047084a86c8cb2b45486593e13e328a512e2aceb0971725886a88f1662145687d17a32c628a71cc304e70e71aa0fa2cca5156394d30df1b233c728c71d22b46d96a1ce196488eb13613a5584a8d913e3e86717213e2c47587b13632c5c8e619e3b4871d21d66285c97a6486c85c9a6264598df1aa36cd7)
(br 115
(k 7 20 0xb91d213a4a89b04a9a637ca70eb284334649261925a85389d28c32cad102264428af0df09932ce50bd1aa1a66486490a598539ae182394568df2c4334ed0509a6142728eb1be214589b602bc7526cc91962b4598c11da384c7)
(br 77
(k 7 20 0x9f3842cc41956334d91c21b2588609421c2518af12a2b46b8db3b42ac24ce11b62c4df0d932c5c8b50b509719e6689313e2e4599d219e3547089917235c658db043126204d90cf1b67486c93e3b424c6a8ed1b627cb33ac3046a8559b219a498990db1c25c8e90cd33c6f87098e0af284a30e129c25c709660a136c6c8c72f41e4668c711e3644589932c36c6096a3ace5)
(k 9 21 0x1ca658a30bd19e7485e92a18e5c8a70e137c66823ceb17a37c668a335c35c5e8ab19a33cc90b514a31c3a4bd0db29c31c6099a15e768cf0cf1d22d4668d327435c7094219635c4a8cd17a12a29c9d1821c2508274e93b4453ac648cd0d935c3a4bd0cd1b2768678bd1ae3a8768bd1ac2e4748951062f420ced1422b8519c209d3ac769821961da6c94ecb8334eb1da32c7088315633cc51dc34c33ceb1be15233ce114e1d2518758e91d4284558e11827699634c668c514633c558699c23045c86286d19a758274cb12e2f4b30cb1822ac519da198708c91d619231ced1be14a5c86092a28c384cd0cf1962f46f8e911e598ae448628e51c2172748708699d2394950d90a512e7491e1cc384649da1ca34c668b932c17a728ed1825087683599a2ac698609c22e42acdf224224384d31ca304b30cf0cb334608d917229c1966c94a1d26485c9be328d214e35c5c87098a1d65083b4d909736c698c717214e7086c98a1b2758758d31ae50b362cc3241cc419da284638d30ed3ac5a9120cd1b26f86d9ca25c518eb0e128437c75992328708ed1421426b8cf15219a3b4950e118a2946d94e1be5c8ee0ce35c358870be2d4298650ed224758728eb284648af32c7b0e1142364498990e1394384cd0e918a398728b92bc334b503290a1cc578a136c36433ce135c364cb0a518a182648cb1ae769620cf384364ed0cf091284588c932c29cdb0cd1523048b0d3142324388a9274384970539a62846c8509d6448728ed1922a47591e1a63345e8db1d6598648db19e2c45398a1063246c8d31522c4608bd12e1c4628932bc17a1f4579ca5c8709ae6a834c2c4a13842ccc50b93946a8708a135c6581c4d51c23645c8d73ac38437cc90e62bc6b9da19635c294d31ca314638cd0d73ac709d24f8668d30cf1b6314df0b931c6b86f9da1aa2a432cd9172334628df1563846b87091e2646d8ed3acad))))
(br 89
(k 9 29 0x6a99a08f1aa15e4f88d0af33ccd0d615e2d43b8e11923f8648d125c5285798a0cd27c678a52745c9d22ac27c6a8cf17225c6d86f0fa2f4518e11e4334a716235c548991c61b619a11a214629d236c569da344354e30d52e43a4b50ed1a23244c87313a2d4478b127c27cab196196708538b11b6264d730415a768d109919a0ee38c6b926354e90d71c62946a8b51ec2e47198a1361c4cf0d519e648ab1c2638678ad16a334628ab15e29c6b8709aa36c2844a88919e2b47185313e1424686595e18232c870ad294ed34c05784e688951da648679ae25c5e8658cf0cb1d2668d724c3047493e2a425c6b9b61a21da6b9720c932c334c12ac2bc658d12fa27c558d717a33c6d8a92d435ce31c27286988315626c718e51aa2a45a86d8e3136224678a93344b89918e1c225c5597a0ee2f4ad0a92bc2bc6a8cb13228c6397207934c5c86515e6284c8cb35c749be1623345e85e8a13546f8ed13a204548770cb1da428e314a2d425c708a50c93346b8e31be3b4930c931c4784487913a1f438ccd12a55855991146244c28870df24cc509310e27c638991425784f8d51ae25c5889916a31c3149306a98a3f9d21362c426ccd36c1fc2bcd5152224468b515627c668c7344eb19233c368d50f22f43548d0be20c2446595a1b65486892e1964f8950ed11233cab0ed1b6508e334c3e8c513a26c5889308d1c23445487d0e93143b4ad0e920c3a49308711a658ab31c146688db1262c45a8589521aa6289d3ac3546589f0f21f43b89d1623145e87b29c13a344cb03486b64ca339422458858972264558b50cf2f41bcad0d519e498758ab20c32ca30db2a4638e937ce7)
(br 87
(k 9 27 0x9b35cd11561923546b8cf28c324c505088b32433c830991064089518a658a9394568d312e23c4d86f1261cc518d319e2ac4a8b136c6a8d70d71a633c438b534412a6893e13a2a45898a1a2568698588771ca29c5a9a22b44e8cf18a1922d44a9962a4b937c608354ad1be21c6785687f1be194ce88718e15a4c84c9aa2941ac8311e2ac679a213e1fc678b115a6b86a83f99e31ccb0d71721aa5e85e9a24d836cd71aa508608ad13a37c438d11aa324182679621aa4085c98e629d636419e758c71921aa538638ad2842b4508a71ec1fc3e89d0f64186399a3644b8284c712e35ca905e9d63345083ac8532435ca914e3649b0459ae29c1f4eb18e284488831b6324668d93042f4648d91b65a84d89f192628284c719a2d46c89734c1ec3982b93e18e4e8eb11e33ccb3a41a25585594232c32c509d2156284db0649a21a25585312636c74b3a1421ec2acd11b21726d83f9d2083344931342ac688cb1b624c2843b9d2c28518df1ca334c50e91b66983d8629d214c5c8db0db1a6324748d91dc334d121c1a2558a11a63a4638559063647d0b91be34c748d919a29c950e90c532c518931ae142558970d329c6d8638df2e42e4952342443a4c10ab34466c7d14a34c6c89327c6145c8649a21f4354931161b2304e90c11aa4f8df0cd36c2e46c92a4d9da0d109f1a65c9be13e6a8588e51ae1fca50df2b434cb513a1d6678e90d52a4354728eb156294688b52f4294468d51be33c1d46d92612a36cb50df2c42d4e930424c2b4871523b46d8608e933c394748d327c33cbd31c6c9c616a29c478d11aa1a63a4cd0309a6548538a31a21f4418e9324718748a91923445598e1063a4518689da2d4588eb15631c718df3042c4488c11d63445487599235c768e53143544c87516237c2c4a71822747683a9521b62c44190e1d6628e32e4e7)
(br 85
(k 9 22 0xc138419e7095a324384cb17a3446a8c70b635c6984484a9c2196588971aa36c3346a8e126c29c9907928c698cd254708651261265a8bd0fa34c6a891344364384cd16a214498bd2b4344a909710a2c42f4d51962945a8992e414e5e8cb1c26b9be314354658ad0a73642d4569be1be2745e8cf1ac264d71b67184d8cd1623244b8cf1c21966b89507d28c35ca90d71364786491637c36c4596a16a7184786a9c637cb90c909b32c6698a7286f8db14e33c718678e327c182538cb14217cd307319228c7711e19e4b86786a8b532c6488b14236c718e52e41acc70751be354538bd12e31c678c91c636c9b0b914617c6998a14226c3887712622c3e88f19e2545c86f9b6314a50a30c7304d10db384264314d309918a518df1b66b9da13e33c768668e313e568718bd1da33c8513a2a436cdf07199a4c84f8ed1be608629aa18a18a498ed1c633c6f9ae1ae36c6498e7585885899e3544c87298a28c334418a311224c489a20892b4eb1b61b62c4a10c516a54827ccb34c34c519da0d132c7098e1b61d4bf8d116a1be4a8d70d6204538ed1365e827c991ca112204a70a3106768629622d43b4d30b12a45686598e3846f98238ce7)
(br 83
(k 9 22 0x569b234c4f8c10c51922e4608d53a4669b2284398b91c21a6334930d61a64589d1461ec4d9da0931b6224d316226c3d8b91aa3b4d10e12f4304304e90d32a434ce114618a6686986d2944d8b10c115a36cb51a26786c8cf0ad334498b516211632424cd10d51a2518709625e85889316a1d49f1d26f86d8e939436c304c91d227c284b115214a3448715a1a637cb90d90b924c9b07699234c6f8fa384679c60b924c3a4d916a3943a4c10369b23946694237c364748931ca5e8db35c28c6a8cf1161ec1e4cd17a1d26f86f9362c4708c50df3946b8548d327471827c4382b9926987b1460ae718e9116192408d50d53446b8c51ca2c46f9821ca37cdb39c1a637ce71a22646c8688e714a728739b61ca6a8648c51a63446a94214a23c408cf18a748314d91a67084e8d51a22d46099a15a3946f9c66585e8db0c91821da5c92633435c649b21b225c5f0931c62346c94a1ca364650e9314102648e60933a4768cd1b2488728488ce3045c8cd13a37874996093304658db14a324729a61a632cd10e51aa13e35c3699234c5c89d18a3345e9420cb192748ed17a3346d96a384c7)
(br 81
(k 8 21 0x33c24ce71621822c4c90c92e4cf14a27c4b8e51522845c8e716a748638eb314568639da19e39c3f8b11da344cd0689d62e4748c916233c3a4c50b516221c628c13b43a4a51ca698e108518e3644d8b51161d2678c118a1c25083e8c515a3a4638cf24c3146799218e3b4cd05c962214729a639cd71aa0ad3ac26c6b9da1da5c84f88719e5e86b98e2843b4c519a3446486b8ed172708334b50c127c6488b0b533c708c739c6a8a50c11d62844e8bd394cb0d311e314678ed1961966086997219a588a914a17a39c23cc5196304758cf3942b4304cd0cf2c4688e725c2e4708c535c334698e11ae638d536c2f46482646a97a5c85e8db0bd32ca50bd1d44685e952172294ad0cb38422c3a8a518a25c6a9d6192344678b90f65a85a9360b922cd907539c354cd03289b1aa1ecc516a6b8458b913a39c7098e3a4df)
(br 79
(k 8 21 0x6086495a2c4e110e3443b4c518218a749a63543b4cd17213a2c4698cd1b217a748589822e44b8d11da758588c113a3144b8e117a738738eb2a42946096a18a2f46a9c63942d4528ad1c6364698688e71b238cb10eb13a658758831aa196458e31b239cb91d26f8478b90c13b43ac769063146a8e30c1324314e10cc9726585c8eb10a39c9b0b533426c758cb1a22d4bd0cb14a384738b9136324668a918a2d4689626787187297209d2e4418cb3a4758c10a53541b2719521a6688b50e33242d4e70759c62e4698c91ce2d4bd1c26383147f0b11e42c46d0d9214398b91d63242e4c70e91ce38c398cf1d6458459be3b4294639ca1963a4d30c90ed2e46892e1aa38c3b8b10b924c448cf1da384628df1325686c8e51ce33cbd04a982182688eb1723b4728cf0cf2b46f8c917a1c2344c72d4d7)
(br 77
(k 8 20 0x3647383a8d7334cf17a2c466897132364738913ac6486b8ad1722f4748d91ce3ace10eb35435ced050982314738eb3942c45a9be1ae71822ce71da3346b8d11421ae728728d73046f8d90d51be284c90df15a628364d71aa3945e89d29430439ceb2e43ac394ed08f37c5e8568e935c35cd9172334b532cc11ae3a4758b90cf2f46288f12e35435ce51be364648e30ce2845a9521c233c628a11d63542a4c91ce32c394768cf1525c8d70d50873ac768d71523344a8d92f42c4508d51a218a344ad25cdb0bd0e332421cb90bd1d6728cd0b517a3b4d70b936c37ce70528ed1b6718691b214a6089d0db39c6a8cf0cf2e4ad0d71822d475952384c7)
(br 75
(k 7 19 0x1b6738c513236c4a8b11be718639da3545e8549c219224cb90cf1c2324768d50ce3342148912a36c5e9d21d2728568e919a3246a8e31b63b43c8673ac37c738db0be394528c51c66c8324b91261c6678db15239c748e10c11be2e4709121da4786f92a1525e8324ed28439c1d65e9aa17a768c50c133c7095a394d31a211e2345e8d31a2324368ed0b11a26786099a1a26383044587b3a4b51be17a3b4678cd1a21ce6095a36cd7)
(k 9 20 0x11e1d2768bd1223545c8c51ca081182384719a63ac6286a8549923b4324a517a1ce758569c619a7092616a294568e3162438568d51d2418498a51ca3344a916678498b113a2645288b15a6d8568b10cf22c758679b62d4df0a516a34c6f83145e8ed34c458a50f21dc438df1822d4ad132284d708d0a12d4c28729321be448e31aa1d21a6628b90cf37c5e94a18a33c4a8a11d2588489ce18a3ac6a8d716a36c6c8d32b4668668e513a2e46b87599e1ae3345098a39c0fe6f8cd116284768d71b2344b10a103394a748991b233c5c8d32d48f0e51d6354394c11da2e42d44c8db39c6b8438bd11e3b46b96216a678488cd3141d634ce708b35c6d87199a2346795a08734ca50eb0b5294244c51c6344df24ccb04789d32c5c8479b23046685c9c21aa3b4eb08f34c3b4698b91c2718458cf1a2314698e91526f8478b936c23ce70ad0bd1b621c678ad18a364589962e4699ae0df32c648e71ae2a4608b515a418f614a14a658e30fa528e72843049919e3241c65690615a748338a53ac294629a636c39c568eb1a2334748d72a414a698cf19a3ac6d8bd2d432c418b90cd36c648d3274708b932c32ce921c658eb38c4487198a39c3e8d31aa35c6885e8991d21d66d8ed1a63546b8d12b42f436cb51923ac6b94a1d615a354e91ce2f4a11c23348b394758e31da2d46a8cd1b226438ca10b53442e4cf1ce1b67484c8a51d63346a98a17a33c528ed17235c668719321a26a8db2b4354354e91d61a66d8cd0e3324688d91ae548e123c2e41a4b519a344548571aa35c354bd0e31ca23c748c90de334a10cb14a2e4678cd1523b46f8b5234354648db1a64e8e724cc7))))))))))))),
(br 100
(br 99
(k 7 22 0x1d23345c8d71ca1ca538749aa2ac7087097e2946789b0e51861bc688a538c394d30e32a4a10a11d2568b50e30d6394748d70b73445c89b0bb37c708719b61c636c36c5f90e2a46b89b1c24e90a0a13545f8d11c62dc548479d62ac23ce919e17e38cdb24c38c708a716e11a37cad10635c4a8b10e334cd90a108b19a5b869952294588bf18236ce7)
(br 114
(k 8 20 0x5f8499be1be6585f9061be618ab06f15622c4086715230c588c11d65185f9ce1123b4893261ac7b18a2042ecd1156304364658ed30c5e8609ce0e67194e3341822f4a71da2fcb30b31221cc758e11022ac6685f9aa37c2d4e923c112618b90bb254254b30249b25584e92614e7385996214e314a30c51ce30c598d512a1e474afa14e39ca10e722c1f45e8c311a718eb21c2cc768eb1c62a45d8509561323e8c50c130c23c448b937c9f07310e304408bb0b327c58883156334cf)
(k 9 22 0x16e11a2dce30ea2444c8891a236c588c50951222c4629663b4eb0cb08711e29cd51ae1d6568a30eb1c639c9f0d523427cbd0ad3b4679a60ed2dc30c9f17e23c2e4a70930d31b45388d1021e4428b92b4126458bf0ea2b4a50c50ad17e498d114e354468811361d4a31d214622c1a47b0c513a5c88911e1464086d1a61962dc8515a0c528c6994a5e85e8d333cdf0670bd29422cbf08f39c274a706f9d65b85f94617e398d70a51d6628708930e635ccf0b71a628ce30a70a737c508731ae6a8ab0e70b13acb32a4314688db0e738c4e86d8d31b438cc306293e37c6d9521c61a26f8ab1625b84f8d325432c5c8d11c636c6994e07b37c4e8db1a6678738409d630c539660a737ced2d417a6f8d31b638c7685c8cf1b6172698e3284748748d118a29c5f9aa1163845f8a316e344768670f2274588951aa36c748e32145597614635c36cbd13a2cc2cced1361c63b4739aa1da354ab0bd2ec38c2a47689f39c568d716a1ce5e94e0e12ec6b8eb17938c618a30a32c44689d2dc21c16ca711e2ac468a512a26438c731762dc5a99e37cc11da2cc718bf03b93a1e49514a35cbd30216c13e5e8bf1c635c398d22e417a4d8a316e448b112230c2fc5d8759663846b8db0eb2e43b4b10ed30c558a31d238c850790cf2cc5885b9da2745c87697e38c9308508536c588e31522ccad0771a6304338cf13e508698e31621e4679ce6685a8c317a334254930fa36c29cdf0cb1b66786a8d717a37c891560a936c5e8ab19e5f85f87d09d3ac6f8cf1865b829cdf1c62cc5b94214e1c2678679be2c45a89b0eb1c65b8538cf2f438c6792a1be6086f94a17e6a8608a51d63548d16634cad08314614a224658bf37c538b53142ec558539662fc1ecad0d52542ac6993a1562841f4b722c1f45693615633c5a8952242ac6a8ad19e2342849d166499da39cd9)))
(br 98
(br 118
(k 7 16 0x2bc8512e087302658cf0851ce5585994e1a23a46695e0a72bca3304cb1d2284568a712233c38cb30871422acc10c11d21bc6b8ad23410e519320fa3045e8a11662445790a6984c8a114623c578578a532c748578a12e4df0518e33046d8e11721a64c838cc11464b86999615e748668e323c6f96a1821be4988f0e12cc34c708ad20c718609465d8558a317233ce5)
(k 9 24 0x182354658911421e4334d10bb2e410e659261722a4b50ab26c599ce0bb39c991863646d836ccb0b91021fcc30ea2ec5685497e35c2cc579aa15a678618d71aa1aa2fcdb1762cc679361462e423cdb1aa33c990e713235c6a93e17e2ec508d91ce3545c8cb19e2cc6994a6f85389b16621c294519ae1ae136204ad10e1bc598a710a6a8568b324c39cb90e720c2945388333c3342945387f35c738cf234eb0638d31364c88512e39c39ccb0c11966786b9aa182354b906b89328c364ad1aa32c598bf2946185286b8c72a4498811aa2cc5d8b91864f9c60439822cc4c8b9142738a30f619a5a86092e1ce334c70e72bc688bf15a36c6a82bcc10b329c6a86f10625c5684792628c5c9d6588468d71be21c4589312e20c38c758ab18629cad0eb1ae1f4418e314e3545797615a2ec738e314e4c89d0eb1c62ec850529a63446f8a918629c5f8d513a38ca30d526c2a45d91e1ae6589f1b65e8758e719630c6a8cf1221766b85687920c2b46b16211230ccd0c32d43643ac679062e4688a517a0f2598b12bc12e7590e24c364568eb29c2b4db0658a516a6093e2fce109b1c21320c6708bf15ebc8708539362fc5787f14c18c690cb1764485885895e3845f90614e33c9f17a1be32c448db122344679860a7304ab04789f1ec678bd1821826d87d122186448b11a22aca909916a21458887186718618e717e1fcd908915e25c478e31562fc6094609939c28cbd1c238c264711562c4b91d672827cb318639c39ccb1520cd2147395613e518bd0ab1621023f9ca19616a38c99162354758e131c34c5187f08d16a4f89915a26c438eb1a22f4930c719a3ac4d8ab0cd2cc618728c732c8f08f36c1227284299a24c528db0a534cbf0e51c2364234cb0cb2743346088f17a2a4658eb0f2364810cb34c2acd52bce9))
(br 90
(br 116
(k 7 19 0x438cd1d45285d9aa38c8f0d52b45889913a30432cbd0e325c26c478bb3942f4c303a86912e2444c8e718230cb31c22ec698b127c344614d919a3ac618e31c25b8738d31c624c348750fa2e44f8bb1c21c64c8ad19a11e1c4d531c6d8254cb1c23544586112e1823f8ad1663946c86993a1b25e8db2bc19634cb11b624421c9909b1d425c6a9261125289f0cb2e426cbb0c71b65682bcc730ced)
(k 9 30 0xb937c38cab0e310e2e45d8cb17e1b4569aa08538cb70e317e32c6a88317627c3e89b1a65e8b10df18e344458a71562cc518d31962e46a89f3041662e4718cb1a22dcdf15e34c5899a10233c688679c616432ca308f14633ca519a19a344294668ce5e8244df09534cb30cd1325c8488d119a2cc870cb26c31c2e4df2fc34c498cf27c334678d32ec126638bb1522f44d8ab1c62646096273807a24ccb1a2354718cd22c24c6895a2445885e84a96639c5b8cf0df38c2fc6a8cf2c4344830b726438cc315a3385f86599e38c6889f15a30c30cb127425433c3a96220c4f8ad30438cb93ac6d9c62f44c8590ea60c568b31262ac688bb19a21c508950e329c698d519e1c45c8c31b60cf274568b71aa26cd585530e204eb15239cd90678bd2fc29cd516638c6d89f0d52ac588bb03c8489262a44487f1821eccb1b6738658d51c62cc558950cb39c6d9361b633c23cd5176568598d91b6578718af1662746c8e71b65c8eb04388a33c3057f17a1f44d8db09317a718304e31d44f86c9723acc30e708732c458bb1722cc759a2728568d90eb1662ac529be17e17e3949f172344559aa1b2344b10ad1b237c738970bb3448506a95218c418991c62c4528bb2dc1ca568e3172608498d315e2445d8b733439427cd516e2b45c98636ce10e508920c4b88b0c31c4488cf0df21c2c49f0718cf2aca709b28c34c7199a2ec30caf08919633c990659125f8608cb1762fce71b61562c44f8e718638c678db2547086c8d3083304718c31c236cad0e30ad37c368cd12a36c36c719321b65e86a962394394cf0ad1b660834cbf1366c8488df2ec708e728438c6c8cb09130c354a71b61be4f86592a1b621c608972b46384999a182708a32e4ed))
(br 94
(br 112
(k 8 21 0x3b9821ca698e30ed1aa2bc7285597e1d2498870792dccd03a93a2ac528e915a156668b714e0ce2b4728751123a4669166f9c62fc6f8a514e1ec4686f9423b44d88108b2b4578b93ac34c668609ca36c6885796238c2dc698d51d64987493a16e458c31b42ac608e90ab3b45f8749b61061b4b71c619a6f8d11961862b4d321437ce709313e3a4728ad1061967686096e1be5c8498b92fc3347286093e2dc32cbf15619a748598cb3b4890c329c29ce71a24b86f8db17e1a42dc970ee1b62dce50e51b6498d50cb17e4f85f9621ca5685f94e17e738e32a425c378ad10e37c3e8791ca39c4f8b714e5d84b8a70b337c2b4ed1622ecd9)
(br 118
(k 7 16 0x739822b461c7313215a30439c6d19a698668e71a65185192a13a5b8a70e92e4166254d32143344c8a31d21d4538ad37c146698830df3045989b1725785c8d319a6c828c618f2728728831ae27c364e90e9142668b10b139c2c46992619635c4d95a1ae3645797234497)
(br 114
(k 7 16 0x9f14e26c4987532c5386f17236c5689b30cb919635c4489713e29c5d9421ae21c1366098625c5d91a12e304748e313e30c5899a0e330c5c8a31765985991e11a3545989706f2e4af0cb1d21467187b0e327c1acd91662c45397e0a728c6088f1be738eb)
(k 9 26 0x39c39c264d534c5889d0739466882ece70ce2fc308731266d8ad10a0cd0cd26c6712e19a3c81e4448cf1766686d2dc2dc5c85f8bb0da1fc9b2742ec6894622c6189915a748598509a639c6685094a1a6344cb16e1a2568688689a633c408a30a12244e8d20bf2ac5d90e06b8756c44c942618518d10bf21c4a8ad0ce29c558cd1aa1ce598c32e4749be06f17e2e43a87f1260e64688f08f1324385c9426f88309d196528a31361f4e30df0cb1426786f84e91626c598a32fc37c679021be0bf37c8b13634c598fe1a622c4d95a1a626c598cd24c37c698930fe344970df16638c4d89d2ec38c5987917e39c698bb13633c19e698bb2c434832c8b1c49f0a309f24c418b11ce2cc5d8b91b6538588ad19626c4f8a107d334699aa7582fc1fccb1b639c538539aa2ec719d615635465856986274df16e1d22ac6984e9ce2c44d8e31b6668d72a4294db0d53444b8b30db2fc4e9d627c34cbb1620d13acb919e1b4478891562dc6b8458b31a635c5b8339561a22fca30ea2ecdf19a2a4618334cf1d62ac5f8d71b61b4619d25786a8e910634c6d8eb0d726c478b31961063ace30538951c67384389f166758db09711630ce90e92bc2cc718b71ae31e2c43f88b13a5ec308e339c6d830cd719a2ac6d9d215b6237c5285d8d319a1bc1c4d71b61ae5b8698cd19e528749361d2558af0d53ac35cb30d71a24b86b99637d9709913638c3ac730ab34c23c890cd1ae618738d72a423ca30db1f421cb10e91a23a87392e0c339c748db1d64a84d8a312e6587596615e21c4c89b3544504f9ae2c4518d50e738c2646194a1f4538cb0a91a2758759661a2558df16e3c86d8eb1c637c5395a6085d8718d11725b8cf1463ac3a4c315a1b638c468cd1862c44a9560b115630ce919e3ac6892e1d6538458ab1c63acb30711a2264598e31523ac518758fa1d6408b11aa26c6d97e34cd9))))
(br 96
(br 114
(k 7 18 0xad364618234c32142aca308d32c32ca90d926438c658ab1b2418468d11be3486592e13635c718a712e5083b49b14e186408a91462cc5d8fa0f2344479a91121ae418c31661d4658e3334254568c31b225c5489f3843846589115628c438b1142738558b70d71bc5d8a30e71b45989918e3b407a6393e1b2568df2e430c548e3162748eb)
(k 9 24 0x1d436cab13e186568cd176438a90871b6578df0cf15e588578e11c626c2ac5689f15e5087099613632c588699563846684195e1a63f9da0fe5c8699b237ca50df2241be6c8d108b14a1e46699e162364688df224384bb0e936c3a47089b1b2418758df26417233cd91424e9ae0db28433caf1522e44c8c31ae1122ec6b8c319a1d4548b313a708e90b938c2bcb11be3449705c89715e2aced0d71fc264bb0d72a41f4528479867186b8e31da5886b8478b93b49f0b119a344284579da448df08f11638ce10eb13e30c698d71c62846f8d11464e9ce0af35c2bceb1c619a3123a4af1a6768748af38438c579861da384679561ae548b90e31a62a46885d93e32c2eced0d11d6578810e32e43b4ab39c2743a4cf1d636c688709da3647195a1d238c76966428718e11d627c588990e1196142748eb1121d2578db33c15e588e91b62ecd70cd344294d90b11ae284708a513e264478af1a21a23d871902738df2543ac6b1762946b8871561ec518c315e2c45c8d139c4d86899e0fa274e30e736456821ce716238c5187b13e2b46789b1722bc689da37ca70cf14a0cf12a759b62e46c86c9c62cc688558af0af23c718a71362c44f8e1166768df0e317233c768df2743b4598b91ae3446f99a1763445586917230c3e8e11c637ce72dc67c3a4ab3162a44c8a70e734c5c8739861ce5785394226c6b8364911461965889f1ae36c5594a1d21a6768e32b4344658588c33a45389b1324a833c748ad38c4a85c8ab14633cd913e1d26b8c32346f8e131c254224b30e333420c6194a15e4c85c8cd284284599ae1722dc9b18e16e39c638ed2c434c758c3172284a7059962558718644e72546785297226c468b3156344bb08b08b39c418588df19e5586b91a1566687698e16e708559a64882dca11ae214638b136c136768a119e39c5d87594e31c708b927cd5))
(br 92
(k 9 23 0x1a6052afa3447093a6384e8749b23acb70e11463ac6f0a51fc1d23845f98e1fc5992a1322dca70d11b2384af0758fe2fc2fcd307f1e41e4950d916e29c7095e1d64c9b23ac7188311236c638bb10e2947093a16e378ab0e330cd70659d634429c28caf14a234d317e738748eb09d35c274af0d72fc738bb1662ac9f17d18e132578710b70fc30c7f0b71a235c6f0b310a2ac508bb1f42dc9f0c71c2364618790fe35c5d9022fc20c4d8b30d72c45f94617e749ca1c62442ccd3091344638718e11ce5f85f8d11ce28cbb0671b2618689ca0e530c9f1d26f8658658d710a24c518d13ac5d8bf0db2bc6c8718d70fe364e51be1763646f8b71ae2fce10d134c364688d31ae1fc4f89b2ac384758df196618698d7152384729d2568748e30e3234568738e31ae2aca904b9963a47d0ab196688890e715226ca30e51ae6984f97e1d22fc588e519636c3a4e71123ac6b96e19638cdf3342dc3e86f0ce22c234cd1862642ccd307d1c2156508e91c60de6d8d70d72b416e5087927c5d8993943641fc3c9ca39c5d8d72a424c5f8589ce364af0af34439c708a129c264284ab1660f24f86f1a22046180d4bb1a25784889f29cdf35412639c2ccab11a6c83f8df2842fccd0cb0e937c668891b62cc4c93a1aa1d41598509d1dc498790fa21c738970d929c4c8912bc2744898613a25c7187313624c24c8b1862bcc70d91be3a45889f294708578cd35c3545585d13614cbf89d0a137c31ca30ab2cc284990df25c24cad394ed)
(br 88
(k 9 30 0x9d1ca708e312e31c344698c71867686d8ed3ac3ac7693e1ca364a70eb0d22845989f18e34c619ae568891522bc0ad31c6689b3b46c8d11c61a2729460a13b4538759c23944d8af152344bf0689ce1a23646388714e2fced0d90f21764e9c61ce578a919e0f27087389b1663b4708a717e31c719ca5b8364d71b63b4638e115e1c21466b89b19e38ce51860bb3b4729a61ae28c769d639c9909d2a4c488d1862645988712a29c3687b18e758a116e2fc568a514619a6b8db1a234c7184e84f8ad34c509da1d61d67399e15a38c769b21d62746d95e6582fcab152334658af09f15231c579d617e17e4d8e736439c758cd2cc334db08912a394558db34c394698c71b64c8738cd1562fc699761da3946d8b315a2ec529a26a8698d51da1fc5187b0950c22a46786d0d21d4518d713e11e6a8658d73b4488738d714216c7d17e6386992e19e31c738cb0a93447690a122344ad0a907a25c5187b2941ae5486b9da34c5b8d12745989b07391a0921d4509a61da39c9d36426c418ab17e7284487d0c72546a8ad11e2946184a8a5234518b30bf26ceb0af384e9)
(br 86
(k 9 33 0x4397e3544b8af1b61e493354d917638c4089911a2944187b14623c4f8af13a2fc638851b6126689d61c6558cf14e34c1a22ace319e34cdf0cf1c66b8758759aa29c4a8b319e2ac6b8df30c1aa578bb1661e4438658b319e2ac6d986099354558cf13e6b8678ab25c6c8eb394354394cf126294364678e52ec33c599061ae20cc70c738c31cdb0d317624431c7f156234428419525f9d214a32c6886c97617e6388f14629c25c2845f94a2cc478e91323942fc9514e31c519a61a62cc67922122284b706399627c418d5166204728e91be28c478d121c34c508cb16e28cd70d30a51f4748d51b6618508509b236c7493618e719da0df33c284c30cf1a630c598698ea1b64e86994e578509aa10e6c8eb0d31b23ac25c9d32c34c758ed1565f8578579a6214728b71d619e6c9767083946b99624c478a31562cc394c31a621c6889b0b337c528751b22ec5f8338791a22746b9d610a2944d87d1a27486d86795e1f45f8b715620c408d109d394478689760cf30c7490e1766c9c238ccd)
(br 84
(k 8 24 0x1565d8c33545189f0fa2746585d17e1a6344cd1b626c6784f8cd17e2443b8cf14a26c4e8c337c1ce658db31c5b8344b713229c5189d1b62cc2cce715627c39c0be234c296633ccb0fa28c408db14e15e33cd113e618538b326c2846797e72836cb70c31966f8d319e2ec638e738c12a2ecd53ac6b86d85f9ca17e1f4cf1c61ca4a8a50b73545d8c719a35c739b20af334598d71362ac5d8598bb19e344488e512a35c508cd37c32cd50d50bf33c658cd17635cb738439c7285799e33430ccb0d511e3343e98e17631ce30c31d47085293a1ca33c6193208f31c708d51d6344678639862948d0cb0a53442941dccd0ea468c3176264718e12dc08d32cb7156294738c71c22045d97e1361d4529b635ce9)
(br 82
(k 8 16 0xe91d6638cb39c578c314e1d6678ed0e72dc6d8d706896e32c6383f8749da5d81fce930c18e718ed1bc2ec8d0e3196538e736419c6b8cb37c4f8931da508cb16e36cd11962cc6b8ed11a6c85b93e1da618618a133c34cbb0671426386c95e38ccd0509d61426c8df17e30c30c1e4d93342ec759221da2847598e19a6585f8a71662ac758c318e6982445d9d632c698991b2579aa16634c668951a23a43346f8d932c6a833c5d9121763187d1323a4598e32dce1)
(k 9 22 0x559da35c5b8cf1ce1c630c6d8e91ce1ce768d319e5082fc5b85b99e3b4748e72845d9c20cf16639cd910e23c759ca17e33c708e30af34c3e8c718629c34c7291218e3945793e16631c6f8bf1c2558559b6678e514e1a4708b705f9b23a471922184558d715e30c2fc578c3166384cb1ce1b2758559be10232c538df1563645b85931ca104f9c232c618d903391627c6b8bf0fe598b70b33ac234578bf1b62ac618e91ca1e4d30af13627c468a716e24429c5b9d638c6c9764a9aa1be34c2ace71b228c728539d61aa1566b8c71ce394698eb1b2578e10df1ce1646a8e90d533c37cbb1da18631c6f8bb35c354678eb1ce384e52841565f87098e18e738559ae1764687496639437c364d71aa39c7296e0eb394c30e71ae284364af18629c708db176768cf2441d25f8d90ed3ac598e519e1566385596e32c708759ce1d628cc30ed0e5354388671661ca618cb1c236c2cc249ce1ca5b8618d529c2eccf1b2579326886587496630c6d8e31c2344768d71aa0d92acc71ce33c3546b8510ce394678d31a22ac638e7186508338b718634ca303e9d2384768d51b25785989f16e16e708ab1ce34c284c31a21da354af0af28c658e321434cbb0ed16e102578769361ca658d90db2ac30ce10d51c22ac2dcdf19e5f86a8751863b45f8a11a6598e325428c2ec508db1aa578579c234423c6a9861c236c5d8d12ac16e4088f1762445597e1ca2bc698d118632cb30673647587087099639c758b31a231c970e91b630c768eb1221a49f1c64699a0ed19e38c708e71862ccd10df1ce3b46d9d61d6748618b317e728d71a62dc1ae508a70c332c7385999e20c30c950d73a430cab1c636c30cd10cf1ae38c768870b724c738d10b736c36c8d07514e21c3889311a38c488a32843944d9565f8d3364284519761d63a45585ece9234618d91761966d8e70af3442dcbf19e1222dc2843d8b33a4ed0e91967086c8a335c698e33349d))))))))))),
(br 101
(br 91
(k 7 22 0xab1da26c6d8d11421367288b1ce2e4528549860c3394bf07d0c339425ced18e3145c9b21422bc738a72ec4e9d22a44487b18a2ac678d11ce1cc528790ee2bc6d96a324708d70bf0ab2d45e8e534c398c3244468af1362f43c86389d1667487497236c6c87497e0693a4468e71dc5385e8d12942ace10db2d46b8d31626682cccd14e26c438d717633c19a4e8cf3645086696a38c578d318e3b4eb)
(br 98
(k 8 23 0xe71ae33427c418a530c39ce309b25438c8d0c32bc4386689b1866d8719a61561b24689b14a39c69866916152618bd3a435c07e768bd19a698af12a37c6d8b318629c67962304162478cf12e2bc698e913a36c608bb2d42d4588699be394768af0e5234718d517a35c6c8729861362bc5a92e3048908f0a930c748db0de1d25287494e1ce468950872c44f8af1463b43a4d317a1a66a8c119e488768b10ed34c728e313e3340be6f98633c6a942061364348951422245e89110e304e10ca728a11462ac4d8d3126294394a91b2186538d51ae36c708e915e11e59814a499be4f84a99e39c13e548bb38cc9)
(br 115
(k 8 20 0x244758d51a22e44a85f952384448b10891520a2598e91863849d2248f2444f89d1d23446186b89d1ca548e11aa1a65c8498b10932744d88f1861be31c870c727c72b7e2f8728eb2342c45d8a91662ac2ec558fe1c2518b50fa0b32a43789b14a36c2745f88d19e489ca25c1e4eb0ed34d930cf1266484d876972354698e91563442ec678ed11a36cb50b51a63e8598813941f44689f17e30c36cab1aa18e4e8d72a470859992be851895166274528b113e2ec34cd509f2a46b8cf0d33a47091612a718c104996238c638a31721bc618b518235ccd)
(br 103
(k 7 20 0xd93b46f8d507d192728af1822c42fc728a30432ac538eb10e1be20c748eb1462845395e1c2598729760b25c87597a1b2588c12743ac6f8d91063b43b4b91aa2cc1fca11522fc2fce11563243ace51824a9422fc30cb11662ac3f8a91ae2ec6f86d1aa3441ecc90f22bc608ed1b62e4b5)
(br 109
(k 6 17 0x334488689be2f45485e9ca0e52f4669161da578728d51a24b8c10df324344971562cc448831166f83d9b231c6a8ed1722f4668669ca3049d)
(br 97
(k 7 16 0x3542cca11be2a4768468a9394971562fc6a88706890e5781f94e0e23449f274274708e31be2a4578ed2443b44e9721ca3b45c8a9156354a31821ca6b82fc4e8ed3943c8cd126304a50d71da294608cd2c43942fc8b1521525888f1662bc22c7f182334b5)
(k 9 25 0x319ca0e6768b108615e418758d21da5985a9a61ca5484d9c61da1426a8890ed1fc1121e4bd37c6986a9360e5354768fa1ca1421e43e97d0da17c449aa388728ed1222fc5a869234394588c135c162508d91ca5290e4389b1a61d46c84a97a25c7282f4a13b45384394a0832f4d70a11822948d0bf35421c6a95e3346f0ed10e2fc578bb0e223ce10871be35c5a88f0a92fc579921dc11231c4e9be29c28cbd0df324408a50a534c598d51b219a2cce509b14a384ed182192719a217e2c42d4ed0e52a426c5a8a51da35c7597a162274c708d1522d4af0a51da5d85a9661762cc579920bd204468c70ae2bc7189b0ee2cc688c929c334e10cd0e52f475857136244548d716a13a648b315e38c973a41fc768769621da6b8d50bd384408c903512a718418e10e1364718691623243b4d71a62d4870df0871a6638bb1c217a3b4b30df1c23e8488bb12a3248b0ed26c5f8b51ec3b4638e11922f4719d217a354518d72a437c708bd1da25c698a31361be5486f8d32fc578d51663785899a304b90698d51ca2c47591217a35c4689b0d33b45a86b9ca1da6a86b95250837cbb3242f4509c217a7185e8ed18e384e90bd1ae25c638e513a3847199a12a3a4294b51aa38471875962324a70529be1aa224eb1ca3b4748c92cc384698e51da31c529a219a1d638c7698e34cb91824982a45c8b112a344344e31b21c2639be2fc1425399a0de234458a71c238c5f9aa0c937c5894a16229c5989d18e7487185c87911625c4d89d3ac528528eb34c34c718e131c5497a1b21d25c8d51a223c5e8bf1c2768c127c2543a88d19a1c23446c9d23546483a4a9095324e50cd1c21d46a8c91fc394749261b23a4648d529c19a529a61923946a9221d23348107d1b2244749621be3447497a1aa3a4e30e51a25a8579ae1c63546b8538cd14a3246b9ca13e708709661c6589421a63546f8a51ae28c5a972304ab)))))))
(br 99
(br 115
(k 7 21 0x2f4bd254508eb1263b4598e516233434cd11565b88f1522fc3144a89d152334718c90b111e3248d0b32ac3d8bf176748588ab1a61626189d1661a6768bf08b38c3ac9b08b08f38cc90c31c6324cf0e3186668548c912a3ac69891234334af2b438c598d31ca3a42fcd10d124c3245296e1a6768ab17a17a5d85095236ca30eb11624c3d88313a334628bd0932944d8bf37c708c1)
(k 9 26 0x488d91b61721d2588ad0ad294609ae1c63b4478c30d62dc4d95e16e14e748af0e32a4334d50af2b42e4668af1525885c92a37c608609b2418d119a38c6d9261ca488df1aa1262e49d0d535c548a50b71d2428719b23043642e46b90a37cad0e91825799217238cbd1c219a38c5c8749ae3643a44996217a354588cd22c38c6b9361aa15e669461aa3a4568728e92145789b1b26486c94a0d53a4648b91621d26c85399a6186f8d91da2a4bb1823848d0d71661b2578a517638c708a931435c13a3246290a11a499d226c548990e936c6f8749b21ae6884a95e2f4608e12ac354668a51362a4708bb1922546083b4af1c2688d90c10d128c418ee38c2144e8af1b2304b909f22c3346b8951c23446f8d92ac3045588515e568748e31be384458a536c38c558db12a384bd2fc24c6b89f12a1162ccd50e92c4264cd1762ac528ad13617e35c3a4589aa1624c89b19e7282a4b915a2ccb70d73641166a8a515a2746689b172618bd18a3043a4324ad1821ac2f4a90bd33c628c338c1b26b8b91c62ec5e8ab12a314749be384a106c94e26c548a31162bc5084692630c6b86b9561423a4538731721ec598ab33c728708b91ca2bc3e8c11865b8728e11c62fc990e11a2324588e527c1a4468599b235c508af314394a50e52f4568568cf10e1627483d93230c2b4a5116304ed34c08d314688991b627c6795e1a24a85797215e5884d84a9d23543245891a14e6b8578fa1a24f81d4589aa478bf1c63b4850d50d523c2c4688c91362e4af13e2ac22c4a9be33c5d8ed24c2e47685788532421cd718a2ac5d8d51625685886b9d22dc568ab1c214a1d4498df1c22c4629aa2eca109910e11a156568bf37c4086b13e2444284f9aa2c46d8bb2f4eb))
(br 97
(br 115
(k 6 14 0xad1763ac728e90e538415a6f8e91da5887094634c10a728bb1c636c769721623946b94a1be18a728d31da3a4589521ca6485b8649ca668c1)
(br 87
(k 7 22 0x1261da2c4e30c917e13c719b61d236c2fcd509138c589021d6628628e91762b4cf05f14a1c2568759aa2dc588e319e689a233c488b717636c5f8e91c2324698ed0cf18a2ecdf1621aa7185696a3b833ccd0c537c748ad1c2598678b718a334708ed1d22d4718db1923f8758df1923b45d8ab18a16a748599421c26784e9c64f8c11b21be24c648ed13229c698e9182364a9)
(br 73
(k 7 20 0x669c238c6b8418b91823246d8bb1ae2a4d51a21d616e668db1a62646b88f19e628668d51923045b8d729c3ac6995a1c62b4598bf8b51c64186496e33c3545b09d25c3248b09d3645d8d30b3334df0db14e528608d91a24686784e9a22b4518b90a315a6b8234491dc3045c9121722b8730df182718688b3324758598ad1ae3645188d29ce52cc648750e22246d8a11a61cc354790df2045285099a16e708e31a22e41e4a70cd2c4334698e3214ed)
(k 9 26 0x1a616a768c515638c598678e90c5354698ed17638ceb0b118a38c5a8488c51723c835c9d2a43149f06a8f2598e937c1be3c89d1a6669421fc811622fc4589f1223243f8990eb2dc34ce91c238c54827ce906e264488871d61c45c86688d0de5b8bf1c27287497613e2c4718bb2d418a2fc669d61fc5d91e1ca6b8708d51d2344598811222a45d8e51a638ced2142a4394b91ae1aa35c598a73143a46b8d51362e48d0e91aa3ac3a4e529435cb10e5324112728508d5314598d11ae2e45893a1ca354cf0eb334394284bf1ae13e4d8bb0e51f4588cd1925b8598d717e2343f8b11723a4df3641d65085097e1a4488b914e2a42586a8b915229c4d9b22ec5a86a8538b5172758d32145288d0a11762442cc768bf214548970a9364678758cf234e902f89d1ae6c89f1aa33c364bf16a1aa384a119a3b4a30a117e28c990b919a18a35c9d1222344c86b1061ae344668eb214548b50eb2843acd30e538cb702f862afa508bf1522645a8bb1066f8b61463a428c27ce93946b8749da1ae478b319e1d634cd50e910a364bf0eb1a65b85196a11a35422cd937c394748bf16e35c719770a51c663cc50a32d4598718f61d23ac5b91a146478cf0d937d970d71aa2ec4684f8bf3ac2a4df1ca28c394234e91be3546b89b1926cafa1d63a45b8d713e2cc364df0df38c5f86b96a3c83249f0fa1665b8cf106234769c23b8c10429ca344758729ae1423946b8bf34c2fc8f0a135410a728e11463543494e087214728a31724f8769921ca598628c91726f8508e5166668668b133c6095a1b235466889192314548df1063044889915a2c4db))))
(br 95
(k 9 27 0x15a15a7689d1762c45b8e50eb1622e4708ad1da3a4334e533c33c910cd12e3b4588b313a2d4d50678ab12e26ca316e35c668d515a648c1284418db0a717625438829c708c9354609ca2d46d836cad3ac4c8758cd1823944f8b31925b86086099e3547286d9362ac2accd1c235ce906982d086664e91762dc6d8e11621c22ecc93b4850758cd136324b71a227c478d51462b45c88d0cf0cf1665b8439322e4468588a72b45d86a946768679561722dc6888f1566f8558ad0e6344648a917233c274df1aa6d8d318214233c26cb714e324559ca6c8508991662045b86996221c448db0c125c488ab0a127c4e88b0a13244183245395a39435c9d364769c60eb1da568668d728c3b46b9d22e46086b96a0eb33c6b8b11c63a45c8a11825b8748e51da28c758c11ae698698eb1826d8df0cf0ad1162c4b70ed2e4358719561be6d8e51a6304d90d916e334768a714a2545a8d7344770eb1d2192408668d51062d4ed1c61525887692a1aa3ac768c1344142768e10f6244549721a238c708bb2ac37c4e8911363b47087b10a3a4568b91826d8d92bc22c0ee2589f1c434c728e919e2bc718e12e45a8718b51422cc678d51a61be758e11364a8871aa2344296235c4d8a91c2394518d90e534c214eb1d21d66786a93e19e5a8a11bc2c43544a8d3644558d734437c758a31d2142678d50793445694e1ca1d27587495635c568872043a4758d31a235ca50b3079384388d113227c38cd90e926c37cd31022842cc22cd9394518b52dc2b45b8a91b216e699b65e83f8d119e2ec5c8a908b0d62cc6d9be1be1ac5d8cf39437c344eb2bc60833ceb1b6354688a31ca3049d1c63b4e7)
(br 93
(k 9 23 0xe53a4394e3182364558ed1b61366f84f88f1b629c768971b218a438a916e26c608508931166f99213e37c478c10e51be314930933543146087b1563445b95a1ca5e8568e31b23946d8e91823486a8e91da5f4558c90d63f8768bd1423947d0e51b2439a61463047486c94e1d24485488d17a6f8768a72b4304b70e30e52b45b8c1314e10e127c518a717a314d91561da6f869962274608c91ca09f3b45e9d21da5a86f8e518a6a86f85596e3147687115227c438b31122c4db29424c428c11b236c5086f13a384394c914e1426f9720d91a236c7916209b314d51be2747685e89d1b253815a3b479364b70ed2841fc6d8bd1aa2c46f8ed2945c9d61d23044a8b11922344e8a10c11b23846889d3b47186d8d137c14a698d9182568758d91da0da6f8b7156274428c131436cb90a90a93a44d8549be1e4468ad0b929c6486998a2944e8851822c43acd1354af0b31d22645e8e50951d22cc4d9be1aa20c5e8d62dc12a6f956384718850bd25c5184c8a51162a4719b63b4608758d51822bcc539c15e568ed1a239c2b45489d15e598a30af2843b44a85e9ce2dceb0ab15e648768d116e39ce10af1423b4738d125c24c5e8e7192284b50d511a3844c89d0de3244f8891622b46d8c12e4cf0758729c61a27684d90e3843ac3b4d30fa1b44e86b2c43aca50d32e4ad0ad33c5a8538c50c63b4678b528c3f8364eb1ce38c768e117a344588b51a65b8688eb1726a8378af1b61ac4787f1062dc6a8d91ce1cc851820a1294408e31d617a20c5095618a478729661c25a8d537cd7)
(br 91
(k 9 29 0x2c4ed0ad1ae2f4db1ce34c15c6b8e71523b4b31d23942947385289935c2f87915e688698d93244685e8d906b9d2334738e10d736c650e916a37c728e734439cc95dc2cc3342cc6b3b42c4db0cd11a748359ae16237cd106c9da538688db2d435ca90d91d234c688a914e5282c4d124c3b4508769922d435cdb1a639c624738d125c7b0b315a234509ca3147307499a3446c8db0f62b4458628579a22cc748599b62d4df0a31be738739ca408748d319215e6886496616a458c51ae3b434c6f8af15270872962678c10b309f14a35c5e85e9b2324e90f62b434ce71c226c34c39cd919a6d8668739b6384508951be1b6589ca304b90bd1be12635cb918a2b45386f9b613612e748cd1da1bc739b21363b47388d3945a86c8df1221bc4b8a71ca39c5c8cf16a314a10d71b63a47295219e142768b91363a4c91824e86d8708d10d92f46b8d31422e4df11a30433ce506687f344728db39c628c906299a25c538a50ea14a274d91ce394599d2558b918228c348b50f2244408e71dc388890d6254438a10d92b433c8d0d71824c8628d91824d8408ad13639c699262f218a458c11a62343589532426c9713e18a18a4988b1721e44d89f384314314930cd36435cdb0d91fc4f8c11be5386c88113239c334d71a6324608e11be598ed3ac1ae274df1b613a4d8c5146146274d91ca25c3142b4d73ac364728eb18a398a90d71b23ac4d8971da4389f1c21ae5886f8d71d6364af0eb1be5c8e71821da33c468ad09d2d4518a71523646099215e2344b8890da192738cf1be0af2d45992a28c4f8e534ce3)
(br 87
(k 9 23 0x668c913e3545482d4e92cc5e812a7499a6286a9a238419a568ab132324738e914e6d8d70d11c219e748648a72b4334a51aa16a36c384cf24c36c5987d1562843b8a72e43a4b11ae1c25e8468b117a224678b314a2844b8d7314d30991c2344354709ae1a24a85697221c26c6996236c4f85e8991522c46d8ab1d423c6b88915a1a26784098a18a4d8870d31d44686d9522e44f992192384559423a4df182364df204e917236c7389f0c220c468698872843a46d8cd1a639c7b07499a36c5c9461023245098a17a28ce10c91a623c7390a1a6528698a52446c8518831b2688c10b307b3a46c86c9362946284096a30468891354ed0ab0bd16a6786f9622a45989f1b62b4738ed17228c3f86f84a9aa3846889f0df2c43445591e698d9182718678e91ae3246c8539a21b26a8a518219e122688b91b22941567486f36c344d31825e86d89f17239c6a8d711238c6c8a1182568748ad1021d233c7919220c498870d71aa344649462fa4e85e8752942543b89b22460867942364c50d919e304e10c50ca3a4bf85d13e224738528953544e87d1323846f8d71c6284609663b4eb)
(br 85
(k 8 27 0x773843487d0b6394548a312226c438e304f8e3334e71d234c33cd70589a66a8498d934437c718e71ae1be354d313a19a748e52cc334688d72942cc688d51a6384eb0cd0cd2cc538d715222c4f8871ce3646a8d336c35471838ceb33c6b8739621ce24cd30df0cd39c678fe1a24e86b9ca0eb3446787f0eb2146b89d29c6d96a0509aa2b44c8d337c678eb0e53a4334db0728df15a36cd538c38c728db35cb90759ae34c538d50eb3942b4cf0e52842a46b8e52142b4d90cf1aa28c9f32436c588d1126274538e11d20d13a4568b31ce15a708d317236ceb1c614e384718d31b66c8668d314a2cc344498a9322708e30d339c3347196a09d354831d26f86f8e31a61a6588db35cbd0204eb19a39c718cf0eb34c6d89f0d9394ad06488f0fe3345a9d63946c8a528c5382f4d335411e7586a9a6204214c91622a4528db1ce748738e91ae2743a4a719e25c51932628c1)
(br 83
(k 8 19 0x1da2a46a8d116a3a43b4cd1c60a32f45885e9d238ceb06b99a728748d706f364628519ca1ca568e30eb2c46a85692e1b2649b61921da38cad1d61c66a8d10e11d6394bd0831d638cb90e31a2588678679c23ac718d127c14a6c89336c749be768a91c238c2b4cf1ca35c3f85099a1462b4b10cf314324db0e919e758748cf18a36c33cb11926a8df03b9d21c66a8df132334528ad1ae364b90931d638cd134c1c23445c8c9354718db15210a33c509a61ec768678c5364364d70eb1da4c8e50e319e1aa33c9f1ae34c758db37c27c3f86c91e3b4679d2598c1)
(br 81
(k 8 18 0x3accf19a3846087599234418a7597a1ae2f464877136384e90e12e435c669da19a19e758e539c3ac6b8ed16a334264a10d12f4284668b533c33c759ce598d50bd1ca17a738970f235c6086699e1823647298a1d6334b11aa6d84f8d71aa344678c10cf2f435cb10c12d4738ed38c15a3b4930a61a44d8b33b45a88f1362b4688db0d65e8c91420b538c768e90ed2cc5699e11e38cd70568c933c4f8e30bd3443247f1263043b4718c117a548e91b673827cbd19a528528d70e72f4b91ca354d3)
(k 9 22 0x2e4718cd0ed3246c8bd1a230434438ce719a2f4728569da15a6f87698a30417a6f87695a0de6a88f15211e648729ce1626b8e30bd1ce3946b97211e748499c23446092e698698609266d8748991923b46b8ad1b63843347098a162718568e12845a8d11821be38c5e8718db09d324ad0ad19a508e11ae1a65c85a9aa1422a4e91824985e84b97237c4e8d91a22c46b8e50df31437ceb0e31d6324b51824799e0e106f3ac3e89d0fe10e39ccf0e736c66833cd9192769aa17c1a66a9c60e22d4d71ca08b19e6c8e73546786b0f225c628b134c34cd71a21b27189d19a16a334689ca1ca6d95a19a1b24785a93a284738759ae16a3344e92e33c274ed1c2748728cf1d219e3a4739b21b2628508e71ca2946d887172698eb264314314b11423646b8db0db33436c668d72b42f4e306f14239cd30e71a6678e50cd1621ce4b8e50b1294b91d26f8c12cc2b43acd50b337c5486a9b21667086f9a2324334728eb3a4354b9059916085364a91ca37c4187911a39c588b53b435c628b919220c738e51da7186f84a8c50d925c7395a3a4718d50cd2e45485c9da18a728d70d91ca3acbd08f1ca37c548eb2c4db0738ed1b22c46f95a14a6686a91e1ce314c90e915a3545296a38c2946a9521ce3b4588c51b637c39ca11ae394354872cc354748971622f4648ad19a2d4438e52e4d31824d8748669b63640766a97a17a718274b31ca688a91da1aa648729ce1721ca748d11c636c708c90bd3accf0e50ad1d26698a0933547385c9622a44d8e11b6162758314768eb16a2a493324718719a23a4df0c519e1426485691e39c6d8d10b11dc708e30e51da39c39cdf2cc2b4eb0eb1da334728771ce2d4bd07695a549a63049f))))))))))),
(br 104
(br 102
(k 7 21 0x1d45f8bd1321f436c759722d4438bb0992c432c6b95a13227ca90cb0b92dc5d92a38434c658bb2842e4448eb176398658b730c71872852aea638768e117e264638c116a38caf0748a116a4f8d71861f46d8eb17a38c589661822cc5b8d318631c6f8cb15a38ca7)
(br 90
(k 7 17 0xcf172588c915633c639be1ca598bd14a2fc1125b8c117e2f4e70e716e32c6d0b71ce6c8559c209f64c3e88d08d614bb86515a2245e8e1162254e90ab1be0c516cb716631c5285b97a33ce30bf10a0bd19cdf1d221c6c9d61d638c38cc90f21c2394638a51d6498e909114e2ac5e97632c2b4558a71965c82acdf19e2cc638ad2a4d5)
(k 9 24 0xaf2b45b8bd0cb19216e5e9ce15e6283d97e698990ab15e3241ccd5089254af0fe5886490a5585d0e2204538c91425e85e99e2342bc508d33142ac448e319e5b85f8a70bd2ac679220e12bc558b12b4df06585b8951623248b1562b44f9be08537c610ab1b46189b1265c8568569222846587f11624c4f8991361f45c96608534c1588b0719a60f4b70d313c308ad0e626c678cb1aa2645c94a0c52442acbd14e1d25986f93e18a5087d0e934c1aa6283b9be27c4488f14a33caf0851562cc579321a6368748d516633c2f4bf22c15e6a98611633c4d8e714a24cb91da758618c517e35c6d8e11362c44f8cb15e1d61aa5586791e1aa588d711a24427cb937c528ad0ad34c2acb71da5483b8a70a72f42f4d70ad21c7686b8b91d62c45f89f1363246185595a32c768e925437cb708b0eb2bc5f8c31ae36c7487915a2dc659aa116384384af0df324618db0f232c768e91664297610a136244bd1da2fc428bf27c488a10ba3b4409770ca2f4e70851ce2e46d19e1322f4598a91962ec698b91362bc678df15a5582ace71f433c2fcab16638c4c8db31435c508cb17a4684f87597e35c3ac679d217235c7194e34c658749562f435c5787f2b4a50af0df34c5c8ab17e39cb70cf16e17e284af06b2f45c848956106548a514e2ecd53041c26f8bb1aa31438cd70df3241d66a88f1c2488709621222844a95a1ae7684a9ce15a35cc10ad1da39c6290e638488d314a0832cc5d9ae2a4618eb0eb2e437c678a914a2e4ad0c51be468558eb2fc2e4ed1ce6c81725b8ad152196528d91222bc7688713622423c59962314830c713e15a2c4bb1862043049b116244304a51666b8448b915a354599c209f2cc5c8b10fa294458a939c30c678cb1023546089b12a23c4484594a166738e118a2ec8d09b18e37c5d8ad1d219e658b712639c709420df24c638c30cf27c659923ace5)))
(br 102
(br 112
(k 7 18 0x768bb17e2a42ec5487532c4484b8890f62fcaf1da32c32cd917a6187715e24c5484a8d517a2a4b729c2fcb509d1125885b9820cb29c578d9176304588e52b425c4c8eb1b630c4987d12a1ac3c99e1522f47684b9b6152578cf0b11b6568e52843a46d85b9d628c33cc1196628e3)
(br 116
(k 8 16 0x9915a13a5d8b30e318e18e3c96a23c38cbf0cf2f41f45a94616a0b6468991b22ecaf182304af1321fc27c479761763045b0b52542048d0bb1662d4a105d95e498509061e411a599227685f8ed0cf294478cb1ca6984c88d14629432cbf17a106176658ee23c264469261764485d8bd32476814c931da598408599963644c87d1923b45e8af16a34c792dc24c24ced1ce2b45286084e9964f8598598d643821c812dc204658e317e39c5691e0b3204af0b33acc5)
(k 9 22 0x1a639c718324e70d33b434c8916618e5c83089f1866c8e30df1da528f615a39c34ced07b2e46c82e4e71ac628b31c64084a8768f61ce6c8e326439c4989f0e31925187396e2b43697612e3142142dcaf0b324c4f86b94a1ae3886990625ced1c66d82fc790ed1c66187f0e22242dc598b50fe21c44871146628b917a1aa0792cc438b50ce314678992dd870a50b72d46288d0f629c2dc5390a14e4785b98618a29c618bd1542f4719321ce6aaea1661261e46796e3242dcbf0db2e47189917a4e9d630cb717e3546d86d18e3b46f89906193a2cc4c8831b66c8768bf1be36c6b8c71e4568499ce33c548e3244186768c508915a314d314a1aac88768d336c3546d8d613e3b4698f60d65a8638db2e42b4bb0d333c1aa7695e2fc3545f8bb19e31cc48d32ea28c569661661e46288f30e17a6a85513e274eb28430c5b87315233c5687b1d617231c548c913a5183e8ad18a30c5e8a936c186758ed20c2dc619b21da2dc4489f15a5d8628ed34c3545b8d30eb274549662bcb10e70d32ec6b8b91c61726d8cf0ed1b65785393e1d65f8758f22b436c698519ce38c528cf17e548768e317e4686d8649da1e45f96e14638c578db314324698539d638c9301ecaf17a284ed1a635c5f8ad1c62c45396637cc105b97227c4b8930eb1f46b8ad1be314388408a311e2443686292629c4a8bb0e613e234314991022c448952162639ce0e7254759aa18a264498b71a635c308d91be3784f8eb28427ca51b638c3ac7387593e1424b8c50eb2fe4789914a38cc332c0ea14a479962845c8c117e27c448c91d638c2b45b8bf0ee3b43f8b91522bc679661d6588658c11b6196408890cb2645c8a11623ac719061961bc3e8d7186264768c71722fc648e324ce5)))
(br 100
(br 116
(k 6 17 0x5391a5a8e717215e5689506b2747098e0d72f44588d1c26086197615a2d4b10c126c08b234538b52bcc50af2dc304cf0a311632c5c89511e2ac408830cb31411a579867285788b0f624ced)
(br 118
(k 7 26 0x609ce3144386f0c21e44a9a615225c8f10a2c425c911ae14e5b88b1121a66c85095e2fc16e2fc5787916a6f9261be4f808e6f8f634c728a730c3946f97212e33c45879122254548364ad34c428c308937c37cbf0df2bc24c3a8c310e5a8b926c0f61d4a109a1b23e83d9860ea498b513e254bb0c116e24ce1)
(k 9 23 0x21c6383e8609c65385285d942578234429b64d85392a182354b50e323c38c9f0952f42245e85a93e36c38cc30bd1c6508638d5254d72f46987310e30c6a868cb526c4789516227c758df1425b8528a70a535c1ae5293e1aa4a88f12e1d65a8ab0eb2dccb05b87d38c3046396a16e5e87194a2bc6a86118634c6b8b10d713a284df2b42c45183e97626c538b715e2f4568b512a35c37c658d71562dceb0cb36c6a9721c613a758bd0459b66f86c8eb1be5b86f9ae1b637cad0bb2e438ca10e31524a8d52fc30424c27ce311e1bc5f95215236c8b1120fa2fc1bc568db12a22cd31722244f94e2d41b6224ad11624c4885698227c5a98e1d631c608ad2c411e3a8c116e1f44588916a36c5397a7386989b1ae30c23cb10eb2ac28cad17235434c870df2d45e88d1ce1ce17a36cdf1525f8458409b223c6a8cb1622845e96e17a112284468bf186458a91b2578a706f98635c4d84599623453891102254558b51ce4f98a0fa1426989516a224658659be294628bf1ae3645c8568b505195a639ce18a5781d4af0ad38c5b8cb07195224c5289f15e224c10c739c4a8b917e4d8739622accf06c98211e6f8459a60ea3687312a1b6428eb0b92d433c9306d94e1b26b8d313e32c6786f9261be4d84a8bd23c6193a13a29c6c8cf244274558c112627ca30d309b37c6b8b51162f45f8b714e304739521962e45e8bf1865d87598a7086a85a88f0be27424c7391a30ccb0cf37c30c8313e2c4578bd04792633c4f8bd1be5f8478893842fc28ce311e1b4678658c32ac588eb0df2f437caf31438c628679963545e8c11c225c4f8629be1be588bb15e508618578c518617a6f9461be5a8d52e4e5)))
(br 98
(br 114
(k 7 15 0x870911825f8e709d3842845b84193e39c5a97217e478738871622e4ab0a3156384678a91b2578da2e437cb11320de468c71c218e578659c6142384718e72f438c4691e1b63044a89d13e2bccf17d2fc9b0e11992e42a49b0cb2ac27ce315e05f39c708792f44884c99e618eb)
(k 9 28 0x2ee354718749561da28c7196633c6182c46d8a139c15a448a11a67182ac719ce35c8d19e1a63a4990e311642874972354c70559c639c6d834cab3a4598b110230c5b8b91e417a528db1ce3a41ecc30c32e41065c96e13628c30cb91b634ca10d32fcdf0e91ae19e4a8b11a61ae538699661aa438588d51d221cc716e16233c2c4bd0cf30c438a7166354284b728c33c698a71aa224738718fa18e478df21429c234c713628c6185e92a2cc5b8cf244769d614239c718db1ae1fc36c7498e2ac538b30d718638c598b91d2758528df156658658d519e35c518db2345f8d327428c658b91b63546b8719a610233c4789b14a13a5c8509b635c5f9be1ae2ac538d53ac37c699da5481dc5e9a635c35c3b83a495354638bd10230c449d62e45b8ed0d309b5dc20cb91d230cdf0ed2a44f820c4a8d7162758c71aa2b45499e0eb354b32bc35c768748ab0eb2a45c9ce1d24f86b8eb1622bc568d333c5f8758e92cc32c2c4eb1ae6187596e1da34c638bf38cb503acb92bc508891262d44689b0eb2144e8718d513a35c9507f204678678af1b4658ad13e264e106d8d51da33c384c70e926c4790a1d25389f0eb2ac528538e10e32fc4f8ab39cbf13e2d4418b91562c4598a511e3a4738c719e2a42c4eb10e10e2c4749a619e3c86995a10e6d8a724c146758b70ed36c558559a61463286d9261a6538739221ce6389f136508698e71ae27c284cf1561f4244e113629ccb03b4e90b524c518b91627087d11e2945b8871aa2acaf1be60827c719ae1444887911a34c2fcb30e32dc3a4b907917231c5f8d32ac2ac5b8df30c2dc6582547930c698db1ae194548bf29c09d32ca715a2cc3a879384738748d716e1ae3c8bd1521d25586b92a75830cd716e2fc738a92d4d9))
(br 96
(k 9 23 0x1ae5183c8a32dc3d8ab0b71c21746a8cb19e3e8678eb1563b46f9620fa3546f97616e38c678d721c33c759261362cc768a71ae37c710a50b738c3a8d91c237c6b8d51665f8678bf1962942d4ed18e37c9f09b09b33c638678cb2ac1f4bb8b710425c38cb714a264590ab24426c488a512e2ec710b719e498388b727c33c5590e3ace50a51562bc718cb0eb14a37c6a97e1d63b4d30cb1f4db0df1c631c2fca908f3b43949709327c4e8b109d11e2d4418bf1561262aca90a513a4f82f87d2ec1f4768a513a2d4b132c38c5d8e50ba274498d51be24437cbf1c42f4478bf35c34c6b8439c627c6f8911620ea3c8bd1da539ce0e11aa5f8c71a6166758d914e13e7687699617e3acdb0c70730ca1a62648732c5a8eb39c214678b50e72f4728b309f36c468d535c6f91214a1a6768e717a2bc1da6589f0e22ec5e8e73943ac294ed15e27c658b317e6d86d8eb1ce1c45389d1462ccd70d313a32cc70cf1b62942947b07b39c39cbd38c244558db1d62fc638d719e39cd51be50852831ce30a134ce711a33c39cb50bb2a433cbf0e52ac18e508679a62d4559361da4f8d70cf2bc0d31c46781d2fe20473b2610a718ed0ea32ce117d0ea20c739621ce384658d70d933c5989f1623946d0b31c64983e8a91da6d8df2b42c8a915a294378c732c718598ed36c31c9b1762bc5586d97e17e1321d4e51462b43b48d38439c5f96e1c22dc739b229c2d4528ad16e2fccf0559b61425b8cf1662ec2fcaf14e6a86d8e51c2204d71be5c85a8378b135c698a50d32fc2fc7d1c21c636c6c88d1c24587097626c31c5a86990a284ed0b31c61c25f85a9da2944d92e1b22944b8930fa3b4698e717e38ca70850e12d46d8449ae2c4538d91565786b87f15e36c708751da39c538a31c625cbd0af1360de6b8d30ed2e434cbf0c728411a498bd1425299e11a1264d8d9394e9)
(br 94
(k 9 31 0x1523f94225c3d9be186478b11a63946c8eb0df2644d8a71c218629c3845394220429c6f3543545097e1aa2ac6190e0df1122a4c71765d43d82acdf34c4c8448d33545386f8832fc6b89b1c67385f8a10f629c708851522bcdb0e30ab35c7389b1761be638eb1b63946c8e10ab0b12246c8e30d930cd50d91ca478618e11ae26c758950c321c6d90a1be354991c410a39cd71a623c4c8d918636ca50d31d63846c8d71ca38c578fa0873ac738d31b236c618911ca294b30699421bc488711522ec5584198e2bc438639c63644a8b100f64d856738a718e6d86d8a730c6a9460731ca2cc6a8e110a698d90e51ce0d32843c9c22945a97e0b50912fcd938c2ac6d9362bcb705b97e224538b1142384638d727c36c30c509be1be2c4728a318e1a62446b12e1ec1eca939c34c9b0359be1765b87d1321323d86c93616e549c61121666d8d910e3545487292e1be538bb13e1ca6186c95638ce12b40e217e5597b0c26f8c714220438ce516218e4d8e71d618629c5889d3845d4418951d616e728e115a27cd91661ca1d61d67394617e2a4ad0eb2ac1d64e95e2cc639b635c384718af0fe2cc6c8db1ca6a9721be2e40f6698c714e1e46d95a1a64e8729662bc1ce698d91b651835cc31662d47089721435c9f0a338c2cc6c88515e244718db2645b9da12e3541aa3c9862fc738e51421ca7189d0c99b222cd70d51361fc468771ae2fcdb0eb1b235c5f8e71864c825cd91ae5a826cd90d92e4b71c23b4e90a10e72b4548d50613b4718711b23a45f8768bf1522745784a9be3a4eb0eb1d25c86c9660b31da518ad1d24f84c8c31122a4b10e71be2e4598d917e2dc749161ce3ac34ced112214748b726c6b87488b1da364448b336ccf)
(br 92
(k 9 23 0x1ca2dc37c8313623c598ed1621466d84993e29c3b4a530c7289514a2743a87b102428a31da38c0c66f9ce2844997e15213e274558bf1da2c43f83294620c294bb37c5b8b332c1be2144e9c25786d8cb1c22cc3a48d0c31d25387510e2fc1464b84f97e1be538b33b437c708e90ea1dc438b32547387387d16e2fc7689f1d2729b21d23b47186590e384274db04e9c64f8719261c2518af0e11d272870883364c70e517e1ca618a70eb0c33947f0cb1d43948f0e527c364950e53b407f1547098e2ac4c8eb0e62148d0e114e2346c95e0e53b4708a70652645f88d274d70d71b62bc5b8e11be15e5f8429861be738ed0e524c658768df1d231c728b71ce6c95a06f986718c71c21866c8709d22ac3843a4a51861d64c872956204d70e90a531c5f8df1566586f9ce5a84f8b10f22343a49510a1d6548d710e12a638ad1b63b43ace71022bc16260ccb16e31cd90af0e12644e8a93061324f8ad14a3a4df0429d63645796a16a2a47397e6782cc768e716e2fcd915624c364b515e2844789909312e1b25f8588d92bc2aca913212e2a4579421d235c7691e1b6529ca162224408770f2234418ed19e15e718d91866f8428af0d72a4618cb15a2d4394a50ab25c5986f96224c7482bcdf1d236c5993239cbb0bb29cd5)
(br 90
(k 9 23 0x2fc508951522345889b14e16233c4c8c30ee26c46849952658e11661966b86b8b327ceb0af0e2284758b31c219e568bb17e0e330cb70cf10e30c7586d1361324b86196609e6b8679562945d88932c35cb139416e7087b14a2ac679a61d6638b313a2ac529ca3ac3f88916e27c2cccf17638c708a10cf1be588598a335c32c718e1116638378b313628438c46afa1ca568c719e699ce1a633c7189518e1622845d9860932947397e17e388a70991a6438af0cb25c34c3c8af21431c698c314e38c579161c632c458b128c32c6b8c30ad38c5793627c274e13b42dc6587095616e5f8cf0cf35c768e30cf2cc2ecc30eb0bf3946f8c714e3845b8cf1662bc718d7186508638e51a62cc5d8e32b4d507087096638c30cd713e1c63847d07d1ec3b44a95a08d38c7691215e34ca70711ce588508e320cc71ca12e5b8eb0930da18e3f8a50fa39431c8d09d254598a732ce90e11d235c6a8ed17e33c4f821ccb13226c548a513e38c58865956156568e13940fa718b31c230c4f8810ad2ac1c2538d72542fc7699e3c8e70e51d638c6a8e10b330c2fc9f1da35c7386592a0f626c208eb1622b4e9274d9)
(br 88
(k 8 18 0x17e2a4cf1b237c5d85b95a19e4e85b92613a579c220c36cc30bf32c354a51ce14e39c2741e42645993a739961b46b8a30e7354274658a31263547094220c39c6d8bf18633ca50df0d51be548e11a64a9d61a625c4c832c7f3ac31cd90679a6488639460d331c26c952bc1aa638d322c34cb70d311632c850cf1ce1fc428ad30c709d21c22ec6d8cf0b717e7486795a19e548679b217e598709ae0e733c6b9321c2638eb39431c5f8a513614a6986b9121a63c8699061a64889f1b617e31c4392e38425c538659be3946a8d71c25086f8d30ca20470852942224c30bb39ced)
(br 86
(k 8 20 0xfa6c9c62ec4189714231c308c31a6186284558bf14a26c31c9d0c995e284d31b2748a315213a73834c6c9aa38ccb0af1a66b85b8bf1ce6f86f8d9166354204cf0d32dc2fc9f0bb1b2658578d936c619c21b62a450848956364478e30cf3545d8e10e119e6b8378598e237c3f94a09132c6d8a91c233c5588930c234508419321fc4798e186749ca07d12e5d8810971a6528528f6196488659361a673834cbb17e39c5b8df284364870d9196708e50d307b2ec5388713e33cd70cf13223434c9713a35c728d531c37c6388f14a18e244d30d32244f8e91963846d8d530ced)
(k 9 20 0x15e1b66f828437cdb1462145995671833ccb30ccb176284638bf15e3887f0db1be4f94a23c328b710e7284e8df3ac851d614a4888b12e2ac5d8af10e14a33c738d72243089b1321ec2949d0a11762144e92a74830ce53b439432ce10fa3ac5b8b30cb2fc2cc538bf35c2ace31d21d638c7087d12a28c729b617e768e71a60b7156748e31be1c66386d9d61866986b86f0fe7284b9da39ca50b71563a46d8951962ec2eca518e0bf3accf1be3942fced1c239c9936436c34cc30e92ec658cf0ab394244bf0e31663a4790d92bc176598ed1ce758234b314e2bc678ed1c636c32c384b739433c6d8af2fc6f9421862bc5f85797639c2bccf0d91d61c4698bb1b6598718c71662fc708cf2ac990d318636c384df1ae33c33ce50d30b73946f92215e214b309732c2dceb0c30b332c7389136430c3ace70b316e718619d235c6c8bf1965d92a1da384738af13236c598c71ae156748528c729c6984689715635c738d32ec1c65d8950de34c6c8cb14a6186d86d9b22ec538991d234cbf274d50b70c337c5f86c9da1b26786a8b312227c718df1b62fc678ed3ac1bc578cf34c354c70b719637c4d8af0cf2fc5d8ed3846b82eceb08d34c388c318e23c5f89f0fa3b46f9ce07d14a5f86596636c6b8e109d1667386794227c2acd50bf2bc32ce30d70d72744d8e312a2dc2746f0b721c38c7d15e27c7685599e618eb394a9))))))))))),
(br 105
(br 95
(k 7 17 0x14e22c498e50b517a344b10b91ca398498e523c6c86c98214a14a499c61d2264578d91162c4bb0a53b424cc71661aa37c538b91523b4db09b16a24c668b90c1126528bd18667836c651661d26a8d718e394678e33143543d89318e31424ce90bd3ac608cf1b22ccad)
(br 103
(k 7 16 0x38c30ca30a52e4588528b93a43b4719561162c45d8db1721dc438ed156598768e31623546498a14625c528e32bcaf2d4e70e1364558df1723045d8851621e4628e50b111e7495a0ad2ac1dcdb102172758cd16214a7086a8931b2608568a530ca7354853042ecbd0cd2ac36cc90c91f47084095a2c42b45e8b92bc2145e91a1b62e4589661823545e8ad31c3acc51c63949b)
(br 111
(k 7 15 0x1562f45c8bb0b929c17a5596e3542ec9b0bd1a21aa4a8539725785c836af66643a95a1ca3548b0b93142e45e8d51360952e4af2c436c568c519a2e45b862962598324bd1ca3b4324c50c536c3545e8ed16e5885b9c23a46892e1ca26434457962354e3)
(br 87
(k 7 20 0x6b9ce6b9a27189b1923546c8c315a32c2d4718d938439c990d11ce428344e729c2e46c8a519238cb30d11722b46b95215a2dcbd0e71862ac4b8cb3b428cc52045e8bd9921ce688488bd6444b8688ba5fc448990d130c30cb10952e4718688c31dc3543b90e384658b73ac39c598a712626cdb)
(br 102
(k 7 15 0xed1b6354234e70c5264214b11521ae394739560ab39c768e5152538e10449da39c718e11b6394930d530c1724a87718a2c4599760e729c3981d9721d25d8b11b63945996e17624c718c517220c599961262cc658a71ca324a5)
(k 9 24 0x12e528b115235c5185494e2dc39cdb0d931c1c66c87492635c38c648b91aa738314d51824383246a9ce3a4588c10e324c5c8d72dc708e50294e929c6486d8e91066a83245f31c354e70d51823b831ce71b63ac6a96e3957d2345a8e323411a539722c4638970e92a439c4296e1526586a8d716e29cc10b916a2c48b0c52ec25c6a8c71ce394a306d92e3542d4b709735c6389b5fc0aa2d4e72cc35471956378538d90729b20be2e4718b71bc51813d7b39c8d19631c1c6468e51ae31c6d926126364378e50bb39c3e8cb18e458658748e10e9294a70e60fa2345296e14e6b84598e3942e4529ce1aa4d8bb5f43f1860db07714a25cbb1a228ce71521826b8e50a531c354688b932c354c30a318e3946b9362acbd0e91060fc428429ae12e26439ca50f66586296610a4a8a713638c548558c318e32c5e8a70b539c599463242ac1f4a708d3a43a49b1322a46d9827682dcd71aa2f42ac4d8a71a2324e71721ce12e5e9d61d239ca30d532c32ce10bd2cc1926a8e738c3a4658871822944c88b1c6324ed0e30e93646b98a3947f04a94e2a438c3a96a2ec6c8618e916a2dc6a94a3942a4db0c91ca31c2a4db17616a6c8ba0b51ca428d90b932d7f04d1ce394639360c7152c78e528c394ab0e91b2394638748d72a4488559361aa39ca70e30a7254c10ab324394b90b91826d8c31b4254518a5152264558214739a23544b8991ca5b86b9821a25c8738e536c31c528e5182648bb23428c5c8d11c2394548bb10632cbd0bd15639c31ce91763042ecdb186324ed23c1626b87597a14626c4b87539c35cb30e92ec548c51ca0d53a4628609ce394a70739aa2a4398b91a2324728eb1625b8478e91621b24d8d7166182658a316a0b539c7487d2245487498a344538e531cad))))))
(br 103
(br 102
(k 7 17 0x1d23546f8b71b6126284579c2192264418b11561d4b9284748b115e1d4518c713e36ca50df30c2c46f8a30b1264388a51c2628b50d51be3147385b972304a70771423a47286309927c5d8c316a2e46c97e1d237c588a72cc3246a8539822dc2dc9318a6b8e3)
(br 111
(k 7 21 0x6c8d50eb38c16a539a217a4b85d93e1a2558c513614e648499261c4428c51ca6d8b51561b6408e70c93644a8418c93845d8bd1c630cad0db2cc1b2538e11ce2544787f1462f439cbb1d62cc7185e98617636cb50e73149908313e21c1064382c92a2f5a315a29c598418f23240e4bb0ad1764285d8de5c8e9)
(br 99
(k 6 15 0x1623a4758d12b4eb3a4718c50e33443a4b30c3364539421ce3ac9b0af30430c688d9162558378a713e344c908b1a22c46d8c12d4304718c514629c6c8d11924b8e1)
(k 9 26 0x22c5e8ed08d3a425ce1063214588284b713214e658658b71ec4f96a0b13a4a50b726c2d4c30b716a628d13ac5a89f14e1cc35ce910e3145b9d626c428470f619c4b8862b42945c89f1622b43d87916a3f8ab0a70931ae5284d85094e7489f0eb1b65a84f8db2542147587196a5f84985913e4c8748eb17a588368933843a47095a0a53ac768e108e32c568b50ad16a718fe1c25582f4e91263845a86d996264718719622ac6892e1b62fc7489b0b53b42f4d113217e1244b94e1f46a8e30a732c38cad156136708e6608748c115636c498d11ce3ac20c5690e08b2947304c8ab3049b0d116a3149f0bf1d22ac5a8eb2dc3a45a9867280bd3b4748731ae4b84b8d714e2d86d14a394c10de2c4c90e51b63a4718c9136344588a117229cb30b916a0dc498b115a2cc6486f14e30c7386a85f99635c478539822f45c8b30fe2b4738d1186be8538758e72645c8708eb1ca4f89309916a2c45398215a3f8758d71ce4289216a558728568cb1a2428ab0ab12629cc10991d63c8738fe16a29c558e715a478c317c2c4558568cb2145e8ea1da384738b91d630ca10ab0e52d45c86f142324588bd1a24b8508c10752e4728b117a35c739166c85f8468469823b44d8851a21a2538b7162336629d6182728729922b4558458671ca2b4e70c11922c4568c5196528d50eb0b12d4608e51aa6b8738cb17a1bc628b114e2845a9660c12fc6b8e70e73245888b1aa6c8344749ca08f196458ed13e759865183144a8a512e21c2947096e32ceb0da19b1721f4eb1c2608718e630c6a8e70a52ac2b46d96a2cc648508d11663ac498890a520418cc916e35c4d8d53946c95e1ae3b44c8870749824d88d09b324398768d51b24183c8d93ac3ac5b95e1da294b50ed1ae1fc5798616a3ac589ce0ed284394ad1ae39cab0991da10e1ecb513632cbf0659d6304558c92e42bc6c87719635c7688b1ce0d93048d384bb))))
(br 101
(br 115
(k 8 25 0xda1fce51be28c1ca5a83d274394971d6354394cd0992ec3046f8ad1923ac6ab0613228c618b91663246a8eb09916a2e47585d93a2b46b85195611620c7585313e3244f0ed23da310c25c394a30df2cc28d8319a0df60c9d0cd1da4a93a25c5189906527c2d48f16635c438c91861c24582e0df2e45a8c90b52cc618d710c13a5c97e35452aee0ed3045d85d8cd1824c81c9720cd39460c8b2343b49503187a09e2545111a4e86094a1be324668c5182354528ca2c85d8569ca294598eb1be378728970e5334478db0c537c708d11923ac7b0cd13a7486f8cd18227421cad176324394970c52e4378951aa18a528a3156156478bf1da1fc910c90c91a4394c50932ac5f8c31463a4274b30a31663a4609761ca5694e14a28c569c60c12d44489f0bf1762cc668b727424c398e31c2528469461a23a4708b3254304ad1d636cc7)
(br 117
(k 7 24 0xde538b31462fc5786492a3844897a2045789d18e2245f8d91823349f07d14e2347b0d514e2043989d17e5b89909f1ae2dca90b72d44784f8931b23245e8bf0bd13a224a90cd17a224953a42f4378bf13237c748b71c218e5a86f8bd18e274a914618e718639762bc21cc10d5334769420bd254668d71123b45a8b72e42e46a8e10fa2f45f87195e3043f88d12e1c2518e793231c5a8d72b41d25a8d519a19a538a31722b4c3)
(k 9 30 0x1c230c5989d1aa1867485c8e13b41b4ab0e92d41225c8c3166354790e132409f354e12b43b45597e1da689b22bc4984e973102166b99872344886f09d20cc28770f615c1a4489026184899208921ca10ad17a6a8244748a712a344b50872cc3b92e0e91924883f9862a44b9562fa17c3f88b0d225cb9854992478328d50ee23c30cab2fc2dc618db19223c5595e17a354558b328c6b86b8248ed116618769422f42ac478b33a41d49d0ab3541566a87721c3645095a529ca09f364748e50e53245c8769ae2b45e8528e92843949d16e354489761563541fcc308712e5686c96a1ca5e8c911e1aa152748ed1c21f4568d916a21cbf0d11862a4518d91923846a8b529c394d716e1ca2946b8a717e1b6328ed1c2354c18b51b25785b976314730c512618a558b31a23641bc2a49711e314508630fa17c368b51762cce90e535439459874902384628bb1aa3444c96e12e2844e80e48d1aa558b336c3a44c8ab1b65c83a4c514e12c508af1562946a8c31a236c9f1ae668294e119a2fc508db0a93946883296a32411a4b8ad1b627cbd12a1c26b86894e6086d8ab17a2d45f8c11c216a3846c90e1c24486c8a9142528748e12dc3b4709a21822744a87294227c6d8b514e2a4af0e91563b44a89713e3045e8e11b2488628d91822a4508891a23545b96618236c6895a6383448f1762bc1ec439421b65388b0e119222c1ecc317e4e83d8c31764f8768bd254254438c318a398648c51da3844a8d70fe3345e8bf1a24b82f4971da12a618af13e186628770973245d8b52e41ca35cc318a15e6d9661b2344c70a912a14c408b51265cc2d49d17e2f42fc9110e12a6184a972559be05f2a44c86290e2dc394bf0fa3043944b89f0a131c5f8ed16e528df0732ec116254df1763145b8932e4364608d115a2fc6d8b918e1725b95e15e1522f4648993946287f30ce3)))
(br 99
(br 117
(k 7 18 0x284568c913610a6a8931a21aa4f86894e1262846b94a0c92b4d11362545990a6644f8930e72dc2dc6294a0923a4a70a515a354770e917e15a738e3284670498ce29cbd0e91261be738951ae126648599a22fc324db0df2f42f4a70e72dc224e322c34438cad12a2245b8c52bc768e1)
(br 109
(k 6 16 0xe72b4588870a72742f49b04d9ce528648e71fc17a7396e1ae6286b9521ae6084d8cd1ce13c608d725c3247395e0d224c748c91b2224224b715e3045495611626c6f8a71525f8e1)
(k 9 26 0x2dc6b8ed1aa0ab30439ced11637c5b9620ed304729121aa22c6f8d7324548738648b12141f4538a91aa27c5a9420c139c648ed16a35c830a718a2a45a8ed1ae4984886b9261927387396e1ae4386a8fa3b4669161ae1ae428e719a2dc64956748608e71be1ce748d51262a47b0831da3a4738738ab0cd3a43b45f8d71ce4185098aba8738549d21ce558a50fe1dc430e70e935c7b0e914e29455853926608973642c4738ed0e73243b4488e71b22b46b8c92ac2849f182498b515a2c4c188f0b227c448d91d41f4738af086364690739421125f8b51ae4586f99a112438648870559be3b493112334284648b128c39491187364628e61ae0be578cd1ce3d86a8559da5b8a9344708c09910ad234644a92f618a388578fa1523d83e8b50e91924685a926608738469d23244386094a1924f9161426f8439da1ce324b70d716a688e138c17a7386496e24c278ab19a29c6a8559be3b43346f8e719235c4b8a73642d4a90d139428c344ad13e2a4468df0f62dc2dc971ca35c578b538c344518a93147093605f94235c388499023b4e90fe1ce2b4608d1152558688e71cc5785094a14a126668e72dc3b4748d13542dc6889119a254518d715229c529621a21bc39c6a8a52346686a96e26c549925982d4e71b2324468b111e2942a44e8e114e5189b08537c27cd50459be354bd07493a364548f60c937c748971b2294a10e11d23b420ce311e354b70df1b2384488a91aa29c4a98a17a2ac4e8d714a2c4ad0a5192384749ca5d85589f14e2844a8a517a2744d8d111e2bc4982c4e91ce3b4668769522f4709462cc3a45495a1ce2b4728e31c224c830529ce3a4568e51a2284708b32dc3a4284cd17a2d45585a93a2b4418c937c3b4748749422b45b88b1a22bc5e8e1354c3)))
(br 97
(k 9 29 0x26c688bd1562845c89318a1aa708c93641d235cd9146354a70d92443649d0d92a43a4871662640fe35c688b918a2c4498c93648b17e36c578e31062dc738688e10b309d344ad0ad07f10c428c519262c458911062ccb90e118a3243a88517e18c8905f1362444e8852fa20c539021925286c8c91222047b05d17e2b44e9bf1061da3a89110e0cc7389b14e2ccab09b1661ec688c91767483c88538c1fc648e10ee2bc538d10c51cc3a4b30c9294719321c61c24989d17e39c5796e728294b71aa3643446a90a26c354578b314e274588bb18a26c4f8d11b2384a10d52642dc5992639c3846a8a91ce51851956668668e71d20d9142324738db09b314478be3a43f8651aebe87713e18a23c768568910865e8b70a13241bc830511625f9721422f4418c90ab26c738db0b11722744187531411e588db1265f8d71d23d85a8a11d20e25f44a97a142578a90ed1dc5b85a8e920c3a49b0ed1f44f85e8ab13e2845b972718508e71da3a43a4718719422ec4997a1265a8cd18a1ce3a4628cd2c4284d91b6398578bd0d73644c8e90b528438c7490a39c1c4b118a12218a589720552e4378ee1d2142214b12dc2e4488e92043b4669b6598ba8a90db0db2cc418f22bc458810b331426c950812ec5585988b15e4c83c97a2fcd537c224528a111a2643e85b96616e4088b10a1622747687f132314499be2443146c8bf1ce3b4a30ed1c636cb905096e2e46f93e16a314538b72a4314d109d18a37c688a92b41524f8c299a29c2a4bb0f62b4d50509aa2b45c87f17e39c6287095e2c43146f92218a2fc738af214334a720c294364a70fe2b45f8b73a4eb)
(br 95
(k 9 23 0x13e24c538d90499c66f86c8931721726f8c50e9284719da1423946f8ad0813144f9c21c620437cc516627ce7314b33b43189b16a28c3787d14e2bc568b918239c7194a18a27c294930eb39c749ae1721be39cd90428a11b26299a1726b8c1152112709561be1826b8e90d93b45285096a314b10759be2b422cd713e1be6287594a126304428b933424cb1152284b70b31c63a4758e50710de2244789910e6c874b1e1d238c2e4d920c3ac9f1021ca498b50b938422ca70e91d62d43e8811327382acdf2dc528a12f413a6f8e905f20c5189f14e2dc3347b0ed22c1d4708e71da19a5b8a71ae27cab0ed16a3648909d14e2d4768e71ae5c87396609d0ea738df304264538e91da759a21ce2d426c284e116e7287b14a3a4384cd0459b25986c96237c394ab0e5162418af0e51625d86c84d9ca1367088314a2ec394ab0fe2ccc104989937cd13541aa6c86c95a15e2b44e84e9562cc418871526f84e8d71be354c114a2f41cc5e8ad0ad3a427ca90b712e598791da0ba5286b8a515a448548b71363b4850731da1fc833acdb)
(br 93
(k 8 22 0xc51562f4e502f4ad2bc6f9c23a430438cbd08d3945287598a13e5c8b10e518a22c7489b37c37c7695e2ccc90c51c63b4519ce14a1c66289b16a14e5685e90e2e4739b21d614e5e8b91ce14e14e5e8e71623b4a50509ca3ac6487295627c5c8e71b2579b6071982708719ca3ac748df1b61d63844a8a91622f47195a1d61466094a0df2f4e72dc192768eb14e20c6c8b118a2dc738db2844686d0ee224438b313e2ac5c8b712a36c749823843842dced19236c6c95e13a3847394638c5a99a0e91ca5389b13e14a3a4e708f2d43a4ab1061ca5b8749b61d236c4a87b38c3ac438af16a2ac588db2b43ac1b4e91c61d6738df1522b4b30d91ce38c428ab314d50d917a182738b517236c5586a8ad3142d4b10d90d539c378fa1ce304569c21ce3ac708e32dc2dced0e137cd7)
(br 91
(k 9 24 0x728d1394578ab2645089d1522945a8b10d13a4394e10ee3b47185c89d1522bcdb0509ca39c708950f225c498a31c65e8d70569ae1a2558b911631435c9d12e36c598688b92f4739be1ae1da738b31561dc3e8a51c62c439c1dce31622f4458d71da7087692e21c2bc5584a94a35cdb1be6087f284384b514e1c24388b0e63446d8ed0fa35c738af0ee294448b10af1ce2c4254e114e1da4d8d7304598c53540f624c3145c93a1a22e49737c748429ce2cc558d50a312e7199204692a718a50af3846a8c109313a6b8e70891c62546495a1c64786093e3b435c6a87f1ce598769b61aa304a70c926415a498df1b62146b9520b33547687b1be384519421c61466b88f13e3044c8a70d72a4304539b61ae569721b6749d61ca1a4418db18a29c39c991da1ce6b8d50e73245888714a1da26c318c10f62d4418d115628c6490a0c51da36c9b14a2c46b8c91aa5781027590a1026d8c1085344214c91625987487498a3b43aca71061d63d8769621723884b9561d6728c124c24c578e512a29c6a9c214e2bc688d72a4cd)
(br 89
(k 8 26 0xc113a0b512a759aa38c2e4df0d939437cdb0c11b2354d70b51b23b4a50eb1be5894a27c758e52f62ac6d8d717b304718730d91426a8354ed1c63e824cc12a438c6a95e0973a47196a13e2e4a30d51825386d8e32c43b42a4db1723a4df3343546f8db14a568354d918235c4e889091394768559be2945c86b8ab36c35c6f8ad1b64184a88b15a1aa37cd725cbd0d539c2d4274e71d22a4558d50488b137c3f8833ac39cd90eb38c3b45d4e713a38c9f0d91da5287695e628758d906f3346a89f17a1aa578729ce1d23b8d70991b2518728d50e53a47394e1b25686a8e50ee294538ad1ae548748d72c43a46c98a15e2a4388c514e6d9921ca39c6a8a90e70c9354eb1c61ce6286b95a18a35c738e519238c5893e0eb3543ace717a324728cd1525786a8ad36cd1)
(br 87
(k 8 19 0x1a23846687b14e1723345e8a110e29ce50e51826d8c90ab19a1b6688e11c613e4d89d1260e1126668e51362f471946182344d50689aa649da1ca628518d53946289f11e22cc915225c338870d11022d46a92615a3149b0b1172558354b517a2a46b9c616a2f44f89b384274479b66f8d90c919a126608648d727c19a394a310a2b4b90d72543949b0519a22ac708c11aa4c8608e1172274b11b615a718df39c126688d51b220c4784787d1ae37c3b4db3043b46a8d92643446f9422241367384d8773446a8d9106224438d71da64868836cad2f4718ed1421626f8539ae364b91c20d528c6c9911da2042d8970d52544e87691221c3547709338437cb9314eb)
(k 9 25 0x7083446d8c527c458ad1722f4df1d21be24ced06a93e3b4eb0769b67186f8cd0df1923348b1da38ce70bd17a7285f10a3044a8a52ea19c2549f32437ceb0df1722947089f314748719ce3b4668d528c3846d8eb1da39c2d43acc90eb3145c8e71b62f4df0db1c6668738df30426c549aa152438de0db37c314eb09f35437ced074946478708db2e428c6a8ed1c238ce71923f8324629be334518b51d2093294428b51d221c738ed1723546f9c61422145c8e71c237cc10e52f46892e1ce24c2788513a3645e8e51a23346f84a8d115a36c6296a192172588498df093364c50b12d438ccd1d2304738d528c28c5a88f0ed3a46a85a98a344648df1b60a522c4d89507628c758d517236c648df3049f0708d917a38cb90b93a4648df0b5354144c10bd39c38ccd1a236c9735c394718bd0d70d928c5e93e13e4986c8d11922b47186b97a394669d21c6314708bd12621c6d9d613e2c4d50499923345a8d51c635c5e8e91b66f85e8db152354608b11c67684f8a31b62b4719ce41835ce10d93a436c518e118a344eb1ca354768cd0e115a3b4384418a32e46a8d10d13ac2f4689261a24d8d70d51a236cb50e114626ccd1d26f85e8d90bd2b45c8751be394668b11d61f44c8930ee284768d53042e428c498b91be608ad18a0833ac668df2c41a45c9361266d85c9c20e622c628a51063447089b1b61827299213e344e939ca70db19a1c217a3345a9a23642d4b91da19a6b8db1d26f8748d5314364c905a8b91927287d0d50d52d45c9be3b4e30df1d23b4538d13042d429cc11da1c25e8ba98a2b4334851ca37c718db39cab))))))))))),
(br 108
(br 104
(k 7 21 0x16226c668a9142214628c715a16e24c508ab0cd5d46b9be03f9d25b8cd0d738c758db17231ca50ba95631c950d70d73a46f8c31d64786b91a1722acc38eb2fc17a558e31d61ae7486b9522e46185f9a64385f88717a2844a93a1d6678e70e91ce35c6685592a2e42cccf1b61c4568cb1761c639c770e91ce204871525a8748cf1962644488b1ce2845b8c3172314569ca1562945c8a11ce31c5d8bf0bf274ed)
(br 90
(k 8 22 0x314738db1921321a4758830de2a4cf07095a4288d10235c528bd1621ae13e768e71c62cc5f8b10b31f44d8bd19e36cc10bf1ca2f4628d71ce3ac5496e30c2dc678b90e51062eced162334758db1862a4cb09b1b62946185d1c22e4388478932b45e8b11663ac549aa1a624c598698d73044d8eb1621ae304758b117a3d87f0a732c3b45e97636c6184f96e1b62dc448c3314548e73a4d71060b6718d31c21fc468bd1b61b6558708d331435c5f8d3264354709661b6438b90d33242dc4d8a712a2c46987f11e658659da39c20c648d31261d63d8950fe2e4cf0d31662844d8b71963b43f9d230c9d)
(br 107
(k 7 24 0x4e8de34c7d0b7314658c911a31c448c104493a5f8750b733c6184f9d233430c1ec6196e508bb0b717a27c748cd11a31c648c519e30ca70a10411f46988d10a2fc6688919e3a4638c9176384618e524c7385d8c513e39c950eb19a3a45e8e519e30c738bb2cc32c5b89317a30c27c5b9d21825d9621d20fa3a4650e316e5085b9621847286091a38418cbc89313e38cc51ce30ca5)
(br 97
(k 0 0 0x0)
(br 100
(k 6 12 0x8708736c678d30a731c354b30d310e28439cb31d6568768d52ec37c67996678df1aa214568e705697e2ec890e731c7585f9c64981c4a715a31c548cb2ac39cc5)
(br 80
(k 6 13 0x6f8e91761da2e4b71b639c29c3b5751ce2a4cd0e7172384c70a71ce7285b8e51ce5f8728e71c26298e39c4286f10629c5b8b91162344a8c133c29439cc509b304538b117637ce3)
(br 70
(k 6 15 0x719c25587310e1764d86d94e156768bf2ac668e11962ec628a70e6448cf0ab1aa698708d51a61b6608df162528529d20749962aced17e36c22ccf18a19e708d517634cb90d51d2758e7)
(k 9 27 0xb10ea2044288917a314528e312637c6d8cb07914a23c2b4950cb07b2cc5b8b10791025f49f09f145753341e4a708317a438658b718e2b4538830c72cc334b119e4886d8e111238c6a8c116631c9b0668d518a2cc6387f19e37c7084d9ca4184f8cf18e1c24d86296e29c792e4354678c12ee31c588b316e1d236ca526431c538679660850772447684f916c58991262885b8b31622643586788b14ebb85f0dc25456852224478678931622f4394b705127c2dc658bd0e23a48f0d51da1ac40966314730b317716e2cc4b11e06394a3145e8b95f4bb8a70ea2cc5f1122543d0d519e2cc638ad1ca18e6286392a3b431c5b97a3c85b8d517233c7290e1c612a768bd1ca3a46d8b926cd30679c216633c748ad1b6314478932fa3c8871362dc718a71a64e82e44e9061944989b19a548708cf14e254669761c63940a532cad2ee1c4b716214e37cbd18e2cc5c89305694a27c729c21c6394c50e50912dc388b10e52e42749517627ced2ac7381d4ad11e1526287f14e2f41e4d512a3b41fc478ed2942b4668bd0fe3b4870b11da67861c4f89b11221c4c88f1062ac67392634310c51aa2a41dcad0fe2c43e89f0791aa4789519e3b5bd05b99a3146a8ed07933c5988f13e36c55b561a518a354678ed1e4d58b10ce2a8528b11661d2628bd0cb3547693a18a33c668b11b625419a439aa2f432c6a9063b48b1ce75829c910eb2dc2447517239c2c4ed0e70f43b4739522ea638758b92141c45b8d514e2e4738539da31c33c6a90a438569a61c62dc6f8589da33c5d8eb1ce3e8718cf0ed1c63c99a16e3b45d8c71b639c6f8ab15a3545c84c9022a433c558b92c42a4cd1942cc16e7195a29c668569522c47305b9221f44e8b91163b4e50df13e2b46d8b90e32dc598539ca34cbd0b71ce366768db0d537c2e4c11523341f4b126cbf))))))))
(br 106
(br 88
(k 7 21 0x3ac748ed394932d4b314a638c11222ecbf0ee12631c6b8eb2e634c9d0e52e4394758b92b4628568ed32c32ca90851d4394b70d31ca6785a8c70bf17216a748ab14a324e50f2314538c12bc2fc4889d19e2b4628eb0f22e4529c21b62e468821cbf14e1d43c95e31c3b86398a2cc4d8890fa6f83b88114a21c6588912e384cd0c798a2bcbe8831ae1ae748ab1761366d87d0eb1a631c4895a32c2cc6f94e3441d24b89b10629cb90db334bd)
(br 94
(k 7 19 0x2fc6b8791325c87913224c6316627435c558e517e29c891760911762fcab0e31f4408990e52e4710b914e24c7b0d717e438c30e51326d84c8b317e2bc2bd7d1b6204618b91966887184b8a713a7296e07d2ec6583a92235c538b718e36cc50711720ea6d8669061ae2ecb70bb2a45f82f94e738738498cb3ac6d8a71ca2fc638d117635c578e3186568334bb13a3146d8d715e30ce9)
(k 9 26 0x1e45489513233c5f84c8a715233c4d8e92ec264748d31b60fe4d9721a664811e6d9a62ec7585d916599ce31c5a936304cd182538ed0cf2d42fc769561827184d8ab16a38c8f0a71362ac9504894e33c6f88f1566286988f1563b46f95217e2d46692e1523b4eb1a21a6314468c114a23c5a8a93246b83947189708d36cb91ce2546b8b519e344304a90bf3a4629761a61a67586d9821825c87596a2646883a95219a678679be2ecb308b1ca2ac3a47d0f6314678db31c6190a0a739c758751ca3b4598971c62ec6289b1861e4548c716a5b8758bb0759ce35cc116e2fc6f8e51a62ac638c91862d49d0a91663146d8e319e2ec688b51ca31cad0b31ae26c7187296e13a16e598ed3ac5386f8bb2943acad0eb3a415a758c122c2745584495a1bc6f9221763a4758ed16e35ca90b31a24b8648e91ae638548c71ca37cd30c11ce6785287596638c4b8d11022446b8e93843945d8b312e34c7488118e3b42ccd10d12743a4a50a513a648ad2fc384568e91d62cc638bf1da33c394bb2d4619260e20e233ce30f22ac19e548912ec6285f85d9ca3b4598e734438c698e718a4085d85a895394488ad1a61ca34c990d333c628b30f25c84a8c511624c3b88d13638c6f8cf16a1ce6b8769666085d8931562e4568c518e35cc90e508b0e2638bf1da2cc648bb3a46195e1b62a44a8548d315636c718d11c2568438d332431cc50eb1ca3145487518e2ec6492215a3946394a19218e378c51762a48d0d31920b2548d118e36c36cab18a3849d0c73b45c8254e50c73b4548c91ae578c30e50a929c6d8e31762e46199a33ccb)))
(br 104
(k 9 23 0x718e10cb0cb1764285d8af0e132c668469724a9be19a768b304e836caf37cba8c1254bf07f274653ac708ab1c6bb8cd0d21d44a8ed1dc152658a308b13a2a44a8830e2214499d615e2ac244991da2f4429821822e4418a3334e70ad0c10f6578811c61d25985d8cd15a164588b31c639c7688d2acd70ab07394636cbf1a62c4174739d21ce658ed1ae0d32fc6d8b11da6686995a52839c6b9822a4658659d21962fccd0bf2c42ac6d95a2ecb50c107937c4d89d1ce1ce3b4af0af1ae37c810e72ccc50eb1a635c568e315e5e8ab1321ac2acbf10638c6b8750ab2544d8db0af214749be1ce34ccb05199a3a4ed21c6187084a8439562f4429be38c304d70e3314314eb0e12d417a608990d332c4a9ce1a628c6b8db1d65287095a15a3ace90a33b46191e19a1d2698d709b37c498790bf1be6087387f1662243a8a908937cab0f61ce2cc3a8b12e43a4c508d09116a2ac529a63044c9c61c65681a66b89139c7489b15a3148f0cd0cd3a4cb0e92ec2bc1eccd14a32c588e315624c5f9da30cb70b71560ed2dc950b732c3acad0ed1223ac6990e37c708759721563849909d1be5f85696a1be6b82fced1c25885787595a1a46f8b132432c738a13346198e1922bc468eb19a22c748469ce2446389b166196438ad1ae30c2bc5a8b318222c748d71da2b46192610231c5d88f19a3b46f8cb1822b46b8c31d24c8658ad1da1d46089d1863a4a50e11da1125d88d1062cc6b8b519a5887385991a1e4498c315e182508b51961ecb739439c22c4190a32c5b8bb17e2247185a96616621c5495e1b6314728e91622ec608bf26c3845a8871365684682c94a3845f8b119231c23ce31665082ece50c937c5c8eb08516e2848d10e2fc73932136634728e90e92cc2e487176196478bf11616a608c90a138c9d07194220c52873196234438c70359ca36c418df2bc5a8eb17e1921ca598b51967394630ccf)
(br 102
(k 9 25 0x558b10b136c348830a126c7185092617226c4b8931ae254719121b638c38cb9154618bf0b11722f4718c31c424c6999217e709be1c22e4718db0ed1b639c718a51c21ce50aea30ca30e11ae314738e31b61c27285f9d61ce38c6d8eb2e45d8c32b428c5d8e30cf1a6708eb0ed1c6588558a32e431c678e3176568758d31c62c428ced18d29438cc7047384550e33946193219e2e4738eb1661d61d64998a35c38472962136768bb1865b8126758a518ec38db1c616e34c5a9721a635c6d8e32f434ce10931723842c4db1ae39c71aea1c64c85e8b71b6184408eb1c620ce5186658384c51ca33c7184d8e52f4314728bd0c51d47194a1a6204728e31764f8679921962fc5d8b51c21ca5b93219e3945d8952842645f8ad16a6382dc67136234729661a61a62cc9317a166429da09b3945987b0fe2d4768e11c631c973a40ad156658b31b6314448e117e29c384b1394648cf1ae3b43942dce90bd3845f86b0e9166628598e9172448a70cb2c42e4e70db1d2384508e73b46b8538e51da384c919eba8e318648833cd314a2dc558e117a2c46f8db1ce30c718a70d33b434cc916635ca90df1622646387097e39c7583d9723145986f9ae0ee6d8548d70eb39c6495a09524c768bd1c22e4b70ab1ce2f45c8b118e13e528ad16e17a7585c92a384cb1c619e31424c24cb72cc648c7112384768638b31125085f97a38c24c7590e748c31e4698e1132234478e517e37c719261c633c910932ec6d83a462926598539562e43283b8bf18a3845d8ab14e23c588e30e93b41da4f99214a2b4db2143a4468991b63245386d9da1ca3acab16637ca10a71ca37c4c9ae1d637c6b8a51c62e44a8e1176658528499c229c4186f1522e4598d31be3b46b96e14624c4c8df0de1be558871ae1ae5b87693e3a47197a1ca1ae3ac5b87117a2ac6594e1566286b8cb126264bb0d33b40ea498d310217442899324719ce30cc1)
(br 100
(br 97
(k 0 0 0x0)
(br 118
(k 6 15 0x468cf0973145c8749661d233c5c85c8e91763491e1d23d8950930c633c748469825086995617233c4a86b9422f4498ab264394748df2241be2ec931dc7386088713e2ac448930f6718bf)
(k 9 25 0xc71ce18e156758bd1665684a8cb394748b10e519e32c5f8ad1b617e758d70af3a4990990a32b4294af0db1c60e24997a1d45504f9963786d93a1a439c15a748e761c2f44388f0a11ce5e4af13e7285f8a50a503d5dce515a35c558db1c41967293a538728e91b635c4a83a4e50e63889d0e55e45884c8c08e71d2539820e235ceb0d23e8608d717a3944a86f19e1ce25c7595a09939caf34c1ae6082f4e907d126718699b61a66b860af24586f1961962cc6d8ab18e4c87297e428bb0e705f982728750e7294698db09311236c7392a1b65689d1ae0f634ccf3842bc5e8851ca2c4748692e4264cf04936c5f825cdb2b46b84f9c210a2bc831d63a4274c764c29c33cad20429c5297624c2b46d8e95f42b4748d722436c5e8850db2b42b49d0db1ae3a48317c36c33cad1c22ec488d71d23a8708d71d213e5c8af1b61d217cb10db2b43a4c7284df07594608b14e638eb3a4708cb1761a66085d8c719e3846d8e937c3a45288b14624c448cf08b3945d8e71721b6658609661be6995e11e3842cc678a11167289905739c7197e196304748a312e24c4f8638e939c698e30e51ce36c748e3176304a12f48d0bf08537c5289711e254638d31660eb25ccb0569c22545f8b314234ccf1ae1422fc568cf2bc2746794e12a35c568bd38c1d65686d9963845185798211a4985093e7395212639c304b31d634c718db16215e25c9d0cb0cb39c6d99e1d238cbb0e917634c718cf1b6538759ae11e6382cc6d88d3049f0e31d636c428612b4224538d70e533c428ab08b31c2e87296234c6d8e21ce394e10e71d631c678d72a4b505199629c528a91d634c28cab0e51d23e8930e92cc32c5590a1ce34caf0cb2ec1762ac4789119e28ce51d636c738b11022cc970e31964f8518d32b423c5689712211ebb841912142498678d720424c5184927c27cbb37cc5)))
(br 98
(k 9 25 0x748e51da5c85c99e2a431ce30e919e394718de17a3c8930b91d2528ad04b13e22c4b1942f83288b08b3046458b29431c7915a15231cb30bb1ca5382e4569962a45e8db0e529c768b321c22c21c5987f0dc1945f0f24e8598b91c63a49b0e91ca468748c12bce70e515a24c718a92c41be528b11d20fe31cbd1760ea718498429be5b87391a3b4eb0e30df11633ceb0df1463ac32cbb19e3b4539721462a4910eb0b938cb10df2bc39c759661ce2a4db25c3ac5d8b91b6136658b31521d66386d94a1523ac609ce2c45795610e1965883049f18e2e4548af3a43a4ad0b133c32c768ba09315e7492a1962c4609c61da5586f8f215a3acbd08536c729a617a36c2f45c9be23c578c713e2ac274cf0b1182294678cb2dc23c6f9d629c32c418af15620437c790af22454893176768638d315a3043046394a28ce30db1562b4718c114e3b4469ce5083a4c71da15a39c748b138c26c758c72dc126748b115a2dc519962cc3ac718b117234c578b333c6d96a05196e2ac204bb083274539d62f46389f162176658568678b718e22ceb0ea2ece308919628cc107592628c6787d1622f44f8c72443ac608e334c3ac6987f1765a8609b66b8608e90b93ac7389b13e38c5985087295e5a8758e724c4e82e4e525c13e6099e16e304204830fa12e3ac9313a106528718f20f2598609725d8608e51da2bc599461462544699636c0d21765189d112609ae708c3)
(br 96
(k 9 26 0xa917625421ca70a92ac3b4b90871267189b08f13e2a44d8a7294468b10cb1c63a4528ed176678738a72b43a4af16e2f432c739ca15e2141263b8b11121122b82957727ccf0ad19628c5588b13e738768b91c63a84f92a10a176738cf2dc29426cb715632cbd05c94a14a6791a0bd26c4a87315628c3488d1123ac5c8e70ee1ce569ca708728ad1d22e4548759262bc4a96630c33c758bd1ca0b93b4af1866d8df0479b62ac1dc36cbb156768e316619e568bd0a50cf394cb0ed29c5b8c31ce37ca10bb1ca2144388d0cf254758e90932b45986796220c2644a88711a394e30e512a1d6428a91ce5b8a71b61b638c9d0db1ca2ac408af1ce2dc4c8e32946f97e0a538c39cbf09d2dc2b4931562c4748b305f9c2728ed11215a3945799626c2dc4f8ed1ca5387197a30c6d96a1562843b4e71262dc6f8bf0e917e2c45b99e1be39c950c299e5684a8a91c62c45f8df0df33c1be159da538b308519e6d8528df1ce2dcbd04f9da39c748951562b4598db2d4619a608b1b63f8711660e62a89108b2f42cc2cc5e9d23944c91a1ce1d6678b31b61b632cbd2d414a3f9761d2264b10bb17a294758e516233ca718610630c518cf2dc29c27ce734c2bc5d86199e274729c237cd7)
(br 94
(k 8 25 0x2444684597e1165c86538c5a8579c20ea6f97e3843e89714e2344d89f1da2d4ab16609d09139cdf3ac5d837c5a9c6384a10e71c2548718bf0bf2e4738a316a2cc5d9321c63ac408650fa26c5a8ed1c2394b11d20df294748e31622342d46393614215a4b8e914e758890a30ed21c4f8ad1d63a45b9721ca1ca5a85384b90e2d4eb1723b4478fa1be294538b716a31cab05d9be7099630c274274e71862a43acbb1123844785d8759462144689d12232ce51061d6558ed0e52bc5f8418ab1862fc758e131cdb0738892b43d89917224c428e51da36c5a8b107693e2ac5c8b518e5c4568b10793ac729962bc5f88d0931ca5b8448e51621c2568568e72ac39c8337c619a61121be5089110222c1be7195629c1426f9761be264b31863a41cc4088318e2ac4f86f9a63a4cb0d31ca3a4b10c736cd7)
(br 92
(k 8 21 0x6d8509c62c4578b70db3ac2bcdf0bb39c31ced0bb38436cb50e51c62345b9561761c66f8e11b61be5884b84b98e3845189b3b43b4b50b51d6384768ea1c63b47d15a09d37c7095e1da4086f8e32ac1c6758e11565b9961c2598c30b70a739c2543f9c618e5784887d12a29c2c87915a3a4df0df2cc37cbf1ca30cd311a5088519613e36ca50cb37c2ec1e4eb1a6738890a52c436c658fa1d24085b85d9be7085384a8bb3aca90e72b40991d23a8b73ac708a71a64e8274e92cc2ec4d8cb18e36c6995e1965a8bf1da30ccf)
(k 9 25 0x5f8528bf1ce34c9d13630c6b834cbf1ae29434ceb1b626c5d8c32b418e568a51862ec850c71a630c8b0569d635c284d314a2ec6192a2cc39c5d8cf065922558d71d230c758488bb1ce14e264db0912ac6386389738c598bf1d230c7594a7281a639c438db1ae13a5295222ce90548d719e748bf38c5d8659d630c8d0d31b638c448ab0a51b62248514e19431c7911607b2a4990c319e31c910a918618c328b30fe29c7389915635ca13b433c4f8e31da36c2fc37ccf1ce1cc768d72a42ec6d8d327415e678d32cc2fc428d31ae3a44e8cb25432c6b8eb2ac728698df1ae394a10bf02ecdf10a5799e28c4589d1ae3ac294598b734c3accb1ca568c33843944a8933845689114e20c4b88114a2744f8579b65f85f9a61a6394b70b71ca2046b8699b629ccf0699c233c458a110236c5d8bf38c36cc71961a609b34ccf0cb1a63846b98e18e5685f89b394e904f8c70e32b45184697637ca10d313443822c9513a2b4cb0cb13e538659261ae37c34ccf18e32c853ac6186985f9be12234ccb1462ec618e11ae394122558bf14a2dc618e1071224c709314232c488e11a630c9d3b4b11ce21c9916e1c44d87d0cf2846b8a315627c428bf18e0a11ce29ccb15a394d31661ae32cbb0729561ec4f8bb16e2fc3e8cf1c6588c30e31321ec3989d1462cc568c33846d82344e8af1ae27c1a499126638a306b98e5387d1c63846d8c317606b31c62c933061bc768639165f4568a713e1ec6d88534c14e698ed29432c5288f15a27c589ca74828c35c8914e14e498e916230c6d8e322c32c6b8b118636d8705899636c6193a1b6598ed1c275838cd314a26c4f8ed14e2fc758e11b630c678d72a4b5)))))))))),
(br 109
(br 107
(k 6 17 0x891722844288b12e2445389913e1aa2e4e51922fc334eb0cd31c628668b918e244448971662fc49976142116334eb0bd3a4c1)
(br 103
(k 6 19 0x2147585794e34c3648f1761cc2346994615e2843f9262cc2eced0af1a64d8708eb0fe588588c125c558df0df3142c4c7062936728628e116638ccd)
(k 9 27 0x6704baee1162cc5089721430c558851d41963a8ce6f93a2845589b13232c709770fa38c4b8b30df12e32c618b30ee3a90e10e468a30df1d232c718e11361dc5887d146264688bb1065b86f86f90e25c2e44b93a1c25b86f8d31d43848513676875826cd31765c88b0ed1a24886892e1d65485c942172438c939c1a65983b9562046589b13e3643245f8fe1564586992e0ab37c9911a10a5c86996e172619aa1b20fa244df1a228c5d8ed186186608b91aa39cad0cb1422e4214c10e31c2618b10c32ec2e49d1d67284e86a85c9ce698cb1ca2845d8728e7364394a90e73243845f8b91861d4648e91a25694e1d2172518cb1562843e8d48c91621365b88b14228c2f8751b26f8588ee17e468a70e712e364ad0549962e4e50ad12e1945888716e6095e1ca1d232cd515e39c30c558e717e5687395215a30cb90af0af2fc648971a639c9d1c26385f86095a1d6728891962cc394d50e91ca3a83a8873243847291e1463ac5d88f28434c609da32a6a44e8e117230c418b31922ac5f8751425384e8d51b234c598c11765b8274e511e2842dc731663ac2dcbb0a329c588bf0a311e548c915a7397a13a17617c970d518e5688b08b2f4354a30c72a458825c538e11921b5771062fc750df2cc274a10c91ca31c244bf23c18e7387d1c2408b707d10e324ab05892225c518a90ae29c384479ca2ac2ccd326c10a5189d15229c4687b0cb31c2f4d31765c98a196126568c11022345b8659561ca6a89f172172284ed097142394468e115635430cad1a64784688312e21c6397612e3044e8871262e4688e52bc32c508a31562ec5797a1be6483b49716e27c3d8511422b43c8770730f624c479be2ac648af2cc21c7283d96e2742a4408ed11a3449709d1721eca30ed2cc25c891924d85d48f1261822dc7710e25c489d638ccd)))
(br 107
(br 103
(k 7 17 0x758b51763245e8d91ca3346084588f0e532c5b8e91922cc304cd294af10a112608730f623c2bca70a7364558e51da324304b50eb3a45992a1823345f87594a3945585395e19a4186692619a6285892a3849b0c917a2ec5c8a511a38c688ab1622d497)
(br 102
(k 6 17 0x364598d10a5314394ad18e20c3ac9317234c398ed1c61422e47397a1726a8498ad324344718a118a2bc728eb2ac1e4758d10cb264648d30d13045c856966354b7)
(br 99
(k 7 14 0x498d10b92bc6285792a1666184291e2ec32c478d518230cb10c30b11d4718c918a2ec7094e1b22e4608c31c63246f94a08b3a4648a51ca30462852996384589421a23846a8c908b2d44b8a7122314ab0c11c21d25a8c51a22c45286f9c61d232cb90953242146a8a51221f4c327c1cc618a10e238c344b30df324698cb1aa14e38c3a95e314ad)
(br 87
(k 7 15 0xe9172354354e514a1ca224b514e0e73447498232c3ac354e51a234c658e32c4344c90c115a37c758e30fe39c5385b94a5d86f84986a92a758e7314394608df1923146997a3643a4718d11b22ec1c4bd14e17a608749962e4b3)
(br 93
(k 7 19 0x204c51ca528c10a52cc294870ad30c15a599261be394358529c2558608811122cc559621c23446192e1ca384628d11663e8d91c61ce37c344ed0b32d4628811c63f8729721be126568cb14230439460962314718719b21b2304b723c24c728a51663645088308338c7397e1422dc2dce718a2d426cd316214e6183992625c38cab0fa364bd0c51ce2ac4c8ed1722c4eb)
(k 9 26 0x598e130c598b12947386f8b309e604e30d9224768851aa1b2478ab1e45385b8b308907f2944d9b213c538851aa23c558ce20c0c31026c8fe1be7186f8bd15a3b4539666344284291e2ac6aaea0f22dc598ab0d95d45f8551061fc730c31962f46c9ca1922c46a8c50e63b4559d60a132c2f44f8ad17e384df0df2dc37c32cbd1da1543696614a748d50a103924c5e86d10a3a4ab0b316e3b45f9d6458619721be17a558b311a2c413e3c8bf1c62cc6188f1b41e42ac8116638c47b02364758718d92dc5384083695a3a4728c91b2344394759623843245691e3147305e8e51cc598a707a12a759721be1625b8e91ce1322f49f0e129c628c91fc2545e85c9561ec2f45c8e52644187507b2341cc558b92243248f1ce0d6224478b71c2324658e70892ac3d95a429a616e1b2748528893442dcc90ed102136449a61a65c84786c942618758ad1be5985e9562c42643448515a6a96a0e7089344498e11c6314d314213c2d87f13629434c558e11c630c749be15a354b104786934c7394e1c63445a8bd39412a628b11da75838c7596e234748b11ce6c9221a2324598cb0ed1963a4728e11a2324719a62d419c659b20933945e8cb1862ccd503d97a30c478618ad2ac708d51a26f85a8d91c62c4769d64b827c428d318626c5a8bf0e26c8cb0d11423ac5f92a08317e2546993e1d25a8ea14239c5f8df0e23f85f9121d2598971323545c82e4c310e2544c897136284658eb39425c4f8cb1ca196528b316e5e87584f8e73a4598c312e14232cbd13226c39cb70e91ce13e758c3136114598e50f4a70d10d129c728b92b41d64a8750921c434c5f16e39c568c32c4c1))))))
(br 105
(br 95
(k 7 18 0x7d29c4d89315e1c45f05f1827485e8ed1ca4f8b30b11aa2d4ad09b314204548710f22444f98618a2d4d112a18a33c5888110e3645d8679da18a688628b113e3a4768bb09b33c331ca17a3b4eb0910ee2d4628bb10e26c7289f0b131c758bec98628e10b13b46187695237c5c8d11ca3ad7d0d515a2045986a99e27c688c71d632c39468972458608b50952e428cc519e7185a8e51aa32c254bd0eb2a4468df0e52e4748991a22b4b7)
(k 9 25 0x33cc11be30c648b71d6394468d523c3f8749b23841da2a48f39c5786a8b51062bc3b4ab0d91f44f8e538c3942ec7199a354354891b20a339c4f8893040ee769621aa2ac3a8e516e5e99608b0c31fce719a2ec2a44095e1d24f8df1623941ec398891ce30a608339863945a9da1ce3b44797b1563042bccb162394c72b41c6738d51b22f4618c90d52b4708ab0e13a439c6a8e12a438cb107b10227c4888915638ced1ca4a82c4cf0752f4224618ab1be2f46708d21c38c568e935432c3b99a156354748e32542ec33c5d97a354569ce15a2ac578d51c61c67396a3949b0e91d6126214ed0ab31c3b4d90af2ec648e108912a7186a8931b2304648e123c2b47187496a4f84296e18e6587484f95238c7589b15e234304ed1aa1c6354c917673826ca91da384718ab334354768e90b7324668e70c91e4cf1ca538578e715231c304891561ce5d8710cb0ed27c3f8c71762acad0e729c38cb109515a39c384bd0bd28c6f96e1da668648649021c4428890ed2a4668bb33c3ac5b89b1b231c668ed176132738b521cb30448489ce5e88b10e2cc2cca70d51be678659761360ee538bb13232ce90890bd39c39cb32542345d87512a718748cb31c30c7196219e2c4748a3186758e52e410e12a558b90f22cc548ad3542bc759622d4418589da162718bb08715a3b45d8df12a6484287f15a4c87199a15e2cc25ced1122e4588e318e3648d0871721da4b8c715e2b45d8df24c0fa768e90b138c6c93e1561aa758df15e234418950df24c7287693e2ec6c97a1523247189b1be2246a99e628568cb15e2cc748c50cb2ac488638c50ea1fce30bb166708c30b715e2ec3687d1962b46f99210a254568d91c2234728c32c43ac4789f1d2334718c31562bc638c51922b4728b129cd1))
(br 103
(k 9 23 0xb70d932c538e31aa304871561ecdf1d63647686f9ce1ce6386a8e72bc39c7b16a1c26282dc578b510239d750fa71839cd92cc194718e719c6a8c15d45285f0d630c2c8961d639c718ed1c214a6a8d909916e5a86c8b52cc3ac9d20c950df1c23445e8579061acb88b326c3ac558af1aa3b43ac6893613620c769422742bc759321a20e6608c31d61965494a7284b8af04293a25c2749510e1fc618af3ac2a4204eb1720c325c9b09b2342f4af0a5274c108d12e304758c31aa39cc70712cce902c9d63647387399630c7685e91e0cb3ac344e715219d8309b13218a658ed3942d47388d1862dc750d91da38c7387529c2d4b306389d1166087515239c528ed16674822c629d61d6728b31da3a46c8e718e418d528c3845a8e70539820d239ccb0cb28c4b8a517231ceb0a71d639cd90478d5136364d1394b11d63a4769523445c8a5162354358a30eb1e44689305492a28c32c5088511e26ceb1a23a446813ce92946a982314294518790771126089d0ca23c5b88b1aa2c4629ca1423b4428bd126394738c314a354688c51725a8b30eb142142518d5196304558e7364bf0c118611a708750e736439c758e52c437ca90cb0e539c1e4e111231c598609d2528548a50e53043d85296226cbf0eb1a23b4738609c22cc9d0b71ce37c468b31b25e86c8ed1ce5a8528e113632c1acb31022c4304bf11a1d45a9725d83a4a30e71966c8688e531c21cdf0ed0fa548438971025d83e95612629428cbf16238c688c5274196548739463a45b86891a37c32c559762747188118a398688629be39c6c8b10e518a21ccb0d92742ec931565786f9c215e1be2a4c517e2c4598ab26cc90738a11d624c6f8c326c28cbd8df1526487910a1d22bc5d8a91824c8ab0771422bc408693843a45094a2d4538739aa31413a4c8a717a2ac6a8c72e42e47496638ccd)
(br 101
(br 115
(k 7 18 0xe62fcc118d2b44c89b0f625c23c4684695a25c2f98e0e625ca70b916e2fc5396f27c254639d618e2e4628c10ad29c618d53341fc4c8d119a27c538e31da354a30b71c619a2b44688129c294c517228c304ed1623ac910751321d623ce508f29c63867112384748668e53146195212a2a46396614a3b43b4c51625bc3f8cd2ec1ac668e110221c5c8629622ccdf)
(k 9 25 0x3ac162758bb1b25f85f94a2ea2943d8bb1160ae609da17e3648f0eb0673a4688e30fe2eccd0cd08b166334d915217e5d8eb1dc2ac5f8eb1823b4304bd076986528498a51564486097614a568449a21462944888b11a2ec30cc91d64384a8529d22ac3d8831a2479ca1b2122708c31722c4498ab17a162758558e1172324a903e93e2e46199a6a8748ed1c63444a8a917a1ac3b09e18c5e87f0ea22c4d84a97e30ce507f0e33948d1760e3364c91721ca508769d626438cb12dc2ec648ab1822b42545e9c238c7485082f4a126c648c31d67287483b875394598bb1c66682acd9182112568931aa2e4ed1a24b86c8609c614a30c498ab0da1865696f0e92343248f09b264364b7394598648bb146304bd1c212a758758569c22a47287597a1c25089f1a238ccd0cd15238c334eb17e6a94e1b21aa1b2568a1152344e50e916e4c84b9c23043649f0c12ec5c8ab0d12cc2ec748d91aa304518e3172668648d50ca29c5b89913e304708bb166364a5162578768e91c2364608e50d91c6384cd04a9d2548769621c63849f07197e3b46c8e12942dc2a4e91c21da688711622cc50956132394364ed1a22c4558a92b4334768eb1c26a8458eb1c2334518a71563046892e6381c64b88319c2948b1562a45c8af10e2842ac4b8af3944982e4e91c63547098e1d24d85b8578e13a4728e33345898a1162e41d4a91461a25882c4c527c334770b10a13143a897106116518aa1862a47903999221c6195e1222245488f39427c3b8b10ea5985e8508891a22bc751ca5586298e2ee2843c8af162093284c90e31da4f8648d91da3945193620c6685d9c2528688a11d617e768a51b22a4628cd12614a244314a31622ac6697a156728768ab126334548c720c24c548718f22bc729861b2344e1254df))
(br 99
(k 9 25 0x3a4931ca668b515e2fc528b108f0bf3a4488c114a2c4e705a87712e748499723b415a5a8c10ea2043f9ce0ad0552fcc11ca28ca50529ce3d8568c514a39c9f0871ce3a44f8b90ce579c60932fc2fced1c6264598bb34438c748d10d12c439c7493e14239ca337c2c438c8d1422947387392225cd90e30d139c728ed0b53a439c509461ce284b30c51c6344b90e73645482e4a31762cccd2dc2d45b85a9660ad22c408af3a4668599a216e4e8bb0af29c3a45d89f1a27287397e1422b46689f14629c5d8911a22fc5293236439ca90d137cc91c21d22dc598cd18a3646f8d10df1b2768b51c25582bc6b0ae1fc5d90a738ab1be15a2a46c9d212a5387394a2746689f0a53945a82b4e71ca334538ab1d276872922182324728b30c1294e30e52e4324d11c2618448324bf2ac3a48f13e1d22acc31c21dc2fc608b1192384a70a72bc2d45f8e11862bcd116e15e0f6668b1192598748c31b25682bce9314d50a11c6192498e716229c688708e71a22e42dc6194a2ea538719261be588ce1be1ce628e91a238c5f8e122c76819cbe90a22cd508d17e2445d8a71723a43b4951dc354628e71a22e4708e32bceb)
(br 97
(k 8 21 0x16a578bd09716a6c8bf1422cc758a93a4738b90758e51ce6c8b916a324394e10ed1a23845a99a5b8930bd1c65e9ce2ac7289f0e126c39cd911228439c748e529c5c83e9a217a3847199a2cc2f4748871022ac4e8eb1722dcb5304304364e91ce1ce2d4e31da1825c85b9a23248f0a509d1a217e5288b2ee2ac758709822a45c9ca1c2768a10e92d4738688e71da6685397a5182e4598c119a2bcd10e50e51ec3944f982284578b3384748a916a3245f95a0eb27c768e30479b27486c93619a1d4768e31e43ac768e31d21d23b48d21c3acd10cd1c6364748ed1a24a86c9922b45f8b935412a1eced19a20c38c8f0e3162558eb04197a7385092e0f6648e90bd0ab2742545a9c61d6478c92fc38cd50ed1c61222fcbd0ed1fc38c8313e2ec6a9720bb2e4648af13e2045595a17a16e5f8cd1262d4418b90ed1c64f8e92ccdf)
(br 95
(k 9 23 0x324708eb0eb38c568708c516e2b4730e51ce384518a91223ac7f0eb1c2578b30c52ec5a82c45c97a458eb1ca1d43d89b15e2a43f89138439c831d215623c528e91da5d82acb91da2ec708e928c3b4738c51d223c384429562d4b312613a24c6288f32408b2acb914a2d4519730a30b92ac5295e10e4982e4ab1261f4478951d2488bb38cdf0df04f9262c4468893945589d1663ac74824ce11ca2dc4e88338c528a110e2d4539821c20ab2545e8b31926f8a70ab07f3845c88517a2945789d1927286096a3a4569aa0a30be738791aa2ac4d8af166224478528e91da7587596a2e4648c516e12615e558c91d21d45b9be234314768b52ec2545089319220c5988111a314528b714e27c5a8ed2c4d108915a09138c4988d0d62a45e8ed1f450835491314152488c51da4f8489561c6538d117639c2dc768e717a758304e51be16e558931423445d8b51ce4d85b8c90c938c5a8d517639c428719d616e3acbd21cd9)
(br 93
(k 8 20 0x6f8a11d21be758759c61da1fc4f8ab1d27087095a1ca3ac7488521c284568ed1d23ac6f9360ed3147492618a2f47594e1923ac708e32bc5c84989939c39c709661363a45c8a115a1c2768e30e112e7388714e608c53847688309f29c3d8890e92cc2cca10b73ac16e5e85194e3b4629ce13a142748831c21426091e1c2558408b7166568b91c62d4cd0e115a3b45a8af1d62e4738e32c43b426c529422ac438b50bd384668c505b8ed19ceb0a50ed19c408c13a4739b21261c2558eb0a72e42e4769361565787091a2cc0fcb98ed156648568e921c37cb508715e2d4b11b211e1126f8e52dcd1)
(br 89
(k 8 22 0x36438cb70d9354628af3a4418a10e9142688870e923c284d90e62ac4b8d514e2f45b99a1b23045b9c2324548284c10cd2f46a8e318a0ad2a4428e91aa6486c8c13841f45b8d9274364a30a12e4354ab13219a2745494a7684f8e91823143148f0fe294548990c516a092608a913a1cc478cd0cd22c19a4a92e6a83345e8933546c8e3152384a70689aa1b27488913e284af0d91522145096e3b4eb0519d6354718e11522e45b85498a2745e8b515a1ece709f0a31d620cc50ab2b4748b50e31563a4548a1334df)
(k 9 23 0x91314ba9923845c8e90ce304668d50628d137c5c8b519a3046c8e927c3a47187b126234ed0648d137c6a8ed3ac28c759ce14638c2d4eb17a1c66a8c50e73a4394c90409ce244ed1b2384a70e10e11c62e4668a70d139c528719825182d4df3ac384d51d2438648e30e33646f8d50e327c458718df3842e4648e11ce7686a8a73ac39ce91a24b8354c915a162688e70df2d45e86f9ca1be76857172304748688d91aa37c708e7172314e30e71d22f4728e333437c28ce73ac9b05c8a119a3544d8a711e2d4c50e51b2284669a20c526cc904d97a2c4538a11921dce10e50d13346f8d5192738688a108f32426c668e70d1284d9083083394e10d92a4468608d528c4e9da0b539c5e89d0b531439cb9142384649d2192354284c513622c314738a13643146c8a128c769d609b0f6648a51c239c364bd1321ac294708b110e6088d1721b2728eb0d137ce32dc1425bcd114e5b84d8e32f45a86715a3a45889f364548c50e31b27284c98216e7085e89316a27c6c99a0873945b8b110a264398a918a6a87185e9aa3b44d8e907095a23c6a84996a2dc5c9a26f83a4bd1922d4718891be16a5b85e8e11d22dcd51910bd1aa4b8b714e28438ccd106628ed3acab0b714a2344b9c62ac3d88513a314538991626a8a919216226c4c89509b18a294519422a428cb91aa16e5586895a0d52d4528b70ea7186497a6f8394d13842e4688e115a224538bd1321ec4f8a9156608729d20892dc5c8c90f6354538933343543449b0d1384394c90729a2528648d11d2384a70438d51c26889f28c2e4e339c24c4a8ab1d21c6688739821723a47197a2dc1d22445898a3445b9aa1be3144489311618a5887393e21c7484d97a649d6364af))))))))))),
(br 106
(br 112
(k 7 18 0x488d31962742dcc30568c527432cd31be5993e2dc6f88d1862744c8f22141c66c8b7102214538df1ca5e86f95608517a728b318a34cbf0ad0d9394b904313a10a698b718a294b10e313a2f45fcb30df2c4738599722ac2147297e1626b8c53045f45c85994e14a588b72d474817a5388730c4b8cb0e52fc528c116a11e588b7334394d1)
(br 96
(k 7 22 0xc30ea1f44988709539c548ab13e2246d87197a33c26ced0b717a2bc728bf1be1ce768cf18619e7194e1da638678578ea33429c7d17e1da5597216a17a538cf176176578bf18e688364ed1ca37c638e315e1ca5c8cd0578df38cc30cd33c394bf1d639ca1254648770da2746f8d910e3b4348768eb20c324ab09f2e437cdb1a21c65d86f9a631c5f8b12cc172558b31761da6d8d311a2542aceb1c6628758db16e314678e717230cd7)
(br 111
(k 8 20 0xa71621322a4578972cc39c8119a3642c4bd07d19e718539223240e66d8e72fc2c424c4f96633c3b88717a364408e31ce4485f85f9a638c448cf19a2f4618ed0c336c2a4910b136427ceb25430c649ae1b631c598d919a16635c668db192618af0c31b65a8e72842cc6389f14a34c508d71921b2578cf314b311660c3d88d0b23943c8cd13e36441850922204394e30ab17e39c579a617e618348b11660f45489118a15e5587f18627cbb1925c8648991622e4488750fa2d45485f8a924c24cc7081274d1)
(br 66
(k 7 19 0xd319e2f4658bb0a131c34ccd19219a4a8d11ae126344658bb394394658bb1662f4679c60e917e698bb1c6628728629c62344f8c73643645d8509ca38c689b60af31c658a11ae33c6c88117e36cb50d339c32c5986d14a13a538cd0cd23c324c70d319a1e4528cb21c284528a725c39c628a71a232caf0892d46b9d61b232c718ab0d93244589d186344668e71b6314ed)
(k 9 27 0x314768b30c51665088308b32c6889909f2f4eb0b70b72ac768e319633c598d72a4588314538bd2ea2b46b9d61965c4ab0eb294688b11b66386b8b70a11525b4448691623a4bd14a3ace50e50b33a4394950589d232c8b16e166568728e926c32ce30ad1d2498498b3344394598a716e344628e608b3ac688931c62c4638f239c3a4558d1264af0e91e4cb29c5fcaf16e15e478488c227c2048d0b31d22a5950932942cc7489925c1d4833ac264549ce1ce3a4ab0e72c4394e319e36cbb0730b31a22a4eb08f1ca1d2578b713e2b4c70fa6487284b8af1ae748759961d25d84d9921ca5b8508cb1922cc7d0b32b42b4509322ac7687699e1a22f47491236cb507295e2244589713a2d4568bb166264bf07295e1ca5d8b5156344648cb1122cc6288d2e40752bc4c8a10791764e9d615a3b4578bb2a43b4b517226c4a8cf17a6185c8739d22b4588678b715a254588e51b630c63926116394bf1c62d416e5d8950bb1d4588c71c6578498af1c62fc5c8c91123f85c96615e1d2468770fa36c4c88931424c7388718a1ce558a51622d45f996698638991722c4538a10eb394284cf1121d63a45d8cb1125e85d8749a63245f8cb25439c698b11ae2e4448c92a46182fc8314e768658ed36c7199a10e2dc4e8b31522842dc2dcad1d224c418a13ac2ec5b8891964f8669221261f4b10b712e6284f8870cb394628bb2fc638698bf19636c2dc9316a314468c732434c508cf1962dc5984493e33427cb517a20c3d8658cf2345d9720a11662a4e917e2e46498639cd9)))))
(br 112
(br 102
(k 8 24 0x688c51ca1b64985289b17c3b468b421866d8b72944697d132368688ed1cab78628bb94ac98768e51ec1cc578a52243e8568e90893445f893142314648ed0b7394811d6112294758c516a1f495073097254a70728e62b4628750fa234b10e91962dcbd081364176408b10b736c1e4ed07732c5385d92e39436c5292a3648f0c31963143b4a312a36c36ca50ed3643c8569122f42ece91a64e81eccb1be2bc4d86d95a25c36cb70ad2045d8e917e5585f8e518a28c698c315a15a4a86295e12a30c7497a13a558df30471824cab16e38c2144d8d92b41b2568b729c2c46d87712a5084d8d92eccf)
(k 9 32 0x579d638c5a8ed06296e124890f625c5b8b9166568a5394394738af1b42bc6287914a4f8ab0e715e4c89b11e1763b4729261ca3ac768b31d2508314e51dc5885b8ed1ce2b47292a1ca2ec7597a17a2d4758ad2fc2f45b8c517e6d85e8b30db224468eb16a24c528991422744b8b9106204df0b915a2dc5788316a37cd70e51c62ec2ec7398a1fc4d88f07d12a1bc418ad17a598ab1da0fe23c5585d94a2241e4c50e71bc7685997a25cb70b71865a83b8e51023b44b8c18e924c628e70e72ac2eca50ab2b49f0890bb0ee628528ad38c478b90b92cc294970bd2d44d95e0c524c3e89510a39c568eb0c52bc2144988f2344d85896a2ac5c97e12a274729ae37cc105b9d617624cc113237c59842962284cf0b50df3044a8528df16a264eb0eb1d410a5f88f13237ce507515a234628b328c16a6f8ee0b937ca13242ec758950ea1be508508eb25c2947594617a3b4678e718a2b44b8bb244284758870e635c3f8971761dc790db166314af32c27c3d87284a9be518274df2bc2e4bb04a89d13e2e44c8831221d4df2241b4b50e5294478b30bb33c718578589be1d44e8b517638c7f34434425cad0588931d26f8ad0f638c688992943447710e2fc38c678bf10e1dcb70ad35c2cc1a26b97e37c6192a3242ccdb0b11765a8e534c29c5d8ab19e3947688511e2d4508b103b9ae32c2ccc50b92c46d8e31562ec649461ae3b4678891562e4c10c12f42e4488b513a3045d8c51623942e4718bb1225387689f2f46995a39c29c2346499e39c728d716a2c4699321963245c8a312a2844c8b137cd9))
(br 108
(br 102
(k 7 20 0x558cb14e2e4508558b72fc3a4b50eb2b4738ed0cf18e23c3d8cb2c4791021924a8c51322dc5a8b10e71cc5c87494231c448448871425687599e36c790cb1722c4628890ab2dc3b85f95a1263ac658c31da5387491e36c6761c29c508758bf11a5585398632c588e70813b447aea1d23b47388116e2f432cc31ae1963a48d0e71d62b4931b64e8e3)
(k 9 25 0x15a2ec5b8951622344c9d22f4688c50b124c3a4a30c509d3a4b709733cd71b66b88517a2543c84193216e5099912e2b446afa1c65585b8d319e2844f89917a234558be2a41622dc3b8e535cbe8ad1562a46d96a09335c688b713e36c548ab0f25f84b86294624c548991422546d9921ae24c6788d13e13e698b718a0e335c7490a1d2508628df17a5f8ab0a136c12e748c12d438c5f8c51562f45a95a3982b4b718a29c4c8ed1966041a2568c9126284468951da35c19c5688f315750b709f2b4678cb1ae344768f219e314718cb1ae28425cbf11e34435cb31da4582fc1ecd719e24c4f96e2b4658ed274eb1ce1ca2842fcb70a116e6b8598e32b42dc7b12a3042dcc50ed2ec5a8698973a435cbd0bd19e3b4eb1b612635c728ed1be1522cc5899e17e38cb71b66485b8ad1b6638e71f418228c538a93b4648b71121da748599ca1da5e8549a216e394d70c92ac166768e52b4324db0cb18e2acdf0971da35c698b318223cbf0b719e35c478b51da758e721c2cc0ab2f4b715a28454895182718cb18a17e16e718b31962ac629920e32fcdb1a23a43245988f1b62fc4689518a394d30e30e91c65b8bd18a6b8cf0ed1ae6384684e9ae2f4658cf15a3b4eb1ce4885f8154ed17e2749f16a31c27cc51661d2498d30ed1963accf1ae1ae6887496e1da728508bf1ca1d47487316e35c6888319e2ecb105397e33c628eb18e3a46b8e52f4739721be35c7388d1822843a4738cf2c42fc588cf1ae27c4086510a5987294e1ce4786f8e7254394cb0eb0a33944a85705729c224b70972c4394d70eb23c608e71a64e86b8e717e2acc90c11962c44288f1762841f4e91563ac548db2d43a4438b51ca204538db2f4c3))
(br 104
(k 9 25 0xe318e33c5c8e50d337c34ce90e319e1dc5c9860c33946f8e90db16e4a82249315e698728cd294162579366b8728cd26437c33cc51c618e4a8bb15a3345f433c518df13e14a348628fa334b7b161b45c8912f427c6396617a4c9d61c63a45e8951362bc678c31726585b8b90ee1f43a8cf18e2a44785399618e2bca50a91ca334b10d31722a4638d231423c3e84f8ea608698c114a6b8668eb08f1d6518b12f4e70e30932dc578579d61c637c9d0cd1f434c7198a23c3accf0e31be6b8408a71ae32c4c8cf162314e720c36c2c4e717a186748990729ce6783d88713e24c6188311e758c70c734c314638b715e224588d31b67186f8c116e2e4748c735c790458910fa2e4bd18a3945b8728cf294438528ee18a394d319611e16e728eb39c5bc394c117237cd708916e3045c8eb14e14e4e86b8cb2943acc317638ccd2343ac39c75873926608c5176234314d31be2544486f9b61a65b87598633428c668df1b624c5b97a1d25886d8df1ce6583a47f19a6b8194df0ea27c528b716230c698d72e4bf0c10d31be2fc488c113a448608892dc598db09d14e2a4cf0e71d25e8cd0a313e5c86983a9973a42ccd716e3346d94a1ca568548d31ae638608e717a2cc4d8a911631c569d65a8608b91ca39c6b85189b19a2e45389931c304668e522c35c7f1062ec2ecbf3b437c4985c9ca1b41cabc8992bc4f8b30af35c3ac7485994638c5b98a6b8b519e1342a8650ba39c33cc51ca1ec658b71d219e3a8d213e33ca50358c527c32c5d1524a8c308b1263a44d8b309b126658fa14a2d429cb90e52cc618b719e468428c51262dc6b89904c9d6578cb19e2ccad0eb2fc2bc2bc6288b3ac22cb50df28c658758e319e3c97a3b4c9)
(br 102
(k 9 26 0x758b735c6489514e2a4698539ca2a4893245e8b11d62ac5d8cf29c5a82f4c120c2dc8d10235c3ac3aca31a64d84e863946509ce1a615228cb708f2ec6185d94e1a64a86099212a4085b86d12e204638a524c2dc738d31823d8698bb284ed1c61da394698c117638cbf0b70e72ac23c768ab3ac3b4bb0ed2945f8609a638cc505197a3ac628e519e136548728e71da6085b98e2ec558e32e41ce31cc90d728c558c31a62ec528db1ca1b67584a8cf18634c418bb14a31c758db1d45f8e32b419230ccf1623945f8738b715a758d70bb314394d30ad1ae548c70b11422a4698c93b4719320c52a4568d309d2e4338eb1ae1ce34cab1c61c6528728eb14a508628bb1c6588558e51521fc4a8eb14a38c910529ca2a45e8eb1c66186389d1c66d99615a21c738c31520c931ca10d71422b4a50d31c66784b98a1a638cb90a917a33c6b8e317e1525c8c72ac26c518871522ac509b66f83049b05f9522e471863134478910b717617e38ca9156308498cf1ca38c34cbb1dc25c5f8bb156294750c11a6518608a917a38caf0678c609cda8e71c63e8368b92e25e4518990d6204528e32342fc5e83b99e5e45d9422d41225f8e30ab32c698b51462dc304af3142945e839cbd11a2dc9b1061ca6484c97e38c8906f11e2bc3945b8bb19e38c9b0b71fc2dc4086f0ea32ca90cb1c662825ccb1122e45793215e518d30bd1524182657d1f49d05b1521025b8508cb2bc5d8629562d4c70a31a614a3f85c90e23c3e89716e31c2dc913b4e9)
(br 100
(k 9 23 0x7695a738b91c615a598679462dc3b4b11961da32cc50e72943b49934c498db15e2245f8bd0b316e14635c38c971a6146164af08d254488b33144f8739b60e92bcbd0e71ae314a90e32fc769d616a1421a6739da0e62d4a71461d65e8e90e71c6618ab0c322439c568e316e4985e8ad27c2de508a511a2d44a88917a24ccf0ad2bc29c699661c62c4758892fc294698c336c3a45e8eb35cc10e30952dc508eb19e36c5589904a96e7487494e1d2598b90af14e26c698cf1b65a8258e31421b45a88919e2c45c83a9d629c6d8991562ccad0e31262e4758ad11615a6d8cf15629cbd0bd0772d4699ae638448af1422c41d46294a1d24b8ed0eb1962bcbd0bd29c1624585194e224618ed2e410a768db0d71b63d8c520436c5e96a1d236c529750bd24cc70891b63a4628b933c2bc678a30f2549be0af14e7385198a33c284678f617e4a86288d3a4588c70c538c7585e8af17e14e6387d152204718eb22c768678eb2d41d26f8bf1d638cb90851da2bc3b4b90fa2fc548cf2cc1d2398c119e2cc6388511e2642bca90e92f433cdf07338c5c8ed1d6498608ed0fa37c9f0e91962fc32c971c629c32ca50df2e427cc130ce5)
(br 98
(k 9 28 0x31c738af17221c4089f1222d438c6f8bb10e2845a8a31a63945789532c5187710a2bc5a8891162a4408871ca2344f8df304bf0e31ca4787294e2cc34c759560e3196528ab1ce19639c7d0a117632c910e32e4538488d310e2543c8a70f6234a30cb1c65985088f10221c718e70fa2e4933b43946f83b4cb34c39cb50df2cc38c7695629c990c10c739c7281fca518e3945f9a61ca32caf09f1ce5a8eb05598e2545a8609c63946986994a1a6518eb234e90d31425cc528b918e32c34cdf0459a62d4e90b939418e748d311e1e44b8e517e284af0c715e2d4508e31ca37ce70df2ccb10eb1da1da5286094e2d4738990b532c3aca91720d25887196667871828cb99c6758ed14a2bc7496e1ce3ac2ecdf0a128c28cb90a32c4748b70e52bc5f8759662ac37c748ab32cbd0a10458ee5f85291a1be294910439da2fc488b334c14a5095a1ca2ec6386f926264559ce0c711e274429ce3e9b614624c448b11a60af34c5286f1062fc5b8b12ac28c6094236c19e7591e2e42dc609021a66586993237c5e87598e16e13a5189917231c6987538cd7)
(br 96
(k 8 22 0x769462bc508e914e2344d87381f4749ce2f4c31d65e8c7146394758ed0fe5086191e2b425c8d0b726ce31721b4284a112622c39887102748ad11211a618538ed3ac2f4768e31e4294284ed2e4588ab33c3a47696a1ca598bf0af1da1da38cb71522242f4598ed3ac3945e8b730c14c4a8a52fc639b61ce1424784791a17614a519c611e38c8516a1c65c87393e1ce4487197e19e2145c8c717e39cad0e31b64a8294429da38c6389517e4d8558b71b65984d9861c63b4598ad2c4d30468e922c538e714a2f4598b10a31163ac598db2d433cb908311a33c478db172274569860b33ac5c8912dc1d25e88515a2dc418af1d64d8639a66b8df)
(br 94
(k 9 24 0x5c93a538a51661a422ce915636c26ce709f1465f9d62c47683ace913e2fc5b8b11da54812a659d6718890528a338c5c8db1da2c41366d8a91623ace731c6b8c30d70a136c75838ccb1b661831ca126c588b90a73a41d66d8c726436c748cb27435c448c71723ac2e8e71624589f0b923c35c758bf2cc36cb739428c14a5c9960ea4185f9c63a42fc930e335c32c2048718e39c6b8e922c2e4518870cb27449883093204569861ae2fc528eb172598438459d628c738a113a10a39c599861123a4d70b131cab0951ce224598749722945699e6f8274d707f1c63b4eb0e31723ac768ab1ae36cc70eb15239c5c8851262247297e15a08d394cb1466187285588b2fc4388509335c38c7507f254739be33c910569d60eb172639c62fc2fcdf0d71c65585386d11238c729d21d236cc32bc33c3b4438df0b330c3accf32c738728bf1661d26f89b0da39c890e90c3394599ae2dc6d86f8d71d6558738eb1b66396a14a2d437c718990f229c4e9ce33c394e90cf12a32c37cc704e9b6539d62bc31c6f9561d233c6d8a730cbb)
(k 9 24 0x12a6f98625c30cd310e31c7384b9ae0bf11a6f9360cf1622cc4c98e37c33c214499522c4d30cf1be618618699ce2446b8cb22437c2ccd319e38ca12b40a10e621c42962116578e3166264558911da0fa468a709d35cc707d1861d47387692a2144684b9321cc6781095619e3c86797619e4884591e15233ca134ce905099e1ec4988715623c749da2a4658c716e18e739a61d26f8d70df36c578768d338ca50e90659d24e86b8cf2243a4991460e4348749421d25287b11a7582da6199639c5f8eb1ae19635c718c716e1ae678638cf39c30cbb0cb15e2dc5992e3acad0af1ce2fc6b8ed2c4176508971d63b4548e31ae15a2cc4c84c946638bf0a71762fc748a91662bccb0e30468af1dac98e332c678eb1ce13e6d8bb30ca539430c15e22c5088f1ae6186b9be658a713e1d635c5099e31c5d8ab0cb0e51be618ab132768658c32c428c568a119635c5787d34c5b86b8518b718e3945d8af34c5884d8a515a3ac34c9112e2643945d8972a4519962fc3ac6993a738638618e50c73b42bcb10fe0fe4b87d0ed294548a732c18e478a513635ce70c72ec1624a89f1da1da528590fa1d4488e5176699d236cb504e87494a35c4388933c408678a531c33cb508937c19624cc709f1466f8cf3b412e749620773a46b9a6196568af07591a2c45187913e2bc428ad1ae5b822cdf1522844d89113e2bc5a8bb1a65f8274528ad17e658b71ae33c699861ae2746f86b95a31c27cc30df15e1d4bf0df15a5d8b88d329437c4f9663a437c36e6b9a632c419627186f8c31222846985d84f9d634c4288116a678b70c338c588ed39c30c30c569ae39c508af17626c2bc6b97e17e5b8b5394b9)))))))))),
(br 113
(br 111
(k 7 19 0x4c8ad1422dcbd1d25e8c318e1665088515e16e6989f2e4294748ad24c3b4748d31ca4087599e32c2f45b8b93442bc748e526c2844a8a31d22949705c95e3446189f1d61a2508a50bb32c32ca30bf1864b8728f22b4b10499865cc4e8b91a216633caf17e1a2588758fa1a24d8a52d42bc5c8a11661264f8509361863c89d16a6a85e8b714a2fcd9)
(br 105
(k 6 18 0x304538bb14a22c658c715e05790e4a9aa1ce344830d51e4588648b110623c2c4af1765b8c50c933c23c658b71da33c3c8c52fc14a5b93e08527c4c8751162ec598e718a2544b89b15e6b8e5)
(k 9 28 0x56936186508678d715a2e47685b97a338509260b713630c6727c21c990bd17e2b4a309b32c688a51c215a5385c8bd1c23443a4b50d11025b85090a1a2658708e915a234509525789708d0b915e568b314a2f44c8cb1a23848b18a6389d0e711e07d39ca311a38439cb515a1965e8708c933c5c8d50d526c354b31361a4b515a5cc5e88508d294344830b51dc2d4529c219e438b90a52847685a8a128c21c4a8b139c254d52bc24c2bcd514a2747689b1c23246d8a3196126678d125c284748930de2644e89b15e2b45a86499e14a688b10af30c5c8d516653825c7912215e518b317239c15e619621ce6496e0fa12a204e119629c4e8b70e133cbf18a6083b46785f96e30c588b33044b84b8bf16a2645889510a305750b70ed2b42b4990b721c314a116619e4a85194e30c5885e8b515a304bf0ed18a2dc9719c344678c314e2dc9f0bf19e3b4638c513e25c7d0ed17a33c538c90ad12a4985693e4584f85f99233c688c52742dc5689b116314419ae758708c31b65d43ac708bf15a3b4608db1863385e8ed18e2dc790c1254648c50610f26b83846d98235c6293a17a39c638b91662b4628e11ae458d50c10ad384768a117e36c6589d1ae27caf05698e5a9760ad354b788f0ad31c31c8d1163145e85e8951466b86b8c718a4f86b8c729c21c4b86311629c638b51ae314bf1ce1fcd90bf1d61422e4758d72a42dc408fe18e624648a516635c20c5d8a119216e5f86d9aeb68eb2342e45e88d0a12bc6b8811d6294598a926c28436caf17e2746a8d70d72e42dcc71923ac7d0bd1aa2943289f0f62ec648b90b925c588b31d62fc8b0b90d9196508eb0d9294990af07b2844388f1662dc6b8ad1265382fc6b97a1f45786590616e4e986314e5)))
(br 111
(br 103
(k 7 25 0x34c6d8cd1323646a89d0d52ac34c5c8c90be24c459c228c5a84f8d52ec2ec708d916a4a8c30f623c2e46c97a0e112a27cb939c3845e8bb1b628c439d63a42e45d87f16a324518b717a3a4d109d15e2ec558b71d622c748d11ce23c6387092a1ce324971ca3549b0d90c91b224cad11e3ac3d8e71aa0b62acd10d11723641d48b2bc324d31d25384d86b0d92b44c8c313e1b2668e511e1c26d8a32cc6285a8a512a22c628bd186364cb)
(br 117
(k 8 27 0x384658d51562f45f8b318a3b4538628ad20c314871ae18a498659921da2e4b70a11264f8e90ed36c2e45e9a2458e71722b4768d707e2cc268690ee23cbb0c71663846a9422042ec649961aa3845692625c2cc6d96a1965386a8b512a26439cb919238436c8116e1963a85a9261425685094a1ae32ca71540c72e4708e70ad36c7686a8ed1624f8709561da40827ca10be2dcb314e1266b8bf0c932dab10c2245989f1b624c538830c92b4768d51c22e48b1d216a688748d11961d47697a3157505998636c7689f0d5254538a516e17e30cad17a3a427c769721922e45e9a23149d)
(br 93
(k 7 17 0x1ec748748b518a508ad36c568951c23a44d9121ae324629321125886288b17e324708d731cb116a2dc5f8e717a384748c918a528708a114e1ec4f8db18a35cb30e916a3146b98610231c3948f2f62d46d8c31d21ec5994608b31cb787b0fe234368831ae1d24a9a217a3a4688e115a1626d85897e17a132689ae1865a9560a115e294c915634c748e716630c62972132558e52e46885399227c3e89311a31c618811ae13e4d8b316a314d5)
(k 9 25 0x6713236c588e91961965086b9861265e8c51c222c3844482f4e115a508e908b3246687494e1d24c845962314970e11a63245186395a30c748db0c91d2254568bd196364af0cb1d2588748c715a4d86b96e314810c718a20c4c8628db2244a8e713627cb50db0a73b42c4cb16a27c4c8d71ce3a4324e11a61c234cbd0971621ecc318a4e85f8c90c517e588c70c729c34c8111a11a314d91d217a3a4830ed1621ca2fc4197a1ec19ca116a314c30d916214e20cbd192709720709a65e8e71d21625f89d16a1623944f9921b2384c70cd19226c508e917e394db0588c9284708831b2658c5294871da1967389f0fe39439cb918a0c32c4bf0c53243246292620c30c6293218a2e4891ae13e3149b1d21862fc658a31123145e9b21da3244389f12629c729a61863145884f10e2142c4638d61623f8748c924c448e536c3a45e8cd0bf32c6485f9b62d46b8d910627ce123c2b4748749ce20c2c4db07098e4d87083c95a39c518d31d22e4cd16a17a3b47498617a2c4748c30be1ca29c518b72e43a49d18e1723d85c99a1da36ca52fc2f4588c314a14a6c8589a62d4cb0d31d2384d72ac2ac768d318636c498e11ce1122745c8b50d92bcbf0b10cd2ac578c911231ca10509b639c7093617213e708d31ce254a70c335c629aa1da1726187694239c6984f9c222430cad0892fc728d70e11b2658668d91965185e8d517228c638d92642842e4e10b934c354cd11a1ce618709461ce2ac891362fc5688116e2947296216210a668e1106142568af0cd294db18a5985e8a10872c4394b70a31065a84598e19a4f86394e0a33247085e96e2344f8d92e42c45c85797a34c648a71d22d49d0751c22bc5b88708112a668a31d220c6b83f8c72d43349917215e4f9563142dc4e9b614e1725589316a36c6288d354d1))))
(br 109
(k 9 23 0x1d2156156459da35c2a4bf19623c17e748c51a2274769260c13b4b30852dc73876891152204588e730c3b49b0bf1da1ae478e70d11dc2fc8714a17e588609861da35c5289b2cc30435c9d1da26c668811d25b84299e17a3346b8e716e3b48b3ac334748c112a32c568c90cd2f4628d50bd2fc6787f1ce6c8498499d61da508b31622dc304d519614a3a4d918639c688c525c334768c51961726b8ab0bd2dc3b4c314218a3b4678d73043b4790e9274738d528c6094232c688c91722cc4a8d717a2fc3785e9d22c4568cf1ce364af0ed16e3443f85b97a27c5885b8cd11a2f4ba91e14a5f8304ed10a15a748b908d344588bf1dc598759ae1a23a4870d13246a8e718a5d85489313e1f44d8ad0e71361f43a47396e35c2b46f0bd32c670ad30c39caf1aa25c2dc2f4e71d2458c531c354628bb0c93042849717a18231426cd52cc31c759621b239c508c517a334ab15e1ce3345e96e698668bd1823ac284b909b0bb284619021721426587b17a3a81e46f2c42dcb68b92742e46195a1422ac5c8b10558fa4d8cf24430c30c568cf234388b122413e5694a17a30c528ad15e2c4b30790ad5b4468d719614a234630b71c43f91e19619a598bd0e72e45089b09b2ac7585c98227c528b11ae548609891aa26c478b125432c6a8eb0d5284478b713614230cb91121ce3ac468ab2a48b18a7286c89706d0ad25c52868ca528c6486590215a5586499e18a4399a12e30c3e8b315626c4f8933943946691234ce1)
(br 107
(k 9 29 0xce6382e49f304648d1079132304d917e1323a46c96e0eb27c688ed1f4738d112a2c4a719a14e5c88917a2fc3042c4e925c27c2e49714e224990b131c629a613e08a538759722540d127ce92d434cc70e92f4768c520c3ac3d8429d21a4b98c51322f4ad08d18e5ac5b83d9a61ac688d92bc1d2608cf16a3542545e9ce11e6988117e324628c70cf18a31c2dcd93ac31c5a8d13b4669161aa17223cbd8c734c39c9113a324678568b114e314678ed3ac2dc6288d17e6c86c8e71da2fc5e8c7334930af0b53ac3acb11da2f4688c719a1da2c4639a61621161e4b718231cd918a4d839cc10670e7304d906796e5f87595a1d6498748eb2c4668d50ed31c629461d23b4628d10c51da698768d125c3ac698c527c3ac991731d63144189d29c3a4bd0569a6588cd0d31d23ac588c539cab0b70e719b2743e88915631ceb19e16e768ad2cc39c7681024e9265d4448b11327588515e2f4688bb86992a23c4d8cf15a344629822e4bb0d315625c4e88d0bd15a29c4e89916239cc11462cc3a4c70e912e29c498e736418e3b48517a24c5d922314c30b11b239c3accf1aa24c668c50ed162568c30ed2f434c748589d6364668b718a30c9904b8e734c749561b23a4c90cf1ce3145e9826585d8d31ce12e2e4d90bf1a62ec7714e24c6586c86298226cc994619e36420c9f1da3445f95e1762b4698a715e3648b156708688eb1b23041c24c9721d64685797e1a2598344759262b4409621663845890e0ad3846a8b11325186a8c115a4f8688e129c2645c88d0cb2b43a8bf30c15a3345f92633c6193a1761862ecad1262e44d89d17e5e8708b91d630c538cb2ace5)
(br 105
(k 9 30 0x364599d21fc5c86f0b91d44985692a17c528b52fa2de32c49ada638770588d531c528871a22d57f0e91b232c2b4b31263448f0e11f43a47591a2ec31c2e4951561aa5d88508d2de599ce0e730c688b31c232cbd0871921d221c6495616a418bd12a30c31c6188f1021043e88d192264ad0bd24c2b44a8c916a5d85685692a21c738ab2cced0c30e91766a8b1192384758608c939c10e508b518e24c5d8c33b432c6a8b52cc174d129c17a2acb50ed1b213c5589912a23c758931622ec5e98230c598d118e17a2b4e10a132411e324538eb304e727c3b44a8bb1922846c83a4c71b2354b113e176364ad0bb1b22c4429c22e4688bd2bc0479d26894a11e7387493216a11e529961ce648529722cc39cd509f0e91d6528528fe354a715a0d63ac850fa1ce2ecbd05a9d25896e11618e7489f1663647585a9da0b13a47694a1aa3b4950ed1dc3048d0d92f45c97e093294428b71562bc738d911a1564d8d50ed2d4364738d517e1f45a8ab2e427cb30bb1d2448578970ed2945f8791720b6618b52d615e5d844966136638ab16e5685688516a3645b8d51d23ac830c116e5e8578bb1721bc558c116e6499e0e91862fc3d9aa2ac528bb9a2224344b909f192384810e913e4985c97a14e2943b8bd13e6783d88f3b4588b3334628e5)
(br 103
(k 9 25 0x394176729ce13213a658a71460de29c66ccb1ce2e46397a3b4498bd3a46889b1062ec768a329419c3a8fa1ce20c7692a7586595a1ce2e4b30b913a30caf0e51e424c748d10e92142e4af0c739c5e8344bd11e224738ed3ac3ac739b20d91d65c8d10b92dc578ea0af3a47295a4681d27597a24c22cc7196364768569822bc2bc568d9394294759461d2738d125c344254c116e1066584f8ea16e5d8738f6186568769aa2cc5796a06713228ccb10629c758d91a21ca738729aa1da5d8769721da394b315a5586c85b91616a394768e712621c528bd32c6a8549661524d8548ad1967486c8f21d65d8b90a50893944a8b511a354568d9304bf02bcbd12a1d45187397631c5593630c6c8d514e1b25f84b8ab1b25684087d18e1365e8d517e29c5586d2e43aca50d517e3643a4e52a45999a1ca18e4d8728a21ca3b48106b15a6c8408b711e1bc4b17e1d23b4c10af1da5d8728e932c26c39ca71da1b2468b510e11a5d8738e51d45b8f61b2394ab0578a30da24ccb1da26c668c7176548728a31d22d4639a2648c50558a7334478a51361e44b88b13e3ac3f8528c915a608568659d61e44f93a19213e608bf0cb2144587910e192528d509f17e558568bf2e4a91a2116224528bf136274b30cd15224c5588b0f227c65852982364af08514a32c1dcad09f5d43348708519c2148f1861d4738b32ece1)
(br 101
(k 9 25 0x1323ac3b4759421da364608cd5b41ec7597a1da5286a85097e708394871362d4579921ca1d66a8cd1c23e81aa758e50e13b48719a1ca408709321ca384a50eb3243acbd0d91da394668f60a13b4c12b43945388f0af3b4709a20b514e26c5188d0fa23ceb0d5284578cd1a2588588728cd13a578cd8971522ec4896a29c2bced17e1d611e25ccd2f42fc6687297a2d45894a17e2ece1192748748749ca1ca608439d62c4688648eb0eb21c709aa1a23a47591e0e93346a8891a23acc70bb1ca76926126384518a110e3046c8668a50fe728a71662b46885f8e115a648638cd1922a4d51621a25e8728529b225c344c10c11f43949d17a768b52ac1bc6687292a2b44686c8eb1dc4c99a29c394d11d23ac6c87716224c7f14221c768748ed1d63846c97e14e2fc748eb1c23b49105999a4786689d25c3b4b50eb1b22a4d50a913a3345989111e28c76883162254438ab16a3447097a15a2f45a8e1304c30910cd0f27286c95e1da5f8728d116a29c394bd15e1ca4e87297e7487488d1ca2745a8bb0ab3545e9523623b48f0549ca598568d919a2d44e88f30c2f45d8a912231c7487496a2fc598a5186508639622646484e8d519a26c338549162ec468b30b531c768993acb70b70324e508f3045a8da18e2e8c35bc3d85f2fa0a9304728fe0ab2a45d8c716a5f8648c116a2a48b0bb18e768d187f0ea21cb10be8a930418ceb16a1ac394d11da3e84787298e2d45d8459d6468234e516a224538bb12a1ca3e84f1861bc769660fe6a87586a952264768971ca3442ecb51d21ca254b30e530c25c790d10c33945394a3849d0318c11d47089b1a21ca638ed09b2d46a9460e52a41e4a71d63544c88f0992dc2a4c313a1a25886394613a5d99a738c5)
(br 99
(k 9 23 0xeb1da1d25b4d50e91ec5d8568cd30c3b4d12e61da3a4668bb2d62fc770ed24c186748eb1764787593e1a2334324e911e738234669d21927585d9da06f3245c8ed17630c930e91ce3d8a50e91d44f8739a21d23ac6489b17e2ec4f8b11a26a8334e91622dc3a4c915630c688eb0eb15a3b45f8b30ed26c3a47688d1524787b0932ec2acd13543b45f8c919a1322ac538a91622fce91dc2942248d1da2ec294930b71f45f89539c675d40b739d752f4649421dc4a87d2e63443445b8872ec4d8bd1ce1922e4738bd15a17a529461ce3d85c8cd1d639c4685397e3b45e9261d63a4648ed2ac39c748d130c1ce5b966728394e90a13ac6887b0e921427c74926334214ed0ed2fc5e8648cd1262c4234e939c8b0b31622dc218bd192364768e90e939c5f8d125c39c344c90d13b428cb31521da6a8d90b11021da30c951b2112548630891ec3348b14e27ce90e91aa5f8518ab1aa0fa688a513630c598d92843647295a1323b4568b71b25c95e0d12dc29c579d22cc568c30eb0af3a44d8d11666a86a9da2e45f8bd2d4628e1)
(br 97
(k 8 22 0x5c87f3944689d15e23c3843847288914220c4c87f3a4bd0d92d47683aca31da6683944e8eb3045a8cd2cc2045e85f14a3044f8b315222c5c8eb16a3b44995a0a511e6c8e71ca2d4b718a1ca19a7688f0d92f43ac991621da578759661ca4e8c50cd384d106c9ca0d92dc7099a2545a8ad0e72e4628b12fc7699a548b50ea224458971662045b89f284688771263a43343b49f1d22b43b45692613e29c7690615a2d4773ac608b90e11722fcd9176314d5)
(br 95
(k 8 20 0x19a1825587095a20c4f8a504f9c21c2234c117221c5699215a759da25c5487694a2b44789f1062747286f14e74860860926738648ed2dc384b118a0b93b4538e711e26c668e108b13a4b8b30e1166394c10729822145d88f1ce3e8728af0fe2cc6f0589c2324738e92446287296e6a86296a14219a728eb0cd3844a8ad1621ac5a8e72f41da6a82cced2dc438ab0cd3ac3246a95a1ca5889f16a23c28c5987d1125b4438ab10a2b44f88f2f426cc118a39cd9)
(k 9 23 0x7b334e914a2d42e4749823943a4890cd24c3e8951b208f3346a8d91a23949b0bd1722d43a48d1b2518508c91022f47085c8e121c3349b0fa19210e6095a19a1925793e1b24c8569061aa46856912294629661d2344648d90b3394629567681d25e85e9662d4d115a364528b109f384648c506686093e429730be2345687f1b216a2c43d94222c4d9aa1a23148f0a719a498ed0ed1aa3346288f1a24b8668c513e35476946758648e919a3942bc3a4c11d6294728729c2314ab0d52444e8608d5192334a304f9823b4304d50eb2ac304bd1ca31412a27c459822e4c91c2172314a50bd3a4a70a31d23549b0e12d4314518519ca599ce14209b3646887284d9b2508728728a5364ab3b45a8769d61b22ac468a12f41826a8768a91326689f0a724c4e8b51a26483f9b2344e50d61a24089919a29c4388511a274528bd1925c8648669a22bc29ce50d12f44e8689662d4529ce1363444188913a1fc508870cd17a39c578871061d48f0bd3b45a85594a1363947689914a19a448e70a51723b8739422d4d90d129c3b4c93a462822cd51662945e8af16a2043f86b14e20c558cd1ca2e46295a172334738c5192354609625b8274d511e2cc458a10de2bc528ed1d219209d324ed17213a6a84e9020711362dce92bc5999a1d628cb10a73942e44a88f136284598e91da6081f4e5172182578cd0ed3ac1723ace5354d10e91d6568738e915e3945997a3142245587695a2cc5c89f0e53445385c9ce314e10d51da224599ab2ea3ac708d10569c239c68982314648fe2d4bb))))))))))),
(br 116
(br 114
(k 8 21 0x156488ab29c5b8c709b5b414e368eb13630c6f0ab1d6bf8810b119230ccf0c317410a628b11aa5f85f88d16634444899334264669723642e4758e317630c6c8b72f429c468972d426c558bf16e2444c8eb1921925c8559b2166688b52740e2628811c631c6a89d16a142688428a12642fccf27c324498951062045b8c50b532c3aca71a23648f02d91a2dc5085b95208a4f83393214622c9b18f29c0bc970e316e32cb504b99633c608c714630c628d91c426c6197619e6885d8b71323445a8eb2742ac5d8c313a33cc91f433c5e8cb1662fc4e87595217e2a4e30e327c2145f0cb2d432c990973645c8619561762fca109933433c5389f1e4a5)
(br 108
(k 7 19 0x18d16e5f4b688712e13a528599aa39c3543798e18e354830d50de22c4184688313cb789a12a16e528e70d721439d6f0d52d43c8ba0de13a5b8930c31266b88d18e39c6d09b172136468d31422dc294970cb2d44c9da1da2cc638e72b42e4558c311a1bc2ecd52f4166638ab1ce6683798a16a3ac618a31aa16e6985a91a36c36cad156314668cb1621362d44b8b71aa30cb318e16a30c589ae39c8f)
(k 9 29 0x8d1623b44987b33c548ad18625c4f8990b914e738d71a232c2c4678d71ce5b85b8ed254294c50931ce23c4b9aa6989d19219e34c34cd70cb3b4234e71160950da2a448996116738d31ae2ac9d0931426a8274b71166486b8c929c234354a913235c678a71da42839c811621ec6d88b1722ac538c92b47098e18e2a42a4950d71624685291e27c294930b135430cd108f324142698932b42046589515236c698ab0db1ae5f8d1192294568d527435465916126629d61a61264f86998a1964486985398e384489da0e129c4995a1a629c6394208a1b4b10d31423b4708cb1ae2c4a90d314a3acd11b611e2b4b31c61851a6508d11964e96a0b70973b4679a62fc3b8a31ce31c7083b89115a254548b9102274739aa1c2598498c7142648738b538c38c648e11262945a96f0da27c568c319e3447690a5d8294548539b627c5f84593619e6883b8bf2742a4d518a758b71922d4768c32f421430c638a3156344e716a14e628589ae18e38c498871862ac688c52345d8738e105b10e6288d1ae5f86b8449ce17e30c498b32142b49511a314314b51b434c142539ae14a7385f98a3841b44096214a5d93e1523846988d17e3446b8b52741d630ca70ee2c4468e11b65e86988d19236c598a118e21c518bd3b4c105d93218e55895085274598c91aa126768b5063926378558bb146738498851ce38c870ed10e18a7387716a4d8378689ce2d4bd09d1da3ac628e316634c2fcbb2ea5b44a8a30de3245a94a16a1965989b1463ac5f8bb09b2ac738d31c6478428931ce31cad0e717a3b4498e30bf32c6384995a1925986596a344970c11a23b438c5faea1f42349d0852642ace705f175234759961da3c83c8b91da4d83396a102304d30b531c9f0851a62ec638e311e2343e8569ce2a45a8bd2241bc5f87909b34c3e8a509b26424ca933ccd)))
(br 114
(br 108
(k 7 18 0x2445f8e10931f46b8659361ae5c8d11021c2304c30b91863b4a517a17e30c5e98a1866d86d8e31623b4598c91aa32c4c8558b9314688fe1562fc6199e1562444d8bd18a4783e8b31422ac284768d11664d8b509b30c4c82acbf3142e4bd11e5b8e7)
(k 9 26 0x5a85a8c12243842bc709121fc4097a29435c6095227435c758ed0c13849516217a294708eb36c6b8db1c629cc10a71944a86b0d222c4d836ca937c384a30e317e36c811d60bd37c9d30c32c6b86a8c30ca24c5d8b538c30c950af36c2bcb10a518236cc71d655824c6a9c22c46d8df18e2bc274598eb16a36c4c9961962d4578c71b65e96e07b17e6589711e3ac7086396226432c538429c237cc10c10b332c638bd24432c708a318e4e89b0df136384588658c1254448a7186529ce0b535c5e8a514638c6f8db0af16e3b4548db15616a3c84d8bf2f46b84194a2642bca332c37c6b8db27c7586f97617e27c3d8ab16e3b45d8df3041466d8c139c38c6a8ab2da254738e11621c25b98e5084f8d711e1aa5f86a9da384588db18e30c5286b0d52f44e8768e11aa518b309f06f24c488810e12146388f1da6086a8d70d636c1fcc30a127c4e9321b626c608e117a1c4478b313a2fc6196e1462dc608bf11e739720a90b31fc709b61b63547193e1661acc30db0e31f4619562c438c619321561266097214e3044c8951362e4579ce6682646d8e125c36c709821963848906d902618608c311e518a90891ce2543c8a319a26c6195616e23c3885b8e11b63b4a31122d42acc10c32ecb90bd1322d4618b938c7598a1522946b8d50992842a4b510630c388b58ab1aa284930991e44488518e2ec758db09b1ae3ac738a52c46699e13211a39c3f8b52dc7085a99619e5484d94a22426c738cb29c384668e722c2646b8e71da384528cd27c7585b8b91d62d46b8e124c1327385396e2c4709660d7304c33443b45384583b926658eb0a12bc58870946254408c711e08f28c658af39c32c23c9317631c4a8cd1da598509c60e33046f98611e2bc75881314146478af1aa5c8628a913a334758b31da22c618658ed2bc639560ab18a2bccb14631c588cd33cc9))
(br 112
(br 94
(k 7 18 0x1d634c6c89517236c5f8d11da324738a716e1122cc648bb14e3446c9be3343445c8e712a4e8618df16e39c768e330434c758df1da21cb58710d12742247690612a25c7692236c29ccd1721522e4bf16e314cb0c319634c6f8e70d32c434cad0d32dc5f86199a2e4d5)
(k 9 25 0x678b718638c5c8fa35c146758912bc4985d96628c589821d65089b13232c6d8d91a2628578bf1b633c4c876942364548d11ae37c970cb18a38c448a11723b4a70670c50db37caf0cf364588588d91122cc5c8d122c2845f8c928c32ca70b719e698bb98218237cd705b9a62fc7586c98a08737c6c99e071364bb0ed3046892e5687582b4df33c4084098a32c2b48b1720912bcc10df1826b8678589be6c86485b9827685d8d334435c6789938c850678c91822fcad1a217e192679be0973046f96613e7584397215a718698c11be6b83b8609da32c5987d1ae38c6786097e3246d8194c127c438d13148d0eb1a62fc6c8758659161e44089f1866786c8a135c32c758cf37c304b30649b233c449da4a80872b4af33c33c34ca7116648a31c61a65886c96615a5d8429862e4364568c913229c5d9da30430c678931922845c8db35c9d07716e0ae4485b8d319235c768d926c2dc6f89b2cc1dc6d8892bc35c698f60f61dcc10c10f6214448b30972dc6f8d319e1123643b8db2bc37cd70af1a65395a18a718568b71822746f8951ae36c6c9621be0a72dcd31da2ec32c5098a1be678db27c6894a15e1c6698850db29c768bf1ae1da6486c8eb25c488a507b12627c698b10b330c5287d1da324c10852ec35c698c11722fc758e32642044b8eb1522c45d8db2dc6886b8bb1a26f96a1b224c214cf08521c2fcdf19618236c4489d19e30c4a8d113637c3c92e1b25885d85298a3646784395212e6d8931da1324d95e0852b4578c31622d45d85298a3b47194e668528a916e28c578bb0bb18a38c4084091630c5b82bcc693e4985d8e328c38c910c51c62b4b1304508c91a27381b24b95a37c698cf19a30c35cc1136314364b909f18213e4996e2fc68830cd90b734c7389f17e17e6f9661a62fc5a87393e2dc668b92c4d5))
(br 108
(k 9 26 0xc719238c6a8cf1763145b8a90568c910e24ceb2143acc30eb17e6d823ceb10e33c5b8c51cc518668eb32c2ec658cf0e631cd70bf15610e718e33145b8d53ac38c6a87d1dc38c7591e1c6598718eb32c3acb10b718a6b8568d51862dc5f8eb17a1c64a8d726c2cc2b4eb1b62c4688c315632ca50c707321c4c8d719e2242ac6391e15a5f85591a24ccd05f96e1ec6a8b30d538c6590a1922ec5484999a1be4c8668e3132428509061aa1626f8eb23438c7597a1d6528528cd17633cd704295a2a45d8c31ae334890bb152214c5155750618ab3145d8871362fc658cf1a235c5983e89b0c53242948112a35c35cb309730c28c7b0d723c2b48d0c32ac6a8cf37c6691606b916628c31563442acdb33210c508cf2440e65b8508a519214a629be16e2c4d50b32542acbd8eb1865e85b8bd0fe21c718df1362fc314b32b42dc284c517a19a5685690e1664a85b9262386f8db1d63342dc568cd2fc618d7224638638b69624686b8c517e294638c32ec12a558c716e2cccb0eb33c7916a06d96e5f89512e1d632ccf1921d66a84589535c688b314a2f45186a8cb0d526c648ad0d21f45285f9ae33cdf0d71aa718518d71d66186b8bc9862f4688cb0f628c558cf16636c7196a4e831ce307d2fc6b8df3041aa718c51ae30c5b8bd1162b4678db34c0eb35cb71aa2fc438c71023045997216e34c21c2ccbf116568890c10cf1964e8b317631c5e8d311e3e86993217e224509522542dcbe9461a648833c65b36185245771123445d89311e2fcab0cb1422ac448a92d425c2548905d9562b8691a25286483c97634c6588d0b72fc4a8d10831925585596a17e458a326c2d4234c712228c558951422cc5e8a52e43445c99a768e7)
(br 106
(k 9 26 0x1ce3ac5b8cd15a33c608c50eb0a13b4344df20c3b42ec5e89b1162d4768850c7344eb1b61763acc124c3b4738af17626c658d116a598768d10ed1a24e87598a5b437c759021d65d87b1362f4679861ce344418469d6182618759363b43447689b1662d46f9421d6498cf18e1d63b4468e719e344cb0df18e2c4db1e41ae1a45598232c6d8df0bd06913ab48658f2758509da488628d118e18e5887b1062cc558c319a10a31cdb08313e36c6b87696631c618bf304136639961ce13e758ad19e2d4669164485885f9a20c7344eb0832cc678599da1762c46889d15a5e459859ada3b4499ce1ce5b44a8ed31430c6b9b64c8758b718e184578c319e264598d11ae1861224d8d71a26f85d8cb2da2cc4c86915e33c6b95a13e26ced0930952ec688ad16632ce70e71da668758d71da37c5e96a548758d11be3b42bc768a91b6628c112a2cc2bc2a4df2843ace70ab15e39c5d99a32cc91624a87b0fe2044587d10623c4d8cf18e36c5d87395a3042b47596e1ce598598e71361ec891261663ac638b72a42dc7399618624c638b11b6244629322d4d30e70d70bb39cc113615e2f4548c11322cc628db1862d44587d34c589721421be548ab1121f44b89313236c488b31721fc5a82a4871262cc648c53042bc628cf0fa2e44c9a618612a5789d16a2ac4c8b92ec2bc4b89118a2f44e8ab17617c658b91b624c4093e2b4e3)
(br 104
(k 8 19 0xbf304568b719234c6b8db0852ec5b8a73246b8d30fa254274699422fc4784c9566f82cc608c51a6324a116a15a4987704e98e3046f90a718224698e311e2d434c851322ac5f9be35c549620eb1c613e6f89b1ae428bb17e31c4a99a18238c2d4718c919a34cdf0eb2fc0bcb72f438c2241125a9562f420cbf15219a3e8a11926f8d332c33454865956196478659322145088b06d0fe244b709f1d6112558bc9162de4982e4bf23c3e8bd17913224c698852442f45f93a17e3aca13042a4b139c31c55832ce730432cbf1922345e8a10bb334ed)
(br 102
(k 8 22 0x29cc939c618db1c613e38c6d8953ac39c618db1c65886b9a65688d0eb172314588bf166274638db1c617239c638bf17630c4b83d9a638ced0e71c633c5f9525182f4ed1ce2a4718cf17e4885885897a1525f8ad192162112598c317a2ac488c91c6429be0e72b46989d14e294618bf18a35c718569d631c2445d8d31c6769322f4c31462ec6d8769a63ac498ad1c61da38cb30ed20438c990e32343b4538539ce294618ad27c1b6768e32e42f4538b91d638c5992a0e3166768b112a34c6d98a1d66b8bf1be6083f8e302f93e588738e325c38cb90e32b457839cc51c6498588d71c64d86397a1822ac5e8e329c1e4b50bd1c6758738c518e38c759321ce2e4638db1a64e8bf0bd18e274628e325436cb30c5294cb)
(br 100
(k 8 24 0x36c284cf126638d306998e2bcc119635c5b89905695219e32c9d19e294a707d23c438c336c5b8891761965e8c70db20c34c6d89720432c8b1ae6f86b92a1c635cb90b118e21c6f85286d9ae2c45e95e1964a8b71767582dceb0d338c678991b60bd28c5489717630c2f4ad0cb1024d8990d3284df0591023ac6b95e29cc50b70cf15a38c398b710a2646d9a611634c26cb71622a4c70638db16e568b918a578718d31862dc2c4448fa116638a90c70fa498af132609ce15e0972b426ccf0a129c23caf12a6984d91627437cc30df19e5d8ab1262e4ed0930d328c31cb717a1a6768769823143e8bb1962ac6b8c314a2d4b3)
(br 98
(k 8 18 0x971661ce4c8619b612e528618db284166549121862cc5a9621662c439cdb19e2847937c4682b45b9ae3b42546796212637ca50b729c37c768b11ae418c28ab0fa244468e712626cbd0d72a4eb0b72e428c658768cb0a5224548b1186328568ae1da6782cced26417a36c61aee0995dca512a33cdf1ae1621621e4bd18629c429d62e4d30a90a936c558cf2fca510a2fc5788913e1da6588f1022ac5884b8a91727389316e254758df3040a534ca309530439cb10ed2d43acad0ed2ec3b43accf11a2d44d89918239c791ae0cb1466993e30c2d45189716227c618bd2fce3)
(k 9 29 0x39c658b712a30cd31762fc6385c94a35c1ce32c4f8d716e2acb918636c5095a2c46f86f88f17e1be718830df1ce26438c8911a6584794a176518738e318634c4d8cb146568274cf0a332c33c8b13e116638418891326b8db2d412a2747399636c558b715a244698a12a432c4e86599e1966b87116a21430c6d8e31ae568a70d710a5286594619e13e0d618c399b66b89b0e719e6584f98631cb70569b638cab2e4eb09b1be32c33c9910e36c1be659421be4f86f8498e70fa23c638a50611ecd30a538c6d85a87198e658970df21c21434ca517e36c738d716e21c21cdf2842a44c9161be1666988b19628c638a716a18e30c6b9524d95a1a632c950639962b4518a9156284b93b42b42443b4ad067893244a30e72a43b8599b62bc589a62ec1f4490b2274cb1225cc27c539261e45d8ab17e19e5487715e1526386914a15a698388a739c28c539b63b4eb06195a32c8505599617e3ac870539d67383795a2ec2c4b30e7152618639da146224658c3106234d30bf1d65786999e6f839ca309532c768b315e5c8658ed0ad1566f8b50df16a2fc7399e0ce2bc9b1721d631c5c8e71fc37c5593a12a2745789f1366182bceb1f431cbb38c0e2508b91b6214408af15237c498a70f21be678bf1962d4b72f40a51b62b4c70db30c4a84a97a718719a62dc6b85f8af0b92dc284bd1c634c16e6d89914a2c4d7156758638bf2441d66b91210e29c6989d0532c417e538b10e22dc558af27c34c9118619629cd70d71524584a97a1a617e718cb1622445588b16e639ce17a38c27ca50da12a6b87193a28c5c8bf11a2cc568932ec14a738569c62d4578991222ac5c8568e71225084b8ab1a6294db06d99639c9f0e718e2d46d9120a51a66d8c721439ca716e1ce5d9da37cc1)))))))))),
(br 117
(br 109
(k 7 23 0x11e11a518992dc458bb35c638df1ce2fc33ca712618228c498e9106528ed0df3444b85f9021d22dc9b0e73642fc5c893156648638af11e2ec408891561927389f17e2dc7695a2cc2b4598c91b228c498a13342bc5c8ed0d129c598ab142132738769020b339c910c123414e4994a1a2234ad0e92fc29cbb09931cbd)
(br 105
(k 6 14 0xc51ce3542546d11e1ae42897314314d71ce3246891a1924f98a3243d885132354638d12f47085e85b93e35c6288f24c2345c8c51ce67833c4f9ce35c6290e1ae5f8ed)
(br 95
(k 7 24 0x32ccd0a9196608e91ae38c648bb1a22cc29c678e3192488af18e16e6f8c30d139c3a4688af182528488d7364264cf10260cd90b73244f8bb0cf29c5286b1422bc2ac649c63a45984c9ae3443a4df0cb39c9d0d70e73644f8971be31c3d8a314a2ec618e12b42842389f1c6152678d11921924086892a3846387495a5e8538e30e33645e8c71a25a8ed)
(br 116
(k 7 19 0xd91ae3544b8a315616e498c308f34423c5b98a1a25d84999e192364af0579aa35c4b92a15e0f26a85792e2845d97a0a52f40c4c51b22e42f4bb16e538668d119e25c33cc31ae0ea5b93e19e18a538d91ae548274468991922245496e35ccb0b914233c4a8a90d72b4c7)
(br 107
(k 6 19 0x204c51c63645c87192a20c5a88912e324738990e72347685b84e9ce324578e316a5985c8d510e26c39cb51b238c568ed27c3b4c706f0f62ec314e313e2147681c92618a4d86a98e558608d917227ccf)
(br 86
(k 7 18 0x6c8933144f96e3045e8c90af19a324d117239c2f4689be1a25486a8d117a284548891be112364af19a2e4bb09517234441889152638638b91ce384990bb0d131c628e11822e46f8e713e2a4c31da19a1ec4689912e2a4498334b727c25cc918e39c708708d52ec518c11863b4cb)
(k 9 28 0x468df1aa2f4268c71e41e46a8cf18e3b47191e1fc3d87506f8d527c3f8530f61d4364688a117a2ec1766f8b716626c5584d14a2e8c70a633b0e0f20f227c528b511a1bcdf1da1ec830284d51e43d85a8cf17a4f83c8bd1a231c5a87b14a2e4448d910ab885e8bb12e14c268a510a3644184f1d413e6a8e716a31c428cf0f61aa479422cc5a89b2ce0cc358a709327c4b9be18a5b85087198a3445c8688df2f4354b5174172314df16a1ec5284d16e16a2ec528893542ec8f10ab88ce3b5750d513e13e3145999b0ea6f87f2e21725b8ed27437c6a8d126439c3a8ed0b91e4708d516a264cb0d518633c4489f09f18a2245d9be1b238cb709f16e5c86c99631c4c95e0bd16e2ecc51a216a2dc3c89f3547682bc6b31c38c7689f1762a46c99633c910af13e364708449aa3b4718598ed2dc15e2dcdf2e42ee498af1564786a99611e1e4e732408d3146a8b50f62ac4d8a71ce3844c8ed2dc27c38996284718cf3342e4668cb1be344618a10649be26465906354769160f21aa598e30c524c5e8af0fe19e3585d2ce20c18a6694230c6585c8cd1d41e4548bd18a7398207539c5b8e31661265e8154df17a5b47386f1322c85cc5e8af59c2d96d0de6a8688d51b238c5e8cf2441d46786097a14e6a85a93e0ea2d8cb06b1bc6c8961aa344639561b23546094a186314598ab0c5224e10df1862f4628b518e364708cf0e732c830c50a53546f8c71965d84d8e31ce6486a8b7126314708cf1c6668ed21c38c29c304e31066789f15e364688b917a19e73824cb7354354970b71722bc548b532c27cc90d518a2dc648e317232c678a92ec1a2314d519e2e4708bd2ac32c7098e3b49506899a39c3847394e23c578d50cd0f625c478d11b211e718ab1aa6283543d30c344648d512e30cdf07385395e688c50d125c6a8c12f40f2628bd19a39c6f8d50d523c619763b4a3)))))))
(br 115
(br 111
(k 8 21 0xb918a528d31422cc294a70a126c748c70d314e36c5986a8b32842e48318e3a44d96628c5a85a93e3144985193a26c668e96d4551813165b4154790d25a465c891723a4b10a316636c2ccb11d234c34c749261b62c4488a317234c74b6a3585e85096a314314b90bd29461c5e94e1a63845c86a8d3284530c517236c658c72c428c3148911e20c5c8d31a42845888f1aa33c638d31c2b889319a3a5890690d32e46d8cf26414c1f9521662c46d8e11962a4678cd1d231c970e11b63a45c8cd2b42d4728d519e36c36cc50b326c26cb10db1ca4b8cd16e1c2639020b717a6989317e36c588a91c217223ccb0bb1726787098e3a47f0b11422ec4d8930e52a425c72872952408b708b2b42e4a318e1665f4638e91e42a4588e91f4c3)
(br 99
(k 8 22 0x3a45988f2da1f47686f2c45a89b3b45d8830b5284284d30e92ac4d8e316630cb71b6192192618db0db26c488649d22745a95a1b630c718972043a47b0ad0e33a4a90ab1d25f8448db18624c718e513a2a4a50508c9116718769a630c558e90c92b42a4b31ca17a6d8bf28c2c4668598db1a65a85895613a234669521264d8548e5294cb0b707f294598ed15633422cbf0cd2042cc2fccb21c2944a8f609a3e8598a3274679a2196284698b71522ac768768c314a568b50c324c21c5a97e1522f4718ed1f41f47686197a4487198b1522c44988b0a92fc7291e608e1)
(k 9 25 0x156ba8628f221c19c3c9621d22dc449a22742ac29cd11222dc6283c8ce5d42a49d0ab2c456996089344768a915a518e3334458c30748b1106718d718a33430c6b9460e330c930d71d24f824ccd0fe1ac4f8c529c2b45483a9c60a910c9f0de09e498951691521fc669620fa1ac4f8a529c1161fce318a2549109108b2c4b532c3143b46299629cab08314e6a9822cc344ed1c6608c90d60f65a8a90ed1c63246894622c2d47199615238c3f88b16e498548bd2e4152768e309f2d45c8d121c0fe508c90c138c5c8d125c1725e9363542243f86b9da24c4b85e95238c4d87693e5582ac892da23c4b89f1c626cb305197a3b4c30204ed304548971a23a46a8cb11a2ac648b30c11d24f89b07f2e46194e1723a4cf34c3a4284d714e38c768e10c1314498a50d32d44686096213a2dc538c512626c518e312e294cb0609c2182698d72a430cb90a11d229c718ed1522346584d9262e4588a51864a8608749a6112668950cd2c4508e31362e49f0cb33c34c7488314e35c588b9136314d50cb1265997609d1c63145b8d707f2044a87194e1e45098219c488c31922ccbf05989916e16e5089f12e0ea0756c4bd28c354ab34c588a515a6d85f8a71862ec4c89b11611623c2441c9521ec4085294e11e4d89708f075304ab1766584b96617e21cbf85d0b91fc4786d8bb2f44188b0f61a23e85e966518548cd1464f84c99e071204528ab11e33c5091a1322fc598bb1c22e4588a10d128c9d0439962cc558c116223c458e10ab186628a119a186678b92b4e5)))
(br 113
(k 9 25 0x1ca1626f8d5176224638d112a29c9d1723a45384e9aa136728ed0e52ec588729b61be6886198a509862ec728729821be5b8b10b13143b4950c528c538d1171152638db2d467823ce503f11e17c2dcbd1ca294b798e354274a708b1f4768cf3242ec394c30c337c9f07d0628fa5a8538c92746f88f13e6cada6290e354598a111e2d4728df0df2242647f09f29c3547297205f2146f96e16e6883b4b51623145c8e524c394c709f162679a61862846a8890c33a46885098e36c658bc8b11d218c5e88711e5b86a9721be4f8cf0b11da344638cf34c6c95e16e3545e8769921926786c94a22c364d11b63a434cc50a1192728df0c713a2bc5e8b5162324688c51b65c85e8d51be3b4648769120b2458638df24c3a49514a2c43b4a70e9394628cf1b6344c30678df34c748509ca36c518d917a4f9061763545984e8a51fc3543e96a5bc36c34cd529c3648f162186578578579d2196618618f624c4789d39430c9f0d91ca1e45d8d311e2d44d8c331418632c418e52e46c8c71d26f8d10931b618a4f8d113623c5487b192768648d31da2546299e4b8768cb1d22cc4b8a713a2ec6d8d514a20c23c578db0fa196324628fe1aa5083794e1722a49f0c5274599ca1a65b85b8e513e6c86a99e2f4ab0a11a236426495192172354b715616e5885788b1765dc418c712a3245597a08f364728df18e2ec2ec970b728c4585b8df1d228c6388b2bc394ab2142dc698df0ab26c2c4bd0c931c9d0d9314679ae12a2d4578bb0d5364528478af12e33cc10b72f4e105c93a394598c11423a4708db0d31ca4f83e9561ae648729861ae34c608749be32cb709521c2742bcc30fe18e4c8749be28c5b8c9294172384931862dc6c8db2d40b9244588e937c6389f1462545b8c91c22acbd03e9463046987f16a2844b8e11762946188731432c5789316a28c5b8c5192284ed0971a63145e8b333cbf)
(br 111
(br 103
(k 7 21 0xad14e32c6c8e51aa23c458c51320b71aa709361c2528708f22f42cc498e51aa3144e8bd1963644c90612618e6d8a50f63844e8579a2126658bd0cb2ec4488f32420c658871762b4649723a43145c9a607936c698a71661ec5486b18a3a45e99a1b23a44c9860af2b4708d91a231c32cb90a522c2b4e51862a45e8e90a733497)
(k 9 23 0x1da38465ad21b65f8c50652f43942f4c530c748d104b9262dc588e918a364518cb0b73b41c2509b64486d836ca7324748748db2fc1766d98a18a6c85d8a918a3b49b0c90b13845d8e917e2f4628e6112314cb294e1126142768e51b235c5d8850d136c364c50d11ae4b86d8a532c538528db26c2dc4b8cb18a364b105d94234426cb718a162658e11b218a6d86894e3d8658ed0c536c5698640824ce10b136c628709961c26c8589861b26b82b8c52645486694218a30c30cbd14e2a46c8538e516a708b7124364708d310a32c628ca16e36c32c5b8f23645788d1762f45385d9c234c6b9023a4b30e505d8bf36c4f8da2d44586d98a17e1963a8d116a24c324d70ed314890324b117e6d8d125c3245e9863a425c5885898a1924d86496a3645989f15224c3a46d9ca3d85e8bf12632c648a117518a4f8e51d25291e1b227c578a717e1c45a89b1462c435cb30d93147484f8ad3842c46299619629c28cbd17e2644f8e93446993a1ca1921426197a2d42f4c50bd3b41a66495e0bf2f4a90d329c394830c31625d85194a132294589661864f87689f16220c5288b1662a4cb08d1da27c528791066c85a8a711e688548519a2364618c514a2ccb71d25c8708468ce0ce648bf1160c92e4748e121436ccb0ad0aa438458cd1c23785686691626c709061d2344971ae1a23847494216e324598d71d2344930bb1c25e8b509b1da344708e92742e4748d908b2f44b8b51666198e17624c36c6c9661b6448bd1ae2bc36c6b9861862cc648db0db2c4324708db26ca10a114a2f45d8d715e628578629761665e8d918627c509721722bc5d889344d5))
(br 109
(k 9 28 0x3a422cab0c5384d915e35ccf15e27c448950f624cb686f1162e42ac578bd12623c8d17e1d26b8448a312a24c5f8e925c2ac4b8c51f45b8558b92646198226c598b68384769065b43787692e1c243aea18a608d70e126c508768e12bc28cab0af23419cd908912e2bc479691b22cc498f2324cd053ad61d24c8b718626c7098e0cf18e588bd0bf2bc1825191e2dc19e768b711e2bc4096f2843b4678c525c3b4668d517a448768651aa538768cf14e2dc6a8cd17a558284e918a254578811125c8b31a2698768d50e90b93b4578b71ae608709b21d23547098e0d7304538c72f425c658951123545b99a3243a4b30e11da618698ed3447f0d31da14608d2fcc515a1f4578cb1aa30c479821d26c8811661aa6386997a33c4d8d70c1334689220d33b45f8a30ed334538e90ad3541d22fced1465287698619a30c7496e1d243834ca1314598bd18e35cbb0af0a518622cad16227c314619c217a23c6a87f14624c6593217a334d70ab19a2ec438cb1ae28c529061862f4528b126c3547089b1ae4a82acc729c26c2b4831ae264b904897a1aa668c512e33c5d85587f18a6094218625c5388f1563844d8bb2cce5)
(br 107
(k 9 23 0x34c2f4458b31222e4c10b708527c4a88d1126c9d21b24981065788513a608871b215e1826c88b1a2354b5126708448af3b41cc768851c20d33b45797506e20c618671663856f13a2fcab0b32843445c8688c32643c89d1b22fc2544d8cb3042d42d4e11b245860868af65085c8c32f41e42f4c30c32646888f1723646590a17233c588b31262747f0b11863644e85696633c913942d4658b90bd1ca32c568af3047685e9a61aa3b4748cf244394749b217a394608729aa3b45a8c32c4688728c1284364c925c384748ed0ed1963244d9621c230c4d9b20e9274769162843a4b30b11da26c568bf1422ccb51aa1b23847696e13a126768d5314a30ad1c2116608d116a1f420c498d930c2b47696e1da628588ed2543144e9122f4304a10d12e448976658ad1a6394618b51161d21fc7291a26c508c10ad3441bc729aa1da418214ed2543b4810b91da5e8768e90c31da5c8bd1a2498748ed1aa284689560b13a4599b23247098e146394608cb192364cd)
(br 105
(k 8 19 0x668bf0a933cbb16224c679aa7487492e2042f48f1923443a4d91962cc304668810fe16e448a70b72cc29c5e8b3354354970d514e2cc5099e708628e909122443827c4298a29c5e88f3043a4628f61122f4810c11d22eccf05d8a73045f897162204a10a32543a4c33b4b1314931b21da28cb50e92bc5485a8c51d2658769921966684d8c53545b8bd14233c688b32ac2fc3a4d51b2324688b517a5c8768d90ed14e588d51363845f87696a162384bd0b51aa65833ce92e4648b31a2638e5)
(br 103
(k 9 23 0x19224c478ed14a32c5484d962196568c50c92cc618588c915e30cab08f1d230cbf39417e3a4a91763b45684d962314708d11122e4458af274538b70931962fc384c50bf3947484b8931cac985f8c51da4584a9721864385f94e17e5b8768e90e92e44c8bf1562dc6194214a314af0ed354c104e9da254728791662ac30c5d8a914e2c4274b30cb1d4e10bf11a5c829ce10e12ac598971762c4c936434450899172324458950e515e6a8e10c912a2e4d90991b23844a8c514e214730cb1b24e86585c9b24b85f89715e29c5b89517224ce920c1da608a115e20c5c8bf166314688d51925e8608d51da394568538b11ca304688d92bc30d690af13a394c90d91423e8688af1cc3b4ab12e38430c304ed1c22cca508b176304618af1a23b4b90499da3849b17a6382b4a914a2242bc8316215e5589f17a1565f870992156324a11763541bc3e8690fe2e24c8d517e1364184c8f62944f8a93a43a4b309329c2dc6098a364cd)
(br 101
(k 8 22 0x2bc334c711e29ce91aa1aa728748993b41d23b4598bb15a2946898e5c8364ed0d5394b50e51da0f67492e0c518e26ce917216a768e524c1da5a8d10d93a4890d11b2439525b8d11da19a638b312619a3f8b13a43a4a707b10229c6c9ca3543b4b915a558314e914e2ac334b715225c6888715a354364ed27c2d4728d528c25c4a8a31762a4498a70ad1765bc5587f07b294538d53344786c90e1e4334b7384334548669562ec7686684c8ad1c27698e2dc21c5c89719a244479b2152364669ca2d43a4b12fc29427cb695e364488c717e26c5c8b51ca1cc364871562c4498a73043642646085794a28c628950f61665684b916728e10e53b45b8d530c1d2354468d11862fc1bc9508d23ce517227cc9)
(k 9 21 0x6296627c394931562dc338870a30f62accd1a25f9824b92618a7288713e2ac304b714e28c16e408c53346897619a19a568b31422dc6891e0bf0ca628d11064c9c20e10e12544b88f1722cc3e88d3944d86696e2b4689920c917220cbb15e172458990729a229c930e526c3788918a2ccd50629c21c2539b208d126314cd182384344498344cd364b70cd25c11e6689f15a304728d512e2bc910c52e43946a8e129c0e22f4548831263842f4499321265b99a29c2ac609ca5f85785b99a6483446c966274568c517a182578c91aa29c3e8a926c2245792a0d1334558669c21c2538a10d1324334b70e119a394508c90f62a4a50c124429cb90d12fcbb3a420c6484991a274548a31563042ac629c228409b0f625ce914a344cd1ca1d26a8669921ca5c86496a3643a4314e11725187486a9ca364ab2bc24c6c8b10b12843a4c90b71c2394688d92bc3241b4cd1364a8b50d92b413a668509824884998a182548608499c23145a89d152394a52ec1723446294613e24ce910e1162acb70cd18a2dca50c91c22ecad2fced0314e51922c45a8bd28c688ad1663046a8728a316625c5a8b10d5364448bb0e517a25c57982284e116e0a53946086c9aa1a21b26a92e2843946c9661b25b8bf3a407925ce91222ec5a8931821a22b46a8bf132708c923c394ed30c2c4548d10d53243445d9421ca5c85d4609da2e4d90e5172324668d920c3446c92e192598728d917a5f84c88d08d2dc5389708b0932dc568a73243346a8fa1fc2b4ab0a71425f8468ad08b324588ed0fa2dc60ccd156254548c11b2578578e50d52145089516e36425497152619d21863246896a384c7)))))))))),
(br 116
(br 118
(k 7 18 0x6989d14a5584d96e2845c88d364638a30d92bc13a6c8d518e18e12a6189114e4483f891294b50d316a31c16a699b22bc688e12142d45d8d512e2e43f8af18e5486998a2f41aa5786b12e1f43f89f0b926c6984989f2944884d96e31ccd0cd3242e4648e11561023846c8bd2bc6685291a1423a86d90e3142bc7096a31cc1)
(br 112
(k 5 19 0x488a916a2745089514a26c598b711e27c538a31162ec2d46a9a63245c82f56b1022944a8b313e2e4c1)
(br 100
(k 7 14 0xab15e0e23348b07119a2a84c8fa1821765e8479ca31ca713a15e10e728db13a31c1eccd1ae5a86684e99e35473936608af19e28c718db11629c29c8118e4686385e99a5b8598611321825385396a1d631c66916568729a21d61462045e86d14e2d4af1ca36cc5)
(br 102
(k 8 24 0x688689ce33c5986899621433c1fc679662fc658d10d25cc204498cb27c48af615627c728d111269839c8117e17e548531961a4af0b315e394488d30599022b45489d11e144448710be5f8e73140e72a5891aa2cc4288f25c1a61bd89112314a51564887f136254b489f1731967299714a2bc204d90d90eb32c5793a1265485789325c2bc890770c627c4497a17a688499a65b8e30b316e5cc658bd14a2e4568d51c65a8c708f0631a22a46c89d32c6084693633c6a8c71c63e87386594a3ac4387b19e2bc24c758bd2fc2bc5f8cf26c15e4d95a17e6a8d30b714a628b51c631c99)
(k 9 27 0x196728cf1ae17e7389b1b62bc32c638e51a628c5993a1ca2bc738f611a2bc8b05791a49832ce509217c2a8fe1ce3946b91e0eb394638d325433c910e51a636c618c712a35c458e72840a7234529a628c294a913a2ac294db17632c5b86997e35c5989f18e394b90d30d32ec4c8a513e19e728a11d6224618c70c72cc176758c72bcd5034c9d126224b714e1fc35c32c4493a1a63949f14e1544994a1ae4786b90a1864a87291a31c34c6187f11e31c4888913a6a8e73646788b0ca1ec5489f1ca5289b12a59c408b31c62bc3a8e708d35c38c3e98631c55839c9f11a6c9821a631c354bb0d71aa7181766a90222c718770de2f82f8d32741a6678c71c64f8619ca1ca598738d53642cc508d51ae3ac6c8e71c6528608c31a631c264ab0c73ac951651ae31c354d91ce2747297219e1c6578bf1aa2cc4d8ab36cad0eb14e25cb78a90eb2fc3acaf13a1fc5d8891ce35472829ca113e1a43a8891ca25cc115635c35c4b8bb1d6274d90d72dc2a4728a51162ec559965e86b8bb12a27c738699521fc32ce502991e2cc6190e1a629472849996538af1c61ae29c4c84e996144c5873112294328e32dc2ec7297a0e7364c11b631cb50bf1663542fcab08d3ac214538d930c30c6d0bf1aa2245489d1c63e8618639a64c8718d31b6364ad0eb17e488234d90a71fc3e89d1261265f94a1d6394639721b25b8e70d91d61b25597a1d631cb28a712628c448b71b2578728d91d639c8f0d31c639c618db2d4c50bf11e28c17ebe8bb0812f43545f94228c5f08b17628c5fb1e146b585e81c93a2a4710d717a0ea5f93e1ca33c6b8e726c1c4758e507117ec89321ce35c950ab0bb1ce5e87599e1fc4c8e50d32b4a70d714e5a85d86297e2f47589915635c6a92638c26c5a8a71322fc4588917a27c7196e1ca2d4678e732cd1)))))
(br 118
(br 112
(k 6 15 0x6c8bd12a284558a710e1922acb70629822ac618cf12a418810bb182659b25890a2045e84092e254538a117221c36c5d8d710e578b523c2dc658659821bc488b110e2946d8a72642bc5a8e528c32c9d)
(k 9 28 0xab1865a8449be2dc458ad1760a52242b4b50d2254638bb16e2bc4689d32c438569b63942b4619aa1c6628718518bb32c32ca510225c294ad13a1962d45f8bd14e314df16e19647838c8516e668c70cd354224e52c4334638ab34415638cdf16e39c6a84b83e9a639c618d515a10e5f4e509d2dccb0699ce5d8af18e33c910df0a51562546d87515a698558e33145b8e519a19a688719aa33c639320bd3945588b16a314738a71621966f8cd15e18a334579b61b65f85a8be8d537cc30ad0ad2d44c88710a1cc3f88318a25ce30cb1a236c7387f15e30c718912ec3945a99e18a2b45a84d99e23c538c30bb2ac2acbd12a3942b46197e0df2944499a69942274719be23c408e715a2bc5b8bd16235c5f8991463144b828c8f15a6985b8b1132314db0d31c63348b0619ca68834cb51ae2947289b33c5d8c72a438c26c830ea2145e88d13e0e32846284b99e36c3f8bb11a5286895614a5486a94610628c548a11a2354e718e15639ca70cb1a236c5b8cf18e4483e88f10e3546d8cf0cf2ac5b8d111a31c539321a239c2acdb18a29c36c8708735436c8d0d127c5e8c72bc6f8578e3334c107294622c5088d15e0ab36c678a10e219e4d8e7304284b113a2f424ccd0cd29c1ca558bf0ab2bc538a513e334469be31cb9033cad34c718539822bc3689913a3442dcbb0c11be344729122e4304ab0b715e2b44e8991a26a86a85785123c36981172274588d11162ec4b8ab1c633c933242fc2646496e33c6389711e39c37c488c914a2845a89519e39c63906204294244ab1622dc418b511e6582accb0b12b44a8a134c17e558b715a15a538cf0cb2542dcd113e23c738cd22c2ac394558bf19a23cb71922c43488d08f27c05e5b8fa14e1aa3f95a20434c950cd17e688338cb1565c8c71ce4d82247d10e26c738d30bf33c4f8cd11e344528b518e19e5c92613e3047384b9262046783e91e31c558d12ecd9))
(br 114
(br 102
(k 7 19 0x29cc11c44a87d0e730c2348f102284708a91721fc2a4709aa1c230c4787518e38c5c8e726c688488a9166354528539421523e8508b31fc14a488eb2342ccbd102344cb0cb12a1ce30c758813046a8c919e38c639321322ac718c33142a4538e71d627c2cc851421323889718a344ad2cc6a96b1361966d8eb182264708a718a3445c8bf13e2c420c5c8991d61ec598cb214264930e12f4b7)
(k 9 27 0x6b37c7097e2d41526f9c62646d8d70b31ae5187087187f30c6f8bf0a739c2ccdb0e11ce559821ae39c8f0c11b637c4e881284186738ab1362446b9662ac2f9670ea2546b8db2d439c4c8db18637c6b84891a26cc10b515635c718fa1b65086183496a4387189514230ca532c36c738d71425884985f9b2182708a11b61b230c4c8a932c5896e15639c234db1c61365886b9c214a2d4c317e27cbb04985398625ccb0c314a2845a87d1026b89f1c206f9c6618e12fc304d911e1be738658e12dcbd0b71622d46f8659ce36c39cbd17607720c538ab0fa2145e8e713237cc313e13230c6f8b535cad0619ce36c6c8b70db07d35c30cdf16626c664d92142fc9306b9822dc6f9421ae384bd2e47584a8a70bf18232c5985992a1824f8b539c6f8254b689f39c990e705f1266589d13e1ce248e31be3e87196b0e23845990e1be5c8608cb11e2045c9566486c8991be30420c708b11825b8619c61865c86f9120db2e45f8c91c210a3e8ad1825186d91e1c22f4648e7172284bb05b8852743d8c111e38c739361c62d438c9b1861025c8a7192558eb3146386d8b709b2e436c718d720c4485c8e30c135c6f8bd2841825089514a1ec5c8e11925f86b8bf17a5d86c8db2b42d44d8d7176324cb1d631cd507d1822c432c6d87d26c408df0b112a36c5589f2d426c970d91624e86b8a52b436c2d4bf1ce294a10b514215a284e71821824d8d50e72c4990508c91be27c4688f16a558c11263544485f96635c438b115a5486098a3ac6399e18235c26c678d5152304708e7284354678e71c226cb50c719e4884d8df0fe2345496e106568384bb13e26c639721462ec5c8c73243044e899196384c30c11be31c5d8b710e2d46194e3acd1))
(br 112
(k 9 21 0x1526b8b912e2ac3e89f3040c133c5c8db234b10d728434cb70852fc648d10d119e324214b90a912a538d90cb2842bc9906d97e344b10a911a172588c91222fc5b8fa14e599be0c110a1f4bb1a22845c88d12a17e6f8c939c1926c8a71d613e28c488d91a23245c8b112a35cdf17639c6993a1b235c608eb1222c4578bb0df165304588db33c5986b8db17632c37c7f2dc0fe5b9a619637c6b8d90df39c2eca30cb1ce648e327ca50d71a22a44a8689c61be3f8a71922cc5c8c317636c6c8648d91a64e96a1d630c598bf1c61d65b8bb0ca2d46c8578e70bb25c2bcb719e1c65f8468fa28cc10204c12fc6c9322746898a0d93045a84f887186304b30eb31432cb70a91be2d4b90892fc27c1b46f936274478b517e2e45b8a52c4689aa10e27c30ccb17219634d7f08914e5f8618e32fe29c428e720c2bc699a21be34c5297f2846082e4df1d620c7188914a112698c10e314e6c8698e32dc950c119639c688812ec2dc2ac0dcb732c3acb911a344738bf3241421ce5c85916a2a4538d31226f8c12c41aa6c98a5e8428af1b22f45486916a1be1d65b8cf1522bc4b94e1b23f89d10238c14a538549b62dc608bd32c30c6583d94e33c4b89b1522d4578bf2842dcc50bf344cd)
(br 108
(k 9 32 0x2ec598a711220c5f8ab1922843a8d32dc618d109d1ec638cf19a36c468950e332c6088f1720a52dc6d8d11320e25888319233c4486897214232c688c91b633c618509723e86689b18635c5f8589921ae2fc388ab16632c718cf172c390a17227c528e31ae468618b914e4a82fc9111a294618cb1323241c4b1142162688cf09516e294539724e9be0b70b913e4e9ae19a658c31320a12dc6d89b1062c4648972fc3e88b12a33c35c6694a3442e48d3ac2cc658ab0bf29c528cd11a344308a112e31c2747184397e1b65284d99217e468b337c2fc164b73ac478718c71be3ac9f1a61d62fcbb19e1d65c95a17e2ac6689f1ae33c6389711e29c618811721222dc2fc618d727435c950bf2b43086191a1ae4c85c94e294649be2ec2b4eb2f438c618eb19a35c35ca507f12638c5d8830bb1ae20ca50eb2844c8c12dc38cab0bf2343acb918e16e37c5e8c118e2248f05b9d623c3d8c318e2e44a8d11224b82dceb29cc507196e25c5989f14223c5c8418669662fc4385c97a6f86188f18a2944a89b1062844c9d61723acb10eb1361d65d8db1c62e4ad19e6a8254e31a623c5f8cf19a35c3e8c310e27c528b91b65a8e7)
(br 106
(k 8 26 0x4b8931762645685d97a738568be294588b710e698c31162bc4e8a119a17e36c2147396221c508af17a27c132598bd30c34c810bd244314c909f15e30cb937c294598df17a2bc569c61423145c8ad1ae1be34c5e8bb142739521c62e4698bf19635c588ad1b65a82d4bf15215e2d45c8a91b639c9319e2345b8cb15a30c5d9a215e20c2bc4a986186598d118a2e44f8bf1122c4678d71be18a1f458889126284649ce15e24c6788910a2e45f8b11ae4d98213e2ec2eccb1ae26c254618b72cc608738cb1ae25c359712a44583e8df1321ec568d32c416e5986311a1845e96512a1dc3d88b1a630c608a93142c45988f1162445283b98a27c608992842dc458df1522c46984298a16e5c49b09f19a2c4970b318a619121621522c45b99634c6184f9821ae32cbb17a498649c11862a44684e8af2ec449a2758c7)
(br 104
(k 9 26 0xc53acc91562d45b86099e2fc638d30c724c6b85f4c50c65787b0fa22cc917e59c6b87511a19227c678a716e2246b8c721435cab1221fc2fc6d83e8d7324538c724cdf06697e26c6b9420d72bc638c912a314224628ad2dc3ac6489f1a61f48509118e314870eb0b537c8d0b53046d9c6095304304304931725f8670e22144e84094626c6b8c911a7387389f1a62d4648871422bc678548cd1a62e433cb512636c274c9075284469be38c638bb15a2dccb0cf0af17e6f8cd18a35c3ac28cc112636c468c918a334e704e9ce658629c62dc639321c616a2ac478a10d22a45689906915623cb98ad11626450ace196428718ab29c38cb70a72e4629be31c678d704d99a31ce70b52fcb10951ce274718b10bf1425943b8cf15e28c5948b18a6f8519821461a64a87123c2bc668eb29c13a4a8e70ea5c8559ae1d63049f04e9d629c719320ab28c408d717238c870609d637c718d71a64285187193e33c4c838ceb192578a711e56869848946304478990eb1f43a85597e2e4538b124c59c5c8cd14234c4487518a2fc4787113e264b70a719e5d8648b91a66597a1d63345f89b16232c6b8e317a31cc3)
(br 102
(k 8 23 0x122132304a909f3244488d0cb0af304568912c460c81142182629ce13234ccf1ae2941827397a2fc2cc6b88d17a2ac348c312212636ccb2943a97312a34c5e8d71ce33c6290227c538a90a10c32146589f1ce2f4549622fc33c658bf2e430c990b113636cc937c2ac5986d8ad17232cb711a2fc3a85893e1964a85c99e2645e8448e7172254678b329c2e459835cb724c568c3314eb0618c52cc4c85b8c31122bc528ab1324f8738b92a439cbd19233c6d8d3274638e3)
(br 100
(k 8 26 0xa70ad2c4578ab2b44a8ab1362345998238c234bf19e1962b4d30eb2dc29c38ceb2f41c6738cb2141d634ce335c182758d336c38c2b4598bd19e1525883a92626c33ca539c34c5e90a1166b8bf0bd2dc610579d634c990cf16734c6b8db2d438c698eb0eb22c5b86996a1d66b8758c11a66d8608ad19e2d43acdb1a635c5b9620cb39c678d72443ac931f43ac6d8cf1ae2fcb904a9ce0e2758739362dc5a8bd19e44856835ceb2dc658cf1462d46993a1d625c2f4d311e2bc538b519e36c4c8e717e628c709b1b66243b96511a16a658d706d9363ac4295a1ae4f86291618a24c6797a15e2f47b09318a5f83acc52dc28c5f89114e2b45b89f2c41b6588bd09f35c679121162f4698a716a27c1accb19e5c8c737c3ac658c71a633cbb)
(br 98
(k 8 23 0xa328cc10eb2dc498759566b8850758831722ac3b99e588a91661d65d8759021d65e8bf18e17a698db1862d44c8488598db264508d70eb1665b8890b533c5c8488b72c4638678d318e2c45f88f152162274c31322dc2c4759665e83acc30ba284678b116a36c284a517235c639026f8598a918e11e758a10a912235c7b06f9862a4244639b6568174db2645587592e2d437c619262e4608bb14e7385e8b11661626b8b513a204498891722ec488bf18e26431ce718636c8d09307599e508e714a15a5888d0cf18e284738bb30428c5f8c11ce33c568c72643acbd08d17e2b43e8bd2dc3045b8e718e34c5d90a30ce3)
(k 9 26 0x2fc284a113a6189516e2b457835c892ac519c62044785f89334c6782947b1c61c6618718c31ae33c8711a34ccb0ab0ab2fc5183b98631c1ec4893a284b90b329c2fc658d72a430c6982ac6f2fc5c8c714e589be2ecbd0a319e2543f89117e2b46f8c70c71a6264cb0df27c33c598bb13e5c82e4df18e588568a319e2cc5f8c315238c6b8710679722cc2cc8937c2a4718ab16a35cb114e2ec6397a738db0cf1c617e39c568a137c6385085486533c6384b93e234569960db2b46f8cf18e1ce31c678bb32c33ca115618e33cbd0b735cb90b88cf294658d718e44832c548db39c5e89d18e1964388508916638c5c8db14e2f45f8c737c32cd714a13e294234d71be30ca30df18e35c478479ce20c39c9b0cb18e4c85f8df36cad2c4eb0cb1ae13230c2947f0bb35c30c25c8314e28c558912f435caf0cb23c2a45d8a127c35c7139c5a8b717e16e2fc3acaf15a32c4885b9c624cdb18e1d6254658e317e2ac528bd15a2d46399e0eb14a6d8e714e2cc6397237cc105e99e19e718db0a12bc38c7595a2dc3acbf0c130c5d8b518e34c4e8df0eb1be2f45f8bb0bd30c37cdb0df2dc37cb51a631cb10eb17634c458c311e31c418951b637c5a9ae0cb28c568df0cb1622ecc116631c6d833c8f18228c529d61624e8639361822c4598db1ae3ac930df1c635c5f89d136619ce18232c618639b62f45f8b52e47d))))))))))),
(br 107
(br 115
(k 6 16 0x9f19e5a8768e3334688c517a1d63446a92a1d6538bf0cd1a638cad04e9d6508c314a1d634c5d87f15a2fc27cc50d123c5387495e2dc2b4c3146608698579a22ec6189314e598e1)
(br 109
(k 6 12 0x3a4c71462cc658af11223428c7199a264234c10d51822745e8810c32ec539ca09d14e5785b90a3244b8cd12626ceb)
(br 103
(k 7 21 0xb71b27296a21c568d11661ca4f8af19a1a24b8930b528c38c7487f11a184448832743a47285a9d63e8728d11462bc5b8589d632c9b0d90e93046a8b51a23348b0e91c6618648e30c10fa334eb0eb2ac6894e3b43644d8b710e20ce10eb15e304c5)
(br 97
(k 7 15 0xfe38c3b83045d394cb294e91a63546c8c52f4e91c61d43f8d518e2dc8b05e9ca31c3f86316e5984e8c523c8513a2d4478a31ca354628c91d26f86c8df1ca1aa458729223a43648f0e52ec37cc50d52f47d0df1ca2c45097e0d33a46089b1c23145b95a1be1be6c8639d2294628b72343a437cc914a2c42b4b9176284ed)
(br 116
(k 7 20 0xb114e24c6884993614e24c5d0ca1263a8648c71623e8639aa16a0de354af2fe3f8699da2fc354870ad2ac1925a8d31364e8588b309d1627688b16a354688c12342344c8d30fa31c688ab14e3b4950d90ca19229cc10972043e8d51722ac3b89317e5e8e308b1423aca5)
(k 9 23 0x3b4b13846487693227431c710e51764583956d1f42e45b4ed2243847691a1da5e8759061d62b42b4ed2542e4b30ed26c2e4509c61d637c518cb0d938434ced0d919629c769321d622c6c8990d9384768df1c6bc98a17238c4489519220c5996d35429c354e51b23845c8d30e31aa394b31da1662bc768d920c3b45e8d3172244bb17e6886f8c50c1116314eb18e0e32845d8d5162728ed0cb1aa1dc5f96609b132758e513a3b46495a1c66c8d31c217a384719721ca37c6a8bf11e244638d91a66890e0a12ec6c8d319a1c25f87197a16264822cbf1462ec6c9121b22f4af0bd31c37c31cd517e2345089b1da294d10c719a364758d317e38cb9031cb928c6f89529c38c758d11da1a26988d17e568224eb1da34c4c8d90df2fc3b4b90bd1d6488e10c732cc505e9be3b44c8d51922b4b324cc92b4e130e304239790aa2cc384630e51d638c9b1be1fc3ac728d31b21fcb50e11923ac5994e1822fc6989b13223cb387514a146718e51aa37c950df1a67687085a9b21bc538ad1963543a8df1a63b4c50c914e2cc628bd1da3946986f8d33846c91215e394608b11b21c6759421c63b4b90ed1ca37c608bf3449f0bd17e29cbf88512a3ac3b88d08515e518728eb2b41cc649aa1c22bc538489a22f48305e9be5986a91e192384cb0eb14e2cc688cb1da4c8728d10cd3546f86f95e1765e866946384658c9284176718ed17e384b90579a631c3ac9d16a23c6589917e629561662045c8a51562545d88f1a610a172698529be1a62c49d0d923ce30cd1667687699613a5a8709822e213a4f84988538c4387f07f1c63186c8e31b46586c97610a5388d1563b45285085390a32c7692a346324608d922c698bf3acb7))))))
(br 117
(br 105
(k 6 20 0x1a2354bd8e718e17a5788f0c736c2f4cf0cf2845b8528d51921822bc6a8c72f4618cf1fc4f83f8c72641724d8772241dc4d8d511e2dc930bd3842f4568cf2fc2f4cb06098a31c5f89f11e718ed)
(br 109
(k 7 25 0x1245f8c717e199365b439c7d1be1d42fcc307d5f424c5f12a1ce24ca90e91fc4e83e86f9924f8cd0bf33c18e5e8a522c37c608e921c14a7485894630ca70870b233c4d96e3b41923a45c94a1fc2bcb119a33c7691e15a2f46f8a719a3165b86892e25429ca31123a4344cf1da4685786794e21c3a88d1ce25c618a515a15a6388f18227431c8b1123b499)
(k 9 25 0xbd1c63a46495631437c5e87193e304a30ab3343a4628973543346c91e0c537c930ab39c13e5e8629be23c344d519a0f27386f8d52c627c430499aa39c4f8ad274bb0589be3547086a9b23347398621c4597a1fc4e8a90c52c43a4c309f2544687193238428c628df1c23447492e1c6558588e923c10639d6d26c314618a911e39c748e124c17a73976678588e118223c5d84b9d217a5c8ad19235417a33c8510e1324d8d5106294479a21462e44e8bb19e7386f8d1192214738d527c618d92bc23c2ec49895354314509c233c2ec708a912a2344f8b91be12a678c918230ce30e117638ca52dc2b46f8d106738c39c8b1d227c33c950e92c4126749aa1d2354991c2638678e10c138c6a88f0b918a33cb10c519e254870593442a4718b91a24f8c30951c6344478719261fc6c99a1467383a8cd18238c638689be19a6a90606693a27cd507d314448b914a38c6f8c72ec1a25e8d918e27c5c85e9263045a8a53a4a70b71c6284748e70549823a4518b715626c7399e1925d87394a1be3a4568e719233c7f0bd19e39c1fca51125c43588f0a51f437c87344384719861a23a45698e0ee27c2eca1334bf05d95a10e2b44985717ebb83248737c4b8a70970a71764f89b13a2441f44c8a721c65cad2f438ccd0971d229c8d0e317629c668cf2dc1725e98e17a1626797313a594448770c92fc1fc6f93e17a29cb58711523a4c711a2dc2dccd0b713e5692a04aaea678cd03199e5f85f97a23c2f45487737c6396a0bb27c2a49509525c3344a96e20c4685e8b1284578c335427c24ca919e29c639ce658ed)))
(br 115
(br 113
(k 7 20 0x418a311e26c4989f14e196548792c625c4a8a1132519464984590e2e4428a916e30c3183e92e1d24e85491e2642746294212e2a44c8bf1724a8568ed146274a7304558548991423b42dca513624c23cb51662e4559a617a2a46288516627c5a8ab1d228c5b8cb2ec31c548bb1c2274648cf14236c4c8b715634c8d)
(k 9 32 0x4a87095a1662b4a90a923c648bd0c91a233c8b0db28c2aca10a91b6384688a1294384508c91a24b8628ad19e2f40ae6589b1a25989f264e509714a3a4498cb08f30c5b8528e52b4136234479b624cb90db0db12e1ccbd1a23947692a1da2e4728d128436c728fa16e4f8568c333c3b428cbd13e1ac23cd111a394679661a23b46795669829cb90db314498b71361b6384a50b925433cab1d207f34c629421d23845b93e0c532c708db1aa23c4f8930e510228cb31563a4a937c1a25b8ad1522743a4709be19233c748d534c768678c313a21c468d51da2ac3b4d31d22fc990db16e344538bf15a3144189f0c537cb92bc314569261644286f2da5cc468811be598ab1362bc5f89f16e284708e917228c5e8d31920e52645e8c933c384971b65a85a8d312e2ac418db1da264528599ca1a66a8698509be35437cc318a21c6d97a3a43a45789d0af34c5e8ed2a42f4658a31563b46a8db16e2fc9f0d51d25384a8d30df1fc4b8c318a36c4f9725d84f85c9da1aab28ad0bb0bb27ccf0ad15e4088f152394136408b91763b4930cf30c30c5c8a30d3204468ed1aa2dc2e4a727431659c4c9726881fcb39a233c538a12accd0c91ca152394931323b43f8b510a2443b8bf16e13e14e528af16e1262bc5f88122c20c9917a6887687683e2dc5187716a2b45e8e52ac2a472986126708498419c26285393a17230c4c9761422f43f8e911e254418ad1a224c5a9a637cc10518a5182254d111e17e498830ad17a6985e98617a2b4db09332c32c6098a2ec2fc5a9d21ca274578ed12a2ec5a86598a102748c31a65985e87680a97e438478e60963285f13e04b1945faee204618b315e2d4a90ad0e916a5496b102156628df14a23c388bd18633c6991a384c7))
(br 113
(k 9 21 0xc70ad32c5097e1d22b40fa6c96e2ec2f4cf0a710e508438971aa33ca30d91ca448608e52fc2ec4393e344c907293e3045d86a96617e498b50c916a11e5487316627ccf0cf2dc314438b51ca3b46f92a16a2ec3e8b7224314d134c34c768bd11a2b4538b30c93647283e96a37c5f9560d319e3b45e90614234c689463a425c2d4d91aa3b4478d31a2648364d512a1425e8699da37c870c51522545e8c927c3146c8b52b43646a8cb17a7285198e4d85f9b60ed13e28cd314e37c728728c531c304b115a2f42b4628e517a5c4508cb1562c4bf0b586f0fa22ce51a6648508b71623247496a10a6d94a16a24c2144382348b0ce658931a26385f97a2845886589708b3445f8a91662d4508d537c22c5a9561be14a5f8b72ce26c3a8a9192699720ab3645a85b8a33046786a9a61262d46997e29ce12a4b18b52ea3146a86f90e23c458bf0d525c3a47f16e29c2f4598a90e92942fca70df2ac2f4993942d4cf0379ca2845e8df0b533cc102a4951622e4df182162678428632dc3f93a11e2844e8970b9354628a716e36c7697610624c5e98e384c3)
(br 111
(br 116
(k 0 0 0x0)
(br 95
(k 7 16 0x648419aa12a18a528d536c21c7d09b14e6885e8a52dc23cc30b71223449309112611e548e12cc22c658e10790fa344b114a1ca598bb1da558c7354728c911e12a5e8c50c924c6685595e0e52accb0bd18a254870bd1c2638a305e956354d10db1925d9121763b422ca71962a4528529462dc214489562d42245d9061da618cd08b146294c70bb34cb9)
(k 9 25 0x618ab16e2d4ed28cc91aa384354ab0e131c5a8a919a34cb902f9725d85b8d324c2e41f4709aa4f8cf1b61aa2ec354c30ed1aa36c6c8f2294354294b934c2949d18e33c5a98a15231c438af1423343944e8b919a2f497093294558284ab17231c314a52c433c5897618e13a438bb1421d425cdb2342e4508e11da314668db15631c6793e6584087d1aa19e354af1a61aa558648b117627c558d52e428ccd0e131c628588cb1023245d8cd1aa27ca134436427ce11922ec5585d8a310e1925884e8b12f4638ab1aa6885285d92627c6388713a2ac3144e9221567299615e334648a33b4324cf0e11a63b4db224364618c716a2dc2e4bd19e2ce3942446197a33c4999617a284d119a18a5285e85e98a2f8db0c3172186244529563346d9da0ab3b4d325417a6286c9aa34c668ed15636c7285287512234c638ed19a3644f8cf1b6658678891b6708488a917221c354ab1b23344a8c516e689060c32e45d8af0bd10e162618db1c2394cb0651722ecab0a127c36ccd0cd1b6254930e131c196559b214224c6d8a513e2a45d8b9156768328bb0c31fc6d8d931432c618e133c27c354ab0ca3943a8cf18a31cd123c2c432cc50db32436cd30a1364152be8d530c3147696e162558c70ab112678478af06599a558a910624c6488d3442c45b8c93843246d96a4d8528578a90e62ec5299627c708d50db2d45e8ab19a1b66c86a8db24c2047098e16a36c9516e1aa31cd10d91a22345e89516a3346a99e176142668af3b4324688d916a2ec19cab14a31c3649f2e4a70d90a33847684897a0e133c498bb2243345c942394284659620c72c4708ed17a1aa418e52ac2f47096e0fa2d46686a94223c6c8b918e2c45b9860831e42e4a30fa27c5d8c71672d45898a1860cf16e3c8a30ee5b43799a34c5d8a736cb3)))
(br 109
(k 8 24 0x39432cb699a0f224c419da3a43347294a22c0d52dc1fcc33946387294e1ca3788719e22c74ac613e1d2638b71822a43988b0fe3b46697219a5786592623c1b8510921b4af0af2143f89913e16e728658ad3643a4910cd22c2742bccf1662e46f08913a2e427ca510a2cc4986696e19a395630b330c5b0a5172518428a31b22e47489f20ce107298a3445c8b70e52cc334af0e91823144389315e769a60e133c2bce919a0ee294438cb3b42ecc50ed2543b4d50af2dc364a72341c2668b718633c528a718a364698d10cb15a314e50a72ec608d509b085304698d514e768628ed2c44a84d8bb95e384e925c3145d86997a1d4578ad14a18a2bcc114e18a384c70ed254bf0e119e2fc4b8951aa3a4c9)
(br 105
(k 8 24 0x31c5789719e0af2a44b8951722acd50d520c3146393211e4f831cc51a25f8558cd32c1966294a748b716615211e4989f1b21b216e5087311e24c4b8af13e678a308f3443446c90e0d12245994a7086284f9461dc6088b10e3a410a6085e9466784290210a314ad0c524c0ea1957723c3a4244ad18a4a84788730c1dc2f495192234438c52ac18ab48cd1822ac2f49110a2bca50488d92b45484894221c558810ad324324850ad2fc194609461824687495e4b8678ad0cf26c4387119624c304ab1162fcc73b432c6c98a21c748629562644a85693e18e4585e95e23c2f4930c128c618bf3b430c5999a38417e608e11b222c668c533c24c578bd18e688668ab112384d50852dc648fe0e915e5287698623c5989f1722ac6c8d10ed32c5e8b399e3245a8608e91962d4598ee19e2fc870bf172314658bd1062ccd516e5d8e5)
(br 103
(k 8 23 0x15a768438559922c4418931aa234e1364518bf1d226c2143b4d91a23a43b44289f18a5085b8852fc1427697a254c10ab16616e2ac598d11822642acb126c32c5f8d912622c730b121ce50ed17e5d87098e20ce910a22c6a8459961425d8c517a1e43a4971662347086298229c384c70c7274558d92bc3a45e8ed156274358e12ce3643a8ad0ad3942847090614e394769461d2588749760cb2a4bf0e5314c316d0a929c648931ca09b264325693a426c6c8d50a93a4710a727c39470902136364b70ad1622fc6a8d91d2418538bf1b24a85b8e92cc284a31766686c8b309915a2846a9862fc428c118a2f4398c719a324b5)
(br 101
(k 8 22 0x3849d11e2f44f8931623145b88917e2ec5388b16a354438ed05888d13e5c8ad11e1566289b0e9334538b716a1d2618c93643442b46a99a17c4389b09716e12e668830ee3b45686f2da6184184c8e91864b95e1862f45b88f14a354b505e9863b4578d52243544d84489b1aa344a507d14a19c4a9021522b49d126334a10891a22bc4388b15230cc903b4a530c5089516e5f85b8cd1d223c648ed15e3545f9567283646a8a73345e8b70d923c4986c9122fc364ed09d1562bc4d88b0ab1366a8890a112e4384b932324e506c9c25c8669763f8ab3343a4af136294328d115a23c458768ad1a25f8c50cd1364987296e1da5c8668669563b45f8a51262b46a91a1b23a4970669d22bc9f0e90b72e4688e521c08b24ce915e2dcb517a384c7)
(k 9 28 0x558608e524c304b311e25c394a3152234568b90ce21cbf0bf2f42fca715612e17e508a917231420c9f1562643b88d1666a89d38416e728d53340b5304568871725f8cd1aa578bb05583e94e3545a89516625c458af10e2644e9ca2e4c90b715e384528b91022745588f1826882e4b51c23246089d17a314334d50c90b52cce50e50b316a354318830b65cc5087d3348f0c519a488a909f28c3348d0cd1ca314548b11aa578648d115e4b8628e119217c5c8689424385795618a2bc1c2498a114e25c529823445c8870d1334354669761764c97e748728c5176334468d11c2324d9085126664324e50d91aa25c34424c6c936668709462341ccbf0e51a22a43648317e254709425b86694a1464e828cd90d9324708a517e264ab09317a0650b72b4c917227cd917e3146a85b8e91223045183797229ccd0d505c9aa2b4d917e2dc2a4e114a2f4a10c11c24696617e1ca62866972182354488c528c3a45c91e1aa314b31b21aa304328850cd3a4489361ca364930cd1463a4628a51ca364890e906a9d2668d92341d22cccd1ca364a104d99a3946c96e5786085984994229cb585b9a2254cd18a364314e515a5d9da0d9314568bf19a0bf394c91aa0bd2b44e86f1265f4428409461b26a86c8bd25c5b85b9821562dc608b11fc364b90c123c2bc6083e96e29c5f8d52cce10bd0c92bc394c51c21b26a829cd91aa2d48f17e7486a85f8c515a334e522c364304e52ec166294234548851926a86a946668b93b4c30d51a20b73346a82e48d364428688a31862346c95e3045e8304d91ca559da0d52fc488768a9334598729861ca4386c94e19a5d84984895e47846916304234b90af274e906c9d2344668c125c2a4618c11722fc6296a384c7)))))))))),
(br 118
(br 100
(k 8 19 0x6986f902214b31521aa408651ac548d910a1e5716441525b8d51c633c910729aa37cc88d31c65085b97a1b237c698c32b437c6996235c931a616e5988f1862c4b78e319a1b48b0d91aa116598a91c633c4785999a34c9b0cd12e38c599721ca558669d216e2cc4b8df0ab33c19e5094e2c42cc890ab23c38c850ab2bc2dc559161a6738678d31ce5684b8a73a4c10b70c35bc408c10e92ac4f88d12e3145f89b1b22ccbb1a21823345e87294210e6c85b9262e4e1)
(br 112
(k 6 19 0x19a4c9824288713e1d4408b311a182658930ab126728609720e6274214c1196448658931ca528428cf13a2cca90c10a73345497a16633c668d111a2ec4e8cb244334a1021cad2cc33cb908d2ec4d88914224cd9)
(br 107
(k 6 14 0x1424699636c7485993223c4a8c70ad34430c6993a14633421cd313e588c50e51a237c7489d1621666394a13a3944887295e284468c519a5c8cf)
(br 102
(k 7 18 0x18627428c8515e39c7185b8c126c304718c329c38c689323647484d8b11b65b4930c11b63446296f12a2c4bb0c718a1b65c8951aa394618a71a22ec7191a0de2e4408bb0bd3046c8912cc176748b30b310a6d8b90e924c6f8c714e38c6892e1762cc618e912a13a6d86c8c31d2488609a238c8305e8c123c628a70e6254728e334c1d2578b914e2cc354c30a724c728608bb34ca1)
(k 9 29 0x7486f8d504d8e63a44e8d50d2529821567186f95218a4c8569b215e3a4658db12a36471899152418b10df0cb354748d915a36c678a918a4885185e956136588bb12a1c66285e8b10bd31c498c52b42ec608ad173314639a526425425ce90e937c478c11622ac6785898e528428c529c25c629651162541e83c89b2145d9521762945e8d92bc729a60cb34c12e6585191e2a4448a715a3146a98226c304568b115224cc70c12bce706986d94a608bd0e736434ca70a912e5686993e1ce4e82b4971b639c9b0d31b231c791aa3944a8df0e32ac39c6f8d31ca2f46c95e0cb1aa37cc50f62745e8c712a2b45b9624382ace70832bc6d87117a24c6c8579762c4348a910e26c528ad13e394d10cb0cf1262dcd917628c598b99d21a6548ab0d934424d690e639c2542acb126c39ce30df2d23946c91218a3446c95e5f8568bf0d92c4748c51aa2cc728c10e50b124cab097244688638d339c34c528cf166304729521d23046c8db1c65791a182304d52e233c3b8931d25b8df1b62044a84a9661b2234568609b637c488e52ec538608678db1be2ec911025589d0df38c26c6a8cb21c5486c8df2c4394bd0729aa274548951662ec718cb2fc1b24b8cb17e10e588b395212e5e85592a394224850c1176539a61c62fcd10db12e1ec5b8d110e37c728bf1a629c748d92bc15a608d11627394212e1226f83a9aa2f4688931ca1be36caf15233c284498df19e1d4589b21d2638548d91ca4a8678b12742f4498d52b43644b8a314a38c4c8950b1116196558e937c364c707139424c658a51c61cc5388b1624e86c9420b2678519525f8488c71aa364748ab16615e608749523446d91a1be3944698a5c82acdf0df15a638d51a21a27287297a1ca2f4b91d215a244418e71b62ec528e915e3445388917a508548e533cc3)))))
(br 116
(br 112
(k 5 13 0x34c668bb2ec3f8a912a2844488f1367382accd08f34cb70cd22c4e89f04794a2e4a7)
(br 98
(k 7 17 0x31c588e31362946d8d30e732c32ce50d31ce4186a8588d531ca309d15611a5c8910b920c588a52dc2dc2dce31ce354c3024c8d10a6985e9aa3946589b18639ca7156668a311a1066c8c712219a4d8d31ce2d4588d50e71a65293e1ca28c488d11aa1aa698c398e5f8558cb15a24c428b11ce1a65f84e8b118e2b49f1861865387297a57811a458953acc9)
(br 102
(k 7 23 0xe51ce2dc6c87f15a2ec5a88f09a11a4f860aca5ccb387510a1a42ec5788319e2a45c8d114215e4497a1562744f84e9a23645d8a112613e2dc4a9792f4cb0b5354354c704493617a658eb11a2ac6a84095a2dc2b45b90619e4984f97231c990af09933c33cb709b2ac2ecb511a648e3)
(br 86
(k 7 17 0xcf17631c2ec4996a19e6d87597a38c618378932fc34c5f8cf1ce35c7194a18639c38caf1522f45a90614a2f45a8e33940f223caf1ce2f4a70af324c7234db1ce3244e8eb0c71fc29cd30e72c425c9b0db2d45d8639ca34431cd93042d46c8e51521525e9721a6394458eb16a30c5d8678e5344548639b236c36c9b0e732485)
(k 9 29 0xe51362ac4d8c92f4618a9182284488d329c32429ceb1463046995e1ca182448911325dc658ee2dc1ca658d31a21526797e16e3945f8a11a23247f0e527c478729b21ca27c678bf18223cb909931c204d7063982324e703ac6c8ea594bd1ae588698c319e35cb388f17e1e41e49f0c213eb185e91238c508719222ac5888b0e51b25c8589a2324d50e50bd1522bc6b9d61aa638758e52ac2f46a97639c33c729820eb2bcc90d519e35cb907599e39c6b8c11865f8cb07297e32c688c134c850d7186324688609ce35429c588d5192478e30c7394156588c3060afe738a31763946c95e1aa2bc658d711e3645c8b72f418e4b8589d6394478c91ce354cf25412e30ce509717629d7f1022241fc6b97a36c5883f9ce1b21fcb70e534c38c6d86c9ae39c5b8d31022f8378bb354364458d31d63248f0eb0d1304588c3192394658b71526786985d9ca30c6b8db08b1a61fc6d9b24f8174d30bd3ac728689821a65d8a10c15945b8e319132c2ecab2fca504d92e12eb78a512a1ca718e71d624439cc10b72c41823f8bb31c2dc738d50e731c5d8c317a18e7191e0d31aa638459d630c294699b23946893e0e731c7185e982364af0af1d6304c906393e5c8db2d42bc698b913e2dc3acb28910f26d85c982344304bf0eb07b34cd70758c133c5e9121d6618759921262d45094a16a6585e88f18634c6d8650fe2a44c9b216a364699aa38c2dc5e8c118614e648d11261a2518ab0ab3546c9ca16a7386786b14e38c6b89f0b130c30cd913214e6a8ab1123941625a9ce1ce5f98e468688a11c62e46d84f9aa34c6c8b11ce17e608af1ae0a53045c8a91ca34ccf0d715e34cc71921763ac5585c98e2bc738d31b24c839cc71762bc6585799234c6d96a0cb3946984d8cb1a639cd90b911e638c92dc9d)))))
(br 114
(br 108
(k 7 19 0x3f8a516e628e31b630c6b8618b7126bf8e72d430c5b8e72cc32c5b95214a16e35cb5146314488a95b42948b0d1192508354b51863247399e1ae30c4d891132324508c51ce4686d8b72e436c5b8b91c239cad0a31c635c5b8c92f435c4b8d515a2dc508628bd2d47393e1861425b86a96a304284738c326c28c4d97a16e26ca90e723439cc50b732cbf)
(br 103
(k 6 18 0x529166589912626c2cca315614a344c312a15a6d86d91a186448eb0cd2dc5f85985f8b513e264a518621c688ad1ae334759521966a824cbf0a932cb28db1122b46f982126284558bf166204c9)
(br 106
(k 7 18 0x5b85b8e11d6b18e30a51426d86d8a12ac38c9f0bb25431cd1142608509962d4638559b62145d8609a21c24f85a8c129c759260c124cbc97317629c6d8810d225cbd07194224c6d8bb1d63445e8e12b4334608d112a2ec759321ae36c5f8c10d738421c6f87f11a384ab0cb2944f8eb1a24485585f9423444a899324284224708fe5943b8e31b625c6b83a97617e5b83bade1764c8ad19a1c624c5d93e2f4b9)
(k 9 24 0xdf2cc6d85f96e384122558990db2bc5b99635ca912e3ac1ce2ac5099621c4f8df0db30c2146d9c231c718719ae3acad0e70e71c22ec6d8b7274468c71c625c38cbf0a911229cab0cb2bc7598a0c338c6b8db0af3141ce488ab14236c578d732c32c718a926c7596a16e3845944e98635c384638d72fc2dc28cd724c38c7095a3acb90569c21666d86595615a7387098e0de5b8378ad2d432c970a319636c638b71561c25987185b9c2c78718e12b4508eb1fc093254558b7172708e312e5f85b8c329c3846590237cc10ad09937c4e88904d9c6638e107095a36c2b4b935c36cb50c727c39ca91661b620c558e71522d46f95e1ce38c2e4d730c2ac6b8b313a1ce569960b937c638c32fc7594a11a4988332c348b31ae1fc408eb0b31ae39ca91c61ce4386595e10232c7192a0c130c890b72e438c6b90a1c62149f0cb1d630c719321b635ca10c31822dc419691522244088d0b724c509c26685284993235c3788909d1be2cc529c20eb264790e12d43a88114232c30c8d0299662bc509ce6884c8718bb31411a284db18a1ce638709723ac31ca30bb24cad0a325c5a8528398e31523ac408cd122508599b61265f8c532c2d42ccdb18a172638a91c62fcb70db1c210e658e70db2dc39cc70e728c142658ad25c32ca7304bd029cab1525fccb0c52bc5f85d8d11522ac718e71c2508b913e16a314548a51a22ec708b91d638c5f93a1962fc32caf1d62e4710578c55a4bb8e31c224c758c317e2e44fad62144082fc708c30f25c8932c2234398578d117e4b8a9097294539be30e1a44097a11a5985385397a37cc10b3334c9))))
(br 112
(k 9 27 0x5387f19e7584f8950cb29c6d9be314428d91760bd14e2ec629d60b53ac628621761d6598db1062187588917636c628e675922598d71961dc6796f1b62ec7f0c21b4b284f83396633c6d88d1766f8850a51761922ecad0f62842a96917a1765c9b2ba8810558310862cc6d96919e21433cd95d44d8bd16e2c46b9521762e4628a90e717e2dcb31561764999914e2c471885086518478cf17e3142546a8c51ce33c6b8b724432c5e97614a37ca30d518a33c418d70e61666f8db10a1966c8ce1962fc37ccf1ce2f45187317635c2a9521be2a42846c92a39c528c51763247f0c91b6364b558c2b46785b94216e33c7193e36433c930e31aa4a8428d91964782a4cf1c6194468d921c6d8438db1624484d8ad1aa2fcbd0a515a5d9a616e14a2c45b87f3545f85f9222345c86997a196548678950891065c8d31323245f8b70db19e364850ab21c32c6991a6f837c9f14233c5c8ab1867582fce313e5185b8d71ce5d8254509a63646d96a1d6628f217608537cb115a36c508c917a2a45a84785b8bd2246a85499e698c50d338c2a433cb315a27c648bb18a35c5e9b21963245e8ad10223c6a8b518a7591619e2b45a8d70eb30c2cc29cad3542c4a90ab12a21c29cad17239ccb0659be2e45a8851562446189b32437cdb0d91ce29c4d8eb3145d8d32742ec2a4bf0e716a5685c92a2f44d85f8b31861dcb29aa37c2943b8d50d52fc294951926784d85287f1a64a8890ea2f4548549162e4598589462ec6f8c32dc38c4c8bb1463545284096e32c3289d314c10b70cf2ac588db0d236436c5b97a234304bb09b27430ca316a14e5482ecd92b42546f8b732c2dc8102b4cf2ac5e8679862345189b284718c533435c3549d2ea1462c5631775a4b385fb020ce22d6f0df1cc37c5b0df2a43687f0df17e2a4951221be5a86f95a214224bb0b09be6986997a2946189b18a334d1)
(br 108
(k 9 29 0xeb1ae2b4469a12cab48610991262dc6b8bf106324438ad37c518bb1521d66d87592a19a3acc506889918a7590a658c719e35c598b111e36c618b909908d2e4568871221725f8c91ae6f8668438aa254678d717e7584a8993147f16635c718c918a30c5f8b10c2086354658e313e35c6792231c264628d10d530c6d8e32140d0b118633c428508b1172254569be38c3f8c707c2e4354a11063ac438cf17e1226b86b8d538c234568cf1ae3f85698a31c310d719a1d46d8a11725b86f8cb18e5283ac6b89f6dccf8852ec3149758c2b4548719422fc23c7190a1865d8718eb27c38c30ca91763ac8d0e31d64c84f89914a284b70b718e38c830c50c51be6a8650c335c3accf0c536c4185f96e17e718d125c3546f8759962dc618db1c63247f0e31ae3545f8b928c1ae758c71aa30c5f9363381ec4a9d63146b8b719e36c488830b916e21c618bf1621b6508ad1a211225c529921962fc618b335cdf0c51ae37c588d51b6718cd22c2c4468d710638c7585690e1d6428c90db1c63ac639321226287589918a36c930c511a2b46892e1d638c648d72243ac6d8e318e2dc6b8619a233ca10c516e344568db1124785d8b717e31c6b8c31624d86b8e314231c5d8970a12e435ceb186528718cb18a23c688bb18e30c951e417e334cb1862dc648d712e2e4628d110636c518628c88cf30c4a85f9622842c4b915a32c2fc5c8cb21c2fc6b9461ae2c4a51b6344df0bf1d60e24b856946284689c64e8518e315a1c65b8c50b735c528678d11aa4b83acad3245c8c32f41c63ac678cb1ae36c9d2c65a87189f1a22dc508931722b4678db34c2dc688d517a324658cf1b630c448b91be608e7)
(br 106
(k 8 20 0xbd39c244db13a204658d718e334244df1861c4b308131458c4097a126488698b31265584089318a5685596a15a214c30a719a31c6291218e2eca53ac1662eceb09337cc90759661664d85992a1864f86d98e1ce628758e72ac1926f8eb29417a7595a1ce5f93216635c4a89d17a0eb2ccdf1b62dc538e70df324a13ac668bb1962ac5f8c71a629c4a8db0b318a2fc2c8950bf2ecdf1061be26c6289314e738b72c40cd29ceb0a712621c558891427385d8bd204468c70a71be4b87397e1ce6289b30439c6f99e0c93ac678c70e72fc3acbb0e72c43acbd0c72b4294388b31123246d96a13a31cc31966886f8b510e1422cc4d8b514e32462881304294559a632c5e8ad38c1763344188b0852c43c88111a14e508d117e6f8751ae2b4608db17a24cb9)
(br 104
(k 8 27 0x16a31c698bf18a35c6599a1625a88317e16c348e3116594e35a4ab17e5945497718a1945d88b2bc32c851b61562e4cf0af2642bcad0cf1dc3348d1ae24405a578cd2ca2446b9426f85f92615e166428b517e2043a84c92a3144988d3ac3ac2e4b78b89d60aa4488137c6b8e30bb13e468cf13630c3acbf12a648324ad1062a44689516a314588bf0eb33c4f8719b62ac6b8cb2940a31a62ec3a93e294628651322845a85197e33c609d61d6668cb11215a304b28c3116244438bb1a6234628cd36c478d72f41fc32c4d99a214478bd1222841c45282748108119e52b263345e8a90fe1224988d106284a30ab2540cb2fca515628c448cd0992445e9822c4e7)
(br 102
(k 7 17 0x5b850946156204b1186176314cb0cb25412a6592214612e4e8c31a6244a90bb3144485116e2ac2e86929c2ecb117a17a5098219e26c468651122c44f8bd15230c42992738db067966156658598e70b332c2aca917234cb1058966234890e7196244448a91d433c990cf3246b9be1962e45d8db0a725435c8d11e1724b85393e1ae5086789b1b624c4f8ab10e23cb50d71b65986d95a1666186198a758e3)
(br 100
(k 8 19 0x16e2f45a9c65d41a671916274448af0cb0db12e5e89d14a1ae629d61525f8538cb17a2145f85e96e19e488b315e224759821d65d86b8bd16e2fc628cf26438cc331489294548bb0b136c6182947313a5084491a2d45b84f8b516e6b8618b73125946988d12235c8104513e1b421cbb09711e2ec3698a0da4488116a5c84797110236c4999e1b615eb28d719e2dc698b11522e46195a1862b46d8a91762e4830a909d36c568811162c45d8b929c2dc618c52fcdf0ad0569a65789515224c32873162224488cb0549962bc5f9d615e5b8254a71222d4658b71422644089315e2fc5e889304e7)
(k 9 30 0xa30b92b4e31762c465814a4f99608732c5f8a91462ac5987f2c45b8bb1262b43a85c98e6f81165c89d14a2244d88f38c639861c631c6f8a933c172698c71be6b82544d9a60fe224ad14615a6785a8af38c538b11662fc5c8c30e735c6597a0b72f4699b616e2ec5389d15e37c598c717e33c658d71b62b4990519ae36c678cb0cf1b64787385c99624c5f86f94a142718c71561c6618db2d427c22cb51ae36c618a5156264a905085499e35c224b50952bccb09d23c32c8d0cb2e4528850a113e30c6d8951c6196538a517e1965c9be19e32c619461b62fc658a312626c6b8d32b4b10ad0cf14e2fce715238c204c709716a29cb587192a1b45699614631c870a71c6348539262ac0fe6597236c36c6590a1b65785f8cb1a615a6d9321965997a75828ce70e32b4458a71262ac5889505089938c5788f1261dc5389939c4d8bd2544385e8b52c45188915614a5688d30c368eb0b50b13ac468971562245099e17a598758a11262ac5b8a51ce5f8508a70a32dc254bd15a2a4758bf19e2c4449a615e1ce29c4d96d11a2bc4a9c61c62bccf0e72d433ca10ad34c49833ceb2f4558b332c15a718c7186274698ab1123ac599b60bf31c6187199633cb905088f2f44d8ad1662e45f8c31965d8df30429431c21c658bb304e71261a62fc990c12ac34cb10e735c35c910e736c32c0f254891162254db1a635cdf0cb1b65b87189f13a2bc488791be5c839c5f85b8b92c4499be35c518af176224558a51c661831ce723439c5b8a31962bc6d8d32f42b439cdf0952c422ca310a34c558e304b9a631c7397a1be618c13acc5)))))))))),
(br 117
(br 99
(k 7 27 0x12638c4b95f0fa34c2ec9915e1a639c9f1725e8b711e3a4648b31521962f4418a919235c478b31722bcb10b91525385499e1c62c46b8e915633c548b31924685688d30c37c568bd1ce2a46494a0af2b4508bb11229c224df12a2cc549a215a38c6f8931662ac448a914e3a438cb7314708ed0a50e9284558489261564d86493e32c5e8e11521522ec8312e1763a4a70e9264116509123b4d5)
(br 101
(k 8 21 0x37c7693e568e31be2f4768b309b19e37c7693e4385c8ee0e12b476aca5c8b117a3b42bc990df3042f4768ae1dc2c4a91924a85c8b115a12a5e8ed24c33ce907193e2bc7691a0b92346f8ed35c1ae3e8610de264b28953342f46f84a99e34c7692e12e15a4398617a3a460c4a99a35c6f94e0cd1326c8ad17225c468930ad27c718a91ae15a334bb0d917235c670d933c3a4a10a71b221c698971c2224548a12ccb709f1b22b4324bb10619a324b317a1123785e8891ec27c4a92615a3348b0bd28413a5b8ad13e244a91da6a84c8cf0d52ec608b717e146224a715a30c24c4589f0fa3246b95211633c870a923ce7)
(k 9 24 0x19e3044f8cd15a1ae628629be19a598668d319e4b86089f3543146a8cf2ac5d4679763b42b46b8e119a3441d4ab09536c7697e1be10e28ccf1ae27c5986089536c274e90c52ecb72844d9925bc2e57512e2ea6a89b0ba96e23c5c8ce2c41e4cf0c511a294d70cf2542dc4a93e3157512e33c1e4b71752ac618b90bb15625cad0cf1ae588ba9362ea4fb561aa2ea5b8db15633c618861aa33c588d708f0b335c418cf1aa234790d526c3549f09f254550c515a354618cd1723446d8cf12a2c46491619a2cc4d8e11c62b46a83d98a2ac648b91b630c688cf2741c633c6b8c914228c4b96e16e5697e3b4d90cd0a51861ec4f8b933c6f89b09b2046d8c90910c533c6f9c60e12dc6f8e314a324b309f2c42846289f14620c598df13636c4b84a9762c4699ae3442cc294bb192304708d3354769260cd3144d8831a627c5f8e31b61b235ce91463b4708b916237c548c11a2354a70e11c634c6c8db11e2fc2346c8b698234c4c8bf0e922c5d9ae17e4389b0d92b42345698615a6885294e1ae598678c112a2dc594589c22ec438ad10230c698d91663a43648f156628c91da08114a628b31a23245b83b9a6264608358951a221ca70c1156294931da6a95e1a2538db28c4c887152244648cd17512e6a89d1820db19a539361aa568649a61aa498b90d50d13a4608a915a364698b91924f8689731d21326a86d8de2442cc8d106364648b39a615a3a8ab1622945c8748d91922c44398a578579c6146364748db1523247189115a34cbf0a115638c748c51663326a8b10772a42ec8d172324df1da5e85d8538db2f428c678bd15617e438698a322c4f88934422468922176668c30a517a5c85c8c1116244478c32a41a2608d31aa2dc5c8cd0f230c6793a2b435c678bb18625c5798a19e3146b8d110236c930d10a32f46a8c515617c498bf1be2b49b0c310630456962324e7)))
(br 115
(br 111
(k 7 16 0x1b46d8a50e931c3846d9261766a85d8db1d23d8cf0d517a3847492e1d22c4810b11b6384891612e42445885a952384668589721363849f32c2f42e4a71123a429c951262e25685d90623c4d8cb34c2a45c8d31c23542a4bf17a264568e921c32c6a89913e294498891b62ec678e928c12a2f85c8f631c6785e8b125c458458cb18a408588e926cc3)
(k 9 27 0x9f13e2a48b344518d50bb384498e30b39a222c628e31761c25497e14e2fc708d71c6488688e31763e8718e123c24c6a8e11c61f44e96e1261266a8e1093314538870d71a24f8499221167186b9d2578344bf14a3b45e89711e2d47486a94e314709561c63a46b89f1563b46890a1d25882bce311e1ae25cbd1566185188b1023443b4ab1522545385393a1463284e96216229c2588727c618d70d72d4cb0549c23144b8871562c4768bd142568c93041d24d85499629c448911422c432c3d9a215e2e4bb0d109f32c538b115a314678bb2ac7184c8549962c4718bd16e618c93340a5304649da1dc498648a759410e608a31922bce30cf0a32b4648c118624c539021863245c8a11264a8649161aa264528ed1c621c459761c63b4ab0c91721b4508952dc2bc284bb1924f85584a96e3544d8ad0ab23c408b918628cbd0cb14a5c46489114e11e5787b0af24c3c8870cb14e559a21da2044a85697a2dc748569aa30c678c91723449734c354354991da22c688c917a192508c51561a24b834cbd2444e8b11526d8b0821c8128c4987d0a907d264518b117a6085f94218236c9f081192344658db29c15e498cb1b64782e4a31964d85186d996384688b11721b49d0cb14659c8b0cb1c236c589560d232c648b1156192478619321824f8db0db2f4890c319a36c36ccb0cb26c5e8d11924b86494a146294478ab112344648b133ce5030c951a22ac6d8619262ecb10419825e8e10548a120c6d8911122ece30e11ec7685fce91c61d25087194a214418bd2fc2c42c4c10b50af254629610f622c3a9d21a24887497e3946d8e123c30c698a112e3a430c5b9621425585596a568204e310624c5d9361822d4b085896e122438bb06d2ac4f8ad0b526c70996324c7))
(br 113
(k 9 30 0x2f45b8a91be3546c8cb1b615637c768569aa3364986a8c7244344970d51827486f8b518e2f44b9061566d9361d21666391a1ca1065583c8ab244394e90a72b412e628df1aa5194a1562a4354df0ad31c294970a528c748508cb102174568931be22c3988d394538db21c2ac244b714e708508d10cb2ac628ba8e513a36c5388331c4588d1c24f86289f16e18a708ab1b61cc608872ec31c5189f16637c458e116a678568e11da2f46a8db14616e20c568751520e2708a10b53a4284870a333c234db304354cb0a119636c5a9ca11a284bb0e11ca4f8ab1b257828422cdf12e2cc4e8b717a728c51825c44886b09f32c2acb895a1be25c4f8831c22acbb0609da37c4b8e50c72f4628b71563848717f29c394638ed36cb90a10df21c5189714e126284628e926432c2cc912dc2645a9023b421c6f8e91da1ec72956126364af0c51465ac558e51be2444094a0c521cbb0a516a20cb58ed1be1be5e85d9562dcb90d936c16a629c216a384cf2fc488b514a2144e89f1b64188113216a2748f0f621c27c4e8990f621c31caf1e42d45e96617a5c83b8b525c3b49b1120e52145789d13229c5295612e37cbf1c233c6885e8b9182136438a51a223c6d8e124c214c509f32cc30cf1be35420c448931a23b4a50d51a2558769761c24f81d4a50a52cc5589f1766283588714a2fcb91ca698c90e91be14a37cb71aa2646184c97e1ca3646993a16e5c86a9121aa294a30df2ec1b2518bb1aa1765b98a17e2cc3a48b0a513e3586192215e688749361225d8728c7284bd19233cd7)
(br 111
(br 105
(k 7 21 0x519a2314b10812cc1ccb70d52ac2c4bb0e518a4c86290618a528589da324bd19e29c4f887136628bd19221c6a85897235c36cb70db3843846d94e30c30c8f08f1664d8769561b6394811d215a3844389f11e3a45c99e11e6890a1d23445589f10e334618b71b60ca6287099e354930d11ca28c668b11b63846486896e13e2ac5b9660ca628e91725082f4a119a344648b10ed21c2ac9317e2e4cb)
(k 9 24 0x6485d8bf1d236464aea1b2b18748e161c7282fc6189b3943946d82d09215cc3975106219930cb1a22a8e91c24b8528c916a24c568528d92fc294bd19619232c748d125c618c50c52ed690e50e519235c7092e0c4b78891261863245a8cd1c22a824c61ac22ec538ce1b2528344344b71b6384648f630d6307b1ae384568c51b630c6485d1e4749021b62fc688b50db24c2c4c50d12f4648499760f225cc31d24782b4bf13635c648c314227c32c6c8284d935c6889f1b62dc618e91923857531c8d19635c4489f142067334db0d73643b4a50a12dc2dce10a12f43346582f97e30cb10d71962c66d8e51c2314730548e117e6d8d911229c8f1d219a18a2dc488851866d8d914a29c6b8e91c2408658bd1425d8ba8a11d2384c72cc3a4db1d22fc670671f40cec59c217e398549420338b73357517e2d4430d11b22a4598cb1c23a49b0a917a5a4398d921c3a4a51da1b2618891461b232c27cb50cd2f4568659662941547097e17a5b85f9da1b26185f9b631c74ac6162384538d90b12cc344bf1b6122768244d11663b43497a0d12f47096e2b46385f94a17e618e91e42dc588cb3942f4749765583c8768b130c58cd92ea32427c5e8b118e324cb1c2146538358e119630c8313210623c618a514e3247089919c122628a50b5154768e12cc18a50883166204e50529b22dc7089916a27c658c31022a4729562ecb90ad1922ec6d86c9a23146186c9721b63647088d2cc32430cb5172658e933c2ac6d8d9192192548bd0e513e13e538e10f62643b8c92e426ccf18a0d91e45f86799a36c6b9661265d9aa1662ec6c8cb0588f232c4c8cf18e17a314d90de618db1a23342f46589318e34412c8f0b930c30cb316e36cbf19213e1b26185e8cd32c688b71926b85f8cb1a23245b8b397627c678cd0a12b4e10d9132344628a51862b4668618cb2f4649061b230c294bd16e1c2638cf08715a27c709a236c669563a48b))
(br 109
(k 8 22 0x18a3a4708d51a23245c9a6274314e92fc6987499e0b310a699da18a5c85c9aa2f43a4d70ed23c4a8c93041aa768a317a2c4548e11563246799a1da3545e87b29c1d2558b917a24c648bf36434411a768e93046b87099a1da2fcab0699d2678c914e364af0549d20af304699da334628d72ec3647087099a2ec4e8d52dc334768a915e2043e8bb0e12dc598c113261857c4383992235c254af0752145d8c93a44d8c31c2638668d718611e5189718a384418ab12a1ae264618d52e435c9f0b917a384659121562a45c8d517a4d8668e12c428c558d51961725486a97a16e4e85891225c6094209d32c5e8af10a598708d71862ac638d529ce5)
(br 107
(k 8 27 0x631ca30432ce11220a132c608991922fc8703844592a284cb0e528c570708bd394598c7122192768658e12e47b099344394658509c22e4648b335457cc71023b4698c117e344599621bc5188311617e2bcd51921b24c84b8be9b222c508cb17e5e8518d92943244c8bd14626ca73a43a4638b31963544e8488bd0b1394a10cb2e4668a51921ca3b4528c91d2354a324c3542c4e11a218e18e53881146076588771262bc4e84e966354e90e932c5c82f4d31ca768c927c3a4364a50ee59414a748b52be4285717e1ca2943948528c418990b911e498b317a1ca65827c851963445e88b1d23842f8c911e608728ed274c303a4af304418930d92742c4970e5294196588c121430c688c10e6214b50812e4648cd1da678708a31822645e8d52ec1d26c89d1463445787b172324698c10cf3841b2749662f45d8d519a5b86c87b1363b428c5c8810c62544e9822f44c88f1aa31cc5)
(br 105
(k 8 21 0x1dc33cd518a1824a97e3446c8cd18a5288b0972dc2fc5b8d60ad33c668c515e354830d1162438498cf1b247833c608af186418589324f84f8d90d92645f8b126c3642ecd518a304a705f0af20c5f86314e23c508b708f2544398e748cb16615e3345b84286696e2343c99e17e4b8870cd2542b4a70851b224cd50ad1662bc204bb1462546c87494e3446494a14a15a5b93e70850827c4887b1943245e8a71cc5195a09732c890e91123145086b14e21cc111615a26c6c8c918a28ccf18626ca10c133c3348516622c4388913e30c6c8bd15e528569321d214a2857719e364194b10bf264578c324c3a4518771124a8528bd18629c4c8cf1823248f04497a304628c91322945d86491e10e32ca114e07a4595607b364748b110e33c498af1562246198e768e5)
(br 103
(k 8 25 0x354568b50d932c3d8609362ec2e4b311a2ac1826394a1b24485c93230c364830d928ced0ed31468829454863112254478933041f44d97e2c45986c84d996204730cb21c2cc32c87162294b509b1a22ac5f8a525c24c658bf0ea25c448659b23444c88314a314c33943645689d12e5842c86c8de13e5085690a15a588a913629414a5d8c312a274588ad304e11920729b23055f176294648d10c9384b70e516a2844c8c71622ec608689362e46a89d1b23146495e15e28464883126314588d916626c4c8b51862e45d8a3334284284c10a90a53944c97e17e3948d1921022642fca916e6684a86a91a2cc5b8cb106324af0af30ce9)
(br 101
(k 8 24 0x768d50bf13a2ac5a88f2be344d90769b2458a719a1b2334364d515629c1aa6c93e14e5786a89511e4886a89d1762fc4a90e15e509c20d93b4b10d11624c8bd0d51da4986382e4459da6c8bf18228c4c89f1622f4538cd26c2840b521c639424988d11e2bc5f8cd0a7152334af8ad2ac4c9ca08d2e620c4384f126638e51021bc3b49b16f33410e4e97e3842fcbd0e129c2fc274bd10e2ec598ed0de384970cd15e4f8728bf13a3b4274c714e2f4ab3a4e917a20c568b52ce19a4e86f1762245087498e19a6c87495621c5f8749a21633a4b98811a22d41f4d91420f6254bf18e7285d9c213a2b4669622645c96e1611363a4578ab11222c3087315a7287299a1b2334950e52f43846c92e1c2498274e516a2f45589f1a24c8769621a22745384e92a2b44b8b50e519a5e89f2a41ca4b8ab28c2f4538af1a22a4c1172618c9)
(k 9 29 0x55818a578ad2ec5588f2ec728b10c62245088f1722dc314ad1562a45386710e5f87288f15615e5d99a274e10c5364364bd1921ca6881565c85c89b24c468384930f6254d9152136608af1a21c2538993946487718a2ecd50c504898a2b45d8a91621ac3188714a5f8a11b23545e8cd192344b30729c21ca6085b9b22c4668b31363245593e0b53645e853982334334558c92bc2f4498e50bd364508af05299a628b110e142344a71c2324b7097156244708d119229c6084d8b512e2ec6889d08f1366299a1a2364649ca0ab1a2668c91425b8468811c2364728c92bcb30e515e244438d108517a394214c50b318a498a305f0f62ccaf334538214e1304334bb0e115e2a45e8509ca29c2f4d1234384628d52b4394b12fce90d10d93a4708384e9304648cd0c1192398608cd29c1d26c8c11c219a628c90c11465c8499521925686487499a3045e9425983a4cd1723446a8c917a3145a92a0cd394890e50c5384648708cd3446c86a94a0cd1c2628c921c27c5596a0c12d4559361a2234950669aa18a608e51c2364649420d53946689113a3646497213e182364a3224af06a9b22ac598b51522145d8770b31522ec688d515629c589d2156274598559723544d9460b33646495a5f9da0ed334688bb1523245a8d90b70ed0e11165b9660be324a305116e4084092e1c23449b0a30b622c890519725586494a7285985585291a23c5a9611360fa4b8b3364708c93a41b27483a4c50b7364e50e123c394cd1da2ec648b91ec3a45c8d11924c85b8ad13e29c5c8af1d221c4589d192609860b49a2768d91722cc498bb1863145b89f0468ed0de2644f85b16a2c4498831565784997e17e2bc508fa2dc618873a46485f8b91aa3044f8a5093344648649861ec20c9b18a162304508c916e559ca384c7)))))))))),
(br 118
(br 100
(k 7 22 0x304cf11e224458931ce31453897584bc8931ae2244c8871ce33ca11c62cc5c8bf12a1a62cc27c539821dc5c8df0df0e734c539365686f8729722ccc305dabe5ac488490ba1c44e96110a2644a8a118638c5f95615e12a5d85784b90a6088715a30c589d214226c5f96b18a2e44884894e2d4588c115a6a8d1)
(br 112
(k 6 11 0x2e4d91462ec30c1eca312e2ace506289732c25cb30e91725784b94613e2b48b0cb18a428b53048712e244af87d18228c3c8951b62fccd)
(k 9 30 0x2b45083f8ad2e23a4358a332c294bf0bf2cc32c990429664a85584d8a92b4264a31625e8529161621462c4bd25cd31aa2742f438c911162c46889715624c34c738e30ea2f4a30933a4344d50ab26435cb931c2c4698ab16635c1f49114a1b6448e90c31425685e94e1d24986991a1a64b85089711631cb90b91a64c8639361662e4a90c7354df0a31be32c39cd10df284528a91d21be6a89f2bc37c638479a60952c439cd332c38c698bf16434cd70a11a628c258a72b46d8638a724419628cd314e38c5c8b11b65585693e25c31c6986999628c4b8ab17236c8b2d435c6588d1c633c5943a9a630c2cc294d31c623c6789d28431c428a51ae5486592227c34ce90d71864a8a70df1ae33c6d8a70da5a897093142558af2ec37c5c89f166224428af0b125c5a8d11d22fc558a711a6299622c5487b13225c4489f11e2ec748cf04b9961464785110e6987394e314294638f22cc27cd10971a229c63ac610a1a6659361965c87195e08739c5983e8e91466988b15e1a6638c519e2ecab1aa37c32c688e31a637c8d0cb13e28c10ec295a224588c51be5a9822c62ec4d8d717e344618b91820f25886887f14e468619521720f6618bf28c32c608b91a24b858cc1172196508911865582846299627c608b11a230c893942bc4a8c514a25c4f8db18e15e698bd0db2e4488d1182126588e309711e34c344c11be35c738c71c64d86d96a17e274718a91a630421c6d8c12bc214304d323c344469621b65a86d9ae5186f85289b3a4718db14630437c51952136304bd0c117a488519ae1d25f9661822646d86098a24c5884c9425d99a0e9294af89319e34432c4887917327c688b111228c728752e44a84f8cf2ec136638bb33427c24c318872e42c4d11665f8e70cd0bf9aa5f8d319e23c5d8891a25082e4cb1ce24c5d8a12d4d9)))
(br 116
(br 102
(k 8 20 0x166638e306f15e658a31562fc8d10e2b4bd1722ac33c9d15a2ec7187193e1ce33c718bb0e327c5faf617a38ca31b20971bcb30e321c9b0ab1c62fc638e70bf2f4568871aa364354cf0bf19e528a32a4469961cc6c96633ceb14617a32cab07320c578870b30eb24c6b1ce224112364bd19e2cc5f88726c33c5984d93a6486586595e5d96e17e32c25cbb1222b44e8951c67082e49b19615e5d8bf0e527c5585f8d531c6c8ba8eb1362acb70cb17e354a91c238c990e71822cc294bf1ca21c5e8448ab1665b8e115a6886889f14a2a4728cf34c32c718e10e321c5287096e22438c6586d16e4d8558a51962448f1d613a11a4f8ab17e2b42149b12a32c438c71122bcb30c72e4c5)
(k 9 27 0x344344a50d5186678579562642bc951b6698c513a18a2dc698e31ae1ae4785096616e254c90b121439cc314e384284578912ce25c3a8b1354106698c511a2442bc950ab29c6d95a05b3546d8ab16e3147093263835c9d12a1866a8a50a5166688ab0d31ae354528951a25686a94e1a2629d616218629c6b98e18e698db1aa384a308f1b631c1a64792a29431cad12e28c5589f18a5c8698c31962fc558659ce36c6b8a50fe274628628e708d38c478579aa35c508e131c5b8658cf1ae2946a8c53aca90ad1a62e4638e10c73242a4578eb13e31c529aa09d31c708cb214bb1b626c3a8d5176176538a91422fceb06d95e2ec9316e1d6368b914a2ac6885f89b15e2ec738d71aa2dc4e8d125c15e758750eb36c648bb1523544e9461d6274b111e224618e12f410e1a2698c709f2ac3c87192213e588c315f25c29c30c9725438c4e8c328ce70ad3245d8b311a0d327c588970d61a65f89b156314638b31c62ec6185f9c21ae6490a1ce31439cc70e32cc648bb0e333c758e124c33c7187192a18e468ab1c21c26295e2ba2bc738af89b324708b11ae5e98208d19230c678951763545489f0eb2b43ac992bc3a89d14a112234b797912a2642dc9d0ab314b18af1761d6ae8d132c2bc488629863ac29cab14a2b4588d119232c850a90c92c66189b14a32c870c91964b8b90a515e2ec4c8ad0f2354758b91863246097a1762a44d8bd0d52fc7586497227c5684694a34431cb1284e50a51321065089b0b718614e638c11762cc6f0b7174588628e71aa394528a31fc35435cc714a3147291e0911863046994a35c728c51ce4f86b8d51ce18e3545c89518a174738bb5bc35c4f8a518a35473b3e1a239c6a8b163c35c738c5182af8e515232c850c51aa14e6b8b9136344658e51ce46826cb71aa39c6293a09735c3f89b1b62ec528b916e16e4188f2f4d9))
(br 114
(br 108
(k 7 17 0x9d16e11216e4d97e5b8db2745f9863447396a2542745f8c128c39cb10c917e39c6b8db2841962f8891aa5486b8bf18a4786d84e98639ca509b1c235c528c31ce182518b527c1226a8a50c32fc2fc590d52de4d8b10c31ae429722f25846b8db0a72dc628c92f405132c5e8c130c588a11ce46821cb51ce30ccf)
(br 100
(k 6 17 0xbf2149f156274548b116a2bc28c5f9161167185c97a3142c425cc537c264548df1aa508384a31c63543c8c51ce5385f8e118a468cf0df09f31c758cf12a314538519862344e8679622d4d1)
(br 92
(k 7 17 0xd13842dcd51ce1aa6d87098e1ce5f8508bf38c3065f96a1aa344970db314344419221b62c44585f9c2244bd0a302196e6d8d51522fc608e326c28c3845a9421cc588bd35c3546d8e118a1d44f89b2ec36c628d72ac25c4589b14a38c4885695631c3e88317e2d4c3)
(k 9 21 0x588459b63846b84a922304678c50cb1762346789b0c157c638c51e4136b49a23ac1963987d1c21aa5f85b9be3446284686596e37c538d11c231c284bf0872f4629c236c6a9c22ac6596e1c22f4bb0b72fc2846d9ae17636c6599e344638658d514e2dc688c718a39af23c8eb58c22c5d8c516233c31c709a2196304ab0c5196304588cf0df1aa32c8b0a718232cab1cc668668d71c26d85585e9ae36c2accb0cb1b65a8cd14c7591214a2dc6d8eb0ab19e1fc4b85f2c615c6d8eb32c32c890971c25e85b8af95a26c688a73042f4df30c30c2fcab1aa304628eb0eb15e5885d86f95e354639120d24e82fc912d4176578b517e314638eb284e30a11c2314688d70db2d46087086895e2f4c30d51823446193614a6047092a1366684a89b14a7385e84b83596a618db13639c668509ae2dccb1d610a2846b8eb38c990db1c617e2ac234e311619a478a532c37c659361562946d8bd11e2b46f8659c6334891aa156678738ab19a2dc5f8d53042ac719621562246a9650ee2f4538e316a39c5f94215629c458db14a708d71d65482dc5d8d1152508ab1862446b86511e2fc6684b8a50b51866785b952234668db1c614a3346288d1822a4334a12ac284d70bb354294890ab2fccb05096e1744389111e708618a91c21563845d8c71645f86a96219630c678c722430c568a138caf0cb18237c708af16e3346888b19e25c6d85b9421324d86597e1825886098e738eb20c294658ab1c625438c568d517a2a4a10cb1623545d8e3152304529361161766f9ae1aa26c7394e14a3545b8a71ce344970bb1ae3545b97e14a304638cf07d3446f8ab17e6185f8d71aa304689c23aca3))))
(br 112
(k 9 22 0x254678a7364458af07515e254871ae12a36c224b71262ccdf0db12a2f46b9a619e34c6b8bd2a42cc578b51122acbf0cf18a24c5788b156234479d619610e36cdf1ae3ac6993a1aa196354d92c21b24789916a2dc688d327c34c34ca716a2ac758bd0bd344438b90cf1a63ac468b337c628698a51723ac7190a36cad06c8cf58c4689f0d737c2f4528d116a354618c521c32c6f8b525437cad04699e30c6a85697a2a4718b51ae69858ca712638c568c53ac34cdb0679d634c1e4b31b214e5e8699b61d6629164185e8df12a3444f8699aa38c2d46a8e32fc6b8e716e1b2354c519e0c52dc6f8af13e2fc5e89319e759221a61726f86d89332c2b4a71b230c7385c9ae38c38c7597e1be5b8d528c34c24ccf15a1ce598b71d62fc6185989319e4786f8459d6448ab0b52e43ac9f0eb314c90a51ae27c2a4598d733c2b4bd15613e5f85b99217e35c930b715627c274cf17e35c6c9121c6618678659b230c719721b23acc52ec32c6c8294cf2b4294a917a2d423c951221964984996e13a518870a117a4b8bb0bd2fc1d65b8ad2c63644c98a38c2645687190a32c5e96716a1d44a8c50d22244689117e6899a17610a6784e95f1ce30ccb0ab2fc32c5f9121ae418549721ce2fc930e719e2dc6692a07128c2d4950af23c5c8a90cf2b45e4a5176274e30d71ce2245c9b215e39c6597a17e2f45b8df2cc35c4e8af09327c4887d09316a0be5789916638cbf97e2c62ec830bf1062cc6592a0af24ccd0bf19e27cad314c1)
(br 108
(k 8 29 0x759ae38c6a8bd0274eb2fc6f9862946b8e317e32c3a8d51862d4b712e264468bd19438c6b8619be32c4988d1d6af8718c358414623c488df11630c5d96e25c7589919a24c468fa16e3044c8cb1be354cf0bf0d733438c7d17a30c9b06a9c637c6790e1d638cdb0d71aa3344b8cf1862d45283885a98633c6d9d63049f0eb0b52fc638cd19214a16e7588711636ce31ae33c6f8bd18244835ce314a18e30c598b7126264df16a1923344787b17635c5e8619aa20ceb0c31963044c8bf1925389f3143ac498c917a33435c5a8b333c4d88718e14a6f8db1864a85b8bf1b63344a88d1463544d88719231c36c6b8b714a2c4599be18e3546f9c60df38c628c329c679421c61426f8a516a146759a20fa2d4448d117a30c678a11b66985089511228c548a714a5c8e7)
(br 106
(k 8 21 0x699765786d17e1e44288b0e32d434cc913a2a45889f14231c668d712e1a618a578a118e22c5d8629362da35ca919a15e344830d115e4b86294a18a344b10459a233ca70cf14e1625d8af14238c648d11125c9be17221c618cf0d32544b8719a2274628bf13e31c5888917a35cc10d30d324c538d10d336c5b834cb92bc4f86d9922fc17a33cd31b63244c88714a2246f9361a633c688b11961ae458a921437ca139c15e4f8589522842b4c712a0b2ac6bc8891622546498a1965d85488929c314bd0e714235c5d8a50a92b4539060d72dc638b11762542c47d0a934c6f8b515e23c428bd18229c9313213e31c5d885196314c309114e20c20cc90832542b48f344eb)
(br 104
(k 9 21 0x2d438cd30ad35c4c86799623c718cf2bc192b4873284324830bd11e698579562342542acbd18a2d4468b735c3244186491a3146b8ab26c2ac578588c72d42c4d313233c6d90e19220c478990992ac468952e4df0468b514a518cf1561e43687f11616228c5f8950f621c3498e3144c9ce30c2ac6d8bd1662fc4f89b11e1ce2d43e834cbd2545583c8e3156324730c926ca30bd12a528c30d318a31c5588f13e30cad0578a719e324a316620c458c318e14a56932758718b50eb31c698db1ae09338c6488537c14a314eb11e35c6d8c32f45f82fc599d62ac638b50d235c628950c72dce719e4887585a8cf17a214698930a716a648db027234324c537c2c4c70df0ad3ac2793239c5f86994a15e08937cb51a66593a15e1d6678c317e31c6585289515a234e30a72c232c558a513228c5e9ce2c62fc518c319e5b859ceb196429ce2945588f10a2545b89f16630c638ad11a34c5e8c519e488d71be60804c9963057910628cab15e738d30ab17a32c448b71466f8db1c61ce638b30d319638c9d14a1362cceb0eb2fccd)
(br 102
(k 7 21 0x34c3244d86396235cad11a1925b86990a1563044e84e9321bc24cb90c12c431491136254cb0c113a32426cc719e2144f946738db14a1b62345096616636ccb1e40f2588aa126698670a91b6448508b11362a4ad0db24434c870d31b632c830db25439c679720cb2cc558d711a4b8699321ae2e4c937c36c35cb71322846584d8b71b62849f0611b632c3e8b512e598588cb1ae2645d91e13e5684988906f2cc4a8b114a629d616e5f8e3)
(br 100
(k 8 19 0x8515a15a498bf1421f4e30a725438ccf08534c284d71322f46282f8db1120db2b4cf0f635c26cc703498a18a448cf1b64786b94e19e2f4628b52e4224678db23423c4d84e942314b137c24c6b8df0ab3145186d93612635d6511a16e37c638ad18a4286d92e10a5f86295e15a314bd0db2cc37cbb0df1ae2fc993ac2246998e11a6d95a38c3ac718af2dc38c910b72d43acb10b708d2b44a89f0e328c5f90a15a38ca90a915a539610ad09f31c930eb1ec2b42b4a70be2442b57d0b12bc4f8bf30436c9905995a2bcb789712a24c5a99e314e7)
(k 9 26 0x28c5597220c3a832cb9186488a904a996528b737c5f8438a51562ec38cc713227c5b8d32d412a5c99e17215631ca114a2d44f87513a33cd705598638c2ec4a8e335c6589d2b414e718bb15e2a44e8b716a5c8a908727421c8f1662ec498d316e29c5699631c5f86514a25c4f89b1ae33cb104e8cf13230c569be166698c70d338c5f8d70e31d42e4718d728434ca70d319638c9b0b517e35c4a8ad14e5286f9621964186182e4448991fcd316a15663830cdf2c4bd0d327c37c698698c32242acd70cf2445f8a91c632c8b39c0b315625caf89313e1f44a8a1152699ce2c45d8df14a2b4db0ad0c709b28ce71be142678bb14e2cc4e8cb0cf24c2fc6d9560e333c6b8c70cf32c568678c713e38c8b0cb13e33c5393a1961265197a36cb50bd1ae2b4498ab13e2ec6795207f0cf1d46b8a712a14e5a8c309f2845f88f15e65857c479962bc698c70f635c678db2342d4bd10a29432c4f8c31b6518598e31b62d439cc717a6f84a8df1a638c658d712627cad0df19e2fc972c4eb0b113e21c30cab1462f44c8d704a94e27c5e8c734c39c4a8bf19631c31cc196e18631c870b133c33c8f0cf2342446590a2cc28c5f8a70e22bc618c716a3a84587509a274598b117e31cad38c0bf27c39cb11c6234478af32c5b820c518b727c389630f22ccd717a196196c18b10b138c4499e2aceb0d317e32c5784998e2cc4f8ab16e1e4678d72e45d8df3040872c6106b38ad162618bb14a1765b9be29c2dc5e98e16a468bf0b530438cd719e05f98e16a6598237c4b824cdf2442ac990cb2e42345c8e313a32c4f96628420c588af17e294469861722acbd09d15e31c9b14e7384e8b91762bc678bf15629c6b8b311a31c6092a1ce1ae5286b99e2145383186b9265b867835c932dc5295f0fa7186f9661be33c7196219e6182c4b319e5e9d60e7196294508b992621c4c9be2e4468bb36cc5)))))))))),
(br 117
(br 109
(k 7 18 0x1622844985097a2b46682fc8523c6f8568b915624c589ce3b439cc30d31da334618d12cc23c618cd1be2fc7694a0a12944e97613e17e608ed19e37c7490e1762b4688b119a30c7692e0a32f4678df1d22fc6194e0992f44988f10a29cc70c10c122c7689314e26cd7)
(br 105
(k 7 17 0x3547681965697a3b49f07f2f452aba2bc599ce2ba378599a215a5f86890e29c354738ed30c38431ce717e344718ed2546b84b8c91a238c588c71da35c438c10ed29c30493186628768768a52f4cf0d50ad31c4a8d719e3142fc6794a27ce9)
(k 9 23 0x6f8cd1aa1e43f83398e35c578a31da23438c324df1da1da708579aa1c66695a22c3b4384768c90a337caf0e131c2eca90c91c64b86f966364c50e129c31424cd511e29c668a51c63b44c8bf0bf2ccd10bd1461a26a8990d125c6586c9ae1a25f86b9521162bcc708f17e35ca50d71aa539d21aa1d2658951ae38c5f8718d51c45985f8e9344254459b217a3546c9521c67086a87d29c7693e1c6364708df0873442cc4f8e9116214d50bd17e3a4a90df2d46b85e8a931c35c5798a18e364689321ae29c688e3152468668bf11e37c638992b43246a8cd0d52b45e8e91661ae628e11b24a8ed2ac588ad11a3044e8b532c668ab1a223c5286c95e38c24c719ae1ae5d8518af1ae628588d5152314718e131c7694219a23c5d8a71c6384648c50bd18a6f86f9a20df3245e8c51b25784f8e9132324719ae1c6324588539261626286497626c708a90ad23cc72e4344598478bb0b321c6f9aa294628628d11c632c598e90f6578498a91a238c9f0af2c42d4b906a8a510e2c4b287715e608e918a538588589c637c6897e3b43545d8b11da2e4718e131cc305785397222c498d927426c26c459d229c6f96b13e2ecbd0993345586594214e2146c8b10fe2ac8f04e9d21d2458df2943a46f8e11c64a85c9ae12630c718b91622fc4289918e27c538d115629427cdf2d437c26cbb16235c8d18a0c52f4588e914a142478990b532c344870b114a4b85a95636438c7494e3345d8628cd35c344bf28c7699e18a14e2c45f93a2f4354a10cb0f2568354b12d22b49b09f2142fcd10cb1aa3346891a1263446194a14a1365e8c11422b4a30589aa344628d710e5985b48d1be4a85e8cd0b32ec688cb1821aa588558b32545693209f2c42c4c117e2ec5e8df18a31c688d72a41965d8b118a2544c8bd1a213e518ad0cb2a4b90b315a3043d87718e2fc51899324e7)))
(br 115
(br 111
(k 6 16 0x6a8e518a32c6986997a3a429c708cb16627c5b8e91465c84d8cb1d2668628b90b930c1acbd11e27c518ab1c22fc748cd264234cb394708d51122f45689712a17e4e89f0d528c748a70c3334a9)
(br 99
(k 8 18 0x5d98a394224bd0c536c6682748b16e3b4728af19a2f4b10c30ad3a46587b1b628c5e8d31c6478568cd26c2f4bf07496e2c45f8438cf1d22fcad08b162598518972f4c90439da3245b8b13a4479712c234c6492a2242749313e394558c508732c1fcbf304304ad1123046199227c4a8519d21125b8e50c916e588cd0b12ac334bb0e91625987198a508204e30873b42b4c911a2c43049313e13e628bf0ad2cc5945f8b32ac2b4748cd0e665865976548e1)
(k 9 25 0x3a4578689722f423c5c9622b42e45e8b12c26785c8b124c508a71c60fe3165889310a29c568cf1c65584c8ed1c62f4c33344581fccb1c61c6498d70a71c62f4c303f8e127c27c7310e1ecab2c44a87f2c2384b48e31ae2b438cc3156478618e31565b9aa4c9ae314af87d11e3845c8c315a38c16cb109f2dd5d07312627cc90644cd30c6b871996384568c51aa3b46892e16230c25ce314e0cd93e539a23245b8659c22ac35cd519a458384589c63244f84598a3545b8d70cd344768668e92acaf0ed1962847185399219a4c86496e274708d51ae5198227cc115b344344a50f65c432452aba38c224ed0b7254324768a72bc4d85b91611e284ad0ed30c2a4304d119a32c4d8ed1c61e4930479923a4508890ad3346199e0cd2a4990af15a33c658c312a2dc6a8d125c1425b89b0f60ed5749704f294678528cf28c5497a6986b8950d319a3b4a10a126c28ccf0bd38c294cb09535432c32cc12c428c2f4588930e2608e31964485e9c21c2354768d70a71826995218235433ccd1c65c8708cb314bb05186b9d238c5d8d50933245b83c8ee176428ab1966089b2fc25c5089f10228c588ad1566d82a42bcc91da2f44b86a94e32c689a6274af86d8d11d22bc851621a6254bb1ae30c6287d1262fc559660a7304618bf19e25c5d89911a11e2344c88717b112528bb12e658a111626c6d8234cb2cc32c3b8bf0fa25c2fcb311e1164f8db28c2cc548db14228c5c8bf1624e82a4e114a36c588971321b65986197228432ca30c333cad0ad19a2ac708669862c4608a71421825d8bf2dce5)))
(br 113
(br 112
(k 5 16 0x2bc5e88f10e36c688d30d33545d8c50d335c2ec6c94e1261b46b8af11e36c3d88725c5585a9861b24f8cf)
(k 9 27 0x1463946a8ed0cb0b73942dcc71d22f46f88b0bd27c688d92bc2dc4591e1b25884694e10e16e5689d2c236c3d9761be678728b718e16e5e84395214e5687293e17a5287291634436c7d1da13a679921ca3246788b2be294c5031cc91a2394b715a1a23243a4c714a498639423643a4364c918e538638b714a3d85b8d12c4364bb0a13b4284c50af33c6d96a18a192638d512a1ac5b86395e2c42ec5f0c92f43247293e3443545e8e913a31cb69be5c8528c514e31c2d46296e2be648628db16e3449b0a1192438728c72e43645b8e51da3246393e17210e2dc5a8ed304688d92bc196344af23c1a25786396e6f86f99e4b81365c85498a324e514622c5387295e17c3149d17a2d411223cb7196234458c513e29cd91da10e2446c9763446786889b0e25ac4f88b14e294394689962e46a86899e2ec749be5597a32c37ce516a56c408b118231c648e91b61be5b83e8bd2543a46491e1962bc9714e0cb37c6486498e4986f8e515f2f4468c911631c2f4b51b648875c7d17a24c559b21b23949f0db09737c5d8468ed31c4f8d921c3944e8b112e2d4648c7182126528bb3146797e10a30458cdf0852743e86095e1be5e85789b17a2fc6d96a1d23044289507f2d45f89f1be1d26a8428af274970cb17a22c5795615e2f4b287114e2e46d97618213a6f8d523c3947491215e508d119e0df25c4f8930c1284438cf15e2f4c705b98229cb10ae9ca27c5f89d14233c4798a618618df1b21cc468cf146284578c70a52fc274578d918e5e850976176364950e92e4364688d519229c478b911a254618bb2dc2dc6388f314d70a5087254728b510a1fcb68768bf192628af1aa19628c5096212a378649a216a35428c7f0af2345f8511be35c3648f18e394b70af16e354768df1ca4981626598a1fc578d718e29c344b711e284468df1ca4f8628d533cd3))
(br 111
(k 9 29 0x1461b65288d16a29c274cf17a2dc2fcc70498c236c8f0af0db2fc468bb19215e5a86b98a10a5b84a99a688b30db0a53146786b93e17a468951a219a2fcab0bf1a24d9b20cf15e19e3984594a21c638bd324618bb1662ac6695a12a2dc24cb50a52ec4689715e09f1b62dca52cc5e8428c90d12bc5e95a708688498bd1da384ad0bd2ac16a688cf2742ec4d98a15a6d85698614e3449709313a3145d8c31b64a84e8b51b66585b9b215a34c6d94a15a35c5589718634c6d88d2cc811363444e9922ec5f8a517a1926b8689a62b46585e8ad16e344e104d992518688cf1ae2945e8cb16e5a82fcd117632c4e8e517a2d45695619e3245b93e19e668c70bf3542145e89315e2ec658d716a31cb30931662b44e8ab3b42fc324e11a2394214b31da2344e8cb36c2ac528b717a35c294c519e6c9121ca31436ce10db36436c6990218a648870d31b64e8629962b62fc4e8b717634c9509d166618d10bd1b632c2cce11ca364648d125c6787286598a364708c90d9146438d114e33c8f0d916a294568bb18629c5986189532c6b8659b63946795619630c698db1762d4628c93b41a65d8bd354910648bf13635c6186196634c2ccd51da18a394bb19a498d10bb1b6324528b519a33c6890a14e35c5f8ed1a628c5ac488ed2ccbd171116244688db13e26c539b21b236c768c32ac2b433cbb3849909d13e3b46b8a3176192478d511217e6c8d10c332c354e109318a3846a8d72cc354ad99a0d73145a8bf1762cc3e94a14a2ccb70cb16a2dc6a8711ae30c6682fccb2f4ab2a422433c518bf22c6c8459221463b8709321a2548b50b72343842bcd508b324488771465d85d90e1b2384c70cf2742ec6498a1aa244729662f63449f19a0872fc4a8cd16a1dc688cf13e658708659a22fc6a8579762b44c86c8e11964286a8d929c21c6a8cb11e29cbd0af394ab0950f25d4b18bf1ca18a6489f1562ec6a9865c8e9)
(br 109
(k 8 20 0x1d23b4c114e29c56873154688a512eba876ac626c132748559da4e85e8a128c0913142e49d32c4989719c1da508451023446488f17e24c5389d1e41d2ae8a71462946889b11a2dc7090a0893844b8cf13e1462cc304a1126768c70ba9c2568b93343a45c8a52c6324668a10a3384468d117e6c8638749b258c4b8c911a204688c31c214a768cd17e458354e90c112e2c4459da1aa3b45e93627c28c7091a1361827699a698508b311e2f46a8b715629cad88519e2fc6b889172324438c72ec334508a51c214a384669721826b8528d70c52ac9d0e11ae498ae8e127c2c46688b13e19a5c89d0f63846b89714a4d85b8e12cc35cbb0e11ae294a70c10ad32c5c8a530ce5)
(br 107
(k 8 24 0xbb0b917242986728729423344589d17a608394c117a114509021c2478950c12cc3048719233c5586c8cf0bb0c13145c8a7384668ed28c314608729862bc3f8cf0ed254364b90ed2cc5587098e1b24f8d30d32f4669961da394708911a229c578c924c304768b92dc1822ec3e8688ab2e44e9ca6a8618d92fc3641666c94a2d436416a4f8c32843b8618972f430c4f90a13e2f45130428cd30911a65b87690e1b234c9517e1a6364648cf16e2fcaf0b51a63e8254d323c25c618b31a62fc990d914e264b91aa1b234c9305093e21422cd50a130c6585092621c4a98e2ace9)
(br 105
(k 8 24 0x2b4b298e26c2b45a94e2fc4b8568bf3542b46289526466829cb512a5b8318b10f21c4438a119a678568bf16a2546691e478d916229caf8651022b46088509f2d4679610f6334518589aa2a427c588c519e2a45197e529d22cc2cc2cc3e93e26c248730bd2943f8ad10217a4788d10e33426c26cbd1b22c4d515b1aa25c5994e0b314a5685499a25c4d8bd10a0ca4688f1b257823ca10b32bc4986a9361424585693e1264b85690a679c214e1d22b4628a10d6608594c11ec3c88b0712f22345e98e196498224e930c2247499e13e314498c30b533c5790e18e2f4648c10da2fc458e90bd28c6589f0bf21c32caf04398e5492e0b131c950c51422646688d06515a4984b9160973149f15213e4d84f92a0ce6187499e2ba448334658b5186498cf2fc1ccaf29429c3d85f8a33143244c8410e22fc8718e23429c4a942142679661161ec5d8991420932ec5a8c314e5687118228c1b2bd93e1426591e768e5)
(br 103
(k 7 18 0xb111614a6a8bd166668c918e1aa25c648b317a5787297e29ce90c92ac26c4e87f15e25c648c51122d4b90649ca22c528af08b2d4558bf172688649b219221c598991363a4ed0b31a2324768d917a2e4bb0729d23b45a8cd30c2945a8729a21d2508ab0d128c394ed1aa2c41622d43997e6c8b913e2f4629960a1334334850fe5743c8972c60b7334af11e1662ec558a736425c5393e1623b466916234e1)
(br 101
(k 8 18 0x1a27683b4bf1a22ac5a8b90e21da44876895244d918a1da498cd0bd09f1b2628931a21aa5c84f8d9224294ab0d115627c950a519a4786696e1b2438a13842844685288b3b42dcb5112166364af14619a4b86285b9422649b0ad16a2844492616a334529a216e5f82245487f2ac2ac9b0a92bc5f85494a2ecd53942741b24e95e22c5285b9322744888f2ac4989f0d12945999a1622dc5284991e3341ecaf2d418e6689d0ee2ac589721b231c4b8b914a15c4789f2da438e10b50a5394638b113a508558b71a23b46389916227c578872fc3345489f0f215c3587b162224bd3a413a344568c505f9525584895e0922bca50a522c2bc4392e11a2b4c13945888f0971362f4688bf14a2545b8b511e2c44f99a354c3)
(br 99
(k 7 19 0x6c96e2843b4ab17a1da6189f17232424c578a10cd3644b8539920a135476986588c917e25c4e8751b22b48503699229cb50991b24a8768c92dc2746c97218625c3e89f156614b88cd0b229c8b3a43b46a8b91924d8769761d222430cb30c33b43247497e10a5688f0c32e42acb70c91862e46691616213e648b91765086a936728234b717e25c5e8ab162628e1)
(k 9 24 0x6085885b9c2182478588ab0b715a5089d1122a46898a294e517a1ca668608bd0f62845887096e334394d113a578629b20e11a2518d91822b4579920c928cbf09b1c22bc6c8871622f4668ab27c1561b25b85c9362a43b88d10e17e578bb0b729c4e8d108d284344708b915256849932116364558af27c449ca6a83242ec589a2728bf1b22544e8a119a354b30e514e3045484898a344364334498a92f45a8c51c20d9294479a25b82d4d114e2c44f8ad18a274708e50f63544b8c121c6486a8c91b229caf0d11ca16a6c8a715e384649121ca5086892a1ca1ca4f8c90a53344e8ad12a3544086c98a18a3344a89d1b23544595e2fc364990d1093334708c5192284b72cce90e1126314648e51b23446a8468e12843a44f9161b25286c93a192354324e51b22d4ab0d92543a421cd919a2d64f8749263842a4a50669aa4a86c9562b46286c97a5982d4cd1ca2c44b89b17a3646a89928c334728d11d20a526cd90e124ce526cc12ca2645388f0ee254628931d22a4709420e614e2f4599b225447992192468669461b2136398c11462546a8a52bc3546c8629ca2644a9561b21b26489518a394668e115a4596e0cd284628559a226c264528688d92843248d0c91b2558709521b25396e1425989515a1b23349316a28cbb0d913a21c6288d19a2645486c946294354af0a32ec4a8b515a5f9da1aa053942224579aa384559da2fc5a8b90ee314648d11d21663a4384ad1723546689d14e344c10709262fc16a498ed1923345f966126c78448b91923146697960424d7313a56c558a511618229c2945995a324748c517e2dc5945f972428810e60913a44285995a294498b72bc2bc2ccc11d234424cb914a26c97394c3)))))))))))⟩

/-- Bit mask of the cells of `F` with colour `v`. -/
def maskOf (v : Bool) : List (Nat × Bool) → Nat
  | [] => 0
  | q :: F => if q.2 = v then Nat.lor (Nat.shiftLeft 1 q.1) (maskOf v F) else maskOf v F

private lemma mask_fact {f : Nat → Bool} (v : Bool) : ∀ F : List (Nat × Bool),
    (∀ q ∈ F, f q.1 = q.2) → Fact 238 f v 0 (maskOf v F)
  | [], _ => by
    intro x _ h
    simp [maskOf, AtBit, Bit] at h
  | q :: F, hF => by
    have ih := mask_fact v F (fun r hr => hF r (List.mem_cons_of_mem _ hr))
    unfold maskOf
    split
    · rename_i hv
      refine fact_or ?_ ih
      intro x _ h
      have h' : Bit (Nat.shiftLeft 1 q.1) x := by simpa [AtBit] using h
      obtain ⟨hle, hb1⟩ := bit_up.mp h'
      have hx : x - q.1 = 0 := by
        cases hd : x - q.1 with
        | zero => rfl
        | succ m =>
          have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
          simp [Nat.testBit_succ] at hb1'
      rw [show x = q.1 by omega]
      exact (hF q List.mem_cons_self).trans hv
    · exact ih

private theorem one_case {q : ℕ} (F : List (ℕ × Bool)) {A B : ℕ}
    (hcl : ClosedState (q + 1) 238 (A, B)) (hA : maskOf true F = A) (hB : maskOf false F = B)
    {c : ℕ → Bool} (hF : ∀ r ∈ F, c r.1 = r.2)
    (hs : ∀ z : ℕ, q < z → z ≤ 118 → c (237 - z) = c z)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false) : False := by
  have hn : ¬ Goal (q + 1) 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · apply hns
      refine ⟨rfl, fun x hx1 hx2 => ?_⟩
      by_cases hx : x ≤ 118
      · exact (hs x (by omega) hx).symm
      · have h := hs (237 - x) (by omega) (by omega)
        rwa [show 237 - (237 - x) = x by omega] at h
  subst hA hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro c p hlo hhi q1 q2 hs e1 e2 hr hb
  have h1 : 44 ≤ p := hlo
  have h2 : p ≤ 65 := hhi
  have hc : p = 44 ∨ p = 45 ∨ p = 46 ∨ p = 47 ∨ p = 48 ∨ p = 49 ∨ p = 50 ∨ p = 51 ∨ p = 52 ∨ p = 53 ∨ p = 54 ∨ p = 55 ∨ p = 56 ∨ p = 57 ∨ p = 58 ∨ p = 59 ∨ p = 60 ∨ p = 61 ∨ p = 62 ∨ p = 63 ∨ p = 64 ∨ p = 65 := by omega
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one_case (q := 44) [(44, true), (193, false), (110, false), (127, false)] closed.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 45) [(45, true), (192, false), (110, false), (127, false)] closed.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 46) [(46, true), (191, false), (110, false), (127, false)] closed.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 47) [(47, true), (190, false), (110, false), (127, false)] closed.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 48) [(48, true), (189, false), (110, false), (127, false)] closed.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 49) [(49, true), (188, false), (110, false), (127, false)] closed.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 50) [(50, true), (187, false), (110, false), (127, false)] closed.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 51) [(51, true), (186, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 52) [(52, true), (185, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 53) [(53, true), (184, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 54) [(54, true), (183, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 55) [(55, true), (182, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 56) [(56, true), (181, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 57) [(57, true), (180, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 58) [(58, true), (179, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 59) [(59, true), (178, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 60) [(60, true), (177, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 61) [(61, true), (176, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 62) [(62, true), (175, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 63) [(63, true), (174, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 64) [(64, true), (173, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 65) [(65, true), (172, false), (110, false), (127, false)] closed.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1.result
