import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H2.R1.H2`: cells 110 and 127 are blue and the
innermost unequal reflection pair is p in [100, 100]. The pairs inside p are folded.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1_H2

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
    ClosedState 101 238 (0x10000000000000000000000000, 0x20080004000000000000000000000000000) :=
(br 118
(br 112
(br 108
(k 6 15 0x19c97843aaa11c9b95a4c4a492714e10e2552310a0439372725698518246cb30bb1822153148410e5982708e4c8ab8bb19d1b0ee59ca38a724613b25e90890a364d4ad12f236a184e95526a9484a555304cf)
(br 114
(k 8 18 0x97853aa65bcb0859aae166c285caee11f2cc3dab62de91889265190992142ed312521571261572140c96112f2425bc49464a5a62098a32ab9292665153914b2b6bb824d573065ccb18c31064bc999215a42442452f2ccb712950ca681ec9d05b94259813c50a62122599260309264e49796e9e8598932e42ccc50b72d44a4a90b709316e8c8a917216e8e8a126423e52c509662e44e8a594d2d45488927c2e453cb308f15250956157017d5723c932729894d2ec0912cd191122e46294d1192ecbd0b29212ae98890a9a2249190a8d88d92117e5b42cc71112524c1)
(k 9 23 0x1572247495e8b8aba4a4ec4954b08547c292292578bb0b702348b0ae4194314e3285795a15a59a4a8b8e92e6a28a296a14e1dd3f2ca131484136749612724c49180e64e53d2629088928a8b95e0429569b94b2a608213c5ea2e92848406523d21494449060b6318929665b85785a82749325e4784e8992145f04eaae5c8979422f40ce24c478a1a6e2fa7e09315e5b8275312841ad1914b59c4853f0ce3a4142a698a13e5c84ac9ea429b8da0da485171371414843789f25e45c3a4a117a598b2857814caf55c598ab97a9284d9d2609760aba42304979766788746c2b424a484b70499210b34bd5713e29a284b705ba4a3a4c12ec918598c14dc4845099e8d82b4651dc439471ae99898855a7e24614524a264978ad22c4e89f17528a53850d450e25da2e594aa98235c618b523a46527093286112a295e2fca19370af274e90a296e6196d15229a5d8b294e0b72145f8fa2d41122bc8f07b08530c999820f6c5822454a824cc50d7554c54d3f14129a2a53706198210a17726c890f65cc214932925b808f97a329120b242a9a234a49172bc09b524c116e29cb994d1265d8a9515250c328a182a08a684484794e60a8e2a5610479d226cb08712d229c5e4b08b7186145495493053905ba4a30c950c306195e2a65f8a38c32ed3f2844fc508ba921292bb9692c29a84e4b1812a3d89aaeaa6933274b71534fc2eca6a4a2c254c9c8e60bb89b29e58d4d2dc2bd3f46d1904dd4922450925474cd)))
(br 104
(k 9 21 0x12109101ec9e9221b4954b41369da4212ac28908e919525485042a5a2be9095e2ba26e13e4e4914b4aa98a09f4853513b24214e0f64a83da4296a4a98815d4e52126e2a64f4aca5a989575dc4fc2a29f8aca5a4a93d1622624f5390968c54c49ea428e8544aa93514e4e53115545cb9009f4d4af95e4ec2bc62aba2be4a9254845e89995315e26c908aca2e24a0be4f94359c59d3d4b412a3d97298ad208eab2254912a65048c93d02c51d1222e48c93a3084589b26248c71a963225d85790a1312765049e9355456907913b0ab15e3c9230a70af2963c8bb4c44ec3c8ba9283caea2629e8559622764a92f0af27623e9f9234642769897224a4ec9f8d51ce1264aa3a9c85582785ba722740b74c4ab52c9b0255312ac2789d24407b4949b26a3543684d8aa1223484aa3a5383d822898a963543555d1e49e95e14b1329a81593b26623c278931392dc95139604b913b04d93d2bd3125e42852d5f2ed2d04c9264fc29c0652252523629c93156988214a5a7610a4c96e2b410a4782eca729daf23ca5a4a98844ab60de9f8ab15f2b44c452caf14b2b4b730c2dc16e4495e26230c850632649103a95e4ccc18a58adae69d8bb057a62558f62364cc978c31561865b81324295e46c618a70792ac2252f04a956122a596e988ad04ed31306578b715a2ac7b26c2148d8b111b2bc4e4ad48c4943992335c1394c495139122a084e53548c07d4c49d1224f49a97d16eb2a3a9098e03d9264ec908d708ea42918bb186242b498e22c1768d87b2d245cac94f1ae4ed330af0954744f42dd2111d2bc979762368c85ba5a9f95213e2bc5d96326a53c9189da4230ce5)
(br 97
(br 140
(k 9 27 0x39c7b4fc969392565dca684fd790b160c09d5d457a9a15e27423c598e69f84e88608f2342cd534e415e4e9291453b26609b2cca6a4a5b82a47104aa76c095314707325a2e229e9a86b5844d51d12d2eaa6a7629ab59426a82ed3f17ccd09d92b335272b627613b334539aa17ca583d952254d509d99a5b95d2960654ec6aa7255cb31254ac2765b8b31aa52d4d15a27690896a3e4bcad82a25aa764b46693f2964ad2712109095a4e4598b54ec2f9ae3a4534e731c16c2e49da662ac2bcbf13b1729e89d99a08eb064bc9c92109c85596a8f87312116c4852b35e16a97a7617ea7a7e2f85a92b29e4a54b06a53f2b227e12b2969f942ca89b0ee4bc2d46a9724f45f18349cada9a1360a156c4088d194d28508bf2142c242b2a29a3a82ac7513a64c2fd2f05549c999655d42745085090a3348eb0a4942a44ec669426a89582ac2ad2129e5092f1629d849ca915e5f88fa969f89d9ae13a4ccaa88d27e11a26c452ea354b9023cab23e4bc524ba8ab1bc748aa97228e47c4987f16c6ba762fc4fd4b5dc7b37c4ed311ca16a29618e939531534bc655332b4288579be6985ac0b33543549d11e2bcc29492844a8214d51c4a08b11224853b27226ca592b05909531c9989b0865ac3384889b13a1363389523e17531cab8d52cd3b14d0b25796e12d2444a52b29a4e5253347291208f162929c62ea25452c2fd6105fac247c3eaee162c392717524a948c703384398e1623ea964bc9e843a4218e22c498511562744f1612fc24a43a525684a4184ab2844198723a31c938f616a2c29084b0ca4f49491e35452c4f53b08b2c4508bf1aa5c9be11e06b1626fa76474354af26649c4992129221498a7227249c4ad2f35c4a4e51c639d23)
(br 142
(k 8 19 0x2a55119a939490ab50429266a7e25a9592111f17d2f1ecc28ad1369da7e484979852be4b52b090926274478ad136b49be0b93546d1ca39c50490a6634c7184d8488f60fc255410a223c568c716d50d2123e55431c55487504505250bf2e4df13d29237cd51c639c72a46099a4a48c9d8a113b4a455c48cb59532d292a926692d1434845ac6a96a38c738e52241226a92725e69a4e4bc5c98e4ac7b11248c2b53325a1374bd211c62d45b8e71763955b092892a721414ed29125252a499a1aa5a8e31ce0894ed211ca59931)
(br 143
(k 9 28 0x1214bc5c497a661fc93823c6b916275a718e39d5b2662143f94b50c579652b42aca483b95e2e4df0df2dc728f63a4928162698cd13e509490e2142978b72721629e83692a3145c92515a03c95534ca489ca52594ad10a2bc4e4e725a2dc928699be38c728f63a40548ab11c2e8f64f44f96513d5545a88534c728e924aa0a9a0d316e0d32b4b52caa696b11e0d32b494a864940ad11e909494ec5a96b26a51ca99332564a4df0d34e474a7e12b1374ecd34c42ba5bca58a910a16165c13c8f2d4514215652844e58105aa7a4e44e4b1554d304da7a3e8d38cd272948b29390e2525350a11a65552d13d25e2c453a6226e142479ce27250ca9941252928df1ca3a47198213b48460866a6619a968e71ca38c978ad2cc1291fc9c89d8af25613b2bcb089d3044a8a148426c608af4b44d4a18a99453164cc6b494274928b5a661c4ab8b66692f15a38c748e522411e10a4d8b5a9a10a9485ac94a9614e4d8a104e9291c6438b30fe1f8b5a862c65b4a298b15e478b18a69ce27c5aca194e959824eccd1ca37c3d92f15a4c523)
(br 144
(k 9 26 0xd306b846a8648d6126649c9aa76256a7869aae10ab286b8b0a7653cb28856145784ec209232561d4568df2664bc4bcd35844d5272842b414225666ac2608e51ae2dc9ca6e1a60d32b52f29e0ee9c8b725433429a958bb18e49c97a7e142598979274ec608ad1be4cc71a4a0c130a42945584ba96b24e2d22295726650c3a94228a9c8ab8674bc5b866a4a3946fa920504a39824fc598a4a8a9284d54326ea59292766692325e2b412b2142149b93f16625e5352324a5683d92a6b9431252dc6098e37c998e51c63e829a50c3a9824e415e60b3a292515250b7254276608e32c212aa19252cccd1be08f49cad0b7945252a193b266584918b71ca37c7194959d3d04ec959a639442a5e1f4928959829886f80a716aa191e4dca2a5e286568772662ac9e85b4ad49c959a662828a28e2fd432725845256521416e2c44ecb32c24a48513a6084ecc11369a85b8631542bcb514325406d4d5610ae508256254872bea08b592b5344d89f92b52c55d35494cd2664bc568e31ca448e9)
(br 145
(k 8 26 0x29e4f4d54a458971286504a499a0948d52863e84085d52923c4e9431aa514890e266866a6655409aac219529256354a199a554a105849b1414ec5252b33409b284cd59c5247d13d49caa94b4b4c116a2b49786682240faaa8a915e949aa938e315a2e4c71290c54f49687d15a6f823c15c57a9a1022cca690a11e13a479362143d98b2565ac6ad7709b2d6a7ac22d24b553177515490b59490b49584d92b28a5ac214c726617513d6f21d7114710228a9589309326c26ca2a929484289b256204498a22f6292b592b57ccd1be2ac9da4a024d6d0852be21caf0875242bd2949452c4989290a15ec09494f49399a1aa968408a939c718df1564ecb1a722529889d92d2526b8e5)
(k 9 28 0x1422924d830457a7a1823549c9664fc3046a8af12a53c9c9122842ea4fcd50862bc4fd490a083d2fa44982169182baa7a395614ec6988b14927a5d8ab2eaa48895255928a2929d9790b09473225b4a159cab8a4a9e34c5682254929ea98b918a3a49ead605bac2ab9391be34cc293f29aa595b2aa50c3045089b1492ec9d8304408c75043056127e5653d15716e2552905094f12a9d9aa276255391a62acad94b4b425250469826aab8951aa9494d4eca180d54ed610d54d5292da58ca58d3286514a09426681226a94b28250ccd31c9c8e54dc718ab858529094a7e9e8b092905384f285490a11f43f93909b25238d3d129224c115d354cd15a3a4534df2b69584489593d28e4cca593b524728e31be1410fa5aca8a7a03e9822a53d4a417e6f9426a8d705f8d328555011d2d354354968244a89aa1c49fa762143548f102949391425e4950a913518226a4e5550aa8f62bd4d02e982182a19390b624c57a7a699491ae37c288e31125685a9d22e41ec7495515725a6442894d27e60434c7b2a22045886d15e9e94911262a4e0564ab1722d45787910e2c4c72962ec10a2d49a9a6609491ae38d271ca4ed31096a760ba8955842b49da864ac2849d9454c52904ec9318251d292564b53d02853113e948ad314d30b68b6ac2514968c7172a19492aa53c9e9351ae998e71d237c72a5e1430c7504304bd89a8c11664fc3194550ca68f614d50cbb0578f62cc2eca297b2852914514131c9b9611354a54b0a3ae6534b28b326c52d6309fa72144c194b15f53494aa608923c5f8b195928aa18ac95325250ca294f1ec5054b1362f659a921292c6a292d1415844a4a7a72252a49592a62520815048f1291765098227262ca19af149615351491295154d4accd26235c748e32762d61414aca495312b2923194706395e524a2a9a26a51d333344b53b26235c748e349c52474a5e37d25))))))
(br 113
(k 9 23 0x12505d9234ec5a9452ae938b0825e4892745c07f45c73ab248d251424d44952129c4b49391611726c3092725c25c2cc3d85091e29c9111725e9382c51939c10a489211625545ca3a12260820c12c6f45c4953b0c6304739365d85392733c0bd4c49129e19c4b89d13122e4bc308950f24d850a3a04da32474bb2d45487d10e2e4b746c0ad304598a921ca093108b023c939412a4872962ec1f4b126229c4ea362d42d41742c45d90625c5aa362cc9e90a16638847aaea882d5274b42a4215271ec9109793a5c82151b484176908245212148d92349409d2e55909116a48496a621729996e8c854816a9782d4a914d2145da760c6a5a362e44bc25e4390a9389e893a429289092d16a2e4b7464568aa9251274ccc10a903aa76979274e49b11910a5acb09252722b48da3a63810a9d9451274d49b867a664853d2c2554508aa89398a4c4b58234a916a7392b09b16a2cc4ec589261522c49f21414e7385548759c379211626089d99e2b2093314598b3937554908909422c4555314ec39cc10a933c39cbb09527c7b46c07d4f496961121284c10873149889545cd3)
(br 105
(br 111
(k 7 13 0x2bc559612a65549e84ec52d1927a28e62a3e314a5ab64f4a289f13697847cc527aa98f615e2c5432560b12841429798a4649ea5e47c508ab13b464b589d93d45d770bd15e15c47cab12621d5b08b98a53c4d89e8faa98978ab4ac97010ab4a2e3c92b23e2c4ad)
(br 96
(br 86
(k 8 19 0x4ec459331452768b92707a17a3a84096a11619c3e94106a0f45aa3e0c75748b98d2fa614cf11e53cb1953296236b58e75144dd752562565d473ada28a948ba84d9612761a133c8bad650c25ce7256a28b50b50eab681949b08f9ce1549713e2d54d1454a45d0bd13b0972f44f0732d53d17511f15c3790a22e4f473a6a978174478a11cc1665086927a2086513d26c3e82969788f93eb689b9414ec1a49b8ab93b57c5ac9da96b093d5145344f4412869aa42055a3e1330fa8f8aa022a7647d4545c32aaa4841f440a6a1794d53d097214b1)
(br 80
(k 9 20 0x1d42d9522525e95d12909146d350a949c0e71ac938f639c43a8a5744282145e90e488418da19e21c7f0873651b11719c2524c48726e51c2452726629e8bad61292aa438b095639d430ab55d4b0a0a3e2b229e4dd4107f4c4a3898a2e49c8714f29654ca391f22e5b42e8a2ac2a1867aaec881d48b88d0a92148726aba8939451650bd16117c1f531127276be89db2e43a3650449d2d0aa9350ea214872b29491f59c194194cf1314d44292b03511b1663292d24e10a9490e1221294ac871d421ce714510a8b8a288526a4f8236d398d4c49b9750d099e21c5389706a06933c451cea28a2ab20bb2f439d5d13e2a43684d5341cd2d06d08a9481ec2b8e70da1956114e3a8ba15309746ce726e33c3d8438e722ea784b8cf10e0ca39d1b11f45c9484b86d215610851314d4ba8678b60874c42343299ea28d926c25d2b13d2f18d065514959c10650ecac9732ea2be2ec5145145153b21ca38a7a2e26e3188f9563a82354b5956104db1a0ca1da6a28a61446d6508d5b4ba8751152117510a45ca692d2524d4cd)
(k 9 20 0x4391f0d6549212865543292b1760439ce2643d95528a234a94f41dc8f81f46526a6784383e84090e55d3d05153b13b54d1f10e978554814d452d2d39c2364092124e4ac39d3d0ea5a81528d9ce6683b92d23e2d4668872c21a44ec969575551729c14e194872421749f00ae5387b1f4968bd16a2141ec5e90e9e8712c2558329621534bc10a11b1ad2f0852c454ce713521c4bd2d13545c398968bda3e908fa4a466a7a598469350468a92829793517919a2768b8cf07a4e4bb302328328ee3028f92d0a997621ca290a0594bd694652ae1dcba85d90a242a2ad60f621c558cf23c2688faaa9e89791b23e554268771547d16a4d84f81c4429762d49b09b2ac114b103885c4b12d49b0da1ac7713209694b2ac4388b26c23cbd2ce4bc19e2e8afa5e1ac4c8ab2ec7d0276978851744d44f9624d8870712d43590616f21c2684108f91730a4d43696a32859081031035ace4bc479025a93d1c446c990910e71ac1027386f19e978359560a6a367393522e4c8871f41a436829640a7622c7d26a5894e06b2364cc4e53b1f426a214a28fa27c73a5e4b41f51713d11a5dca689f26a4bc2f51721c30a43846aaa9496614b1651949d8fa2ae9a8b548531)))
(br 141
(br 103
(k 7 14 0x284bd12e31c25cbb2423143c8ab0872342cc4d8210f227aaa95223e2f410e4f5612a42044c4bd0e247cb50870d2908338b990e1a43e8a723216a358ab08726c930a910e5091e13b104d48970b2204389752c21020840412f42da823c82344f0d2c294d2ae2d449a823886c8ba0935044645d1852f2e20b613c5146928424c24c6c8e6614364791912c2348651931525a8c5484ad)
(br 89
(k 9 21 0x850a5ade4381848723c6385895a1621360674a5670488be26cb111f1626693e0732845794e31c2146b54c2543992919a0871371fcabad611e21c5723e55821c21c7f2ac5d91f5dc364c71ec2ec998ab03f19c378a704ccc70c71fc398bb0bb4dc7b05da6ebb86312e29c9508f06f1370fe1bc3f31c12a3d91f5dc4b8a713c3028f87f1392444189b0c71bc428a712e588252ba97d1fc7b136044168811654cd6715612a2643898e0f6bb81a4674dc4648f047a6e2180d88e9325390e26e55ccd4ec2d4184515610ca5e4504b08e22789f07d2c4358bd90e2824dc27631c5b1225642b6b990e10e5e89c8bb4dc5049f4f423c26cad1611ed1f2541cc21406c8f21c2b82f48713b07321c672ae3d83da3e6284c88515d5d42ed452ca47ca109ca7a12a15c0f69e90e47847aa610a4d45a96b08425c2b8a717a5d89e94d17a4fa321611bc6a4a2812132c68276cd97a0ec21410abd93237a7a2760b293b024875a42d21f4991bd7f07110a4682ed1911e5a42649f54c15c63863a3e0c747d5726e21c1f48d0672ec7b4c52f05444890a1c4a28754f44cc2c47f2de5689982ac5e90a1bcac83f8a706f2ac4f8b69e8691732849501fcad4ec5786b55415a13e589812c216b14e2ecaca764aa7a1a4aa8a15e410e9d84f4912f4a1820a6e162569550872bcc502ac4390a2ec9c83d70c27da90ae142aa8714c517)
(br 75
(k 9 19 0x284578249622f45584a8ab9622f4579220572444c4ab26c2846d05585e8a91753d0114bd23e1b4ab254908548e72622ed2f0951563189794247858445c45c530532ac2549f4f414c1f4ab53c30a45d450fa55d2b21414c4847d0e621c5d0532760bc1884d23e24c7103a6284786288f2bc5382f485162284548a72442bc378021ce2485d8e2484670908428b24d82141b4a95ac8f8bd3140fa4292a1c410e628a10870e29882a4951bc1ccd3a9a29e2d22d24a8c50e29e8a163c534a08b146420c3028ca3e24262841ac22a483142634ab86d5bca78bb0fe15615627a578b147c14cbb0432842847f5cd774ec0faa98a992a4f82bd3b0fa4f4930b104a9623145da7626c1a4870ea136948314a10731f42848f11913e4a8549365ea5e1521524c435a5e4f43c84788731c2a49514d06b284af13e12a5d9ce3d88b842a5e0bd4bc8b873a7a2ac6b13b0ea4d42a52f23c29c6388515223c4f4af1562783e854922628628af0d618a9aa4218a15e5385ea6a18a2a87510a3c826a5097a43932142484242ba8ba5e415d1845d2f20ba1cca13144d49097d29625eae84bc7553442a325541f4184af027c612bc5e8ba2153d18518a51439ca68ba25ebb897a96388628c709aa7a644628b25343897106915eaa9791e40f21d4710711fc9503512a2149e8c52c4ad)
(br 47
(br 180
(k 7 21 0x1cc978932b4638ab53411c9109f20c358870ad2c453439cbb284284af14d0954f47d08712a988569360e72bc8d057ab62acc51ec5a86d14d12727a5d8b50b50b549c4ec9b9761ce57a62036568468ad1848f13d25e23c27cc538a52c3e8a11172bc2854d02ec954c4b98c52c457ca98e756c2969897529a2c57115a47485)
(br 187
(k 7 11 0x16203f27c21c639621ce5783f8ba92a558f6368ab0fe14d2a493050a9a578c71191022424a96a27a284bb23c4bc558873142d40de5a92a13e508938e72ec6383789f25e4845d91e2be4ec7391731a578a98b10c54f4ab4c429a578c715627cad)
(br 194
(k 6 12 0xd5863956254335950954ec18ea695754c2bd311ec9893e29a4d8a115e0fa5495b0c22b4850c52622b456cab09526231456a7645d3d1311b416acf93b1562bc0deaba622a65347b12f07b4f53718e12a0f6548ad39c8f)
(k 9 22 0x2b824d4d09b2acaf1271bc4d8ab09c1f86f0ae1acb598e1b24ec87093aa64f85154d2ea3152f0a912a284488939767381d49b09f4bc4385698e2c45d8738fa25e39c950af31454cab56c7b0da15e54c095594439394ec594ab16a0da4fa9a093a9a2ec7b10e3145aa5e15eaf84f85a88724c6389b18a27a558af4c42a45a97115a12a989ce4791709513d08baae4a86286f2d45d81d91e06d2c4af4c423ca90439623d80ec30698b4e4f89d9ce21ca10b896a2545d8a926c49c9e92f0950954c49307b39c2d4438a926c27c3298aad85795a42815e9d8ad9622a4314ab15a276978569750ad2bce71ec25e16a988763144a857ae6262378ad2142d46d1311020ea5493516a0f65d41ec4919a2d4af92a1270de4a8b99c12845690a1622ec578b51522b53d0a11b54d054d3d0f60a91ed3b1272854d0499521ed2f15a2a66285087b15a7395f09b04996a4f8c718a12a508ab03b2bd3123dbd13d12f13e15e3389895662d57131232938428da11e9d854c93098aa6938338da12f55c5707b2ac2ae3393d15a4fa9a14d4bc4f82352f4c456cab14d2b53713131c284549c718e2bc9d84a9364c415e27d4d23c534b51290ea569ce2628bb5e054cc556c126b08a6a7a568629620ad1f4830c52447b07b4642bc23cc50c52ad310a91624c41d4a295a2d49b09b0af12f2d5311622b485042a5e21c588ab1522ea3a898a8a262628a695a19a2c46d285a1073873ab627c49d530c50ae2844f95e15e6382bd371b2558b792718e9d8f61b426e3d8afa5e4ec47c2ca5aa4e4dc5793b5346383693139c8f22e15e15e3393714d2622d4e709b18a438369314ec262a6859d3157c254e70f627a3188727c4c51721593))))
(br 33
(br 180
(k 7 14 0x4a8b094220c26c3f8932b4534b109331c4f4b595314d554ab09f3142c47393b18e24cb0836956988738ab16213c358830ae1bcbb1ec1cc2ec498629562c5310ab16a4d85a8b120c2c4a11272b426c2ac568f6b884a8ad142a68a9a3a428938b08b0a7a2bec48852ce0da3ea625d9212e25544086110a29c558b55340da2149f0852ac4c4b521c1ec9b0a12b48f)
(br 187
(k 7 15 0x21c27c6d0a713e18e98a7a39c29d3113e54c668912d45d82444a95924236956478498ab13e1244293906d194c508f11913b1f46d08f25445cc50511c45312f08f156284538711b45d8c717427c2b64f97a13e738939370d64645548c89f2a6ad95615b254c713d2c224ead8e70de5d89b92731421c508938ab27c5d8e718e9884f4530a12d68c8c52c47b09f18e2acad)
(k 9 19 0x1062aa4d8870549363e8ab87524e508438ca863aca9d9261bc6691f4f44f88ca5e0fe31c59d4327aa992a1622a64f8c71762ad310b093e62856835887284e718b06515327d2726e15c26ce70bd1266381ce5149093627ca91624387386f2ec49c8f95714255ab63d8a71271ce0952d46d050a760ce24d2f24e27639d674c41523d93624e1364845398f2acaf83684d8f649d2f56c2a44d8731ce0c724cb88a697a0da9d8e749c7d13b334232ad93705bc7b5353b13157c2f45a8a91429784c46d39c8723c24c4f8d492a05893e568488fa194358338ada4e1564392a1ce4184f8e72847b0ad31410e4a84a97a2be558559360a2386378c52d42d45591e15650a6242819410e5e84f26c2b82b98a29a3147f1372b43783e83f95a13655931162638f629c2a4508b507913d24490a6225e2a657c97936ad85485d0f22627386b2423987399a1222d41ecc50ea4391e17a2ea5155b0e71d43683d98a2d45d85683a936194a29652622d54d14e07d15aa691e338438558b11369884da9a0e626d1909f1ce45c9d89b10e23c988ab2841e4ad215a109b89526c931761cc9896b14213643849d5327c4c49b95626e1522b45598e2ed3b0bb0c72f4569ce3d8a7055a4e26c29c4d9274bc14e98a762be0f65e88f8da14e49d3b1f426c29d3139c1eccd0bd1420de9883d9ce0daaf8988e74ec8723c8b89b96713d25e4eca9a9a16b4dcb3873316ad8988d949c4c51714d16a4c4e7215930851221a4398988e70c715629d3b1b41858b1310dc27a2144f49513d4c46d0c2284870ab0da25821c8f56c2f49b04382549b31ca90479527382f4ada5e39c9f15714d31ca99561360da5592f4c45ac4bd313144dc739763d84bd372a6276ab89e897ab6638e72b585)))
(br 26
(br 180
(k 7 13 0x16a2145953b1ce45c214254378994f46c85566c23d45102234b08b510a988a116218e2c49508525ead8c51b45689789793d2b443831c9b0bb2a24a95611e2bca1058a622aa262a09754f53b06910e2bc9d98a09b21c3c93d39c7b)
(br 187
(k 7 12 0x21c2624391e10e16a0e6548989564789b9271ec214ad0ad39c9302b8c50731f44643e90a3691e54c4188713139c9d8f6242568a12bc24256c378f645c7397606d0951ec930ae2b4c7050849a623695b08354c21cab06d39c15e36836942314739322b4a7)
(br 194
(k 7 18 0x2a4638739262ec54caf1872ae31ca595612f2ec638a98e72bc26c508f611e4bc4a89b10a5e85e8510511bc7396a0c74f4ab4c426c484931ce5684f49945c1f52f15645d3d2c227aaa89e96515218e4a8e71ec1523d9060cd39caf93d1560f64ab2a2aa4d84a94e2aa568aa8979ce508578b509529c4d8a14c43369e8e71441ccbdb1a0661564a8aa86392a3d84a8a239c724c08c68e6262a789b4bc2d54b0e71571eccd54d4d)
(br 201
(k 8 19 0x2a623c508bb16226a5789798a26e5586055f34297aca5e4ce862b5a654be859453a5e3684caaa2761622bc55aca39c7b085514264265652be67442a6a27a52d294c44bc9085892639cad13d45c1563d8b2a5e59c539170579322764787b07126c4d49e8a246473aa614e39c579422aa2329e86d11926a484a118431c949431ce1ccad04d9a754c4dcb38f62765695f1372ac2151713139d9509baa22a2c689eb0218e2b4b10b3a6229c5696a28439cd949d4d)
(k 9 19 0x53c5153d1272cea98588ab0a113527a55c63a761bc7b12956c5442549316252c9daa60ab2cead93b57d3106d16510a2ea2c4b3aa6ad93b15a0de2c462c9b9520fc9c98e2ec635670b2962175274ec31c668ae15e0ae0dc9b0e627637956050ab65bcab21c7b53410a2d55b142535750c74649a94518d3142c5310672ec7b14e11e0e64987b1b44ec1eca117a18e3689e92643a5e16a29c5795b15211e17a4d47b5341ec9a93119a5083c95a7385385745c22e368369ce2ac4c4668871192624d4a10871762765592a27a17a98ad612a978a68a139c464739612624bc9b18a3d84a8e728a5689794b3065ac232498da13154cab15a10e4a4628632d62bc24c8f1762a6558f617f1654ac36a62af821c5d8f629a508a726a73ab6de8578a723c4a84995a4c46285487e3d8570b516226c568de14e1ec870a710e18a5789b2ac2c423c6d08f26c6283994e0f629c874bc2624bc589262bc62823c63a5e2c45d8af1ec55ab603792a988651353155f06d2622bcad89b15a73898a2e10a2045a8711620aa26c95144271272ce232988508a293611e3d8a5a4e978aa849a7a4bd3b0cda5e0da2aaab96712f4dc638f60f64bd310588a1232368555b11194c4b08f6a9855c638f64dd6b15357d4d06d06d29d17057a6215e19a478ad1423d84d84995a2d44c45114e979ce08f14e3685702b95e49c638f626e8e956d785941f54502295e508ad17528a4845053d1d44ecc51ec5389788c9b52425d54d0654c45a89898a0da15a3d8c54f4990a291917a654568ca2d45347509d898a5e3d98a0a11b449d3139c8f0b11365142f4c5036a9a438ad0549367386f13119a4bc8f215a1)))))
(br 180
(k 9 20 0x6b25e988b1099554a10194a713e2ac53c5510e4c885155534588fa1565345389f18e0e62ac6391e4a8738ab15e23c509532c2252a7ab62c2214c509ea6e26a9ead653c5689b49c37850d5355c54cc7153098aa6938d0a6e4f84f42ec30a6e47c93956c7825479162498b0931155262a9aee07f24c136ad92727c438c71762c45854d4bc12aa693d2e25acb29592b62629a9ce0fa24c50847a6221c23c9518e05e5584a9552c42bc39ca12ec62a763d84f53505e48f4f412abc9211423d83dac2a68c52fe32e4bc1563e8b51621362c45592a15e2ac9d98a1565090a2cad883e897961284539b11656745a8420ab15e4286f0ce29c1bc8f125311530950a58a7194428c512ac284bd5d336a78b284a9656a49b08512a3153d4c4a68949ce4c826458894b3a9894d5c415eb595347451027d310508ca4d44295e2f45a9323142842142f46cb0a12a2ea62097932675312ead497315a2aa26d6104aaaa2b497a9a13610a568b114d2bc2b5771315ad3d09f0b14bc4393b314254254a139c7b0951612844f4c507b18a0f242850b3a0f626a428fa24e56c2d4428bb6a413249b365849515d5c5311311ce314a7144654b085d8de2ac18ead8871563d8aa836ac22e6509715340a22d41445d10a988d4a9a5c4bd0554a113d644b89211ed5923c190b50870fe31c478ab1624a8a71612764f42c52f31417a47c2ecc527c24cb115e11e5589787315e5684286395e244438bb15626d3b09aa62244e71ec0bd2143d98a2c42d44c8ab0aa1ec950730c7264a709e8b12543289931a5554d1b427)
(br 187
(k 9 17 0x1572bc36e2b89521cab5ac3789304727c6384a9ce24ea987f254638b115e34e5086289529c59c9791e1622544c97d04b59471049a32938478bd1ce9e89d8bb24e27a49cab2a631c2bce71ec2ac5784296a1565e87d1620bd6240ec8528427a2969590a53c2147b12b6c46247131415e2d48f13d2148c8a15841ce54caf25e27c23cab0c7154428b5264296214c696a2ac5881acab1ec951b5310932b42763d83a8850fa10a194a115a30832a4191f4644bcad0ae2ec53a4e0610f68c84784a8f6938a225e1271624844c92a23d951429884a8a598d1b4555672c212a9881447b2c4584cd54c18e21c5789319a3d8b514e0fa1d41b41b5310515848f8cd254908830952b4990990bb144418af2144c42a47b0ae0ae0a2978fa2424f83e93713e49cab19a2627385788315616a9d93921c8f4f54d1192425043085789f15698847893a9a214a10ba1424c44c485254124108553142844ec2549da7aa684398a176ad89f0a112a49cab098aaea989895b39c7b0af13724c1fc9f1ce2ac5895a11a254242989320c46284c9420d2298478ba2c4a71312b60da4845886910e1146687529a5085087b21426424e4c93d2a6988b10579423d8fa15616a214368a91562c4931762625392a2be4aca59732ea674c88b9b0a2629e8988da628a20c80d6302589610ab2a63d83994e25e9c84f932628908ab0c529c5a8b11442c8558b518a1ec714c457ca98bb0a70f63894d1cead821d3109786b4f49083a8b98612a63683d9530d22a49089aa68b9ab6478e74642f45583f8da0f62ac2993e0e727cbb09331c1b4a714d12254c1265a89f1b45d82887b4c41b4a71560f64691e4a84ec931212bc558e72b427)
(br 194
(br 19
(k 7 13 0xbb06754c1ec1ed3d09793b1951906d16a2ec5e92a1c44bc14e26c6f34ea98a2988a995a11e3084a8952ce9d8af4f49083d82889554d3108f29c2542764aaa61ec4182a45aaa617a4398b15e478da14f1369e95a11e4f44386b0a91b4615341575353b13e56c15e3682446d2542549b1311ecac8cd07318aadaa6121534610a9a7a56b2a18a6343689b07b2f4254a706d0e210e5645e8b514e2acca8510870a24c92aa684c8472b44b)
(k 9 17 0x2424bc132328850e2047a5e5ad195345349792a29a8b8a098a9e8508509522f4610871554f55b09dace31c26c578cd92f2b44856b17317aad8a693e3149885acaa91f4dc2b4c72ad3d0cd39c15a142a7a5e5544a4e731615a578338e61762ac6388f27a2a43a84bc42a7a584ad06515acaa9a15e628c23d898898a5e4744f4a782ed2f10e27a3d86393d1ce9aa624748bafe1ce4f40909e9174c595054a5e30815c464d4a5e9e8692c228473a9a288568979362bc4f49f2d632a7387394203da7a4a885142368578bd0851321564a8a71b44bc3d8bd0a72645114b1320da13ed787b5fc2f53d19c6bc2ec314af1ec4c8ba0ab2146346d1c53112c09794e989321324a85598a0a12bc7d15e15e508a91763146716761c27c4713131c7b03d92a2ec5a8538b54c4348cd10a26c711310f64ec55ca730e0f6638d79ce35e39c338e618e2ac0b05726c8f0a711e1cc6289b019c9b14223c7b18ab38e756c22e5847390a1ecd885789b13d167262cd91e1422ae338f6262b8a9a0a134e9887b1c41ec63ab608f142cd8978578ae31c8b8e74c4ad8a58f656426c3d92a4c8a230e296b395aa989e94d032a7a408a10c256c4ec25e504c090218a989214f431cab1ce13d2b4508e7232314611ec4f44bc8c89e8955346284c9ce3d84bc558e710e45d7f4c4510738f628417a3d84c8da10a038538de988ad12c2542a44c4638ab13155c9b0af2847b07b3144c45094e2e61ec4a95923c0ce3d94f56c1420f64d82d52f23c4c5715346296116514b1cea69592c24f4b993229aad8a22aa31cab95a14e1eccd54c19))
(br 201
(k 9 19 0x2aa2329798726e1266384dd2f27c9484d92f24e738a9a3a05749cc184d57331e9b95625e276b294516252c59c852aa28a2ceaaa521194bca5a4e2aa4ed3d09789e95e948b10871ce9d8ab1ec55452c8caa64dc7389ba7610a2ca9e8b38851ce4dd191ecafa6a2be8b83d842aa615f54d450538de284578ab10e09554cbd242478cea6a0c74bca8a6a5c4b094f1ce574b3aa648457887264464be848a969389793b2969e8a29881c4e732a1421427392f1ec2855507398e5685089529613214e398aa88f4ec2c45095e368478f618e2620f6b38a71449b0c72b55306d0f60da5393727626297847c3e9524e4584af2626384a93145d3d11f0578da739970ae12a25e53c7b1194f4c7097a7a9b84aa2e11e39ca707d15e1cc54c4a8a71444bc5892126c23c2c46d65454c7b4c41f0b896a13726c7397d14f2ce8c98e0da5384d90a12f0af464b50a72b66391e2b647cad1421ce6ca4ea68478a68409323e895062184588339312842c4358b99424289d9a70aa62821d2f34e18e9d831d3b25ea6898b0e25ea984f92f094aaa4649798b56c0ce50d535356713529a4ec2353139c0b2644c723218e988c549c7b1211311314bc9d8f60e749d4d0950f61b5530439314bc8b893a769e854ca10af23c5883794e0f6628ce26239c2f6254a5a62a98b08c249c4c42554d4f4990a90fa1562ec4c4b52541b519087262508c52145106423c25e2c457a7a98995097a7a5844bd315344c48d13e2ac2442552739c8b89389e8b10f627aa68b998a978ab14d45c4c4e71b45bd5f047847cad10e1ad4d1ec6104790a2325840e64792f4c4588da08f4647b07b0830e69894f05a9069d83d9364a86c94d2b429eaf94b1271ecc554c27)
(br 19
(k 9 19 0x978a98da10e1b4950b126c484ad1272ac1b4e704288f24c3144dd3b1ec1ec871291564f85d83d9622965a84c94e978538b50bd254e70c529625454c8f2deaf842a2e10e2ac578978e70950ae539320af2c4439062ce4848f01bd53464be94b4f45105a8bd306979290bd1ec4d43d9ce1562ec5387396a4d4aa873a7a2353b22e4da6225e39c588ab13723c9526c56a7a0e64f8ab13d39c7b097a7a39dc10a78f6276ab84d9b22c45aa4e57c2c51704992a2ac1814bc870e633419aa89ce45d3d05a8b125442896368242568bb0ad4bc548512be2148f0851c46107305d09f2543585529e36823c6d1a41624a8f62ae31cad08f13d2b4af08f06d254cd02a4992543a88f95a45c9b54d4d0368e706438825e39cad47d4d0a20f61325e9210438ca368710288e225e8c9369880594c48f8da2b49929c1523d84ed311b45683db1e56c5589394d54c262176a68f62141ec988da9786693139c8f04d93221c14e3145aa76368ad06913b23c4ed311ec45c73b160f639c43ab62a60f69891a1531ec39d310bb4bc3a9170514ed27255cb0b50ad27a39c7b13d0bd4c54d14e11e0e2988da1674f41223785a97a162c6a620f616a988a7156368988a9ac20732e621d4d4f48f0e72b49512f1360bb24e54c9d8ab2547b15a2d4334989ce29c09a18c5392a29a54c49d2f0ab56c54c1ed3b2548f0cd39c6d46415357c2f46d31a4f53113b4dc2ed73315bd0568989cec587387b05a94e9885395631456a7656c23c628a91310daa68ad95615656a4e11e13e988ad13139c8b8a70a713123ca68da5788c8a988f95a2625e8f614d2623d9ce2423a8ab0e757c8b82d4468a74c423ce74ec9b6bc14d4f411ea68cd39c27cbc98a3d8a70a215e17a0b11ec4c83a114594a285885d5746d13d484c513698839d4d0b290a2c45aa6229c5d454c9791e368ad465a1)
(br 215
(k 9 16 0x26e3389e98e4d98b05718e5788ca4e26a56431d2f15a73854d3d0691629d84f93b1ec4f4e70a716226c5aa5e11e1ec7386d5142f4214af0af95e29c738e615e1cc24b4e1261ec4704a8a25a84289912a29c9f09789518a4c84f90a2d48f4d41b4b097d2765149e95545d31097a7615a1e4e704da5e4ec254e70af2c490a7a27a14e9d98b047a7a578a11b455473873b2a25e39d3d053a7a1ec508da2584c87b0730b526c45caf4f450a622ae3d898ace39c8b93629c1ec8f1311b42acb383694e39d3b11f2ae56819436a320aaa7a988fa284214b107b3345695ea987389e8e71ecaa84bd191624f46d0e74e411e29c6d2e25aa4ea683349e850aea1ce2acad13d5144653115b3147b16a0ae13d31445d454c41ec9f15a2627386f07d1422b41b4e70de0f626c9f5348514e15b29a2ea5087395a3149d8f62d42846d2644bca98a1232232204309711192854d1451ce1ed3113b25e27d210e73348f68427a978126a293d4bc588a2142738978b392f56c5153712f49c254979ce2ac7b033ad654c54c97a620a98f63393e1321b55f0ad39d351810b510a36a2e2326c49e8aeac24e41b5554ec1ec4c8e709509526c27c398fa17a52d3112f4653d08f1842c49092f2b4508d98b38f6464368262369329d80a24da621b59f03d8b11f4b083da32284af1572b5531310b51044bc812e223239c5453d1441ecb114293a9a12939c3341d5752c2a684f47b51411e2854532a9883d8589421f43348f02c8f25690a2325a8ad9372be5ccc568419)
(br 208
(k 8 13 0x2621d4948a28c5156a9862a5e14226ce70704e72845889e95a5154d03aaea51462a763d89e8b094225e738a998a9e8c50da0a2a592f16212f69ca14c454c9795a17a1422041956528a3d8558da0f61ce56854840b8250b96a690a29c0ca058438cd25e50883020a9a62c8f93126c2a42a46d0559424285394d0872421ec9b5945116a2ea534ad08714e6293227a2b4a991903da7639ca994513d4a53116107510a8c85124e1ce1565d47b2b62b53d2be03ea7a36aa6a68ae87b1992ba4854d07b2a4514ad4bc8f)
(br 222
(k 8 16 0x5e8ce2a43343b22e2140762f48ba62288c6ab20fa10a39c4bc8f4641953d28a26e4f53509e8fa3a84858b08f2824bc6b0a61424184893629a2653512f2153109316210a988939761365e8a68bb39c10e9d9564a852d2f2a64f4c51ec232ba8979ce514ad09b18a49cab93709331c4384f453aa649d190f6284629263684381606759c59c4da5e25e5385e90e4f83156b0b9a6e49c639571ec3158f2ac2ce4bc638f629a232978a12fa4a4a5a622325589393718eb5824cb9a5e438a205116726aa9a622b55f08715e49c1ec438af4c421c6d13129c569cead869c5586d0952f53106b0bd25439c5e9365642a44d8762324f57309558454ca114b3147b16127a5688c8c527a2824a45ea6263c4bd4d0a723e1362fa3dace3155303697126a2f53114564456abe07b26c1acaf14e2b4e756c19)
(k 9 17 0x952ac29ce711e2be8b83989f18e14c538ab10626213e2a2548bd122738ab23c27c5598a3682556f10e4d8ad02552f1572b45e84391e47c57a7a25e93831c389674f44f52708f27a2e29396746410e9394213d49c5c5192a223250af22cab0a7606512a26c58831c6f2b53b13eca8c395714359c53cb3aaa2ce46423c9b49c31d6154c1425846107d12a9e8aba4e2c2b89ce26e26e12c870b11566392713715c2c463aa613b2546f15708e06e21c9ea4e4dc9f09317627c298a78d62642c49b4bc15e9e92f17673a623d83392f12f4f4b5a9a4d98b1371cc1b2a9a4e0ad24c629272bc31c8708715331cab95609e15e53c24d6717349d53049d8723c870870a14c4638b116a29c10ed494b24ea6a5e3684bc2549326a8c94b09791e2bcc19530a118a338c71ec13c1ed2f21c24e4988515323c314af09321c31ca9956368a20ab2a631c9b9674c45695557c11f26c3e9522d45d84d95e0f64c8a70a11532bc53a6212724c5d8a71364a8ad39d5b0e710a2c4438ab099021cbd4c48f08f4644a8da2b40ad0a55532a2acce8504952ca51561049aea32ac58af0ca2b519047a7624e4a82b84c92aa9858a5e988a88a90bb4c4e7069d315ec739611312aca113714f50455d6124e628f62a62645783984d4ad1624d85548cace578aba4e18e438f610e1754bc7b0a1584b584db2a2a63084f92f49d4d16b1372ae49c7b2ac46414d2c2b2a324dd311570ce24e9788c98e21c7b14418e26a468b3aa6988ad2aaaf89385aa62262578a70af2b4e756c19)))))))))))))))
(br 86
(br 103
(k 7 14 0xf20a28f609e5849b54c1ec792824841a45e8b50fa5148fa66136184136278fe0e2638a90e62823ca42baac2284584aca321029e8acb0a23e48545121504750670e63282d8b310623c24c478e65a8509213153b4bc1e45ec3ca5e59cac921156159145584c0a5e1e4b894117528290a762522f6c09670e22acd88978f2584b894154d4d)
(k 9 19 0x1792c29d823a8ca7693851d2926e2522d8d709ca3e26a5d4bd31d2f13d4bc4d89a98e5553b30625ebb826d2f5ac458a5a3e26e4f8af12f51d5705092149c51d1f2765ecab8909532bca284f9b24cc22c97858a4e63a861ae0fa26cc70e64dca289da425584d879093254a594539c54caa8b59292f254c9e95526e39c49a860c239ca5a322bc50cab1472b65bc4f44a8710ae53c5898e27ab48b793b30656d4315324c4652118326e4854b1b2938a98a7a5e4ec9e9214cc32ac088f05d5141882eaaa34e7389b89eb36484a29432b64cc9788f1ce4f89d95527a59d390a295515635c9f27239d4b47d4d0738f245c3f88bac20a95444a8e20f2255711a15045a4124b48954a43146b8629423981089491f10a308e723c55c7104d4bd23ead8e731c18460c4991f18352c7b13b56c1852b0d9126458398931ae1882b8931c42f424d3b0ec1749488f285774bc0ea0c28c9452aa5e4b089e8e22e88512f1550611d45d2725e439c5593d1c44f0998e25d44292a08e0f60e6978ba5085547125e45c9089eaa23ca9a25e2ac4d8572c4970ab85894d2aca1858a8a2769b96145c2862851727a584a088205a90213458a2e504950812822a4308a12669484f0a28af45c9d9194842ac504b508ba9a1049f0c2296a18a1054c9b27219c4b93e4ec6396213e14727d4d48428e18e4e4bb88f26e9d8f610a55af639d1f0909360fe2423388f0d931c6283ea7a14531d1f1ae3d84f8d718e2584f8279423149e86917a2b8285530c28c807f4ed6b1ecb10485431340e6b08d718a9484a53b4f45146b85a8428f84a91e0428c8de17a27aab89493916a8f88b0814ec62a2e161184185192a2284e74bcb3))
(br 151
(br 88
(k 0 0 0x0)
(br 71
(k 9 19 0x13b1161ec24c9e92b03688f93e6297a26c2644a4651364aca10990de21c21c9f4641ecc756c13d314b08f64ac8c86f13627cc29760e70d637953142538194498872849e84d93e29d6916a0a956c39cc713b049a768c96a1ce4b84f91626c27c56c729522322a4971161524857b136232638f627613b464b09292420ec4ed1f1b4a188b29c0f68c92727a26cbb53406d0fa234931ce27c4394e3944881b4a723e25cc510a1761324ed8d29a69c438852841b52b27c8f97b07615327c5b0d656ca189b97649c1ec972765e85089f15f214468c726c0daa984da3e0da90839d1f176288ad89b49c54d432d53104ec690fa514a910e4cc2849b18e081124bd13b2d42845487310e1aca733c33c08cad8cf58c47c7b12950cd98a985db664841ec5daf622c730735dc0754644b87b2542f68f84339c48839d610de2d52d0398f639c99a520de39c3302c28c8de4aa3a04d3143491948467a7626226a279362c631c1841eca94cc4cd4321cb3)
(k 8 17 0x1ce1ec4f4739660952325994e25c2ccd7169124730a20f42e8970ca1d44ac851ca26ca10989662846d0931420f22ec3f93629c3684d8a72442a45992e17a24c29d1935c1e42d4b330a5a46281e4538422d53107b22e13e45c9693b09e1bcb32ec5843c92e17a25c5d86e39c7314305087b1cd1908c8e62d48b9351ce302afa621266b91f5355307f2422ec4b82f43992e628c285e98a988a696a14236852cad87b0bd5ac9d90e08415cb593e09f15c2797625a399669b84a80ca248e621ca112229c1c42da624a8d91571849095325449614468a18755d44b9421692ae248970e29e85e922026a42488bd3147296605d4629664c5690fe24c7312225c7297609510e10e628d712e15c309660c52cca71ca2881cc2843ab0a598e50aa2446b8da05e8e66286d08d2cc1c4952a5290989192cc4f48c88c94e3e83984a8791f4931ae04d1b259936232438584952a45e8288b32d4c7)))
(k 8 16 0x25456c54d2746423e49d195c48118a64426c2f454955205510e712627c24d7707531c47cc50c72ac71127244244558bb4c41943e91f2bc0a92443f98a20c21d8d2660fa578a99ae07d18a4ec4692239ca707531c970a911923e5784a95604aa4ea984a93745d3107d1ae4b81564ed5b1eca1a3a0a74c44b9ce28855c62aaea997304b97ab58c68b52bc6c487157296b1a2e19345c98a8656c4753b2f609f534b287b2b639c8e93b4cc6383e863a624f4bb89115e1ac26ce747cb3))))))
(br 93
(br 102
(br 96
(k 8 16 0x1ce1949484a53554ca389a9214ec5bac21c43e8948909432d65d4a6a764d42c2949452869987125aa493908d929256a99350b21942fd2108da2e59896a6613629c714f42dc948c589c91e958a62fc538a0a3628459c5085ba3631aa628a2a68d88d96e4cc2dd6b0652fd430389274e41f463095a72a192111b60d1705393e5982923292d27d4706539d2510a4ec57a8a4dc9e89112e02bb0a1535145753c938b71149b4b42f56507b08a90842848a522746514f24e5b4b0959282534949421544b47509692e26ca39292cce9)
(k 9 20 0x23c5e83894e5b8bf2422e45082553b14412aba8b91429491d13b18c2764a8a113b39c9909909314e232479291292844a4b946c2a8948f214349c2648d92715c55c968c74ec29d2113b5dc36446c50a524649f11b39c46c2cace88daf29d9334e44cc92a8e14e0954849d28609f1f4498af13a5e8851625b8f6a685b83985e94e0e2498b14645f85b91b2545c8a113b0734ec8f2665b89d84cd3b2dc8ea3615ebb85ba9212b24cb914250c2768d89c8952dd6b1ec4cc4653951c1ccbb85ba364aca7a4a232494a1811d1b2842869c9727384ac4c94139c5f4fc272bc89f22e02a9721d47d08c8fa2ee53ca146c9317710c27626c50a364282bd1b23c0fa28429e49a36165530bf27c27d4b11e39d250498498a9a76a689b46c46d4b1790932849fa563188c82151924a2f49509b13a46c7d13b62c4796e1ce1ce1329c92562c4ec9308cab62a63dace24a56c5304ca2e47892892a325ba664b84cc579772a629c9f22e01e31c4a8911ec3886b14226c3989b93d23c0fa28493172379574ec4ec9709529c2bc4b8c61190f64a55327c24cc28baa9e23a25a90894a4a10a9c8b12765653d1251c44e4b91428ba365984e93f0a12b609531cb30be07b142ad94f1ec5b88f15e4eca2a7ea9a5a25a25a598a38771ec2bd3d26e26d411474cc18e5984a8f64cc479372924f44da9a25a13aa788f2924f4579371364cd39159159524b692e28a25a4ba4e0ac92e9e84b9664fc9ba3626e0a153c59842a9229aa28a2a7a3d85096128a2553f1751214f49b92e2922925ca829482bca125a2a65a4949592ca2524b4a125c4b49114324e90890a8e16525a46c975041f45f85782bd7128231c7b53ca29214fc25c25d411422ea9b853c9531cb3494252ca93d30a252a28b51b4e9))
(k 9 30 0xa107904d8ce1e4650b4a621c45a481154992823e8b116a1362524c458a4a04d93e5097e428928d26c88f4745044b92f0951629b94b2be27a166978930ce29c4286316e9d80fe4999e25c254988fa2820f62dcd917c4286907d2c49ea3a12a13698a528d823d1b25e49442849424a33c7d3024c87b3651d1829392d15f12528a2745aa5e2149a88f16e56d3725a57c2dc46ccf093214236928cf26a214c14eca581b263a7699892a5604c99e8d83291e2151d06099e9393690824c909871525cc2769798216ca385713b49c20c7709ba42639363982545089da6e5649b45c4c44cc2a51b4841324da4e2d51902d5312725043086d0b52723ca365c80e64e52d46c16eab82d23e9354c4909371895051b2728e94b099042a622e5174ec60943394050a52136928b490a3049ba5e11d252979251668d88e9621534946789b254d91724b49091922e4884c51711748499925236464af0af0732e408ba76a695e0ca2c226a509191192c4a1a9a292465852e42bd211b424d771395a44d91d37c738e9))
(br 89
(br 107
(k 4 4 0x12f19a918265232d43352d)
(br 102
(br 141
(br 116
(k 6 15 0x102428af1822445089b0c719caba5a2825149f93b21c12e3588f15eae9612ae56c5052329e4993922e56424c24d454a53d031d3b24c8b88614f4b4af9295bc5d48ba6e2ea2464992915e4fd25)
(br 140
(k 8 18 0xa7926338d50a694f25242858b2a0deac9771851291ed811296b453d3f0bb8de47853c630a1354ac9ad033ac61cc539333025dcaf91e2c2534bba524faa610a3548713f2724b4a785c8968c24fd4d091282948ad92d18153c535730c2ac64fd5715f47d5304789f90e4987b0970dc39813647ac6a98b992d2a6a78b084894f26d295dcb70baa9a13d1222c4b090a4849c89e895162058a7a4e48514e38aea2422547524c24211e9e9265a84842147124d2d157161234a697124211a1c447aee28424cb108f2ae2c46f4d431c32e63aea4dc438a997329c215a1316126578438a998e358b0a663d8a98302d3aa619b346c09b12e29aaeac293f24427e26ac281aaeacd86558454c54c4307127a3589323ebb921048aeaa089a94153406a9a9625b85084393316e4a5713553b)
(k 9 21 0x5c44ec498b51aa8e8b128a1614b49b84b44d2dc4b4c291e47d410a19673222f4a594129a5dca2a7247c9ba6a4fc654a28b0a3e23c6a8614a428223e94ac225223c9fa3a2829d98522eac85e856d452e2c48c148cb28b8a82908b70b28b522ea7a9a29ea9810a3325a97522438a826e53b1572eebc89084a8414ed610c0a5a112a2a720f60bd5048f2663548b97213b2bd35141564246bb82aec092a0b558521172354a2a762762bcaba2e8e88e9b323e08123ea992d09b15227c358c71ed771412bc26c5791d0b753c4a9261261ec87048aea2ea2eabb91d2242eeba88d1023e8d1a822e4608d54ec1b4514af29a354a09752c22ea63d3b48c47447575242534608b91212549aa2e94a7a1814a44849d848d4d276a78a7a3a29e48d5f09f47c47c711233044d5291414dd6122e50829c49a8258c5051d1710a992358c8fa824cc282afa3a4782f5535644740c6ba84796157d412dc5e42bd5945c0bf94329eaf857c910c231b0aa0861d6527223ab7a461368bb5a2be5153f13915308f4e460ab20932be29d5729e126b983da662be8fa8a13e5cc5b9174742bea2a469485789a8504632e6585ad09f09f2828f91e31a5651757c9f87b48525)))
(k 9 27 0x1d54928a53c728a99aa0b728e0cea99451ecb1860cb789f52c4b15328e4d84d91e2968b818d4b28a35a4a24a9b8a5894a9228e9293f1295ec9b91729e9081ec514baa521264a54112928e564a7939524e913e1d25b8a9a2ead847a823386395e28a94a7a5d419c9b12a2842a82bd2112a2842a9415844a4c10c70ce28e31caf1362845ba9211e2ba24d2929a9b890a7e53ce916528a304baa7245d3b051424d41484e91aa276b0953031a4ae193717b2429f8b90af4f48b88f50c24a5ba6a16e8f825c3d84ec5a87b24c4689104d10e2546b0892bc4b98e12225d4502bcb510a9e89112e16c4a92523c0cea391729e4d84ed611829b8a28ba92a9483f840a766a9d22e52d1254748c82f5732ca6046c9491812a65256d2824f451d2d147147355190b74742929682856127a6093915311e304b398b12e2724749496e2924e49494d51d2526c2dca385d4b718d51d251c30afa4a94a8a252a7a9614d57c9c82dd494a48cab629e1aa2bc3552d1c153cae8b12ca515611195b4ad93d1b2504a48285293044653929a24c8f91d4ec3049ca2e998948595214e45845354526a1351ca5148f4a415e2b6a4961514728ca44857d4950c13d5849c912968a19612723884a4a18ca50821c15e63a524294902cada5248f0871821c48b824cc713e304670671bb31c7b03991f0fe3383195e13e21c8e8975ec51d451454b48f26c15e9485fd29304b194352d2513b3541ecb909fa962529d95b12515421ca7b0e27a0ce9d93f58c194c107b1432b616c4a94f4ec58c9713b1ad2d0b90b651425c33a821ec9b3a523))
(k 9 23 0x9b09b07f091a7a9498211a4591912e021ccf24c2425688f23aa099e54455529067b028c8a74ecc72a406b26cc72d413e9e887152578ae9722451b0cf15205ba762e43d99e2422d49b0fa4994923e214608910c12bd3305b8932662bd3b2460574a5a824da624a4c123a2e52d0aba528b8478990e654c284b7292728e71d2065c559612b62bea7a4232e9a9370bfa429181234854f5849ba361574945fd2f2823545056d4a44944e4948d52824bd1b26aaa8e74ec1ce2ce39c8711b2544ccbf16292894a6e2929794f5a49b23e1290ab24647c5b8bf1620f9390952522522c45fd2307c73a4a082514d6a421a748c5152f1ce2425b852d21246638964d8e50614650918834d44b0918830874cc8525447cac92f2465ea4a39447c8d92f1550c124a47c3d8995a452c97896b08c584b26d2924467a620b112f57c46d290852644c5592445f9211ca3545a8ad0570f60b72fc73a760912dc6515131c5d4a2a422044bcd515546c1026a91b1ac31c408a7a36354b11630c7242338409255449f83d9aa46c991ca3e8264548fa2fc9099e2ac31c5d4d50672621565045506aa5e1429daa25f8428a91222d45684a0a92fc411472462dc2a2b4af656c0934bd510de1ed3b1562783e8d55644bc949574842dc9091625e8d825cd5156514929624d84fc285291229295518e2245049495a26426c4ed253542ce948c72aa2246a8d610a558a793b1625e49195b25e8d80ca42a4a2d431c548fa2a2214448428c72c4389212b415656aaa15a15635494921214245552844b143167152354408991221aa14c4d89f8ca58a4a1aa449551846ac2244a52523630a5247d16ab4a6215a2641fca133c16e989ca39c87474d9)))
(br 85
(br 107
(k 5 13 0x13b48449c0a68ca4e4f47d262919594e4749251254b48f8df)
(br 103
(k 5 10 0x46c5053911d0ac91f31d2146d3b11b49c9b08d9362f84d8ad24213d46cc11cca18b9)
(br 116
(k 0 0 0x0)
(br 108
(k 8 21 0x950a08a098e909230419672764aa362641dc5fa52938938e60bf0bf0b137d230da25c870bf1cc21c5acbf2864489194218e98a3a053a622924c4a108749459cad24225d1d2dc0f6a984a8bcab24c5251311e4508951629d898a720d6af84ecc75141c44c48915a284b746c9594709892515a25c1ec8f96e57d7f0429822b48f8961dd2102fc4aa62189211211cc9c89f4a457c225692aa2842149289d4c51d15917e2843051f1622829094749c52c0b292a3612546c9524e47446d2123e0c129cbf48c9b)
(k 9 23 0x2dd2b04c52d12d12d12d24c9b0fa2b4c70c7494438729728d8a9a2e6a87288d93b12ea993f0914b42a43e84992239412a394850c21dc83292136968728e663896ae618e5f856c2dd2b3945aa2e2d2b1a3a24a0a94949494231c6289323a2e4af1531ca30612b26d532e6256488af31c8ba4e02551b2aa4898e2bc5c94950c8f810a1224f496896a6219106ea492d284af3946092904aa5a4a44884a9ca2bcc704d8a5a620832549115e638ad18a2845ca360af31c9491d494d523e91846d314840d61362a55109b1f4398b527e474d512223a95921464136a3841a9a47c9a820cb990a23caa89723e8e89fabe50ca98a6a2e1534b48e8bd073284b09512525c89f845d3d2b6a983e9210b9284aa8e650d3b139282a280fa494b115a26a494bf25a504aaa3a52c9e8554b928e162a593d1554e44383e8478bf15ec589b8871f42f8410ba2fd4b1625083289c9ca4dc5a9720fa638d549c5d41f4930ad21423caf2f23065955514715e5fa3a8c89d86a9352765849295e9489589e95e28415e5d47284296a8c89ea6e93843a869082454116507d24c23caf0d609315a11e429622565fa3a0a5a8293942162394b90b92f51958c27e2e51924a52c9ea3e13d122464b115a14762c9096925a4d42d45ca724a42e496a7a54d27093a72b1a2e0b952c5f89ca7a23a4f4b113d5841625791d1428f951282a2a46564df)))))
(br 141
(br 111
(k 0 0 0x0)
(br 115
(k 5 17 0x2b6408b896e9c8613343c8b11422462bc9128a12325e1e52d2a4a88b523a45c94931)
(br 77
(k 9 25 0xae0d624cad8f632a122a28c29455044f51d0a988f15c1c57916210a2a624c7d0bd23c7b15947d4d0a68b54649a92523a2ee57c9d8af485630a7a4a27ab19822821cc19818256d7911e31aa60c6218b925c1728f9194ccb703055754c17956c5651f24cb19330c629a218c12dc5353710e4f89c9212ee9184b52502f47d2dc2dd1f0e23048913e2f22bc7b12e0fa252b3a465384cc5383ea4a14f2665853d2724756704790e5ca46464534172b5a661443d93b042ab64cd532ee5b82886bc8f06b2dc54c27aa9ab6ce8bca762b6b389691d11d674a796748c8909524a5e45c89d8d629a48d672323d82e54d15b2dd1f24cc70638790349824ed2d122428934f48e96e25a24c9515a21c9189f1722c424ca712304cc948c69189296e6095d25a1ec4995e04a96e6392714e48c5793a06b12512a4998e21c4f8a12a41c44f4c72d4d525e01064e8a6952a58f616c9b95f4ec1ecad13109da629091d1672964c52513115c29c63043a4a49cbd48c132234488bd48c4195f26e24a549260f20894d43548749450898a5e1254d51d1252c430429a4ecd695925ea5a625cca095f23a9089d9212b64dc8f95a5b83d8d51314849f36424a48c126284adae648c99a521392242bcc112948c99a7a07d5cc3052512a28521334b09550b110e98a2e0908d2c293917a14cac86306525e1211949c9250f221c272aa9654cc91a764d44cc5949089ca6654c509234ec4c51713160d451391429385e8692aa4e4a2a7a60818e608c2a4258d332b249ca9a3e14e08f2662545ba824c490a722725e92613228a4cc9089984783dab2a093d1234846098e1824cca991d4944e5194ec9395267819c5149e95925c9295e48c0f65784a5452aa4d4acaae284a7982464495171172d4568b11724ec9888724e29ce9)
(k 7 22 0x24607d10e2c49588d244a72dd311212b44f8953649390633c0da33c2624acb497329c4489f2be28491a3a254d924e4584bc678979550a133c9086786114e4392347421d2712a08e8fa4844a94e2144e8b11122dcc7364494d50cf3949304b96a668498cf2e424210ea793b13d4a41775055b47c27e44a4a304cd2624745b89f24620c6a95e46448517))))
(br 139
(k 5 14 0x579429095e17e9284696e48c9b0b752c214928b51accd0cd2e44a4c110622c988a7)
(br 140
(k 5 13 0x2d491a762f5512ba938a5a5a1ac4585786ba7622c3594b25a9c95b14d4ac43933)
(br 65
(k 9 29 0x5ac7397b1252629d9372fc5087b11d262588953649791f24e4b4908c11ca1b2678df1f418e39c4b91f13e33cd925a4dc978c11ca484c5825cbf14e2d44e8c725a484608e50ad1826793725e47d3b028e3d98e29c4f80f6b5aaa679b239d2709718e2745a8c11ca4846b11d37c8729609ca62494d924e37c7392119e488988b135c14e25410e9d8d50e65f88b29623a3d89f36410e568bf49c7288e99e39c6f89693b35d2305f8e716e1ce4592d24247c938c11ca3e8df19e063a3a2ce48498a76284679b22d4608e513e37c09d9213649198e3d8bf1ca39c4f8df49c4746b21ca585b9271ce37c911ae9980bf354a28a729a3e82fc1ecb11f52526a4c44a94b3649c92d24e2d46089191d2448f8e524223a6f8874ac52c4392116e16c458e713e24c8f9372661ac8e9232bc1622dc4951f0b74844952706a96e1bcbb95328e24c3d85f9124c4919214742dc3988724e3549f07d13223a484b715a5383052128e4c44389d84a8912962fd2526a0fa90890a6291829a9da425b8b092547c274428ad07d4846aa3a639b224e6f8e71ae33c9b)
(br 149
(k 8 25 0x2ae5b9431f42be5f8994bd1d22c918cd24e04bc6aabe49c44a4a1aaa0a3a0d54752327223a9082b45897e284909372dc4a4224b729c4a8fa4c4494913642dce523e49813a508474d54949b94b0949429088e8a4892a766a8c111d2244ec4ed294844848eab25f94f05ba76a291f092a9a284cd12125425c5555b29a47cad24e2c2514475294c4d926c12249c5f84c53b1212624bd230ae15a24291a3a0f24848f8515214c4b726cd91ca123494cd1166383e89b24e334df10e2e4738d7)
(br 145
(k 8 28 0x4d898a4a5149b15a13126d211522c47b04d8bd1ec5a8b10e64384a9aa3942524d84b89c9361ae5e8d51623da4e1ae4789488717a2c4908d715248843a3e13b2d45399a14e5c824a538a92424d8e916a5146684c9722766b91f24c2ce4e48f8612b41f521126136449311628e98e1ac4f88b013a28a21cad2b659c9891618e4c8359aa8e92929626207d21c10e9890a265250a1354978638d54741426a92613b4954f11d27ca28979292aa9384d4c110a18250a424d9b23943d84d850892a52354a29d24f4cd1725f853862c8b23e8e9271726f8e704ecd912156c930b522c638c1136678af)
(br 77
(br 103
(k 0 0 0x0)
(br 152
(k 6 18 0x9b91d12131c66c2757726a51c8e82d57d2c29796912f13aa994525250424a3ca6e5b92703798358ca094d4dc2654725266c4e96e1832dca70c60972dc538f60c72245aaa627d1f364738d7)
(br 96
(k 7 20 0x27c21c93a4231c0fa2749ba42604979792dc205551254d424e494bd9429483e95a6c8af1be51409486520490a8a594af13a149514b73342dca28ada8a28aa995e4ec5693d29649caaa521bc4387b14e4bc4f9251be31d1f)
(br 153
(k 7 18 0xa124253ca29350b3a426385f92109d2429d94549424ab48b7474d909398e474a90c747c12d2dce912d23e49c9726a4e41473a4bf4944f8c723a668b3947494a08b5a8a2445a93926a7493b0e94a45b89f242474af15b29a6f8d7)
(k 9 27 0x7389491f242a6894a3a3361ec51c9393719b1ae8f91212e8e8431471cc0ac935dc23a9789f1ce51c16e39c7b2ae25c892be4dc1475a42dd1d29e39c1b2ee25e39c5cc8926e53c7b66c0b757d692ee10c4f8e712c19811d31c5f8b91aeb4a5e4dc4f8b4a8e57c5311d24e39caf857ca3ad2cd83326e3989397324c26e92927242a6af624e15a2fc7394516e2d45a4df29a2e46b8b98e749c475214bc18e8ea3e4dd8311d24e14725e47d6925a24a4bd1d24239c8903354f24e5eca298b1ae2e4891cea6847437a5e2dc908b915e3343351f1ae4dc7392eb182ae0ae25a4a440912a389492e57887025d2d0a28f9290f62e4b712612e5154905f84a5471ece92be25c90a9e668d711f4744749f26e49c7392f56c4a45046c857a5235c73a8e31c6f817e6a92639c4fa4e09f16e448e728e9282fc638b9354548b51ce4b46b8df30a56d2f04fa529b815e669d24a4498e72928f82852715e4f49a8b515b3346b86698e1d24a4738c747c6fa9a0428a117aada8e49ce90ee31c9a8a73343789f26e4bc8f8d716e37c8e8f628a2b69691f1222d49793524a2dc5f08f857a4a1c4cd2724d4488a716a4bc8e86c96e37c638d726e4baa6129051d5349490844a8a56cb094908153caf17228e5f99a2d46bad614d1ce9289f27253ca292f252a589481628e93916e584d92962726fa92142aa88ea6a4f44f4a4a424dc2925f8d749c7389c8e92aa53c9a93d0b3a3a948a4a424dc7b09ea42a68254e910239c908d504e10c288748f637c6385f24e59caa8b926e25c8ea5a1492fc9094b16a14e5b94d24e39c6b88e9be56d2f0508aa8932dc2742a49131c1e52105ba42539b22bc738d709737d2512147d3b)))))
(k 9 27 0x1ae2e44ea9615e29e6b86ba962e4438f6938b52d656c358594af25a0bf1b42fd2d12d16a2f48908f16a90a7625c09d8c25791e2444a8b912e63815e274892529d96e13a15e948b514731c2bc4b8bf2dc56d3352c16c4a4af4940813544852528a09a4b88512517728e25aadaa65849392112d354a10a12e4af0c72f4608508ae8adada3549e90a1543287530a594284a48450890feb8a4a4e44a52128a102284bd0a12e4bf12a1252844a4b0a5a244514b2a421424b8951723049d1ec1cc9284a49292d1eca112a1422dc971822d412e5a98e3599a47c1251242145b90e1424c43e8ca08757c554b7274264810bf1a42869089d94e16e21cbf1cc4945445895a6f8989228e8c715e2e4938cd07b35c7382651d2423946393726635c5c92733c8b06faf627c5f8b704798e5ac4c8df5ec5f8a916228453a9a27c5b93f12e668b91ae39c169474638a927e2d47294526e37c25c9299a4c421d331374856b17235c578d60bf0438a60fa35856a8616e5385b98e8e82dca08b118e3ea626c8284d924e3946292124418e7499a27e25cdf0534893a4af17235d3b025c6392916a394a28df5ac4753117235c578d64b49092708716e244474c711d49c0b11428e9b2494d51ca0a7474df15e2e46ba76c5804b1210f63e8afa66224b71228e93707d2aa2925692108e84b97e2586121c9ba7627c4a8a736416e6c93728a4fc9992d252638b904b89913a1ec508428a1933514af0484af22453c5b2662423d86d31c254505454a4e923a668df1ae17e15a1aa50a761ec5389f26a4c490a4e39c97ab60b12b41294bcad0892dcbf14312e224df1222bc638b919a49c6b8e722c25c0b74eccd0b71292bd5b2249887b14e8f813a568a495924a22c908990e22d298a3a6c8c711d3946b8b933c93))))))))))))))))
(br 116
(br 102
(br 112
(k 5 9 0x2242dc4fc8f2ec2042f52528211230415e92849553204bb0eca696514a2629297e8fa4211299917)
(br 147
(k 8 19 0x13a22a5aca49362e44784d8b6276182a09268f84aa524dca5a425b89e9d61ec2921691425dd1f54d251714dc60892a6224a2dc28250caf26c08951426c9d47cbd0b72549b83e9822d5212ec1dc0bb4dc771263d94722a0b989322a3d8a30b70e25d896ad6a789492d1334953723c4dd3b0bb50cc7050c53d4102f54cb70ae3ac3f93628c9996718e52d170a3ae606109331c5796a35409691e2bc4b96a5d549276a0a5225225296aa62a62a69491227a19ca093717628692a4211a0a6b12a4a4a0f63042ed7154c1bc6109b0a29536257348455c9689095e5a89e9434ed150a4a520890fe4d8eb51c1414a54b1729ea2e598e3)
(br 91
(k 9 21 0x205532ec2b42eca991209cc70b61123589508945c4a4e51d62ac0bd2a65da4a4b423c2649d4842ec4853b33c18e45d4125a4ec1dc8d02347729a4949516aa9a529b8988a9a4a24219ea08b62342bd150af45c5048a85726645c9312917611723452467a8215c931314ec9f92a0894949d84485727607365d652a6678678a2a4a9e8a0a622422629292313d1849d22e24a65d332f473824212a67a821dcbb27e2a64853d0454549984ccbd23427499a2e19e4b42f52522ab28e750c1129289482548d45412646902624a08bd45d4f26c2ec5789714605758448cc112d0ee2541ad652f6a0840a4a4d854c3793b2544c87d15a2e451456c9889fa8a2ac1bc974945c8a092505b264af92a2a60ae0cc45553204228c64d82551509d15e678c1112156298610951f42bcad0515744a4b91dc58c9f96a9084f52512a0ec3187712624a5bd1523c0fa9087715e2b42bc8f04cac62bc931b467c23c4c8a992e28a114af12a5d8909561265c89294658cb6aa651cb289927611e5a85daba304ac9491721c412a2a61da4248c9e9390e24fc5c81d89533c54c1c4cf4943047750451492a624d97a3951f0102a993f4b429e52ca19264b4a9921494495790246c4a923489b26209356c8d0a7aa696a2e8a95d28209304d92652d172761bc8d12d0a4a4a1843697528a0dc7280f24d414a42b626c6f33cb304e84782256d2c68f94948426ccf05e9029992949449426499892a3e1326797a4a5650da24a12e1365244c86d2ba5943b8ab1414ed2147c13a9284d93f0f24c99e1312865ea664a54509b07748515067a4a149234a9a2a5983092d12e454599ca1490adaa696a2a2664a4932821a45e8e545cbf)
(br 161
(k 9 20 0x4cd250bf1211ec31c931ca255151334dc8ba2eb192329e8a92f26e0de988a7a5a574a09252cc8f8e71d638c12e0b312a2f4970840de4088a5d85c8ce176758ab0a391554c5997e1663ac4bcbb21c0932044e82bd154c42c8bd2fc4552545c2f4e71c61761412ec295632b24ed472ae0424381dcbb39c2cca993f0929761e4ab8ee5784a9251411f49709924228e929415741151dc92a8e604d389792559ca2a666793612f28e14747cbd2665f91507639c1ce5e8a113f2fcbb1212544bc132574998764d85d8a49362547724a0ee9b99e19e728484bf266156484a092562d171c60af27e3549c94f2464b4bb2421474951509f8c21bc7298133c354b522e38cb31fc0bf31c2924b44b4972cc2cd3f0a49664b4bf17a0b312e21d531565797618e18e5f8d617a3f85e8950b331c8923e45d251c60ee0550f23b93f1824d89da6e1369186b1c60a54945d9666787284b8cf1452fc644c749414263a6625a18e99b0213b28a4b4a489131c7293224a28e6393b1ca98851d333040af2fcab12f2cc24c6391a156a98e345c5244a96a8a8e20692ec4942048faa65796112522a1143d93a1cc6a8599d624a4b4e711522e2143e8911322f45a87b15a49425c454930be4945e91212e142a089096a1f44c9760f64e93331c47c9e9392464b4bc94129e1c453d152662a61a4a0a2e1422942ec22966282498408639764e8a9a3e28e31cbd09d45c99a4a5f8e307d0a095f15eb68a0ac65152d2460b1a8e47d412a6066ac8690bf1eca2a4a0af4b49291f30256c259451412ed3333c63)
(br 175
(k 8 21 0x5c88525c15caf22a05c27ea288e25418c2ed250deb397716a2b8a28f614149467a8e5e8eb0cf25a46c9892539c33ab61dc8b88d01ec2e49d1464785c8d6a78498ee638ab12f11224a1022a6478ee2d4ab89709e92e12e578425d83a8f602852554c184c70d65249d88b8ea2e46a83a96a22e332a78b1a4a49a2a468b999e59833c950294cf0be4d8931463b86d0bb2f42f46792e1765782f4494cf0cf2544693623c630cf12e4c49691511e388eb0bd39c558e547c494a494f2ae01a24228a929665d4242a28ab2bc2cc578772f4bb0b98a095e5993313a9f82cc909761668a92e14b23d171173ac2ece71ca0ae2cc3b99e3f8e3)
(k 9 26 0x24a0f22bc96849421d472cc9d91f54c4953f2ec1769293a24a9885d8758bf4f45c8624a0a3e3ac3acbb4943b8b51312cd210275252ec9092a13125d330494378761411bc4387708a5d83a87f1252bcb50b9051d250a61bc472ae59423cb503c8a1122928ce21d4924cb34a454c5d4165172a396654d490b34fd252d62d4204992668a82042c64aab62825e88e55c1b82f49525c254b307d1324ccb38ee1762bcae98732e23ea39574eccf09691f25e6784c92a454e701265ca2a27a908a52fc2e6949154943b8951ce8b8e30509710fe4b43b9762ac2844091e24a9885049d2621d44997e5243ac4941d6a09532f49da3e2929491515d06324a2d49792e10a4397607d2ec5a92a1152bc5585712a3ba4209f8ce4b4bf0ee24a5da9e0275154f4a49472662929494103a8be2a68aaea2940aa274812824b5252fd1703788514a2552912d1265a8a28478af2d5210ada828b816a1dab64489682ec81121224af0bd5d5250a09262ed31147096a8e59d2508925e2bc49a2e5945aa2a5982bd2514724a5e9533162bab983700d4bd494971470750fa4b92a0ae254870ee17a05b21c570452a62c2594c4a8a0cc608ee0e22e49705717265c5192a8f856c4399b494c596667847c4c99e738e31251374cc11e9b8c74b4339170b31ac3b85997225c93132166508a5182275290b328c4d85292127a1fc998599124944949d2bc12652cad81128b95e4b431c9349452d4927659892af2264b593308106328445c92966294488c0972a7823d2109331c968912d460a2a47c1492ae8b9532ca4bc98a2a09948426425a2a9d8205154944a44ed1524a1588b93b2cc49423c51a522844c8530752cc5e8225251264c4a49370fa575211ec12e49849902182518b306108956c498690fa63851a3e3946b04b97a129275171121265987514a04e95e5244487545c9991f1328a9365f8639ce10e758e32356d))))))
(br 117
(k 9 27 0x16a8a87f0bb12d454870b54ac454ab13511a8f81f4bb1dc23e4cd2120425cc3129266484d102d4930c33143f91f0b3186a4861aa68a93f25e0930fe274d514a909250479452ba4d45c85f1368f850d2513611a4bc99454598225154ac26d3f36caf1211869b82d64da3e4fcae93b09b2e44d52b166554a693d2f44bd1b04e91f090a6a5349e97a15e46d3f09b494db16617a9b8c51212521464dc90a7a688ad2fc04b8932cc5446195a0ce5a83f95e8a93f1626a94726e1aa50caf9514cc5e82d4d50932cc568b10fe2f52b24a22a9198e0969122349327e5a8750fe1dc408912422545886187d29e2644f49f96a2544ecad1514ccc73544e8c524a36c2d49b17a28c8d8cb23e9381aa598af14a2b43e97913d2d4892ba246928c713d4ac36c6392b24c2924a8a788b31c6d84586f14f2ee3f8d525e25a448934ad1511b2764dc1fc2549b4ac9d0638fa589ae05f2a225a1128f89d29a23e5684686d08d2b43189d1028a83f94a1665892e1a25a89108f1350e25989b0be23ea495b09b0c24088305f106136ad93a2c4af14711e4dc358870ea166448b530c156968578ad1fc224751514cc5898e6a92545c4d45e92118e45cb7)
(br 114
(br 97
(br 138
(k 9 20 0x96826955132638488464c729e578491510c52bc7307e11a1547729c464276539312b2a1a520ee5585397257c629352ba5bca9a7a14e254108a54644c54308b2bc2352908d07755c50d2d1242ac948ca0ee5c9660b738c588af058a863b8bf84a43b4bcb783b9c65382eca753c1c6a48af0ca5989f8bb2765ca4e14f2bc3f9962fc131574464235352725f97d1554f485149162204d09270bf4c412a9888117d2d08d14a2b22fc4c52d2eead92720c252a788129c9d8e346c2b69887702e4854c45649e8489564a52d2fc348948ab2bc62ca586392914eaba8608d4c49392932c49ce345c5744f4a69272e42e88d2362364d52d08b236c88538b961c2424f41b5512e2af8815f41344f4978da1024b4c285c9352fd5302548d2daa992d27a9885c93d25a2359902344d17625d5313d4d43f85cb1e12e45a360bc89a53ca192d26a32d5327a25c27a5c91645cb6ade10626a4e49e902534534b9195690bb13d294e31431312ae2364f4912a248471aa62862bd2f4651f)
(k 9 25 0x948a79291274d54927219694a7e0bcd79334dc49d2d0a54f417c49c4f4c44b42f8ab1064cc9c93527acf832c32c4f49c9c93d25ac783b8278245274fc4c53732c4cc93a5abf89986589994e2ad4f2b249c6f094a6e12932c12e6582b96a2953749c9e849ccb63c2ac1a29b9272825cc9e9434a4988e34fc7f04f24e4dc25a7187319653ca1841b4a2ae4b58112e51c9c865a4e3f8988de8c8294cb18e2cc4292d12d1bc2793927a17d6f058d3f4dc9992d29a0a532d2727a4c48ca4212d1334c408538d5725a4e4a38fe0de9394f4642f93f57c2345b8a515614b19656c55a6e8c8a310a5f83084687d132266528e614a4a4a285a0a51cc3b09915c294ab07d194af0af27e57c5f94f2620a9a5a4c4a71722d4588a31765749395f4dc9e89e93f4a53b1190e31f4a684b8e32da1f5371374a44a48d27a4b4408b947c20432a5e0529c628c5f92d14e47ca788d4651b0af25a2fc4f44c496ab649d210c112e04494eac8c72faad82ae55ab64a44689729642825ca9ab6234948a72e613556c98a9e22caf464041a32578a72042bcc70ee2e4554ab9352624fc52d4d30294a8613d4b41dc4b8ad8b629434a6212e2ae9e8aba324294338c5fc4c5291725b4ad8a98b68f84b52905f8e64fd311c62625591f32d17))
(br 92
(k 8 21 0x1314a41312bd2927a2f4b72da57c534554af27a4e4b695d17a252aba868b88ba421294c4ad8bb47c2953b28a09ea8253c5a9765b4ae9172aa514a592b2724a45989496e93853853894a9e36836a2e2b2c68a7afa4c422e3495b4f44ac8faba3121b4b6aa2604d09632d69e8a8a9e1766a8c4aba5949489d8aeaa2a68e22d64f45ac30eac921252369792ec71822cb32422ed4d13d575270af23e49c94893a6226449d211624e82bc651172762bc2551f24e4e84e9210574f43d0b5a7649d5f0a7a56524b293b52c1bc262aba2e15f45d1f12b23e15e9393b1c6b58959692641068f94e368ac8a491f4f45ad3b48cb745427412f53c4bd3d32a27ab58da0914f5170979225442dcb10af23e8ba9a2621e8991315740e64893a8a93708b22e4bd2328a504c50b31272ec638bf17a4851b)
(br 87
(k 9 28 0x4b94750d4d1534c4ad8aea3e2aa24e988bf156b1848a6a55c47d5111f2a68f8b317e58cb59432764d4a3a8a544ababe5cc4c569052847a62658852aa9982ba99a6251ca793b26a2cd4b13326211e938a1a9a4d49d94923e9693d27228a14132c5b8c12ee2ccaf97349c4cd31484ac8534cda4e544555430cb4ec598bf30e5f49e859a5a484b994123e94857c988c28cda96a294714b53ccb1452fc51c94ac659cb9849c969964c46098550cad9350a2808a626588527249c60a665651915b15b46441850a764d46288f14e4c49391f13b4852f12d232514a7a5602ae9a95d56c2fcc10638932fcb788f1c54f0ee29c458834644b94d14f4b40a6b5ea1a4e2accb0c888c94a5dc558c153cdaa5204b4a997e8c8c52862dd4f0c729c41ab2054d192fc8fa9e565630bf0ab1530832acc888d2fd1925229c54caa95f2d22ac49d610734b4cb15d16d22c5598e09d56c4b5a34ad3145c4ec658812b21275b495893a9256c65865a3e4c92f2621160a11315448b062916d18a48a618417e3153b1bcc895b4acb6845a3e58c93aba2964a4252a192d13a59d8712d2961554bcae836a5a638a1abe484628cb26a30e5d9294ec17e9d95311632c96a3e1961aa5d89d24293847c7f13531cab89394b2457913d1aa12149cbb2b2b594e15b1532ad311312b66452b19652c0b754d31045ad263a8647d1702746ab268f8264588da4a4bb0379572ed2f1660af98e1cc5d853aae3142cc9127697a9616647c5b15614b08d64431d6d1c44bc0ccc728653853a765248b01c4994bd470a89662ba9882f9512641d898b221344b4b4a922ac5246f0a5a925f95b4ac5cccd9552be1bc5394b176938cb13512b0a356c2c4ab2fc3b84796e25a6586594e4bd1753d15)
(br 82
(k 8 17 0x1372564993a6586899e4849c9350e31969b8b316a659352724f495ab68c89b95f12e15438a3e242979230b329a4f529029c931a28c92946c26a8f9212724f432d330fe4ac9191b1825ea328fab629c3d94b23622e9096517622c8f9530bb46ca70d221420c94a2e22e46c4a92612945ca312922d1511515745cab11905588555d171552c45d91b38c24c22a53a32598469432324dc2869ba8a14ea584e88b4cccb4c42745d85397e0bf2622345893a32d150a313d29c9b92b0fa2d4919c60bb454d50cb4a40fe38d3511557d1b03e97e4dc344b117667a7614216616608346c935cc4c87313a23d1517a08d94e2d44289346421cbb38c1c65da760d529c9b8e347c5cc3551f0e620c4788517a4b82753114b23c23c545450b54a5190a393aa188f8c791e4c53714f08f4647332c0b554ccb45d27)
(k 9 19 0x1569694d27a0c7454931c64a52f25a232909370628e66591f0a9a5a4d44e88c9268d94e25a4285f811ac64b89d88c865b261fc9f86f1cc9592908f48c9091f0e31964291b4cc1332964d4469961ac9792929c559232364842ad191f40a49664b54f16e16695a2a4cc8f8998b732c8b157038cab21453a7a2744556d29a1cc2fc2dc625532368a85b4bf214a68e34b445495a3e07d4ac5891b0b72ac971150a71569693332d1709496645c8c811ea79292cc3b89d1061661dca712e11b2cc9922e1492cc4bca71422046a89d16249a2a1ec46c12a5991b13a4eca492129a5a8a794b0f625c45a2a16e8b8b138c2cc4648f1420842348a93a28a23c96859892228a98ca14d2745a8d20890ee2848f1eccb0275190b32848f8b116e4ac9994927653ce30b30a708b11c0ec8310a1bc2cc9912e9682c52d2ec908484509164ac4b86f13a2dd550b314929ce32468a82dce32e646c4ba2e08f07d26629c9d4c4b78b994152430ea084e92e8f898a5a0bb4fc5089726211e58ca09669b99643811e9b86f0cb2748b87f21c4987198225c588a10fa19620c958e324608b4b4bf84554b5244993b1195bc23ccb12d1963f832d4b4fc919225b8bd1cd27)))))
(br 99
(br 112
(k 0 0 0x0)
(br 138
(br 107
(k 8 15 0x3541b646c524ad29c7f0a7184575690c21666552b12327e4ad3d25215a122a4a3612325c538af12a4a56d1fc9796a12a53c4ac712da4bc8b0b52562ae48c95b120e297a6a0ad04aa5629d4f1fc116958771062549aa7e4bcc30b512a2b49a9670a10a725a5694712d2c46a82d483182ae9712a2b68ae94e2da9f8db1fc24c569720b54ec29d1b27e36c474f435452d6b1b630d310d508b0912d415c4b55f0b14ec509864a82a97295a4e17929eb38b527a16a2fe2d51b09352cc8aba5b446d350b115728eae89d25e0be6194f0e242859cb548c2acd503194e2363f95a4ad19)
(br 97
(k 9 24 0x12f23213f0ae5b9190309623044f4a106d2b41d44b8c12dd5f1251172352f0569060c24795e958bb11b38c4ac0e4850b3142166578a30b32c48d0af18c71825d2b22e5b88f56c08c93322c5ba5628c579ce51c235172362b6978631720ea0c24688508946411d2f12a4fc8d89123c1971ac9799311e52cb79ce11a52d1708d4ec465470a891a5ed3f23659a9e27e52c284608855252714929c27a509214d42849fa86025c8527653d2738c24543023d2725c832424ac4682dc8f2c49a9192d42641b41ad2d23c5086716f2140d2a896a24422497176119224489562bc53c1069d92125eaf89aa5a26225aa8a86176938ab93b4644ec469271565084187b2bca735416a12c8f464b10f60aab484d0da2349f92a5442d45891206b2546088916a5ba5610a03616a4487b4ac2d46092a2663b85a976296b992e2325249105b92a4f45d89111e2bc5a88d56c49cb31322ac53899a8653c0ac91e22c5342fe2faa222d172ae95830a764cce727e2b29783589911aad8a724e2cca79432b47f)
(br 87
(k 9 26 0x39cb394b5345c93128a564a996f26a958bf14e50c4cd3b029e5999e2245f8994ac53aae08d25295a7e14220c5f91927608352cb796623d2b03d5acad89d27e5b45c9431334c44953b17e4689593207f274a794ea385f93b14e154a78b911e5449884985b4b311e929330de2965f89908329c484959722a29884952b2748d26a9782fc2fd5113157c4e91a2e4ac8a8a8a4eca7828430abe2e4b326a8d84cc4cc834ac4ad6b2b62cc46c4488f53c2cc990892fc33c9794e568a784188f22c185250b35cc4e8990ee59ca18a749c4ac2355f31611a989591721269396d04491a4e57329e1122b4b313a4d45b9430ad29d1704647f46c4b42e8a12ba9584691924e9988b12b1712665744ad170ec1444b11647823cb1112a781849893f24e2852522e22cb315a50c4e90a05b8e21844583d8931fc0e2959732c48f01744689c8f69591e2ac4c8be099a562dc8f24eb384795a11a5995b13a4ec5c94314e5a8b683fa6a2daa184ec7f1264d48ba622865884796b49c09929aca85d04d2b43b8911423f8ab1355bc2d43196b1332fc9313a276418b6ab6a58a5861cb9b4e55c53d7724e296bf841b1e0f64d4bf25e9d84cc9787326a49cb5a960e61ec6f126142d788317e2594e2561040e65396516221452d4f22e98afa276099544469271cc53c9e95b27e45ca4a960b352c419424ac558284a48fe2745b053a865b493a624cd2d09914e5442589d9352624b4a896f1ec9389789a9334ec25e9d93154d4b0b516c908ab464d5)
(br 92
(k 8 25 0x4ea2e13a9184ea9e56c53c8511b13a55cbc92b252525a128428491050a5e4a49192b2362564e49493ac08ad10256cc891a0339421244c9210595212d24e494a5e2c4a38692742855b234234ad10a9d853c8d5444cd450b1090a561aca393a0ee569172dc22e429514d44bc538e225648429e9596e56415a15aa799e51d2323606d2852f12b5149a9172549882864995729a234af8ab8ad4f44cd3b24a719491664ac4789549c4ec4889384724c54456a921c4b5)
(br 72
(k 9 30 0x2322a2215951662dc2845988b13121c7191a264524b509289596aa694723645c99846a622665f85f62c4b497898a2e51c4c59f08f16e38c730752925744c88516a2dc876044cc8d95b08f214919171191465f89916a4bd770468e34bcb388f2b62642ccb501ec8d494bf26648d6d0b716a4d4a886d5142324984f2cc378c116e1dc4585f2345d8102498730ee1ec8d933116469622645581dc7112b17cae942256448509c616e478b50fe16aa293553ca195904596212b2c48d16e1c64cca3045962988b51329d8a713a0a19351b56d15625a9e84993a234d502e8bb544126538aa1949f82c46a845966478891322a6538ea20c1262ecb316242853a7a1c629c5892b23646844839c8f2ba50cb116620c23611b524a193f134970ca2364ec3d883224459c626424c11ea483497652c4592526a9694e0629e96a1aa4944585991a5081a4890ee28428c9e88f20c38d430e31162761d96b2962ec2a91b29c9593a9389291719e1c43f8a78b72ce56c8f12d29a1ce2cc3587714257c8b15f24e998508de1622cd171462ac57c5996a2752b059afa9893528629c95)
(k 9 25 0x146146568bb09312a27eb88a10ce3054f01fce32b42b4a314f2c459a2e10a1664689522c2c4608bb16e1842dc6d0ea26649ca308d1624b82c4c11462ec951cc5ac51c71a4e56c9d83782c52729e33c2c51922c22c235172cc464a895f0ea6085992e2dd2b057d2b45c5f8bb46c2b65985895d25a25a4a8714ac308bf1762dd2517c23457424cbf1192545744b89317e256a78ee5887b10625e20c3d9332ce56c5fc4aa9e5684cc97304116508bf38c4b49493b26622c9391928c4ccbb0358930e620d2b2dc08d4bc9f851a769291712b0b112a46809e4291a134a495f24c51a9e2b63189693f06d25a17c94825076a784589593f1bd1716b5bd27092a5622cb72cc5511707f2a2588a31562dc4bc5bd272b6598308b316e4789288d22e7181ce4fc8b156599472d61c68b923266b694308d2fc2564aab273a4ea994727e56c8b91b24623c6094312708c8b339c9524628d2b0a138c24cbf16e2ad4f1190b313311671a4e0fe49c2868b9c6b684648b07191646d272b6a784ad3308b2669382852745c5bab256849c9512b08b4643f93517e50c5b95a1854513312b22c4ad2716e24c4cca795a24eae858895a4e2fca18b724292a7624a22c5093b2ce5cca792b274870224588e61824a825c731162fa5621c5589d0c124e56849ab60be21cb3286292304e31065a822c4a95a24e13c24c24d4f1bc929662ec0f46348d0952b41fc832c42cc2b48b1250fe5749717c45ca306d05f2cc4ccb116e4785885f0ad28c4797e1512c4498469662e60fe95a4e15a4794317e4384784ad272545d95b1aa2b4a18ab17e3989d4c44c8a7))))))
(br 141
(k 9 27 0xbb89655c9b93a13a3492f28e11c2a85a962a889b853c5749d1fc4d4ad33ea892f29c4d52935c02b49d1629f87b13517e4bc5587b48d5135c678fa05888b1663f86335c9d90e0a490a254948a113f274d72440a393928a2c54f0ca4a55114f614214bf2566b8911c405884193a3f8588c64d4d75445388916656c6795e19e1c4b92620b10fe4a55130c27e33c7f26a2d4488c357c4e413a2c4538972466b83f91e2b42244715d112169574c12f6204bba5a25a599490e29e9310b4a7a5dc449310b1545251262ec5a53504e8db0a720c5192b11e9e8b911224c5d97a38d2715d12e025955564c34b4a09451464ec1512d4bca5a9385aa6a0ae8b5245b1342204244852e250490a4a35c29c3ea7a10a368ad0ac98229e9192d0b54ec2d54524a2b4ad93a08f1821323f9ae48c3e95b11224c5d97a1622f53119e1622b44289d0b333c929312bc4aa32272172a792716a544988c32344dc3f856a6253c262a88912424e4c31722bc4a89d08d4942d4711315ec25e30662d5f0b551c48d792e62752d29e1c692812d25e71869524569612e65a94e4a4aa92b49c5e93507f4f517)
(k 9 28 0x15b1254ec318244d528e4ec9b9254c42d64a46b8bb0d72742ec5ad212441352bd2117613a504aa88526e2ec908914a55d0bb30c048aba66d3b29214e5d8b5a6a948b105094915d245290bb6b42bc593322049fa7a52d2d3547194717a0b54f44b4a9921544448bb1c6928c149c06913ccf0cf1fc389352522c52b13d06d96735c5ac6ba5a3045689797a2d690a4e21c35ca7a7e504928909729184949aa42a286a850aba2f4176938b5053a4e578b92da2f49d92d12713a4fcb68bd4c5210d55ec49d5f02bd212624ac49d231314b4ac94f27635cd5544157355214d414b49c9d9aa12230c9d96a1ac6092d1164689a9231c426290a4a515330af1334ecb712519e51cb28e32a228e9d9290d748c1c52f2669c86186aa421b44389d090a4e2424ec558cf24a56d7528e4acaf044a4e5a8169815646789790a274ad96529a5852d2464ac9994f15e4c49a8952446b816ab884f54b176b392149c35cbd05346196a9389d30e554998d529e614bda5a49495aa218614727a5ec9a95929630ce330a5dca68bf26696893a6e2bc51cd715656c9594f262ae82ea604e30b11c6a88a9a8e2ba9492149c24e5a8a31422b4598a717e2bc9894f12a96893a6624e9195b1564ac9a982276274c594b13d2f45d9212664d4928950bd26a24c5796a07d10a1b46089d49c5f94f2622bc9a89515a2f52d12748c95a8a1472ba9388b2962acad92b2ca5445d93325a9ca3218609885aa3210aa482d42d58b2c6b7a4a4f4274bd38ca19165aca592b49c4bd3512d10a284948af35517))))
(br 138
(br 93
(k 9 25 0x12e1821c4ab94909993a55ca484492e48c9114221c27aa484e8275590a2af8ee53c4bd2d09d15f2a29696a0da122274368751bca111e53a4e28a1fc8f89711f4945c97e16a4ec8d93325e0c64d85ca3e1d452a7e2140ee5f98a0752840fe2fc9383bab29e86d29424e52ada06d574911121361d52d04daa23144492d2d414e3a89692214e5aa9a7385094f2ae25caf93f05655f29e5289727e214a692d23e93829c912d44784795f48423c9d0cb2dc194af09d4bc6291613613648abe47ca716e23ea789924a939311423849d0632a65782bc9d2142dd3f29229a9a8c50af1c25f84e916408af87f02bea4a4e50c9c94f0c117d2d09e53899a3e1429f8738b525a3684b93a4d447812d1826189b061ab24e45d24a7186193318154c5388b0e34fd4d156274a2a3e0914944e807c2a83f9821b54d0a1182a99862662282e94e0f25a9352aa939312760539c657c9f8452662744589949c9d8ab2529196e5742667189b18629d2125e4a815e9e8650ea1b4968b50af54c6242d55d2622044991e1224b8850e32be1b49492a2c52715315e59458a8e119276276b885a9724c4710988af5245309914a2bc2655d29c2bc4d84c972408b1085132909aa24e25a71a4627e18a49c2c42bc32a4ea4a5225aa9893a7629e719ce0b55749ea3605294e24c4ca4e14e9d9450994c43784897e1325788b24a979660b68a71b40872fcc52745b53109da669e84f4bf12e4c48f88b4fca501dd1f29c9e82a97e2bcb936c022a762049092a2c42429293a46c979361423684e88b21c0e72864a89d4ec9994f514242284589362642746d26a1c4b9040936142378992bc0925983f9190b94cc928714bc08a3047726c1dc4585f92312e9784d4464974bc3347c47c5a52f5dc1163564ca3250c464450af4d42bc9aad2a985f85c93a12422c598da588e7294cf)
(br 87
(k 9 27 0x1364ec8d03b33c5091a15c3287f06224c448a722c22c4f08b11a9a82a88a256194488c61641bc4584188b2b4618a72042b4b30399122365988d0ee4a43f8b12142b4a2a420fe2b43b92945c2b48b88536c5584eccf01d99e35c5387322c2fcdb05a1b65594a08a23c11e5887f0ca2e81755353432d2d09b2345c4ae8894a42a253a362ac5c810c6b87a32c1c49984310647c6b83f9962e8328cb1622b89e8cb3141fc1fc8f19631455a5a2e411489126958658d714e9a89595a2564a47096f12b153252489711c2304e70489cea28939724ec4acd70ae9222a2309350e22e52f0570c30ae938872ce25cab95b28e184978a711224c468ad22e8d83885448d29c4d92b14f24cd52cc292574932360c43f8890a75c46185108225658863182384590a711a1431aa46870a2e4bcb309e24c44852cd5134568538ad1122c88f8c6908db2d41c432c7f0710259aa35ca718a39c9791b2cc1c4628a745c49894865a2e4ac4d52f08954c3287128a2e48d8c212635c511271265dc9d96d1122e4a2917484588e11b63689d)
(br 90
(k 9 21 0x30c8d8c6ac94f04ad7f18c09e488d224c3987b18c5c80e6348c61fc9b29d270a723c4b51f0968c12564652723e294a311b0a715a23447ca492b25d5118207f30c4f24e28ce7046cc345c738a314a3684b95604e93619ca589149c26cc302d9221b42e84f12d23c358ad15626c4e88d25c5196e07f2dc13aab8488b146c9f84e9466b9210489c62dc9f87198606932d21025c9124271a561c606738c9a9225b48d94547c4ac4791f13a2c44ad3f2526b89f92d25643a4e1692526ba5e04b9864889315628c9084b99621c52d4f0cb29d1717238429c29c13658a563f87124e24e658244e32a64a4b7146384e725430449c4b55f29c49d2f0c347c558368d725a2349ea6a5243487135c2452d0d70c423ca312e2e45588518624c1ae4789d2522e4cb1c613f2dcab847a4e4cc8d815cb126c2dcc512932c2dc931c673a562b211e2a2658c504787f29c5c4cb1334ad290c50a75451b133186719ce2dc4e85387388d0d24a44cc4b86954c9f9962928d86598628d2715611e5c8e145c45c1125cc2f97f32c9f865a2e24c37861a3e57d2725e3852122c0fe46ca293b29e52cc325e13b1c452c5ca424b425a7193f25e4a48da2e23611649849a5a1c46594e0d20a7126234911fcc112d07f45cc30a709726c958c127e61c458a323620c9191721d2714b27e46c208890b915646c6a8e227e46c9598228e4bca735c7086288d0a588f28e1464693b2564bc9faa23146109711a0cb0ba9389b19c910e3304709ce598db)
(k 9 23 0x2544ad4b29e36c5b8524b30b72be38d2b39c5f85399e28a35d1f0559868b84ac15a4592b514949ae45c2565b8618fe16e719ce0e145cbf0a284ed2325ab585ed3b53c8b0c267a7e0e128aab87097e5bca794b28e48c9d871a3e2ae26a8f9ae15753ccf0a29ce25c2562848b2524d43092335c12a2844391667a7e51812251824c9b13a33e55ca28a78e65285ccae93d2469d8a52440935eca522ca706189b254b307f12308b4bc3f94e4ac87025d2b07f53c9513629cb70c347ce30b314f22e7187f04592aa29ce36c26a2744192a27e598db35c1666ba5293825a619395241fc15a1fd49179254b996729e5144ea4e538bf27e51c9791f096986634be84ac5d1c228c28cad5744ac4fce345c49845d2d2622548c9532ce2beae91f29c22e4097e22e9e9ce3162544185712b4fcd70a70a7294464524afa76a799e2be6da3604a82be3b88b2469e94329c2b54915752d2723e0a749c9738c9f822d2328608a2c51904a8aa1c43f8538a28a32324a84fc8b1465293610e71859d1914621cad4ec11621c3b93646812a29c26c7753c7193f4ed5514f4b4cf12f142464e312659c1fca329e4bcb794557c45871aa61c69f96d1c249ca49ce35c1cc4848127e4ac2c8632fc49c30ce714928647ca70ad2ac49cb72622fd170d708f97e5291736d33))))
(k 9 26 0x23e4f44e436c5995526a574708910d12769e97e1225798a0e147c0e147caf484bd0af4b4242368af1721e49682e49514a9a99e0da2543e93d272524a993f09522c5e9ce14304cd471164d8a52869d89d8a709b2bc46a5e2869b99e15e15e9d84eccf14e5e92d0a725c42a3e2769a85042945ed3b47ccf25e14e9b87d2c68c9310af45c4888f8b738461812e0c22babf87529c0daae94a2765185197a17a5d81855d17a50859ca72fce7464469311364f45784d853a824f429c8f8c89368c88f937484968294a72bc9a82955d0bd08b15e2fd3b049a3252857a6a5388ca6e26e5d89a95715c29c4089a9162545f8e325c16c5784a93643a8a6789e8b12ce54c1fcdb13d0cf53c5882f53d056aa6968a2aa2254a726c2ccc32520a747ca885397a51caa82f4a72529e88fa5633d3509d12f0a7a5e5393b14f4dcbd1372cc515351374ac4d4c3464d70ad11a2745e8af14a4c49e8488950738fe6195514a48498abe26c9aa2e17a484e146c19528a2be52a762bcaa99e23217a9e829d3d5ec9a95f13b12a12aa282755f2aa4649597d2942949726e1166b99e14a29cbf1ce3851b0d748c8ba7260829c2b422c574a715d4f429ca795d2bcbd0aea7a5988f9864a4588db0a392a959ae8d836cbd45c26a15e628950af27429ca546cbb1aa1c62ece70e12dd271171270ad4d49e8af13522c14e9a96626a8c9211b62ec47d2522e11929c9a9354d55d151514498db15628cc12921ae4b9412728f95524213f2746d9350a5464275450d74bc49c29c9b0a72bd1f0fa232598bb2429e92522e3844797a3151b029c2f46d9ae57c57cc30d74d4468a78952be5249b46c9f82ba53a365781b62bd5309714eae95f29215e9593525248471a362ac61a3e0bd29d193052d053a2e1bc4791f2a64fc958bd28a4f49c8d115e4a4e71172dcb5))))))
(br 114
(br 104
(br 117
(k 0 0 0x0)
(br 97
(k 7 19 0x2764e84c84c92d46c2be4bc2652d46c106c591b2dc1729ea9e13231d6d03b9729c8e12cc29ca346446ccb09792d04292f46c2a48353d2f13e4296e5984fc9913a5385391b58c51852996385192425a52908da8604bd1b0ee428af09331c5c85bada8c96628c96a4610a3688912f2ba0b3252a193216629d1b05d2dc3692d1968a829e2ae598c72145641fc4c8c72cca1a5e1c42153913f12350ca308527262cb3ada8c8cb24e4ed37)
(br 112
(k 6 16 0x12f2d223c56d5348499895a7e49cdf09f9be9c850cb99570af2e69e93937d2312313227e4f4a34645285c9552ba1cc9e9532cc56d6126e146948e7)
(k 9 27 0xbba7262c48c518a48bfae69496322ea1859ab627253822c9c94e16e518c746c2d4234a932c1160e65194e33c63a6e1152421ac739462a41467394e152658df15b2dc5da7601396633c4e4a726e32caea524bc5d91b09d94a8a92153c24c2ae2ae5984a98e166a196e739211460a54e43487d0f62dccf1be2ed2b02925994f13b4acb711528cb684a4b350ce727a484678df2448c82dc28c7f14e9c85bab60458b3264639374e52b2c213911e524a893328c8b8a4a524ac24c9596ea182cc4bc679764c8e704e4248adac222e3990605a5999e2724e94604e4a333c328678e64a4ad89e91e41850c9e8831468a8d65b8909aa19e6fa9e1412725a4aaa864dca88a712652499935027ca995120c63a8629c9b9214b48b851a521069e81bcc394135e5195b26e11528cb99371765386a92920c0a34e48333c1be459371761aa1fc8310c3546f92914a1fcad8a318c454aa87d1762dc934ad3b03bab653c599532924a4a39432322769b88911e6595e25224c1062cc5285b85195e91a5a37d431294ac48ca8a5227cbe89d27a58d4314e53c4a4930b331c999492764bc8d91709916137d2b4e44ec8b14f2ec2b248d2b2be50c9d837d3b2862ccce9852929685baaa15e9ea4225a9b8398bb12125a978a514325656c45812cb306d2dd2f00f4b34f4a313a16e4f5230979325290a31a2642cd2d46c4b4b28a512d264350b327e5b48daea0d20d6518731230852ccb713a2e85b9492ca56c09e9325b90a11b4f4930ee598af53d1908c89d0eea788c95e4b435427a6392d28c47840ac69588c96602d93d1654b46b06a23c91a560dab18b313d464b7454b91211230af37c4f8bb24cb388319e4dcad8a504994a29c20caf32c4dc8b0a52a65849b92f0a515e9c8912365984bc909412ccb68910ee59c539374f4484599722663546f9214ad27))))
(br 101
(br 117
(k 0 0 0x0)
(br 113
(k 8 24 0xa70318a2a2e25c9d92f126538752963e85b94228c558969520da8c8134a90ea2fc8d0d5224a68318a11525842aa8ba5a674bb94b2da575192c25049a93927612645d1b1192aa9b8aaa5e25a26e50a9ea282e8bb0da14e4687d1192ac2663e9529894a156a4816e488a75245442eea5a668c8368914c42f44bc9122c14e989191854cc4c48b2942dc2dc438ab4c47d47421c558a33142940feaa853a6e4cc2725ba3e23a8c92a14a14ab2a622321f41f4b2a625484887f06f25c8f9192242548c9560b725c8e8378952324ccab314c3)
(br 140
(br 141
(k 8 19 0x35a96818ac696e4e8598a9142968b335a2a44a96e4bd5309d2ac739225753115309121c458b31564b84cce73040da18a5e92214f51453c910914bd2d145574234c692d2dc438ab25e296a79222eea08af941575310870874bc49848a624489795305a9222cc54d452624982589156c2340ec910911ccb70912ac97087126142244bd3042442ba98a820b54c49d1be348e749c664cf025c6f11e2fc26698a9e9683a97a2742a69894724e29ca085397a5582740cc37a5a06651cbd09d4c55309d504504ab12d2348709125a0e25a8a32669785a8ae8de2c226e37850aeea292f24e678e729418d64c458b72342dc2fafa1445582e84a8a723432aba0d2053afaad91210e25214422c911564485a906988be92a28a3293a05d6fc2625f8a7274a508915525c25c4492a0fe4c46f94f3142fca54b459421cc68438a4a529791a11aa787054f28a9696612a224c682e88917d2355d304c3)
(br 153
(br 40
(k 8 18 0x1311824bc5b83622ba6226209eae8d229c2844525e2f4a50f625e08a26e54c47a5a9893517a37c910af2ba4d452ac60cf294a99950f61a4c697d0bb93119e52ada2da2624e8a514733d650910931a43d9532ca5b4544539311b44e91721c4c456d5d2bd2718d39c54c53aa25943698526a0a75453f182558608de4c424c62c544a92aca88ab23c53847a5e6655308f15624823cbd0bd2ac570a92742853729427e49d2f16d51c9b9311263d8b299e39c24c4a95107324e5585594e23c2a2538a1314244a51be1566c8368ab14a314a3099165254c10c514222c9d21c23c2a623d2f21c9b8608c52625595e8e8a4845a622ca574ab0c5544328a98a880b2598c154462b162969c8c9a625588b47454c559992ba14a31422c9d16ec580ba22c6515e1c4448a5474b32863984e85ac07d5d2a68e9712da23ab08ca156629432924e460afa2622728ea6e0a52ac2644898a15d2d0a52864c4608b34a4c3)
(br 53
(k 8 16 0x2722354f2fe1b48f8b69826142944ea72574598df514b18bb8b586f8a545c3d947182a2894a5e2cc5b95e1224b53f15d12615ea38a78af4b414a24c4b45c2a6499472445b8e74c419c968b085f93f11f26498aa62cc930479950d2498f62bc11e52d6114b54c584beb4e9789d21c9912a5487f1be4dc5f8978bd53c21c2a54151c294690a52f22849895e0a11041beb58bf62c988a8a9e30a979225584593f1665b89b9ce8e8234094650ce24cb30ae2dc5a84895e0e64b4ae8ae939514574499a527252cd389fa5a26e54a3a4c8578a545c224bc8a509a244a796d14f4b412aa88a88ca2241989f8d3a5ebe897a8e8e859851a7e629312ac28a468a28f62241e84d08d0f696812ac59714b4a52629481529f8355f45293113f0cc458b7274c3)
(br 196
(k 8 15 0x4c412d2ca48a62262468bd1cc4e9450a285091a28a5e92228a4e8cf49c0a112a558b097a0ce24c4493a488cf4742dca10952ac449310bd2742ad536c42845986091e4c449ccf13a0c12553f24c12a60849d454c51715d0a394522446a3a2d464c6f92247d850989454752d21c15637811c6f1d44489d02ab265384496a19e388309390ab49c5982f4911cca115323428aa599306154c5ab521664594a25e0ab5158512d23a5f89d2862dc1355b4508c556d1702594a678b1a625785989d04919325413a62afa558399162dc3042253145cc3)
(k 9 19 0x4fcab2a627433c4d1168e9171ce0cf21ca1a5228e2ac67917262a289792d05f96d52c54b52152bb83ab7e0eab183aa9e49c474a28ab23ea88738a922c33ca1294126515270a54a424d310de33c9f81cd1d19e548e71be488234b694a15639c5ba9e127514b18e714a48825e94a4e08d4a45594a06f4c49791f0c237c9cb0a39c9690e1522442dc65156348116528459422dd450964c42842d45e89511a499c70c145c4c49d0b5326528bf49c124628448a5274949862964c452cc31be48b7a01907a0ce608df0a34b4224d91162d616e4796a438a913f37a262479631be49c9108b15233c4e4892a2364a50b330d1d074274608cf2622cc3895318a1b52622fdbd14e22e478bf131235bd11729454ada0f64c4b292f05094a8eb0a26e388678b331445c294a975c15d23c558b36f4528cf084294c307461498a525ac3295e17e23e24c24ca1286608b322e1669484993a29e2ccab16315d2a42a6aea3a4b4575451be9f852845c4d28414255a7e22e4fcb70af27e3a8399ce075575294c430ca285782a916bb8c288f2cc5dda90c35f4142a28ae847aeea99291566a4c111f1be4e423c4e8c1252bb8284a51662bc4586a1422cc956842cc528d94fc4a45753f2dc296305530b71bc488af15d4a42dcc312922c2bd1708b39d316f44fc3d8b313a16627e4889d0a990e47d314744c52715e1422cca191f15e49c0de559174c42da2c84d2747394a25254c978e715e45c2a645ca12f22ccab305a30930a2aba09e9394a2925782755d14a2fc579371a35951d33c37))))
(br 165
(k 9 27 0x30e0692744b8c102251d2c24795518a4a4b519e9395b03049313a66527252a784ea622a624e584afa3a8f93713704796a11e8f926e3853c8f97309d4c467a4e56cb193738ea28a982a8bb93f474b689749c458730554a445d4519e28e54d3126e968d92de1563da5a54c9787319d274b194113f5d4b2896ab64d44b4a092712d5acb295b2bec689f97a262b68a3953514554b69452a68b854d4517a608144c495513f37d2723e16a47cb696e2da8bb26047a8a6fcbf95f1be938aaa7e4d42d4b58df22e2552916b4bc5045aadebb89885ea5e2dc6c94553c47c2ac59a5e5ac60898aa62a254d3f14751427577474679220b0a9e09d53d37474bc95d28250c9f84389347c8b833aaa95d45c2445e86d264244b3165505271531a145c5985fab62eea1894a3e28e9b8cf5142621665e8cf1c44bc8b89d5dc498aa95d25a448aeac615645d4f0939370d45752f474225452d44dc989b2528a191f04a53166cbb8399411ed2f0832be5596b12751c50d9311f25ea9825c5155b50ca9a2e24e21c8f88d25e2a4a185155d1221b51730426254cd395f15d4a52f26e5143196633caf12d0a294f5dc19497ab60c6989160e62f83285718b10ea2839a2e2489b8538a98a2664c582453f0914c5615c44dc9909321c5dd1715b262a293a26e152c986717e45ca492d1414bcab12d0ab2aa97897b1650c8f846a6ea889f93528a47c598c12c64c416c5a89f9b264c8f94557447c49c6528a11a2a8b51120594c43293ac686c92a17f28a255770d625e4fca2a9e0a52d448b262ad2d4a413a4882bc73097274328995144a8388652d42651d2dcc3)
(k 9 24 0x156b798b0ce13a8e898a2e29e13145d2708b14f29d1d2524885f82346505d2ad3f08e8e62ad4f044aa612e10e2f8c99121563da7e27e1fd47274c30ab09d0d6144c34dc5740b24e8be4dc4a84f08d1bc1129fa3a5285f49909784785ba5a4b89d14f2aa5f5552e2585171534b43d89689d4bc73a7e25225e9f93713a39daf09d595270731274fc8b93713ac982d527304c281cc9393a1272dd2d22e9892228aae85199e13a11e1bd5d0bd13aa289885ea8a14e2f429d9d2742eea2a528b8ae89494514523ca793124c9ba5a22e678e729426a4e4948b72caa29410f65fca896f28e2622c28b8cf2d6575270cf4b42ba8ba3e4dc16e275770de45c9a8cf30a5752f094a5e2643186f2be4dca2ac615d2aa274a0a2e4b497a9e57828ccf8e614a09149c7326e4c52d16a2522522d44918ac68968ba2aa32851aba08d1ccb298329e62c8f9172baa284c52722e5dc8f8ae27e16149c9b89fa2ea28318aaa2e348449221634fd9316128a98898aca2625155d145063224a5274c350c45c45c4d49123a2d54514f29449c10e9f9272e261893a3a10e5293927415e31a98a2e33c45d5f28e2626dd770b75bca896306193a23d2f17a4b49c80a5514c31224e88f25e8f80915c55304c92247a5a16e30ca2aba08d5751715d18613269c7332a5c4b08ae92d23d7d08b88b986aa9650c357430cb29322949d07314a664cf0b516e5148b97a93a860d62c6a184b4a796d30c510f657cb792f23a33c73a6e2ad5b))))
(br 143
(br 98
(k 9 18 0xa6aaa194c315524e4cca595f22e4bcb693a23c25c8d84e96d14b2365b56f03f91228c8daaa524b7a7e2248d8a3194069275552daa986f08baaa52d4530c47a9e09707d1942a54f16e1242d4a590e52c1fd552ce448df04125c1fcb71524e84889d5b4c311ecb85145148952453c2be44a92a9937474274518550de052041a2e1ecb48228a26193a448122448e082d9121ec9d30c478ca2662cd372bc276186a593a57c979172661552665a4a593aa78a791e5b49ba622fa5149391d09d98628c59861a66186a1859b6a1121863d86195e33e30c8714b4bd3719498825c98a4e26612298820d3b25d1d28610e2dc988a32864ccaf0af45c4bc12ea581ed4b5353b2b62d2a18c78a5aa6938c3aee27654d3101da762768b84ba864c54504189750c53498a962a451a7e0b71f46f8a94ccc327425ea592714325c8f12706310628c4b87d11213a4c9864bc5f42a66193a5ec5e94d12204f26a61ade0fa5990e8dac22361942da9d94d27e4cc9885854d0b3a764e55508d5a459d371a54c51b30c4dc1943d93f1812cc6f89705786f1948914315cc311b4c54504e46fa8a328c096e8e88e93123d85)
(br 152
(k 8 19 0x2748a84ea3a574a685189131a29c5f91d4fc2fc7d274c3a6a1535a56d2be2de9c8aea521aa1aa9789102fd5d4a4af91d2da248252ae91523a5b4494ec2fc08212207d5755315d58c535840910ec9f926a78a797e5b889044aa64693a16e2a64bc492cc5b45f94f0e2224135271612d4c352c30c07d2fd3b27537015eb094d2dd5311a2a44994f112478b386193b5842da2dd5d13b475690c361c29647a8a13a17e9388b8a6a0852abe2da9b8d54cc17e535350830a7534c305295f2fc57d4f23453c4487d11a14a5f8534b72f6afa4e18613b1c42788f152302afa9a1243e92217e2242243e85b927584a79862847044493505b8fa24e448a1584872751b)
(k 9 17 0xa65b8b549c2a6938fa0492946aa7607b11221c6aa4e488a2a5e11e8b8db84d0122b089a3285a93a13aae88d20c3e81fc8911a16149d4d1b41fd6d03285490615d4d2a252c3e945065574b685b83e8fe2a41f4572754f0a28ae0ae1f49d2fcc314329e514998a305bd4b286468328aa2da8e87f1269784cc870b3aba286cf90625c198a32744595e0fa0d62748718c2bd290bb91d2a6578de23a498474b52662ecd508746d3b04e4a191524e2cc3b46c24e3f89d87f4dc1748d09d97e02b22c7f50c9d12716d2354b05713a29a9ba5226ea882444dd9550c50d4529e15e54c2cc8317e17ebba4e22a13a45448a8653d6913947418293a9605647494893afa5755108a9462756d194c303ea8a13a438d51460bf2dcb58d52a6a58a2a6e27614b2dc24d3b0aeaa2b093321c21c6a94d13b4749149c2dc9d9534bc2fc2fd1d0da1f417ea18a929e17e5b93a13b4549093f27225c99b0a14b12e4dc9088ead22a49d2a2b084dd2709e24e53c5f96d15b2dc9d1275442dc975142b6939892ba24ea689d95322a53459a868d8a587d1954dd2930c955243542369392223c5785709118c2746a88f04e8c625caf24e1224755f0912fcb70978a9a762744b95e2768e84fd3b3547b0304651413553b0c129e16648a962a626620c37d530fa35427a7622c5995e2be8d90e0bf4ec20c1be4499724c528488a986357cbf14353d270a988b21caf14f15e15e9da5e05fa825f49115f53c614a79412bcb755410628ca995b2bc2fd3b45c2cc2a44745ad531665154b4bc2dd4306a94531ea594349c2ba59a36122474c193f08f23a1668daa65142cd2f24c1aa9791b2940fe25d6905749d2825ac7b31ead8a2a7e02095e3e848a3a6a8a502494a8da7612f29517584a1)))
(br 152
(k 9 26 0x1172be236af945252634a69ce2be678ab15f45d33129236d288e9332dc27e99af62369a823d335b446c46d890999ce51c97a3a1cca7ab612a2665494112e9383068d96126e4a48e8af935534e719e11255a9613311246c5389d0b2938a10a0a4e599892f65b4182afa3a16646d350b314626a8e9762362845398a2965585cd1d0a65b90e0a0a7e33c33a634b50de282d196d23a97867af226a9b8738ab53c39c9b94e16619e938a71422748b52c29a474e719e99829caaabe23ac497b28253c9aa3624e4ccbd94729e5cd170468921cc4789d156ad9222ba49c36899b1a30624ec687b22a504ae91a29a0c5634a694e31e57cb397f4cc49d4152c14e4cd8d29e50428293aba314bdb5a11b574a6b3a47455421d5d274968ae9335b553057d3f274a395b342634998b491216e4cc14e3682965b8fa2549d0ea3986a9b52366349709a1564496f22a48824cc0a3a14c1122551d2d44bc3f9332acaa87918216e5d85b8c64385091a06322a4889d2a4629294ec24c4b88d96e08d1f44b9663062825a9460f60faae9521122a51701746f11a518b716604d5344696a5b49692222c508a713aa181f4cf0972d41c459cc98752d48a8534e7504326388a122a15873a9e3265cc2d47122a5b4b38a145d2712729c1e44891525e5144a8de07139ca78ab27645c5aa6a11e4588b88b0bf1c42d53515423c8a86aa96514a188aa365346c89d25246833ca788f1aa99826aca22c1bd410cf13b4cc7d141153635170770ea1ecd094f143594b5045a664e915252364a914322e1bc4587b10e24ca58ab28e29c4494f2a64ec632944cc1431bc770a6284c69776149a8ad927143514a993312728a4dcaaac6b083198a2765f94f13b14116a4cc4796e2344d4710a096e2d5bb0b7266d48b68ee1565f899a9e19e5495f24e50c62a96224af11708757446d4d23a29650d3708d4a4c3)
(br 155
(k 7 10 0x1270a9a4e4b53b0a12941f4bc92d16152d1d0a90af4ec528e7852b1aa282ca4e14a5f99e23a142274af314514732a6a588314616aa1857ca916a4fc2a4a30a91463165297e99899a827386552914f4cc4d49fa3a4bc6546554d46cc3)
(br 161
(k 8 21 0x54a522d49985a88ba6a4cd1b0c5b06194ad94f4bc4cd410f62362369a9392660e69784b8f6504c3071186234a51330c34bc3e93922a4b4909535b4578574cf5ac618bd14e2753f15145c9a9392524842d4679714cc8d88d89f96f4bc6d0318465285783194a5d8895140af4b4b1a5e4849491b4ec11a27ea68cf0a996a5ac2a8a52641b56d26627ea785aa2e16f5146fd5d2725540e46788f1761b5af1f4e708f504968af49c4cc5f86524e5084bd5326a484999630548739662d48316e166a782faa616a44a521ce1123f86f29e8d81ce34a4e2f49f92125a24e9987b1b12dc49d2f23c24e23ca78652d4518bd12729e598a7112a288d88d97e1dcb6839c8f236b795308f5e4aa88d88f5842354f252224a294a2745093b15e30c91)
(br 164
(k 8 21 0x4d4a98a88a71f4ae8b53548a829cd51123154b4ec7389fa824e41f54728a8e9212522722be58ca98afa8e59d1d316244535292424d4a094f2768d852cd525251c558cf1731aa1122454b0a1504a383ea3a22a73833d4b0a716a6ab2649873ab607d52c4ecbc85b94e37ca39221aa438e60874ec831411be5e4a794723aa9839cd18c622c16a73b2659c1947390e54ca0a3614507d4a4678a2b1254c4b91b156a5966938679530b30c2a5e4692718228aae8c1ada56c4a54d0bf46c46c5b5451b4e706aa4ea08b3ad210e9da6612f23a053aa64891d0e61b54b28a484a1166314449332bc2fc5bd4723a5fc17e3151b1fca793f15d16652c8e95b4bcc3)
(k 9 25 0x15f4ec2a47d2be2951d2c63549092d252272a289da4e5453326a52ca991b13b1454bc9092d2824d4a68478af10e17e9389d94524e528d54cca894b2a6b68a08e714aa08a12ea5c4b691524224ea294d2a2c689525a2760a5474a9a662848a94d24249c9695128a2c88d92f2a65b40ee8e8af4cc1dcb9a763725dc9505ca584326aad88905286d13a1e427487122268af11d1294ec16e9d93a13a438528ab15e2743b8b314e5052717a2c94511b23a27457843a763281948716a2bc2bd3b145276528bd1223888e92f11d4ecb18e708ea4e2dc54a6611d2be9992f25a49d411af4a44ed3f29654c45c9d92f23658ca9852a822be266a092d2a68eab64849a9511f42362ba9992d4742be15c41179474329671ce2fc4794149c16e8e8438e749c548731223f95125422c504528734744cc8d90e24e2a28e94523648833d331662669395e13b49d530bda3a33c24467a7624e245510cf25c2453f1660cf49ca52b65b4a2a96508558632256105082445a9aa4a428429c871cc418af2a6938a894a4d53b22e0cf16a9391726a2a62d4bb9633865a52f2724b4578a8942254354489534ec6ca9629a4e4a39290a75e49389aaba26a8b8951424ec6f94146c24e308af1b24a4a888912a2954555459c9789aa2e5fc3f88d97e4fcc30b085391746d550aaa364b48b8a32c64389c8fa12e61846d555149993b1412668e8af3140264a923ca2854a527392d4cc1272a2574e74cc892b608aa5293849a2e1ce5291d13330c39caa9122ad4b15e0af4cca10b712a0aa57a7646d4f)))))))))
(br 117
(k 0 0 0x0)
(br 113
(br 140
(br 141
(k 8 16 0x2be0ae88957c4893e27430427d2d51448c4487513a5e8bf926528aea5e25a5b83e8a285996524541095294294bf08b2ec4bc4bd4129c23e5b8a51825aa4e2b20bac48a2ac22829889312316156498897a5a14e51d9d2dc0da50aea2ba4b471043ab22f460430aba4282447d12f29c458b549cb91614d49092726255413a18832902ae8af881242245652144845644f92121452d314b41f4bf1611374c4a494147c29c2cc9f0de2fc67051d61574919411c418c2543e8a493aaf89307d2fc5849aa3e5b84284991f1f4a2895304c3)
(k 9 19 0x49848a2e22e0b945d3126e4cc9aa8a09f11510a5e89e9265cab21ec0e2515172941c417a5455909d2ec8a847d514f42152d2e42e4429221561bcb0a660a522e388575512046285da622844c4288a16041bc45c852451d04cc8513a438b316d2ec9087f15d2d4152544a54c42945d89318e28c730ab13f45c544a517a1512cc5d8e24c44c4539812851d0509495d46245e8ba6744c42cd1d1c41ac9890a13d4c48e8bd30e5ac5a93310231c398a71fc9123d2f1860b517a9595f14e45c31c918a0a5629c515172e412d6b0489411774cc5b22ead810a5e94123eb597732a0cab89310c752c6b1331ec5d8ae8a493a4f454d2d12324c8f91730c4ac1569e91f29655496a6617ca096d16a29c574a592d0ab4cc45c998d656c8f92b1332962568b88baba9889594e5c89189990a4b44b51712613e24c3d96312a8f986ab91d087085122558598ab2e42444b1471ec45cbb1332ba0a72ac4ccbd2e4a081485c9025755f16a24e62cb58559224ad1756405b4fc142aa93d1335cd592e4ab91f58c1565049594b16a488509722568f9354c40e25e8488b92ac146274999562c6b58ad8e61814c4911764ad1713323e08f2ac5390e23eaf8ad8ab244244bd13331c7d08fa2e4b4a48bd2d51d4bcb70bd0a597ab095d16b4dca193d15722e21d2315d4cc2fc25e3a8851611b56126e5049f9451655b47d0a54f4ab099aa651c8ba560bd27a52a9610e45c978e62ba4f4b29455d451c9591750c17e3d85ea562ac911610285451b48f94a5da4e0a71f41f57310228e4cd6529267414e2d49311a093594a515147ca484a0ab14e3e8a319d0fa5294911ad0821d2f1335958d025244266a891711f4bc2e6142ae91f22e97b1a5244d0b991f5443902cd5147c51573292308b98a729247d3d4742ba0fe8e90a4f40ac90a9b83fa669e843ada5755714b14b47455cbb47c27a8f91d22e5ac9330cc1))
(br 139
(k 9 20 0x2845d83ea4e2a44a830d553144bc4c4a894a053a5a5353117e2acb69611334f5271694748f098abe5b44ac47aaa5a4b095127a504a2847a4214e9ca8647c2aa6282b2628712e43142e4504c54ed431228a8a1a8a0aa97247d2f4b457c15d5442846d554c515147c389725cc46a5e2a42954308d50418e2e4710712a49115f4b5310afa5e314234afa3e26296a3a038ada6443689d2861734b51d4c447cc52aa25450a725182a28e8911764ac388af895a4e9c94d2ae9e89c93d47ca18af8a289eabe4894d071122126a6a8214e0e209a8d9222ae3e96d2729689c91b1394b40bb29d2d5351d4c447c4e42848725a5153d2ae50c95046c7d07d1cc4bb1253555098a3a47ca0923286554c5047d552c24a93124612aa184aaae27c5386289531e6051b0951f455c2c44289d4c55b30c62ca792f0509220a12153113d28c4c4972ac53d1f0b484d12d5554d2de29abf8c5ad627a8a853d694bc2c45a51f25e8e9614ac18a256369274549995f28256c98a8618d1261a44ea622862aea7849aaa4291514222a29a428a12c21f44ea562aa5e82e65e5ad32e9896b2c251ca296917a8ea365c96e1392948f9210a193b5549592725428450c134952be12349d3929449c910a52ae4e43e98615624693a429e854c1563e97a24c1f51f07d4ed3d474c1)
(k 9 26 0x1532c248c5c89194318a4dcb0a8227a9093912311e2149c9562dc998b314e56c5da4e1725352111627a2662a45a8bf14e938b90ab4844595b25a3ea62266050a929a96127250d272420fa48c5388b2662d4535214c462ab22420999aa4e4608b72be1aa48a4e5dcb592d2ac49d2f53c1729393129a4d4978c127228c90a765149584c52f47450457ca5a662ec9596b16a22c4c51d12753c9da3e13b05c9569888f0bb26211225a5c83e9422544c5612ad2713e16a8f9aa4e49591d29407d2e55d25e16a25e5385c843a4e1a8538b50a7524ae9331345c49530a1f52d053abe172172988b130a9686515f2254d0989222849389550448d210b95544bd451414e44dd611412f29a85dcaf9234c45094a3148ea3630c0a767d2f10e5342820de0fe2f49a8a791a5085905a608850bd1c4a51469d88906f05b90e4ed1b11214d50491a8622d49139242544a689108b08b244304534b729ca889ba72a48304a8a5e52a3a16e504459392ae4ec5198a07f038a9a5249691f236a08de08150c50d4d23e2363888d88112e1bc13a308920de47ca888106f25c7153c274a705d4a11bc968a6a3e48ca581ab129596e159282979160558a1942379212a255d4f0b727a978629464297213a16314954c9da3e23e29a6089ea76a1847d63276ab89188116d3049da7209a23e5b49e9821b4969235545540c15254d14a8f91d0a91829ba36020890ada8f9572dcc52541223049e8c52542724b55508f92a55d3d09a18a30446c9113aa496e428a48a727a2045589d16446c14f2d65ba3e4ec182a6a4e13b042922a4a9a5f436a3623e8e92a328a18429270bda4ea696b1274fc4fd5b0d648455cb5a7a48cb726e5c84283f9723148930d15)))
(br 140
(br 95
(br 111
(k 7 15 0x12e47c99828e55d1d15e95921282284ab0b923a23a0c64751f4ac2bc8b07323a3d8428474852441124897a5c44fd2128215e5095608b514474ab24c28c3985791f4a42e49d1520a91f4ab30c17a22ca113a23c3eaca18c505371412b68b93f2ac5945092650d2748c3120ab59442972484a08388a149d23151474bb)
(br 141
(k 8 18 0xbd29e0a510aa796312305e91f504911762952712729c2e5314549a945123098a5224448c51112c68b32fa10223494931122050d754c4489494a49d0b34f46052d23e8a8ae94127a4b49c93551c4a47130c2ae9899a1532dcc31422345e935146598a50b7aa64f8a99851864c49309513531ead8a49824c45c95626226261b0611a4c49a95b0b914f56cbd1935f55f09cb0a17a9aa8e0951b324cb0975614988615655742bac290a2f52913d17a5d459d3517233a6055d0910f628e575410a327a619452a64d4468bd5245755748ce10b3a4626e8a85ea8e4d40e1174ab9452e2635230fa4d55d25a738cf)
(br 96
(k 8 23 0x11711714e28c2d87b2b612c4a9374748a9222943e815145cb295622e5ba3a1d426652c4a9372928e94f4a42eccf08eac62cc5dd29514a3a562ee2ba8ba4628e45c5f05152b45c9b94f15b4744753303d28c455291ce2ccaf0ab3341124ccab047ade9195f11f2dc54c558a320458d4711d39c2bc4a95b0a618c538b71468b9c219e1452465d9272621065591d45c73852cdfa8a146c985788511a10aaeaa60664748111717c2cc5196e11ebe84095670a720528af047aae4a41f493122224508af55c478d7ab6558aba3e23e51a3a8b87b4ac5981f4a293131a4a428d650ba2a651c8b8b393e23c5b90a8e83e92911245d7d38423a1f4ab2a631c9b94526ab689999a07d47445ca0976678ae8bb23a73ac202565da8a5792718e2fa5293d45c48c48ca9a9228a0de8b8a991724caf147594e1048cbb45d3519e1767384689115e48c2ec29ce11f448d3d4a4454b311733543)
(k 9 22 0x52857a3e65c4a97f12b2e4a0a4659d451311334acab0b930c48c989768b85da9e2b68a84c4ad8c512e48c4a9861ec598a51722ed1d19e39c15d1021d48548c56c918c527e368ab8b945c1bc8d27a7085645e97258c9994529e33e08b11f17a4e4af9729185b5dc9983999d4ac2562f6a2a4612b2155934629c24645ab6294af2c653c09d262ae84fc7f4f423e2d89623e4688b56cc31312465da2e091584ae99d18723458445cb92524284295d15d1745148d0f4574bb12311a9c84a92314e4cd3d3842f42bcd998b1525049ca465f43792d1862cc5d9ce33d4312929614556cc302fab2095454c326291894851a467089492726a56c619663347384f42ac9186e12d3113117ca78989152cc4c49f89599e48cb194f1560ab4c49fa2e8e88b88b9565c84a4ab33409509a29c372ac0c255966204ad84b0a331a594b908117ce11291062e48aa6264cbb8e723a4d58b0cd22aa596b2b617c52c4e88b8d691845c1449d28e4755b4fc4a47b0832ccc355c27e8e8a5a6256c3d828c61a2e1569387b0be918b319e4542ae5948f95b254214810a328448cb908f2cce11332464545193518653ca192b0c32468b8e622a2e4e74e4b7))))
(br 98
(k 9 29 0x12f0ada5e51897a46709310e113106d2725c9431c251a2e0be3387b1172ca13948c4589c9121ec48c9747c2ba918ee1c28a92d091850c9d27a8b9c24cc29d2f12f045a2ea1a3e4b49b94613245c48c98a72266a789c8d620c2625194e4dd1d30c17223a9893924649d1728647855d170730a72745593728caf1271463844789792326228d392cc25e4849c92d604a08a99435dc286708734cc3856312f5644754511d49ca3847ce125e618bb256ad8f61534bc4bd2728a47c50c5f2d64ac4d42ec5f2de50c17d4515d56411d2b55c242978d623e4c8a293d17a5dc10c8f96f0be2ec4b9514745cd270e14aca1a722a623aab83e8254e45754311a41a461569f861a6223c157296ad89123a2e45f176176286618a1a569896b0bb2b652c99a5e2569c8a1827a8f9864188f2562569792e2ae2e49f895a861462f84f4e126250d1f15623e4786193d2564e42ec514958e155d5d11f23c559061431ac47ad691a2e03a916264b90b92ac4b87311e214a196628605caae49d235649c93508113a4b45c98653c98a2a5b80fe598a30ce27c0d2a483fa3e12228c50c9e8f60f6ae9450634d413e59ad6ad85e82ba978f62f49eab6c285ea8e5b85c8b32242145997626a5749e81d8a9a5e5b85f0c60fe2dc9c8992cc27421d2f2ec55d6f48ce112e1861662e54114158c4085d9421869b8e123e1592144792d17a47c509814d44dd2f29e8a93146c17627c488970e622cb726630c46c5488d9764c861a2e22a2dcb311e7384fd1712e151282a29430912a21064dcaf28cad82ec50aca484bb9892e25c85191d0a32ae5cab217a9385dc5954547cc348cdf04e4a191d4acaf23639ccf)
(br 92
(br 111
(k 7 15 0x8f95b08912e29cad92f22e55845c6b1164bc4754b10a558a59425542a28ea3e9589f1454dc93825e5590aac83025c56513e31a8612e28a214458a314b25c4e89fa3a8f9869184dc30c9b90a29695861a3e14547d1d48cbb)
(br 91
(k 9 29 0x1464e85f4aca3126979410e64cc28d290a34744e54b0e124645a6212948c4305049192908670a628d82889894613a6196712f53c30c51a862365389191e0854c52b094a62418518aba462628d93924dcb0c31261443e88b2521c909d4e4908be28e9193d25298b7a2520869184292328c3985198f13e52cc30a329c48c8f6bc4c4ab0a58be15748d2b1565ac4c51b0cd10c48d396842bc2544e92b156918418a218c398384510be4bc9312322c0be4a52328d930bd09193a2bc48ca317c558919291325ac5126623648cc30e129d850939212462f8431061a8308cd29e2a61cc91a5e5acb085b52313a9c841a8613a8d8a71b44bc146979234c454c146d88cd4c49994f09191e9584290652c619290d6ab85194e4e44c54311d0e125e48c8da6253cb393914e55aee27208f09430a3a5ac38452d652665ad2f18646c475232a24f40fa1d453c910668d848aae2365749890a5ac6180cd754ac91871132948e72865982ac48c5e8275234746d18609d48c510830c348c5f38410a9189f28c0715944c8a138422c7526630c9195127a50cb325610628ca792b14e30ce756c2cc971312a613a2f807a918731234e45f28c55c9cac25aca593304a52317ca58359164b4c308527258cb384595748c48d4314e2181061aca313e4f5231b428c51c186aea46ab89891e5ac95ab6153272505312ac48c56d4325c1462f85e9564743693d29630c4c54325a4cd2f45c52c91855a569f824617a4c92d5649886f4aca085749184c8d69595b2825591f11b29c10a5e8c09494f41325e8cd2ba54498a5247c10aa78994ac539664e42a29698638515)
(k 9 22 0x8b8564c717a5152313e4cc1231ac45a2e4b4c31c228e48c1852ed2b0a313f23e5d93d17a918918a32bc2eca71232ac99a2e282598264a583e88f93a4985d0ee2ba55c8515515652d7345cb292d30c27470a2a1861768ba3a9c81468b91d13e5d80da5d8274bb17a4f4a345c3851548c384ab266027ce14e4bb2cc8f08f8af2524cc5da2e2cc2653939c08f94a23e4b54330c8a9322ac083454c326e9192b15e14b0e615760c8323c9f8a50730e12a62ac8f4ac47c47ac625626496a8624c618ba95d2aa91848c479324ad152ec2ec0da7095e11c2d51f25a1dc5e88521c3f89326648c8f15650c01e8c74f52317a4ca2a5984b4c315e2cce709f91713e5d96315e246214c32a622e2f4578e72a24b54309c9ce998c712e4dc2aa8b853d17474a496517a2bd2b16613a30c9e92d17a8a8989392ee454578e71660d699a3e51a5e09d252096976a791e24e9b85ea568a91f05da2a5386195627a31c4b46685d0fa47c9ea522f4b304c4c311e4387f13e2644e430d5d142174a307f0ba5583e9662f4e10a539d1b)))
(br 89
(k 9 27 0x33c43851c9126a709234ac07d1848f47c4c53f0e14cc668c304a8a38b723c23ce70c32ac0915252913e0e4bc8d90ea23a5b4992ba2525a88e97d225613849a98218216e709460b0a662ae6393f26e54ca096b1764accf04cac223e6147393d2460b747c61a3aa2895aa614547ca99472563654b1612ace102464c9532ec618a12ba708b715631c8aa6a9c823c8d0fa27c528a108f264608248ab13e16c6087f1392541851f1462645096e1421262852710e132578cd0a31574752b08719a5b8b9976678a98891569198d255232c2246bd86123c2d86b12362ca785848f24628ca7aa658c3d91f25654431a478992c654cab8a34a49995b39c9b81ec9912b28c4e5310a12dc6684c95623a5d9632a648cc70484732c22ac358c726e4ccc130c0d27091f0a74ac398b513221414e17a4f895152478930f6214384992ec618ab26e31c91a9625653c5b4939325aca087126e56c5d8a729630d154bc09e1cc6c83a8912f41e86d022c7d2dc5a8995942e8478264b753c4e4302a08952dca592926a8f84888913947c692b60fa5e89c9429e8398499824682524d4adaa6478499472642652f1462b6348a12465d9c213233ca50bd05e941244a28b52f631a499674f42dca2a5205e96f2ce5ba7a9184391a16eae84c8c12ec1943d99e2152709399e8a83d99a8d87384592b4bc8a8cd2723048d8c326a48d43)
(br 155
(k 3 6 0x1769188f25629c99943)
(br 83
(k 9 24 0x14307d2ba8b8091695611f49ea823341f51d26a618334c311d2425049a94b2049494355cc1057aa639c27e50cc32a6454b194f4a430466a9622c49a5e25e4e86c956186998aba5625e5148f12f051a5e608ab02052f30428c60a62286b586d14a2487b14326445c39c5b25e2d490895946b0850c5592923e60851a5eab84f43287d3045187b30c8a97623a0e122e4754512f1ce4d44c8a325a4755330c4e88f08ea8a23c3688b94611e909152865d8608b09ce1464789d2bc55a7247c988a33844e53314150c28d2f19a2b661929176126418a11263e8910e12ec518a994b2524cca194530c30ccd29e21cc10e6106304ab06089314239c9a8873843344e8e712f52c3852b2864cd311854a45111715725e3d9291560ca0ba4a8bd19a4cc439822ec305430e621813a6186711a45c498b5152245310e728a1028b92911e11e9392b286608731462f89392914155c5194b27230c9994326a4bc39860851a5e25e9992b56c558ab8e72864bc9ca62bb86d22a4fcb712f46c638df)
(k 9 32 0x12ea18b70b755cb09330b722a8d822eae87d30c8e87330449c8f14a1331066198e33c46c9193e23654848d1f2ec46d2b11d1ce1ce294448975145e87f2424cc2ec13ea185daa61562bc830f61392ec9fa562944b91505d95e9191e24c99a5e04789fa8622e29e97aae7089912e45428670a4629e8e97621c488a903b2bc0bb4fca387b3842ed2313222c998aba2e21d3923e51856c4f8a29ce25cbb0ab48c54a361572a615e998319220ea419c22ce518bb0c24ac2723f89115e14c3e91b0af50c9789f0e147c3084e87b09146c2148f23e0fa41820ce11143587315314c2bcbb0c210a4c9171462f81475749d1394f4e124e0bea189f08523c308a9a2e146654aea3e0fa578bd13228a461452b2a99432961228d89c8ab236244a58bb25445ca592310e7096d1221f45d91b254d18470d61462fb1613928c514bb15646d7302fa2e0fe9788e91748c274a18fabf96709f0c6146a180d91e28a8b854ce122e286918a6ad8918aba3a9985855724e63c5851b2962ac99a9e13a1392745f29e4cc3e8a296d1ac1f4831b12541f51711a4b4ada562ae45c2728e917236574968a35851f4c42ec4884a8850708ca23d5725e45d1d1391d456d4304c87b56cbd25a2344309c9c22e68b92f08f50c4a8a31562a6a78a9a6652c1d49c89d25a9591b0710af4e43080dd5324e478a98af50c54cababe25650c3994b14c5fcb68732865256b15f15e3e8ab9324cc2f51715f46c4f92f15313951451a3e91854c8d89d0c628d311530c69182f94b62cbb96309f49c0fe708ab1f411e91ad615e998611321cca78a1a2e4ad5b1b44b93f0e72368a96e2364ac999821c248cc719e37ca1)))))))
(br 143
(br 95
(k 9 25 0xb95042761411acb70f655d1526e6192d19a5149892948c909332562ec2862a24f44f458aa6a6a9e4e4aba825b9864ac2765c97623c60a2a5840a348cb918620d4525a36424652c5da8a9485c8a18c509d96d2c65c89d93a5b8df2526189d8b751458c5ba669084ed212464a53145c598305213842a62dc52a422e466810a70a426193925a4d49892722a4ed1b1233542964e428d531823849b9511729d94528211b4ec54d2353496898a522b69a96b1292b6b094314345ce71231be18a418af12624656cb589314a454a30a34ec54c24d311424cc628b90c120d171ce08b28c7b06a8934ec58454d3d2be28c5c8df45c4552309f384739761232dc3145c8a68318a48da13f2e53906a9d8e12dc54d5726e8a85c8a2810ca2a8256c999721f454d3118a29a1165c84a98a1f4972dc4e4a588555c94a2e1c2b5822e9995b2ae4a4b7025cb90954c4a496e56c948a52d62253b58417229a25c205312dd1705ba2e21452aae4a49b8e216e3d8919be6184ac999452c24792926e3046396b2cd1d)
(br 98
(k 8 24 0x14d08b8be1ec9d2fa514b584bac229a5c84c8b74bc4bcbb0bb09e9852622dd172c2172514b08be6187b26e48d391492cc4785d85ba8205ba92918ad91d28253c474a7a969c98649c988a6939012aa09764bc589310bb474a31165c8910b72bc2622d2b7a62979712825aca48c096d5349d09c94113220ca5a2e23a5b96b2e42aa9c94948c9b89b8b903fb1a58cb689145c9a92f50cc34ec4e44c4bd9432e65a52f29227691a5608b48c938af26e16e619432cc70a2a0588a6a464bd1d0b930ca09272628a89591545ca1a5a028cb18a196e5d92f31622c50d5b30d17028cbb0b685b55350c9f98516d4e497945504c32c28ba761169988f2562cd211612864e4e701663084490a2822dcbb26a909613842ec9aa7225c8a92d2622629da36172474508b092b2eca792714d27e16d25d1d08ba8a2e23289d48cc30c329a4dc9f92b52448d2d27a484df)
(k 9 26 0x5b8738934744b92d11611b454a1854a5e384535290c12664ac918a92868b89f11d0f622c96915284aa92a2bc6f839d1b11e0c12724eca14749688d8a14549497652490838418649a6220ca496e2bc448a111637c2c618c298609865251d08327a9d94312a284bb1174d46384c4bb186525150978182979026196b29a4cc958bb45c9b8b712f4549c9ce4b41394f45049596b2a62556116152c9d949474a1a521761391768b9294f42ec89276584a494325645450a422be5ec9394d27224c96961292484a09352528d94e12618d2b56c499530b54ecce8691514bca29391c44ed272ec22e5d88b256909332860834bd1b0bba4646d2d1174a445ce718e048ce12ec4b96122e8e84e96e6f8988708b745c9692728637cc306a89f4749794311645c918b71868a97207730c5151726623c9c847a3650c11b39c39d3922e9d8a0a662628e94315e53898a462e4958d92924a49094609e9764e44f495484bc96d2c255446c5da62284738c711b132474a89270e22149197228c50470a2a50cb3)))
(br 98
(k 8 23 0x23623c5b8990b6485490ee598a125a0b721d272864ec738ab17630c9185248f14e53c6185da6e1862ed1b2420c31674eca794125e8da622ac519434549a85385d8c327229c558a34c51708d9ce262979352422428e83588b2ac1065591b28c918b94ac02fc51a8691a4258428c890af4e5170c34743d8b329a09f2dc5849118648c2fca482825246d1761865f85f8be13e448a494348d4d14f2824dca1b5a030a9aa4b3a14d4bcbd26a42a4216e2fc958e726e26609a2ac5baa62be104a31ce17e39cc356c2b65182f89997e27c5d90a5a45085f97a39c890b725e53c39cbb5dc57c978428a32fc9085592f16b2dc194c30c639d4907f4dd230bd05f28c5d85e8a30bd244b705acbf246a48c30fe2d8992cd1d46ce1)
(br 95
(br 149
(k 8 20 0xb782d690a929498328e3351b24e4c49693b22e4d48d8b30fc9395322e08d93145ce10139c2a992603f5ac55d171663188b83f11707e49b0616b37c1388b22e60c59b4e08d9c21fca888d24c59b1e11b16b52454d790731c24485cada1aa4a93d2ac285171174c46f052454d35354459561c43f88d1522ae8baee0609c2544548630b924e6f94f2ac2e5170c14cc59a8e01f8e6236b19271355dca39563d81c4d51630d524cd38ab28e3e88b0de45c51a76090969504ab2ba5345c828c25458c93a7a59a36292a68479724c4bb93b38414249a2e5ba3a06aa6a5394f1164a48b94945446c2da50cc102a52d45ca3166528938f61b25b8cd1434a4cf0242a09aa2a42ad352ae3e94d2864e49686111645c514df25245523)
(br 152
(k 9 26 0xb70b71392be998c31762ae1722769c94656c5d94d1568b89991e4dc91a3a04ecbb2fe56c2ecc713a5188f0bb4a4c896d14e2e44593945d430b72868a8ad82c255d1728e52c9da3a28c9987b0ca514b79c24dc9393514548c558b30e145455d293041f473810a9a91a5cc146af8fe2e4478a6a5a17329a3888312a4b45355f14e5494f0afa9a4f52915b061b5e5ccb488530c5d9732a6ab8a50e760c48afe57ca099114e3345ca860144e76246095253c4789ea6a8ea2e0949ceaf854c9d8b92b6c4a2e53ca094326a8a97b0a29ce938948558b31868e91726a48c5c96e036a9a1c8448459562a42245947b27c27c2555b0bb54c449491721c8b287b2cd1d0e70c79ce91a7a11654c7513d0e25744d51d07517c5c89a9128b8508549695e54117f0a314b29ebf91747439c4a8856d4504b91a528a575494a4e146c09355c46d1d157594b68af384b084f4e1246a69472762369a91548410631c5d8af02ad234d41cc7f16e15d1fd1b1f446c5d83e8fea0a3a48449c6f0534ccd5)
(br 155
(k 5 12 0xd51412428e95637c8aa4623637cb92424545091b5049c97622c2be8d99e30c948b3)
(br 158
(k 8 26 0x5d8948909293044753929a37ca595345c4185da2a33c5b82bcbb1ec4589a89484e553252609352c21c42545b93947414a47ada524e124c558b31214cc2b61f8a9a3a5644756b28e4d4ab2f21d45453b2be4b4d51464e4ae8909be45c28c5d98b0f65bc559c222e9488b16627228cae9434552309384cca12a51d19a2e49695911d4d450412654cab354968cd5241568ea4622e73891a5248417aa48528bd282244448e21426444d44d55b15b45d612f24a439ca9a720c10f627c890931221c49c8b308b2f47d16e2a623c919391760e25b9421764e4449460911f4a95251d060a9203495624d4929e27cab86f26a4491748439c9080936bc7d07d1823d82eaf22d2a6a3a48549073a92ab8918930751423982b0734a4ae83fa4e2a541051a3a52d39254e146c3845b873844a9a17438873a2e4ec9688522a8d88da7237cc3)
(k 9 29 0x15f24e8eac24b4475412424ec6a8e726a48c7088e89c9764847093516630c8d92359c388a705045d8df59d1d2e426a5344d52328e2849993f24e4eca088912a7082ec6193f26a4cd412720285392822ca9a957584919c224e738a70e730c595332b28d96d22e8e92d0b94546c92156c2ed2902be8da7649caca3a364a892126a4a446d331862e40b09128d89526a4ecb691718216650a3a484e153c35448c2468aa72738bf848971272514a89461f41869194526645cb71829489991b53c4548905da2e4a891a4227270870972aa8049c9a9561eca89aa3e8bb14653445a464fc28229c3f9353545184a8b927e62cb79532dc2ed6129a9d8b3474a28c3009a4a9c22f4cb831a50859912708d92a6938c889d1b2564589611821692c2709129a8284a74ec49c245412e51d0a30854d4c319a0c324628c5995330a24e12a3a2545ca8a8d810a4a8b90da6d456c85254468b928ca2a366845e42511b49c9d9c2304a88d913a2c444a3a9c853a5a4cc12a474b59471332e4af9aa2cc6182541f56b246709451122849985ca5a51d1b276908508244ab0d653a2a11b1823e9411766786f92302de12a214891728e80c24490a2f45c8448de90a3629eae836630c8946cb18b7093254bb92349c9993f384578cd534ab861408d89a1b493474892ee4fc9d9c248c578cd3048aa5212948c998618384712761e4a312a3045c86094e5843e81cc9324628cb587d25a29c911762c51b39d490bb2465249992916630c9a85182fa362cc5b92d2a25249c9ce04f8a94a490a3604fa425151b12148c579772664d54904d4e72828dac24fc9393b2da554634948255554851715d2da9c8a138543)))))
(br 92
(k 9 29 0x27a0df3b245d4d12e24458971282644c28a6a92584aa93d46c5389ea9e1c2958a526e9482e65baaa1126196527646c9b92b14d17602dc564ab13aa690a24c5e923022485534919867093b46ca29552daa49611a74f46f8c74841612dcbcae627a8d99d024e3ea7a4fd412ba29c23cdf5245255712311c9e8932b653c418a72a652c958478e293811d2327a56ca994f24e2929daa246c276bc8c61ac5097622c5193318645c28ca995f28e11628d3b2964bc25222419d4931a4dcab14927c4dd6f5342bc9584f82508953549144a78449490fa144870a4a5e13e1bd3b266bb8448be0852ec2146f89317a1beb09128d81a48956c534c309f149224e70958bd13ab6861a92282524bb15e9182462143b14d19c6d16f1492c20ceb79230a32461da9a4ad1b04a1f44996e2c28b9c28e890816a5d8df48c5394f2c24ec4585884acb7504ab2724842ed1b26e4cd1d25230c8ba5a13d0932ed1d24e50c23a5da464cc2ed1b09d11d272514a194602f8bb4744790a28c1bca108f27d1b12b14f14228c9c893474274652460beae828c8515d4e4aa94524e8b96e23a5382248f14223a5b8c32ac0a30da5ba3a4ecaa94515d4e4a195e70846cb725e94899941276968c74c41769d89892b2429782dc708a711e4ad1d25e8d91725248c518c71868a809924c24ca496e8e8c317a8d92d286454b3)
(br 89
(k 9 32 0x9904ca6657a5e3344e449c8b2f626e5588f474cf1ce2ec6192313945415e4744745195249ccf2460264a918e97a2a73a561262c228416d4acbdaee99895a9e2623983eabe2c4669414744cd271c22569691526a30c31c978a68992ea949412724fc938c339c2965245892b26a2ac63a2a9188ea425b82644cca333c5b8bb22a0a34bc5b89924e958c326a48d4309916e15b57d2701f4930478873849911a5d9311561fcbd87b023d6116249c3e8a1132678d92a4142364a928c2c29c92f0994cc9b856ccf4c42c4b088b28d5f0930bd126584e11623641520652454116127a625493849c870a661cc15ca313225c588d90c25082a46c8fa1469988d1621c21cc5888f22c48a6207d2846443292656c308bd1b22c52b14e5ba3a16e16e2249892f093254e111d284a1a4217a2240b25b89794931e9e889475230584a1176184c6a3a09f1f49882648f25e5d9214f40ea439129a85285499a968498b709a16c2f5212fe4c44e4954a42dc6685b90e2947094326a48c9498e29225e3d9861c28aa362522644a5411864288da36478b51864cd3d1568e85da4220c3b8a70474b713e48c9789523d3d384a89391494a5bb2da5e40bd46d1d242b08c8822461a3a25473a925b5af00d28da7ab988968c12a8d92965c1292925acd1a7a2ec558c72da8e92162c4857f0bb27a39d67046c893855b023c24cb746cb09c22254f0bd07d2ec73a565542544484751b29648c38865252514a393f24e618e718e9894311d4dc509350c711e524a78ab2524dc989432360a739d2b454c1)
(br 83
(k 9 31 0x4ec25e6193728a584a68bb013b4f4813056115118224c3895511a12f304c354ca28bb29a8ba624cc097a2a9da625b93939c55822e618bb27673a6a50c224d50304518b74f44f553156534e12b227aa094526a524182409452a6a895d26a614bb94d2725b43d969384ac837c8927a30cad8955243854b0bb2852f0b70a115e5d8ab1aa11e7394b18e59d3129e4fc0fa5d84bcda9aa5cc585a731654cb78c711624cad8a34c46f8609ce13a0813056116e18256d8b0a9a624f57328a13aa48c730c3554f0509c255837c558bb1864554929e4f49891759d3b0af2f230c1a3454a597b13e31d310fa418732a61ce5188b2ce2845585a4df262709592729b898a668e89889793939d2d0d505e8bb45ca1a7a284aa92d2624552702254b24e1eca68a527e9e93b2664dca79551174c44bc9895729a304a4a2a50d2905d81f4c10c322451a7a0ca5ba2e5849b949044a2e22e98856d1754c27698b522ae4c4a692f1571174c4bfad259c9f92726e4b59d32253c3049893b25ac284dc895242556d2c28e915266285210a99ce4bca193922a354968262579aa22a978b9a5a4a4304e70e154c28a5048e961252204479824bd172865d81cc5d9ce4588b9260b725e8e93b19a282938e12ac384a30bb22a4a52111d25e6387092925e6fa5608e88f52427cbb39c9a92f25226a8b85b92717631cab1b202dd53284529552ac9da8203f93b28c4194b11708b946af9330a320d890a322c4989780be8bab6af9864dce715631cbd859cc311622e5d937156156639154d445d290a13465ec4f93312656c619172524bcb396e49d3108e9429081fc0b74c49e942a9956a79430df4ad1b)
(k 9 28 0x9c805f39d5b14a25c6092b46d6126e5b4aaa6a2464e470a825446c82ed3b11e4cc938518469c24bc9993b28253d1b11748cb693711b19e95a625245592d015b304c329a9892726648c4f89945c2d420c3f86b13e23d431468d93725633c027a5248d4919a30c1869792926653d31276584a0a3645cb71564b44ac8d9764e495008f17c97a2e20c9e8992922ac99923284132304918a1524559670a91461ed5b1521329c94222c5a9292b24cca09174f40428ca0ca4e9c24eca10a111e5eca9865574458b526645cb3a620631ec2f94908520c518935851b08f01068d9c224c519334c423d4907b2aca127e95823620c28d2b06a52c24c518da2ac39a624fc6089728499a9e5b8384a131c678df05848f2728b949182254a984e452452c9e87d6456916f292ab85cd692ae18c738a305f2dd5b0c795b23c5b95f48ce146c9d9760292b488346c489422aca68c13846f9121ce27c458ab18e33c6fa6e12926e3f89ba5e1bc9f86b29e61a3a0e728c20c608b725e5d94903048d90622cc313e25c4987094633c20cbb2722dc950bb04e4b71325d9424bc6a91b19e28d2b070942479431568a921))))))))))))
(br 112
(br 104
(k 7 14 0x66caf2f4d34bc474cb28693a4e95851a5e2743a9472824f44ec9e890a5e24293ab6090a5e1dd5709ea56a38670771a68f85c965141584b1a4e9f85587723a19cb512112f27aa3832d472423a9871550ee51c5b55955c2425044e93d554b087549c17232d5728e5049390a9189099e12725e4748935cdf)
(br 98
(k 9 25 0x12129c484c31669094d0d7464938bb08c96135c9ba722ac4654528c8f81861ed2129d2f11f2144bca695a13a4f94a28c598ad25e2ac12a9a87b11a5387f2ca554a69966c93d23a21c738bf19e2bc5b925027c27ca505193f2dea69861468b9ae5148f8ab1666c8af27a4948e88716e39c5f89784399613d09d21c6c9962140b321ccb28e19c4ca5e27a10a8e86d14959c948a528c9f024c85186a294d0854749e832c9a85993226cae88523a8b9770be15eb393e1964aca68a51664749a88927a0baa2e6593e43a4213527c4dc2b6b38af26ec2a4208732ca3a7a8f84f8b39170892bd214941124285994693832c28a9f90a43857a5e10a938ac8d628d1902454527228a3693e10a8b8448f209b27e2945790e4941b51723e0da3383387327d21043a3e1e41951d2cc09327c9594d166a28e22d621449c931491b49086722e55c509465f82928fa424d42424392f1968c94714549c9b88b87905193e488bd1562042ac24a5597a1161d84da6e063146308910da4f826d4d24a2ac4c893205210428cb27c9389b8439964bcbd0634ac2bd172748916129245ca68a8aba2929a93716a4e4948ab89791612f22d4917a04f53c9b85f08ba9e17caf4f52124a4642f52748cb70958da02fa9a4286b1124f8428f24f448cb517a7397633d1b09c92726a494494bf057a522b4929374fc4d4244908952dd2f0b58ad28e5592f47d1b28a0519121125dd5114a51c112a88c32344287d4944dca595924206b2baa28c3102978929812725cc5e96e94811a579775751b046cc34a456d2f2ae58492a6a25e12f061b1e24cb993b28ca582347748422d1f12110e4089085e578518871165fca396f0af23e3f84396a4fcb3494ad45ceb)
(br 143
(br 102
(k 7 19 0x14a5849884aa32a685049508da422f5191214c42de90adac28b5049cc3484a09394ecbc91b26ea69611524c56503ad394ec98830cc12ae2ee8d8ab0bf2dc46cbd4654515351c4c430d4d04e54d2545ea3258412630c24ca38da8ca36292534df0a9a325d8989d69a82ca618bb0a997e30d350c353426a499120895049896e9089aa8e928448df0a71425d8a998234c758989860da2b4a947423c6181851b4af12a2a5412b4db)
(br 142
(k 8 24 0x979726f9311522841234bcdf1d624c5d89b2622842244e8931961ac538d354cbd0569a64f82b45095516e6992b27249c7585d10e5982b4d317a4a82a42b4b30932f4d30c149c9c8eb4f41124bc439729592537c5492314d2ec5a8c124e4e4758b313e4f44aace17215309191624618d532e4499be5e815337cbd24645881152b38458fe2ec4f8b318249c4a9391d65f8224eb03e97e2a24e52515a59cdf12a49d35052d2b34c0d66989510e5e92717e4e4b393546429a11228e1ac4ac875a49297a4d4549be2d249c9d0830832f45f92526a2a52f09d4e46093d12a2d48ca920b30250af2724389d12a4bcad3ac7384a98229c618b717e8b8db)
(k 9 26 0x1961b214a9784fca9292a59592845f92109f9212a43b9352569e8b313e4c45c839ca093117e9584f87d2829f8428df2622bc6c8eb1129a89894a5245992146c13e5da32252959161dc4085d2b22fc549412624d4a691913e2cc9093d2b46d917098a562cca491723248400ca8c92b2524383e8f25d93e2dc56a363ac6fa6a36cb5030cd91d634c6096a2dc5f8a525448c498e71534849589f16a2cc6d91712a46810e508ad13b12621c978a52a4448b937c8c8af16e16e8b88c93e254908db2743041669082249f3049197645c13e90a6a1525685d81824da7a254568b94848b96e23627ceb1b612a13a758b70ea06746ca504e9d627a524989191d65da6a04f9768d91e16e6991732c26a26665a4236ca717e112594a695524248c9a85f94526a508919726f8e72f40ad196a58c31fc294bb15e1dc4788713b25e2bc658872f417a6996e39c5f8df1120d31be39d3d4fc4a4a98c312927ca685e9ce8d82242e49312a658bb14a4bc1766994510a11257a6e5dcab9270ee21ca082ccbd1863ad1b0599a61365d96e09323c2dd2f2d46f8568b723654c598c32822f4bf48430414a6988117214a5352f176504b7a422a49393f27237c5e94e0bd46c6f8a75241322dc5ca4229a5f93d31a1665a9391d62b46fa6a1d6052ceb21c11275a5e2dc6195e4fc0fe43a722d46086092a5645f95a1f416a759764f45e81265cc224b32c622cad3ac488429765449e8bd0af1964dc618478812ec2a65f8fe1164a85f94a6085796a90a2e36d25)))
(br 93
(br 102
(k 7 17 0xda0c1146a298253d5b5244282955b21c498ee2bc2048f0891b46c8cf45c304518ab11d2744682251d2844bc5583e98224a498478ee46c428b74644849891924a4384395e5e86094326228a22e9297a0225252f42f4baa62a3a3a145304448a114a1264c99e1252f48e93308133d3504099e958608bd2361252dc1dcc117a214810a48c12f51d59415e40a423649b05151d030492a8aad8ee8b96f2ca4d49583b99e4ccbf)
(br 94
(k 8 20 0x23623a4644f49b13e2ad2f12715648c9987126e46d2511929c4295e32c5087589b13d060a7a13438929224182b2a4a06d26e8e9310ea4a4929422428c8988a989f232979968d82ea4e29cb70c11d64f44c4b30a70ca16e2ae514bb8fa2dc578ea27c8d9822d4528a34f5210528ab89f29c59a7a58497a3209793613d26d212528d8851464653500408398caa889e104890ea2365753d14660a4248c2424f822521304b315b465250a928413e1662dc27c8f0e213e3ea7a18298a3665a2e149224518919966f83784da7e27ce7)
(k 9 31 0x9c8c1022cc12fc488a939c9492330a17e8b9672ea204599591d426c790e713e2cc8b9594d48c85c91721c4d52125e3e82445c8892a29a9215344d4142548ea0fa658b32423684647d1942a44f53510e1e4979210df19459a3a12f0a94747d49424a1528e8fa2e81be4d8b71064a4478ab11229c658fa204598b923245d5503689b2a545054a620432a498a4646490832c9f5349288911715228a36921474758c11661be12112f494999be1e40df1dc8d9474bc8b89e8df55c4dc3ba4224cc126c5484387911e34c38966149304bf1426791a02a53f2925051b2324bc0fa9f92f0f228d3517c478cb172234117152534959492fc5ca3623c658da4842fc37c4a52119626c8c8a15351d03ea7e9280909728e9595445195b2526f9331524e49f9271b211d27e32ca49252a490a364645151748c25e4ac939332363643c9161dc4f93f26a4648b91224a32cc121406d2845789b18228a659551a667834ccf08f4bc9086792126cb701e4cf23c33c9196e32ca9057a3a32c9f06789f1469788d8cf13e22c9096e1d633ccb4d42852712924e48c6587727a2044d891952284df04f4cf0cf4d44d4691722144389f2520cf47423ca12bc27d2146c8c89e9963ad170df0aa2464646527e1d445d2126a5393a19e0c125e37c94a421be4388da6248c9b0df4d43047109b46437c7d00b23b8df0f2908a326c9a8870da2a4830df2248b81169796d33ccb04999e32c9f0978ee37c32d3f10e51c8b97e11932caf14249c2a432c9ca6a46432c8b0a9142488659827380fa10e909325746999e27c9a8bf27228c389661be53846449cb32bc5491b0b923229c65a2e15614927d1b1d65f8305211a66784587737c4e4e7494a503ac6ca2e27a474a310a4f85484d93e1f4519ce246262909171d61b4b70b937cb5)))
(br 108
(k 8 29 0x326baa7e26a26a959611a612a4587d0959823d8874bc6684a94246c4684a95213b55c6709513c2546b0e24987319a4bc6d812c771ec29a4a87b14755c358cd25e3f8194730f655c3889799a1fcab12125227c6d9062522369192f1064383049524624c6986b13551c9082744c8f634d2f13b33421c97897a4251c26290aae5494e5684bd67056a5e25e4a85f29c12a4589f0f22ac4bd6751c4399628e1960f610e6592b15a9f85f14e29aa79831571594d446c9a8ce4a44d5470ad2562185488e29d2f0bba5e10d21254b333c5293724e45c4d4b5015d12355489082608652364e49d2da1b4174710c11d428c850fa13a618cb4644c84dd4d28a1743689baba1372464e49397922e6093a256b691b25413f28c9c9430ee4a84fcb51f41ec61a322254908c9825281dca3284d70a72f42ac585230fa2249c929032a5248ccf13e32c6b89b17a6f8e7)
(br 103
(br 111
(k 7 17 0x1331571252429989d26c4f84e8a724c418890b2a521d4929212dc112928d202245d4bc3588749413694a661290831944bc5923429c8948467c9d2bc58c614af2c22742253d0a963d231211494a49191e13a24297943594a288709b4fc224db1414cc9e8928a510e36d292bc2bc6693d1b64a53528e242594485331652669497324c4844384e8ac926ab86b1565cd232b4246ac9291294845297213d484cb)
(br 105
(k 6 12 0x4bc538aba360b38ce4f9290d253835942978930ee5682848f0a924a2422d6aba5e60424ac78d65689e9829b8568c129424c504c12362044399a668af1024bc3c8c114220c3e8b311623cb7)
(k 9 25 0x3388715e17e14e9787323604a8f254892a861528d8a126c0751349b13714e998a10da56caf036829826c611cc774bc578930af1429289d2ac9900dd252b64ccaf0a9a4a2bd3f06718c254c086327622e36aea0f6b58578398b295e5cd431210c20c424ca907350c4e8af55c6044d8af4ec2ac3dad63b8578b624a185505451415945953b1a413a8e92b165504275355842744494213a2a613636c7710e16c7314260c4ed430bba769981371944495b26a3db020b294e55cb9b8e68c29d7f07356d3f1b6294af4bc26c2bd8323a2bd3730eb29730934d4a992f0ae19c8b8a0a8e13613657aae1362bc438b2a6a4bc7b0388a924c5b0732fc1ccab06d15250a365683b949043a360f25f92524c2a44e94e12a12616c9d26c22e49a863022a42c8810ee49424c9b2bc09b2a627aae4bc9991b09319ca18af2acb73344584dc26d630ae3981cd676ccd185955754c6b82b02549b0de164732564583f8c627a1cc94a4614f4a406b8fe4d93a282554ad0da17e4684bc7f29422c9da7a25e32d2908b1ae32c5f8ad11a2d95213a3862ae48d3f1960ee9d92a31a5949489d29415a9faaa066ae844a4a14e0b22e2524929363b8cb08916d5545952555d2f1ae39a660cb13635ca914e2ac1164d81727424c9d8cb2b44f092912116538cb04489e204128398da252154a298d24a5481cc8957415232a7a5695e0a4a6e45c1e47f1162dc930b61945784945281b8af2b4514928d248d3716e908578ad4bc26cd704f452a2e4996f0b62a4bf04f5172a46b93713d072399968d83e8930f2282568528cb2fc26c5f91a27461014a4947716d3309913326caf0218992bd4303e936318690ab88105a10c3392a095504a52ea13b25452a8628ab083b895102929260ca1262bc9b12f2041fc7d0a52b41fc3393a29cab334c1)))
(br 83
(k 8 21 0x27a464af2cd2f23a51c6b9a609f08f294d315a9393f0529a649d330fe22c5e89d0939a6518a922e08b13e13749c514d725e4a85695212aae8a534c9f94917a45c05fa7aa9937294559450ba5444ec2945faa617e979271ae1a635d370af2765348f1272acad1252d44e8938d712745c34cb50a2a4e4bd514742542bc5aa2e9484f54b2f52130413f464275311194949b8988a28894645b85114a9a85b9564a8619522329992b13534c2acbd2426686989e9251ec4f56903d95b2843e9211722b492a522e6a384849f1472f45c8db2944844f92f25649c40925224194a484e9b63349085e8195471472e48913b4cc274db0af0db224b08cd2422f4551332d54d0db2b49a9254742a41461165c9514749784bd8b2765052b2f4ac8aaa42284ad92927e07d2a53d48cdf)
(k 9 32 0x12b26e023941094854eca88812ae26c2bc651961470ce1dc8511a5fa3a4495b0ea4fcdf26a4c4528bd24a35c8c917056a6212f26c25eb28214932b6ab91e15e4484992a15e50a4a08955c2b4af21cae93b15b0ad4c425e15a9b95e9588712f4645042aea295e92a9a2c62ae929be6686f9a648c46c2f4eb0979d6578d71ce2fc698919be9e8284262a28509172ce2ad252bc4399a2549a89f23a1126f8cb1721be5f8d709f16e34c484939d649448cdf1ce2fd3d1fc59815e9b9a63344489f9230bd1264ac908cb1368e9be2cc03b97a9a93a2422f459955474928929be49ceb05551d37c09b2bca08ee25e9d94710e669b639c0465252f49599a4988ca4e27e908a91d617a1252f4b3a3a1234753527e4845c92b1526f8e725e5f8d74cc2bc12675a2e12645c4dccb25e19645c8c9271724e869a8a224bd0aa9a605e95e69a7a13e6095a1273ac5cc4c4eb2922f51723236c1534dd4d1d61fc6089b1664bcd34740b0a2e4993b1d651c11b2b4894bd1d2fc34c7591b0eb2240fe7587595e2dc508db15a32c5f8bd45c97a4a13a2b44485c82e4cb10e4e8bf15a5e8810bd22c4ccdb25e0614db2b4a29122fc574b916a52475a3a05c8f60ad2766d8811162f4b2979136165276429721792e465292448b5474758a527e2852b0bd49c0db1f4cb1262fc938ad067284a90a54942f52302ac8ea924482e51d2142247f26a2d43a96d15a909be39d29))))))))
(br 117
(br 104
(br 113
(k 6 12 0x25e22a29459a5a4c49a85698514a9785681f98e9ca5a2d46293547c2b527023e978952b48aa5a8b84b4a312a4551b)
(br 143
(br 106
(k 6 10 0xee478485c13562188d31c4a8a914a2b45a86b0b52bc9309aa4225a56c9d927156a58525210e22243c92625463096921524b3)
(br 111
(k 8 15 0x1e49e92105697228e0de35a7a3225f8b394752c1ac9315b15697ac605f15e9083b8f24f438ae604dab61c42ac5f24cc185d0d628e5f88617e2921365c8c61ac18c770c714c1dc45aee0472fc6398f51d4312759c4286b24e24e3197e276d784f0d795d5dc5f8de24ea582f94930e5fcada8e16a5583b850cb92b61dc6296761c23d2735e2ac8b1811a70ba96838a3a4849c82d46b06b5244d8c625e52d671568b9461912fe23c498791dc9e89e9461462ac38a8e31d23)
(k 9 23 0x5987f25a15b242a383885c8fe7397e0e752ca0a6e519492ae4fc4b49b93b0920bd485472ae9a85285c9550992825295a2244fc51ca89468e826442a5a9a88e96a25a2b49493f3142425ca7a578ac82554b1ac9e8752462d4a492131c0a334c5d92a1a6528b50a595a0712b65193719152c9fa3a57921008c952f45683f95e9e84b425ab8922224a324262848caf4d424c4493504f418cad5dc529172b29694b26222e9492126a5790a1120a54754b2b22542bcad0a54d490932040a3a22e6286d11a254a309b91718a4b4a32949084b4ab95e34c9b8b512a2ac629212b48f0a397d28c1329a8a52f42947d0ea096946474bd2e658c448911764a8968412be4c4c504898a5648ea7a15f314ac8909721469a87d12d2948501dd1d25a5188523cbf0bf0ae97e0fe9a8b5056c49134b328ce701ac852aa2943a89692a569350892fc908b531d3903b97e2acab85312d48c6996722e4b49a9311a60c26d90a59c4f41c4bf09c95e0e2aea5a6282bc850f23f8c98ca08b0672765bc912626292a2344b4174c095e4e82f53545c51c9a85c87f4b44b46b27c13c8b92d23c2340d64f8af30245ccfa5a26c4b48f294a312d035a6a5f85f9350a645c7f13e36c4b46da460be5d85293524c990a3022e3594a59445cc513296827d2d5745c4a18b8aca4f555262578ab0528c54b4d32b4614aa9650ae638989292d52f0af17a1c413e5e90a26449c8f12a15e948a38851472fc9382bcc528c19c9391e4dd3d06289d91e5789913617a4d4bf2742f65e93711a23c4f94a26256857cb197e0ac95a314af1560c558cc997e17a59a8e5dc1265ecaf2ce36c598890de315570c50bd2fc56a6e0c52fc6da4e2ce55c5ecaf26e47a5a12a2629e96a15f2760278bd68cbf1fc4485f93e5185f13614cc99732c650c3189339d1b)))
(br 111
(k 5 20 0x23c499651434b4b694911659c9da420e64845aa4e53ca0939099454978bf23a26c9e923)
(br 106
(k 8 15 0x25a2a5211264fc4c455a5a242275350f20ee8b9761564bc2747715a8a81125d9561e4498a911a3483b84e9766189b90a1765984b52f1955b4a99492ca574ac9350a98936a40d617c9d126be8be86612d2444915b2645f4a1898965286a493f1d52112f15d03baba97aaa5b49aa5222e1e49789794b14f45c6b135262b68908b2a5e5684f28e908ad28656c9d93732215a262aea5e5b45d0bf931292a5a5a8a95e0ad2b21764aa5a1262b52f07f17411aa58d604c9662952d15ab283e84fd2d5945694948449c1529392a25a9784c92d4844847d12d4d55513325aae85442bc55a5a9792126a2342ed6d4a450c0af4b54b12f1b4b38d64844840ec6b2b51531c2cce7)
(k 9 25 0x2bc1664f4bf46c26a9b86528c8e97a27a484ad1151151dca4814f23cb9a2ace89901f91b2757d2da13546cbd0bd4b42f4b30b34751704749793a2f4a7a2e1dc9eac21154dd8728e24228e9aa860a619ca88264bd4d49e91b2765240f628cbd2b20ba2caae88926a5448da865ac33ea1a5a58412d15eb294b11251a3a17545450cbd25297a6e1434bc4dd1553c05d49d2762764a99529e9b84d52f29254cbd454a894b2425acb0946a388d842a6e9f97e2b64bc1752d30e1dca394327a5682551d27a9ca620a0a5a1f44c9352ca6344bcbd2da98896ac217a236429610e29e8988bd4dc5244ca72475270938106214cea4e524b195d4bc9493a4ecbf0fa51c46a6a4b45a8ad05ea2a2243e88d13a2d44a856a9e4bc4bd3545d310a327e49d1d27211b2fc1354549ca62938b515a9e95727c2963588b11d17e5785fab20fe14c3a8f210211d2be19c3ba86286a79171a63596726e2723f8a78af8a8ace23a545650494e4a7a864549397e11620c22d4f0fe4dc10a579364489328c5742fc5c42fc6b50c50c7f0b914c8b9460a9474690bf2548f050c8326e9e85f4852a22d450cbd28c0fe5288f1322a61fc54cb390a2a6136b397a5182153f1465782044d89918a1f49997a458bd9525f850c50cb91fc1fca517b2a49504d4bd28c9e87b10a23c4a87f1264f89e8a334d1b39c27a11a5a92d23a2cc4b49b825435a3a48d4327a28e8a835a5e25e3a95a25e5fa6255cc7)))))
(br 113
(br 107
(k 7 16 0x2b52322aa791d16e0bf26a2b4438438bf50d3b0bf4bc1a69593e26e5b8ab1364792f27e34c0c52b4ab0ee4e89a93e27e2b46294a31c4fc4b97227a14925acd93a34cb748d2504084798a928895740854ac62a4a2dc8a8de25e28e9291613f4ec5b92d0d92de2623649d8fe4fd370b915aa7828ca6a725842dd1552456c5691e13928c62a56131544af8b725a4ad2f04889d13f364b712d23cb689d95a15a25a5b8c53064e49b49517)
(br 139
(k 9 20 0xc548408523e4688fa5a928b78da5185196a1468e851c5198a2754d05189d8a33147f29e34c494529861371595251523aafa3610a25a9b87d0a34c4b7852857c6d12a3fa3e2d428c8fa4a14662862a9e15f0a947ca329e8a81f52d12547c319360f246c9884552d12b1fd5f11d16a8f8bf91f0570e6519270be2febaa4a0851fc558b112547d4f2ccad09d8a31525b44ed1b14949c91a4a474c082aca4a4a46d73051a4aab89289522a266a4a5a1622549c8bb24a18a51a560a32b43183f925266544571394751f23c2b4155214b695a96812d57caa90a2e4ad4c40fe51896a5e5288d2b42b48512f23a26d550ad274255571528f85185244595a5553928d1f2625342b4851362a41314b4a30c28d97a0a34c49596a25ea282b40a31fd510e226c42a3e23c54a5e46c3068d951524b6a2a0499464689d16a21428c9525e05d0d92b4a32a52527c1d4a894d22a15313e2e55511f584548b59832b654d492624942a69283e94a93a5e004d7249d915235255b4aa87512d26cad0269152b4a9484474b131c2b44dc9294a60cba8b528a4745898217a10a4bca288ea6e1b2544568e22e53122a16a4556d0bd58412a0914bc908791528a97a1942e49b8a931e568b511d5ccabaaa0e222a4e497a6e23c448215311b22f45892f2b45aa921724bc28c9c8d94dc8d80ce46a6223c9f9212aaa694f0a8a625d49f91b13a2b4a094d524c5053c9faae091255731b24b48e8b6a2aba849c364a4b12454c1b0e53cad856cc894f62456d272ac3653713f1b2cb8c48989452825a4bca4e1b2c19971274544552d66d2f0a294129a204d91521b24e86512214d364850ad51c24c8d12a45521494b7)
(k 9 24 0x918c52821125a85a8de12522cad25a4d43b8ab47c4bc9d1252949d856a464ac23a8f9252e25349d88f97a2954711f4fc474b527c2f53711d18a9389695f1794dcb694906116a2b4a48c350c31430c8e93316a27a5fc6f50c4f55f07915f17d5709ea8697a4e14d49c524c50c611c4bd3712f1ac2b4b3494aa80c28f88b4bc23e9799653455c43a4a4fa2a27623e32d1515630ca994d28622aab81f51f2429188ea8e0ad2cc2b22551527a4e49298a4844551d11557c2c93149c9702aa2aa56a3e2bea4897a9e4fa2a474629432624949f862a4e0de9ba361271435244684ea4a55447c55c43a4a4f85a8b714a25c298c32b41a430c99aae4948d893b0253cc54549f91e2ba16e15a938792b61f52725a9089392a295252ce5249e88ea5657ca79570b918a2b408f14625d2d49cbb84bcb99632a64aa7a09f23c4bca327416cad49425e92892aee4595f050c5e9169392519624e3797713e4ed4f2ba8a815a928a54bc9a93b0872f49684ecad13a4d45289547425e49cab2ce25c3184e92f21c2f47b07755c0874ec93a4a5685499608b24a388a927c4bd5f4542763386f116b5a3e16e0792dd531154bc9586290e22a2dc3da420365272aa4f45e92d4844551f14ca78450f622cad18247537057c9ba8214622c6f0aa9162566292716e59d2f056a3e92a2a2ce4bc9f2d68d81272b44d0b318a4943b8b60ad4b4b71968a9860bd47ca894516e46c9a92d51c4745ba7e5f82fc4952f12f1274942be564a896b0ba53d1f08548c3194d22c2149f27608749cc312f14307b4bcbb94d2b657ca989194949c8b1864ec5b2b425e5c9252d41864cd2d2dc17227c978bb4f4a49552f515272304c7)))
(br 107
(br 108
(k 6 15 0x2862dc428990fa32c2764f8b314a5dcb585995145c4983ea462de62827d3b1465acbf23a5a96514624c3d83d92217e428590ea29a628252474770f60bc651952049d0b527cb749423a45ca316e32c89)
(br 98
(k 9 20 0x7b08a94622a5695327e4e493a760d24389693915a4a49f9270de4984c52312f27a2ae54d272929284b81724f4454941eca49160f65a9463552b12309e96e49c8f1aa9f84ac4948b28c978d516e9692a0af1ecbb92d04392d4bc3193b0692ac918b713b4fc9546c27615aa384aab6654c38fa1291f53703783d93b2bd2b0b621c558b724e24c8b12b11698851d2d2da236b281dc49a5646c8b12b1392562555b08b46c28c49aca9d81f45ba8e578b28ab16e2565788da9240a4a13b22cdf4842765b82a29193726c54c932bc418a99562620b25b52d12f5242ac4e46faa6164978d22364bc9ca5615b1a426d2d28e92849495a920ae5c8ab5dc0ca4aca310e2d426e978df24c378b74ec126348b623612d1a4bb9514dc5dc1bd534944dca8a5e22a9895e45802b91e958d209e44844926518d50b12dc2dc6a8b64a80fc2a69c84ea9aa8a625dc57496ab652ca30862a6298830a989e0d24bc31ab6b189694948c25e969912da48cc49261212a2a4b0629654c5252f256bc854495a9254d6f0a31569da4a15a4c515092946a38d51dd17)
(br 138
(k 7 15 0x26226224c2d53724e59855d310b5525351374846d85549691d4dd6f1621a46251b08926e2c52d08927c52d2126aa485453719415e6a8ad0d52dc8e84486995a9795b4c421416e98a5e4a89891b2e5170db08109b46d1724227d2312f12615f22c9789d1aaae86989aa5e4c4a4897abe0ad2aaa18b34ed4f0a395e274438bc83d936978c716627cb50890cb2552314d14d5cc5c88927625a1720feafa9aa48950b94bc988d545d2b)
(k 9 23 0x53c1ec989820ee2155313e4ca4602549b4b453d512ae1362145295e91857a6a2869d8545234dd2514f19912507b4b54f11d4fc7f2ae0954b4428aba4a3884747160d1b02ca4a0874b44ac42a4e544ab93b4946993e1b41fcdb2743f8b714654c3189b2764f92f26e13695a9201ccb70fe2449f0fa2869585693634c9d2040a31fc4d93a2b4698ab16e24636c1acb70de16a9586313634c4493e4a85249d93a1272764f94f2c650c9b95325e4ad2515d15127e2bd2509d2d493a4623644a6a182638b34f42baa18a181fd3513e4e91d18e2cc98a7a4bc958d309d892a6a4fc9093a50c599652a632d275bc49415a2d44583f94626c558db1a62dc9d13513f286938db09f4ac318d309f2364d4958fe4a8c71669eab605bc9fa4e26c49d3504f97226c4887d48c6d89593f4749d18e2cd3d0db5ac6f89924c8b845d3725a484ae93f08b94d25e46d370c22b4b711b4d46994324e0fa16146d35051a6a8b85b51712632d270ad1435b4d34ac2724a96a049a6e4b45789baaa8b84aa6a26e6389f286a882469aa6e19616a4d89316d16a16a9a93e13e9384a90231c3fa560b54ac63832c9546d5d16626a2cd4f4f4b113511b16c26a6d93a4ac9b84ea621321f86502745a982264950b21fc7713d1f4274af1960fa06d49c9191d2924f43e89e9164bc5b4599354ac951be49824c48d312565246592a2445a8e216a0cb2d49a92a2fc5789aa622dc5583e8d523a26e3553d132598a493d23a48d6d11d15349c8daaa0a18baa4a4216d4ac3e89911629e988df27c48cdb2242946381f4931964a8578891965a96203e8aa26c26c9516e34c9d0c10954ac598af13f3549792626a4ac3196d0e224c5ba762563544a849a761743a91d19a11b2569a8d31b64e89584fc930932369a8d316e4f8db09331d5763c2bc4ecdb2922fc5b8c71662924ec6a9263f86a8db13ab28cb49529))))
(br 101
(br 143
(k 9 25 0x4e8b1574a09352424945d8c615a5ea865f85314634e5984ccbf2c61fc3ea7a5d8b13544c91512b22c1161f49e9412fcad16a28c870ad4844cc2e47b2f42eca94ec25c2545890e2a4998d31462cc4b1512c62745f8a311618c5711e17a6f80e24acb31434fc870b357c08d224871729a84ecb34840af95a3f8bb13a438c612e5495e057912438bd0872545c8de05491620c4e88a92e17a4389aace14c22c274bd4cc5197e23c34c418a310e57a5e08e37c4b82a25242b53d22c4e8891be8aa562f5230df044a8e4b8ad172254978bd24623c9304492729692869a5627e548959260aa588276ae91621ca594f12f28e4c9334544ac9282bae257d4913b0992ce8e9152be598b78a912549c22a5196351c4d95f48408d4556d2be26c9588a9325249f87d25426637a6a11613b12e52ca4845a42b69725e4aa8a902be3f93f574a09334ad1d02fd354544b8a94f43089f8ad2463e89513f25e48ca4851d3f12e5684394715a90a4a34c2242e4a314b4743e8950438569469d94927e9295f49c9d08d12245408a24e32a8a0ae3695a2422e4550a2a7a3e89ea6a01bcb928c3e8b31942a9331a648c0e20bc53c9193f26632a7a1549493551427a524ad12226c5241d0b261464d554547f07d1262649509308b28c8a97912a2da999490b928e9e81471941a8954d4b9163455550c24749d09e92a5d97a09b15d24c7d24a14b15e3e9662924d469c7d4cc10e9a89e92558d2f0510c64cc6f3549f)
(br 115
(k 8 23 0x16a09e2446089b26a50d5d2be4cc4694f1860c625e459262d43789989323c22c99922959621b43b84391b24e28c9185881990e999711324f824c4496a25c5f85896d24e2fc5b89522c5182c52725652d354a427c5a8b691e30c9383f94f2aa27ca595a8a84fca19472a29597929e13c256a593327e2fc590bca564f86b13f48c4ad552ec12a3a89925212923c1d5674f4518478b52c20d44aca795d296514938958754cc24649d4d18d5f49ea923e8a4aa214d14553c5a8fa9489f92724611e9591a07d4d494847a563223a82352b1641f55f134b10998954ac2963e94353c4c8b523a0fe9197625e23a534a293d25e11c58ace0b2a998b056a56aa927454a912913f04f97653c23c95162469350478c32c4a9058a9e8aa560a90b145460c549762be49a5634d330459412c453ca9a2a14b23d3349cb3)
(k 9 22 0xb6a6a4f9712fc2dd2112f15249c5f9529796e5ac2dc9f2b4a79b21b22dc9511a24c4854704c93e365231764a4043b524e89b15a044aaa11c2748f0fe5b452cad4843a97e4b42b48d16693a2a12a09e5496a0911210951b2978baa523eaaa09f2ec568b515204993e2a4bb4d413b52d3f2cc1664384a96e2b45497148494a4a0972cc9493f14b1669285da5e24a908a9048aba5b43684e9334d45692aa49aa27e4d4a383193f07d58cbb13f1941f4710de30c16a448932be4fc4d49f890abe5d83e9625980824493e5b85995a2a45744cc978fa4b42cc3e89d2ce9284b8de4a82ed4948c5f91b4f407d041a6a4e8711624f84f8b222a5483e9666a83649f1865684f490865354b72862929191d16a2fc8d95e2f46f80a38b149c870de0ad2929393d09d494c322c1774549a8b149c3d8750de5482b425c5488e568b220c9d11e8a8d949c15a938fa1c44d88aa6a2ec9f13b28e0ad4942664389f455270de4a97e2341725785d8ad0872be9ea3a27a3a89501ec8e89d25451ca310e30cbf0da15e5549f0af13e2aa264264bf474ad45427a495151151d49a91a9784b8388b12a44cc9506113d0b315e3644eaba2b44f4b11555e47d0630b34ec379294945c53308915a2a4c327cd508715e0b11b24588712a2a52f2d40874bc4f897a8e8a9290fa5e83e83e8b12465c8b39790bb22aaa8aa830c7d4d53d27c1944b9521523a84d53d2f24548d16a09d454bd37d2b)))
(br 98
(br 115
(k 8 23 0x9781dc1174bca522c4991e0ee4584f08523c5a88123655d2b0a78c4a6e97822d2f28223ca4aea55c09e1fd2b07923d4d45cad11b08d91a10a45a2e2a429ea6835a5e12f1ac4bc8145cad2bc46c4ac5352f22c5493613615a9592329e5e853caf11e4eca08a7a4e5985e8429272b4bf17614d2cc26d232ba46cb74541674dc15e47a5e25c11e458a795e9588b9361625ecb31762fc5ba2a4fd2d0458a9096a5e47a2a2cca98bf16e16ea488ba7e4f42dcbd2469493926a0b30b34b4d52362fd1f)
(br 106
(br 139
(k 9 23 0x9691e25e4ec971b247c6f8908b30de34c558df0d92dc4949a9312aa53428eae88aa9a5544289a8f2908621b24ec4bc4bd310c57504288d15a188d624a242189351a62dc9504d0da2b49a962c88a685352532aa895526aa581a4b323e056a62534b8937252484b30484b3234988c0859ada268598e22b4af09514a1dc428b11362a4568b71be166166ae94d15a1acaf58c3102bc770c4ab8a9122618469a6438554ae9894c40e248531162255952b626eb88575512aa164625912e2312bea4a3121514945f5315743e88d584574988b14a4a082b64dd5548423412f1dc5995e5293b12f1a4485954942ba578852765f53112516e4a8b169c4544ecb895126650458ace2ba0714549f9372e2a89332aa5054b5b45d077021c38a3e1fc6316e4bc4797654c568a513b1354ccab1be1562b421c8130c1fc0fc6c88504b90e3face23c23d4b2cc2acb12240b74fd2125e04883f25c5794a978979562dc568ee1643183b9520b7a6e2a47721c1225789d2be15e4b8ad204c30c30c34fc9d86193f4bcb6b060d61864fd215cc2bcb129625e1314849795e37c1acb729625e5589893725e4949b54c58c4395326a2dc950770772bcd35ec0ab136908a62c623e928c600b477294970d6274408a915a0ab26e5d86b02ec4957b25c770d64dc55a425782ad4759cc31a63120a4d295f2cc252a9825c4d2ccb10b30590de06b495950ada4a4549a8bb234388ab2bc69a960af18ca59730a604b5632a626d370535ccb38ab2bca58ee4ec4b46d1665b8598a98929312cc69869a6a4b8b72554f)
(k 9 20 0x30c11f2ec4ba420c32629089d8219869295e26c58902121097454c313618609d29a52a4a4c48f93d098a428a95e54823c9326625c951a614123e4b5212ac6a4204595312b62ad2112a5b89784996e4b427424c9e96e0b71312ad6d0931ec278a624a4d89d92e55a6654c97a4a12e8d9211f44cc5595717d47c47d251bc950952c42664b84ba4a1fc49891294494469a606b274c30930c60b24c443986578698bb29a03c93a5793323e2984994d1210a989a579332ac69899a4e3784948a90e15e1dd2114d4bcc303489d2da928ab89295e378a789093a6184a8970b53d2a425e3985798615e5cc9693b23e23c589020de4bda7112958438d317624a579372be12a2a41414dc9290e254a529e2254704a8de4eca392124a28e24a9d88525a276494af21c9b89088725a4dc9dabe15655c57aa64b82345312526215e37aca12a4f59108a1f444926024d5925c7927e1ac9084ac8d90e2e29095e618988792dcb34d411e25a494478852ac24247cab24a4b8959a61763f92a2422425d979095494a08d31dc34c959621262a66993b0ab4cc928bb2a414d13a54a5e5b44d54f11a4b427e92a7a2c49089fa821f4af13b37c2b237c4b89ea5e12e24c6d0df2743263ba425484e9210fa224468972ec13a548df29425c9095623cc309316d0714ecc308da764b53d07d2c49084393311e4a89983a0b112a4b8389862483e89312130d370792ba4b44a8b15449296606f2549893d12d126364b30c31dca09252dd29))
(k 9 25 0x12f061a769489322c9395729231258496851ae629625c9b97314b2e65fc930a659c24c56ca32ce21c4dd7354c319360a33064d96724630cb99061760bb21c9d15a0ee4789708725e4d86189d2a4458a988312f28e4395e29630c978970ba22c9c89b9672bc2b63b8cf8b55c49c9414ec1491dcc3296b9822d512b69685a88b2f648ca928d2b45c6989516601dcd32bc438970578ee9589548ca493f2422ec558b3052a5e0bd514aa92d09d97a2a45f28c15c5e8bb29624c54820c549670832b4a308b26c99837972106408974bc2521fc8915a18c08e4593726c299620c628c4b973126bb9be0518518c490eb38d252c908438832449d8c0926519a326622c4d84b4bc4bd9b12e6f8a2a822347705e9465982f8ad2ac1a42e52f2da5541a40962e4834bcb382f567129604319460774bd2137c0e24c4a325e4682244d85337c409620315144dd2f2aaa083b89794659c5c4b1242524ac8d31522cd152bd1702ba60ca30f205712626c99ab259d771592eccd94b24204e57308e458458de52c4389328cb145c3d9be254598ab25e4791b17e8f93509093545c22e5b93f2461360ee2dca584ea5e20d1716f4853724e1468f84e97e1f43d845d2f2b5250c34acd9)))
(br 95
(k 9 24 0xc49372a53b46cb684acab88717a12a37a7e27e0de8daa239c12c60a6e8e95f13626e9a8a384486910aab88eae626aa089aa4a4a430caf2926f896aa2254b295527a2f44ed1d04c97a54c7f46c4b42b51d30c2a22f4c4a3a5044c9524a44ad210568bd46d5f1574945249b26a979b60594ec9e84cc591d44d93105484cabe12aa884d96eae97a2c44f83b823a54a369b8c70479be9a815e619354ac57d330af37c5ed414bc739b613b4acb68b71be505250a94a4a794345414d12f53cb58a4a821f44c863a4a3a8a69332364947f11b1665893f26a7391d1122749592149c24a39c3e94325626a4ea3a6c8cd028cb18a918eaea2a2be9988a9325acb095704fa6a4bc9da4a0f29c89c94724e948a893119930655cad2922aa6142ac9d1254a56b0ad51411297a6a2544755f19a6c84f98204a95f1fd151062cc99a360275352642652d0a0a6a8a91d13613a6089795a17a2b55712f2a53317320c25e8aa3618c46cb311d09dada4a45b58320c2a497a662ba2b4b304193b5b59707715623a529951325c43a88e92a39d511412524bd7b19515721414cb09731324a4a095123a2da9094a1d455c5292a2ccaea6a929b60c70569069789a8a18ab2b45e93751d1d37d1f)
(br 92
(k 8 27 0x27225e48ca328646c9294b27a69aba4fc7f25a8f89311227e4f8b31624d411e4d826411a4bc9595f11e8a93a24a5184ed472b44d8cd27ca1a3e0bd1232b51f11f125091a822ce92a5e8a85182f42f54348d1f2b424a8f85e83c95a9193b55c7723604bc991214951547c4bc2ba969152429195a23e8d8b319c07b1dd1550c9888aa82286b59612ae46c4546b1154bc4555528a2ba0ee5e9214b42644bcbd4d51f166a382e24ec968bd126504a2a3e5691b27a4d53f2bc07b1214bd2528a57ca694127a2f40ad57497a3e4851508f97a9a891a5623e8d95e9b83c84cc4ccad0934551f11f15a594aa94d14f4b49e97a97829a25515264255250b8a3e22a22a17aa08c64f54309b12a9295a9198e11e176132495432ca07f34d3b2aa544574264ad24a2ec69a8257c1e5591415ac2b5470a34d40de968ad09a8bd28c9b11a97a3e55c23d4d256739b645c5b8df)
(br 89
(br 142
(k 6 23 0x112594619ce304544544e705695747ca18a926aa58470de439292bc6249aa6e1ce998a892e928ada9a6d92718e2dc8b8d31b23349c91b)
(br 115
(k 8 23 0x8909a9aa5049c9765242ec4a48929254ca693b4b41aa5d8b72869884492d29254ca68ae11f4a45b9352664b4a48c213556cab94b0bb51ca6852cdb1a69d9492a60d50d54d4bb1a650d3f0b38584d54d4a984aa8e5da664a45ba4a02346347c1c8471364489f8c6928992861aaaf975143564bf93929a60ca9847cd54ecab82352551c94976958b891f17a23e34c5ba7657cac94116d4a42353308d5ac2b44d88515223d4d45453410e6a95f0a24e4a69291829a88f93609591a50525454548b724c12b25cd50fa22c8a8a91822344ed4d16e588b68b6898a3e4fc9b2520f2099aa2b3892a966a86ab2e09535457b121aa3384b4baa2a22aa5932564609762a24b48aabe29647c4185d92a9a86a88d26a588544a69364984a8b1296454a945c04ac8f28e13c5c53b06f11eb789894128e2eaa492b27a36c9f2252529a0a688b5244297112a204ad2c5150b7a4a5cc9f92647cb08c127250d27)
(k 9 21 0x25a24e1053d0a8896aaa364498de2a257449d6d4cc9d8a995d2649e92a0c9a3e4491a26e254cd0b6aba60c124938a38ab47c46d3b2ae4fd3d2a20fe668fa04493f1c4870fa594a489e92a27aae8cd4c42dd4d13145413d5b48f89311f2549d983322469490b726c548d32a29282924a8618cd127276a7a7a948a48378b592a93a5a29eb7a369e93f2a29494b19a4cc524b113d554334bb1f41334f4328b125a1f4954844b40f22145a8d4aa226a7a2c430c5514a8a8be88fa924f5610498954a42ec2f65da7612a4f8a38de10a5584a92124c24d6547c2ac3fa2a23613b27a5451f13d4548706b52c49d2919a23e4f4ae92b236334952253107d1494f44f53f0a8ad604b8fa439561274f459c7d0932553b47c2363ea5215624c98a42182a58a39510ee5244cc47c4993b13e594a489551d6714b28e9e8b291f484bb153335254d456847c968fe1820aa4b48d2a6455252c223eaa85687d26a4cd4908902049f2ec26a1b347ca4aa24f8a91fd2503091a15c5786f31c2a44f96e358b684549596d5445b85db069687d12d0894542ec4b54b5442c2b69772824ec5493547d2511f25a17616a1fd2522454533554ba857844a3e5690e4a44b49a82695a5885688fa6a90815e5d84486915e3f88502b55115e112608a8a5ab385d8968f90e0b39152ec5690eba9294c409927c5b16708d2ec13e5d8b64851f06f04d23c690692c45d458a5223e428469252762c4968fe4a827ea8a4a484d945c22a2b413252852a424fca89312344fa76574495550b6aeea28a58a315aa089a98246c08750434856890a4a4689f4ecaba2a1829695e3351f12e095334494c117a23e8d8974a4db)))
(br 86
(br 143
(k 9 25 0x1331315c44092127624635aae9215b4282b69522765b5bd0c113b4bd31494ac810291a4a57caeb2a16d154c092112f4c4ac95d6140ee928a188a484a514302987723497a762da2b24946b54150c9795f152918919328a84b48b1324c45653b2d65843e91b1152d69797a256125234a09654ec55c51a5a17b4bd4751428a928494254ec14c8730a08b23c4985f2a40c2a59231524d84bc8b2ca2f6a097a8e8af82348a8955452f0c122a22c8e93622a5486084995e22c2ac228950792647108723a4693b04190e234498a313254a4a1521525449691a8d93e28212323a4c52f2922be2654114918d1504c933454418af16b2a25049b454a492127e4cca7a865e82824da2aae83098212f47431a8a2824bc458e2061704b492112314f2da29e999455c49f891a82574908204ab4749b15d28238a4a0fa07d1d5252a426c22c4ca5e5ccaf94709b48cd58b10e212d2d31c25e6385754325e2829193624c4b42f63084aaa29285152f10e5b48b28c549ce6d86d99a0af15227c2acbd896a862c4af98e39c49a5e15e2a54735420c2342344f9211524195f03a86b2bc3f9360e2135330a8a66559aa14c5192312636517012d674bc4f92308d97a25e638ab24a0ad98e18e9d9470bd67c50d2315b18e48c8d97d59c22a4aab252ce715e2ac4f8feae84aa2e2c44993d23a698df)
(br 146
(k 8 19 0x2a41849b474c72362ae6f89336c4e94925a4544c41369188e861835a465789917150d2b1566d855d15594454932660c735490a5a5252f06d8359be1be909471a631d2b2469d8d909ba2a4cc5345a4b893b28e4bc27ca788f32a5c55124e8a8a7a6695895a921269f9ce16e2b626c5b8a912a6a92e4798b16e26c548d607539c9396d1649082a8ab14a51444ace14a296b68b388d24e30ce716712a958738c362c7f0a5ada4e8a88a895e26c930d5242988df4542dac6a8e5551702552b4744bd152425253d)
(k 9 26 0xa4a5e6a9511b236c26d2313351c115484d51b6ad86a9232b69d8968d312d13352c9792114d1534bc938d524237d5b2e68a84bce7292484ac8d353c4989385b53328e56ca49614b49c921106588d945c146aaa3a1b64bc36d472663642966d92d18e2a48d9ce12f48d1550c25e6d88e823d1531d2306f9b64fc5e92324c3f95b0618c736caa91d51c4753308d85047f1521dd671495544792718e8a8890a92866d8b139c1ce12f39c6b02bea69362e2979ce2e6514af87708223439ca914a474b695523caf05552f544af8a9236354c32f22dc6fa2a334454d345c6ca6e1431be6d86da5e2368e88ea660df4dc930354ae953136ac8104d56044a8a928a48cab86da6e2f52f23a8aa7a11e1ce10657ca88b74dca7a2e5ecb386aaa62f4908d34bc8e8db45422e22e6a8ea22e39c7f11d48c9b0a8a469e891a8e1aa4fd3313f1b64f48e92322e49849c474a09892ae49ca7a2e34d1528e4f439d3311ead8578639b656ca886da7a51c9987f50c26e45ca494b3549993d1154ec6992319a4749d1b298848cae8235150a931cc327e53ca08af99a4b46544c97130657c9097325a56c4b441a8e14aa09490b12c2146428a3a429d9be6d859d15262554a3a2e10e45c5e8d34cc282578c327249c8d91715f08d15218726e458a916441a5e0ee23d4b23622e08b1062ba4d82ea2e9794b544b68918c329e4bc48c932a4af0c3112ab89504491e5243188729e588ac93e1866da2a09736d33026d2f09b8fe2e211e2c86d292294aaa9a2a4c305322ea98b54542d48ba620c35355724e5041fc1063fa5e55d1d2663049c94331ce70484c748c8e830cdb19a978d311537c99a7a3652b)))
(k 8 20 0x27c0a32b660c3d8834bd5d2a62a4d30bd15e584ab94d2460a0a3e23e3088915e51925162a19b62dc2f48f97623a6385d89f0e628c418c72e648c49a2e2360db48d2b048d1b23c438bb45c15e36c5da4aab8698bb26445c8d93d162ad82bc2ce8da6e1dd172962a493857a465188ba3e05e92512615156c8145c6d847a56132549232bc2f51f08f31c28c639a6978ad91b13e224498b12465ba2a0a94540b74ed250d513f4cc92a2e4a491845c5322e24acaa666a8998f628c32a999824a42a49947c3543c8a50ce154608b125a2a47d0b72d413728c28d1f2564f5252d62a45ea2a5d822c4c946494db1254741522a245c9396225ea191e2dc6098e09b4551b01fc52aba27c94a3e31c548948db24c47c978c724a8a8b734c95))))))))))
(br 115
(br 105
(br 104
(k 8 17 0x12912a0a528c146a796614f28c8f0a325a545590a34f5390b915d2621244897a294b682faba2354f1151ec254b88a70bd5fc96a464795131a988a30bd07f12a96a2a1843a8a70751265653d0af26228c7907548d37053946ad8508a513e29c478a309f36cb349415c14a4684f97a56428d5b0bd48c6352d12d36c57d3d49436cb347c2f447d3b0bd27a8a84dc24c9523c4193d4c428cac8ae14a3089e89523e3a8bb8d62624544c48f84f94a9e94e26e9181065194b2bc3582fa3eada3614627ccb)
(br 109
(k 7 17 0x2f43a936136535290b910a1fd3b15330d1f12e11f48c9daee2bc0a9a829187b18e8fafe53c4981fc8f59c11a598bd0fe2ec5c85c90a0b92cca318e03d2f5290af14e2f46653b574b09710a9a3e5c52d08f4ed4b50d1f15e53caba9a2ba5e9722ae15323cab9611fd4714f1cc28d3105197a264429574a52314f0a32e53549412a2ec5987548c09a25c4d8bb5352935416608559c59cbb29a4d4a9a462468a89749533)
(br 154
(k 9 24 0x14359c952b221c564a32669484ec9485b851a9a56c23cc10954956712927c15a9497f2823044a58d565230a6a4632d2f046a52b294e25ea8821c4aa5224629aa7a6657c9b93b08d6444a44a4610f2545592ec4ccaf92951c9e84a451a862946089b13e32c979370caa622446092a21c5189c8c12042b8af59cac92f0b70b792a14b25430b3e608cb1464bc408af4f44bc12e51d675bc659394cca70cb13d0830915347f14d32a2f92a13e4697610e098a52564a590e1829e94729c514bb02b49994e244a391e2b64cc9498f1bc5d92a1475ec99a5e11e27a5397f13e519522660af2bea191e638bd46c252a58608b723626cbb14632c97a4e2b62dca693924627a9b93125a24e998a3042a7a928c7a3615f1551b4635371795351b29e2b6c5832ca690e9892d12d4cc9eace0c211a574c8a36504a8ab2718978ad85bd2f2764a4ad31612f2b56748ccf030492ace4c44f94127a53c9d94e50c46c538d52ec408bd19e38ccd)
(br 99
(k 9 18 0x15b262b386d12e4dc11e4a84f47f3065bc51a7607b0fe2b49b106ad94f16626ea9859c568a30930ea07f59d890b38468ea4dae29ba3653c1268daa62b64ecb34bd1508b13746cc297b4cc24a2dea69414f41861369ba3622c5ccae892af261425d914ec26c17b36045aa66197b14a2cc54c9b56c54d4f15b18699a5e4e42e62ccad8774ec4ec99b1611e8d807c970ee03ca988d8ae4d89d84aa362face2e22b646d2f0f20a9982528b90b946c548b707b01794a284c11722dd4712f23623c5c9463a85180d660aa62e45b88f4bc28ca9a364f426c23d1b59d4d0a118c30cad99b2f626c3da5249813d4ec8d89b3064a9414543c83085a92a15a4d87909e18635a5e16305113b4bca50b74f44eca12544f847936282276978952b65c88a8b783091b1822e98711514a3057b15b58d2f0b92b29c84193e56aba11e3169981ed732724bc2383d87656c376478be1b361c9b4ec2992a1ac2984b0be12e1869795a2445a8a112627c0a217415a4a85711e27cbd57c9b46c62c5cd3b2dd671fd1f047a7663c4d8a31151154dc584a6a7214698a3610e9689e85ca3692821d5908f28d3338c1422b229445867012e50b422e85b0ce2cc20c4e4ae9155643a867166518a69411e4ad47c9e8872629d828d1f0518509728f84d0e29788fa6e4c47196b23ccf)
(br 94
(k 9 21 0x12501fd6746d5b15b53c46c5994f106358504754dc1844bc4a94215a408a6856ae24f4c128213613c8a82dd4b09e69499a4a1365186f4545b86b2b64cc26d3b4bc0de4d97746ca1826c8b0d612d6f0b709b4bc3d09b3347f06527c5bcb347c13119d230b328a1ad4309f3044dc771060359433046547c4a447c9893619a21c3ca868d850841a365b9762520cea58b7092a962964bd512824e4455292863a8978a323e50c570a323e1e4ba92f1152cc5c8c23352709513950446d3d19a13150492a96136136ad82949b16e25d9f1821369885b89b17d2f01e4994942f86d10656c23d3709b1251064781daa6204c8a3614a1ec4b9721064f84789b1953b08f13b2645c85f1361952312f04186d14b15d2f47c23e9b9232b628a48d671674ec2553d46c5c4a8a4a32e51c9181dd235bcba93d2c654ca59c1494a894125e6242e83695a11e284c1153146504571371422548108f236a6a3e2960a34bca3a3611b26c578772055b1fc2a28f93753c47c6093d24a59a2a25e4dc9e98d49c51426c598a5a8a3984c54547c494195371ec194264a10cd47c26c950833051b12715c2848f96e5daba09d85155920d3924651848ca310e4f48f05987b17222d2709d93913b57ca316a8f81169da3e26c9b96b23c5d4478ad96647d234bccf)
(k 9 23 0xb390e1e4234a327a2761ac2b4b588316e23c608d513c4195a4ccdb9a3182354a191f0ec6583784ec43ace52d5f2fe8d8da49c19e1e52329e21c8f8cd14649c770e329629a8d85914d4ccac81dce35044f547050c772b24dce328eae83583b90e33c66a464a49791f63c2763682d8939367186089612f272678d62461dcbb0b8a5e8f8b699646d531670ad0ad95a49c578762d627a5e16a2dc1d4a324e7188db1e17228426caf04b51f22a23ea29392624a493a5e56853aae0d626ce309646d5316113250c5b8d512d28c772042764787f17157c4945343faf68d82368a8fe9b85b4b3982a78a788f4f49518f13b2aa50d5f04aa3654d6f0a74cc9b94f14f14f255232a44e457c3c85389c93125a5490e14f2ae5052d2542365ba6e23657c48c8f29e18296a662a612ad188749c3053d38c5351f19631811e6094230c5a85aa4a26c4cca706094524e9293d26e4cc5192a264568b715232cb392f23e45850d1b2be4dcc182dd1b2f64a41f49556446c870e3095564a19295c4ae81c4ac94726e1f51b306548718a30478a738c609251964a4871372546353359c4ec20ca347ca992727a3349f008347ca79574e53b27a51828d5b24e5bcb59570ce514106518810be26c398518ce21d3b08f94621c93a9e15a3da5e0a0851ac22e53b47c8f00ce51a2a24ea59432ce3a93b0d62ce2de55c8b12f28ead8479960a725e26cb5ace25ead8cb4544fa464f423c928c11021250b8a9e17cc18994bd7b08f15d1466096f095083146278c1096978458a36dc22c248811725ba7629e358b789d946ad94e24a4da3e11f116978a793b005b2b52d4bd5b32226cb694d49ca32ae67aa60ac8399824e430567196a98acaba9193b12549ca593d04ca961ec2144ca7a354b3a3e5d86084785345f11e9386f27627c9508f1e424e6093d1271e5330c14e43583593d2dc33ca338cb3))))))
(br 102
(br 113
(k 0 0 0x0)
(br 93
(k 9 20 0x9193e25a46c494a18790b74646a84493146c27ca09824a82d4c70a327d3909909946c13b46ca1a7e518c128428c6097a8f9490990970791822444c53522e4f84b8e22e42dc8d96a4a814c5b91717230c46cb52548915e2c431c26a2dca28d6928c15042dc2dc8d8cf1ac8a8929728c838a721250929724f8c71ac4fc7709946c50c8d98250a5625645523262585390b2534a383989230c2b88f9392e44b45ca762de4551712a13f14113e9e94714347d250ee428a384a88504fab69892d13131d4326a08556d1902255f26242a3e8d8494a092d4f4505790cf5bc31d1f0a192346d5b0ee2b22928d8771435d496a765184ed4323623630d4713d4d45049d95b4ac32e8d92d27e4ad2313145411946c31d5d256af89947cb726c2dc2465e88c98228c2f46096ea2935054cb72ae1ec7311f3049f0735bc22a39a2e14f1cd6113f2ba524b892327a4c447c9e84a949304918305332c29f828d1f246989394d42641cd1916e4f85eab61493044f8b727a4c52b14903053d59d3545d1b091a6a57cd508d8d62848f8a32e4a7)
(k 9 24 0x9b2829e822426c5e93546c3f88d9262a51f2dc45c54a2a16e62427e4c53d23e28e49a360b668d1f2465244d9532965194713d23e5e94f0d69a8988b091f25e54c2369aa4651851a320e2a391525402a5392629f95d2a68f94129253cad91528d3b0ee09aa3626cac95f2d627aad94f282464a345c132b391f2624f94e09d936262928752322c51f31c1435055b08ba8698856c9b5ac9d91f33c2924645e88b95f4c51b0a152c5785e83051b4d44c491a2e2bc4f91e53ca184e51b47c3b88d8d6346464989752ba56c8b94129253c3ba7611e63a6612304953d1c44d53159c189266548c497a2e567099a362e46aa7e454a3026ca946c930ee27ca718e33c7b13529214e8fa561364544ad3308f099982256a294e1191949a8a692526247a3e2a6a3895895aa62768ca2a4a89184ed492822dd4f13147ca19395bc11e4ed3303591e5049ea3e26d611330a713104cc7107162cbca923228f88f95f4c4a72869a92a4e51b11701acc129c29c95a824c53513147c9c9151b426c13546d31060860a6a2c4a693f46c329315243468da3225a4e48ca5628ea782669ca6a2668caa62628a82629fa3653ca59230c127e9c92b47ca7026d390fa2845f162524812a416ea18b52924e45784484992a47847c5048f91e4495a143236448be035a3e5089285b95a0ce8a89723cb10892c64c48d93b27e1122b9152ea5249b31cc3)))
(br 138
(br 99
(br 141
(br 113
(k 8 15 0x18b56c389795549b91f2b225e5247113e3588312f13c2d42952f15f4948f0ad9274bc9b94211915226c93a5e52492aea2662b2292bf850a6e8b899a3e29247cc30c1136928544ad14a2a45086f24e22c97a964384cd5b26e524a5ace10e13625a9389322c23257d33136ac84d98b5ac23e3055949422c93a3a0de4949b837ae25453b08105e87e4d89b88f2a438892a4e8b94609b925272258611fc28c245252346555d14b29a514a885e4a5524ad8a126e9385188f24a52cb38711bc11e938a122c29a92846af28c8478532a4bf)
(br 95
(k 7 15 0x14914725223d2514c3d82c485029a2ea98432ec0ca4d9171022849b1d435826d170c23886d09b1ec378c124c24c24c5322c27c9284c4bb52422e4c4751ac15b55420d7f2441d52508d4ec57a5206126c57a7246422c24e9898f04689f93e5ed275cc6857f26e8b926518bd8bb162176af88b04695d2ed191262ce57a662e613e09c90a4a45312a4d842916a989da664741222946b28cd1)
(k 9 24 0x45c2b97515e25e5689f9392928e843a2e988611022840fe4a95a51c2552f30c2b49e8d1262b983f829a4bc952d41fcbb14a2bc8524c0bc57ca692909345d53116344118b38f6358978951865b82d430cad21c43061917126438ad15e3182443d8b713e2b49520c4e42844f4a487113d2dc8b22ec0859d252ba474284c312f45d5109c8a21c41a86b2d4254419223445d12f15e1d4948a9a4a17f2245da2e1254a49785e15e6894627e1468b8285174bc9c857ca323aa493d0fe0524b12b4c315d22e35856896a92a382a4a14cc8f07f03f93130c998a92324785191208f1d46b25421c29a4c495095464c324c2c49f93d2725d82623f88f21c26261a5e2ec22e9792613e1fc4b4a49262628c92a15e4bc4753123235824d31272b989c9170c31164483a85e2ec929464d828cb11732724cc930be68a6e1312d4408871171172aa204308710f6284979361bc4390623c568af8a692d0952b42553d16e23c4bc430750ad2145a88f1122ec870b50852549326d5309784a92520c2d44748724c9b22ec982d4498978439268b88b8b51262f43d88d4a4176428ad20c9b5cc998182594952a4254b715e2c41b42e843a322a4608588510ba5b9422324a4368a896a4c412aa8894962464219330ea21cad09e92a12aa396e1621bc4287512622e3086d2344bcaf08508d2c43a8b72848f0852aa25a12417c4748b92f0c44490e988b70c216e272a88ba10e1fc8f0872849b30c15f4941292148c95e27c9308f24a3d85a96e22c9b2661362184992a0fe568af90635a5612f10627e27e92845aba51a620614ed331262621454bd5d2d2153465591194ac2b53f08713127a9d84ed315742552b15b5c55130c4bcaea9a08b24a9d8b514d08f21c278a330d390952a208d1592b4574a98832551908312a2a49b2964f4c324a2d54704a9864cc9c8989421ec27e61a3209b30c9293d51c494a32ed1f)))
(br 139
(k 9 20 0xac8a12a24dce30aca764a57b0e35cc588baaa62cc2fcac83396299861a962a21626189b0cf52d2b05a8b314228293893aae9d896893a9a4595f1574aca58ab8939c61fc5252b4cc2b423c950b112b55ca907f5ec2a43901fd2b55c4588e2921fc5508f18c5198660856c609370e651857d4d524a58d11334c56b0ad26657c4d8b888faa22140aa508612821d81d98211628cb5854854946284998a0a4e9d89b20c47c5b4a88c3a3e5053b29e282ad8e22be9b9c6186a592b14b14b08356c358cf08d24c2cc850951fd2b0ad1664d8711469481fcc111a26c2a48f15a49d314bc5d89b808915e4d8c356ca31261ac5f8bd91e97854a564cc26e47ca326623d6b08f12f28d571331fcdb25a9ea822fc4190a62cac8a8a925e48f871059a7a1493452b17e4bcac94b1164781424298608530e52d2b01acad4ac5d2cc3387108d29a478bd4a426e969461462b4a4a7626e4ed310951622b423e4d94623e619b61411465253b2be5444a52b2ec2a2959822e212227aa08bf5ec60828cc1136154305732f62ec9f88b49c24e59ab62e21c4b493d2b22b56d38d25)
(br 147
(k 8 17 0x524535194ac60cbb05cd3d1424b4d12324c4a089695d256544a49769282cc8f0b346457a660b149454463133525251525ac96a764a4a091d29a24a5048e9291254b4a897651899857c8c96b27a52d4753429a99a76504c10891621629585252525a52c5aa762fcad0a0aba4a52f050aba53c2f2998ad08f15b5e54f4bc20c5249b95aa089983da8253c22cbf056883142ada5e12f50415aa68de1153b153133116a58a6ab62829daae608979412dc5a8a0856d2f27a52d2d0aeae22f4568815d4c88428aa3224cd1f0a5a3e6453f0ad0568f625c5191e56c45820d3b2e28f83a8550ca2d44296660a4a718db)
(k 9 22 0x3588528c26d3756cb38528b74f44b4b12e60754f52b12a1672d4358b114b13d5cc4b5672de28c379660a326cb70989391662d52d2da5cc5c459aba4782e92d4ad2500c6a9a965ec459712765245255d0b34b449852946928428da474bf05449522c4ec548b74e42721fd590832c427e0c11629f91610d4d4ac4ec08b70cd5a56a896b28a4b49ca5e564469834c44799930a2c4a693d2e2b7857d2f54c11d2a651d5127e4b4474c14c42fe624b593f4c53b52cc30ae8c14bcbf96b27e5348c9460544836a48eade52c9f8106d4abac291908354d410b7116624b693949451c52ca993d13f28c4e452d3f494575874ecbb05889321429a106a994b1864d9192b45484d8ad2325191d0418a326c52cd19252e61522a2bcaa661861ad62a222cbd03f29aa0a5e15a959b627a5bca08b52a24fc184a788b12f29e9289290e16acf8645252ba4fc9e85fd255058b0a0a5e3693723aa58494284a895a142608a952cc31252be15952d2f5cc0893225e54b5442d4619530e24956d14b272cb8c5a320c22d4928a894117ec393706192552d2d0f62ecb597329eaf85f906a689b8509822143045188323c4e4ad06093f52cc3052abe2d45988313e28c3389793692a7671a3e0db0a90bd8e2719821529689891a5b44581063364aa5e598e317618b4bc6d9868c93f47cba95711f1310c127271abe4a5251294ad33))))
(br 93
(br 141
(br 94
(k 8 16 0x1770955fc20d3f08314c1d4a310e1c4244509321511291255b23237a7e0a20ae28c39a62544488fe4d84f050a7e2540b20b49e9061462a4289363fa6e0a89274ad3d10e1364a8a327c1acaf0989324cc4f48316e6284586f13727ca985fd5b45c22ead95357c232bf8af5745444e468d313164cc508c515ead9194fc4c4a88a1163132a58b71533045449ca7a2969fa562321194ed3113b18a0922e6afae20e2a88519772855905097f2643b0a315e3151701cc87087544710711e45095218a1ec22ca92325445113d14b57c9f8b8a4658cb708baa26245fca893e2a2578a99332eeaf863487464c159ca70644494651f08706b1824a83f91716a1529989f24e494a301bd674cc5a92547c22c3052552ce3)
(br 139
(k 9 20 0x23a4d8468950953043049f1fc718cb0590c14c4588cb131182244990458369061bd312b659c1cc4726e1fc43859214bf012d312fc958e3196c785f85f90a5785a831846a4a4cc9f29628413698854a924a45889f28c4b43898d1670e22c828c4f8e24d8b38a252c164a11222c49504f8bf56c958890d6162418e30bf2629285149b4dc4c454d2b06d2fc9b92a428a589b8538ba27d310832a4164e31420fe6551d3055f04184d84d9675255f14213357cba9c612a0ba4c8d604daceaf94b29c142418e363c7f0a9136284af03783995f1162c89b0d6a483986088513254a625fb2e1522c42844c41d4a929c244989622848e94b2544f97e608488a124a1ac4a91a12a2849b0a119c13e98955112284524a70a914e0d64c4bf13e518e212a26253a5612a1c4609c630a12a1b4136b3b0a30a44a5a17ece8a105797526d3d0b55741a51d1c61c63581fcad8a10951164d92b4c438c890de0a92fcaf20c85131041ab68e96729a4b52913732d5112d2fe2a609531a574bf15b4b40835c55b2d69e820d3d4ad8317d2b64a5634c4146ad82fd2d4c42fd8b15514d5e4c109b26295a9217e28ccb02caf271a4e252256a88a726e524292214310da29c2144f9529884292232cc5)
(k 9 20 0x2be5454923213c99ace22c6c4ac861a329f89fa4a11a0af8c35e451973116a688d2664a97f0951062f87113f4951f03d8da574c78539165f82fd5114e32c24a22c7f16a1251c48d38c5444a89117e4b4ae9891624f4a48cb26c264132bf92a14d38cbf16224a51a32292246498719465b85345f89991a2d46953d4fcae98a29a1235e44da924a49891f1969393e2fe57c8c8cb2662d4538302a3876ad91f54c23e968951421331b426a9a23459d5517e1514b49cab60af12d5fcaf83529c218b10b20a595729d792ba06526227c9916451c8c9314ccbf13127a09a51936262658a88cb13603a8e98aa481b4a3182609372646194546451d5f53429a538c32845893105385fb0e2c4534834649b88fa4e38c6591a10e2fcc534a1161b42eaae89ba9a38ca714d30d5111925230c988cb6742be5f859d732b630c9193329c9b9271963151d0538c328aa89274f53f2a43124c94d29249c2c92d23e54c2625497f23e54c8728e0934a4314a8a7a38d6708f90e10e38c9f1745085251d14723a23e7185a88e96b24a4390a5745baa210ab88c11314f450ab215153422c2a4a7474b88c128e1262a4cb23e38c50a9611d5644753328e20c7182d4e352ca988ea7a3584a4509163044f8499965889e8ac82c8a23057907b15f5a4bf88caa64f56708d16e49c8c89f14e5085a52d2ba49c9e9332a68f85a55f27e27e4f5592e254c2b22e9692fe244a9a5213d5acbc9532baa891924e47d312552b)))
(br 139
(k 8 15 0x12715128ce309587349c9884b52738c4cc95afaab89f9550feba8aa91f2b62fe958719932629994b57c08621459851a3e7184d2625482f426aae47cbd94903f9c612b4c4a08e6af813e1fcafaae95aa229e4ad2754c1554cd5f4dc51416712a3994f55c55ce32a4939375ac26ca88b31371cc57c2fd7112a949310a12e214293894891234988508db57c990a128214148c8526230c6d8ae2524d91f4fc9d95f24e4b449d492625446d9462a65049898213e2442444fd1f28c1fcc138d250a793315c15d53d4b1ccbf854c949451cd3f13e38ccb)
(k 9 26 0x1fca0a96244518288912d44593b1634cc20c4588c9511bc4cc952da282bf81fd4d30cc10a095f28cb88c115f2dd2538c0954acb189b1464e54d27a5b9410e2718a0891494998990998c32545298236cbe8921250b72442dcb512528c182928b716abd8534c124a999c636c4c8ca15f27e2fcc9967151282a596338c67d1906092a4944395930c3053326236c282304a89c69d89928ea985046512b4e4504c128ea2892a6e23a464988305412920b3534a48b51953b13729a998db02548e8b317e458508de608b538c1c617aa098228a14d17ea09371bc16ea69329d94f13b2d46d9460b75149891d29654ca08db266b5817a12aa6982296c889e897504e31714ac6d827e5f95d5cc6d8bd12d4acad8388599827186085fa8236c5ea3e9d8399424c45149da8e2769ba4a9392912907f17e3989f25665818228cb592729e4fc65119292254b71390958b72ba53c5a8ca488a10b746458941182aba8a04a9525b82b94623a60854849cc116216e5098113f28d4d14914616a9fa7213e2dd411b632a6e28a152ab9372b21492c42f2a4a7a5b826cb717e5185e85149ba9a60a322b252428d670a72323144289e96e28c17a518fe13e59aa60a14dcb38a71669f86097e9c8e612b26caa8a325a1714ad6d030d370a753d3f0950a9122a694b4ac968518952f41ad392dc2da958b68a34e5b30438bf4e4c5052c9917e28d3929ed285e8b10da8c9274a44a4ac95302c85f93d0bf515710b32c53f2b230a5c55312a468db09109590a1f85f8ce13f2fc3f9462ce28c7109947c588969592a62521294fc5152b1142c8952346dadabd89589cadacb8a996d624608a98234264b31cca2a7e4dc564a6a562666d839aba0b25ea3203292a50825432a561ccae94917a256a9ace26e8f96e92817e9b8ae658186549820c630cb7059aae5386299659c938b538d23)))
(br 96
(br 113
(k 9 22 0x2aa4cc9593712e4f425c4d17a548bd8b70851863fa7e1461410b552c45a9a28c4ad5f1fc10654ca32be38847852ca32dd6b0b507122d2f13b25e9985e8870a32724dd3316e2fc4e4c32a44cc4eca30f629a9f88b4951f0598a355c5bc5bc8f875624aba6614697855c2b6b19370e29794928d5104ed555448f8a14fc30c215571664fc398a357c65a2e24623e4fcbd12e322a684fc998ba51861a5a4ad1913725625c8f84a94e11e59d372b614e54555045d5f5257908f2d49c8ada661168f89d983494a3023d5f0ca1d4a323e0a757c35ace24c16497296ca8ca8a89462940f97e04b159096afafe6185285097a29c618c232c7f0a31672aa27251aee2ee9b92d10a186a585193315a2fd1f2a411e548ac92a52c658c614e2fc508478a32542d4851865b8b393f17b4944585e95913b254a709548c6449f9372a29789785e946ae85192612d28c970a72dc4b4c315d2fc2fc4a88512e30c29c48843916362508a928d4d4651b0a795a134a48999421522b4318810571549515314915a2549e98922c4cd5b0611414cd3b1331a34f52f0479165dc3d8458feab84796a13b4f51728c1cc4593d047d7b29656c8b15b1ec0368f8732321543f99116a9d9469282a423ea687629a59a7623c4592e0de4944f5174ac2d4a284a8378b52b43d88f28c26845a564988f8c492f12c2d52b2dc17b4ec4589d96a0b28b896a3a644509464bd1b07b0d8a96928a697b0c211f4948e85d2ba5181da2e0e697a7612aa284954b2a61ec5097722eab85e4591525ec50a3611e55c508910912cc1d4a323a5148b2fd27)
(br 101
(k 7 10 0x4a85d23a2c412631966644a49450755ed4d2a41d53d08b0a92362b95a12a16747415cad2a44f8651545ec3a89585d03b2b52703a95291895ada3f816249d2b12f18654893a2e8d8655172a69b88f2a44a92b16a24e598548fe5ed4b0ad51551)
(br 97
(k 8 17 0x23e2ae56a7e13d5253746c46ca4a661dc5254511f54c4fc15aa486512a5391f48c12d2a51b0fe4dc428b528a22447854c54855d1d23e2d447a628d89891f0ee4cd1911b25ea289ea6e0c8a9aa295348c95147012c955fca686108312f5fc8b07f4751b08c95f29a8d93354c9d93711948cad4ac51455ca295e28a8f95f2a25f4b789191e18c12ea291f2a65b96626252d312565d55b25e5cc9b87723e096b12654bea624749b84a95146ca924a166a68428a9847a36a89455644744cc6248eaa2989592ea4942cd4d65c4754101fd311314dd1b23e2cc4bc0b155d5146c0fe8d8b52b6a4a56326a0abe5ed17)
(k 9 23 0x10e5693b29c4e4a10d69f81d5492fc1644dc35a7e4a8438a523c2bc47c5248f08fab24dc47a32116154b70a5ace3994e15e9397a29e2ae17e9396b5249291f2de4dd170ae96e2629f847a2e25a06a06a4388f2b44cc552a619456c979392f613b52cafa924644bd5912f54c5444cc292b9a76548b71492762a29f8af1395645254d68c68cbba322324e52f0b51194ec9cac616e15e9792554c5245dc57a3291ace5e85645647317457d7b12d2a44892a262366ac808c5d16a1cc0a657d2d24a4bc22d37106388bb88e0e22a89888f0fe318aa83f859c712f413c954c450ab6a889181bcada62239372a4bda2e5380ad6e45945c24e8b8711bc5b83995252c04d1d4989060378fe8b8990aa2ce238dc88e8de52d3111e24c950950754b41645d15a4083f95122c5349f0a92dd490ad4e40de9fa325f82c610e98a5e2be4cc4cc9d9454655327e534bd0a94e42dc9f47d1b0b994f45cbd96b24a4e4978b723e0470c6ae9172962dcbd02fca394f5252327e4c45ec5784594656c95a3213948d4b045a920872b45e8a78e64b51925629256d174cc4cd5f2a214d4bc2c4aba56256a58a692f29647ca0a6693818d331252ae93a762ae23e9f83992b52c9d96ea9897829c73534b895524a9f92f2965642b2aba924e52313947c4cd1715923e15a93a5624eaf893aa20518ca06548c95574b71274f45245b8a72621ac9c853927464bd08b09524ca9514b3))))
(br 141
(br 113
(k 7 17 0x24423e48848a5e5645196e0fe29c691523142f88f24e4085389f0a21a81a86247c4bc0368a28f88f5e4ad937254a48399465b8254b713e47c35922a8814b5a4950ba2884106a6181a4a32b2d082f2538590d65255115168461)
(k 9 22 0x15106317a24c5881cc9195e24c2bd394dc24c18d5b1622dc2dd234fc2c49509309e92611227c3c8e60fe0e6359160a62dcb12bc0d611e5895e1163c88718c18c954ac2a2589462a49b09f84a97a398a489f0fe2bc9793f54c1629fa4605b1162bc6345c23c57c23c7f12c1bc398348fe388988d616f1bc4d88b87112e25a45c568fe98823a5e0d422e292b792f21c8f2a40e2194a90710b12bc0d2408b106a54aa20c6478b722c22e54838aa24a85c55b2924a4bd809b4c4c5ab61cd512765340e29895559c5895215b4c4bd8d69f824aa886a2dc3f8a906b1334c43f9711291243fa2e4fcbd87308d0921fc9b13157d6706f0fe548e20960e221c812f62a43989523c45c45ca4939204524ca95d5c5371490e212f2a4351844c4478af08e92f4c55f104bd28c0f6254588e62b425e568af0e624458aa69585783785708f4bc28d5b0be5488b16e4ac4a83c93e4994e14e2a6af93318a4bc2f53925624ca3a3e2be15102ea625b92a184448175312c415f2c49892a12a51d5152445cc52722925445b9394dc2a24aa3e4793f12b2a416297ab609592a47c31862292628930790954c4519521294ac4fd390950fe1742248b4c45101e48f24a958a323e2a4b126cc309b1492c42dc62ab610426c3495b174162ad8f215e2384d92a14c2bc6b1172be2be08f22c9513111e5193f59c56cb119f098b12bf93f29229292a7a24a948afa7209b2beb39395cc5c41315cd7f14928c28d5f6249ca6e539a20b1254544a709b0712a42a53115549c8f08b15309356d7f0c62f81b4a91161ac448932663789e95124e08f2549895504711e49ca318a2c4a952449ca88a88b12a44a9790472664c5670d6152117296458be1fc979673153f12906d5c4d113f0fe0b72548f24e1264bd5507908f2549795227e4bc8e93d2ce9884398a18a49d174accb))
(br 147
(k 7 15 0x26ca58e3282718932622cc38c514b352c2cc68a6621c2cd2b494534554989465b84952d24658815e6896f4953d0a59c649426d3b2b61c6998a9a521c458951262978918b1256544292548a2a9e1164bca8a2e2ba3f83f854a5245d3f0a8a929b82f88f29e95a96658db)
(k 9 20 0x4a42c4af05885894b0f63195e9293f022d5355d6313912952c93047a965982f48b12608b1fcaf4cc11e5785316e2541361ad4b1396242dd6b13925a9e94e0af5c4b312d25253d67047a6e26e5385388f266b385c48f2cc205294942625396f1292dc5995356ca312932c54c998b72722a60599315152f4e52b14d0952dc978a68950814e4a30a592a4b897a660c316ea5a4a718db47c30c5992f19619c718db14f26e1b625e4e4b35b453c478534a72cc2c95247c2c69786591e47c9b11f0d65b94616754c9594923c3994f065a922f468a8a1675343fa5217a718cf22c25e1469c8cb54c4aca494151432d2958c22c659390fe4bcb7897aa638c166b38cb12f53ca319e282314a68b71714e51f6644bca78b70b71b68f8459c632c6712b09c9025989b0e224a489b11414a4588db12f38c68a5aa5823e6292515259854996344344bd1b638d3312f27232c9b8a31832ce948629292a44e45c5293022cc6d85b9a24bd6d05bada7182ce55ca728c9582dd2b30c6d89c96647c2969c9c612a29c4f4b31b638d251454bd7b4fc2729e94b12516e518c31b62de52cb31322b43f88d0b316e6285ba5e166a68518b8a4a252a684ac59ae2296688914e44e52f5b4af48c186a082b44ad4b2bc23c7f27622c54452d292824c4c3061ade4a4a316d48c1369193d4fd2504da4a718db0b315f494988db264246a493114d4ac494e31b6b58a88a5a82b193315127e07f28c81122494478519864c44b81fd414cc23caf0c352c4c52b08b1024c408d204af1224c4b314b15a3f8538e60c323c53859a4a1c45692e4cc51a5236d2f0c484591e0ca62a665449589b1510328913143148f11a4a48b08b2a42a44b8e61522cca30619164fc398a326d4b32d17))))))
(br 87
(k 7 22 0x4d9760a72ec5fa62574a90bb09312b2ed4904998e9881cc9b45c41a5a14b1124d96a17e4582fcaf9262fca19731ec2fc8f13d4dc4593331c1443188f2d443a7208f0da29445cbf214a325e51413d0f23983697e18c5c4ad94633c4198e4cca794349c2fc3c8a319e534979432524ccb3058952918539824646d8c3)
(br 150
(br 99
(k 9 29 0xa189b96e05a91e07b112af90a8d84a9522946789396e2b49b1251dc1e4b310605a48f2252714a2cc9f8cf11b474a094624a2864a51b2fca784f5531b4a313124ca32fc933463d8a546cd129e15149ca9ad62b446ca994f16ab08c1127494a684f4c1a36a18a9a8224a5988323a8f88d94313f28633c4dc8da525194129e2fc41a7617e9985184982155b26d1b0854dc9988b10653c8f94d15a30459a2e2ec29a2b607949c5481391e5f81e4891315455903897e48823d270ad2fc2247133e2a411e5493e58a360832be56d1b141524b682d53b1365ec8d95b26292aea23611b49d8317956415a5f88b1fc2c575304276ab95f4f51728647c5b93938c2945a8b115226cc3024460848ae21f52504fa6657c3e85fd5f2662344cc6f2c45f8ba87d10a92a36047a4aba9512c660d1738ca7823cb10962e4c300fa8db062b49988d98250cb3aba1626189507d2fcb093929e45d1f4646d8122938c12b2112b89513022a4399872964e417414a9288c8c11f41f51b49c9994b276ae96b29e2d4e323a50413649c588a91271522cca30aaa364788d8e20a4aa293893ac662ca996b0e2684ad09291b1464dc471271c4549192d66081629293d23224a6089e95b545274ece308f116a093345c948ae8b947c618db4bc1534949c8bb236938db29a3052b)
(k 9 23 0x17e69cbd85bcc089728c11c9d94e3f87d0b10b125657ca886d15a1d4a72a4544564a918c5e411d4912e4ac5248f49c2a4588acaa2618ae84ec4b29c54429d67116574a303e82788e5385294630851a4e2141f48f83aa6a214a90478e60c42e82d8930711524585d1225f84a8c65882a4a30be1f4ac88724e47c970a915925447c4796261a3224a29c4b8a312a5b94b38c4f814e4fa920bf4cd35146719270fa3149e89b09f26c5928ce30fa13e5c8c51fc1fc4d8c505957c9397e0a938c4f05186a8850fa3144d97e4fb5e1522923fb1e07f28c9385f89f4c43061fce318a4d54925204338ca92965649e8da8b89493509ea622fc2fc182719af256a493127a2c8afa528b8af8d6152a187d25428e0da549355245f2720b913529c4cc9524a30d5f09f5fc112ac8be10a5886097e8c859c5492a19728caa9a331e59c2542151927c588b71820aa94e8b822ed79464f8b157ca59c624a5f8ab99912230ca58bf22e9a9535bc2c41ecbf22c15b2fc4cd6f59cbf947085564a58de133464d68bf29a4d4a593d2a64a454a3e5d8d1))
(br 156
(k 8 22 0x122529265f8a905a91f1593063c89e8ba8d88704693d0a54751b2fc9b1060a25988da762369588d8bf4cc13e3596e38c618ad0474ae93d2a48f85a4a933e22cc68b54fc2a53513f13f4f42e86b23e5752b125266214a289110e2d4c193e31c5ea3659cac9764bc26c9d97e4dc938890852e4678bb31c2ecb314e14331d331521524c4cb1c648c618b525e5188d8a94640a385d9462fca91491334ad3d0569523185393e6588107f15210e319c631c5ea3647cc1)
(br 162
(k 9 28 0x9b8a694620ca12b207d29cb11961165f8589271c44cc3e8da264408a689717649c5356b31a0a738c8f8da5749515a8c84a93e15a26a99a9213f1823e85e8ae87d0a32f4c11628c82c51905a4ec9aafa0f418a3ea9214248c5e91a2b4a905754915a608c326e3c84eca70cb17e47c3da662f4958990fa07519f2fcc892b14d59c4c87d10214e574954644f9822ba9a9220c118a9fa7a0a95249396709191a8c91f15327a21c4c96b2ca5c53f1022924a92f0c14d415116226460a325d8ad27a4f92b17a988a1854854a4650cc1976182998c5095182718124a89764cc46827c5f96712a5d9c611a5f4a917a314910bb2663153545c57c0da06d0fd1729a1f49b86f2ec2f822ccb1ac17c9b4fc4792f23e27c958bd2d46882fd1709395d2c45d8971462d4c11175d4a58d14941162a51712a948162718b707188723418cb123e1f4bb17d2a45fa322d46882c246a4a4cc548c51a22b62345f95129a314618cb0bb2d43ea624d51727a4a45690a1431821692145494f2be594999474f44959f1312fcc19352962dc30460c7d2822ea9288b9522dc99a32718ad1b61c61d44cd192ca2eca988ca9a49c49d47276085232304612a29282be9282345457d2141c4a91272624954d2ca3051938c5696215d4644648d262524a8879182244568bd22e9a93d2528d87192527651c678b126630c94a5e19e9586d93347cc7)
(br 141
(br 96
(k 9 21 0x186292aa94327e2aa9d92b5449297915f1d42ce4bc99abec68fe16254428692b260feb78e20fe0fea8b0207d4945e4bf3024bca1847aa24ad27152043aa249cbd0b71462c44bd2317e2843e834e439835fc9989babe65451ab2ae8605230b1aba2a25ea5e0c2ac93b5540a321cb199501ccb165431da71f55d2769a82b2588acb062f47d1462fd2509506130c096419490b3b626453725e1372b65e5912924bc4b8a349c30d5157424425d2714692a9a8c9c64f49885251d071a8659c508a8a628b96531a2629288b8fa09f5445491d4f414e989172ba4f53511d53429c29c6d4642443c96716524a47c952965e9761c6256a682a54d1854d53324e29249c9aa8e5542fa99a6217627e2cac397e52c5aa3a03fa7a9a84f5334ac4cc9f24e29a5485887195a4cc4b88f14611e538a694a6189584a8a914a9e89a95a0e6cf8a1a4e8b84596aa889a8d0a8625e8c83f92f4ac9f92713524e8b8a185889eaa2959192660fe464bb05e52b545352542a213cbb2561944c4a894e2620da5d85d8fa3a898a7a38cbd84c49996913423c7d2c4a903b15f0694cc368a928eb393d14a1264793eae8a193f04bd3314e9f8bda7a54c4c55d2a45751909149c57438cc32a228699899a7a9a84988b11227c27a998ae9525881fd335e45a427d332ec2ec991311332625485348b4d48c94e0b11fc97854a6661a5613d13e9a89995d0ea27a989521544c49eafa27a27a548bf0a96441b59f5342e850cbb49d17604cb)
(k 9 23 0x12745c8fa624f415d49499a9247cb084a8b10978b138d170ba9c6c68aeaf24ac8f9654c42a4c313723e4fd3d2d49a89886b27e2c52900fc319362ea8b92b23e5ab322621468bb020bf47410a719492561262a4a30472fc2448f14a1524f9c62245884792f2d495a628b8688914d44dd3d04791a9485fa4a22e2d44291f22c4f40c245cb510a8e94d1271c62f456a624d411a3d8894a4344a926c4c4c354418405890e4f9652661b45f83e98649c978a35745e97511a5485c8de22c92a320f64a424c4f414c9526c7196a16aae8ad17a1c6368a885aa6228c948bd15a3c94d0499a29a8235310891c62c47d2921c6928a8a6a2f4a692247569024e51aa21c41fc65a628b93524a09f8488d611ccb5440f25a98a4d45f87b16e47c8b0892a22c84fcb707f2528b813c3fa5607f03f1a49114254d1754429c5f17e2ba9a91f2540b11311315d4378b524a9f92b01a8b135465a2e16245d9113123a4a4be94d2562c58315d26a4a43551d59c912b24f55127c234c709296a5e8a689996b234638bd24a8c85453125226a2a24d51708d12a2fd3129206d5a48ba52a6865853a9a30d1906d2663e83e93514247c4ac98aca684bc8c509b09a589510cb0fa4dcaa86d26a8b9672b20c51b428c4d464544998d518a4654957461d65266988612b252c30d432ce5e46287910e12a948b4a2e1f450a3a0da5744cccfa2e5a4a48ae9695d45d52918e9e8ba841aba5e898814ea893118a0fe9399617d3f09f89132d6f13d4a48e8a89312922f44c55d25247443abe27c8f96a548262a892518e48823a949322fc378c31161f45a9520e327c3f8718951421c69f8cb2a427c50d250518b138d3127a4a4b50cb1121f4508b51bc2a4bf45c11a2645886f10e30ca917e1f519214bb))
(k 7 20 0x2b624498a4a05182e962142b193b3051915a2dca785ea4a52ce303ea325d49293d29653d4308f08b2b4ad4ecbd892ab62f29e851a3a23a5083e8a12b61d9433042c4b508516c0f29295126ce345c2445193f04ecc14945444ecc147431a24a60a2e2e58b23e182495191195eca59c659802d95a97a6211e5193b0f62dc8f9c63049a94923a4a4a902c415d22cc115297a32494a59c61523d94d2862b48fa660b516292a560a1aa28c8a8a2e5d8db)))))))))
(br 111
(br 139
(br 107
(k 7 14 0x1fc4ea3e24c26e5b8c317a294d962c8a91d1861ac4d861a766284551f2ac0b52ac8934409d17d3f13e5e413e274b709d2f4619b218e55a320d49194eca988329656cc34f45441dcd909d26c9085f8a50b71866c8be27e55a4a04583295e2ad3b17a2d537232658d3)
(br 101
(br 147
(k 7 15 0xa989988a8a9ab6628ab0bd284a30f22b64ccb91330619428a97e18a454b08ab2d2284b14ac51c1894748c618b11765cd4b1291473145d02aaa2a4628e3153f112ad844a5651844848c655d5331230aa1d44484697a5f8cf46414b26662a564a4a491559c908db)
(br 162
(k 9 23 0xa31721465782c29b8bf2bac18c310e4cca98458b08a930a5bd232a64ccb12ce0a398b5759f32691ada27e54d711773164dd612f659c48c5849d30e0ce4dd3f1234ec1f55d19e59ca92a29e97d0339520b948c9c93b61ca68cf52c27a4581f4209625c871161314585a91422ee2eeb094614657916918298651460cea59520c34fc9b8b915ecb84dc8b2c227a62967162c284f4b0972448da0b954cbd14b2466982962944ed672845f8b15856947c13f0b10b148c4989e98645a762f51f2ce5d45f86293619ea594113b4e411a2c4a589b47d371a64b555054cb48a94ecad8a995559d1f2ea2fc5a467a9657d491830224a591625ca313e1cc4684f8cf1629984f8329552c20da0dad688a4e83698a545232e43a847d3b27a2b6998cf12e2b65541a42ba7a5042aa2a8752c523056d232663a9492fcaf09726652c5d4146329522eac295d0595b52330c11a27c67a965ea320af504b495523252c4ccc30c34a4db)
(k 9 19 0x8f88fa4625a4f44ad4b2826296929a15e4cc52c315231262a45852109d21cc28a30974f48b0b9575530a313a13652c8706314a478458d62ac4998609d1232e48b1124682e4aa8a698a4586d0a615d48c2e5370a655434a7a2c24e8ab2c4172295532f51f28227c2c45e89f09d11e6288ab22058942aa961115195750a518a3887d0ab1624487909d15b59c5887315647c8709c9623148a92d2a21860a61a4ad9622f422d6760cb9021a2a1725d91f5242c430d5b18a27425a3158526a524ae9162a25bc2de58aba9186294913a4d45d891a8e4f94d09103bade918524c2aea5449aa6e8a8315232a53d0c336d2b0b1054a4636cb5057a463286d8b52240aa4e8da2aa3a89194b27e2ec2d5335d45e84e98109d1864886189f2e46d8245992c45d46059123cc54653b056c9982f44b47c2f5670e62e4a315b2a23324e4a8a3e5749a88c95227c2a49d0e6588a8a963163324dc5a9554645489f048d5b23e8c937152b78a8ac254d3d11515b4d4db4ed77)))
(br 104
(k 8 22 0x2bc8f92f28e5242c5394942d2a89394f49f86d26aac92b2e415e314af24a55c9ca56524a19852ee1f44955523e52c5240d25595e56415e4da4a2aa2929284bd7d4ac6a97227a494935a4484912244e426a8f9464cca492d2821cc69a7e9d8146aa83292634d1f26a20c47cbf04197e1565886b0e625a4fd211b66a89c941256524c524a8e804795949549224ca97126aad92b0b982146916a5552b2242d56712b1f44acb904da4a4ad5b5a5270282242c38b4ae60aa9c96d26d250b4ab69e92704d922aaa762fc524a89720a18a9aa24d4b11434f405e97255891136a89469d8554bf27a4d5492be9580af28c60cba97eaa9674ac9a9212725051d45450ccf)
(br 98
(br 109
(k 8 17 0xad9865146991d17659c4184b8d34ac3164da6e0a34eca5090ab64acbf0b19364bc10c418570d61f4a2a6e2ec4a4bf0a311e1244087d27614225c9b4cc5144a5432b62766a9370a294a5bc948d510e5184ec77083294428bf0d54dc294932e64d862c8828ca312e23a4188f4dca5162464aa8d31492ae14634d3b0a32a44293623a4ccb99192aa21cbf17d09d2fc5152b2de354c3045525514b98c289b4dc514bf1373544dc428bb4746052964455c1169b88311e1464dc9729425c5295210a3e8d308311e554bb052a3a18cbf09713617c529152de354c369c5d01dc9989350c9b13b4dc4ecad17614352c9d9732c6564af9450909412a29d8d91421265d8834dca50a51763e8a0ab62ae5f823d5717e14b55c97929242ad8af94b2e6c0850a663649d986bd8cf)
(br 105
(k 7 16 0x11912d4dc771061b4a393d051a762eca593702b44746525211d850a60ca48483172529162760be564c312e295292961463285897214c8b17691a3e1231dc0b930c77136a592f27a29441a560b094a5b45d8b908b2964b88347c9597a27c5accf)
(br 97
(br 140
(k 8 19 0x4585f97ead96355c2fd4923e2fa8666cb98a186657c28a23abd8b51aa2f9732c25dcac92716c5654b4fc11f16c26ca191f5cca58be9d92b15b09c91609b51c49af627c5cc9f89d1165045cd831515dd4b129048a3eacab6a18bd8a30ba08f95756d4525e5254d1896052b12b022d5b08110d8305c9023f9360910fe5c8489022bc4ea3e10e6aa764b811f4ecbd89f0964b97220c358bb2964ac28a162a889d03b25612c5d2f62765a92e12e9f9272c6ada662b205c9415648b50c564a597747c204a282c5452ae28aba9164f49086c91f52c55c6b56c55c5c51f2425d8c585d545266204a3ab623ea585c51f2ec56c8f94b2c5631291455d44191f17215b47d4b4ac296b093d0915142e49e97528aa192515b4ac6aa762ae1065f97349d23)
(k 9 24 0x276438a485052b0a2a8209769ca8a562e92912b5ec25cb556cc985aaee16a9f826c26c972528a95f296296ad8a9a7ea185449785ca428a92d12f4fc50c4da9641854428a94aea9593b1575652349429216aa0852c5f14a14a3b8b987725d4311527c56d671671292c4a5a562e228aa1858d2b4a5234943691e25a2e628257c94a8692891906286a289da4e286a593314525250493a569e856c22d232962940431511dd710c42291e22a2954912b2b60a51dd4915c22a4592314a4e9211410948d958450971242248ad89d2562b9529297e27259cac8ad27ea284b9724f46aa7622a4f4bb02c69c93d5144eb0a2929fa9624a026d6334650d8517e4f45ca72a5ae21362862769fa725356108ea921712924754b5f55109da2aad88a95b29a4f55309da2a66c5d94b27a475331150832769c96104585ca9a9ca964f52b15b16a4e4b08a996105ca76c38b085842f2b654d6d4fd4b1aa908a28bf36453414d2b6b19592c225d9127255d430c2a72958a185aae25bd3f4a44ac4bd3b2c25c48e9592a256c17205e40a760529212e4b09474ec4e9ab05cae2a184eb0a01695a72a58d95cc106958b911d69cac9332ee4849489596a968478a90762746a8958ac96f1dc58c3b2fe5dd290508a914b0772a4572da1b432a523549e8b62721391dd4b0a5152ac97615a2a23c8644ac8f22ba494a6a522c62e89ca8aa589482dab6589022b6284a682848561421458ada08525a51cb195729620d9f14561440ae2296191296b6a8a5dcb98ac85ca96b1a721594a44f4b6a96b08615291455dc9e9731764ad5122c52c52c8b15b28cd905f07919495850ca6ae62e62c2b8ab252ca28ad256614328ee354644928b933e12214c3bab24ac8105f2a53b48d1f))
(k 9 23 0x11f0a5045946296928c8a3227c914742da2325e92104b46c94a2c5252ee56c4a54317e1294acac9612ee1894e4b09165446ca3e0d22c4a889f465450bd0545532ee6242c48b47c6c941232a292223e2a24394116ca31591ad2304e97e04a44793716227ca0a46518cf1064cd4517e5292608c88faf61162e29585c539256588854a4b8aee10a4ad5322c4e45b47c4f8ce91f2f435892a5a36456d9b5145dcb191f5aca348c8e95e08faba24aac97f2965dcc8a724844f89d2322323288c977091256464b113e484b91251455dc534479625054304794113e578ae8a549427ca89724853748c6a91d28d3b08c95b23cc78a19064b52713611f1a42053313e2468c88c92550c978bf827a918b90cc2e5391232944b52f47ca08529232b6544a59414dc2bc47d231412fd1911511f48ca992f50c13a3b89f22a4da8a1062829197714a4545fa4e0a0a4a24cac92356c24cb095928e9b949149282a1852aa24e42e425e27d430c61364986a94652c8908f17226ca5851a6ea683b9431aa21d234644645345c84d94a9788f121296614be95554c4849e97d454918d547d3b137048a924cd3b2b2276a892928206b1465253b4644ed1515d2325f92124a8e88c8a997225a2bc9f2922a60d257ab624aa08409364bc2ce4bcaf2528a89192d12d5049794a23e28292851a3248c48d3d4ec16146438912494c0949185149534a513b5048aa3a22a535274acbb))))
(br 95
(br 102
(k 2 1 0x4ad63)
(br 147
(k 6 16 0x5885ad3328a14658d4d2ecbb8c31b65c87715e2a421824d2917f2ea589332ac2745794608b24c234a1091214514af2ec4a4bd48d1926a1b6929690db4fc52915)
(br 142
(k 8 15 0x15a12e92814d2525854b50d1f30c9993717608930d915a44b8a9a2aa882e4bb2442b45a4b94a51f0bb2c492a565044ac1b4bb152959332444493f61485186186614970595d44cc10a589414ad550851451f577048a7e228a18bcaee928d54649084544494d17611e15e358e60d64185788f30c2944798b55d2b1733065ac9b85a5452924d4a093758c5294759caa825c8a8a52a226e8caf217d5cc9b9915545448909b94a554ab8558c4a6e8aace9982c8a508b0935248f52cdb)
(br 162
(k 9 21 0x1b22e4a31470450da14758caf126918448ab8468b12bd23286ad8a8a82095aae604a48da489332ec1f43888927a2e455c578a92c4ab0b94fc4ac9b0ada5251c968588ab93d0594a48b2662ae0be509520be494388ab3652330c3644f450d2925a52456cd928e458618b64cc358a19365ac2924ea5628c970578252b4a5656ca6aa62568a8454434bc2bcb127e559771260af2ee55810a2bc5288a21cab54c1982a4ab14a2b88d0632a65593d1724ac448970ee5794b076294b109e9561b2348d623215ea98ad82b956bb88d28c0588e2559164dcdd95b1060a99562594a49a4603b9725289ca9a15e508528b94cc9285ca320770b918c18cab4ac294c72241c42bcb10b11a42a52514224aa8823458ac68c84689a962488544772ee24a5494a2a22bd5348cbb0588a94ac2ec8927e25c9b04b89e9190fe27467c5887f2e4a88830834952308312e2e8159b20d925d4912b2468a82840fe0cc550ca5ca464642e51524a2d2a484e82d9424b8a495a9c9162942c65c94901acb958c4b48312e524c3a9618b22a4592527e545432662b22469499b2aa286a48b90458516444b85b22aa8ab616217214a2a89725a3f8a30b10ed2b1dc48c1f4458fe274568368712841c4b12a4c347c5244949798b26e498a88a5a92998524ad58c2b6235412321dcb493727a1629492f0a498f07359c8d15b26eca93d4ccc58399411330c52b2bc20c58c931632bc9993615e0ca2bc5648f2943584e88cb4e12e2a86524a5084e9a72d25654d05094a25cad91a2664ad15052ab65698612e2bc97937554db)
(k 8 18 0x153055a6a0b14648515328c11e9c94a4544a45582c51f2c25fd572e64b45e8a34942ed2148c4d88a9b6ada5247c36d355845cc99aaa1b6a489491f1c45552304b18b22d4310a26a3e8294a0ab650c91a4a14a1f45c9561291351b52311f29447d151565680fac5a3e2e49297b2b69e88f9570ea50425c9197550c48d55094a46524bea4a12e998db4642e49294b266364909150ab29656aa609fb221165c89a95a0c4a19724d4c89850b92946a852ac29c81151fcb9156368d55542b4a905594b14a26c1448b4a48aa4a0a148cd90a526a1728a8d52a64949486a8a54b54947ca08928ba84fc771169484a48515a5584e9720ab4cd5515b1b24ad2548c6aa3226a26a3684d9510af164a496108e284a50a1354db58cc3)))))
(br 143
(k 8 19 0x16d2c43592f27a5543f9a65145345356359c871a65f45354b28e60d4525e958b51aa8c85d81acaaa325888727a1770812c5451aa2f4ab48c1025d9234cc2ee2c41ac20cab22c5b8a2aa254c9ca46ac82045e8c8a5611e27a1a4474891ac2e2a696223a5a9760632ec9b25e2aa4f4d31aa8c9214ec4b434c4e8b505510a0ee5a84293a4b8ac87f0144b15754508718e5a89d1714f5230218d65d8d54645286d22a618156a28d32fa4bc6191d0fe1450ba5886905f1231fcc30b10fe558514a6962698369764283f88919429a5d8c303b9869196a2460fe589512aa27e22491b3227656571058a46428b52742ac6997a3551928cb9)
(br 92
(k 8 21 0x12b1332764549e8cd524918679a62741a6949625645189ba7248427a91823c8504ad3b08f2ac851572b446a46354b113b14d4dc9589497a4e89b025c5093b50c85041845a462f92b14925c4f93a0d6998771230ae9624cd2b1fcc3056c6a93d1b4b79513069d8b509393b1854a49b8da545632864ed6713756497921306256b78a2a521374ed4b27a03791ea189b1aa52c55ab60d650c832241aa2149690210e3b8a14cc4ccc309d8851aa478a195e2aa418a1851b069589d8a58589515152b28414628a58a7635490a6e919762464ac204d534c204cf46407f25c9b85e89d8ac93b2ec5e84288117a5589d98652c8f48c2745d90612e06f2ec4ba764d89d8589561626189d97148d2b46525)
(k 9 27 0x1aca494104d54d1dd370570892344b89d15247a8a2b69f95e0731411434ac698ee09b91a4491e5793f1aa9d8b181cc6c85b514af2521fc4389312e31c5589d89723ca514509d1aa1f45285334e08f2941f5291aa3b86b4acc312528a2a4528ab11e66809aa2a3995e276ad8ab0b486c8a4a3a5a42de35a769b84ec2c69d8810ae39a6ead95e33c498ee0a28e633c8ea6e0654dc399465283b99a28a03985187d2253727e25caf03388b151242564af4dc5896f2b6332a094a0af1ad2b26652d3b08e93311c4ac9d8e604694aa59150af5a4af8a293b126276474a31674cd37225491630e295ea1aae2566691e0ee135142c382bd9157ca591e11ed3823af6619b6156918d32b413f474ad0ad21c52c8911e15a5ccc088529223c9292d12e61850c6783e92f2ac9589f2661c491a8a34c1dc3688b0e621c558bd12e27ca10ad23c1b456986529271222bc8303995e0da4ac4b8ad12230c34ccd24e5086d856a869f92319e0ad36c1565792b4ec14129238a4ad8f302364af36d4513f474938912242b48e9068c804994a5bd832c625d3b3160a523c24c25c9b91e3984999a30c2957b56c24c7d13705f14a0bc4b89da664786b11c0bc9b89308aa764cc6b5cc45445452545186adaf215b1cc5cc478c8839b16274bcad28a87d1492952b09b8aa1e4cf056a921374cc225812bc52d5706111a4d43b806caf13a354d7ab64ac4387f296449460d528c5f12e04b93a398ab5cc15e518ab14c515330b19624cca509d24d3b0a50aa6684b854a7622c2f963030916529865083b88506054530ca10970970632b4472c60c42c44d4ad0ad2aca514126e8a8528971753b29215a4ecaf0328d5204a489d8812ac63859242448294930d625c4dd1528e8ea866d8509a62ec9b))))))))
(br 143
(br 104
(k 9 21 0x25a8e89324e53c52d3b2b2057aaa49a6a13549c6ba4209b23a498af0c62e47b09d2420c63d92d1b4274639531aeb480554991aaac8ab56cb909d1aa2ac1694e490ab6d794b4ec26c564b92447b24e474a30a1a5a09356d530af0ab1262bd2717253c4ed1d1ae615550a1ab654d4b06b92d23a4992b2ce24a4b553172b9810c8b0f62ec658ae94b1ae49ac60ab05b0b52acb91362455b29e2b653cc28a7122a584e4a5aaa9d91d28c594c489d1652bc519590524c715649829aa61472bc5b9272a62182acaf28d3b09392613a9da9e2762ac27a4292d15613b215550ab2d4929462f4b90ab2a66bad20792e422c538c198728c4c8a493614c24e1b44ecac88f0ae5a9722743a956b48559ae0f2488c64485c44c8b71625c8cb2ac4889b0cb2b253cbf28c332aa85bcab0ab6445f8378cb28d3958c2acc892d66c172354c5a72146909612a2c38a492123a5449db261470934855554c1563168e89ca7632ca7946306c98474aaa72b19535f42ac4e55925a4f49094f50c13b5f4a313b5849c9592de172a789384ed494749eac617a26c4308e962c182e52123aa9853a86a589094b15d60c9695327a27660cb19272a6ac8485671625c8484af1f42bc49a86b4a7e2ae1dc5c8d734c2c4a394f0c529ea58bf26a4f413d53c449a1135264b917101ecbf53cbd2724b49e89a9322acaf54451c9793914702748b494494ab13224a429555c49f8538a3116354a9a6a5c84d53916a314aa95d1514f41512e463494910ea26a4f44ca9eac8564286c895e58c2f25cb3ea88b1a9660c2884d4b191614e928a18b127e26a49463b0615e5f83eaba5594b4e4674a58578b1a965585cb0615152c692f415e558bf8fa0bf2acb92651d48c2e449d3d2422b2a992f13d15527e9c9462aa2ce51a9e48ccf)
(br 101
(k 9 21 0x5089489e93b1f4c530c25c8709daa65c9371a613d48c08748cb92c2c396724e54c60c94818cc390ea78a9821c632e49da3a0c561452c8728c54d27106a38438de0a78ae49d6105cae209d52d4d2464ed5309d25c1462fc9195522a4e8c521c3141445f93abe843a5261a560b08ad9729593f55430d6926e9a849d2916926e9d8d70a130c2b92624630c4e84e8958a6a962c461a7e918a29354dca78fa35d3d06b8c32841a8b514ac284dc2bcab0ca3e8520fa4f56d025691a7a26c7d24e0b11f4ab12635c0fa9e8d70ca61b2229a35c1aca114e2ec2349352448c2745098626852c9d1642ac4ad2313d30c3284b94a24c710578ea1465a85892235c2d41949d30d1913f0a313f1ec4fcb148c52d4905d4842586f0b11ae498578ae0ca4ac9f9862924e98a548112628a289098a4994913f2e4a7a9635c6985fa562ee296438d7062a964dc358314a526634d210458ca6b8f623452c0ca5289131435a3a044a96439372e53b0a317223a2765c9452b6a58bf46427e8e88e91952c5f814a3390e4dc14a8e93713710e3197e5ca4612b6249d9231ae34c172a293b0890ae938d754c12624e4e8a72842b86617213a2e4871468e899848a3a35d192acbd051ca514717f2f6b29772c65553d2b659d452421eccf)
(br 107
(k 7 18 0xbb89b14b1123da7e5b83da6a494a984749d0e249411c52a524d4c31514dca186294f4844992f0a50be9d84a52129a6982b4d32ac0ad12960c3fa923088aa42494328710750fa22ca14ec4ec524ab106a99860568ab5243898620c3d9535ac4552f04fd1924a284c315a2ac9788352c5385092651cc7)
(br 106
(k 4 9 0x2a52925631c55831ca748c26d351232fc908b9)
(br 103
(k 6 11 0x5c8d325249c6682aa5c84ccb92052f27a2e5191b24a434c7916b28c9ea46b885198a1a61234a46995a19a9a89b1764cd6102b4d312f314aa8a7ab2a992728e50d21)
(br 98
(k 9 19 0x244310b1a560f648a326193b17634c12214b2447b34c5b85797621cbd03684730c5105192b30c710c32c409730d191764085185793b09720453cb10911629589da5e8c92714a0a31ecbb2a43225342925ba52489810c21c4244244773021c44a4306a48910a31c48a9169598625c959432c2454c302e96e12b30c8b106978872764085c9192c4564a59194cc498204c327658411921c21ca5ac2618bf0c32449712b294244a31621029f95214a11608b5349dac229aa8a56454bb0c334c13b58427635aa8a56454872b22729997613c4bc25e2eea89671029d843933584bb644244790930a51ecd317e5ea3a09d47422c15210e5ca568c85289d26e6c9530b94a4a312f204142296a292f1dc36ab29f93a5c49d95d0652b6245192a41168c9060b10791dc238531064bca92042964e852d194a45888109d2da9793d4ac4748f1390a3464b90bf2964cca394d25e4749e91554cc3017c871468c92612b03b0964fc57a325192917e5640962ca4752b2a64a4a314aa580ca8e88c9292e42e4b711d184574a114a518529264582564fcb9095972475390b29221c52928c29c9317e3d97a1862962b25192f2f4d312f14e20c4796112f15928a2329b94b5749497a23a51825643a325484597e4f4a997691828423c5730c29c9305f1ec9b8574968b92da4dd612f41864b92b1dd21)
(br 144
(k 0 0 0x0)
(br 95
(k 9 21 0x153244b58b99532d615a589568e88ea6a0a3ad2a4a8ea891911924422c48b0a10a588b59514fc8a8b714b1612a2a495522aa9a3a2920a3465475149a8b299a55a56129149147464529151292a4ab1154d52b2ec4645244b9150872b4a682a6558a529aa4929232958638b92ec494b147499a5e24c2962ca8c92e256a18a1a7e12e1b21161b4b14ac54a3a2521d49a8f624a5285ca2a4ccc30af16147422c9f94b2b2514ad97b1762c69a9292e24552512515e584a10c309118615631ca299b2f622c9488321cad8cd494d90488509864dcd90872b55512b0b199a63a7a1762c69a8a109d16e24a554a297b26a584ab0c22844fcc8955454bd1454acb892913930cb912b17204b1225187b2f443893014ea39574ac8b2e256427e5c92b29a172b282148914e2745682a8851c51d2e2284bd1525582c4ab31c05b97a1ec9f9722a46394621c1ecaf126a7855d1d0872e43b8146ae9722848a98e5d822c54a8a0e256c2a4772142a4831721461556508b454c346523)
(k 9 19 0x8b16254432261a5228e5b8518b117a3353b0bd18611d214b11674ed650a8a3a978b095117a29aa592f55416530c30cbb22c5196f56d2b16a4541432ac33856ab24598f1512e224450af634c1ad535456b4c499b31e4ed9119905394750ca360c1b52f14d5c415450ca32a2ca84b84283e9716449796260c2148714728c30d9b5944bc4388e8438b728eb294634cbd15d17a2ba58a2a95814e5e88e8bd2e2c194652c698c327a9f85186b07f1761042e85d90e116698a18bd2de51a561622b25ea7e3b85389784584a46525e5383fa2a518892f410e519621515755904390a6183f8bd34c5d9022d523095a3a07b276a690e25e4eca1ab608e9024384282894b2724fd710a1aa26049caba2ca0b11424e95d25eb784596f214288da2da274b88ad5645bcac93f2f4a348c146246588b192914b554274b55c48aa562aa31658a7e14610e5889e8864a44553f57414625d4d0314fc4ea3a23a0f6ad93f22aa498627612e27e4749d1766191526cc7)))))))))
(br 145
(k 9 27 0x3341864eca090223c49c6a54f272504a19452765489da5622c5e88e92b116514938d329c34c2f88716250cadafe18638861ada6288917e0ab24e3345794e24e9085597e12d2a4c32724553d0d30488bd29c2bd2118662853a5615ea188909593f24249cc52843889984ea7e50c1f52b10e2ec28abf9330714fc9583b80ed5f5144cca0a9e29eb88a7aba2acacab66182a98e32229cbd15e4849397e1864796d4641a6539192b411d1225f96d2b653ca188f14218a244a715a5645da3249c6190614512918ea597e296509732f662c9d8958958152bf97e949864ec5289594e6282ae62986ad82fd1d19a2bc314c3252a7830c4397e558d317605fa968e9592b628a538a120c479434941f4af25a4545d8691421ac4a47718620c9f18a34c519392321212325749a97630c8117e4fc458c717a494b915b25e05645892b51c9095b5bc13a95b0e1dcbb8b712129caf0a395e0518bf60d512e252caca4a50c0cf55d5917ea0ac208f4847d1333554f12b05b925594495571aa25e52d890eea796305852b2bc215252869a89a9430af48559067cc18cca5e4cc9f94b544a1a9e2569097a143316a8a2a24a50c95a5a24a50c0634954327e27c5b88b2bcb69631322f495a725c89a9473062864d5252be0a997a57d2553c60d7b0929335442ae92a725055d27e0932ac96a422a24c835429c4954716e31cbf0a395658aa217f172a385794e2c229d2d0bd5b417aa396e31d2113f28ea08b699d0af555574ad1d024aa1ab21725f9611564ac5b95e9e82b653caf1225b44193f17222c9ea425052734418a90890a7a2829585c9422428c92f1272fc4851d11628c56841a4a34d3714b08730c274bf1a2306a38b124208ea8eb09532529592727a4dccb)
(br 147
(k 9 25 0x27630d3527c13b4a4c52a46382c53527a314908bb4acd524a35c978cb0c7242175524ad96915d292aaa6a4b42ec1f45a45544795e2e5691cc3185c9064cd2101552118a4e55b28c314b3a5a4741025192150428c558428c65f8d52252b09095b2ca449731535049992f2b252c8e84ca6a1690bf5052b2e652cb3a92a7813354c638b92fc23aa48a228e2920b951d7359422c2dcbf1562e463aea2c6c88b11754ccb38a4a76aa8a4a6a2926aa565051518b0a118a5753915315e4b5491551652a62aa5fa9265454d7114f505150454b917a2448e92132a5c55519b4e4126a9a825dd9915f1491368a98e10262c2c89b30e52c564b158454cb685588f0d217e5755314f5646391233e0bd2240fc20ca711c47ae65c8224af2921125c902b4a4a2ce31c5248a94118e958928a4a2a564969721216244ad65282b0a7a09d9692c25c5551065948e8d1a9264c2fd410af9464b431cb09b35057518b1494b44e569282c185196136660d6708317e28c96a7a1652da5a58305151d214ac204932a69f82a6418b60a9ab64d84fa5e5784da4223c2e4bd2ce32ccf1ae688db)
(br 149
(k 9 26 0x25c2665ba3a26ca78cd3645891517636d192a60619b6494464551a6669420f625c2fd1909b294449432424fc51492a3a4ed4111e51c4744755f1420b71365f8a68c328ca784da764dd193142fca708a97511558c6999a252528c523a4fca395a19a2b4b69b627c9d8871222bca794523a22c618c51dc04358cdb32e2b49098318a4749b28e2ec4a46b10617e36ca74bc9a84f5490a329e29e1494ec9ea8e20c4713d16e1b83eac616e2b83494e578a498e14e28eb08584af53c2bd1d13b3464cd6f1752dc61c28d1d31c16e31c53a7658c16a908bf0bd5541bcb38b118e51a3a4f4ab4fc29e2be121475550aaa3aa493d51c9c89094f55cb18af94e578c702d9560de2924854351c5b953149146638cd85a49b2ac638e627a28c9113d18718eb49532ceb98a8a3a0ab14e579632a631d5f4ed150548570812dcaba9e58c558c70ab06f16e519732a634d3b56cd109f8a724a53cb72bec38ab2bcb896112f4e4a48156a89492728a97aaa89794927a5849cac60b226cb38b15cc968908a4a2a4e4c497127eb4850cb111528cb393d1694841564d86b2253b06902d94610c1996305b50c4fc1ad151bc0cd734ecc708f2ce151554a313b54c4188aaf2ad9a25345a44ed394d469858a52294618c52e42528a8cd24209f3145c80f42993e2ad2116117658a3a18e5f84d44da7617614e2ecc5162524524ab4745f8588a497e4288e986284154cd36c2ac4b4554af13b176a4a3a17eb18db344d50bea3a2de29d3b12229e54c9493f276252539672bc5c94d14a25c3b88726e30ccb)
(br 101
(k 5 14 0x1564a45296726a4b45c9151194749e9491ae4dc9093b)
(br 104
(k 8 21 0x282ada4a2829a83aa7a1b49f8d5066d3f484cf0908a333d2f2bc34c7d050547112ad93f19e4894b53c9992d133097890a86139495532c62faa49124f4a39355a496857ca7a4a4d43689285115625e5e8991ec2ca44a86ad82f52125a58ccf026cad4853f2e42bc9f824c9952c2e49fa5a57c449412724cc5e9254740a496f51c5cd7d2be5a4a88929214e48e9350bf4bc9f8a38479534854308b1434953d2bc6aa9e24a5542fc6a91d4e49a8a7a924f4b94540b929c61ca31560ee4d82d96e31c698ad8c58558a72aa2e6b3abe2be58c484a7296a49332e426c9114709d29caf22413a2ac9b12123c5042aca711e06a2bd4324463853d215b42ceb29952fa169595212e5154949f8a59250b158453d490b15ccb38a32824844d94322a8ea760854b4928126292a393b494978d356c8a8f6224d7)
(br 109
(k 9 28 0x2ae69a8657d2917e4f408f29c5fa6a8a93f23215a232538a12b24a490a6e29a13b4d5150ee20c5f93f14aa292d02b51510e57cab9674ec4ed4f0ee30c418bf4942fc53d194cc286538a785d8a51451525398a07d29d4303e94e35a7629e59c2ce53a7618aa1853a329f83141f4a9162538be07d29d37354409452824849694d10e1454fca72e60a74ed4325218a9b83895621424cb111a4d850d3b2424dcb291524a26cb389b93a234528472aa448a193b1621769488713b2c6276a596f2ae29aa788725259ca71dc2249b89b1564a4a99062ce2ce2ad3b0ab50c32aa1a6a5685d9211631265394923c26ea59631912ca9a94f09b494969291865f84d8ab17e17e5354f2a699a3a13629e2b452c5a53b29c55a3a2769b8a117e0a5474c34bc4dc2ea4b88929e0ee67807b1dd3707b26d631a650a5245419e3e89d96303b99e4549b0cf17c1f4471469b8ad856d63154a116359c33a5e0a522a4cd371422524d91e668af)
(k 9 30 0xbb85389f09f4a4912da5b9454fc6f54d35c5f8cd13b53ca084e818a5f8d74fc4b94706b98a9d94f4a4639862b61ae6294d27e31d4309b19a11529e35ca18834a426d5b102618bd4cc14e2fc2443d85b91225ca33141460c5a7e9d96e408610e26b84f8468be1ec408a915a50c639868e8cf4649692126a2960b72c656d3f2b253c5844b829cbd1ec27ca114a9d85eaa66b8ad0d72fc1222849d052c7b14a9f89b12e1ae2953b0bf4544f94f4a46392113f4d4569860c513e6c8ad14e2fc8c85444d9b229c97162484a0935112455430ad91530c5e86ba764849aa6651c29625c628b12fc30d330c529c528c194b10253c9c87135c35c244c550ca3853caa95f30a22456969644a09194ed1d19e9293d0a794b2b626c5653b13b464a38bb8892760aea696e6b86053b1652524d8a524a50458a2a1429a84d99a9b815f2d69f8cd13630c9e87b22a56ca39372fd1919e558bb1722421729a8cd23a0c72ec455354eca988c91d1721023144195b2a61ac3a9151265049aa4235c1c4c717e619aa26a6980b4aa257d1d4a4698b12e2504314c32b62529d8ab2422e45da4a4652f)))))))))
(br 102
(k 0 0 0x0)
(br 113
(br 108
(br 107
(k 7 30 0x13a2ba5b88107d1392742c5610ea3145f81f56118e2fc4590225c598a717a2945185b84124409a2cc290792dc2c8c514690a4a0730c616c3588757c9d95322e584638b09265886b49f1265988b0b326c851221ec538a30429595844acb111628da11021d4628e22f2584528c555416292a9223a18a2dd171374849594f23e5544291213e0711223e86993a1b457cbd125524852542dc8e84e8b745ca785b91747ca1)
(br 142
(k 9 23 0x13105bada52495862ca185ea625356f15929a998c53069284c4b751d2f2ce18e664b154c609392dd2513e53c24a55b0e60c2442dcc75ac535670b551d1f0b728e4b850c8d98e28e17a4cc2945e931494c709f4d42da6391a978c50aea5e0852442b53129a3052515d51cb702623c9360fa9096e4eca78a52d418a5588fa8e4baaa14d24a136558c11422622b4c712217a52a5e15a1fd4f29c16325ea583c92509992508d89e5e94d4bd551624d96e4ec52a7e1562aaa982dc9aa4a2ba90a865e4a893518232c5189296eaa945045ada29d1512524424a4394527462a5e15a19c8d871146122534b74fcbf24e11f2724d4b58b516e29c9995b2aa5693b17a16e23e12f32e4fc7d0b15e48fa4e2dcad12f08717a9385ba3e428810c10608b72b236c7d12e9387f13e47cb507125e26c5f8c72da0e29392229e27636c156978b126c9a8b329c4f89d8aa47c3f94a9285245252f29a8f8a728447c3c8bf3140c52fc7d05ea5e5b82fd2516e535270a517e48a56b48929a613f03e8a516a58a4e624b68388bf1624885e8fe92951112314a193145c15a16a6296e45c16e26a518c124e4ad1f11716e3052f236a4847c97ada32cad88a91f0912dc4ba9215947c9994f2ea4fca38c155543026a5451f21cad17a23eaa84098a4ac524912fc47c22ea195a6385b813a3e8851062cc4396e13e6389717e2862fc50d1716e26c2744f88b27e45c5f8fa5696215909b17a5b88b1f4a489722e16e5f84b8e26082fcc12040bd09d1143085d0ca5b8a3224528851620822247d0b70bb28c4f8871c415d1c4bd17e524428a5304914955f)
(k 9 28 0x7d24e06292f2dc2dc4dd2128627e4bd1b4c4484770fe24250c9713e5a93b4d4639360cb5148d92f0cb27c8f8c72945e8871220978484275834bc3c887162112a585d8dea99951465051f2ea26e8d96e53c2c53f0ca96e4f8db4c425e2b5311b6539362aa2ec56a7645c15946c9087f12154c4b95f26c9791f03063e88f95a51429c18d1f26a2b5772c4279363142e89ba4228c5045197a09f92147c9b17a56c5d9590fea992f2dc6d9170a71592be47cb724214e5584295210a518b7858a2e22eaf890a3e0b79568b9334bc6d95a1822b49507f0f24bcaf8989972f49d21d27046d3b15a54c9798e1315040c71fcad1044285696232c1bcc1056a4e24eaf8aa12a548568a30c262a2e25e45c558c147ca515f2760a72f4790ab254d094915f1064e8db1765f85384c4a294624c5593b25e16e8b88705753128a5b91223e4f85b91723649ca095f09a09d47c892fcbd0ca2549149415a294295170a518e14a608a713608722e6394d2b53708ba6e07945cad25c9fa7614a3146388b97aa28b717e47d1513b13b04a8b526c6289114a3e89d06da822a43f95a2dd25043a7654c4bc0fa97a9a5b9512ce2b44dd2113b314a48db49cd5)))
(br 105
(k 9 21 0x23426293848caaa6e4a8559a21230b90b92851b2549ea2a1a2a396e1a20f216e928d11465a91d1424f48f11b15f49ca993b15624e9193d25c304a50929152965a8d11424f48e93e3141fc4742349e8a514322a8e946534535394ec1c4b6aae07f4746288a89e83f942608bf94623409f2c649d432365198a9d8b48a30a130573057cb928d5725c09e8beaf8a50e257c2f8b11362853d054a8a152908fa4f98a534cb13d0a512657c4ed1d1550fe514a145450c30ac20934f47d146234ab8cb29c0aa92a60a2a32c98a5a08a98255c4f8b12a23443eaaa5845c9310d121455cc52d414d0a685ca86c09912e254460aaa345152ae5cc950d14c41fd3d2dd1708da6208724eae94d03e9621625288729a49851a5a4843ba4a4f45081468d94a23627649a4a8e898860a7a8b846c8709f28c28517454c713b14105383cafe55d3b23559157644c189c850a9e62825ca12c4234142538c50e22d42d438a724b45b946083136518a73041f53d45ccf0b712553c48c8f0b92362a655977099aca98892a8e25a4c51709a899a96a994722e6284b48d0ba5548d8498fa2155921c2b29b933071314369512ce18a1f5351e445c117305554b4b081fd2324e23c93026b42595250b692662885254026a9e969572a2594c8961254ae8478930a395324caba9e928a892d4c41264797f315213544c49e89192b2540ba428a393d4b412242857c9c90a17f2c45b8a718e2e5470fe10aa7a5a11e8ea4692896a2e0fe254a30a3314d7)
(br 99
(br 141
(br 138
(br 97
(k 7 19 0x24e17147d595242e4284ce8c14657f2b60c2c294f1494dc2148c8429720b947ca4ab2bc88c8a7a92ba84791f4942e492a2e11f20442ab230491a4e2fe8b89386a296a79691272829288fa6e03e5a55509d2b25c95a28a6d90e2949f8b5)
(br 92
(k 8 18 0xc2a890a47ca08bf0a12aac09512144ecd1282624524688e29686515525a51842a4a57c8b90a544a08429190f628253d1f4bc53c97a960fe4bca7aea494429252823453b22e2a223e3d8d14bc1ec670a78de45cac9252dc6b14336c5f86753b11929c9791717b4652753445c6890a2ba4cca49792b6276a1aea614505250509191a2e498930a52492a8a17f544488a49424b4c2ab25193a03790e14297991214928bf2a2504208910a890a388b723428406a50850a924e89d9495451d059c3daaa52ca0a6e13e294bf052a8616eaa92f28c09128c712aa534538a0aa22845b885464296a08939168f8245590bf17b28c611592dc47d4b494bd0a1a4e1fc4f94f0db2929f92f0a724e2a229a97a9e276a08235552ce2ce9d97a4753714149427d1f08b92d5449d91f10a494a093a26e6895a04ec9313e35a9649c8b87b15115547c505191b610436cad4bcb5)
(k 9 22 0x5246094f25e544550da27617e8ba4e47c9295a51408f21c22c568b713b1bc246a1a2e0de53a4e29e3585684991749cbf52428c5b8690a6a76378304834bc4bca704d2fd191a21262dc568a30b69293a0ad038a2e53c8f8a5a4aa489baaa4644890e42821ca79554dc28c2245c423ca32a2224712442a86914208f494978a12ba8c84595a24a17f0ad23d251bca792311633c504518cf1a414643a2ea488ba3a29d272f429a9396a23e33c5654115f274a58b3524305250bd4fc610614dc5686794e3440c24393745c21c8c8cf16e146459230a345c24447c21c8f5652504511606121d41246a59671a2938418b38d223222c912b614eaa8ad1174dc2b4d10448464a7274428a122e2b53b5645fd1f4bc2be9388b93b117306679462b235967043a4e33d4b25e345450a092f1a249d3b2d414118419e9d8b72ee48d5915a59c50cafa2e438a8a5ea782969b90e22e5192f4749b0bf0c110a5085fa4a2468c8aaace52c21c2e2928bf146093494891428ba4e13e2821414dcad13745c6f0c22d40b28c94e05751750ca7a9247c9985046f4645a8a722452437850caa97e8b933141464539420c11714b441071174712fe6dcc395729e51462d1723255456848d5d23231696982ac85f89f85997e574710bf53caaaea22e25aaca8227224e26c5aa8225a8ca9692a760bd29c9d84d1391370c114626cad4ec54aaa56c8fa5e2922928b80d65687b1225f94b14614644a6e4bd1d09b93f4ec8b845d3b4bcd1294474db)))
(br 142
(k 8 19 0x2840a733c9b8351390ca9b939604b48b945c9a8452849293a24256898822428c9345c568a1182a494a2d233ca58568d22e46d96a028aaaa6e49cd19911064c5830ca2aa48a2e2b40f219448858446b0624493962322b4849d83122518c18c9a6e97a2e060a2e4e4aeb062449289e1ed492142d45845fd371555e4908baaa217ea796750c4bc9b24e24ab493509794e5d55f24652d3b12530224a9c95505555116a16e90a6214a5f99b056d5f4c5871a12a22749c92150c182a3a4a5a44cc214a4a8a5a455521042912c08ce94913a9c82d5316353716949d1724652cbd0529820a757c9d26e13a5e9392422445aaca0a4af2162aa853d510a52fc2b42943489d0f22f42449b21426ca30b12d45442fd5516a3fabe9884dd591314845c9492dd17057d7945cad8afa929792726a50d2d)
(br 146
(br 143
(k 6 14 0x13113630c5c8a307a2f5590fe2b24384885194a2d4548bd52c13620d2717a2b43e94f17252c61ad23045f921)
(br 94
(k 7 15 0x93810e8ba4e60867ae22bea084e97222e9089f14e2353b2ba4849d08949c5fa320a317e4e94a23226817e44a822766085ba428b82e4529275645649089d28c5f94b1842945052729648433c9b1d5471190b7485650baa2e48445c9d296595310b913b48533)
(k 9 24 0xada2e50c4793b0d10bfa3252c2346648f06a4d8a59869d96351c1864851753c2b62b5174c4678182528551220f620c3e8c32d45696222e2b47903d94a5f8db49c21c688689472946d82745c43f8c12b49083196a4d83c8ab9620c14b51931a2325f88ca9652a76054a2e0f69394a33c15d16a2089d5e4418cf2be13f294af8bf09b33c49c4dafea3a76a286d89d81e52717e2949c8909525682952d2d5170db33c9fa62028e56d5945c5fd274b55f09da8e56c37a9e4fcc312d09394a2b4a7a8e1366793f59414a5a8a30588a51468b8f2146b48bf0a0a4ea593918204e94145d792ca51d3b5242323449d24253c5693f2e45b052a7611e464438db49c9b8ac8594872468c9751b658ca511930d570de0874646da4e1b61190fe304a532236d571ec328528db162644379394dc3449157c514488d115a30c9893e28a9f85ca9e53428a52852a6220c2943ea4e28c5c84b4608d1152528438fa2e43445c8831464e8588c104d294c355c55c58975272328518ac95acc86888924449c4894504a134308a90b13042b49b9795749c8234ab8ad1a252aead685c8a285c5455646894a15a608514a7aae244b10fecf858969272c88a1a428b83a86b068889294a68651190fa0c62e22bac8a329389f2624888d2c41ac28a49c13432893aae61a32234b152c14a2c4c31e46d96a4284642ea4e88d2ba2a413aba8bf5ed171174b423cbf94917e1d54b29e28e6d94a27645d3705251904e92d464a3aea1f4d699f0ea3425d4a08a313625acfa2e276a594a20c6da4e05296213693a2e30c3a8468c34845641829698d45d3b0c35345c8a68c692d1529da32023cab89151c90a766bd1926e4fc3a94f52c678db2d493)))
(k 9 23 0xd097a548284a30f20a15145145d1d49d12f3044ec938970c11e5650608c21e5551370d115119e47c9bab249cb2842ace5147913b11e0ea5242a99e51852c2828b93714e1ed312ce304792d42765a9552ea53c525454bc2768c851d1925e47cb50ea28456a4208ca4e5888ca5e10a5686082f84b0852b4465272c46d87918c1644784791f1f4988890fc4c416228cadabe49cbf851a925686097e4bc4bd4545c24e4bd1723e50c548ea2ba0e2989411422625689794e232a497a0568f25d4215271312c497a2e47ca189ba76a794a9684e8ad0bd14f1d42a47d0af8bd53d4528293955133214594449852aa4cc9194129e514a51332824b44193729e9d82144d95f17a2925049b93907d2f4a50a3136c282345494aaaa622aaa2a2e4389d8b512151c968485194dc4851f0b529297846413a4c5192c4978792d43a8872941a24d93126e295274d404d11a29c338cf2c43587929624d3128647c1ec24e588fa2769089da5e0fa498cf4644bcd10891a23496a1c52d14215503a88945c4283d88f1f4574714c449c4ed331334c4aea329682145a898a8a8b9191312942693b524bd2442be53c8ca5a5244c41942944e8932763e8478410a91120fa1bd271352d04993b1f53f464b11b6155047a4e24e8f97f18ca7a5a0b44b47527621ca69210ca847a4e2bed28d130a554790ba2625889890e8b95a6188c8908812145685d89724e08c91726c6b02ea32908db09e21c588a103127485042a32518b58631c41b65a91922e674518712940da14f544c087b2149089f17e22e34a622d4a392f15514a15d57c9787f214b28aaa9660493a6e10aa1831a3e23e2d89397a4d4ad1351171172b45654f214b74b4b9))))
(br 138
(br 139
(br 86
(k 9 18 0x57c2425ca862f45085c861ab228c50af619714243a4e4585348709190e9394f03488730c16c190c310430c8b4f4554b926ead89192716d12750cbfb1656ca492d56423ea19729e85e8a7a3e9089689e8b921c5e9210c347d2514f15947d390a4a4e182929460691725352d12d5645e91f26e9793608b26ca89711862142142a937284688214979360ea28c979166094a143564b68a7aa2b585a4a115120499827abfa3e4dcc109389b50d4916933a5249bab62a656c9ca5a1121552147450c46847a4e060860a86378d11cca515511d23c534672ae2ae5f9273049f8a18da154a50d231893a4207619c830478a549c8e8a713a518439331521cc1b8d11ac27c5510a3045249d266438a704e94e25e438c117413a43946043ae24bc371461466085210a6884e92f1a23584943709d5b52109f24218c4e8c12d49b06b14e5044e92116a2866892523e5c89184794313319c968a7a469e8a6a3e4dc34416c8749427e2d86b55c9c823c730b64cd2130d3b14d0e252457c7f13d4e4d7)
(k 9 21 0x508a51ae49c2e22b620ca6a4e50ca114d1842845294e504409514f414a5088d10a35c7114322429cd1042844838809a549271c52d11647ae21666894129407125e478d129423c870ce4842149d26c0d62954128a1369097a14a344c306b2e5250428debd97220c2e52511e2242f8810d2939391361361548727449c49d512422a4438a193726c26c4ec5ca86508a08a0a4e92843a720a1a9a50939474bd04b4712e448838a7a10a3224894513a2e43089ba82928a2a722766894a25e6b94609e9761272144093627a3589391209a92896a3a24a1ac25e4d942266909724e82425c87e3129385c88f9554bc8e94d24aae84d8a310e29a8e8aa09b0aa508b61422825ac5ad2115f53c57d592e45d8d65e96e0870a52355526e0650a149c9d1861d42fca510aa4823a4584891d25e514514a524e4d855d2715b4bd3b13b12356d432853d05548714a0fe19c23a3386927a5cc8707f5741847326ca10399364597a02f455ca54ec459421334ec45ab22aea2a7a0a149c2f48b2d624e9d8bf10aa48e20bf29409a528ca087052a5e468910aa388468ca4841945293a4d828a438a313b14326d270870fc712425e8c3494c112f0a512d344908504d12429386712f2dc4fcb918692832982524b5))
(br 145
(k 8 23 0x8e94a0c2438b50ea24e5e8d723e08528468a8a17e186438a78911364f53f0bf5142cd370d14bc5ca4a11f2924e49f893a82309251a223a224928afa7210eb898611f27a50d491414645e88d24a1c4688ba25e5a96e24e47c5bc48421d275743993f29e1b62aa43a5e17a102504871434846d97224e5449790e18c4284917a54499a3a5282ead614949c6d91f55c8b06d8bd11e5252709d474a709b1b65a85a96e34405ca9611e9394121d4327e4dc2792111f5c4b58db30c22c5a8ac9862fc474a54e41864dc8fa8652c5f93313729c9fa7625e53c4fd3b17a5c468a4a1864bcd72b417446409e97a7a9382ea3a4ec19426ca115a90855ca187b4ec29d270a72b44ed1d1165f8db08b1435b41168ea5e0bf0e224c1c52f294488ad49429857499a3a4ec295251b69b823cad06112f27a4594213a14a458bd09d4cc47a329390e13f4f4272b69491274f4ad0aa95a9291916a286528db30cc1)
(k 9 25 0x378518750a52e52f16a14a2d42d44bca54b525028c9b13a1d52f17256852a7e04e95a2cc508934f428c8505a9222b4494a523c16651a9214625e9eaae4dd2709294650c9e9571ac1acc313735c9c8b6849c8709f9869e8bf0c34849789f8bf13f2f44385d8b517e27a244a50bf21c5c42892130c2c93a9d82745a93f4ec618a521425e21c9da865ca4a08c9715042752f4ec9f96d1415645c427e9d94a19c4d88709d2e496a4a0bf1722952713657cb593925e27c8b0a635c14299939474a3022cb923a4e44853b27c0b94853b4942e553026c2a87126e4385c8f64582e49b2d426d3b1ae9782a54106b5c4c095106915221450da113b1024e5810a4ab2a089caa2494870a8826a86214a7925204b88a69424e53d1390a6a96224a495754421d430872042b24d94330654cab96b272c092514453cc29372aa4d45349dada2aa4956b2a23160d22e5a1266a1939484c319e5684845f93d4942c86923a24414a308e246414a2e8b6841aa60a963c1fc3f28614d26ca4b4e4e53d2b44851924a0754f45343d9362f8a5a4a2921fd4313b4dc4743907511c2a88326a0825495a136508c7a422768c8d6618a585687e15a3a8458a52424289096a2b84e84e87511a508bd06b2d42f52524c2d45b40ca9294a3d8ad23a1a4488574bc28c9294f27a67809b184a115a05a928912742748b23a55426c3294b065d25564a58a591e0ba9e95a1421751930c5548d0aa9422928e92506149cbd046a4a1c42e9391260e2978a11161254ec8c9332be938ad12714ca521cc147c0912f44bcb913306d50454c52c50c9b0b94949d49c6115a05b52c5d8ad14c13a2e96a27a2d460a3a11d4f452c112284284b927441ab21b45653d09d4746b08227a4dc1042e21a5591ad4b06910a4d95a11e26c548a98a98a995f1ac3691d05f24a2da964841d93a0972747b0488ca5d90e61a3e514b7)))
(br 156
(k 8 21 0x42842aca1d4d129e504a694526a13a988a32da2a4608a52b430c57d5b28a4dcb10b1ab20ad18d2d16e28c49a7a1f5250d124a175494608912c4b396a1368e85690e16a918bd17e4852712727a97893a660b08d711292a7613650cc316d4c450856a7a2da4f51d028c2b44594a2ed2d4c4a194d05ea922ecab95f24615a294978a310a96a7a2868e8a196a27a48c5a91d51423caf9692e61621663c8bb17f4ed5915f2765cc4b4be97b564a0a8e36a15a4ecb16442a44285ccb31734c4a512608f66cbd28c22c9d97e17a316b4a4250c14a4794317a9ea4a9388e8568bd09b2d4274a491d1211625a95717a9284e89197a504aba8a1492244c4a1a4a284bb49c26d6b2dd17)
(br 147
(br 139
(k 9 18 0xa2817a42a9a4642da5ea8a4bd2d12f2945143c9735841d54324205f8b70653054525e15730466d2f2c25297a534484ad0a0aea48caf85ea622947517f0ac95a5d4a294f4bc5b81a52b4a54bccaab648d2d4f429409b1728c9494b42ea5e1623c961286484b51610a506f27427aa48b08bf4ecc109e9825e8514c15345d4b7464085464ad93b106d28ad05b59b464304a12fa2b5754bc29451452a5e2e4568a296e27aa6ad208f1628c9692d45144bcb514a96a3a1762d24589d1161e4438a30b53043053d05a85662c9d15b4857317e4991d15a484428b12d49e98d17e28c4f420c9d5d45851d0c12c65d40564285f9825294d0650b562c9d08f20c1622d84790a336bfa3a0b35d48e88328d691c311e27a8e84b94a568548ba94a16f16cb5106a0a7614522d5f0c10c12145145145194a14a2fcc15a42755f2822b4564ba85d28218d5bc29442b3697858abe5aa9210e21448889262ab84d14e4ec6185282691e2b45b16d2ae438bb12258867c23cb52943c8c310e26c4192604e8851663c84d05b2c416c8b0834ecad13b17f56cbc8a308926c3c94a08f1f423cb10792ecb556415b336478bb6bc6343eb3a11ec58609591a256814a4797f10a5059b1a13363e847abe14eceade15b57cb98b986f5bc9d96608f2b467ca55e52f05b0478b6524988a32945d88b2fc4ec5884d9822e4a0826c8f14e2e4568548fa0a923c215a114622cb108f34423cc128219f0ad792953d4b45eca386f17618228e90b362fc242b79790b9adeac8d496f336978bf54c25eb98bb2be24257c97b362fd631731731061bcc117e24450c6259d3169089097625a98ab60e20a44289d28a2c2ae8ad1730830deb49822425f94709093a50460a320415e44186092227ac58bf4b53b2f525)
(k 8 23 0x4bd2d17a15d4bc99a3248448c529211829a94d0a316e2345a88514a14d4b44293b2c2295190574c12a28c8ab953146534a0a5a5e89a95a8f849856a3e2dc428770932c4a51861f49d23c4bcbaad258c3d8ad10a36cb50d16649f80c65989d55c5893a4bc0e65896a1f48f04e9a24c4528852b42c4b88e213a244a317e36c43847847c2a986568730fa2944887510e3c87b0b513a5ba5a2f4548c128a4848ca4a14d14b026ca5a3e4e99550cb0933595192ea4d4a28792422f423c294bd4bc165465830a521c9d9952660fe5e94f02d5191f44d88717e2849e8a194a4d51f0a14bcc111f2b4464999464951d))
(k 9 20 0x27411f2b456c5ba62968c108f4651727a50c286568b748ca288d1170ea5d41729896d0ad4ec8c8c14f42dd6505c89b29a8b92f51426cd72f42b535099a3e4bc0b723e8b93611730420d4d2d661849a5e50c45d234b425e8b9725a82762dca7a5a4f48f823c7511a208830912145685713e4d84e96e5a8b681ba7643826c5495a464448448ad23242862c7d4f422462cad0a920c9d30c50c5b86acc321405b104419362cca193718218648a76a2856862d570572d49b92d276429192e42142e49ea322ec11e27ea1936a29432e45d8b513a28c609220a326c2448f176b68478429723f813e9e8bb1124d91a106548478c128aa78244412dc2dc16e449362a4a1a625ea2e16f17a8c84ec1465c8b162d3547cad9ae4cd2501125e856cb74b54d2d28b94b1ae0b715aa1a7e16a2b5370aa8aa8b927aa197a16e969652764d5331373045344dc4dd432f49993b2cab082aa0ad5545caa2604bd29e4ecb48c08ad2a64ec5545aa869b8aaa5a8b9354bd1d)))))
(br 96
(br 141
(br 97
(k 8 18 0x4542542dc96a4a29220c244a484654d4aca196e5f5590274852dc60ca1a5a9292a2923c8db4545dc9695a2b29a82be52d494551d49c29409711e9696a26e528ad13b50c9505252b4743a9792aa4dc5294216a1d45284e94d09d16e8e81c43e94a969620922a43f8258b656a4a13a04b15f49d4927612d49cbea4a4a84a94224657c968952b51545c5341275340fc5a89d4ad591668a84a90e16692a3e1422546d92112514214e2b2378b705f2ecc192a29e90a5a25a3684a8a70b296ebe8871f4554485251b6ae896847d4926a4a87d2ba0a1185550a7a4e4ccb4a4a142908db25cd5)
(br 142
(k 8 17 0x19695a5e2862dc9aa6e08a8c25097305096eb49211430bd2562fd9125aa8a2eaa88a88aa2e4bc9ab0a29e0951429c93f04aa2a12a1425197a60caf92a26c588a529c29c5b8e21913628a95a9b95115909d4bca884e96212a528478a52b52b45c29e575150544295431bd1531a2c517050c952845293a08a90e3f8a32b422e8a96e4d4bf5242b45a85392a2868b829c45c95455c10a796e2868bb6a11514e4a9172be545671b6a488bb2a53d9d09514f2ba2be8b88b95a28d152fc05a8a72554915a8a8afa2ec887d49c04d89ba8a50b0226ece89bae610e50d3b0b7ace26ea19515242dc2d24a9430fa4e8b11555445a8ad4ad170b4a2e93ac20c896e60c5f89ca86162afa2e18319118b60cacad28ba4e0a30f2d097a595250ad1251354bc5f93a1344bc6116a1354bcae92509d2fc5ab1a095594255833424bc5a84392f126134508b98fa26a5f93ab486596212e254518bf2d234ab2aaa36ccf)
(k 9 25 0x22a09b941454bf11e32d3b0bf25a6d89b04697e143146438b32be928a29422b411a4a87d1425445a85088a95a2864d9610d0946146a1a4a9d8d525d1704989b2ba6a8ad22a5140bd49555346032ae648c4b99f27e3e8ac92a4dcc185aa4259d7b07d25a56936624294564b3a2a355434ec2768a92d2851729c28412a544a1a761aa50a2e464254bf24445414e9da2e4649aa5e0872fc4b92517a26c4789147c29c2c445d732be51861ca74bc4b99e2dc4bc50c17aa4a764bcbca2a5849a849a4a1a45084ad5f05e946214284a092217c284a08e68c9610bd0b34552526a5b812a4bcb72d42460bd14e1bc914640b8abeac9229296e8a8a323c085464b514109691923cb514248c3a93b126574469224b89f85aa320a31251424891945434abe4d4a3a3e1b6494d512325e5682b43c849962928bd0134954b4911421360794940de928bd13624a2857914150c950a72b5592ce4bd1545c1672dc5996a17a45c45c53962928a115a4d426cd525e36c7d12f24a2d20fa97ae646463d5f1162c43789733c0de1d41bd19095495151261b4468690fa5f8a49650a114e4a88d26a2be9282ae1221549d0655746786794612aa2a9214e2822be538832751928428433c5b8a708f4b49524c149194a70aa3484a8cf235150950af93a1663796e428928a70932547d11f11f0bb95f2dd2556429c8bace14e15f1fca197f03996e47ab218724653ace47d1912522aa588fac233c9797a28229c3e85987d494d51250fa04da92565150691435652512a5388b92e19e5091f0565494546797a3020ea22a4a9261f434847a4a1e4bf10a0a745492a6a5690e22e1152462b54912b45ca398329c5894b25e28c1264b48fa921f4bf08a94e2fc2542fc498499622f4a717628d172969285642c53b13f48c4b52f29c1fc5a8bb25e4d84992325c8f8a309509a1269297e8c8db29527)))
(br 142
(k 8 22 0x5853705ba7aaa8b50972b49da2e1491495546196e29414e5297e2d427a3f8b510e29ca5a3e58c5d9b130e4ec9714623e9788b02d4a6a3e4f4b74cc29452d232fc950bf2b44f427ea4a864cc27aa495a13331ec894923e508a8a5e0ab2fcb393d2669b8a495f61425e4a93729212a9e8ac822c5da3e2f49d92a1634ec5e8b55444ec9fa921512ec508a51464ccac8614f5430519362424dc9e94e2fc9995aaaa2e8a816a2dcd198758ca78bf14e8a945051517554be8555175ecb794b2ec0c892e8b8509212dd5529e584be9472969996926e2f691816ea695f25e8aa7e9585aca193725653451a922b21762b49fa928b88b8a31225f891a429680bd29c458acafe1772844d8ab15a47b0e14eae853a9e27a5f89f98611629616a52d5f2dd1f4542fc53a5e32209eabea6a921f4b4a2e4e4b0a4e4948c8cf)
(br 138
(br 139
(k 9 20 0x47c0b512ab194147ca31432f6678a491e12f19eb194f29c0cb5ed335bc28c5d4a717533c979494fc5ec2a4bd92a5d85d93f54410651495092a8a4cc13b0712ed255ec2eccb25c32ca111e4d8569631765f84a95217e5cc55c27e50a8a4b84ecbf1460954ec9727e9284b9572b42b48550ca50a18cf26c26c5501bc47a76a18c624a12a4d8e212e2fc8d05fa86cb989023c97295512441c42344d94224a5eabe2dc27617a2b52312a5345fca304ecc48851fd435d448d732be16a67d2b0914b5490958dc90e0b75648528612a9194152452aae4bc214a192f2e22ee5085cd5715755c1f942cf899a5e28c22c2caa2529a932a266266a1936484136508a51a428659ca72420a1286bbaae1512944d91e33c2bebb97e568a19575145044385252b5654d03b92a104388a109da8629eab8a51564b82ae5093a29450c6f17a2155d2453d0b3056a7622c5d83490e1264d8134a516a1064e8eea08295410ad14a348b506509ea82348952ba5d44993651427aaf9752ba48a921662dc25c8f2145cc2865295a574488ae96e5e82347104d2944289d16a0b30a51349708f1224092a0a326c23ca516a56a5a92a4e13a13314555c9705f50c2ec4b8ee26643927091a862cc13b135430ee2b227e9ea3e1762982eaae4b84bafa09b25d2d0a72747f2542769f927127266a195a27a0a526c4289e14a8f8ad28402689d25c9510e318bb00912149512647c2b2ae9592109622c5d84b8b21947f1364784cc0ac7f23e286ad93f1364a84d9420a123e4b4c0847d3d2aa2aebe88f88f8ba0f54d27209a9289d564952ec4f521047c7f254b52dcc3)
(k 9 20 0x1ec2fc9d9211b6ab88b0ab89527a29256916514488772745dcbd26a4b45693d29c2a85d8ab2dc0e6568b71a41fc5dc5ba8661853c50aae14e2388f29457c5f8bd15a53c465a70bf090afe2fd772962dc42a86baa4e1431164eca097e2dc2dcc32d64e405a52ca50d2245254fc14911e43a4e4d85d857c5e94e53c29414299ae64b53d053aae4b4b70bd2d5274bc1dc6793703094a2ec972662d42845685082446f24a4a84397a2d4b7020c4a92527e5faa64983f8929229d83f84397e478508d207b1260ee55a4a1bca50378b524a2349115a1a412a5b88b21c49448a764b83c83789f9534945d8a5a864a85194228653d3d1412868c93624a53c4d89ea662d4cf49c14d13a4885354f24a9e848a4e17616c24c7f02585b25a274358fe0491744e92d2ec3c87e0872ec1b12b08ca9a5d89724e4b48caf225aab89d0bb4f4534b51749c92508a594515642423d8b1895a963f88708603b8fea58b629a2ae5655f14d5c41dc93a96484bb5b49530d1f))
(k 7 15 0x382505652ae22e11748d452ea5948f97a9e88ba9a0b7156a98db29a4bca38bf09f95b4f416e9e84d23c29c9d45d2505a424c9b495172b411f3549b07545ca28bd2d40fa2844286d2ae6a97323e654a296d4d40bd4f49b8a68ab2865692e13a488bb0a721c5984d97a92a2e4d48f8bf4ec26e2760824647549426ca896e8b92b2464d40ce4952725a47c2d825447ca126c6d92e1224b4bb09d0ab4cc47d271192ecaeab26a850d252b4c3))))
(br 138
(br 107
(k 0 0 0x0)
(br 103
(k 0 0 0x0)
(br 90
(br 91
(k 9 23 0x5042244dab22b440a4a31468a4e24a2ba449671fc314688d214323e93845d512b25345112b15515559d1f2464e45251b26e09d4945dd4d22e29e50c21496af223ea48a1a2e8d847d4d0a6a3ea492d25c23c2324797746c4cc4657747c8b8d159d271910bb9231a21e448d430bd4943b91e1022b28da3e9385ea8aa59224a89389392522e4d8e6052c204950ca92841825c91266a9a9a2b4082a698a8f92349c545571171cd211211ac104928c5008256a82319333025c442a920ba2924fc5251d13a13aab96518c4fca4922275172d222e96896af246491b0223e2ae5a54d25ab888c89125a1088b80f54d2455108125aa084fc1e46347c4107e2a25245244942862928fb2227ec0abe4b54d244512544ac8c94318a2322be314569492a6a8835849d4d16d544b892ac881f896a923148c9710348fe5694d5051f047d511452352c24e4751f4dc2144ac4948905b2560da4b92a2aa104bb159137137086168792b2b695113a62820d4d4642c65da2e8f88ba46909862362f49094512745c6894624a2f46885e9362b42f54323a47d2f)
(k 8 19 0x26c909190ba36c488bd50c9294d14a16357c10c4ea7612112a2b98623451aae4ec28c6712e568534979728e89b9362a230c8506129430c9106714624a28c7723d1f0a5183296564a88ad2e46189114917225e2e56714a494488db29c26c544c31464284bca718647a3625a29a428ad04cc504c526c9ba76474ab89297211e5a45c86730c9ca4217223d6704b4b3922544378d121456a362b223a504570610851bcb912623a408569563442e44dd1d484344a528c0b930cad2662922054914355462856a4a19cc31494741dc9114a0fe234b956413646cad59c2825988b17624452a5e04bd412420fea8a9a494474ad2e4549460a32e4d108d9362444bd2511a11b30cc51a2294494a323c9f12f14607f28c25e518bb2de4fc9993609b50c8d92b59d3b0a1a762f4a48d1514236524524b927ea192b49c2e44dd214741fcb312208da762a4688b6478a529d17))
(br 139
(k 9 18 0x4845185b9224e93918621429d5514a46c28a52996508938e20a30b717e25c38a4e26c468852445288d8919592be2ce8f90e2be518ac92714a2f52b0a51965f9121964e53d07927a61a921272441fca511a2762944110224e9084ec9f17e29c5b88f10250425c538b726c7107904b94a3892116457c49cbf14e26c5b88f10a32813e5b9224844098692828d5113a26c468518bf32c3385192506d32c9092e08e5397208516e8e8590a54ec2fc5ba4e1960a31492dc85474a085ba4e14a2ca8617e2722ce2864bc452dd1d0b721c45a3e04590a4b89f09f23e554b714332c9b0a199614629447ca493925a5b895a4e4894208328c428ab0cb21c18cbf2e41224898d49c9189f2dc2829392d4bc28c7308e91f2dc9b0a34ec25ca517b23e4fcab92d4e41fcb90aaa8a0f22a53b32d3d09f8b1a3e10a10c27aaca3e2be49ca155c256baada29e5649f93d5548d96e23a13355425d1f2465b98311b274b68b9042aae9ea862864744b55927a9c82193d484c309f0832145c88f89f32c4784b871091242428bf49c25c2864f89d236488a914e504c3091286091aae58c9690a618274b1ab28f890a8a26c47d550811acb7494950af9211422a2142aa97212e52848450972a092711e5183881e4971864785c90a928a0a4604f90228c2055125e428518e2136478a894548c25d4124a8d827c53c9091b2e46d2824bc4d8a911e6589592514223e49c9c8aaaea1272929eaa210410c8f93d28447d2130c5244bc189424f41fd5127214638842a428e8a48c31274f4a191f28aa08a18c323e05d30c8fab2050ab2618bd154159274c327a34a465b88f857c7110e3b8a12fcc5)
(k 9 25 0x8d86582851927e8d8518a591b4bd1d2fc6181ec4392b24a11e61a364f4908db1465342862f4a709591e1595c4a0a4a59c2969284a9430c661a9218653c5e89b284292348a12822f4c546cb7021d1923626c5c8a511b1eca726653c29d4311928c429254bc11e294a10b61dc928a32fd2709692a5244288d2ba2f44389b14d08711909d224508a324210ea9a9a17a488de2928d95709d06f2f49694b14b28255848a9a0952f648899b7628c4f57157c52c54c3b25a18c54d5f21c58ca992d11a29a4a9382448912704e922a791d2464e410e4893a319224fd4d15f69cb89230914949c892a820fd5914d0154811755909e8b608c1a8690ee489230924e4512545349c8da02d9912824a8ac906a6942091049d3d57c1754903f4b41749f9715549189287aac92a2468c8097244512548921449421d1911d054519534a791d2824e492abe27e919532554b13d29a21c2549293a20d210af96956429e554b4a9248c44991204534b4a9610ea08a6ae209750441018d4d2e24a94205b27420a426298609112a22c3b8974749288714904b8fe26d2523228446cc50ac891123144409210631a43b92a091296149145592549090a2b25351909728448448c4b92a6296e6193e08d9229d91d18a1223797e24e0ee9289293e55c4381bc5f92307b18c18c2d13a9d9270ea21c5592e22c6194a1252fc3143144a8750f6928ab10e51821c9f32c618852e51f)))))
(k 9 20 0x14a9291d099a3a9782546192f27628c5c8db4b4b514214e5e8318a2a7e2f42f4a71b6928a51252fd1926a475270851121d448411648d3116e2425fcc30a4abe938bf314614910852425ca8a0cb25a29d3117e52827c5084c52d2942dd272f4318b91869589888f02e4894b44c4be93b5548517a25a25a29c488654c45e96e14e2b63144f90a1945caba242a196a0a49625a8a310e4bc5e828c4385c8b12d52d1972beaa92f0c5505312862fd4d09509d14a0b74b44e90a10a62a62131242aa92d106286b08428e22625084198a5e82e5552869d8151554bd2fa56cc7842a5a2e53153c0a89125a8af98a2ba4ea62634294428950b5244508bd4e43269c93f2a25e5450b52aa96a925a42d411eaa90a27457c5a9872f44c57505e8b729a1c5495a452429555284224112aa9792dc388588afab2a485294211e9383897296a568e857d490a30952145249d11e2ea2b2a48b1474b50b715957c4ec55d590a3051abeb092b52485149504908bf3141122543496a1c42d4ae9213144d05489a0c6254b70d22425ca5a04497f28c5c89b1523149f12a13e5884f90e0861bcbf0b11345394a2ae28c488438b09694744889b27c66c7903ca4e474388a51125384892a1369097a92a2e0af81ecb94b55916e12e18a5b98636a93861a7629449cbd4645f92547c4d44c55d14b4b41acb514748430c14a564c32aa266928aba6224aa5a5a12d30d2105386112a968490aa234b91312d44d12218625a5c927029a2e98861099a5a485190c317249c9895d0c29a86d96a4285255f14d12114e1b43faa28c890aaa18a2e5690b92d448525026c4f172a7821c4f30c47cb71170c22d47f14f29c18c18d2117d2d1a4d5))))))
(k 0 0 0x0))))))))))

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro c p hlo hhi q1 q2 hs e1 e2 hr hb
  have h1 : 100 ≤ p := hlo
  have h2 : p ≤ 100 := hhi
  have hc : p = 100 := by omega
  rcases hc with rfl
  · exact one_case (q := 100) [(100, true), (137, false), (110, false), (127, false)] closed (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H2_R1_H2.result
