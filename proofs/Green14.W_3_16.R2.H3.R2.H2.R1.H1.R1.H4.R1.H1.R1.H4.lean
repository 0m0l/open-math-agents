import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_16.R2.H3.R2.H2.R1.H1.R1.H4.R1.H1.R1.H4`: cells 110 and 127 are blue and the
innermost unequal reflection pair is p in [96, 98]. The pairs inside p are folded.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 238 cells and 16 blue terms.
The reflection step (`foldM`) reverses every lane.
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H4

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
    ClosedState 97 238 (0x1000000000000000000000000, 0x200080004000000000000000000000000000) ∧
    ClosedState 98 238 (0x2000000000000000000000000, 0x100080004000000000000000000000000000) ∧
    ClosedState 99 238 (0x4000000000000000000000000, 0x80080004000000000000000000000000000) :=
  ⟨(br 114
(br 102
(k 9 24 0x2dc679592ac4ac7393324a24a918d74c419e2dc9295694809b4a499a4a14724694a9256c509433b45c93125605f9da4f893262648d71565982865b8b3494d109b12654c55aae514b58ad17a47caa93325e495291ce33c8e98604a96e988194ab02f46312620d4114e5b8b11129295f2a614e14e5598618697855a762b46289989b3b4e11d60de1664ac8f9311ae4eca90929291fc54899a3e4ec6babe24a53408a2f5252ca6246b92b4a49d93624a35457d2927629815a1a5254a49daf2252624afad60ab1aa9282f525312948fa2762be55c348b12f61f52924aa78ad88d12b4cc4944a4b948c4a8949365e4b5834a9e29e9d96e136628c336c0fa316618bc86197a3288111e3154b16339c52d5b06b1322f40651acc32ac144ad10223c628d112518673a66186a185e4c30ea5944d4b294d2929495b25e50d3714a1565149b9252b64a4a18a54c47593b1ae1294dd1f05e8ab494a493b1451894a54f1292cc156469294cc4ed6f1866d99638c04aa9e47c578c22f23788f94f0b60a791f2fe38c810baa087d2d652416718953c614c48f8e31121f48d5ec5293609f97e53c9b4cd2909fb261aca595308f96e05ea7a4d8c233c254b31520c2afa8203c96e4da661265f84d98a38c9ba3a344e9)
(br 100
(br 111
(k 0 0 0x0)
(br 118
(k 7 14 0x479565d8cf1f450cb30af16629c4fa621565f849cab4eca392316220c5788d12e5f8292a38a295694828aa6a52919662525245245f9569a8cf22427c678bb2a20bb27c58a623882da9d8970fa90890abe5cca58b3246554a1)
(k 9 26 0x2a42ad3510ea78499762351d08d4847597919e3e923049a920b6508ab13e5841325d82c29a9211f4ab0a59291f49353c485550995e4264e726259818ca115239c4ec8d23a2f253c9917714b23453c2ac5dd2928e9a93229e30873a860fa0b247d5349c1ce4c9295e4264a95249899604c47d24c9e8a909e8fa55a3a1846a8c483ea62474cb05327c7582c2a8a3a272a28479967383d85497732c3888d27617e5099e9981612725fa9e32c4f4951f4e30cf3a42529a81cc4a48e8af8e25f89f11e2bc474d516617a638aa8cb38c9354c32c870a10cb15f18e32d35063aa69e88e8c74c417e6a8b31c6bb8c605246c89f2aa4a4bf16638c658914d4635ac12232c630e45249c89899627c598652aa2d69382851d354948aa5584f8a781b4508e64cd612628e9550ca204a693d1493549497e23a5d85f98e9a828a4a41cd392da534931aa5f94317621c7103d99621ca90a926a1551525f8bd0e226a9f94271a762525348f95f17a484e912b0a6a6a28a5e93727a9c93b028c814e4598cb474e729c1563189514953449d3106339c9092323a23a65d3527a1c42ac5e8973a4678eb09538cb50be88d2bc18c9a8970ab95e9e93f13e31c5585d2460fa2ad6d0578c6a8a3295309331c2bd7d234b30af93d4a4a71ce04f9562ae2784895e12a2ae57a5217cb310229d1d16b23a5b4cb0aba7e7198617648c13e0faa39232ed1d12a28e738ab09f30c0f64e49495315625459a3a1024992109f30c9f94e4ec1772ae9e85bc55a76a6a4251c11ea88ab30253ca5844a925f4b681c531534545752d60da07d2ad570291a9166abaa69e9334745245251d23e4ed2901529889354c0fa9e8a5a76a489e9491c499a3a39d611491230852ad5723e39c3a93b0ca1c44752113b4a5392fce1)))
(br 116
(k 8 27 0x4742c4c72664a497853853d5b2fc9594b474758579721d6538758ee6295626652d332bcab8ad11a51c4d97329e2cc6054330c25e0fa5f8b952c9307d52493861a4217e14330ca094f256234e31768f89092725c9d85f9421455549495f075a564a44389515ea082daaf97f2925f95b4742fe5fa9e25c13b5052b0bea8253d1d0a0ada5f9424bc6199e0852ae1665588d30ca493b11d2fc508eb1724c44a52b0c348493a6e09b30cb50831d649c9d8930a0824cb349c75a525a8a134431d230792f414f47c53d3726227c53d5f30c30cb32b215d30caa8b32464dc95a4e2469d85991f2e4d9)
(br 142
(br 117
(k 0 0 0x0)
(br 113
(k 7 12 0x1252fc2accb17a92a6e2c22fc9985599650852cd91c432c950c72e404da4a6ca965845c9372d413263a460b28bd6746f8af1f49b95314c255333162ec6face0fe2963e8df48c49c5acaf15615e998afa4637cb304a1443ea9654491866d510791f53326a4fc9ea3e618c5)
(br 101
(k 8 16 0x266156534a29354949c9490264508a916a9999e524a7a8254c4dc92a3e13b0ab28a9794723c548d09594dd2518e54cbd12a2954b09b936988448398979560b5125370b6244891512d452b7e6a45446792a5145145f12f16692a961312ac678870ab2f4590679060e4c586f0ba3165283f9122f42385f0ce1bd8b2621564384d23447c4a96a9998616a2a42a4a512a4ecbf09aa9e14753ca4b165ac1323f97b10e266938631064d461a6e31631a9bac62be4d461a7e0ab17e998b356c152a5a5e31ce7)
(br 97
(k 8 22 0x2c98d29e59894ac22045842cd2726250449cab90a5c85caa625e2e54b09116b0b952c9e84288154d2f0852dc2457d12653815ec2966a289785e95612abf8af48c2ac9b01fd612a649cb91616149e8b08b3a72a285ca5e2ae1769ca921695241d5452a639897897ad25152947c10e1263a828a3e5c8810b929ca987b1562724d9b211f25e5c827c5b49ea5e5ca4614a2b85cac24a448d4535c55d3714f1b21ac4187f0de16cb90b926d5715756c0852e4d95f42e5530f61cc9c8ab28a4dc979614cc6f8cf)
(k 9 34 0x1fc4197218c348a90690b924d6918d0c23c82c96a2d2509aa15235873020d633849b0f615314903c84f98f16c9338527384b90fe5444d8a150416918c934c4529354ec54c6f0939361493842e5612ce05b24c6ca820fa494a12621cd3b0d65b8524b9a76504a9849a624f4b1a8e6a8b390605149392655d410d22d45147911258c6c9aa8f87b2fc29cbd1464dc5782e451d3127c1c29e8f627a4c49310e26e2429899327a29cab82fc6a8890ee59c2146aac27088d24e0a32f629c939722648128a4f49491f24c24c9b1314bc4c49b8f621d3b1426b82fcb09410b19365c8509464c44796e2c4c51be31c21ccf05f9c24dc6f8c719e52c508c52ac08914e5f9270d74dc2826a8b147c50a764bc4c4ab16e2f4a98df19e1321062dca991f282408a114623c55931314bb03984ed6320ce126e23c638931467386b96617a33c708d74cc26c29c51c9a8a910e1262a69d9732c6142438bd2dc13b2fcab26c52ca75045a8d726e6a855a4217a8f8b31ce31c6f858ca68bb17e559532662a45cd311626292904785a45cac623c2999326c5196e2bc998730f61466b8df0b718a5d8b306f15e54c54c5fb1e296515770c497ea39250715242a6a59ab3265b8a6a421725d8b324c2e4e70b7112559293842762ec50a822d46b8c533c1265f8cf1ae39cd94ac16a5284ec28492a821c44849e9564c42826c89ba62ae89283ea8249ca29212ec6f84b96a5f9aa01f4bb127176544ab5042ac5b4a297b2be5f43c9761fd2513b12557c16cab1a54c4389212dc4c8b51ae6a8c71be5c8b317a2922ae4d82764189b2dc4c9721369e87b0bf16e558a315e2ec5a4ab9890954e44c4b935c599c239d23)))))
(br 94
(k 9 23 0x26a5585149e8fa52416a4d9231424853b1412421569188d29252d2738c2d416e719aa2eca2a3e2242466395a0a1504ac9452724cc95927246529291663b423e4842464846a9369b89195e9d8b336c1e40f2928fa2bc5d88915a4846f9c239c4891f12726c1f4ab05591f1f44d0b51bc2ac6511f55c47c7905290a2a4a18931320872ac7d29c2947138c9788915a37c6c854ca70a749c2042bd532922c2c58564a74a52f094a3e4d94713f0a2abe2aca995b2fe5691f12525c24aa295e4bd23029d1f4a414e1c85d4bc49523024d234948fa8a2baab9667093512f12513725ca1846ab25989b25231ca791f36cc311f0df2b413e4ca461c429456828a2aa861049784ca523289b8a19571324a46525e28ab6a4616626e2cd5f0822644f8568d6296538539763980b6bfa8605b50c3f88707654c3d86b1762b49ca6e2b8c730c484484bb12624e485411365088f8a11862942429b86525211e2a6ab8ac8e6918d5264db35c296a288fa6616a28a10e4bc2ad452eea596f494136498db47d2704b8870ab0508e638c51b362d4468872924da764bd3703ba4a47c9994f1450c71560938b2ac88d16a5a48f949152928e34ec9993624e05926ca11325249150447c5585687914f47c4c94238c5a94a1374ec4dcad35c0de27e495434dc5151f14b4bc2cc4894512f28aa1852c652929b8d09120ca8fa5206f4dc9795627e2da5154b1512969789aa6ea98a99b61462b4448a715215c488519022944dca28f228a4dc514791222952908928a194b515d17949ca59391be2a4ab4cc71986658eb)
(br 145
(br 117
(k 0 0 0x0)
(br 118
(k 5 16 0x4d9210c518a57a6226c528b9292504948e12ac8f8948b92cc282559aa3446f8c7)
(br 97
(k 8 18 0x26e50cd71b628e54cbc98b0e67084e48f9aea289ba5e1b25587098e106688ab92738c2e424d5b5154b55c4d849a862149391f38c2cc7188336c2b2ab95631c1fc55892a522ae50d8d2da4bc8f9c22525b4d11f42baab9250224a335c578a912a27235cb31942ec50cb315e384928951b23986b9a21a2408c71564685c8e10a29533853904185d972498d9041a864dca5a3e6b8364b92821667084d26a928ac8499ae6885cc7d28649ce34f45642ae948be82487f24cb912f5b49b8af9530ae1948535c928949b620447cc715617d04924a40927030afaae8735144952913959c1fc4a97228a559c2568df)
(k 9 26 0x2a65b4ab28a5749da8217b2bc2da9e88f4d44f5271252dc1f4b913d15e2352138c4f83e92512538cae88d26a5d82ad252829880faa0a4e234b19452622d415e504ab1411494c452cbd8b11374c53b564a28b68b689b2829897692890852cae956504a493d4c5352fcd509d8b72c6514d547c568b325209b132524a115a28620c5b89b2e42e52531c6f85c823c8d26a38c4c9770a096e265450e317237c5f89115e5645189f1b24c410231cb70b72644885b9724c44fa824d53b4949389ea4224e5898a0a13544d46a89f4ec589290d51c64a4a693d1592e44d46c87f2925349e8b90ba4a55d2643642e48f8c512916256a761362766a94225c3548d13b5b42766aac69285e4b92442b647d3b4cc2e426aac94225cae9252bc2762acb104da4a9a8a68b15bca98a6a5224a5c89296d11a6aa6214d4c406a8fa47ca112a534991c69d94a6d81aa24a4f52b13e4dc598bb14a419726881575753936c9586dada093a725ac534ae93950c4e45d8c25292f4f436cab86da3e4bca192b2da5ac4982e4a52ec6f2aa0a3295311aa26a4a49e89f3445685a9626b8a68958b32929a89a93d29a9c8bf2624848f8bb1be738174569591b26344494d2724995a5c86d29a15a4a8a2ae21aab4af212a4dc418d52baa885149b849972aa86d2769081eca295ab6854457ae628a3545c8a8a72ab8578d56a4234750d54ed3135c2b49d98a5044849c94d2825bc979371aa9e94915639c6f86296e47c354524ab1262e43d8a913d2765244986d2dc518bb15a17e5794d1ce37d251664a4e1))))
(br 143
(k 9 29 0x1cc5c811a9d93f26e2e4949b61b64a93d2642764aa8215a2e451a5e15a5886592f29c1b61fc469324ec308a525e29c9f1be6b8e304ecad32ced1413545b829e4d48d3369b8ca594528928e62b4db11e4bc598c71721b66594118a15e14a9d9c60cb31c6d92613d38cb701ec9794332d371724aced1351366a9421aa2e46289d92f3b45389f04d9c65b92b1be35c27cb31b65a84989d9c62c49989a9aa2dc5983d9965f8a086aa7a09350424cb687d1022e4d0a765f899a5e2b4578bb0834846f8909da2cca69293842ec9d8a31c27382baa18db35c5294115332cb684dd4328a26a5145755332c514db2342a6ae8992041ae364408652ba37c6346f9532cc8d14e36d2912912954c998db0cb2942a46da6a57c2449a8a51966b95a31c2ba2e8a52665b4a08812ca5c8a28fa2a264c5d85f4f47380de2dc408931f4b927a16d4bd6128a4a4e109a8fa57c269412526342e81f4a993558c58d5f1635dc1f56d5740fa2e56b0b593558d5f09b5dc4d56d34e9e9c6618eb)
(br 144
(k 9 25 0x26628a4ac658db55436c9992b5a45c86da622669d83b4d103453b2725099e25e2bcac92728a31ca99964cc09b3b4cb2ac5982eccf24e2cc6f8a71623b45c8ab0bb3552b12508d2842ad3d18d27a628b52da718958e31665fa8209e9c637caf9472ac979432924a49d8a19da2cc15a67a5631c51449458d410bca8267867a929d87694f4bcb2953266156554e332c4d46f8b28515654d4a99322f26a82355914a37c48a5e0fa1bc565351be5686fa524cc4ec2bd4f38c4bc929312524ccb30ad2be50cb936d3702824bcab94f14e49a565289da8628c29c658a316a9b853a622564c89f1b6354588b335c0af4dc93826c9910e2e8df38c5688d159294594aba6a4bc286569ae2ca6789793736c5054930c35ca98b70b90811726b8b2986428568ad564b693d2d610276a8a2c42048d14a5f41ed5316e2644bcc32bc1b45692f4dc2aabe8d21571da504a696b0d74ec35d2f166a28c309f1cc428ee15e4782e53b13b534bb96b13b13b29a5c95527e4f55303f23c30c9d87d5045b93324c25eb29532ac2349388928a4f54925270824e37c9ca665bc4094532c2e97d1331661d4a08a51462ec7d27a4ec958e118e30ce7)
(br 146
(k 9 30 0x1b638cab9291b21b624e4d99619633d3112f26631c678d507d2aa5e4e32bc2f26a9311be364a69291b65c84ac9b19e18a49ce312732c5993106a9c61392b29598a194af0cb1aa33c91049c579a2146558b32dc514559da276314988a8996678559aa508a689e9c62ec4f8559aa50c598d918e4a468972a08a592711a1ecd112a2764d87d2be5b8a31421aa53871aaa15e49cab15a02ace326c4894b4ec6c8af3140ee629724c4678df16619e24eaa99636cb505784c9a22c4cf07d4c453849ccf1a2204ad0d11964686596a27c598d50688d928421c4c92f32c679da0fa5c86a9c60d5284db0122ac9694ed4128e5aca58bb13e4ac66ccf1664bc588d50b336c5c8579552f215a36ca28b926c938b338cab4dc26c7689599e1274ec5693107b3b4468679266582825599638caf03ca564cc6c8913545c97e14515665865868a9a4e49e9592649a93f0cb2969b85f5494bc15d5245683fad26594726a204515511725e4b0865ab224e989394cc4dcbb2764ac638df1627384f40da112be88d13e6a87b0469aa2c4548e65bc558b92fd3b0ee214568bb08d2bc4f41265b9371f424c8d1561dc428af176a08b09da0b64dc559434bc6f8b31ce534949c226e2b44d4468ac9662b4d10832044a4598c729c097b4e359a32aa4689f97d286288570ad2041e84d02d0ac8d6a584d2f20acb16a5aaa558254511221142448d28a1062345995e949960ea36cb91ce0939332bcab8fa1562e6938bc93355c5cc932929e84dc3d09727e24c998faae83e93d2da2929389a7181d4aeac2292949411725f4a29c2618eb)
(br 147
(k 9 25 0xd935c5d9392622dc2fc35cd9292678ab12b1767386f8bb38476833cd14a4286aa8478a9aee2922b5450862fa559ce3162f2a7a6a286a085fa762664d82660fa559ce25c568a111a4edb913326d3704990e2b55317625c4a8a51022645dc8f0df1329b8998ab2a4e72b24a429273a8aa589b8ab13b26c54c54cb50e64c44dd450af50c70d6352c143194a7a924c5413b439cd113135ccb08f2aca28d12c22f6aa93914d4c4265432562b4e727a2fc9b88d1624a46f8d71c2598db1452a633c2ed2f15656c35d3328e2861646c9a308317315327e4182399ebb8a297725c9b8aa95619e2185986796aa5aa22aa33c9b17f296296a793713f5742244682d1852544981696a1564d90e19ea18b593719e54c5312426c5146795d52c23452d455dc5283655d1643332c514b08b28ad0b595aa188d4a4a38ae857a7a979c20e116a5ec2d52916e56ca994b28a4bca1aba2b4b693d1be4ccb91b6618eb03eafa126514a489715e4dc9d8d95744f43ea822ba4f46f9494a40ca104a284d14a29c174b92521be2cc538faae88f0da254be96a1730db2bc7d0d23649d9490da4f56d1422341f40fe9e9332844683f92e1425aa6a4e4a68c515a2fce3)
(br 148
(k 8 21 0x988cb032d3733cbf0d15043455906d8bf2669889b8bf33c719561965a81064d8af0ab97e9b95f26667826e9595626e5d9331be568a70cf13119e54d3732c5a8659a238c32cdb4eca286594313214315a1ac3d94a28c33ccb26214a5da6e2cc4f4469552622ec67a562764c4518b327c588db35c2d4b9015d5dd4f5942155714f2bc8314326a554a79633265dd651662ca9893f2aa568c594a0a54cc4c48d574cb099a966d83e80fa428db4f4aea9e2b4409312e44c4998cb1a26784d4aa94727e50c9e8fa134a48932ba37ce3031d2f2a66049f93124c2e4d919636cd70d113609129268a864cc215370ee2962343065688d122195330ad5549b9961964f4558b329c0f44894b1b65c8d756419637d4b12e6045d95727aa298625e25e9f85795a58cbe94527a708eb)
(br 149
(k 7 20 0x33cbf067a964ecaf28a0cf52d3119e2e47693527a5254b28abe8768bf644262a5b0e2963b57312e2d4b482bc13b264a1344cf03c98a988b31724d4768e317ea084eccf1b6514aca6e0ab89aa9a558558a95445c98a2cc4c8a68990c714e529a27385d8b335c708eb)
(k 9 30 0x9c8db0db2e44d4af13b29432ce71ae0a9a6a554b6a7e35cb08c72b25147194327a0d7344b0852cb317d2b451c6b32c5c8468d708d32d43057ab23e82b2b293528a52d5738c4d446871a8a53c6b89aa962e4544a195a19615e71adace858c5fc5d2d67194f1ae08315e688d70e358d430d723456939574057564d126a51ca98ab15f15d5acbd95b296719754f5370cb1ae6782b471a6a6d82a25582baa28810ad11a558df62c515371ac1562baa2a7e28a5785f13f4dcb315d50ccb05595a5380ba43aba294ca8ab0df2b22baab8fa0852ba52d571be9e8b08df196a28b538c0cb174a79062ca469a20fe38c4f86f0ee364a38ab9562b46f8db16a5c86599e35d3315d15637c9c9350fa31ce730c26e39ca693b1da55d39266708eb0cf0e730c26e112998922865046f437d894cccf0a993f286618be10e18a558cf3b4286348c5153286769422963a814aa9a6e4e4638c6a669d8d70ad07d0a92b4a68a6a863153339c52cdb32c708d51d69889885c8db1c64f4b50e3196a08504558db32c598e32bc32c5a82845ca825a43c88d29620ca29c62aca502b4c72aa32ca295e23c6c90e37c32ca70f628c20cbb166508aa92e14b285311721425589f1623446a8cf1b69b8152a78c513f28a2da504992b6a182ad5b15a2a54b32c9c8c72625349e8df276738679ae031c85194409a21dc282166b29061326d9490ee5c9310ad33c50c2e4a19261dca99ae39c3162a42254b2ac6d94317d15a15a574ab14b1552b44cca5aba39aa62a215aa5a6e17d54c2348115a2f99661862820462aba5542ae6195a27eb6898939194c6aa615c124ab1532c2a49512820fa5b439cad2e42053d2de23c6a93729a514769c23ad2f)))))))))))))
(br 116
(br 108
(k 8 18 0x9192f4c49e94b29e49c598d304d44da4e5b94f172136698b31865a847cb725c56864c9e98648c97848c8f9372b24fc98a7a5b97a23e029453a6e9a93f23e30cb72d44e8ad0b33149f0c30d3234a58ab2462e44c4c531c738a093d2724d4a98408b949c4acc7252252284a096e1426189712a24c53a6e204638de27456427aa784991a37a4618b49c20d2316113531c948b94ac14f16a35a465740d82d55b16ca59412de22d372864f84f5232569f8458ac8b72d6a092b27e1934dd3d13758450417aa08a7584ac82a92a2948118116126e9e85b9415649d04591a294b9052aa603714a4f97214a5e951032ab69ba6a08d27c49c5ca8213556cc596b256344b506d1d4234b118612e0da22c538b92d426c9f13548ca51612822c4954a51f35c4c49b95929e49c26e4f851ca09365ad272620974dcb7a56162638909372acd30d324e5a893a5226a8f855a462625045a96329e4ec938bb2e4ed)
(br 117
(k 9 23 0x9491f29227e0b34a4b71bc47c4dcbd4743e82a25397a10a9389a93714e9494d27e4dc4dd1f2fc5e95711f29c498bb0bf4d429c9516649d1d344968045a6e5b93513547ca1a664fc5494323e26c9d11a2546f0c22ba4f92b25e8e9230fa6d8c31a626a16e988d10934b4c503e93514a8f897916578112625376a4ad9852c2998c313f3451d0d62664d84a94e2869694712d0bd4d4be97129a5045286b276a78999432e61ac9f846827ca711a4f496aca2a25945944f94a16d3516516514e3488128e0d62289f2f455ca484094ea084d8952c54f1062ca14aa784ea7a284328a292a1352348913d20c282294775cd3748c1062aa284428db26a2c5372e62829da3a53ca388119a5f8a089991a08d51c53ca52ee3b8d294d0ceab84a9624742fd5f0950abaa2528b12829f89983ba9e5e8b985e83bae624c6195f59c2f54711c0ee4682663b953186a694a4745e86e08b26a26ca512a4381424ed4d294589752821469a85fa8a4b434c9a88d21424c951412f461a6e9581123448d504408a288511a5c42ca3b96b2be29c9b1a25e84d99a1652861c4af93b1a2a2829d655244694a13e2344e53b28e4a89994113e1361dc4989508d5944face2d6438548a513e2e8a0a6e14a6884d8a92da20c528b99571dc22c9526e5e84f81847127a5e8529a2538548a08fa29c4a85397aa38c68d0ada2821543688b14e1f48927a294814d42cea293f2ae67c26c9c94327e03e8ee4ab1e2665c49c94aae93d10a5042242b620caface2fd334d4266528a926a538d14751f33c23e9699224628253ccf13d29c246679622464ad2912b51c2569493f0a733c9504ea9e52c9d96726e51c9f91d2ba6d85393d16251ca78b52ccd7)
(br 105
(br 99
(k 7 16 0x2d495837a4e47449cd70bf3142be4752b15f48c4acb793353c29c3b95f49c2c49393529ab9a921ae1ecad86b04d4ac55a5e25e25649d3514e26a474569235345f8b596a5084692b1434744ac5394f2b46784a91d4bc51c5396a28629e958be0932c45697e3853b24e4ac97a865f4ac85ec772faa789d94729e4bd3504996249c5a94e0418a72544ad4f49d1d0b12fc708a393129a4f4978aea4e4d4d709a91a5bc9792717e7688e98a968e7)
(k 9 24 0x1a2669752aa1414b4a484fa3a08d48c9b09b14a59cbf8998ee2dd2b0b117e2145cc13c4f83b26c4582149b16f25d2b2952f0a5069474cd095a9e4bc4b95a14a53c9092d13548cba9650a555422c8529ccf28e23a335270a51025549a8a110a5bc969273b4738b50569a239c919ae09b3b420413e5689893e4093629c27ca105191a2ec7b09f14e3a8db0852c45a81cd49294ed0a72dc8ea4e04dab62156729e4b4ab8418972ee2faab8b70ee9584ed2f0ad214ab8ed29ccf0a725a2c4d70a739d5309191d2425f95704a9aea381025292b276979da2dc04baee59ca52460a25394125a97891aae2fe53d331da6784852339d4518a05a9a24847088d2569e8b12b651c2a52f1452564d4a38b7a4e4ec2fcbb3b429c5a94725a2ecb703a93d29ce712f24649c8e8bf11d17623a4ac68a7a5285a5213342949a88524e769020b78a94ad6b17611d1a439aaa08aa28508a7214214b119a1165e499827c56c7347440a7a266a68214bf2c4a512f3b4cf18a19a0a314a9a877142246a699e2d4564c509a9532624bca293e484628cf14925629a938caa424c49e9450bf4eca51272425a8939627689e9ce3846509e91d2de2ec5b93e39c9785692f29a4748119a15a6785b93323427c5a96213e62827c4cc5db4659cad19a2966286896a5f85f893893ad662cad93e24e5d97319e24e21cb1276768e115d370690468085391fc7d13e0ee4396f0774841d4a11367689ba3a4bc2aa8e93525a3b44d5230214bc408d1142484a712e33429cb70a739cab05486b92123a9992617e5d89a8d716e4a85fa560cd1ce90a7a36c14126a998970975a448ca085949ea9e2a51d55c9092f23415246818485204ad28a26a12f4ed3d0a959429c4d053916498b293d284a533c474528ab314b9))
(br 102
(br 118
(k 9 19 0x5f84f8970851ec5183d8ee0972fcbb0fa20c2cc8908505d85da8aa096911228cb08bf6149b18509f10a1f4a3a8a5790228a0b31145f8b729a1d585274214c2aca1494dc2fc815541762c6d4941062a989104197a14724ea9902aa8a78bf2c29b85240850faa79765e89f0f64d8a309b13725c419412cc5dc4e93728e5f85190ea285e826cbd2249c9611225244696e0aaab212e5d97a0bd274e126e21c4684d97b0bb2b230a5b93a1375a5c16245653928210eb0aca328c513d2920a14b4664509491b4a28a48a10625c89d5542eca294912d53c8f93727c9d887194649022aa20571053c812e24f81e49f524450b791a5c4a48aa1c15342fd7734a5b4b88138816044e826c7727647d4529427c27cb314a1a528ea79371362cc6487d1425d90a155192409990ea35a5d8a5045171294bf0598ea17e4285799213e5d81e481295490b90626649c8892dc292aa93d0a566466464a8a36aea0b62925998a9485288f85a4105772c627c6528e9baca2bc4f52904d8831765b4a525a4082743294a3a8244448af19420c692821d4244e11021ec136578bb27c528d109f0af13e3283284fa46a4891a862744ed372825f84f85193d26e329412765984b89113a1ecc951521)
(br 104
(k 6 13 0x2523a97e2d89d0a52ac2946907f2f45082551f1365d8c512923e2f4294908a115647cbf10a10a5d8c54f410a4f8b72cc738e3)
(br 98
(k 8 18 0x811564dc4a8ad82d96e26c4b44b456d7d27cab0b92bcb32720b74c44a8a92922bd6507f09516524cb73063b857a6614b1364e9490b2afa2caa481b93d4dc2cebe816c816042c857b6a2fa4f8a91654dd5b2ac4f4a4aa61564b4a9a665f8204a492629e3b94b09893e2623b84f8ada7a4d8e09562945192609f2ac772cac093902d92613e558a301d42da925e4812cae084fb5a9697e04b54953c9b25404f52d11aa785f1360bf0dc9316c25ab662c08a3f8770b19025b8670670811fc9193e292b89560bf16e4e51d13953c93a965982345b04a96e14f2dc8126c3b8ab04f49325a2355b296292558a30ee5f82cd3d2e4af4a4738e3)
(k 9 24 0x8e8af27e5245f88ea9e2cc4f8a289525a12a2a62545654f14f5ec475490954fcb70fe25c7397a17e23aa795227e2ec558bd27d1f28e05985b93a8e9371261669385ca3e3792d4f467827e27ea996e17e559670892bc13e5983aa3e30a12a8f9451565e8a9b060892f56f2ed1d2ca51c16d1f51f28e2e49b8a997d172a6824e3e93a17e0fa5b8e71928fa8a474aa8a289b9c2b282cd8516e4ec4d91f026d1f15a2cc4e976a289f92a29a5156518924e4dd4716539c6f48426e10209726e2ac5b93a20423a4dd5716eaaa422ca605712cc6f11d5248f848553175083276908e7274a4837a3e4b4bd08d1f498a7a12a1525e8b684547d452fa5549e8850a2ab6554bd0a28de25d650bda3e1023b8aa90e102978c24d81142141849eab65e89e8fa4d8a216e16e3eafe2b60bd28a8fada58c97ace18d254aa84d8b2a765e84d9760f2b1a86286348204b71529b82dcbd26e26d1d0a3aaa1f4bf0450af93a4a99267a820bb16e16eb285b89b54c2ec55a3e379270b72f62349b84996649d4917e06f06f5b45589f97e4088d0871551675d46496528a4d8a28ab4fc12e4f8de5986788d26e9084083286109f2553f03a84b48d0ea4a865184a29710812742fd3f2cc47ca28b3484b715516728a1263793b13d484b349c2546488f85f84096ea293727a595212ea2347d505291c60d2144b092d27212e54ca393f292286b39391562da57c47cb696e27e3f96717e2da4f4ba95550c9384ed552a48126e1d54114105b87747c9b8a929e50d4527a1d44b4bd04f4bd33c30875525891235c4ac94d1c223427450c12a4e84d8e124e5daa65bc27e5ba6e2acbd0950b925c59d5f16e12e2dc8309b1dc1bd8909b1842aa4d94116e1ed430a94dccf07b0a52a4bf47451426cbd172585311c604a8b75ec9b0a55b4cb93129e4dc469274a533))))
(br 144
(k 9 25 0x24c91a4e4fcc715a0b738c1122b46195e29cc713b4dcc90c925e4e8a51a24f447c1413251f26e4f4998a509f89b24e6497627c97a6a38c6197a0b0857976214c913e8f8bf08f9925aa5a0224af4d42bd2915704b936a08915142824589729c28a4b857a965b84b93a29614b1dcaf2ac1dc4393f13a2ac4b8a594e3d85054549c1944287d055ae65082154126c4e9760ee2d42445aa5a17642aee6493718e294ed0b39a22dc9392d26e4bd1d05ad232942fced2aa5041331cc4d8a09da5f8a50a308b1464d8bb0a08c74ac1bd331da9fa469d822ca51da2ec2e53b1464cd3712b15b2765245e8bb1bc2ec4fc831374ac4d84fc6f2fd3306cd574cd5d1a22765384cca74bd1d13f256968284256a2a3e58c97a824749995e14a5ecc30af2de2ec63992678648cf18e23a22c63aba17e2dc1521752745292956c9797e50c958bd05295d2dc428ad17a9ba3a47c63a6612d4ccae8b95e417648c4691f14225c5594a2769b89b94b2464ec4892d1895f5311452bced36c1c69396b186458bf16a638892de5e438d6512b274a893d28e2ec8f8bd28229c2f48f9410c75944991d17e999230c88a74cd3514a7385788f83a89f4f4bd1c62dc4a8e72664a49f93713a294768b517e474e1)
(k 9 30 0x15d25e4f43220fe1bd612345194b57c58a56a784f46d94557cb52da29ca89ae049a5e256ada9e4fc588db15629c76a621ae1ae48a6623a3e89f92b1b60afab6379a31464f54f28a50ca487d48c11a4bc950fe5443b8b32861b65f8a7106284998ed15657811aae81bc24d5f15f4bc8d27e5b54f0c22d4539ae094a9e6b88114e50ca4a463b45b97213b48c538b110625ca299e1354bc4d45b95907d51cab8812b69598613106f16b11ca78511352624691610a0b922c8d4f44c4971060afa5659d790a1256ae8932aa2f61c4a5a9e0af2e53127c5885349f0f613e3a88113a2a24993129c29cc31b66b83d93b11650d23292938599232661bc3e88514629c5682463788349c252a193d4bc9f8b72e44b8172534a49265a8cf28436d5f0db21c096a589d07122c538ad10e36d2d12d2469d8284b55544ec052d2d5249314e2843e8ad2d5272bc24c9695518a8e825ca69066184e94b1b648c9f97e718548c315b1565f897a7e51c2a5331334ec30c1dc22cb70fe11613b2be3f92f30c9f93320c27571254388619522be20c4cc770fa4484598a12a22cb34ac22c4c4969332a22d42d57d4ad2703147f56cb593b2f6254b68a912b1dc4585f87f4cc1fc9986317f3140be628a956c459060c556cb592b09d17453c8b0ea2849d96616b2cc41a4e12a0de598832dd1d08712649ca292d2722b69793f13325e9d8a4a965ac5b9c6738e109a891234968468e231620cc31a153c13ca493b2ae52d471ae09e384e714925a2f82048b0e314ea58c328e16a5ed2f1b64ad270ad1221542ac5d14220424c850ca16a24c8d2bc1125a9491c61dc5098725e2bc234ad0b515e15a458e353d3f19e6498e47c688bb))))))
(br 118
(br 112
(k 9 25 0xc50f6534b095505148f92b08351c8f26e28c29aa28a9a6e32419418c8f19228d4126c6296e2fc40a4a4eccd1254e49f896a4e4f4569312520ca0ca5d84ac4f866a8a0da9e8ca0aaba9120af224c688313e679732462ac579361122acbf0c29451564a54925e47c9194e246bc8cb21448c7504ac6492d36a48ccaa9244842aea5b4978fa0fa19e25e4292d15e4a46595f15629cbb1224ac8f94a1122ae9e92d0ea47c529790fa2fc7102c9a90e2329752f20a9176678398b22ac9c8a09122c48f8c921455c7514a568b2841a5e4ec968af23e1763ea622d42865149b97d2765b8731022de25c5d92716e5589393e15252458d3b192678bc9993162245695923e5149598d4bc9ca4a2e2296598564b309f525450b313e166319022ae30a31ac61024e42ed37059a8a3188315c5eca59394a4b98ae92902bc7913e40929514524651392d54309c95e4a52314662a422e42b49482ea9b8de9795328e2aa27a9189f13115a909662245c8484a50ad1d4294aa8fa0fa988891551723299615a10a9495329e51c9f93326248c2ecaa8b94bc54494a7a25e5349e955594cf09f2d4d9)
(br 102
(br 109
(k 9 27 0x9b24a2ed532c61429982aaa49391045082849b159534419531395a4a485091f4ed4519428a18c65083534492462cc29a54c7715319c2986f11a1ec4490618c9993648c1363d86921c294548b725c698494a9942518909252ec4f8215390c8a5aa292124a58c494892cc9d11f2424b4d10b71462cc9298a14551c969532aa47c6f8a9a722a69b96b2da56492814292a8e4b53311f1811535b5331212debb937163266a2860d1f242aca9a13e272a996314d114468691620eeaca5610a27a5e8a4ac247c50854a5a2ce5852508d2bd231850a54844e42cd215144e4468b1554654aa93948c628615210aba429e9610b74ac4b5530a520c34d1f1534e45849ca46b2a76478509aa38c0f258411ab08652a6aa84ea9a2852d0b6a469c89693b4ac25a1e475142194aaa3e35462972053ca397526e508c5aae524968af08f063284a50971d59b16d24a4b5ad1ecaa8d28a114f13948ca594955422975052ada42b121812e22a4aba4a123284a51555244951f0ea2145643caea29e9685491f079142a489994919490ada4f8c50df09b2669293f29a5acab828c9f4ac27d5b51417a2f82f8e34b42e54f0d312e4dc27c9b98767c95853d371dca115528e4b44b5571570ee508ab92e25a5553726d531aa0a92925b8bd4ed29)
(br 113
(k 0 0 0x0)
(br 105
(k 7 14 0x524a19610a924206c448f62c210eaaa6e5083a9022c294a7616621c429362a4538714ec52a7a14223ca98c625254c6f12d08f534b281948f51c9a9790850ca4dc90ada11e0c632aaa05191e3a84d90a2ca1535954925632854c850ea9b851c652848913d26a654528652aa9493e1be2aa4f45da524cca198a13b10e50c99ac254c4f87b2b62ece7)
(br 93
(k 8 22 0x14954c5849986316611ec984daae949430ab8c6b584ccb5a52a384b89694625a28ea6896a6a292b595f2724ac93a66282a19724f896a7a1c42525052b2662f29a9431f42fc50aa64b55724e1341ec4785152929232465146958592724dc1949484789b14cb283ea72a98a30c611e4184d8e2958a78c90e25396e146284298a7820d7726cb70b71ecb5a96050a564fa861bc59c9b9270af1365b8c94cc0a727cc92b24e45f92d1292844a47d13750d474941424b4154a18752e4648aa9452669c8508b91c4a484a459972524a18590e29a8f69d80c695a524ec4a49daa650cc509d93a2762729a9727389689693a504d114d2564dcb58a7038a564dc5396e2642764194508f50c9c84ca4a3e8528af92b2524f8a688f20ca11ce1326884e92928c4ecc5050a7629c4b8c52cd21)
(br 149
(k 6 19 0x652dc4793324621c5c85f93e9094107e12e9485b0f626c5b8772ae47c5e8a124e21ca309194653828a9689d11e4a43b8bd23e284a320c738df)
(k 9 21 0x12101a5211724a44b48c3b8064ae2468c6264528319469180d1214570ca3393e0c69d9360a111c4b92725a0c65089b09690226a4655c2d87728c9d8d62664382852917213e023a4649c9f0fa264690b655c194a10ee518872763d834414ea48d24ed2320c4d44086513d161525451a24dc18c8f17207b14a2f4478508c60671ec6291a27243a460a28c526a918b113211a47a42a184a43da4627243a6627ca30b59291024f8a09390c929d232660bf48c52c4d91a10e9989f28c26c8f1aa4dd2501247b1a227c508d511e519065782b691a5a04548d3924e15e929590b911ea4857a421a2999ce058d3528252d2527625a9eaa62d64eca4a8a0ba4f4ce83e91e1351f46b08f1945245252526a8fa5204fa3e44890a52b08d110624a998b91465b8df02fd4f0bd0a9a6e2bc9f16e4d857abe06fa925ba763152927a47c08716323d25224a29351422e449462c4946f2ee1ec66c8d08d5ec9b09b1ac58443a7613637c9f1aa94a462a61be53cb1a464ed5b14f15f25253425c5e92948c9b09e8c54cd5b099a823553b4b448c246142bba52362cc86a9525e42c2504b1a46a495f494ac848d2926e2829e95751c494b71234ed4b01454f5892d228a27d49252b091227a9a87d18a90814956c4ea424945ca4653cb18a9af62929d95950c0ce2154b11e29c1571024b45b27c55c55d5328e4d8204a78ce29c6aa962929d91209b1949d88f26629c7b0a4a5a38853892a4606729c278bf0f62bc4d8c625c7d12d0329364484492e09e92827c850f61a49a92d19cb708d125136235292923544b9426489b827a2f54b515230b0a520a592e2da2f4428de2287b29291a4a16148d5b0a3a4aac851d25296525351450bf0fa65462a92908a39292b6a78bd94b50c18a9188f9729d92d4e4b3))))))
(br 100
(k 9 25 0x16a0070aa1361d8409572d47126a9884dae61c608b27a215572764d4ab12f21c2ac5153b33c7d09aa629da7a4d8751f4268549061563289916a2cc4f97a0ee0f64ec2d99e23e5584d52f03ea8a678a09565e822cab50c08f5d4ab10a2d41ed4555c0cf156aaa3e4f426d4517a28a2d4458e64d49f2b4156b089993b25615294aaa2522289d9551614ac67856a520871d41a8548cf1152f5142b4114a2a5e19ea68a19562aa9d8a6af29a84f847c99a8a1b448ac24289a8aba8a989426993f2924945145845045aa3e15629ab09454ecd31455249a8504bb28e136afa4a1472965089da9a2daa298508726652d2527a16a8f9c61452629d8cf0bb525431310558b7494b08a138c5649f1270ad38d7516aab82ad3b0ab47c5090a908af12907503d8a194233c732d62864ed7b2a61421d4569315852904d8cf4a52f131644a7aaa0b22f44090a1364c4b502dc67ada9482eeb0abe11aa0a76276ab9474842dc0b7a86bb867a8e49c733260b71cc3db4e0e6188438b726223a5215644856846ac290890b121562425b93119e1a57f0568a0a42439532521a56b25e9a84b85e9290b58ae5592721c4e8b78ee17e2aca72a62ec12e21c4ea764bca98f62a6318af88308660c3d87507310a17a4c8910572842443115f4d52909b23e21c25c7314e2ecab12f039a962eeaf8971532521889d94b2249b15f2764a4ab274b712f2be67a4a6c8504468b084c5412ad5f07d4f44c4284751ec2145093e4bcd329249444a5a099859a82b08ad28e16b12e9984f496af69d91e28208e478ae13e29c6516f4d451411c8f06529d2f0584a71425ed3b0f6276cd89db164d45154b1cc1d4e334c57871a4e54c929512927384cc1369985f90e1dc2dc83494739b22bc9392d27a4d4988e31566a8df)
(br 147
(br 109
(k 0 0 0x0)
(br 105
(k 9 23 0x26e28e448a3942438bb14927c1295549f26e56852423e5188f16aaa95aa98998a326e484478870fa988a3823ca98a097aba851b165685693e23e508908b111e364bb1471212b42b41f4a354d491534c4ab16313b21c554b393e1694cc9d97e4842eaaa85d242568555332624849dae22a65d8b8a6e678a586b1c64dc27d3d10e31ce70a305d1462fd471535f45096f11e4dc2c4a4aa6174949372b4aa96b0b14c429c6b1422aa2dea3a7a0de5ac4c54727a14e50a9628e4ad212ac0360ea1aa7a2845fa76262296aa8e33145acad8ab1360a34d49493b2b49b8aaa7a29a9086b33c23c908e31352b4e755c54c958558e32565a8554ad2443589d90e1c656c5f92b28c21c588c55d45555912b0e355d3d15527a4dcb29590cf26eb584a5554ec28d5328e50473a669c8a489095d0b15553b0ad1424f8a9a62262738c532c0a38a31ecad10e948508ad4dc284e30569551762849f54c4a4a9a62162090a52a3a7a10a27a485472529889e8cb29436465aaa2d652c90890a625084885d1762de5689e9624849ca760519550da614b296962c5892126e3e8871c6a48508588751552943988516a5693154cab0aa8a14a47198a1211472849db1624247890a6e38c4396f0e34f4e705188751cc750c56c2e6999762c6b589ca7609b2ec5249f29a3145a5311491765680cf20d694c46295d2b2266a68e725a4ec65ac625a2b4489652664c4628e74e553015a4286ca7a1d59b2ec628baa8e9497f0ad31d2f)
(k 8 29 0x4894731c32cbf0f625c578a315628431d5552c41865a561c68f943266738cf27648c4f93918a2ec2ca09b0a5136a389f28ccf05692932d7114d2ac1ce65ad6292bf865a5e4e457a462ec5f4d19ce1325888d0fa224508ad24a2d4cb06599e9b88b0e72ec2ed3b15ea1855a8208917658c509961d4a389f10629c5689b52c29443a662466391f14331451c50c639562ec8f93b4ac1ce629c6908d50a30cb1322f4258a5122338970919294e42de568b924a6585c84b99635894a8e438518831bc958504569234853b1211962fe32c5e93d24217e4189148c5192b27c5547b0588ae05932c6b28e2469091f2ac136919292d22e4aa92b29c16b2849886912e2fc3e93b25e9097627248c5a85f9962eccf1ce6c8df)))
(br 92
(k 8 26 0x1552824bd512d213e9ca9e122a589b53c5a9412d24e49b8592da9e82952316a1d41b4aeaaa98898a76584a4898a6626217eaa9611312be5c5412721ac5194927a4ed2b0ae88725e5245198d0bf4ed5530a5b42fd751aa94894898865a6e52c1b5552ac598b709f2fc9d85fa5e284998e75640a8a6294a464bcc29432da58ca792b2b29a828422c2b2aa956156a096e4d467a5248c5a96347cd925a5142fc1963aa5e0bf32c992b23064a4af9752d64bcad23e11a6c9392561c65b94726212d264d119e638df)
(br 87
(k 8 27 0xb69d8830968bb272504a59491411251435fcb707c51c5da7a0ae504630bb28e62cc18a5ac613e51c1d45293528ec593d16f28c5ba82a7a425584844b5391765f9690f21cc57c8f10612552c4b56127231cc98a594f27e31d8317e29a4d49e93b18e24296a8628ea9956122a0a620414e5373445a84386399651c508625655bca093d26a5b4bda4252cb89a2165152558a72ee31d630e32c69693f0ab4e499852c908a138d4513e3149da4608f27a2eeb68585774d430ea1afe16f25a6dcbd9372969daca065584ad89fa6a9c84e53528e28c52ac62c64d452a6226eba813cab30e60c3d96d535232b2514db04f84ed371374c4db18a38c63a425045a814234429a8a28a50c6895d13e5195909f58c514b316a25c418e3484629534b411e98a661c66592347c18e998a317638c919ce3546c8df)
(br 152
(br 77
(k 9 28 0x4ec4d58127a1bc27d574a4558db12f4ecb2a565249b9a65349c817aa295516a26e0e24f9620f61f53b048962558a3963256508588448958fa2845a8674bc4f0c28de2ac6b06f28c06d17aaba9a6d9a631c5ba3e0559471854bc4ec6d8ce13e9b83792e8f88734c9a89790a2726396604c8bd1566d9a621cbf869a722dcb095912b5045353326e4ed2d1764944ec1a6a3a564dc9a82766da6e5152f051d4534c34ca50f21b6518a72d614526e6998f17e55c5186310e4ed2f09b826a8a6996625a2c269a562dc34cab52c4ac3797629a49452d3b4cc63a4209da3e6989ba5e31ccb1411460ab31c51a5a4dc2dcbb34436c36d33296918558488ab4a44a56909c89ca3e5593b25e27c5da4a16313e8f94717628c95892a8250807320cab28e4e54b0ce27c11a9b94223c4ec09e469425d89d16631d211371421560a310e5b9424e51f054cb72724bd1f4949daaa24217692890ac6139495692520b71964a48352c4f92b2aa5f823521027cb74845595352c25e9097e5a4a09552d429a9b9530bb2569d8c71566989485988d27427415d292fc2fc731291224bc54d391944a4a701f9372fcab04ac631565f937485233644ec28d23090a766999e2566a8df)
(br 82
(k 8 21 0x2c660c4c9572665da6e25ea591f1434b46786da461b6518d10d131d210d139c4acd509132c9482841dd2527a5b84f92b1a20ee5da4248c2ac3e9962d4638e73646f8484504a10a5942948485471f42c5534ac679371ce0874ac90a761421c427690850a9654c832521292fc132908bd14e33ca11965d81ac51a422649e8b12524889493d2ca514908c74ac534a2850a52a3a5e0ca0d625a4893b2ac4bc359ce106518b108f1ec4fa3e12b2844ac8f4cc1ec5d93327634e5092d1960ca958ab314d3)
(k 9 23 0x25e25d37284558a717e1426289b9669085199613713e4bc4b82dd370a115622463a822c228c112a08964f4b347c9d8e72445a8bf2426c8cf1aa37c57cb59470a3162a982ecc1a869b95b2422aa0d25d84b0b24b8cb27a29c478bb1022fc672729d8db09f2aaa589ba66143276438bb2669484dd210b313e9e851cb1a7a32ca58ce1ac5f93917636c73058a6e13b21c9b9570d65152926612e518a19b6484910a293b26e36d532b652ca184ca669684589085fc8b26ea595327c3587b04f912658a595b2c69c85892126e9d858452545484538851772c64ec5098a5d8a58b19374844f8c193717629cb0a862c627d5313b2b69c922176286db883292a385d8a128a63462a5297852c4d45aabe4f8b128a10a4d45aa5e14551d2112f31c0c757c53d294bd531211f429c285294ec252538a3a4232c514aa885284ab0c0a5221c1569695d4f4588aea5e628a295f2ca314db4ac11e29c551420de5549e89793b51c4bce70832769c8599211647d12f4ac13b54c5888d1425049088f4acab0ab36c4f8a584b8e71be196b38ab58c2ac4dc370961ec948df22c1622ad2b2a62a6b3aee25628c35897a96484a106511e2043d851a522f425c9b95639c5f1371ce1ce4092911e9d8db24425e2042d48d17a3782f4b118a4bc5088f1374849f16518a5553b12f16127c7b13908f264e713b36c690948a6a423149f09f1bc408908f613e73814e978cb18e4c88f1ce2782e8cb2f432c1c4628ba13290a7a0a71be32c5d27227aa595625237c7386725e3584f8ab36c7347cd30598599562ce4f450a521f473922514968bf24236c628d519e37d23052cab25a2ec408d513a27c5385584b4ab2dd210d94dc7392248c6587398e2fcd1)))
(br 157
(br 111
(k 0 0 0x0)
(br 105
(k 9 21 0x4d41ec2d65598a39c528cf122909332722ad472c6514286bb8e74dc6597f282554a6850a522869a871a6629e9c90e2c22ee1ec4386328e5053719e19e948672724ccbf1451451964849ea6e2ec9c8514c50c54dd351494ccb101d4ab31428a62a420c5584a69572a69b86294213c2e9432524cd2d13714e4f40caa2965314ad933090a8a54c9e99e5341bc5145143d8a714531521634524a5afe2c2a68bfa7a2f44844189b2e6678e72b459539090ac60e758c8328653d2d1394a414914ea282b5494dd2105f8a7aba3da520b34a4479374f42cc4f4b08ca264a998a2722829099e5da5e0cb2ac9785589485489123c870b228a28a9e88526a3e912122aa8ab82783ea8254cab2aa2fc2acb12b41561d45a8b0a6e38c2ad45484484bf1372b44bd2926a16321d552ae5089e8564871625589b97e15621ce31374bcc54ac484a294b2ae5a4949332be554969b611e39c9494507f2ac678081252b38de4ac2c63783aa424b81bcad52d2f0a72ac3b8979634dc52d470a4823ca52fe9794b28e5696517f28eb08569692821f57105a5212b49ba7a4e44e4851ec5149b94b052906909412727389e55425e5843a84b99e19eaa95a2646284a4cf2aa508b51962aa204a709939c50c5492b0a5aaa0fa65a7a558ba0a54bc29ca389707b2245a955204c5840ade0972a6aa956097554c505747f5544ba6e588b08aa9626b4a9847aee28ea196736d1f)
(k 9 27 0x8317e4d959266929290558b325e4daaa1d4a3858d2326a959b205b9366c9752ba22c910d92ec26e505252524ad5714b54404a56726ca38d51569192f1226c96f2ae2ed3927e05896e6c8bb2d2574ab95127e5294525a1fc8f85296111e165294a5827e9783fa96528e61421ccbb09b9762fd734bc9f94711e419430bf4ccdb14e16305da7a4ba6e2d4a184a54126e5089782ec97294db0bf4fc26d4b05f9b25045da665b85d8f617e16e51c5394214a3588f05da7a9b8529b614ab982b4d950c2ec7d2ac2b451492899a9228436cad4bca38bb2cc32a6c84ccdb04b9b65594a1563e96b0a74e4a1a461b611e36ca093724a16536d4b0fe4bc9b0bf4fc2352b21c17b4dc832464cc17e4dd2f26c43852abe6789692b14e22ca5825aa5a5e4d93316613f36d2301a4284679434dc5394a4952f1664ccbb2824889793f28258c998b347c2fc16e5594a2441354b48f2ecd10a59b61563b9732464b4c51ce136718918d112222ca58e332d21)))
(br 162
(k 9 27 0x4dcad93f252508b997e26e2525d93f28695894a5a0a5a5a2ca559168f8979466d9231551ce6393900afa965ad2f4e48715a524a392b17a7389b4cc48c9c96325236c9f8a58db4bc8f89b25a65813f32d4923e908a90cb50ca98bb266678d51a21960ab55cac9734ac315351b62e6ad94a36cb5a56294b59560ca3d86d90e2ee9e9953062f4af84ac3148d55c5ea52a5865836d4b31e2145e9730bd4f52b0d62c43d93554c052565194c527a0c54ad2952c0ee524c5196aa8db2d24f8cf1ce2962ec7193d1620bba96439962b2958a1a6a286af8cf1ce9b9411430a136c658cf1ce505210156909774ac14236c732da26c7195b2a694aae2f4b194f2824d452d391ce4dd470558bf2a66284acb88bb2c66284ad715849092952c13ea59772c69b95f28e39c6d9434b42924b56119e39d3329a0469ab12954cbb27222c4399f0a08f639d87634ab89c9361533563d88b176bf82ed432feb5894a8e1764f42ecc558c18ea793d29218e4d896976998b18b1aba4e45d996053b063064ba42584b1896a6e55c629651ce096af24f8e7176cb89ba724cc9494752c1764a54b27a292b98bd28295a5e29a314558cb1ce33c97872c2a4b79395dd433161cc94941196bd84bd7b1424d9470a68c517a3784d8f615a1bc6294a12f3962582f49b31619351ca693758cb8b0618a284a50731ec9f14714655862a522c651cc9aaa2864bca69ce33d4b0a394a5542ad43266146738cf56c27c3a81bd9302093e3ab6625e5e8c58c52ad2b06295529233c7394651c359412c62929693312b2fe58c25ccb28e9e8678e753414752cad3562e69e85e93d4ac658c519e39d2f54c54c594a99672eea692b2726b44e55509b09b2864fa526da3e698df)
(br 145
(k 3 6 0x139274cb26e23cb0933)
(br 167
(k 8 20 0xa597e08738cad14b2cc4accb31c9f852ca08e331c688d525c5d8588b38a7176524bc89b166978a397e2569694b1424f41cc8d102594b3a5e33c738ab0469694dd4726a4f4a68b0a8609733cc595926a51c5d9374cc71a4202849594a5cd2f694568568528528ad19e5b4bb2569793d2e2c29352ae555290a592d4dc259631764acab85545547b25e0ca9c8aba560fe5d8cda42a5896aa6948518438ee294428a12ac54c2852950c4ac2fc6938cc50a5a5612931557292594a984d9565a4aa92d36cd3)
(br 82
(k 9 28 0x38c568cb0ce25a4889f1062ac5d80cb21c398bb28e39c5ad634dc4da9638ca989ba6656c25232cc50d62c45845f86b2669b9652ba4b490a86534485410b0a424dd3d14309b2041774dd2113d4a5471372b62c25245253326d8d1615fc04b2ec65aee56c2fc3da9618c2855303795a14ea18bf13e19819e51c9b13c458911764844f8c50c552db30d63982b4a185da6e19e4d8910e6286bbb1a2f826e5092951c8713728624296852d2d31463ac69787381bc11c31c731ed2f1ce2ac28c559965682b4628de33c3d8e720c1361bcb188b29629c52ca34bc55a8e096a9615a9b92913c4f4b18b093751c73a864cd210cb24433c7387b12912f51ca109132c4d8d618a5884a42c48b0e65689487312c2049b14e32c32cc51424fa3e6985584f8c71362fc484a494762c26d2f0c717e3995a04b48411c6b2aa5089498a18e738d11b626e909412aa2ba9493d17a6992d04fa42cf96f24a28c2b6a592d28e6593f1294cc8f8d531631c688db1be43813e17a9e9550712acad10e15621ca106590e38cc534d810b082598a11f314538a111e10a5f93e4dc52c6290e18a968508872ac2824dd492ca4f52134c9f86998e15a4a4d924a38c6a8d11b6bb847d2f2c2156629330cb38ca892118e37c6a8d90d32aa3646f8d52c2a08d11b653492ac695897865a423456d)
(br 77
(k 8 17 0x12912113e0664c89095a4a43588f0fa55a7a22c0ca4f84fa4250a5610a5e8b12425688f0772ac162568a35243e8908b52851f129054c9f1969e95b1290a154cbf85886b0faaa84b996a5a3e5ac57135089256558de0a9a9a8f92905fa5250a6605695664c50a3e3d84d45a895a8e4a4892aa1554aca494212927d3321c2f44284384293e4a4a11531292153d06515421ca99372d42147d09b96a54c3d8812525693518e97856851a7a08347c94a5e25e9c9371c64d45d92133c28e2ac54d290ce4ac54ca38ee8f85ea6a4ccdb)
(br 72
(k 8 26 0x62d554bce31124dc658ab28618e958bb18a146688d51211962ed4b0f639c67a6e204478ab1c656ca98aaa725049a85d0d628c27232c28e43a6e57d4b2a633c5595b09c8cb314a98ab15a225430851744dc6b4a44a4db08128615a4f44b5390cb314a3a6e0c54dca993927a5056113918a6341d4a5a8e0ca31443b0a94a5e0bb2aa2f96f0965049e92d27225271c8706525e909b33169982856125a32c4485090a1f40fa225754f44846daca09f36cb6a6a2b42ac2849f2d421c5687d55426e25e4f8ca62cb195316236cc54ac1ec4bc4bd4312cb38cb8ad54c2862594612b12d210a314718a28c73896c58478e712f54cb78cf1471ce55ac615a06e629620cb22456856aaa156508c50a118a4843158b1624f8cf12139c5f05f1475dcdb07d13d1ac908c519e2967383592118aac8559b624214e484ab1b6bb86785389f17435a5e0cf484358ab58c7347cd3)
(br 67
(k 8 19 0x4aca18a32661294e473a724bc51d7b2965bccfa865fc1969bae203fa86328bb8ae51d550b59554dd6314b33e58c9cab62527187192f2b627c9c8314a92b652d214cc2242d497abe51c0e65aac22149a842a521965d49aa7a25227d5515f2423e8156a4ac21c6215391554a438ccb25e25a32c71a6e16a64c718a318cc54acd309ca5e25e25e25eaaa9620ce315632c6982aa979ce13a2f4a485195a234e316e2ac65ab250c32d2b19e2c2a398e0bd10a4b4ab11e4cc4ad2936c242a392f2525c44d55526647c9293915a6c8df)
(br 62
(k 8 18 0x9587198e5dc32d630e31a2968bb26647caa89698a4d447d210b2558831760c52b49e92b4bc4acdb18e39c678478a15ec47ccb176a99830aba3e3654b0c7296ad86797e4846d8e305386b2ac278bf2421566d862a5e958e628e095939524604ad11e55a3e4cc17c554b11c66282f9212d64cc259471b63d88f99e28e73b161b6157484a688525a284398bd27aaa8a324236c55d2b12d2de4e5812b623d1f2ac50ce719e26e33d2f0908b79531434ad1f26a4dcab07b4bc718cf18e39c5f0c71ce33c6d8959432ac4dce30dd771371212ac4844b4c528e448a10bd4f42b55528e28454c752565946295631d1f0ab242319330c298a9789093925e4dce711f25e678db58cd3)
(br 57
(k 9 25 0x655210cb4bc9e98115a4d57f26e51cc19731164e45d864d1f0e732c3da9638c2ad5b06b4ac112a389f12918e27c478971ec4582cc4f52c51cbb13932c27c62a561522646b4bc176a58284cb8bb1565259551c2d44bd6d4ac25e958cf352ad8e34841574a51f12e6d9a618e05a9350ab2b4414842ac584ad0f65545d2a6242448c51ce33c14228e47a566d9a64bd8b08f94329a4d49f0b317625c1429493e0a713c6f2965252f09594b04b95729abaa5e51c4dd491d4b293512b4f4594568e215612b2ac4789e44a421ac6287199e1532568f9b6bb8658ab16e27c9991f18e25e08d2c24f49f48431c4f031a42558c511f156738a38d6242679a636d6304ca5647c998c70979b30f639c5589e62c1421ec4f053a5e314c58ea22d1f050a5e1bc234ad13e554558c55dc2d40b65698516a5584f8b526e1ed2f2ca4d427ce712b36c62a4225e1168f9772529e9a60e71352b42b4948c70ad29d2f34c718559962cca495506591f34c718b34f45b8c51a22e84c84b8e7196558d516e494688db13e35ab225627c8f825d4b31c99b3e2520484ad4aca493d34c4a52f27c628c71be38c658db24a1d4679331aa2dc5597e1e431ca3)
(k 9 22 0x418e31962cc9798e2ec0ab17ccb18e4cc9a92d58c4bc0be9e8a35dc32c8f8ab0be15625ac6698ca823e484a587b27cad0c54e44bca11ce3160f65699e23e6d8cf97615f15526a9493e36d2b34c31c7181955508fa52b392b11f25c50c9093e36d2b0db15cb393312947c7394762c33c978e72044ace318e698961c632c968bb32ad489588faa633c4acdb0e312c26e2f84fa565f82f9391b62eca397f0db2524bcc194d18a95b7a15a12c4a55527236d95034c6caaa32c7188f9b62f8699760b79a64f8db18a9597f0c74e59f352e3863838c36c328cf28e2c4638e334d8b04ac719a637d8b2fc4b352d982c226a4fa9255456c4852b01b91f4aca1a5e52c23c7b16754cad0971372524f9550f6256a98be12b26e4f8990c2a52a19531620de7198a25e678e708f36cd35dc0b532d210c713731454c31447d534dc478629124f8978960b5484628c60c554ca3825066104278569462fc90a9212f22c5f899a421accf04f82b97e4853717a242678e328418e2052f39cd31b6b186389089aa5226a9784d45d1392aa0bb525372fca98329460be5898a14626a9791e23e7389798e6985e9c637c6c8d1062a526d8d556469))))))))))))))))))
(br 112
(br 98
(br 117
(k 7 19 0xb0966c2858a925acab95e2ec53c5896e0f23189c9471b4234518ee20427451a5e968a9857a725e44ea5227208d16e51a5a14e2943e88d0da58aba022c8d126164af0da51ca308125a1b479037aba5fc9f92f23e2143b8468fe134950fa1465684a94e9282ec49881494cd1aa16216295947141334cf)
(br 108
(k 6 16 0x90aa62729b8a7abe27c93a7ab084e8ca2c2574b935c719571661372ec5396125c4852925e14e14e4f8d732c738d5)
(br 144
(br 113
(k 6 10 0x5f97728ca792e4e4b995a9397e498a783ca4e2ecb196e09d16226d5d15a428499434742b4418b7a3a12e2d8854ec2fc4fc5da4a2dd1f12f05f2fce7)
(k 9 24 0x7b13e4b846a4e4e4668ad95a23a292b28daa5a272aa89f93932e4ec15eac93f1fc9ea4a25a4bc25d3d47c4b49e8a49952e22a24fc53d6b0f2c48aaa7248cacaae65c4949cb1a0ae5257914927a27abc93924a9d86453d07f52565052a5a5549c8ac91a2b51f5142aa3349e8ad08d55c55d1d23e5954525a0c6978d09533321ed2556c8114615b0af24e599434bc9e84b4ad96752c50c9693d282545730b75945255d47429c8ea7227a2469caf6126bf8bfa7e28a47c96ac6948a495328616e14aa48c696f234ae9291890a35253d1592b45fcab94331a978a0859a5e8fa8a18547c47ca9a7a0174594f5a52aa2e54918f5753913d1492aa49c515932829c8c99534bcb1aca102524cd093a922b614356d492a6ab9371851855252914964c50c2bd2962456c2bd5519f26ea4ad604891a418b32bc6f0c62e44f8990632142bcb70f230654d574bc55c505492529e854c428b595e64c5acb3146978b71264f5650b9185594a0a728e85984b0910c2a52524b5b06409590b364c528b708318c6349485fa9227ec594f54c1dca314523e05144f2044e8cd146a897514547caea921e4acaae08d1bc318a30af2cc136b8856c9315ec29652b2ab85acb327cb90a2b129ea5a2ca0b2ad60a5524b29392fcac91a27a9b88f8a9aca3c82284dc895643ca5a28a6690225a25c1022bc8d26c4b46d15525a28c5dc9b5745387d2e41dc408892b5252ec0976354513b2525682722a29ba96a798b1714ec27e51ade13e1ec488a322c13cc197629d3d14533462c25227c6f2ea594a5a9e4ec53899027aaa29d594b42ec2448d13e0a54b452c8d5c49c8a5929176102449392b46695e6589c9250af14b28c474bb4dc2ca9bb3213f56ca5aa613752c5daa224a938ad97929e4e41dd255bcd71430b94b4b29890fa54c5545c9890722249d11d2825243e932564475370b95e4544aa858d434dd5d0890831764749911d5249ba7a47ce7))
(k 6 14 0x4c8595255e52f19e58c2042ed1d4945149b89b99ea1a9213a51896996145474928969492565e4aa925595391c6668515492aa5051d25a494bc99a194b0a4e2e4ac929))))
(br 94
(k 9 27 0xcd1622245d99a2c49292e4d9652b64a49e8d9024c9b23c3d86f34c08f2ecb38ab0cd12e619365749593347450492a420bb2662ac9b1dc26c9524e1a659809512b4bc4dc894f44f561292699310ad25a618d547c08f34d1f25a51527026c2662c53b2b4d31568f869a4e928588c31762251d27c03c9aa8f92d2cc8e9d60c313d0494559124cc97089274698bb4848e9470953ac9f47c3b99601bc9294523e4cd4925654cbb1266689515a25a5246a92325e5843549294351d5529a4eca292d54c33527256574b295b30c9e92916609f49c569452a630c918379454f4588558a09868f9332764a42762ac22c9f47c9792d32c4bc93a3a908909b212724c5591d15a7594e1b224a539c609b4747183343354512523e9094e5f429d3d1b25845592909506f494e312713d47cad30c7595e1252ec96826e27a8f871484a294725e4c4949764b4a704283348926c2a9450ea4f4bb0b28e8918a7254254b312d34c7196e37c37ce7)
(br 144
(br 102
(k 7 15 0x10255c204b7047a8a6188315634c504a912532c12f2b4134ab56c5789797e2dcbb13b0ab8d34ed65155169594ad13b2fc1695945fa5e50cabaa63788515a2244a89d8276c992656aca15aa18a495726c34cbf1654bd410772860de2ee50c931925692f17e26d1d19528a30c9289daae4ac495530a4a864ed1d0a704e94a2dc9b0ab9362b4bb0f62762dd8318697ade6781dc14aa48a91324d8851120d63683b95a6788f23e588e3)
(br 142
(k 8 20 0x25449d3d34d3729a4e4978af13327a658408ada621025c8aa9626b8df04f4cb4dc4f45592f274a88a89725bce7058c892f6a18b12ca4f448d2f0a1adea789195528a2dc234214a914510a594a98b127a4ba6e12325c2b4ad8970a19232bd6f1535953725613725d6317b0f6338578ad1cc951312566b82c45789d30656d232ca2469593d2fa4586d44e85796291a5eab82745ba8a1c44685b85ca462fc658ab94f2b455d2b13735c292ad9292de2dd2f214bb01555715eaa83508a2aa3b88b0da058aba112549510e69192618c1b7555231dc4dc57afaab9430930549260ee4b87355ca6b1e25e9d8cb2545d85558f1692aaa68abafe48c332aaa6e4ec658aba8605f96e53d654bc554274a8972224948cdad20f2234995d46b90a998a29a6678e3)
(br 146
(k 8 21 0x5b84f8c18de15a5c8408bb4cc479454bc558c315116e4989b9512c412f56c4f97637c9b895504544e71271ce9e8938a98d74cc5c94512b4dcb2a7606b0ac93e24c5289d91a5546495a12f294bf34c27c598d327c399371fc498c9176294478648a51564bca732c15a4f89b8f60e6538ab2bc6f8b709313e2fc408b91565a9411ce8f89b89b8294bea6eb1864d3f24c4589718f50c969495046989baa6256a689fa661331620de60c6989314112c96912568578d35c40946708329410215a4988d4fc5885e4a9292528d327c4fc69a5611264a762ca6b8df04fd6554ca182e5a91532865d850cbb6644ed790b2976ab8a49992ca5e53f5bc6f8ab92d05d9022c57716e292418891ae4ec294ad4cc14a9688d34d2f33c2d4e3)
(br 150
(k 8 22 0x949511c62e45895a2249594927a4c45645a8a52aa2e434c5fa9a55cb58ab47c618194cb14a52498897986578176d09022a2274409410dab594914948c27c9784dc8d15510227d2f26c20c4f94e32c2346d1311236a46a52f0b25685254517e50c266aaa5e0814bd6553c6509d02697e13a13a5c8991124d97632c5385909d19614e4584d8da4184e93e24615d5f53b25e157595410b92345ac65859114ad21429eca8aaa6e9498528a60d4313f48cb892b2ca4eca089d93f15a2ec54d230835055704192e34c17cbb5ac20c26d3309f5c4bd95727e2b469853d6504daca2c9771721362ca3bb662eebf8af1962b4bb4bca533c0a71944a4b927a4c43887d2942ec5a93a5348f96e0891dc33c9f1161120ad4bc8b2ec6c9ae286738df)
(br 143
(k 0 0 0x0)
(br 111
(k 0 0 0x0)
(br 90
(k 5 13 0x18639cad92325e5444994d04a9ae589551c65149493d)
(br 147
(k 5 13 0x2e4b15445389514a17239ca692f364545450fa2342ecad26638c9493d)
(br 115
(k 6 12 0x2753d1232ec2ad6f3224e865102504aa97635c959552464eca0afa27ac589c9722da564918af282575374cc2bce3)
(k 9 27 0x364172294d92b64dc5049c92b0b94dd5514e4fc9793a4c41045c8204b9134bb0951762e898898976574388a51b44ec32cab837a46116498b11865d8952ca5689d8970d32c6ab9751575ac2ae578d927aa184a97e192998a184aace2665b8a08b1856aaa588554bb23415aa097208d2ec254b12fc2352b55d2305f5331922bcab96b50427cb7827d4d1b755d330ad24cc692b18634c4ccc94ec2ca3244b8af15a5545da9a55d531511572da29ea89452ec4ed6f157196cb856a7a14555d2b17f61c58c95858cad2a6aa8569551863388b14a538c948d3f12312b4ec4ad5513e2666494f1575dc5b899a82af84ed8514f13302fd654cd3f0ce3257716565c25ca70c92dc2ca9f8c95bd4d19527618d5253f2cab3853d2b16e48ca18c92feaf8a193355463cb289f5d45356b0bb32d290bb0b79762529f85d92e4d99728a6145684a8468bb26c538a893b2b44a4a52bc0aa11a5695d50448cbfb12282c780ee578a092691ae20ad14a5d89194920c25c5d8af16e5c8b8989316c7b362c614a2b4cba4620d7d0c195ab282b58928234d5f056a46295530b8b2e48ca28a512358c294d34ec11a9187f27a4cc698b12ca2caa9a56ab8b784fd57504af95327a34c25cb193d2569d9650bb4a56b07b37265a6e04d2942544cd67524a094330ec68bf26e65cd3899a9e55c5253f0d92b655d7709551429c675543682d64f94e26c6593a09b2045f8a524646829c294bf29e4dc6993ebf89f96b0a72bc54d5714a1b291852a6e2ca5b8d34ac136a282f8b714922ca51120a21e45885c91a2ae4d8d98830a5684b584b594478890a51722049d09d2dc85040936136ab8b72bc6c8cb2ec3644a4c28aba9a4c42954516b504baa76129294332aa48c10ac289d89494ab29752aa53c112b7a8a48c61ace56a5e16f5344dc6258309758c0d2bc8b148c6caae2de32d2f35ccf))))))))))
(br 149
(k 9 28 0x9d824d471b26b8b09552622e4d715e2dcd699d0e325a5a9332a2575250d9534a285682b4d727c578b70f64c455a7a186186928fa12635c558af1864682d53b26238ca294d1864a86b93a16e05ba8e718d729a1dc579414945c9310f62aca513b355271471d638c6b8d54bc4fc5b8758ad31e604b996515e4e46c89d4bd291be053b22494b18538428bda5e5f877162b29371372665155712f2ca9e9a60bf34c931372669686992f2eca893f12a0a74bc3c8a8853a524a8569626142529797235429cd73645789d93d13b2fc589373accf1ce0eb28a2ae6c92f33c9c8a3a5a2d413d4dc5c9b233ca392d28a6b8d516e39c5f8df48c1594b4ad18627c3c92f16e2545a8e704a9a64a44a53d1562e4738df3541be6a92d2fd1f09b9d62fcb188b25e28c578bb2964b49382c55505549325e6a8bb1c64ccb28854949d89f0930e329224c952d40fa24e35c5b91f254b54f414e1534bd4747c4bd5709f49c9b84989f35cad11f30c6449799e698df47413b25ab784ed6f25e4954133c2629781a450d3125e678bb0932b5412a60a95052d2b24e4a482b5414956529a25a28261a3e38ccd)
(br 159
(k 8 26 0x1a62cc28e599862ac489aa1a6568758d32fc30c5f85f94a9683acad16a16a6195e37c4e415954d3d30a5b45c92a504619ae0979525852d1564c438c56a8a25e928c329a6682c4919362e413d48c9293113d11a1a57525a32c618e319c58a8e13b3ac6997e1b237d2f04989910a2a44d8ab51c528b1164b19772ea53c9d923364364b2a5e09da526c8a72ae58858b0a13d3655514a5149b92525a5045f8d31be56851d252ca4cc18c7195b1414cd2d0934dca18699334ec09b62c2043b9764ec2b49693b1fc57a6638c698c34bccd14112a5549e9530d94ec0df1ed5503b94a4d8ab17e1b24a88f4bc4cc6593b2de51d251314dc919922a26b99e0d3494364658d30eb27a4a4978d359c2c434d3b27a1b29492f1923b8b48eb1a65389e8cb033a767592f51ccf26e1a62ec4ea4e17e5a8699ae37c1d692856a8215a4952947c4f44a46193d254978b11ae37c5f9aa4f8e7)
(br 89
(k 8 23 0x16a49459c275292ba09f49c539512964dc9992f2e257494a7a51498869a4a6a86a91a2b425a2d4d31592c42b49514e32c719571762dc6a8e717e2bc1264f8bf15a4b4eb1bea994715a55c4e8971962ac718c316ea98aa9aa2fcae93925a2bc739671d637c93a3a051cd347c6c86315624c9492312e25e618e32d45783d97e39c6f84e86d08f98623e4a491906ba84a9451ce2dc6face08fa6249c952522e8498e719c0d323493aaa246b1894abaac8aaa961863ac6f9274f434d2f17e23e494618e725e2fc9f12524e37d1d35549)
(br 164
(k 9 30 0x25e6c8eb33c9384a8d52e46f8e712f0e32544296e1be49c8f89b196254a50cf2fc358a30cf1aa47c4d8699c64b41a693a4a32c5f9221d64e92515e4dca291f27a49c6f92a13d51c8fae2564a581864aa8e6a92f1460eb0fa1b44e88f33c8f8851c62aa6a9620eb2e49292d0cf1a6588678b129c234af23e49c6f8e716e28d630cf26e1746a8df16e39c38c678df1cea3867a961c633d5506999e4946b25e28ca511f24e28c4a8699c64b449d251964890604ca5a48c1a6978bf2664c49492326c5142e93a0a54bcb908d1a62745f90a0af26cb1196678e724e47c1d6678df23e929761aa3a82ea59c494bf4cc3593d2be50c14a69a5e678679aa4dc5b8df1ce49c8f93e0a714648c38cb120c29c5b8e71be19d4725e4f430c918e728a4c49493d2545f89113e5a892a720d933c6f9920b72d43f95d12e28c578bb29655ca89452722e4738df1162243a87d11a2744092d23e27c6aa3a04b44cc975842551d0d61d6a393b1dc14e4288e8b9a5e368a9a761265792d12f162294928b792525a1f43791d1644a81a88512a2942d8418ae4c84a9923b93609a10a5285b91210a4a84a8c20852ac25e2c94a25c49895095224772fc7199e097aaa0614b4a51c65149b0fa49c9285e46325a34c498e30e21f49c9272621d4bf11e13a2bc9894529a4e44992514649c9523a32c8123e66825a4dca3927294d323a14a758df1ce037c7d294a087b13e11a2e4654943a88512a5b49689316229c4491d13a8f84a8df19e1d619e698df1ce5386f9726a899899a8a4b4588505651650b6aaa4b5332622ca928ca136494350635140655049b063204a50649362fc9527667829c950bf47c12a679122c51d334a9)
(br 143
(k 3 3 0x9f354668a9)
(br 169
(k 7 22 0xd31474949e8ad23a4b49784f4d31572ae2ec4b94a48ca3a5a978bb15a14a2e8b710224cd30f29995105694f34c539432661e491947514578950950ad4bc9184aaae53c6a9b22464ec2ae4d92a758759c60d52ae6c8eb2e4cf0cf35c29e6791d1aa35cbf1430a74ec5f89528a25aa08a0a6e282928a0a8e2aa2ca9b8aaa765145c5251928e8e33346f8e7)
(br 84
(br 184
(k 1 0 0xd3)
(br 174
(k 5 13 0x33c3ac9517e4bc9c92d04d88d33cd34bca291d2724cc7594717e569271ae39c6a8df)
(br 179
(k 7 18 0xb09d619a9683ad414dc34d3b1be324bc83553325a37d291431a63ac968b91be3244dca8a529299e19e668d31be969250df2bccf2aa20c4f8c915e35d3b0d3214658719332524a8b923a5452f1ce4e44749293925a91927)
(br 189
(k 7 19 0x15a126538758df25448c670932dc1549712d0eb475451372946a8d72824d92f0cd4744489b92f2544bc554cd12a5686fa460b65f89799612a648d71dc3ac66a8e0eb19a3551d17637c6b91607726eab8294cd4b434d290df48c4b46b91d1262ae48c96aaa0aaa28d51a44cc7590a2a2658c60cd4c4968eb16534c718a28df48c25e699514a44f33c7389f)
(br 194
(k 7 19 0x5141dd2503b8eb47492a6e1a69d8a783ba6e96856aaa2953b11a594af9470c6354a084dccd1ae9289b93d2ea3acb4a3ac78758a79a64f8e30eb1be94823ad19a62bc3f8a32d23346f8eb36e1dca89394bc19a3ac6f99e4e437d291ce45927)
(br 204
(k 7 13 0x1252c297933246a09964eca792f4c4a386fa8a4a44bc8e8b10952fc668d722c3ad510631be1a637cab9414bc6b866a8e1d69d8568d72ca9bb460771a64755727648c9495117517e12a34c6f8ee99851c6fa4a5a4989232525447589ec78325331d637c9f1370d3354e3)
(br 214
(k 6 19 0x25a4ec2789db464f4cd23a2bc5d9451d632543252678cd2624758f2a24f47593925a4cd5711648c2dc334a70ad23ad18970ad1dc64a5e27c33c63c8b39627d4f1be35c73927)
(br 219
(k 8 20 0x94a5e55c48c4c55750437d470d34dca882fc5893e4e58f03293635c5f8d51c62789788512f19aa284f94a35471ac213e4ec9b866a5a4bc37d232524c5550194b299e35c9d0d31be5287511a2466a875a3a9e8a893925e3463343ad1d22c9505293e2145d88b16e37c51c9697e2bc658d709519a3544594e92825a4a49e871a761a6a78758cd2ea9b8cb33c6f89e9aa35c97b1e3b812aaa9611dc4f8850cd4949199e26e27c578eb53ca392f63c6b8df1165686f97239c93863)
(k 9 28 0x13413e9995125a55c51cb10b13344b91d63c458851aa01eccd1dc4e8c963ca289f1aa214a714714e05daae3b89f14f29491b1e5f81dc75a3a4ec9192f0960eb09ec7a8e4a4338c925437c9799635c2ece3037ca38b5aae0eca7b1e27c34c2d6c799a9b99e0d319a2549296528a678df1ae9d827c698965642e86f11a3243aa5e19e91815734d550b2a6e9283ba5a5144283b92a6792325e3d9271ce22cad13725e2863b94529e4ec37c34d574f463c6fa8e31e37c758731555156f13d1550df51d2d12f51463d7918f0ee4bc69aca1be3ad6f09c3ac4dcd327c37d291c631e13c4592f2c64b5512721d634c6693d15530632ca18bb19251c499251dccf19a2ac91a6e354458df25e0cf1962b52f13e51c9b8df09716e55cc797e35c3b819e4ec1991648c3d84e24c9568c73a6649c4744dc66b1e27c16515453d3d63ca289507b4bcad0ad23c4bc1dd4f1925f89b99635c71876ea86f9720c999a34c1dd331926792329622ca78df1ae25a2ae3344a9a63ac6b94b4dc7392f27226627c668eb1be1a69b8e70eed184f24ee58b18811ae27ca38df0d728e4e93711d25a23a6992312513e594aaa66c7868d33324276b09372ca4bd790a2a464bc3ad1d5a434d291c60bb1ae27c35d572862746f9370eb09e55c27c48d574b45a4998df0df4b46b834c3d25248c648bb4dc7763ccf0ec33433cd31be3ac9788b13e3124c49191d3025e4b492f19f25e2fd291165653329619e27c33c4fa5e37c6b8e728e1a69b87768c2792772c9cb8226e4bc1d613349426675a3a4f423cd363c9799eab86791631e4dc9f05f16d63c988ad1ae1aead851c3d89f68c2287529c1aed1b8220c5c9370cf1be5845ba522825652524649c8ea5a0d31d62624cccd16525a4f99e498cb27639c63)))))))))
(br 79
(k 8 26 0x4cc2fc539a63aca18df06943894d17e2752d4bc928b512f51c33cd516e49c6b8df1ced18a792f28a51c579511753ac6f8d90eb4c425e6c8d529e4dca592523a2d4a28df4a44a4310d549c4a4810d31473ac6f8da4e59913d13b12e2661aa6ca8e1333649d91d2c61b45d92525a2bca7a8635ccf26e37c7392f63c2c45f85f91a28e4e89e95e0d29a696a5e2545b8b51ae3546f8e70d549c8eb0a1be39d7b097a664b4cf869b1a5a4b19472a22bc474929d637d670475471474a42526ca5e6782152f4b4514578b12864b499a4a1b26a93716a2dc6b8df24e39d5d1450d3494b78d96943894d13a1b2538754b434cb5ace28a1d496aba35c5b8950254eb4954704952f16e9995d57c5a94f1aa4746f8e706999e9b93926249d71)
(br 74
(k 7 19 0x38d2717206f35c9c8bf2da5052328a2dc948cd1aa47418f2d46a8ad15e9392325e929311862664c5470ad4bc649b213325e6caf60931626c84f0ce5046d0949b24c49291d1ae53d630354d91165049191d24aa3aa229a5449e94124a35c8eaae2bc9b87f28a25e55c55d1d06f10a0ee4d8c350419c30d432bc0eec7a7626e286bd821a4a26299926668474ab92527a9b93b053a3a4ec918cb13b2fc418b914a23458a8e53ceb1be678e7)
(br 69
(k 6 17 0x354d534d2f4f475a8e4741aa948a39c6588758f20d3234bf33c5a8cd1be35c9384bc6f897a8e2fc6b8cd33d250364758cb2752f24a37c6b9270ea334890d919a37c938d74c4568e7)
(br 64
(k 9 22 0x7725e35c2e492b3213d33ccc8b523a0c69b92f1aa2bc6b8771ce37da30cf12f3ac6f834d3d2964bc51b6ec285a8d52624f4928ad0c92ae1646a88315a6789e8cf2726b8df1ce1aa4943b9854bd8f09b936468bb51442a5e1d65287919235c12f34d2d2b448cd533c938b524a4746f8e75ec53c1a6568a54bc25e294d948c9892516a37c6a8e724e47571052a5e3247189795a25e53829d551762b45293a14a5b94516a1726b8d50e349c8e9251ce37d6702953d33c5b94b15e1dc49cd71be39c1ce4e4649b21d6718bb4bc2963592f0d92e4ac8928b54f433cd719638c39c6a93124a225cb15a27839cd917211a949271aa4c48e92528a4e4968df1e434c6f92f296db8318d528c34c5b8d50551922b4cf0d935c978df1cec789193706794a1d4a89450d32dd2f24e2d433c979ae3548e9251be39d7b02e86b33c4b4568af2143a94524e2d46b4b292f35c6a92523a39c6faceae86997e1360774ed2d1c619eb387513b5546a8bc969276a295924e4e4a691d0bf494cd)
(br 59
(k 8 25 0x147364364aa9b29786ca9e5949b95a23c929450515572c2494ad34c26e4f4d326c6a8e314a3accf0d52be53c3f93111e22456a4e1d65782d4d32dc0ca2146a95528a57c554b295f14a568a09431624dc999611aaa389694510a4d81545a56155429d3108550c29c4513726c50d451aa8e8264a1b324b45691d192928b3853a664c451cb393b50c568c94bc7199e23ccd01749d14a6789715e5749294f25e658df1ce13a6b824a758ab88527610a448971266692911a6795f16d53c3ad5d0a193b3344b8af0e628c9c95d1d6978b524635c6f8e71a349cbf)
(k 9 26 0x11d13c39d7b0ea59c9e8919273544b49194a2e45681b26191e2b47188f51c918b9136294a28cd1ae4dc63d5733c554718cb17649cdb8d72ba538c7a5e53c3f8df17e2dc2e49791d0df48c48c978d526e5145299e12f48c6f8a50ea5145a8bf25a3348e8d72b498925186bd84cc594a2a5e2aa9195714a6794f26e1c6938b89aa2fc8e8cd1ae37c92ace11e5fc9792d0d329c9d8bf15ad18e718c33c5c8ad1ce3546f85b8bf08e866aca24ca192327a4dc968cb68ca78334335330e6d197151c2dc2dd4726e1a69e84299ac799e19e6b8df1ce3186a8e71a31364dc578b716519a2143ac6997ec78d51962e46b99e19e4dc9789d11e2bc6f8b70ea39cc786c9ae5d85b8d519e2fc318e738c2b46a8cd35a614d18df17e35c73b962785c8c791e55c9b9ad24e19e6b835ccf17228cb888f1bc23c658d768c12667875a7619eb892d19619c938d713c19e51c33d5713c9683b19649c6b8fe2bc2d43196e37c7383197e1a614b11d186a094763c588719274a4a693928a5444f04f2ec9993130accb6e16e3346a82dd2f12d51c48c2ecb72942b426c850ad1945286317232d370d91a6334670bf354cf1be19e6b8e75ec3548e85289b0af13715c5b8672ec10a758cd11a19a4497f2b64dc3889d51c718c909b16e3548304292f11c4994f0cd1b2a38698ae1764e95a2e4cf1be39c224569ae12665ace0ad28a2ac6a89d14a4cc2c4eb1762e4cf09d9d634cb70a532c1fd2708935c578df1ce0cf4ec9792326649cbf5746d))))))))))))))))
(br 111
(k 0 0 0x0)
(br 117
(br 98
(k 9 23 0x1dc4d44a4b2a9e34aad96616611aa79362952503ba4a2cca70934dc2548b112504538530da26c9304a8894c4668329725184b53148c584a78235612e5252a69c9552765049a95b1415e428cb904d89e25a3d9352541a4545390bcae24aa4a5281263ca9a19a928498af14a19a92a724089192d27226c5785c85c9262469c8669460424bca084d8722469a89c9029896e272535591dc5343b9ce6b83344dc2053924e584ae92d5e49a9892aa6b9620b926a172968bb941564738892726b9291392c4579512662cd2b23e1ce4b429c73a3e2349b9a214719c9c8a4897a4aae95529a718d313519b504a684a8f214a1c647c47c8d28c538ce11a254a68519c603791a51840a6a1e412d26c8f946204c894a41ac613928c5916714e38c4d47182687920c528a728c2ca8e09b91a9a84684684589a1e44e43c94a4185928c2629a9029581a48f14729c528e31451451355842698158c428a495e51c1e54d0b288158ca692b1a414623c5f0b5a9228ea68d225539036836a5a0a68f93618c9d88f1462bc5342929cac215ebc86457126a2c2a4869a82292a6ac64589529483026c8113922469256254592c438c528b114e668988b99720b21a52d14d62468c4a9952242deb98a3a5a12613696aa62e695a726b99e15e152598439a654c0952ec8909290e4d4a91a6b38a0851579282468aaa6a654a983c9414942ecca952a58448a908b4a4254d31d45e40ea69afe5885e4bb05d95e2dc9b2a62ac2ed331a69784a97935cd5)
(br 147
(br 104
(k 7 18 0x4f54739c9b866a3e36c7187f066a3e5386d99e28e5f82d4cf23c23e968a69ce2fcb589ea62bf8719312b413533c9e92d13327aa8853a820b329d5955c94a3a1260a747c47d3512a5e8a526e38c6d88e97e189474a68bd1424b4989a910a10ab899e14a1328e84d4b32f4e758433c47c9b8b32f433cbf2b233414e598bf0a533c4aa3a0b947c9b88e97e53ca48594bf4d4e705f95629d2914927e33caca6219e718db4e4978d5)
(br 109
(k 0 0 0x0)
(br 103
(k 9 23 0x14ea189b93d2caca8284b728e13a52a4a1394ed1f1992d24ac62454a864e4850952ca2242dcab93b27417426c9d2845291f02c96e5cd374cd1d10223410614a508cf96927242895a8e8e81c91a52449a9a04e89992a16e539531064dc8504490a929392fc4994925a9a8bd15f2e60a1a564749d15227cbf017c9d2c44f90648c3c85cc9b04190e27c22843a6609f4cd792fc6452b25423a2044f97e12b6443310648ca317a0950954ac9f12b2f4348b12ca1f42fc5ac83256aa8bb8b12d40fa1a4a2ad212a548bd16a8e8588b6955544229794e56713b02fc651365197b27614695b261360a39325948315b4e56b05492a9284196a2b68e84d49d1252545aa56b98bca462ca61aea6584481a44e8518f22948b0b52256b0b513e5c865b2a0b959465b0e04089baa24f42f2542296116229479106bc83512b1c4306144918470da2c4418cd5e44e8b21232143886d13a254528ca10a1a4409121965a8b929c1655843c979214b98214a755c5c8a99734e54f024d5308113c9594e53c2d48b1bc4fc2ae5e55309f2fcb904688555c4f91d4e4164a3494d706512b1a42a813431a8e2c4b50a15144f45884796a1ac3c90a2561462d49289320c8d0a32ce2565153d2f44cc534b54e456c27ea39672a6338b38832a6b98285472fcaf847893092926a393b2a62fd2b25420c20c5f8fa29a4d4ad89e90a0fa4a851a4a1552b1a94e42c5951644942d45097e13aca85d0b51ac3c88718759c1e44ec9d2a251ca30bd2c49e81553d18f26ab397328e998c3474e3)
(k 8 23 0x24d2b2a66493b25e4fc539352524745e88e8ad02c48b4ac2c4b314304c962958b351ce70a493304c9663354739c508a38bf5549f17a14951c27cbd2a65bc54d5b09aa8e224569264cca71490bd5542ce5ea6a8f866a520ad16a5892923e4fc5e9922e439c9aa4a6586496e19a6189a83e97a0e2021d3164c9697d2a2b593e9aabe5240988934a49f55492aa659898824c9f06693e4b49f93d29259a52494b709893e95812a2244c8b52cc9293e1665b93613e27a334969662a42ac75284334c309f2924b4bf9372564953b149324979aa16a51c56827e9294351ca704e9311425993f4a44d416e50d3f2463246a93a26a53839d3f2c53d15f0b513253cb105293e538589ce959ae16d2849a92d172254b89472720fa5f8bd14e2b4e3))))
(br 143
(br 103
(k 9 22 0x830c492aab96b27a918448db26651c5c4a3a4a4f9431995dca48d2a721372647b2e413a294ab8ee52a4a57cb49612a46d8254a510a4f44e82a8a519a255254d4264b52fc388d31252351d02e49519a5ac9929e04aaa24dcb4a3a27ca914213213f21c9b89f1168e87726c69855cb3a6a1e4a391a1361792d64eca294a14a4c9722fc8e8d336d6510223a13a2b8d315221cb58470ce51c9d9622465e82a4bf09b97e1e4b38bd11a28c58a6a26a4d8cd50409d2645884d94a099254a91a68e88117a5389e8a88db272398bf2c61372aea886516a26e9c9461b6504a784d94614eb094348c0bb55d2313550d3f34420c9998728610621c9693f152a3861c870dcab84393f2ae4e499a5609555c8e8ae1422bc2844b0a120c558bf15226c770438e21064d89a8ee2c80ad6708328c238390578874d4550929463889a9a932a9e84a9621565f8ce71829c551232ceae8438ae0b91549e8b108e9a8539521141322a8b904f94e5493a13a0c25e44e8aa0ca154a92f429c6713d2d4cb)
(br 106
(k 8 18 0x24a2562523f81f4ab0891764f89308939d350cd94b2eca929c4a4a11292865789a9254ec29cd309f26c14906127a2355f08d4fd2927c12a37883096538994a414ea3a622d49990e11a2569e94b2b24cc9692613d09ead650973262949561454a44a49916a9d8a4a8249419a1329693e1569892512905ead69892551c4b5431254cc68cb68668954fca49251994cca2a7627a14e549ce9a96614e2bc9a81a42cd592c650c9fa5a0b34b455ace5d8753442ed2f)
(k 9 25 0x4fc9f11a4d428e12a5089b13a21c2bea38458a2aea2552328628a4d94e9ea7a3fa8e2be4a83fa761f49784f90e26ca1aaa0de29c9781bc9521d352f451cb511e13d13e8e8ad2fc4d4af0b5324cb1724b42c210e53a3a1f44784795e02ed2f4d454589272989412e22629483589489f8992525792a15e4384c93927c4e425253ae2574ab9312d412a9ca6a59d1d2f427c5a85381235c53d25e4c59b0fa575392925e95a04585f2ce34c8503e95e4c46992a13e1469ca6a12a194988ab29cbd11e9680652bc9f15623d2d03595e8e94a14e5f9a20a932d2502acbd11a2c45291d2bc494c925a7186893324a11a9d9552ba2645883e8b315a2943445e8c948c9d8b12bc2bd2909294a325452b20511326888311205e8fa57877254478b94d4114569551664e84f85791e2523b96125620c10ac484989189f1d45d8a30ba548ab9a25646495a15713e2a4ad25634c9d8a12524a822c688ab27c9b09493f3449d09291a2ae4a4568928a393a55d6110e4f9661923444597a8e896935135252b68952ba116037aae998d32ea3449d06926a928ab86f4bc27485094a4a1255a4688a61dc9a94a8e97e6d89e8d12822242469e8ab2aa129344b08892aa8e85ea62538ad14a2e429cb111e38c26a29cab2fc2fcc91b61569299a272264a18bd09b8a726a8e9411435444749f0754f45748e93f4c427c8ea5a296296358438bd29c14e27e3aa3a2ad3d0b31f46683e94607d28c5997e9c9a20951a2146a18b32f4d30954bc4d52b24a324e7)))
(br 145
(k 9 21 0x5788f15a8e8a799a20c4dc579362e45e8579920c311e27d2f04d5372bcb388726cd114e34c2f4cb0db1375444f88923416ea7aa24c9b613e20c9b8b289936ca555ca389a8db50c6693d28213650c2653753436c9e824a6d97211a2e54d594264bd23a50821c6d93d4dc4749aa864b4d10bd0b3aa24f92d36ca08c34d49b8ee534b914f19c9f85ca8e11c43a5613d0a523a27a4face50cd126e4aca38cd12a2c4a70a3a8a11d1512c47f0c627ea18a709d2a49502ea4aaa2a39431691722a44fc9559d251450aea562ba29d1d0a727c9557c5a9966785a85087d11e8e8bd15a29ce318109b29411a1329292d0ab8a71c45cd3127c58a529a96515a2e4b09790698ad495471292ec2241125b8288a50724d93529c24898937164ae8a8979664348b90851725a89fa4a27e51c16a3486f07149453d470b2a894526ab499e28a53415d27c24c8d4a44ea4a24ab08b92622be678c94ac2b227227e9493e5b9312a614727e948539122b52b13f29e224cf03093e24cc94f42dc2a29a8d615c3f896ac233c2ba9f8ae842ac24d458469262968528a1a625b44e99926a5d4b0aa212a9493213527ea7a9a1722ce4694d2b23063484da622953913d13f26c4b426d7b1fc28e3b8cb9364f4b4aa2172a78264a529e5a42c8a796127a5c92919ab6865ca78b08b0b2e4f44fa7e5c89ea721324d826c8e92a53c792525b89f89f957664a88aea729aa4a6d9ae09934c98ace1a23a8831764f4b993924a4746194e1674d4cd0af11e51c618b11a6a180834fcaf26634cd116e30c5e86b1622ed370ee12f624a18d332c51c66a56324e7)
(br 149
(k 9 24 0x15e4a461a5e2cc5c8a709a84f9764f412a4c8de96205959c9f1fc4a8fe27c53933056c950863fabe4d44704f9622e450cbb10226a538aa14e4cc4c84c8f227c4f4534af8fa2544e8aa9325895273815a589ce618948e72d439cc925a2f4cb036d1d25297a6e15a26636c32d2f2822945449aa4a1dc5389947436cc91254dcbf029d3d11e494cb2a64ec1265389a976738479b6252618bf33439c5b43352909328e5249494e2a27389aa769292f354494968ad23a3245e93b18636c4989f34c0a1a4a4a976286738c913e14326aa389b11a204184a788e94e5696214a45855c9da3a39c928c94f426a2bc9f1961474d4b68929354f46992611a4fc6a95f2da4f53b0d311d12aafa5e0b11aa4a8b31251a64f8ca2be5b4a1262949ae0bf4bc9b9c617d14a058aee2f55515d2664943b92a06350cb532c32d3b4fc196544ada3a57c9d9712a6ab850c4949daa25047f13324a6584e84389d14a4ec5197e548b6af21c446a8e27a55d3702649503ba7e65a3a2f45289b0e234ca7065865a66a39972ee57c4482669299127a5a547272ab88f1364dd3511d24a14a9a9b617e0f61149513536c4d55714e4dcb91371531a650c4d8af1dc508b117aa786986994e24c34d4f16702fd4f266b397720c379af0ee66c698ce12acb8a319b1352fca98d32beab8870a8a9e5044fd251412a2a18a294124a2769f95214e99a8e718ad8a094d23ab696f2ee306a3851865851ae6458b52ae29ca7851b461572356357c4e4ad94715f4b45bd8954c494b78aba724f53535ccf)
(br 151
(k 6 13 0x18626c5894317a3444a4af05695e2d45e9251a66485f935186658b71ce0c3344929aa06993a4f9ae23a2dce3)
(k 9 31 0x5ea3a13529cc324a2be36cc912923c0db4a49d9352ccb717232c71896830ccd1529489a818653a6a59ca0a7a5744a4066a5253a6aabaa62524984fd311262eca3aca4b427e94a9259824c66a6a5249683353512928e4993b094a8e5d89ea924b4b34941f4bd04a5352ecd10a389f2dc4a45e9490b7214b31294b451c948b12a24b53b1a24a84fc53a4a4d830c66a525544ec9f25a51ca135416e668cb1c65f8688cca8e1352544f8a514e2cc344c328e948b117a2e48e8db1922b4718cb16e5784948e98729e9e92916213f4a45d8a193f51cb316d16e57ca8892a7214f494a9a622549e94725a474a189936c2c44a53f1422e48e8db574162598db27a9d93535c19a5b9512764c496813e4ea7a2ecb30334bb28e9292d4d4548bd23a09ca7e0de08917a4195ea18a395613eb38558b323c2a49c8c495917f4e428c6b50cbf15716159c27298a9653a3a524a79a20a99664d52d2c4e712d1064ec4d531272139085272a197e24c578bd0d127e23d732b61a20852fca512656ca3ace4ed1d29e38c658db13535ccf0284499593451d12d19a5e8b10d126a618a096e2864d461a4a16e1a261a5217e648d31c612533c4d4b32762ec9e94704da4a6d9ae05185347529ca18264a32fc5cc83344a38ab93a15e5e93f16e8e8c31a62ec588d724a738a9894a8e1869d8a989493b186599491354fc4d8ae949284870b326a5b8948953442ccbd1ce6aa6e027a53ace50d1d1562eca99ce5246181762ed2521ca78851ce1fcd50b6a4a51ca595927cb3136171494a70d52941269296a2e48ea6a24a4fd2d1432f44d4aa89f12a9486884fcd139d3714b27a27c8e9a632c648e309aa3a4f410e9fa5a67812a9493b27a6a962055ace4c4a394f34458450ce74fc9a957162494948a199634cbf0c91862945a8a114e2e45f8d319e474b71b635d33)))))))
(br 115
(br 105
(br 113
(k 8 18 0x125026a6626657c295254f41ed3b14d4e44956d23c0faa58be1743683685d58cb356c5599b29620d4f06b62c254598fa15317d4314231e51c9c89e12e2ec55827a9e1f8488a391614a558671064e46491e08b23c378ab176b7a4e09da4e2fa6e28e23c52c9519224453c23c3a8928debc84d0a4aae4e58d0950bb21c614b42ed7d0438ea2449c97d1325947d0ab93721ca78ab9692ca5155906b17153d4b026a9e2ecb2a42aea4617d1f43692d2862469d896a662ba3244186d25a9b94d27a57c7f)
(br 104
(k 8 14 0x16e27c27d3d25aa996123c54c919022e46393715305d48c9292d13d2e466a6a1351f49686d16a564518cd0b5204ab1370ea2d43e8a319a34840a3e14749426a9b8671b53d49c22d23146a791e11ebf823c9ea9e26a9b90624649d6312726e6584f4751614e51f0a312a21c9a9220fe18e9e89682e92d29c1fcbaa3e4a8a327ca5045a3e1422545596e13723e9e89a8b709551d2523c1063594635c2844f835a3e23c51966095146a795b0d62628f93748cbd)
(br 99
(k 7 13 0x12f47c2768f90211f4cc4792f324a088f94a9d8cb13b25e584b58cb2b6ae8ea0b59474cc6583aab6b39711ac15a4bc2f48913b2b64aa3e2cc224cb54c5d45fd3d5240d6528cb24c24a9d94726e04aa8e9293929abd93310e07b23ca9a5e32c7f)
(k 9 24 0x19a2fa6589ea42284568d708f2964dc4d5272423549508f03a9969393e1aa0992cc5688708f3354914927c4a8ab14a32d6f1162aca288909248c3b8570ca2e46a84f9020ea10e4083a992354a909f246354559669a829eaaa4690856cb30d52769a891a960e62ae9da4209f54ca58560752aa4946b95f152a589603552d19a9094927627c750909aa408a5192534494978d54d48b0cd2ad470648811569a92126e9e94e2f4172938354bd196918a29520de49cb314f13e1fc29e6a8a733417a3fa964ec9b8d5817aa99371cc4dc7727cad8908d60731425e8fe2c23783fa963352351c4dc5acb919650c2b89b8b349c1dcab0908fe6aa660afa764cd3714f2ccbd967137524a99454f4bb0aca5e5344094314d4ecad828e418d7264a094e2b416c9f16d3541acab03f89e09e1fc5195616313c0704f8fe4cc1904f16e27d9305614351c4f8d71cc1fc610baa4a9389d99a0914dc28c59c810c919456cc30951ae4f8a285725c7f0a513e35c598448da398978c928e244224ad0821ac5989507f146a583f8f60a309e3f86b5ec8f0b735404f24a978fe27c4883f8ba28cab574bd07313e1bc348ad0991d42945989d87f1940952cc7301d49f2545ba8a225530b316eb38ab0a283b8ca244951530e6358224731244f40be39a6eb3851c6b2aca119a35c5697a25a5c97604a9323345196114d29c29d2f14a355532a449829c732862ec14e97a8a1454b56112d04a9124cab21f46693b27a2c227a27a9daca50ca5050ca29651cc558988fe225472b24cc2546341065daca565611472cc574894ec0b34ec5594b51c4eca393728a52d5927a0724ed654945c42baa39591ae44a5e5e89b85d8399120be5584a91e1762eaa3971332102a98449665c82855d26614244a6ea1945145595410b2a824c42f23aa5a2aaa19331634bcd54851f))))
(br 102
(k 9 20 0x25653807529c951aa15e4cd234d41624cd2327c0a74cd352f4a31494c429d210a71354ccad92707f47c2865c90224c282569432c418c50533142494bd152558a0949156a384c89502ac5c9322c5214ec2552504ea8249c58a4623e2869593b4d413e494d513252455a6228623e50c950c6534368afa7e4c5331272863540fe4c9722dc2665391f24a285354e4172a0899855a821a4928a127c588ee2b24ac9093d28a565431234949d09d13529d490b726a2249f8de4aca495311f29c9d4e45253113315c4cc90853a6a6a83b85090610e2847d2acbd2ec2765393f12b053a8a284a993b2f464a66276588a1a4226a28613aa988f2f4b0a3e19207b5154726a2c4a911f12b29c28533152264ab30c0b28c6a6a3b9531720eead83ba7a0d1926b29531724cc8f25a95956484c514b13d4844f44f5232a448d5b09f0990b14f52128a2fa9f95b09d2a5430558a909d29d3d4ac2ac5248113d2465c82f9431723b82e543246194a914b4acc50634558b90a7514dc991524c509e93a2da1954903310612c3d96713e24c4b91e18a30c4996d2ac314b913f14e519523025149503493e1b4408b916d6349c94507b1862c4539520a21d4954d42d24e84f8fe14e4b854b022e42e453127077314bb0ab18abaa56999961320b925a4d427454c995642a695a72359560c65789c8f62f4156b09530ca2e43a94e35c1025b827a969335041d454d394ac508bd0a1a5698956156538d720c2564e8990de2540b21ac1ac9385f2643f95627a20449c7f2be264b912a2463793e13a53996688e3)
(br 144
(k 9 27 0x9d01e4872bea88a91552644fc7d1472ccbb18a4f42aab89510bb4f54314328e9782c6a494324a2fa5e4a98a91792e45e52518b2faa496957451db71256a40aa448a92d28e858a6e1a35249ba729393d4cc50c5d8872da045adea78a7a7e1fc59c6289f0fe439634f4524a79890fe998266ce95d2da5f49914f21c62a4e9182ec3e857ca994f4cd5d1334742a410e3e88b15d264b113313e4fcbb14b5c49d171372a3a4e29c4fd3d4ac058a4e1628faaa4f49c8bd13e2953312f24e2ca4f4ac9252cd2b0525271332a4ac9392cd1d09391d4cca308e8b2953156a4844a562a52727a6598e18a4ec5ea3e17a5f53f26a514a793d16350cb88a08875fcbb0bb474a58c7843a465d441a4e163315571331412ad2f0b90bd0faab89e8ae97655cc523a17f17f2ec9b98a28cb6a862669794b5542f455d3f15e4ccc1a8e15e2ec9f91f25a9589115513752cab96b17147cc71274949c86284b92a659c609d0a08991945392518628c2ba3e2cc4788125e9d824e4bd1f51447d5311e29c9ba56314659ae1251250a91cc4ac5496225e8f892a6a9983996e27a4cd23054962162959165984b85b86328257d3f0a5b125ec4fa464d413e4acb34cca7050c558c6246548b712b22cb30e649805ec4f1d4439332a43184b29c4ad432cc5895e2466287f09e92612551d7316b58c2925ba8235c544b916b2cc4742dd4118c264a3a862c64ac13e3f94f51c6b81a52d1722749e8950b9504a1aa227a5e8b31691724f4a90499592a235c31ea1a5652d4129e594bd8a918c50429cab0a72f4a38369720695a5554d4294c54cc4c44f4a792a08b095264af2cc5e829cc1a7a2f65e96e12a0a092a9e932a18ae89d4d41d42dd3d59414e5485492a14e3fa6608350c9a97214e1c427cb931418c314992fd232ecd5)
(br 145
(k 0 0 0x0)
(br 93
(k 0 0 0x0)
(br 99
(br 100
(k 7 17 0x2f4a491d1ac9c94b12651c959490bd2dd252da4cc2c4a918924a16ca09c61c65a82545694928e4755114238c8b023c8b09a1842e86508b254b715a4cc5a96604d4aca492d15a25a2b48f14d2bcc30a5933292a685f8569162f4292aba5aa096b08b56ca38a0a5e4ad27)
(k 9 24 0x534a091d05913f29252827ea49468e89caf22a4bf09fab655ca99c626ea78504c509890e38d1d1472ac21d3b1625989e93723a4c427298a7e5b45494f32c4dc2ccc18cb1461463153717d4ecaca3a53c4e52509ba7252492a6238d4b0cb17e474a08928cb224bc9590a52b45055513d38c32d6d1374e4a7a66041aaa2b69b9c653cbd8ab16652c55533262978124449391390a31662fd49474282092a497e17c5246b294d1059899a724dc519592ae8e8b0a822c49d8bd4c4474e31334bd5f0a3a5a05a8a1474a9a965cd3d1372729d95529e15a474e30cb2769789ca4a23a98aa206f4744796e1a22a25484f4d114d2ea32c5594aa4821ccb4c432d59296126978659624e45ea5630c314a982c52f27614252881312c39594acb093913913b4fcad14725e5849c9595cc4fd5b187574a998647451897897956998989332764e49294d2cc27e5fca395d30d410a9916266c58b70c58d611e19cb70b554421c8b152a586282895f10e16e528a90eaa588316c5ec6298b1ec5640963e9525b4099b665647f0ca28d5f1425b4a52a22d42b4c51869d9c68f89583099625a68899821cb52b432d5d27a4b44dd4d23a2be0a55d52b18a27c4097116614652cc19571960d259a3a688bd14d4ed491330498c532caaa9229232cb31022a4cc8598cb4c45e912149049996b88b8aca2044aca529aa595b1524cc9d80cb2552b146529a2bc8498a697e2cc998ab13332c4ccae9555cc5c55317f52ca78494978bd5cc8e8a593332ca791f2245249991f4ed410584bc9412ea509492ae4bc5992511d5fd8f0a6ae2584979257144bca69252825e57d09e92d26e5245094d4755b14b2aeb98ad8ada5e52c5baa626e9985e91d4ec2ba276a08a12942944bd3b5fc5351d2b42b6488ad2664ec8338d27))
(k 0 0 0x0)))))))
(br 107
(k 0 0 0x0)
(br 102
(k 0 0 0x0)
(br 113
(br 105
(k 9 17 0xd10b74948e96a14e23a2dcb50528952fd2548c18d4752325c4f45a848d1d2dc6895628c3e85a96e47437a4a23a2ae50cd921c48c3652506b2d4850439a24682949323a1bc4dd2305f0b54948e96e4a8b08254a74949704a89aa465a97e93823a5286715559d3714620c6498e1521061262ae9ca5614a5da7a10e1762769e94aae84ed370a52aa14a5d93716aa192b47450c20d3d2c448c1960ec9ca7a4846f1460fa5f8ae89514f07f2846582e9b29e8a30a30fe2ecbf29454c2fca51464688e812690a9e5bc19a7a07a4857508711a4755915f28cab0852c49713d14317e4e51d0fe23a23a5f93219c2fc8331cc508d2d6628970d62fc692be55c9585acc526c43831c4b91a31493a9e2043e88533c24424c21c24d4f254b7a8e2aaaf92704792914e9687d55423d57254bca462aa4a4954b42146b30a5743e8712f25b89095615526648d8d2fa5b56102aa3a96548ca38b7254aea9216b242558a90ab29255c8d1551b44a87d01d48f0de9687d2aea38439212962ac5b93708f5ac9304b5592545ecab8b70bb5244989552d234942aeaa98a33cd5)
(br 108
(k 8 22 0xa13545e84e8929412ca5e8a111a5596e1a2a689ca6a17a15a9b94e3144dc2b415a9b89b11e5098e14e55a76055d372849298eaa84853501432dd372b25b5274e45382429c8db49c479061d45692b494aa96a25ea5816a15f1f45ead24a4a496a978834944b88d27a51c1b64ad2f13223ea594249c6296e31c53a3a08747492808fa4a24a979272d51d2dcb093d1322344a8912763e8494339872ce2d4638a74bc011d23c6d4944ea6a439564ed2712f1f40fa9789724e498db2b46297e0938fa5386b26e284aa892a3a25e638438c747c07d2144e88f85e95f1f4b517e9294911a5b81f525354c9)
(br 144
(k 9 25 0x11d17e5b89f95a11e92830c5b8854945f8a149c0b74f5272f40ca928a10bf4dc468ad17a63825e5b93b13f32465a3a2bc938584b594323a32c57a7a5e82e26d8a716a564a2a5e9685082bd1d2d49d82751d50c5cd3d1b630c4f44dc2baaaa8630ca10e24e4bd0a13245449e88ea8628429c544af1bc2444d8f632455d6d17224e32c6481fcbd4dc9990e36cad31d2305546196a4e4c715718e4cc9d8bb20c3889528e6194f24e2e45f9254d44693d12715718e618ab2f46589395a05690e5acbf16a1ec558928bd0fa24a2f44392a5b9920b758c5c96d16d26e5ea5a8f8494970b90b74f54105085956327e53c9747458d2513f5141e53b4dc0ab1265ca7a2dd2311d23c4749d98e27e31cbf1571254ec585230559ad4957312516e5cc639724741560c720c9b2b691957276126568439761765c91d4f5273140ab2965b8752a2aa85594b2465449aa7a2ec296378ab09514b1f45a8bb2825b84c8a116e54848c955449aa8a0a7aaa50ab203e9374f57b2f2564b28b50ea928a994125a5dc4fc22caf51c4fc22caf0af26c6dac626a998b885bac6a58a78db2ec4f45754514f1561bd2d48c2ec319231255c40de209560ab4b475564b9023cbb14e918950bb494b896309e92258c59a6e2465085c4912d424627a5d9452454149c55c4952732415925a0c97a25c56427e9697609a398971041685d92d6f449496b5212e2e92713a4f41749684a8a91765e85acbb2ac93a8a13f58cb91930ab25c5792723e3247d30cd5)
(br 99
(br 100
(k 8 17 0x8b26645916938b711e4ccbd0bda826789394e214a11412764bc8f94a388750b253419d5ed3f07147c978a992f49cbd4940c24d8cf25e26622c5384d14a9e9252745a8928b709d33c4289196a328a796b0a62d492a4647422d3718c2a85f0aba464cc6912326c9795a36c28455caaa661162925549e975184555572b62ae9da8213325e5b45b9422aaa089995a9c81c53b0a948c194b719e0a55b4548b717a9784d92f2b52521c5fc14d2d57f2aa15292a7e29a9b887063294c3)
(br 97
(k 4 7 0x5296147d592ae5149b927)
(br 145
(k 9 21 0x528914948e85a85e95e1943795a344161575430aa9224744d9390aa23e1f8a197a5285286f2b4a114f181474b70a58c61bc3d93d20c28420d7149c09115a4e43d89b294498d14dcac943143022cad284af27206f15e508c551414f2763195e1ec8305ea8a4e49d9269e82d452a5e5b815a9788d12f20d3d16e52d27037832caf9672869b8c660c4f44b8ea4ec2bca189723e25e9b8fa528830b09425aa3a2e893826a4f46316e5282951d26c9d89ea4e0fa578bd11a508911a23149904dc57aaa5089b1722745548324e11a27a50c5554903b0b8a6e5255d10614b5748f93d2925e8975844dc99996508978ae87d05925c1f48d29418c4693220cb947426e9994113a20c8e9252769c829539314474bd1361d92515e47c37819c348fa1bc4ed250a4a48cb0e224a4785283e94913622c26e4cc2912f0eca54740a4af1271c4474cb1271372953b28432c2d88b194194b915713724a2e54319623e9d92e08614c9286f20cad21c4ec21893af62bc49c24cb904886295a92856a720eea1a762768e94a09e85449347ca512c9394352c11a5c8a122c4e4548ad32cbf07d137474db)
(k 9 23 0x26e17e8e94223a2fc971b6564295410494a52fc53cad0a12fcab94a24c5c8912ce4753727e2f46795f4ec27650a6652c5a850a5a16a5782b69b9425cc578b513d11d4dc9ca7605295f1729d93515e508bf504a596d05694a9685fab253d2f02949b8a329a50c979424b43d8812b22d46d95a2345f84949111a1d46d8bf5c44191d49c234142a78bf16a5785685e8cf16a50420ca117e2954f03f94a26429e5c9263aaaa172294568cf2442845aa72137050d3725e4385f8f63e93308728407d1fd551d45a94a16a4180ca9294a2e45687d2442d424a3e89d16a52a7215f14aaa9491222d424d252f42b45a99e9d82d52513b0ad0a52fc5a94b4949119e9385a89787b03ea5e57c16a5c8a14ecbf2941acbd06b2dc554c50a511a0a50734bd5d08b10e5e819d614cca10992fc29607f2852f24c1acb72d425c4ed3d0831ec5a92f17e2dcc54dc2f40fa24ca507b1264594d2925ca5a0bf0b94b43d897294ad4751f))))
(k 0 0 0x0)))))
(k 0 0 0x0))))))))))),
(br 115
(br 109
(k 9 22 0x14350cb78ea29a2349b2b6698bb26648424229d233ac5f94f05791e13656c5396f1765194f12b3ac9997a57c08f50cab92548463a6e02dc5196d4848e97291a5e0598831724dd2106b2dc23d2f17e29ceb0eb4cc9296211d3acad04e43689c97a07526525099234b90a32545d84694e2de5b85345d08f14661cb783da865e85f14e2dc46942146549a60891464949b1a66384d95a2c51f05351f11e568cb32415216614956c2c54d2a4458508b125d292762944cc3f89493a25e9d92b50416625c81474df08328a5d8514df1762a55d0ac9bea892126e2e4c50a19a67689792924a2cc9b8a72461622e49188326629e5385ca6e26e4d86f98a9082ba25a548408a90ca2e53928c9b1060a32e49291214a4a84e8a1946978a682f53928c2a53129c598c50b113a1025e93529a2724b44b4a3081515290a52e46395a14a2a44c8b10c75349a858a624a43d8ad9660fe4e451a465ba3e2624a42a4a994515a4a52f32ce5)
(br 107
(k 8 17 0x5b93a4fc52c9fa860fe5da3e0fe9588f08f8bd08b264b4a425249c87f15a12a5884f5392ed674d43888f26e4bcbd1d23849080b7255212ec4845285d94e2747f11e4bc2f45d9214d55102544ba421d4484a71c4368a30ee294224418792f4564994847f0448ee27e1d96e0fe04616e4d4830831c44ba420ecad91607f0e290a568f84d4bd16e3842744b495544749626082c4b70fe1bc9a88b15a9489f98a8d8978978b7272949251212642f4c126a0558ad2244797a3a429c5e939095484c146cd3)
(br 141
(br 99
(k 8 18 0x1532b40a92c51f0a94ac57ce523a988ee474418e50a517a474ad29a1629d94708ea62564a101dd1d2a4a394d11e2c4c4a6e60823d1d2b256c26e9895a54ca6947162a48095942548d32f4c123a9c84e44197a2b49b0a917a2b44085e94208f2b42544c4b12aa5a85a8df11e508830b526d2b1ca948a88a6aa62a69782a250aa69c9371ca11ea491f32408d2c454a8e5ac408544b11422a42a4892d6205710971164a44a8a95646482a55f0a91fd1d3a428457cc10a93244dcb70ac95274854a7e718e1)
(br 105
(k 8 24 0x1422a451c748cd07493727a5e47513d285a113727ac49314d41d5710a219a349590c1264a929c1332a4418cd11a9a97605d92a3a44d8ad1332e53529426a2ec4d8a71d23a85491a3b85084b9526481d2146aa8c929c9884bca74f43b81d2ad94e4186491e27a4d841a864dc29c7f4d48109311223c1925493129d2923e1823342ec0ea40a6a26a54ace27a27a548a50a505d94a9d92f11a8f877053a8e20c815942d46689e972a18564951524f5370a1a4625d2948426c52cad07505d2b49085698215320c9887b0ea5349789895a2429491207f51d3947c3041e4ad051cc11be1bea99292464d4770a38ee4a49a8a514c2b8672842649b2ecbd)
(br 111
(k 0 0 0x0)
(br 112
(br 114
(k 9 20 0x25e13c4a4630bda5e3f894aa60b718cb3b5e1364c4978ee25e1fca986309e25c7109b05f0ec3184f1f448cadb3e09517c890771bc534979532b62249aa3e0774bcb382f0474951fd5f63c2a617c7f2624bc59c9197b346214bb93126caf84b876bf859c3b06e2ac51825c6f26c47c3f06f13c26c518ee23e4495f0b74bcbd9535bc1625a4951562ec3d88d13227412a3f95232483169048d4326e51c6f0494bc7712f0ec5b88f8b754cbd847c9284e52328c6f0f64d4bf894abe2dd671bd15f2142151f34610a978fe5682f85b8a6a5a319212724a42b6304631474949496724615b48c17d472524bc3384ebf811296a5e485530675bc4bc4b89e051ace26d6f0970ec5a4630a3126272b39821fc6f08e92530444abe1295351f2e425c4f56124250cc503e8772b4158670fe2c41a49c8792423245c89521424c8d0b12ac4c45b8468f654812359c7b2d43148526c04e246a195759caf83f89556c9883d8a916a2f47728cbf)
(k 9 23 0xb111d01654727a5897a4a813747491ade57c9f92f2752113f08911e58caca428f84c8a915616253451c9e8ad4bc7f0e92bc4e91d4ac1062b4b10b147c3c91d11d4dc1dd4d14d2a256c5449bace4a896a4650c56425a58a8e47456a4a25aa293f11d12a26e418ab91e48d210548991e53938c2745a86286313256487050aba2b4590630854fc2c8893a418cab96209d47c2753f15e908af91f27e3a4608ad1dc2b4274830fe3143e8ab13224c4689e29627e145675b41129a9314aca295a23a5a84fd671c6ab89a8ce1232b48eaea26410aa591d26a3047906f06f21d83015a9fa524d56d11a5245a5312ba5f41b43fa5aac848c988e30511c62487f0ce4387d29617ca48a11722793d16213621c56c1d95327e448993a42748e87190606f10e5c8672243b82c91a2dc3e899042ab24fc4486f26c4d48e9d22bd212a41213a4970e90ee25c890e220c43821c892521f4508832b42a4c111a274bd2ec09b11248cac95f2a405c8de57c919529f8568851fc96a6a07f27e548774a4bb02a4491720fe449764e521091a7e23c9796a2741352be5d97a2b4b109b15232c478bf25e9e8af102254a3))
(br 93
(k 5 15 0x23e44a4214e9c982234285432f42dc99136136588e30a90e34844fc7715e29cc51ca4a474937)
(br 94
(k 6 18 0x1620a14d48f26209c9829a85ac2a54759d2f51d1f2be20d3f13d48d212fe0c659c4d53d4c4a7051a420992c51f26c1363049d13114720c609622543051f50c26a9e91f13623e58a56668b91d2474948e3)
(k 9 22 0x2524d45485f95229ce50e525c42ac206f17e72872a9223ca30e514656c810a31525887296a284a892b0a3a4a17b4bc4487193357d3508f25e96847a8625e0be9a97f2de50c4d48f5444f49988f4e40e314e9c88915a9a89cb1e4f4a9a3e60821c4b8ad0ad24ca911223c5095e648458a928a26ce512e5bc5a9624bc9f87b11e264508af252988388af3a4286728b51422a45793723a908eb0a484eaaa2b4eb23a4e45a8a7050c4bd550fa23cb114e25ceb2721525aa5605895212b2c4b693a7586d13625c558a714a28c5aa422546482743e8b1041a424a8fe025490aa2588e314e13a2429f9892f65b4cfa662aa4fc99ab63fa5629a29a51c6492a4ac555210a75c455a6a14e1262de53a9a27e1645114d17c4cc288a71bc0dea6b1e0c92557f0a71c62565893329a09d50cbd8ad0934cc53a7e27e0fc5685114e37b062661624191d2da3249909d09d083264b10a213253a5e0b1274ab2a4c116d2f650c3253525216a4b854a621351d62955517d3044d58b2629785dd530eb1323052f0bc6249a96d2f6b7897897952278c38653065b4278deaf25bd8f0c91430a728c248eb266548b795a16f2a428c633043f8de0a2252a68eb0a52ac6497e728c532c2624c84f4b10a109d32d470da29c14e8f9329094d26625632c9698a1312c4658a728e4cc8f95914230423e50895162314538cb4849ca6a2e22666099209a4aca189aa3e2560a347ca193127a205352b2095a729993d524c112326c2469e84c443982589591472642c54313f09f94e9a85b53510226ab29822b24ca3e31495a421610c24d455a662742864c44d8a219c3183e94e2ad3d04b9026282f8498ce5899609c92d534a723e649522623144a86093325e6589b13b47c649ca38ccd)))))))
(br 105
(k 9 24 0x16116a6092d152224498bd25231ca98e54cc1822b4ed15652c7588912633d2f29215a3949a8891063a45c8772522a65249b56c56d3124a2669084d8bb19e4cc47a4624a15255d232420908ad48c48ca92e45d895097a424949e8bb304758ed19ab384bc479254d416e9a9525845c992394a70c115a28c528ab0ed2a44493526212f3b5210ed24226c448b94f4a98bd24a0ad3245c8b52a624c5e9772d24c44b8eb242948999762de2ec26d4748c72a8626a48c4cd2125218276848d292f42de3a49c92d2b4cf12f31c72a6e05145a98256c2ea5e1424bc6b1467689b04cc9d9592ba978a1a721423054b2de7686b2b451c979391e42767699a0852b45292a26425c6349995a4943987a20c308cd12e1422b5392246f89c9460a30d60f4ad0979da5089708315a4a98204daa6224ad12e4e4419325e82765c4a3aba5e85e947252b182de408b78c251c5197a16f2f56354caa82765eace18c9994b4e4b90bd14e12928a4dc4a94d3b4ad16e5483f93706f98259c12a5eaba4cca10e22244d8448c12b43c89916a3345c8a92ec12551cb29412524bc7505b9254ec3189291666cd190655426c559632524bc3353b54c4bd330b0a8e13b304a08bd64cb18cf2866154b03da765042f44c89b172a18b725237cbb48414a14a2b6ac97a182998b512f3b4ad056b26a389ea726382b4ed2b652cb89923951f)
(br 142
(k 8 31 0x9ba6e5449c93514651d4f27e2664dd2f2a4e52422b4cb24650c9d92b23e4b4948bb0cb1527585984cca948c1e49fa3e3942425453309a97a2e29f8b89ca20459d2947ca482051f4acb937c48409b2cc8f8bb1434ec959be5c95b29a33ca09313144e4a11c23a439415672a6637c4e96f2c212b32ceb0959d69e8e117647cc11c61ca0519727284dce523eb38c3a6623c9497b26a38c97a720adaa272a5a1ca578b50999026099215b13f0a957cac8548fe0fe0fe3586094f56cb74ac4ac8f3a40a94ace94cc4d8e326e2945a8e517a16e26258456d5912b2a417c9da72608989394cc4ed411da3951f04495a7589584e549256a88205514bc4ad4d0a20894acc78a3284a089598227254992384c7)
(br 143
(k 9 24 0x17a1352f49589a8bd156a1840ac21565498209dab2608b117a4d44494109a98223c2742a4769825084aa5a2a64d85da7ea1a4213a2de52c1c45384d52b23cbd2c22a456982142468609324c4284814e41254849fa76242958c48af97a3b492856a82282998989595441525093328216eaaa4260830541584a683b499a56569852e2484a093f28e0fe9d98226c17a9d92b2853931c264304c73941a416434a624bc9188d2ca1425294d26a26a2a4791324e4df25228a17e9196127e4842c54d14a1632a45d9552665149d94d5642c53d040a522c45157d14a53495a5a256a88e526a5049898a06694623c56942534968df18e67820c33c5da524e49a9231234ac5893b1292b4df266394a08a31825c810e284ad03d86b2b4c10a112c2b4608ea20c2f53d09c9822dd2131c24a21cc72eca19c63847480d616d413344b89694652cb78a9062ca6a964ccc3a8225a6098e3949789a8cd0a931c4ca723847489c94b4a4c9)
(br 144
(k 8 31 0x9798e14e0a753ca28ab3044c8c514f16e478a31364bc06093a5e85493623d3d09fa4a2a4b10890b493a1cc409425044a93f3b41065099e3154313f04aa866085099e314a58a754c62ca585c42754b4fca4a7a658e333418aa19be26e09b33c26cdf50c50d5317e29c5985a85a94a6585b54330432c608df172998e139423c628cf18e1dc274cb17e2cc5c9372667589f933156659512ea5acaf9570639da97847a4a26c388b712e2bc5d9620cb4bca196b2ae2ec338712722dca9132284296658773045e8e919e142594588a913d2f45d9590434bc304ed19e668274589d64cc539652a24a45a8bb1825c832ceb17a6f8e31c29582565b45b9d64e4528a309fa8660996146768af17a0ce5a8751762e228e678bb37c2ec4198a1da2d250ca485e8a114e9e876aca6082754351c4ac29d3d4e42867696255c2652f05c4511629e9961391825e9761466785498a668e31c239523)
(br 145
(k 8 23 0x9f99675867a9625c518af1764e4ab93325a314718e1192146146a18ad2824c49f92f24a2dc708c13943b42e217a508a7276608b729a2b535132286534978b72c40a997a9e947504998e51369283956714e286958c516e98850c0f64ac8f2964ecb79453b4968579022dcc115a26c4c9314e42dc4d451531304a913d1413b4a396f2726484c8c528e18a9f84ea56658e33344c41624f52b2e4a18a58b2256ab86712b1d4c68adac620d8712b27a4b4b194b5fc1d4568a92cc4acbb08f5dcb793f29e394a3a524e44fc2cc6709d20c4acc5272334cb0cb2fcdf)
(br 146
(k 8 28 0x2a294939035a9e24c504a491e08f52d4712b4bcb73244a5311331660a4abe2be4cd6914b27e2255104aabe3e82552d07d2a25a86216a248b8929214b14ac2965b992748116544ba91a4293d2523241e8490a22d24a881112469d22b23e8a50b72b43689d16a4c45e8c12844bc9b31c5c83044e8890b713c50c733942d4970ab4d44584cd4b2ba0f44b935254304b325665850c992a64ac5e93904e4ed54c50d4513d2ac29c9589928a998569023942f4952c21da14e99a9617a988959966087684c83da9aa492b272292a29921626399a38c708749be0ad13d4cc5399631ceb)
(br 148
(k 8 34 0xc48129a25d430e928a282a09631162a4ab94f292be86f16e4d4a2ab65a42049d29a4c49fa5615a498102be9a14ac9a8934cc2c4bd28e6f9391764b4718cf2764dc648224a88234b701ad572dc6110216eac97d08d214b14ac15a979661661020da56a56508a884796e5a854d4b12f56c05f5ecabab615753d4b08b4bcb715129216d11652cad9372ae5fd532dd3b05b2a42ea9794d26c10c748458bf94f5445796e11e4d853cb32a41621624691629e5485baea1525789b2b52b3247184acc94cc4bced17a384c713905a4634512a4a68811734c53309796a028a7e9994d2a4aaa8601643ea7e3d95254ca7a6e14d4cca789d15a554296baa5e4d4890a6a9e649964ec5e8b109933c28cb918e384e502cccb0ad8832845e9be2ec5782c8b327407f2c4419961c44c8df10e5489794b31453a564dceb)
(k 9 27 0x9a8e5192264518b71823a49c85b4e90e92a43241ecc114650c4c99a5445c8e50329ca658408e314e1967298a998df03144cd3732ce527633c4c85894b0ab0148ab32c9a89eade51d4304f58460d4b14e5493b334508c71c638474a620bd0ab3144e8cf0589454f452cc532c539533346f93902a5530c64dc1fc9d13f2642654519e292575492a62ac9b8892da314990ab3045d53119e5154b32c5893939457c0a92653f156658bd1124e4a68a186599a2a4aa8c50a92cc9e939394314b11be09d14aaa88f1126389a8df2853307298a18266a7615f08d5b4a89665643f9d22e40bd96f28e2a45cd5b2d69c8b131d5326659ca493532470a5e25e7585b89998237c152608ed1ca37c9ba864bc4bca1a721be758479d22e41daa9855ca69a929216e7482cc891d22c52f54cc7081152b08a4a8a4dc204639ca2e4c90a938c394e14b426213d2a4558bd25a2ec305315f411e30465a7a5884c4a0982a2825cb11126281425e8b72862053954c282969da1da2669a99233c7199a10e2ac2b60ea61d831524cd3915151c2dc933249882b460a622145b96229a4b42a4288ad942254649492622d44091a2be316469530830a8ae24689514b4c57d09511c2545514d12a56c12d715ac6486090215e22c55c7302259529e2fa960ad5453f1472a25a57b1490af55c9f94f14f0cecb8a497b27e304ad87d57ca8a9a5b8a48b308d20c53c5793f4b440952588a382044796e2fa11605e2fe3faf6191534a9a965b92a12e4283f95a10a2b5512c49983b95233d593a47098e18e5144c8bb2922749c8589723a4df08d0ad4bc549432720d26f8b914e264a0935022d4d0a65889990e152264a58c61b43b8589022a25c4498298c621cb3058b06534438b88ce4cd3d04b29c2c4cf32c628cd3ad2b)))))))))))
(br 117
(br 109
(k 7 18 0x2765e852a4a2a29c943146304474ad4dc4682fd5511a8e94511d17e5294124a4cd372524d4a78568a724a2e463a465b80b1294b74745c88d85ba3a0af4b53713e494ad09b91d1dcbd1062564a4af8a905ea6a9087b0a114aa88f657c4e89904c8a12f52d46c1945296e51446c8e95a1b29297e2562f448cad31d2f1da094a76598494b314a24c4ba6e59c2cd2b2464bc2dd1b14653c234479422b46899a04b88b1264b52111e2cc8e962494df)
(br 105
(k 6 17 0x17208d99e25a9592f4dce92ae133256678ad2525f87098e48c18e74a8e2363a4c509b99e2fcbd5b4af1c49b9591124bcad933106524928448c50c53a4ad0379d2538932526a82f4bf18a688ed)
(br 99
(k 7 27 0xbb2aa51c9292b27a5753d544a08d12b22b2419212b42a4225252b22b6688835c4a39550a99aa98846a562b694a5e2425994b172474769231be24a678768cf21c588e112111d0ad4845d95550c4dc999211ac2b5250a195a2dd3d092a424f4df38c29c14253a4e0891bc5785d0154d48d04f94e1585795a0e4284470a4a4e2ac7515b32e318b50ad16d22449c49d5129ca90a89525d8cf12b51ce9)
(br 146
(k 9 32 0x15e5092d0f25b8ad2244187f1221f44689314b25e2b43f9212042045687f29c5849792e1351dc53a7e0568ee5b8c60914bc4b8da13f21cb33145489f04293725614e05311e46c8102996e46c8d14a498710a7a520934a414d355cc5b8892145696625225ca105b9662b42cc6914e28c50a8e6289f27a668549370af12b09da5659853ae29e89988759c97a6a0af2a4484a72ec2ac9b942384056a4226ab38971225784094255ca92ca1520912dc10c814bc4bd831412ca204585474857912f1a4c500f2608234872a44d4b507d274359660b321c51c1bd1b26e53c9a89aa7e5494e26a2748b4f462a52334d502ec970b723cc538c384b90ad19a5f8ed0e3474050450a96959672e64844a565204584244c895d52c978a30791462cc4b97f4a44794a2822722954b1d4c51724f49984a4c548ca794317e3b4df04782424b91e4dd350b9966584b714b0774a4a702999a08f4e45da424bc23c9aa6e16e4487b146528979aa628529724745f9b20d91731b24dd2714750c4ec6c9521fc708c105f94229c6c99a8e92304693913a2ac57a6a294538a12f2534a48a9102384c507b0b5264e3172172908ed33c14e27a27c6c854a3a204bf274578538a595a608518c1011ca3304cf24615a5c8fa38449cb705ca4ea785c8b70bf36448c9325297828e27e978c695828c4184097e678259b24bca58b349c146678d92a41529392625633caf12f2dc9196a15a2642044a57b2865996d1c249c1322cd474d44a52b13d4842744c9b266851ca704899a4d4958af4a4998ad24e46821c4fd290974cc27c6b4f42744fd290894ad2f094a9e2bcb309d26a9089089d1525385399a0fa6c9aa3b4cb0578a111b29e2a427e8da6e1529594a13546d4133c2cca683f94e53cc5133474938cb16a4bce9)
(br 116
(k 8 29 0x26e2f42453b2624f51d07715228c5894313529c4197314208f4eca0a56256578a09351429682153726a8e8958b18aaa365449c8534a14ad3713b51c4acaf0c58ee14cad88f52411b4dd654844cc474a6a565dc8d9470b28ee5fa7e528958a112b0832848da8e34446c968970830972e52b2fc17e95abe17e46d4f15b12d53cb394323a2869094e17e1529089a851d6f5441dd3f18295899a5a0bb8ee3449e92e1fc4595b0974ac608a346d372f4cf05197a9392f1313140ee629b224e568b708725211e3584d4af5ec4695f1415949b88f484488a91654c43989f29e55c4a42cd7517a27c54a4e27aa894e0ea29d330d113e2a48903aa424a45e8a913e2bc9ea5e05694326e9092913e244a726622d2d25607111656cab12d2b42bca504395e53853952628a68948c52945e8a9364242688af13e1493449691e224bb3542869382a55533ccb0d52362f4b5)
(br 104
(k 9 21 0x28c4e4bf17a8d8a329c768c519a29e9a89fa5a2368e846c4fca733cb394750c49c968cd236474a38b329e60846ccf0a31829194713b2729382e5692424e4bd0854b43051d19a9e84e8a317a5f8871763049c99e31419e60a5a1e466a6e524948ad06514333c50d3f28e0c150ccd17f49c49c1d4cd10a19aaca7213924e67893a5a14633d1d5347685e851a5a474a18af2b411a504ad31416b4fcbf1554dc4fc93a6a0854e4cf05093b25a1354fc9c97a5fa3a2b44f49a86f13e59ccd12d1292bc668cf3151b4c4ab84b52718a33ce313705944849388727428c6b1491843a97a2bd350771469e97e2b47688f08f3145352925a97825a4783489fa62ac897a6a938578578d615958ca68274bdab2aa90e13f24cbb04d27e9aa5216d0be20c87093a5e96ace1322b4418af1e48d8948628488ea2ec773560911dc348a68a54a59106908b10a1ac7752452435835a5e3222e8b1b46ca81d4644711655255512f17a2ad470ab2ed6909689327ec888d0932ec3e8148790d2a485548313c4bc3c8691c42ec5f0a795e1e4174ab56c5691e04b45d5ec535655249a83784bd4d2aaa484d06917c9a834b02122604836448714d28e2c64b53f26a13a14323c9f8e62a40daaa0360c4af0ad1592849a8bb2922aab194753ca7484d5)
(br 113
(k 7 19 0x2f48ea363b4ad0b157c2b4bf29e1625095714352cad16255ca78b948ca4876a7a4a40fa9591d4844c4589434fc4753324e6f84f459c4e97a2ac54a4e2d42f4b12b22fc2145a93d06f13d20ca197a564154bf19695824e5a97e0b52fca910a3846084c83191d274524b51c258a366784851d25a9b85e8b12940daa288da9a2b4c5)
(br 106
(k 9 22 0x4f4a10334348a90f24dca4a7a4e81424e84e8832b22dd3d33449871292948669b23b4b301c5292cd2d05653d28a5cca986d57c9aa522cc4491a1665b8711c206694d27e4b49aab2948a4894a6a2ae958e14f44f49aa82938ed29c1594d49d93729251c969660872f45482687108927c2564388919c284276498a194213d3d20c6ec6f89f274b308910666a524cc26a1492a44c535094aae9589f1022620de50965102524bd21d3d01523984aca10c4b289f21d295644c457a822529694e8d89892f2b427450c4184188d17a53853a4e2dc0ea0752bd4f0e653893122548959160b729c5493e13e6c9420cd2845991e31a16e11a549769796105397a9a80911a43e8992b25388f4d4a49652662b531484292554ad04f88707d1529592d17a4e8a4a6a24c2244ea522aa2b52107915a2564492d14e99a7a25a24e908cd09d09d2a44fce14f41525e8cd514524948a8a7a2753309092221c958cd29ca109f16a6c8ed32c1895849895115b59cdc99914a4d4a90850ad8a798128a214b71e41e48114516525a3c8df51c514a748410a25a40a42242528aa8b2978d1a620a54b443912bc8999b22aa15d1554d4910a72942aa9683a848ab64dd7b26a37d474844d44b4b728e5d92b4a4c5)
(k 9 27 0x5e85aa3a0d26692d0bd37c37c2e4bd16627a4f94f24eaa8af274554978114df09d17c2c97a2a9724742e46519a28e5a85f90e14755408b2743c86d2de2a88e96a9388d2842848e95e2241272f449d1d154ad2c44980c151d1d1510bd162938ca4d49485ea7aaa8cd29c76a56594a299627a6c8c526e4c44745e89e859a6a2e4968bd17e2b42b45a89aa3a2a4b146c7684c4bd15a4747699a2b653ca48bf8588af53c959490812ec2c458c9c8af0589225ba9e102bf92b46c524a70bb29eab93f4b40929c95a0ad8ad4b51b14e908968949374e426a4dc5b881292969762b495a5e0af0bb122564a312e51c49a5a2723e84d52d2f45689c966aa8cd08705b976554468834bc5392b2722b545314e105484b88f4ac0ce1d4a30a529c0a1544cd8a74ac478d69c8cd0ee20cc513237c6094307f13b0590458ca4c87d1123462953b4dc1625b4a919a268588594a9214a703d97a2c4a146c4dc8f04c9422b218c9c89b9525e8d928c2f48347451cb3837c834f4ad93709aa7a958a709e11e48cb117e5c84f49a92146c5f8a719a314e10bf05fa3648c7090e16a2a49a92359c17e5492b29c3068d97727648c2468eace20c2bd2b1352d49d1791510a88ca4d4ca8355551b2464cc2c446c4b8a72663287087f21c11ca30b105e9623297e07090eaa93312b2fc4cc2e4bf4d45524248c9d09e94346c3889aa5648c7088a13946c9d8458ce0cea19330710b12a4545352664fd2b1511529196a26a2da5ea8aa38518870833045f8364bf12b10617e228b3a3a588608b128d35161069177364bf15419412c33a56102419590d61ec4ac2748306b2a4b10670b12048e8409525f96a2722e41fd5905905912e48c6354528c2a44c962328146aa84c90e1065a8ca2ce2aac216a19450c5cd3b5544fcb594351c51c328b54acbf0870b113a5f95b0a34ad3512b4842d4412f52707d17a6f9963b4cf)))))))))
(br 113
(br 114
(br 100
(k 6 15 0x3a4528748da1944f89f4c4528588cb54432d6d14d3a45c8e21311129a8fa09f52452afa2922ac4989114a2544f8b915452429d3114d3a43ea4e1966281f4538e29e88d86299654829c548c62e49d)
(br 95
(k 8 19 0x23a32c9ba969888f9314e4a289ca82152a395b2964d53723a1be5c9490a93a52d1532969493d14f23a57cac9392ae514b1a4a26e90835cc5ada5dcbd94b28a58cac93124aa1813152d1d47d3f11f05dccb244a91511fc9a89ba424a45451d28657d3b08f85ea961ec4a9352ce56ca493d4749b94316e4ec92a4602ba8626254b061d494852ca94ec2a43f0de27c2a54711f2625b89da6a5ac9195f46c3a415a4597a2545a89d12e05b25c4f89d4ec8f8b73142865e91b262504498af2924b49b94b0b947d27)
(br 90
(k 7 21 0x14d123484aaa7624a4c4504918df4ed1b11b27c8d898a825b97d2be5ac378a524649c9493547ca48932964b45e8af09283b91f2e42662ad3124aa584f8791262c417298ada9688fac2296a784941fa3e4b4578930f22c49537c2469889111256cb094d1ec48c9911f18a5b8584968512d28f9312bea491b1828e937)
(k 9 24 0x1390ad0989be2b455543132529350712c4448b947c37d1d0568988e2a18cf86290a33e568ac84c89f1dc4f43d8ad4ec46c929312155f1255fc52c9d9254fc1574c53947c47cc115e1726f90691850cad24a2ce4f8b720cbf8af1be9196f28e53c20d3f06f9431622e4d747c20d3324e2869ba5a23e09b16e3145f31e13c938638d747c8305b8a7182314831fc20c5c8ad37c2766f94313a2f49c8672fe2c54f15e2d89187f14e2c416e3145d898a7237d230b724e24c6f9822bc538b10c52a48307f15e18c96927056a864b4794dc510498b91360e425a3e4d4948791122a24c93923a10637c1e4418810d747cad08312a5d846c8316e37c4e93223e59a4614b20ca91512f42362f92524e4748f96227e47cc1173276628ca09b090922122a58bd37c4f8bb47c2445da462245885684da6e4844f8a723aa683894b2465c891a7211b15aaf9671824fc4e93b29e2468f856a6e2bc538b114a4182e4834cc938de05da4609d48c8f95237c9695f29e418b314e2bc378a511f3045e847d234dd4106593d2d23a4a49252be554a09212462c51f13119621453ca50b71be5b49c8852c490a864a9611d205996237cbf96f1122452d10a9285ba922764c91f46c47c8d93a06f12a6587495216d2951b18d1525a44f8b347c2949d24a48446cb14dc12a9187d25a53c09b1e4df196242589251223a432a62224a493d47407d25a5e44896537c25a0ca4b54b37c5b8912be8f87f1362ec9ba3a46cb924e16e46c8f98a2362da0baa6a6e4f48e927304971231d214148c48d3b2be484b1a4a4a49694b26a2461be5c92d2ce56cb08e927a8e81be5ca6229c608cb12a584448ad1d255427c9198a14b475254cc4cc4b4e926a4954f2921820e926a4e47f2a44c4929362de3051d09c8de0fc57a4226a2a498aa24fc4f9292be48d3714149cab))))
(br 111
(br 116
(k 0 0 0x0)
(br 118
(k 6 16 0x55821cb11728e856a4291821cb90ab3552d12d17248c4992b5551d0ca504909492620b72be8e9272824acad2d42ad4b093a565f88f94b16249ca1)
(br 106
(k 7 15 0xa11435ad21306142ad9292c69693b16b5ac3b89720c4ec2cc2cca15acd70a1244c589d9562ed1f12d2aab495f0b4a7a1522645e93155420cb90aaa4228e9e9422d64ec1ac951554849f0b90af554988712ec2a62cc4fa7a2aa9095612a28e276509514f451caca423ca461594845dcad9425fc9d853c9d92a91891ada27ab0852a5252498a822aa346988b92d421c4a83883789b2ac918b924527)
(k 9 26 0x1552e4988a52b22644e8b115650c27e274a58b2896af22cc970d62ac5e49aa62564254bf2e429e25a5b93f09f0394ad472e463aaa1472fc5e94a04b53125ca78a52e425c5b97e1e4b1022c851564fc5e9870972962f49fa5a5c82565e9725bc3596b15652c9f8772fc63a868e84b49c93b4aca111d27623a5e84a8f22acaba4a171256c397718e9e8a395215602990650d472f46397716e17a2d25596255c5095a0951252624e8f22e44d8b71760710de5e81c44a8f24187d27a528af1022622cc908652aa4c81cc8b10a58812e10e4e86b2e43c85c94a13b254b14752303886b5ac2cc274254912524c4969352e42e4a50b909897a4c8750fa254714746584b4711e411d0f495022c3d4745289d05907ab49721952e4918550fa614b2871262288790b94b4b127a494bf12302c44384390a1ac5f84388e1fcdb9a72ce8e87a20c474911765c9572ee165244239ae5584fc968cda926b97710e4e4a38755b4bd1615cc2f4952aa5a4b393d0cd9ae21cb389716e51d4b0a49ae4b4bf066c296cd8cdada5555313f4ec4fc2f35c5b4652f44ed7319b4b4a387d26a1d442a621724c52308b2c4a109197235ca902c6b293b07112aa7943091494544d3a622d2399ae1ae284559871729697a59ca38b72462c40a62e4bf0bd102126c38254b90a6a393b022cb92acc784f2a620d2321c1fcb704386f2ca3c849a621ccd74746395a8f81628f92d24224432949040855a962451f30a23ebc88fa9e14a2ac17abca46a183292d5245a5252425c8a48b1242584928f202fcb947d713025844fd2524241a3a50450a4e03b92713a5c88114f0fa2dc5685ca8e49d2103b9721723d927093972958ad2fc3c8b113b12e1222c212e16c3b8ad176a88860c2244bd13a0aa274969232c258a3e1725252716e4aa3a504b5))))
(br 99
(br 100
(k 8 14 0x25c474890da23e26d6d06d1d24781bc891d24889386d24c2149f1525a86094a092982544a54f4296a6847a4a0d69b93b2de1252dc2dc5ed375348ea7e0a49425ba7211e3062a65ac26ca59722ed4d06b494b713d24a4d53947c23e2849f8895e426e4285c8a147ca5a9210a92a3635c11e9288314e33a2daa592309393f52d3d2845b42368f95716ea488329e17d373049d13523616e534b888b15527a5093e06b4ec5f14913b1ac1b42a2aa90a4788d94d2ae2c89191d26cbd91d534535352ae10a548aaa3650a7e14b08f55cb793f23650a4e16e49cb49d226a6b8a88a693f52c49cc124a21c5ac8b27603f5ac48c8f1522dc9b0439360b726ab593b0fd3913524e4951b47cad)
(k 9 22 0x23e19e35c9181526089924a5e85b8c109b2845486097a4e846c9c925286ac88d9822dcad1c28f891a6e3b48702e411e9397a508938bb25c678d70609062dc2dc564ad0b717a609421822dc9747c4ec6b9a23847690e2d4052a3a2449985aa4e55cb93049c88f1123442e408e55c11e4893726c9c89c95201f93a8e8a52dd1f304a294205a81a4b50a920d5910e6083f8c12040d23049c89b2865097a142528b747cad09d8c116e3845645319e4dcbb94f0bb49cb51da515251ad4b010e6086f1f4528aa820cbd4e44dd252b52326a2e4a192716e1372f4ab82b5234e42da4fcad84751f52c5d0ad55c9d8ac9234cc5548712315f55d2d14f33c13b5b51f26a2464385ba9a55c99a6e14348ca695749cc128421c11d075286918a1a4e5092d0fa5045d11f554489824b829a9d92d2464e4ad1ae688e14f42721726084e92e38476849cc11764ec1daa593b2825a4aa9392b42866092716e3852509315a1025d9725aa3e1430a14dcad16e1572b42856b09b9424ed430a19424ed3911d2864ec9ca7a10e5c98291a422366d826650c93a7e1c22761421b43a9355241f54300ea60ab2a49352422e4ad1255352752cb50a18e61ec43843afe08e4587f0ee296478568609424184585a922214692a20a640a920af2452527a29d27149106998608a4a7e50cb788d8a12a250d5f2ae4ccaa8e125d2d19e35ce9))
(k 9 24 0x15e2745389181f51f1452849d8bb3245a9da2ba29e9e927045a7e0db25c6f0244a124e2e87d2bd371761b41bc51caf0fa12753d2948c26e5091f2745044dc1bc7d13a48c912aa5582aaae9422e42849d2d42ecc918313313548d5511f2e424460cb928aa39710bd851c9750d3d2aa2d56309709a1c426aaa942ac9254b4d513f15e12a48d2714e1cc5d91f0fe5e91d0568d14b45e89514a534a295516e4fc55c9488f87d4dca68730db49cb715a5a8a513a28a4845a97a14d2553f0bd11f2d52d0db25c918871929285094e09a906344a10a91d4b687d16d041aaa12e12e4884195eb38a18ea9693525413a2f49395d59415e4a8ea5e525047c8313a15e50841828461554a4ab22aa3aa5a1222854109d4948714711f17a17a16e419352845a9255542c8a18ea1630b50d52d2d24dc9f9350fa494919729089b86f36c4fcc935436c1d25687497a29450a4e16e9180fe9b8a12be5b96a16e4382b54b16e478274b716aa38a71924fd1d0ba85b89189f48545091a4255428a4b88321d5d0ac92526259d451414849d1490975554d31453427cc947c0c913e5751f27e5aa6a23e56849cad24a3a4608b94b44fc4b4792aa5145a92312a5e810693a5a24e1dd2512528a3c8a293a23ea78a112d2dc4a8a512d48ca385ea7e25caf14e242172224928ac89484290e5c8928a51e52d18a4b85b95731aa49332aa1494b5510b7304a6848a4a2be9a969093a3ea09452424b92a2d46d8a6921324d50af18a1dc528bd13e15e5093b2aa2923845c93b17a5a8a192317a2d54b12124ea38384b74b45393f1928e9761420a14cc3f9453064745692a0b25a99e2fd1b))))
(br 111
(br 116
(k 0 0 0x0)
(br 108
(k 9 23 0x971292b22564695523e474929724e498a4604ba56919960cb48d4b0cb23c32c9b0cb50427a2525ca46554669491b65081e49c93d24a4ed230d60f25991d11e32cc5048d4712b4fc43996558a5862ab64bc5c92b26a554a794909358d2912a4fca49332da56448cb318a53c5892f26a9e8565390c514513f554598b118a4b94d47417aac84d55518a2e42653d12e4882455912a494ad810c9515518a4f591172494a5ac612a21cab4e42e45555716e8e85545e94d2c2ab93d25295a46159474b097510a254a68565354a410e5e87503a9292c455a3a928ac94f4f42f4c51291291d41d4b129e50848a92368ad8b923a6aa3e5041528e9b60b594b25c2e226a4a8b9116ab8a5a4a56d231532ae09956c58c6b48c8708761c55c4e4aba4630e65d4b4bc56c21c5c8d625d77153021aa637837ad6b383a91d1552e47708e9724940eca12dc48c1c55b12b28a5c8752da52434ea596712e92a528f9414c4252959965f8328c514a1b650961196354639922ae09d14f2fa584b30b614f12c5445dd2922c27d6f62c2f4518d627a584328f62fc1ac57d8b23c4a44a54b66c54ca589d2bead84b824c5faa60a55dcb68bf1222ca4ea52c189526d252d65153f14f055d4928a294a14d4928c714b0a35245293f54c0a50b625ca15ac2855b1362b62394b4a44942749116b4f42929e8a21842457109d5455947c1295445117a47d1d09e8cc8bd141244505811942747d0bd1c5250911461c464ac21614e49e84aa825544953514153ca12a20a514f275251614fc948b1a7aa491d4ec27e2fc3ba4a4f43291f314d7)
(br 100
(br 98
(k 9 20 0x4092b6dc08117d5112125aad8bda7a47d230810811b48e8ca246288408a911f2b65697930a15c4bc6527a2fc1164991f48c15a408da9f84086d1a615a2a214d3927e0da9e92b48c2054d13f06d14d48c81081144ad8cab78958548204434ac6591f54c0ad8ba40aa64cc6d9360fa9e85097e16f2b6a992b17e4f49989369c23e4f4b79331b647b164eca488b23e23c5046d936ce93327a2645f84b0ec2c42bc8115c12b282a98532045a8571462fd7d25c1492a24597908b4f448d1f11f20c388658da5bc49aa65282142d89315e4085f8ad27a1646d08311623c5255b152528a095b23e2bea48329964b53f0ad0ca4f41949ea721512b63293d2b2205432569181b45693f4f44e493865a7a23e9f95b1947289f95215a4084f46d0be11e2ec5494a5344b85e15a4f4530a92fc4f52b15c50427d230fc25cdb5142929e85dc6d25a508e0b1a60c60c509490535dc4d92b25c4f57908113ea88a4b0a1165651f0a8a82ad84bd3d27647cad959139544545414fc2921844893e13e368791522b6a094a13f52452c56d4106929a508511641f4458a9122504a509194d272564b3a3e56ca08da13f5c4c294d2b6142a089f14a2a22884a39449481052a72a18a69b6a28296259730caa686589b4fc2844ec9f0a925ca88e54f436ca506d2b427d2b12527a5349fab62a22a47289f0b256d235bc2dc5086711e2fc29815a4096f17e10231a7e27ead8be040ae232d1f2f25bc959331b41949f1b611636ca51cabe93a28a08f4ac36aaa4948f95904312d196a995f2b29e83289088711627a3288f2b236836a565254d0cb11e2040ca458cb1b53f1232661a827a908daad87288107910a458a495b4ac27ccb25c14d1b432c9727c728a211e23e20c8b0a611632c7d0f252856c810ce2944f9365c8ad8508a948426d3d1b627cd5)
(k 9 24 0x5484597713a05723caf88eaae4bca292e5f8958a904f8a9274a98b123e194cb08f1966d865a8a24276a7a13519622c7691e3882753f12b1da2c44797e4844fa4a12d24a1ac7693e6b8919020fa6a8c70cb09584b9964e95227c5d854ca50ae2764e853d6717721c13a9995f25d3536c53426c48cbf2744fa5e07d25c3d8552046a89683285bc66a9227caa95328a9aa9a54426a5155b1aa5842769a88f1aa1d4525554b4505511ec584a4a7e2c29181d535484b68c594b0fa48c4e8a088f1022747b07b485253b46b84998e50856c8f13b2ee28252448c8f13f15c5f3b4246458276a491d1624d53f3b44f93a162368db0db2ce47c93923294246151584a293f2ee5248708759c10d272ae769330da408769ae14935c97883102474908b1246504c72b40bb4ac72a460918639769589f1793949e93355ca7845a3e9c818e9594f27a47d2313e9d96706b18e918591026dcac9772a64ec7295f2c49989f4fc12b53c4b9772ce4fc8f91627d3505d82d6ab8b729ead9652a2a682b95512d2ec7290e265230c5aa29d91f266065c7b2562448b48c5a93303e8727285098e47d3d24a9084fd2302c45d9164d5512b649c998c74ac7293a5244e44ec9cad2534a284855123e9193f13f4d430e90a564cc2c4c70c723e2c4999391ca4ea3a12331c246a893d4ad2f0938276508da4e87929629a5d89b4d4a28ad27a4fc5a91d3b42ec52521354b9))
(br 98
(br 144
(k 6 13 0x54c8f0a94b423d610db2fc9e8589720b14b5512e5592d45e8a517e8f86da522ee698cb24614748c968bb1424ccad8db354354d7)
(br 107
(k 0 0 0x0)
(br 105
(k 6 13 0x23a0be20cbd01dd753225658b5b45854b176918834a42569191d252246b094928e4f44d9728f83c8af1726a8cf)
(k 9 24 0x418b92ba0ca9188332cad9432565e5452b209128a4ad23554a895f12323e02ca3e91a8a5454b24a474276564589552e52d15913b53495852cb94f44ad2d2861d48e9252d415532ca28bd122958959724f4a191d24a47d4911d2fc49479132196172d28494bd1aaaa8aab7266c20c354a161c0aa92e5c85b48cb102e44f4a10b91946aa3e9192564405ed5929a19465aaa5c8a119a4f495a463557305e81eab2494958cd48c25c5b142be820c4c8a684c9422565846558c588b312b25c5f55927a14220c544bd0caa193b19691a9629a25e58d1f19e48c47ca69235649287508f2c48e96a09d825a963b87b0bd19416291a5652417a1fd235548e89b47c9e847ca185ea7614348c52a9626cb9256475251aa3c8a68d52e65f81434952329659ca49724cc5f86aa56af86585ea4a26425cb105aa465647291d47c5fa5a9c85f85099617e928ad9324e41265f966524584a98b2a8a196ad9254ac2a5232862769e8d55041430a52444fc47c792c4bf0bf2c650814950c9faca929571320bb25654a3e284b552c28615233c9fac62f6a282c63d96512e9594292a820b30ad9625f8bb25609750ca14944cabe23e1429592728e5c9330a58132a48f23b9410ada824cc932fc518ab94b14109b03b97ea5852b0ead83b906b18a6ada17eaf83599a509b623e4accb25a29617e56d590f228c4e53d2564b41e42b25f8a30f26447108b2442eca147c4ac20cb688747c56c8f8ada9628a56cbf9412969597e2b65fc23eb08914955958c22c9295b0ee1252b65f92202d9228f85f8d6a18a5850a4a56ca38b228a142142a2a4a9581acbf0fe17e28d1f2b429622d1f4f4b10528f21325a82d5251ac21d911255dc21d6d0489255849708fab24aca312d4f420c519255142b64acbc98510e2643592d58ca112b11f284b12e44accd13d2b227c5a8cd2566592748d29))))
(br 118
(k 9 25 0xab1a62b49292a5e86d09495a5049194a028e8fa624a9232421645114a2b4b52448f8692c2164b51565142f48f93517c34c7b0da2cc979330bf0d29189a91f24e4cc9787524694823cb50bf4a4a524a23e5680d74a4a5166569330b547c98895ade2ac93923484a10a516612b2852924a48c9e99a3946a8474284cd1ca9485e93a2ac6a952242262918a28a115a6986589c92a5a8494a116a0a11e531056a469091e16aac893848a4650c9084aa3e2ec928ad09ca6226cb087d15a49459a3a558558aa82551d0d25a88f94212a284ab4c46993a2426385595258853d2b27612b2729696927a50d2705aa965149a9732865a496a3e4bc9995f14b2564e44ed1f25a4d44e428e48a7617d3d13929a2ac9389128a5c57914525a12219d3d09f1dc9cac25a44f4a39390b54ac32d6d1472724d53b28a50d5148c28e49c25e46a722d5232b22564e52d1231e45e56912f57d1d139296a484e5271424d4a485093929224627e8eaaa24ea59af2be62c35a56246a192f2665f89385aa4624664457cb396a8e92f127246a58918cb2864ccb494b24e5f85a91d47c1514acb79472ce4b51d15649c2d51f2460ee14951c51d232d49394532c565335542fca389126647c5d92f2ce50a6211a544b0846a464bc28e6597e4cc2fd2b0919aa508274a552c4751f4a4b9)
(k 9 28 0x43897262959b60810a12c43a97f36c9b0db2cd2926a1b64ec95a5e50c8f8bd094a865c9270b919a9191d04f52b19c12a4f4cd19e284498548a782445308709114c2491d5854b0a593a958650a12a4bd2d44c41e4cd2c51f0972e407927212a2840a29594f4c54709590e294b909506503d92a4e8a9079564b90c22c2498cf25c12e48aee5ea3e1dc9393d48ca092d32c0b12e41720ee58922918650b91624a8a112324c1fca283b93f2569184a9620cb1752e443a46525291642a48324a0fe2563b95a24614b32caa891a622645886b1550ae2589184b0bc525294ac24e0ae4b97228ea485ca5221c549060a488ea388705149c9124a4e85ca5e4d4244568711231232721289110e28a13925d231235cc969552d24e85289f969274390458fe57425c9d554a582b8622ae919bf09d22d2b04eaaa358aea4a13a658bc89293a2ae91a669882547f1345a432871161275652e459424a24638972172178248b24e84d15a244a90988a924aa5a5224c16a254059144952e44ad354c42e4cb04d4b94c4ad09892a4fc9a8b54e42b45ca520a3a4698929494b14741c4928569254a47509491d2a4cd47cbf0912521b612636cb32462749d9420932565092119e5484b52904aaae14723a56d210ab50c4a4b51514ad2d15924e4f495a925d93b055a421210214834b4952ec5e8a148c4393b0bb4cc94a6212919e2549191d4b415620d2310e9887947c2546785d9494848f87934c5f9726a845853c24c6a8ad16d2ee53c568b31cc3a8ab50c5a8cb13a508d347cd705f9520a925a999530f24ec2a62fc32a968f809547d4b2d49132c4c8bd162116918ad16b131266a5891a5a5249497235ce5))))))
(br 118
(br 105
(br 116
(k 8 25 0x56a564b436879152a496728e52ca189510a2bcab8a114a4c49d89989693327626255a8e59d210cf15a8e8475332764c43052d4dc48450899a6e55c578852765a89b92b18e5885a85852111e4f49b91d1213052d15a2945889b94306093b1692d53712a90953284514a48a514254c2fd3712a145484b50609374852d162348a3957142958588cf0f6304988891ae4b4854bc1945a895a3a2860e2114810814acc10c110c294510730734ac6d05da863d84d4812240da2548113b2254d13d112292a68b794929a5691e2ae52ca487b14a23c9682243059715c5288f4ec5dd2b09d95a23cb98a52ed3704083a0ee194968925449b88f4c44ac9894931d27)
(br 96
(br 86
(k 9 18 0x28aaba5654c11e64a824d45182852b4844854d2721420ee1525193b55c90a522ae9b85189ca7a26a5882d56d16b48450d5528407748458aea4e499a762762a65890693827d2916c16c9d95714e4dc9390a047a4e28ca127a2c457c484aa89da7a5345d0a914218c55d2728c286aa9623b8508b616242ae62822843493b029c770d231ca314d28690850ca34e527031ca319e1052727a4ec9085b4cc42a9208f1271d4a587b1272444f5290fe518b126e5e81985d03a827d575540fcb517404a2e961152c988f4f40b54f45d05d49c479752524ac4f1330a111a5047054d514534a516a908a6a721372664ada711251c4ad392765886384e4afab22a493a963161552525858528e10254a9624eadaa62ae2c2a0a56518266c594d2b649ca325612b272aa849ca310ab684f4a415328d2b3365153d0d68ba9d89488d26e57c1cd691920e65aa4203b9461ed5724e4dd4b02d03baaa558a517a58a868f8909290a188f08e90a6e28616c4f13703c2722384a26e2968faae28654d2703708e5489388f19e1d8535630b18ea2d4a2a424a46497f256c2847c47d69192a283994a4d413ca190a53814e4dd3b266a284ed452842849e94a28a34820b1e14a5143292b52455c9b9494d41362585b2d416a278b12146711f31d2f)
(br 80
(k 9 20 0x23e24226a2152917a5149b8ab26c4dd7302ac13a4e0dc6310a1cc3585f26e11e334674ac11e938a4a564ec23c9ba3e242989120894d4528650752444294e14b4ac19ca309a946a48a5ab228e9083092136c770a32421755249893525a23e9491207765dbb15b2961569892926a4ec4393326ec28aa8770b3ade54d490a593b19aaa9a91769b84ed495e46156d14b16a48451a629383281951f5549b9495cc21c66a6616d6f3165f447d530654a44d5371355d4aa83688726ea284f96a085334a50c92ac9b53449cc29450a38ca8f8114a5b82c297b152aa9354a449c94ada0ca5cdcd2420a38ca2e6b7a4e4d43351f2425154909a83292723d490e62ac209792da4a5bb1492422e6939292245fd31064aaa514a093724222419aa094524224e28a924c5a908f0db26aa994526226294857ccd14b4a5554ad4312708f524399451495cc9b84491f26e1471a4a1a423253114928a958c692b28a1d4649754a52f097a5210aa282f09b25e968979124842446488306519a4f82f06526c6782ea6e8f84f85191e4a4751370cd21447c31a9494d1d52f0735546146510423eaa8a3929194428ee0a30774851f2d42763348f1211cc2424792d08f504a3abe2769b8a284b0ca558bd097b0a1121d57515d295294ad61)
(k 8 19 0x650d20ee9a83b85d10e1a47506d2ac2ac3a94916c47c85224668a52aa0491ac208b10ba27c4386d14626a214894c41ac448369022443a84499a1d4959311b65193b06d2446903894604d28c408711d4070a30672344e4750269464f93b08c2241d90a1221f87707508b27cb51312ec4f4488652624bc5197a03aa561464f80ad3d2f4429120ee1d51f07e0ea214448e25581944ed2b09da56978534c46694a478408a91622d44689106525e42847d2f28a2d47125a25ea483886516a4bc4f46686516a2ca7214d47d550c714e4dd6112955c10a979612ae146292a28ab08d24e5a8a283ba6e5885190224e4ac9784d1b42765886b25e24e5194a0770ec851c5310478d206d1a5290b633c5580ce3349493e2c46506d12f27c2ea6a0ca268be92d0f42621a91f25223c269455040ae8f8db06521cb5051d314e497854a9213ea688a5e83582c99a33c852249b)))
(br 86
(br 151
(k 8 16 0x9e9610471ae4ec90af60ca2854b12911f52d75050a4249c296a38489ae9482448f2429bab626e8e8ad92752428e394810e527a56d2928a54c18d4a5690a152d37514b093e29d5b2ee4ec2053715b4a4286296458e62142055b2b2b48c284f87f22c498a6a762484594723d1f16d26e47c23d4927a54c9aa5613d56ca6a4e448908519220e60734a49123a49d3d08b2562ec8e89214632839a9223e0c64096208928c8f0b08372fc2382391e49c4894252856d1f31c5cc16916c90a4e12716c6726e29d5b0938b52245387f4ec258a088526e5d81b93624e26c5385aa8231c2ed372a4cf)
(k 9 27 0x24e0a4a4e08eba89e8e668457a525245b5532724d41951d316514525330b131ca0a86192b08f604a53b5552727a5853756c2442ac519534f4589452924848e9612941ec5f049d292e257ca98a12ba5049d89994a5149c93550c272939792822855b0b4a8e504a296b27a52c9a93b52427693a6e12949d212c2448469352aa474a093b33c2aa999632be2764493d12952c5fd770559161560b12724ec2bc912d2aa9811555e431eaa921524478c908f15e508f6ad8252284729331ec5494b56cc09ad2aa3256127a05bca9a525589493752c4849eb0209a60494a76156276c08bd5245649e92123d6902964dcab60d6d161674585851211464785d5815255b22435226e4848e922a085053d614bc84891a0e6328488f21694f48112152423ca10910a369c4faaa07f1ecb12954313d33d1f04844593d14313d4ecab0e52e29b89b94352c4dd5b1ae448a989d85e88e08ea48c750c1d48f08526a508d71ec0b11ec38941524b59572962ae4cd3b142aa8aa93b0bb5a4cf0b12d62acad94b11226cbc844a7a52a4e0c75c44dc6394527a5882c5490588f6205a90731c4a593d5049082b6cd93d24258d490a4ad22929b9414ec162a18a1a8248441890b162524849cae627a4e5635b456d3314526e5745592918350d4b2244840a6cb98111e4a48903d9522e8bd1210731c4690c2a82484728652aa308b48e507a146a08650a19565a902b082144dd6d25210ab083a88e448a28850f64783b85717c1755508527ca10c71492d222c1e9121621cd3d047116aa8448962c2a585195626c484b08af284a512112728ccf47c26649c5d3254d0b089116247ca0951276ad9550908554428b15dc8f94e19c2feafa3a2dea38a9a4e31ca500cc5f8ae5294129661c55c670ee35c5f50d2b))
(k 8 20 0x1ac5a93b282204b093d26c4686124216a4891212b1222149d97a4842794a112388a39210b54ac9491d0bd49ca10b52ec5385a8bb32447c2924ac890a6aa639452d454c426ca51274f48114d1124785ea5231c0ce5092f24e4f44a8a50be2ac256242b094b0c24084792b24e558e512b3348906da4e4ac998e50a72c4c5a620d72144ad2f23aa28534a14a4224c750c12249c388e54c45a85f1520b51564f52725216a8f8e522466a7251811e2ec418bf4bcb50891465e99e142266524194bb1062c46ba5e14216297a3e142528244448d728d390a12144bca90a3a8654ccd1ca3247b))))
(br 114
(k 8 20 0x7b4cc9b24631c53a522ac5a9822524749194617e569210cf1829c8161534979432b4639254849991d19a58891a621454944e4ad384129494c108d31c7093923a4c4569212dc18ea193b0ce1743893324e1c24c4a08710559ae9ca463045b91d2e416348d2518e2e496848ca192f2c2204a09c24d49e95929e494a316e304d10ad07f16a4d8948a5973282ac9222fc96856852c1843f8b25595b0ce06eb7936056a960de2bd2926214a2b5632b61e4ab16a48898a729b84884aa96a9860a5e1828f83041cc488488929365844a54912aa582cc9124e4e4ad13a54c52a6e558a58bd2d45f898a5a44824e4896a225431a265831a2ae3e94e2aca488d02d94e2344f87710a0ec2b893956448a94a4c9)
(br 102
(br 106
(k 6 15 0x9292b13b0b0a76514a10da0c09231ec2293a234aa84695e9d8ab9614ac27d27284284aa922142609521820d61bc5ec284952d63d92b584c903d981166999230b9a5660850992928ab8a536d29)
(br 96
(br 146
(br 148
(k 8 20 0x5e93d13d07d4ac1483e86a16d1f48f9731048f07d2cc29c29c4ea92a796111f192296214b326623c3245cd4b0854cd6b03691e6d842a564483244687947c32485102246052504bd1122343c8851923e9360d626e21420ca48379125e84cc852dc9b0bd13628c52891a3e1340f25e8452ae58426c855b44ad5923c1664284197a2d85184f90a47c23c95a9234823c7b1b652c4f8a32bc114b886d17a09b2964489110aa082094a5849594e328a78b088719448c53d6b17b246328f60ca0f61b454ad6448ac85e14f604a3865c2ba9e1eca723e9194728ab397710e28e9995726e1474cc5ec8714eb9a9609f2466ac152dd94d6046714f14951c870a38ce518144a313e23d3304f8ceab93726c26c9b899a965d81954b17354c4d92336c29c5fda71762e6bb9374aca1)
(k 9 22 0x11a2743c8a92969687929a274a58a929c64d331663242742751f17a4b41e4852241a4468958f211e648a39c20d2a08fa0c91365649d2664ac4acb696329aa094228e4cc2ec32424e6493aa4879534b194b2b226a9c8e12822b814ea08bd4ac5d89699252c998e1124384ac8b1a565a4504b4a7252c9987099232841895a423841e54106517a448b320413a9ca4613921cd11570d121c338524649214aca38db26629a0921645046958d231215b44cd391331835055923c24227e5653947cab89ca5a2844b4c91470c95349994b24658cac887272a493a12d29c4d847a8e2a4e15842f4a08c90db26a07b2565ea8248c4e55f0a0ad2a68ba9392c65649193352418cc923c0854d4a3a7223450829ea3a722857119260c52437a9a4e847844af2324235591524e4e154c0d25eab25ccab8a6a429594326605e8ca5c42c845564408f20aa91f194db51c36d9929e5a429d231a228248c14762c8f9672aa5eb2e28657803a4197a1068f8be55c504578d12e22148d12311451c918810ae34448c8f1e5391211474e4689412a457c4683e833912478712f25a4535612a610a408188ca48cc90890830af17a328a311aac8a3a72204549c209c96b69ca75254502f52b27e5354131a4b4cc8b88328d2a9a5ead21b64cd4709d282548438bd19564ca196927e9c93514f0834e4d11732964ad210b105926c9c8a938537))
(k 9 22 0x13b594b6891a7a27411ea094d2b211e449370894e42256113a9689592d29a324a0a8a11e5289684089d11e9c8a7282aa8152b4955112214649594b4a11c223e11e2245299514119458c709594dc0329c2478c926ec29b52461412241d4c90bd385752152d050a5aaa84dc652aab288112d5154904ad39143324aa945102a49374d42a410e3e91f2f29e81954513d5b49d92d2f22148926a03e85512b1463a912ba99514a292329450bd55411e10a4d8fa0c91d423c852242566747d5542046514a9ea9a0db27a53c7513611242844a6a29253c99aaa1949d96617a292448ba99229c2bd395ac4b436d490c92149d8224112a4aea28c5e91e2053d32a27a9a8225490aa0ea3789b0f22929a8524c92147d0c9049cc925644977524a68b3282328a50db55557011a32475524325355d4a681d45a535175324da9122a53d0baa7a5b5a532a5543285494ab08ba84489d0c92140672de428bab2a5656d25a1a5491355c4368a958457cd09771b64ed450575d4029b53326541284913a3822147d5240e94533a5854d0795545045154929a0875544d8892f427c6d92b5c408c2bb021555352d036c9d92b515571552f56d0aba92ca86490a5846505248308f26c42a9a10ab083c8455c4a52852901a4aca5ab09373441451f49b0751364d48914a2cc32a11a28d295844d54d129214a19420a3aae4e4a69952caa4935042a8a1bcb28d7a6a4e451c9aa862dea6a7a095aae50d4528421409b0d45d8454d448d4514529a95842aca5081bc854f42a8648eab0846826d5909b19c578959234a4a12948f1a20a494226c5388530a2296508d129214325351451645b441584388550ea29410a508c92725947d16d2726883453503d9422d2a4927214892740554d48920521))
(k 9 22 0x292b48a6aa64e853495a4248d45015cc92d24d496963485611220c9166294488b12045e8a710e5bd411491cc17a5389b1426b405a3caf24841cd4914d204649c20f22853714d0b319d290e14e416d4dd4124217a48c5293a6882048d136029559484a49354aca10ca1bc15c33aa610e998790af2c69183c8a14a4246578a71664ac10c7b32419225626c9694215e58894a7ea68bd2ec2c4648bb272488b98891765840f25e94e1452a632883141284af12a484648578a694e26e2f4a9a8217abb9470a10da5da7e26e0af5853f2c42ec9b3848f0b1126638142a1a7e54c4e54112127e68899a3a13a4d447d1d2a62842a468947068a3a9cac231a14e9c97117aa48908a114e344b148c2546894a1a224650c9f87b15254d394b414208516a509475844aa421529e89ea4e0895853513950428454a5aa68588d131c0852249fa5a28e5392714d4848e9c22422c2b485154d23a5484ac892742a54517e644aa92d332a696956448d8b0671214ac5c523286a089594d5bc14327489152688a5a921a25c49f85856d28a91a720af484c709b0508ce1bc4893923c2248e959292a29c254d25087050a7e24a3394d2a436c998de25a5f9214a4a3059a7214514a6d94b48424244a9a55429216244a424b49ca7a0894f54304188d13a194b14945f823d4d14a3c890859a8a54c4989093a03994b484b32242b84e94e31c484b12a42242a5610f211f36d250a92769085492294816c29427a522449c8711290b6a0892a4228ca90ca31c4792a29a13f4749088e93a29a949121764a8448b4a524fd2508f067514b33240da478448ca0a32249d38431c224639574fc5293b344b7)))
(k 9 28 0x1392bca49552562b51d1494942b56d0274b925a5245588517a9c83795a15a689ae12f3452316e15e6089c91a33c23c33cad1022245488516e2c49896a0ad4bc9192d4a415a2e41dd5735c9392d15e7484c4d720c23c979aa384c71920a912b1a228cd731c31caf0c733c7492d17e284658db1c23242d24185685494a1d44393d2ac14650ac226a4e8508a384190e2ad2d2344eccf0d11761d49aade4796113a51494862cb489f8a34b4d114e2143b9562b25053325e10a274a0833ac233c5b87715e46abe0238b7a860ad21ca32acd10ab4ec34533256a592704ed2750c286939764cd371630cf0cf08f19e998a6a4eb287f1455d45790a19e514b98a32922bc5509d0418a111a09e3496d282a499e1a2548caa521e4a51491d427455a6a1125957125628e9ca46050d4b344b79572ac28e5596f4b428268a7620c28d2b24e4cc4cc93a6e8f828618c549294bc2352b32661cb789592358ca123e14a4a44d53723e5145d9572bc57491a6609d0e628c94942a585d8584a525e12f515291a42d97507212415e509232ea2cc248ea0d23796526a49423c4e8b79424a43795d092b48508d11365483e89588f0571b43a94f2846889b1e450c284bb20d2d36c0ad2de67a924e44fd1f15e19e23cab89b282939592561e4b51d208716e4584d5292bc29c9a8538ea5d85d83b95722cab16a648b78529a249c4e5372964b45799602b523524cf23e3a4c709b8fe55ca59450ea1d22ae92897aca2b4969452ec1dcaf1462d4e130521))))
(br 116
(br 150
(br 103
(k 8 18 0x12e1364a8a38bb1420ee35c598ad1fc2149a829d4723e35c2854f3049b46c46c2b49f13619c458328952842c49706f28c58d3f2342a89a85893627c4287723453846942608831aa25c6d04191f14e608a126a5782aaa284d25d1b1021b4568850d70fa46982154ac84d8c111a354a12a4284144d51875644a8565352a44acc10a12c44b98e28225c949591521629b8b31967289b84cce50fe548a70e525c518d51322f45097e1525e4810de5ac2a55911e1a4468892aa6a9532562829a9370ada5e6082ed2f2c4d3)
(br 98
(k 6 21 0x4c42b29893d30a5dd1b394205611964c48527e46ca688b0f20fe5489fa3a2bc4cccb0be2ccab0cb2d4479371c2354948988ab11627cc29772b2698d9)
(k 9 29 0x54cd331c3942b2729534949e9625252f26e1624dd2b09d98e4aca793749c5651b04892f0c149c5994f31ca896126e46d3528205da5e4ac9e95a9092923e0b7053c6f26a4bc44a4e4a9850c116629e5cc978378aa4d49892a615530d485ba9e5249892a5cd3f15b18c0ee4fc9526a5249383594e4684d49527e2dcad86b4ac4d4304b5214c726e15e29e15e3265345346353d294d450d3f02bcb131c9f91b1224c48d09715e15e598e214f29c2bcb32e69395f3942d6256c18062a48ea4d460a7e3623585253f2c45398e18e8d84d4c72822c431cc1136979372b41460c6234af394a593f0af2ac4dcb515f46c5d8c111e9082042256b14e0e25d95b090ac2614a7a367289b1822dc56a3e0950958b12924aa4e4c44695131d2532407550c5398e4bc49cad2e656c4789b1662fca793126e47c8da3a1a934c0ee6997b51c19134d3502544f16a102579a61b443a5e5bcaf89795a26c3c8b52a42b4558ee9088b2ec4f8b327e224959272a24f494811e1d82bd4d29c4196108914e2292232412e29ca915e2ec568d3192408648a18a49a640b0202aa6a449492ba49c48849c6b11a18cbd85944d27a5594e2d420c4cd4916b29cae83aa562769f9525082ac9594f27624456a3a3253131c8f9aa2f426a2343045bd274ac4f424e5a8c12c24c4524694ac7f25e29c4aca49920c92562592f2c4c711247c4d4524958959824dc7f0c76acb7813e3fa6a8f8c908326e2843c97a18e26a8f8c92925389e92b166192639628d8d335c135092976234af4849391d0af4a42ecb528e8d8b117e27a5b89a94e70816a4b88d10237e948c90379521569f89914e09706549d3f1166649089faa65aa6e14d50c649692b64c45495e0fe2d4438b714e1524c8af4cc0c208a0924cc5a87f1434fd3729a4495217c4b97e16a1162a454d6d4dc2cc5388d49c1fc53d372665bd512f4e5162658d9)))
(br 100
(k 9 19 0x2360519821dc2c48b08f4c424458a7eb68e11b41d46d1dc5384d0a64aca106085b13452c6d1c22ea1ac1dc891541b48b53416d1553f1c22445391b0a13045d10a4a82985891215115e244695340da4489a0ea2d24491a5a819c8d15e6a81dd4b1061bc4c49392f14325e256b78979312869f927554a591a17206f5642bcb6ad22aa6a1061bc8d8a7a6a0894d48f04f11e938af18c0aa9f81b53f52c4580ad472bc60ca5a4e2c4b703ba4e50c468a895e2aca72b42dc938e112716a1bc47a9a4bc6a8852ecc718a0b34849884c4c729e49c8f863a424a4af84c452a52aa84c5294dc4d51b12926231a638ca094a9e6385326e46c68aca468ca8caa4226e52cafa8615f29293af25cca786586514623e5385594a9a84dd2919517231c948aa26a49c6392918c6d0b913118c5d0aba525bc8f93926a4c44a52114b31c4a585234286948a2a4e23e5ccb693f4dc9c95f1974d47118aa69ca252484468d12561372527284a4e50949ca60985262bea6a3146a92515a5347d)
(br 95
(k 8 24 0x23a9b885344548ad09ba4a5882853710a26aa484bd3b0672845494a11b2769b92b2e60ee5095a152b299e1374c4c513318aab8d709289da6e528771022b5470cf354d304dc6b8cb2a623cb14949492123e5a89982a51b1069d8ad1964f45b9512861525953126a0a691299ada4fc9a84b8fe2d21121351d244a29961524d4bd1722b458858a360b15255f16a545370a4a360286999122b2a89524fca29960974d51d16627c5185496a46c58a6e2e52513b0a526e678b50852b45c91d2369482953b0cb474a08bd16a14a8d8b948449427e8e9021414951b2860af11b17f57d57474aaa6262827e50ca8a6e2d42d54532c266548c52724084fca8a6e204514bd2de2c5250b54845c852a525cc8d95f47ce5)
(br 105
(br 103
(k 7 13 0xad46d1b14a4796713b2361ad2f23a8d93b25e59d8109ba5eb99652b60852764d5672e61dc8d93615526c9d86b12528246c690ee2369b94e14a15b4bca8856a660a746d6f4dc4dd67136508b99590acade1695948508d2cabda5e1623482844f8c726e2a52f1369d8770548850fe9b95a2666aa5602151b29d2f2ce20cb986aa561dcaf)
(k 9 22 0x6bc4d4c50bb4cc5eca73545b9271314f42a693a3a12a5a85aa4a12b51c26695a4e29cc70494d12424ac6c85084f4a74746c8b549c294bb67c7289392b31c4dcc527c4dc628d718e23ca38fe06a8d923ca2a424f4958b71530b91725393316a9b854c8f614b728e56d2523626614d4dd272864ac5895b1aa8e8e518a053a8e4792731c1b216e4f9774dc4d92b2b650c7f1672b62d2056a425da666a91b0c747426693aae4ac354c52bc27a9392b35d8f16e50c2ad3d1b22ecad94d27ca29470a749424a0d12949296e2d5590b52a4a18c54dc29c6f1aa39423a958ad14e35449d4331c02dd59365371569291d2362864dcc50ada8e50c9598e3f863853ab616a2b46ca565045cc4ad271769a9672ae24a528959aa0fe8e95e09a9a249d5718e494479aebf8688b71a26c86cace2c4b891d1522b5370d92b64752b01fc5d8509b29b89b294ab95b2869a893a8e1b25a829a6ca4e4cc959aa12529d1b0a507f29cc51ca0d91bc2bc2bd2b51c4ac256418530f63545695e1ad271551b22bca71270834ac9f0af0de2f8958fe24e1326a91e6385884f527364d75bc2ec49cd91121bc266344a74748d92b0d14944f87f0a50d9494b701b4d52564f43f9b227c9a8bb2d427c29c6a9474c4c516713d3145a95e39424e3585b31e60c2294d32e56c3f8a727646c999430a751c7298e0d949c5c94914e52ca18c735d5f13525649c262529770a526e9a98a24e0bda9a2b4bb24e5145595e1d4428578a48c68e8c52562246c9aa0588b929c9594a928e5143072906644c386b2e61425397d604585c305689a89a41a5627a15a2e443a564788d8c6638214d135d2f))
(br 90
(k 9 21 0x94a364ac12e1fcbd2521124a85ea6e2a42568d93e4e51f2662bc5b8514d72249ba3e2c42c47f28e4cc35d2911e27c5b8af49c92849d3d152282af94d060a7a1374954113f4949a8a51824fae6282b495f09aa524b83049a93e2952147c08b4951f0a108b24214d2ed3523d371365b810e939aa22c6094f27e4bc9a91b24aaa94b14f0b5a6a8f95f0a312b2844481da6a1fd3716d2344d89f89ca6e54ca2a4e09b47c9b93f11f2ba4f446a6a2b69598905714a3044796e49d290a505855d27a8f9854d427e92a4e5c82994a4fc4a8b308d166254c14d42b2585352243892b29e0e628d270b314b23c7f04d51f14a4ad8726c5bc3f99b5ed1b35cd904ac3f8524488fe4ad1b1a4978a101069aa7a4ac7549c5884fcae9495445c84f47f2b64bca7895304508b1214d715e554c70b909f2528d94b394494c500be9aa3e2bd1b38424a35cd904f4b70b74d4a69b227a998bd2429b8c515e47c234a68a58a6a8a328aaac2252a99691252ac2ad4123e06523e4b8570a911a37812e348938baa6973032a7e5e88d1fc0571fd2753d37394cb)
(br 114
(k 7 16 0xb313332c0c752d1b2424746593d1542bc6c9521fc0ee0fe9a95254426a989b24a49789f24226a8da6e26c29c4c4cb112628494cb102aa95220c512444a8244a92524c83b94a6581fccb32e2e4329354741cc4099654854956264608b12242948f9253649ea6e26c8d8d125c08933c418d14dc2f833d372b617c4191a53c33d4314e26c8f88d8c552d5f)
(br 108
(k 9 25 0x46c10e8da7a25c9c852ca485b30e4e51b53c236a78a7a6a2dc4ba5627a5b53f09da6aaf88d82e52b104af8958da4fd27047a9627a1bc4da365345442a23c99726aa596d4fc23c2e4b78ca1bd5f07b08f0f2af8d78de938538389724a4974941945889a96b2e45b857c652a64d49294d29252812cb90c12dc5291a14a29c6f0a8a6a4f461c5ea82514cd93f46c13e4683792e0b6528378b72824f4474a51f0b927a23e9393b13d2928d8c714a2829c8958c714e5345b93328ea59495355327652caa88d91f4f45652b05ca3e4ad4f0d0a3eaf88f35c5b88d94a27a2e53f28e18746ca688f49d3525e07d11a13e9f93927611a959ae59c12e31cb99332b2a493f15d4ad5728e1634fd2716b14a4e53d29a12735d5513d52c97a5209fa7a27a4a4478731b44a429553172ae8688428da4a49fada534172ae8970fa2364e527254d725e929212846289286392924232d4b2ac4845c9aa1561354a4c504f429a988a26295617a3a8650de18a3c86d0fa13110e2a4ab254938b70c511b0ac9275fc4aa3e27ea69422f45447f08d8a10c649ca716e4794a06896e0e43f8a927e57c9794a14e0a74f46888f294344b709f1563b8a947c1c48513f25497494294294b088956c294d127a4ec47d2729e32ca58aea562b614a11eb187d11625c56c854f4d08a594f4fc4fd2b07f2565b5771515345649592a14a2ccd1494166be8a503b2564f4ad8ad8ce9a87d2ca1a224a3456d07f4f4294b097aaca366b849cad92e2429593b35537)
(k 9 27 0x12b23e51497a822949a8b724e3840388c38da8f8fe1662b48906f30e6789491f19ec582f49f12a07f2b45b1661e4570890925293d1125e4438b947caa8b320c26cb135c19e9f92f10e49d1d04f4bd0bd47c73276538bb0bb4840890831662547f07f29c589ae6092124a33c9106b91f0894d447c8d1a26093b2422145e8a728c10655c4f8b914e2cc1048e8832f4d70fa2ec35ca31a24b85d95223e0de19e5e91d0cf4d433d2f25249c4f43368f91213d244a71464acd730412e678d706f2eca916523a5549a92724aaf84f4d724e1826892152c70942044925484bd13d47428e468b114e678a50bd49caf12102a442a4a5ea3e35cab18a8d811a8d92703aa625c85c9220850bca7a4bc2e44aa569a8ea608428ad0ee13e3489709da6a524a71fc26a6091b14e18229d2729213508f154ac8851d430972508d513d25614e939626b8af19e384c71452625844d45499e1424a8ad14e12e5591d1a2027c4388b0a14ad1b1212ec3f89e836942142908a225625d3304bd4f46c9d9350ec25c998fa26658d431dc5bc6b04ba36538999066783f86853547c544b89411594d45456f15907f29d5d3445444488d4fc9c92b135362678b135c558e1304036268829c8faaeaeb424ac9c9450834fc589ae6086b94623a5493124a3851b196938b718a35537))))))))
(br 112
(br 144
(br 102
(k 8 23 0x32e49a36126a98a70814dd3f149614153634abaaa594952f22ca36828aa69691824a87d5b49684fca68c92b454ca71362ac2b4608ab2a525504017c954949314e9f94d09fa824489d13f13f54ca6aaa9a892953056a6a4949313a5344494920429c5b9491129d813c4fd6b1252363193b4d4af92b4c51f09584c53512526244851182044a9a1b4b492aa095a15a65a3ec184b84494d26225d3525e474bb0274928a95042dcc11631962753b47c15a8f8890c64b4a70c52ec98ade2c413f595372921265ac59559494a1854829c950ba1324090a09656440a922bd2f1552ca8e8a1a76678aa9352626c85886092a0a730429c5048f152928929624bc8900928da4791208f224a747d4126a4bcbb0c125e475312f44b4d1)
(br 103
(k 8 17 0x4fc2c49702754159460c9309347491a6e136a48979ae2aa13758cc684f0ee568214674ac538d712f0b28ad4bd6b1255f42044992d1ae50d2b24610ac78428b928a4f5492ec1263789725447415a4a8474ad4ac4f8969762c5370852822557707726e92848c8935d1b3041dc5484694f12b0f6204a92b4418568e611a42a6e15c09e1524a89f2b47712e12524c32c9512e4b49794e6089d2bc2344b93b2524f43a8478c14ac5d8d73644bc4ecb59292822b6979552b4d3)
(br 98
(k 7 20 0x1233644b84bcd908914617a6145aab65249b92529e3b8418ad93f1dc5c88924a09f225352144fc9b0574f4970a315e91853c4992e4c8274832b44fcd703f9061e427c972dd1b2ec2b2274448565af50c9795356c13228212ea790aad8aca4a50c9e85baae1125ea3632410aac82144092ead8c916e5c9390a2a4a272568a313a3249aa7e2762f49696f27e13d4e4af48ce50d912e2dcb3)
(br 114
(k 9 25 0xe296a864b4a2a62594aa8af17a146a489182f8890daa18bd2e44b4a28978e62049496562417651827cad132b998113b4bc3b96515e2f5750a312f2b47b09695a4ec978af17a25ea4a9a5ac15a4fc28d2f29e2bcbb14325eb7aae2fa2e44c4aa95a1623b96d15e9c8564a19372b44e848cad2e42b56d17b5e46494917d14325e5c96f0b925e6143b89b4dc949460492625684e8ad2e4b6a7242851a7a0730b955d232ca2f429a5c9654ec2e5410b94bca48811564f4949822621ae26cc111225e4e44d92d1325b45e9725e44e53d4742ae60a3e2dc9285e8b512e0594972463e8730fe9e89f0c92469884992a60855d3d0825b81625a449112988ab0fa20447491a7a10a48847cc126412e4e4c1156214950504955249d13109728cac96a1231121ec7d10a5e9360b31222642cc950fa069524bd50444a4a12a02449525a50438962302928f616e3f81345589513e449390fa5049290aa4848a7a24a5184f8b33240f28e92314698825497262494b52fc17ec09ae1760e648cb794f13d0291cc4c834976b6ad22dac2891af22142ae2cab20495a45b85dab298853d1f4e4534b28bd4a45f5252b4028d2d4bda912657c4f91f192a48a48ab9311565044fa5a23e09e12aa09852145aa9a5f8b2b2e24623aab93723e4d82824da924e89784749489e3245a82545ba9a29a96a8223a3e8a091d2745acb1aaea4a9e13e0aba62b285f929272a4a3a17e3698d23ebc8979292b4214bd14323a17a5dc1f4c10971b4aca9e1265f82ecb589709a24c25c9d0bea091d182a684b86348e96e304ac97753cb30bf4c42ac5189b0fe2ccafa4629a568514c08ad0f25b8bd09695ac98754bd6d026c972c5252e51b0a797204490a2ecb94bc2b42f8b32742469793d2643984e84ec7717627ca313213e5ca8606d0a695529e4f4ad93a2f9290ee9f8b34e4d1)
(k 9 22 0x16a0608b51a64e8892628e8b924a5b82dcd325a014156ca946c8e92307725a9896e9b97623aa788e9825693f010a4e8cb15e2551d46c12312d2bc2bca92f211a2d5312ec4f8b146cad0ad34c929271b2978098a3a5d86b2f229c9295524e568d12bcbd015e9493d1726093146c6986993713d2ec4f5292924dd1b0b34bc6895e0772bc5713d1a24bd572f41a656a4e25a2f42362bcad2ce55c5ca824bc15e3253b34c05697a3ba822e49397692893857a6e4e81529295a28a9e89b25e3648709289293e608cb17626c5c92e1b2044a82568990be26c4b9769a8204ad0a89311729a8971821729c8365354bc5685da4a24a9d93e5a82f4494a9176568710548ea9686991a2e43e8850bd1a64a85e93a4d4a706991b1722754d0929129a9311663044b96e8f82925f44e92a5b413aad9772e4d924a4c4568a984b8d9236588b914d27c9298225e698bb0bb344d705344492d0da5692f092a9aa29a625e8d94f0d335c9f86992e0b534c9791b1ae5184bc5b92534c34d1b2a6124558b92a4bf)))))
(br 142
(br 114
(k 9 23 0x5383e96d29a35c2acb32d62ae2053d09b494c105399212a5143e9829c84984f8933045e91f0c12149297212a29c2d648c9e9ae609471022cc9a9254bc2a4929492dc2e460813e5ca762249494f4c49b92f0fa25e918b724a518988afa4a0ee13e224224989231563b895304978675244f498aca0ca1dc7b0652dc0cd5e4448851521261465485490a2253155c4f94f1574f40920fa0a45d8a95047702a0fa5a88d0851941255bc988ee3344e8e21dcb38ca2cc4f84f98211c2744f8de152b488d1252d41bc7d24c2148952455c2cc9300a4b3305490ce2745a8de9622d936152136214890b32444c8b519a9682d529129224968a9125194b481ed6b4f412e608711f49184f92529e5997a17a1924a49e92a0b1525230a6962b68588a31c425d61091152598604214148b4953134a912a054a5a42b8612224e4297a162948cd192a49120f219242866a5a352518b4a920b5525294c424c4a8a499a4f4b70a492614d5243c89512e26c6690a2922a46689a19c0d48913e10a2520d4469125e85a8a91f42149c8b51c42a44483897a5183c8a92dd252fc1322745a489524d70b72da1d4448a32464c41454b54f1464c42ec9924c0da2dd612825e42dd311341265b84c4632ce51aae2ae494b389f16d53cc10970a31121c44d1760be2d63f86f13e1824d82f8ca2464a4b71292fc9352430e96859cb2b321e460b1a67c6240caa68ada82304a9ac251c4b4932f22ca94af62b629a4b418c1d92f5ac60af6282ea8948304b1b4aa08cca4e61ca58bda5a2fc9c84492367dc3199182c6851976325490c113c2f6136318da07f18c8913154c0ed23089584504c113759d5721422428c9716748c5989f2f4b946c47c5048529e2362e5890b9236544abaf224a5e497912324c5)
(k 9 22 0x24a44a921e45a4095224ab9495ec254634c5351492c2a982543a925524c10448c94c40c6988bd29a30549025d493055347c07530430525224262a38f25d8136305470c124a5394f524112a3ad2588ae8608658c147c14e3197b17e98a922b45846a84a92e17b3549ba622d209d18c55a628fa6a2c4a905486086d5254316f60cbc8a9a762d29784a842b2e4ec5da8e1420855948918ccf0af3446299a13d26e25697927274588af08d27a24a1bc9512f13c5899e05995e4bc4da525e8d70a905f2dc93897181097a6a5b9694dc2792918256c2e8cf2bc588a32b419e4e85495a4d84dd312d4142224579274ac4c53513a4f83b8578f228c318a78af13c2047f04d52f25c4393e6284bc5792e23c0da449312b44d97a14533cb906f35cbb147067a4a5144a93152433ca693724a4b49c89ba62b28a3a6a314cd46c16a12a6a85f89b8d7304ad1429587b12e056877354a70f69a8bb029cad23e608bb14256c9a8b527ca6847caf1362c42845695d26a0a146c5691f2c4bf097182284750972ecbd14d19a4bc4b8d511a1bccf1a236cd3))
(br 114
(br 146
(br 148
(k 7 22 0x2ea13e28d4509f2cc6dcbd857d6727c5043055f5fc24628d5f14715c5997ec0817f604c129a4f860966bb829ac096151c9e9412962d56f0771662dc26d430ca2244a8b73045493e17a5c84b8a395f1dc2e4b393e378be97f0b55744693d1fc5755d6456758ca18d2abe5bd231fca917a11a449a10a9615810b72cca294b0a94c4bf5245ac2dc5149102dc9f3058d1456b4524b557cd19992ce2929aa3e8d8a2a724dc9797315e4eca893f)
(k 9 27 0x6289f89703e932554c514e614970c54fd610d22a42b48929a30498939204a08132979024f49f9312725345149394b27e534bc9314ec9a8a92925051f0ac86289f9322256107927e8f8c129a2a4989392056f12f2ac058a5e5395626ca291f0814ec5f9351941942c6ac8a59570c525c2653f28eb0896a722a45656f26a4094d1822ad7d1661391321768f9312b22a48117e1cc5986548c2b4578a6a3e56416347d792b29a93928e15a9192d1664ed3704b97d09710665d5b2141e46911217a8f85191f17d27255c3c90a4bda105192e2d414c4ec8927ead865136c998511f10a1029faee4c459825a2f94623e3f89c8e219c9786f48c47cb717e304a68ad2e417e5fcb795f2f2ad82341e4b1185264650b1254bd85f85d8bf0b131a268995345ad3d5241269e95213d3045f8fa12e4c45349b1491c44ca5a1612445f8234b12a42441fc3195225ad688d0f25b47531a23e0f63f9774f42be2a51f0936649c9592f611a534c6a92292a39825984d89889a18ccd0ab8ba17ebd94917b292a688fada1f416e9887d1823a97225a62a820a30a92924d8609662b6388b918aa084f91210a23448879534bd07b0b527c2d44c8b11525982a4b30e24b8d18c0879534bf1611392fc2cd4917a20d5b0b14c42a4c684fa7a3e8a69492622c4668710a497e1dc7b1322cc8918a0b555cad4d461411aa4936166302a492d1492b24f56703c9364b49e8ad13c65ca48ee3f8bdade098aae54868d575649c9490bd8765c87f1bc2ceac93d2825e85e456d4127a2baa296d5ac5e417a429122e451852469504568428b111254b022f2cb85b8a312a2d40ecb9159314548711415e47905a8a91e5310969462925e5814e4bf48d1b))
(k 9 21 0x1390b946c668bd11b2b44e56d08da724fc42aca236ae85953929257442aa21234e4c116e28a8f82e4a295a544a393725e47c14f47c5d2dca4aaa0d911f2b539060a725c860a9249cb08891a228a8da9a15a2b662862a465a49f83c966534ad18a264b49530c55143e8811569c84e4ad0863144b8b355448d4910a2248da6a16e4e42cc2e4b72a62c21947b47c2e4628d12863993f0990a92e439a4623e9b8c124e2ac4285ca36a08978991564d446cad1024dc0d15249917e2b42b4931b25045e8af48c3891f16e9e84bc9904b89f46cb92aa3146885ac9c8f62e446c9ca462244dcbb0572cc6895527e56835c6893227e5692750c514b74b42cc4bc28a598488f6a68a92b45148913948d2904d47cad12f4e44ec47cad2b22e852d1f1ec3389c8e24d4a394118250c4284e55f0de16e9796f15e2fc4e4a6a3e5752324e246969292c246d3118327627e3048d86f15e918a18c14f446c5f53f1231444b94f0de27c4fc3794f13e9b86d12330457a722361565348d95a9a8a78bf15a1b6a19370bf2ac5793f4b417e91a622dc2d68d9d512e5349f95113715a2e44f54513a0ee8d8d148c46c3312d27a3149a8a71d41ae91b2617b35d312762dd2f1024a4a3))
(br 105
(k 8 20 0x2dc364d71b647c5446ca36515352524dc8f8a91b63d82928f8b111b1ec9797e28c5797a0bd2c46b85e8a6a523d91f17629c24c9f1524acad025454a4a46c5d9292d247c5352d2b408f2449585890a5f82e92917e17693892a8e2c427a57a3e5682b49297e4f97a448508bf17a12f254d71252245f08d8811622ed4d1b666812a5ea3e1252c4938bb25e6b8b719a6089a89b25251c5b85e85e9625f8a726e47c47c519421822847505f97a36c8d25c25e8f89794726a5482b4930872a442a520934a4bd1b26a82b51b14515a17e15a26e95a8a10ac29022d61c8b98961b215a9597131a2c4c29655640da2ea4a13b2b423ca710a25c438ea2e69a8d54bc494204588a95949b853a766699e0852f42bcad19a4e4d1)
(br 147
(k 6 23 0x14d1b4af89f30a4ea6a4c95f14e9e85398213d48d5517227e56cc535c979313645b8ad24a47c5f8af1aa2f466929)
(br 108
(k 8 23 0x54a7a28e9e96d4dc919290c2a7a2ccb8a72354a498a0d54f55d09727e27c5091b2524f5350a95543f88711e534668a6a6227a09929c3b8d512a12c29c594bc29cb112e21c1d446c4c94209e2084b896354166548ab1422563b8a712e4a8246538ceb384a8d516419c46c5d18232c2a4d54f4172948a90a946c9190e11b1d4b151c3544e94f12b0d6284284954bc438468a146c2553509593a254354a112f2352927c0ee11e5ca5e5d86a99a6783d92b0a7a7a0a327e4a87f4e428c7748c4786299612a3043f8509761822549b13e2922545645728c27c4a9720895244d89f14915b4fc4dd6f13e508508952e48508f07d2c46089b1461b49d16f17653c5c89f3151b35c29a13d4d4b79494fc1ed3916b27e27cbba5627a2ae26e9fa7229ebca466b8970c2a72608cd1aa4bc989292d45e91f)
(k 9 28 0x58c92a3e4b4ae81634fc3192d29d6504a8ad47c3192f25a4e8b28da5e53512512d5049d8514951490a12a44fd812ea5752504c8ad182a08da24a9b95312526e9689a92d0de9daca14e284549590b62bc504254af2ea274224a10af2a42652d4d427e54850a9209f92a27460aca4284ca5aa3a5e1822c6929491414b455414e4284e942b58a4a5a4ec4dcbaab297ade678b084b5455ad2f2be5ecaa96318950c5ed375941422fd655240af2f650d2f27e4dd655641374bd2d0c152492aa60ad1af2da508b888914296a5e60d4712d28e9d84b93118263c25c49a7e5351f027e43a5e58d6509b5e44992d27625e9ba56408968af142214214ad2c44b42842844390212e4b49b4bc24a9fa8225e25cc12ec05929d1f08f9521e4b7a625e8a086792a204c50508ad5942dc4c45246532c5189595aa2847931554284890650a12245c49b94b2f6989392c292812d2844e4ad1956512f254254a30ad2dcaa92509716e65a9a6d8d133494848cbb0ad0b28da27cb909e8ba2c4a106b90a0d72154512f2844c9520da2de4949b8b92b446851c8709f4bc4e856a7aa2a5a15148c28e5149b8551242745f4bc1fc9792a49426cb104f9122e4d73042b421c2252f1625d84fcbb12f4ac588a294227c598c512a9b95e678b717e3545e8a2a3e12528a4d44089aa5a1424a8a093528a548af04c4a126e0a15b45ac7b5252f087564c897d1614b43789324a04a942215592e2664368a49325e4988969525f5350cc9524b44988513152431889049a8a26451485292bc85496d56541594cf13547c5e99a4a51b09f976334b5)))))))
(br 106
(k 0 0 0x0)
(br 149
(k 0 0 0x0)
(br 105
(k 0 0 0x0)
(br 114
(br 100
(k 9 19 0x13e1c44b817248d5112328d1d11a49ca188ea6a23a9485993b24e16691935485390b30298c39463597d2e62142bc7d484bc8ad8b34b427c31caf2c227a9493729e05b31c9189d12d2e49b89e92d26e2352912957ca350c389a223a2a212a4d4c715619549129554224638652462ac9394326a9882bd2718e4d4558a4a4690982032841112af8b0a6a55453c4f91f4f45c96613d2cd21015c911720c64fa421bc2cca7262a189091f4ec93a362da5445c95526a2921331463644c4518951b22b64291aaf80e26743ea760ca54a622ad35049a6a9ea3a2e493a3611a0f65a4951721f44f53950c5449a9431562a494a465f8428214b985ca76918ada3e57ca323a1469698a2a22ea52c23a5791f1692fd3508b1392fd430ac11a8d85725c23418d6d18426eb694d046a6e8e89713546c948e21532bca593f23e27ebba4e18b50c4fc8f8bf49c49c5714308b2fc5dcc294e2d42b47c3b89f8de25c8e84f524272a69652521f42fc248652da15d5523a3884b85554d25a1dc5fa4e17ebd91d2dab083291d0948ae2da32aaa2ad511551374744e8938a8a3eb692d2a49514b0ab0ee2fc9d94d2520fa4e95229a4480ac890a9584a6a6a1122fc4a4318fa51d2702c9532fc9694526e1dcd489530a46c8d14d14e25a448a68968f62b8a3a8a23415c24a520ae8e8b3ada38a6202455553429c4ba7e2aab993a2e6988be96d296a292d3141dc4b4af344cb)
(br 107
(br 143
(k 8 19 0x26e8d94b2baa189191b052a8649c9511b1361fc9392f1274a41fc51a522d28d94a56ca684d43ca425989a94d5242ed231291291fc46a7ea195a5045142761c4a34bcaba6258846c48cad1494bd2927a2949909d93f17617107d0e20ee4294a22ca3126908ad88b1fc2ecdb12106328c499231b62b422c712647146d95d0bb1b62fc388d990a2b5210ad1bca4a36a193102955b1b65aca0a862cca6897262939722825249e93536414a568c79125349a9510a1a36b493d1572d236d3118e2420db1cd316244ec9a9212645a44c9432aaa0850d3b13504fa6e9d91d5844d49e8a895d5556b14527a4dc9da46296585311b626a26a568a51272546da36948a084da7a4d4389b223624ea6846d7124236d4303ba8253cb08d9252ae89383fa863653d0b5a4e8e972608a48730ca5544a8599824c45e41fc991450a52625253711c2d86f2b4cb)
(k 9 24 0x13226a1724ca7217a46c9d8b92822469e94f11a54433d2730446cd10cf32c46d490cb2b428a2ca428a28731392a63055f2c454c4ecab9825c8ab0b92fc2be9c9351362acab8b917e5185fd5f4a52329e58465a622623053f09ca361820ad4a45a89d0ad85daa6af8ce87f4a4b10a31292b4b94c42251b15f1724c8d1096a522f44e4ae9723453d48c15c6d98323627d270bb91b4e45db3e09d93d3049f2beb781351b0971fc3795f53c48cbf27ea1814618e60a762e4939350b90b6a9256c5cb46918cb4c4688994bc14aa194b1b6344674524ad46c4c54d058a423d868929286236908db1852f64852f176948c7172ab98225eb584f92f17251828d2150c252484159432ba25cc11fc0c2af2ab93e18eaf9492b25858f06845cb1e4f8d12b25254d0c78d127c5c9491468d8a58c70a0b868d9491835343452f15f2e451a9e2365fa760b1236968c11ec5b1321311120c74f4b93043887b09b1725188d9312425acad0d15341129091b15a345430b9236534bf1292422e52f04e9621622ec6395a15a9c85892328c2ecb507f0ad2963444fca350cb908917e28c2fcb51324f47b5243444a54313215a15a68a364e45a868931146484b90ad2763da5a34828c4581c8c65054324e52c2f22e49394b2b45ec0f24ecad485431234e4b104ed432e51b14d17246c910a193b18c2465c9624f49908d9725442e4aca460f215a5c89948449ca89214e4c1063a9216d24631d492b229a2f660a768d94b2a229a50c9da5a27646d2734485048a524e40b1484c2a86a4890a5e4f42b64ec9195a08550c294992da8d92f2e409f48c9492122407f0e290a761944684854327a4bcb6a4652c24e9ca3656941304bd04da7214a06f53c5f8894eca49231234e49aa362c2949b22da0de26c2cc7f16a22cad073584a489ca6214a6c8cf32d37))
(br 104
(k 8 28 0x2ce4f96f25e334ad83ba6e62c5657731e58d23066963162534ad82d8ea53d576044084a424cb315d1dc4d94f2b6ac8aca9a52c1dd37282b98ac85452317253c40aae24c2e64dc48ab2334a194129e948d2055d372829195b564b192729e034a46949662dcaf2764181395cd290ee1cca591b03ba469b95b564b19270b353c2522525997726e91a861262143b9364ec8d08d29c3044686f32c0d22149b8870fe1323b93b20c1669184f94f0fe8d93b2345384e9963ca4a48413e1b448966554358292a6a4a5049c8a082c44c8891623283b0cf5bd5116e5994114119e8d856c4f8cf00fcb32d29b84714639aa2b39550d63152513629a40856cb35255927626e94867a862761121cd254846591a3352d013262d232365849b92920d2514a29d3d)
(br 143
(br 109
(k 7 17 0x54ca789b2da49499851459865514248a510228a8d95a3352d13a4684692952c15265a760cb52cad93b13b594b895325e4d53115325a4bc9aaaa13625e53c9892917296a8226a4a49d9434dc15a544b912952c998b699a28c182468609721622fe469120a64d87b01cc2f2aba6e6348d5345c89d0b71575a5290a98f24b44dc8d17252855c8d2529a95a28d3108331523)
(br 99
(k 0 0 0x0)
(br 108
(k 7 19 0x9aa6257cbea462c4a082e5230b94a45896e64c1ad6b05eab6518a0891afa4a410aa08ad84b923504589312e421438a522a2a2a4a15b166af92913f4a4a089b2b6a58948a28752cd5f494989530b327eab83981c5251723aa462625249e8c5534b7474bf1323049791b)
(br 101
(br 95
(k 8 16 0x11b05e8515244cc7b1492b45d09ba3a1496d11d10c1ec568475372249484495523a5e844902b0849c8915113709552c8958427e9d94b2664e9294941e44194a28205293a225614ec5bd7129a14a29621a6e1535b4b8a362769a84954b4a452c8da4e9882a4ad2040d8951521524b8cd13a9d8548860d22a44e94a056ac22669895213a3c85492a1f451049cad0f61f4328a20e64dc9713b3354902e91d15a5489d24e4483d88912e112528cd0548a546c668762e22481a4a919a2b4288ca0b72b45a8a52743f056aaa2d25553b13146c494224ad262a589388927427420c5795a5285b99a9481cc6f0810891cca2840945252568f623a4b8a52f491)
(k 9 20 0x795345e53b09f8b6a764d5311430c6929520b32748da92292494c117a16b262a58b095d4ed2912912a08e96b5241fd2503292a1f45e83f90246c23a2f46f2249108928ca914a29217a4744a96d30a0a96152559c21d3f0872ccc125c2764895a16d24a23a276548a890e144891362f4668329222944e92e2b48d0448c160cb68ad0608a94d456a762c2a593324e98a6e0598494652f4668a94dc5292e1c4106a492a14a1b4ad18a4c893893a52534a1803e4194949c194970939514eca913f35660d6f094a4e2a56b2442b4a2ab60bd19412ea195d4a49a98209714f12761cae84eb394318307f24443916177244b317a8d818420d9b26a13c379225bcae893a860329224492925c30653d1b2a45e8c554c992a221c4d89709da929383696e24ec884fcad29a5a5550b71f412915c32a926081ecad2a41822444687d21c1229388d132578b70492a4950912de2aa3e8b5a86544524a8982bc812e5b89b2645e5271822a416e9fa521295ad51494346489794c44ecc552c0f62949113613a50c998712a65543e8ca0e2408c10b71328d8a904aa9a4ed310a93154111b149544a5852c4fc9750d4504ba769a825cb78634d454c9a9664fc2a24b8308fea1ac64741522b51b4c4534a983488113a25c2863f8a18ae5bcb08652641822455321c304524992bd7909b16625c988a9a92548b58874a5274dcb5))
(k 4 10 0x4844b946a089948c5a972474c50ad4a46091b)))))
(br 92
(k 7 20 0x2824d89902f4854b4bd2652d2aa1c45194e4b85112d1e42aca6a96156418b5494505433149493713b0b704298a92ab64fc9786b0168c50968908b14ecdb57c4dc3b8de16eb797f20c9793f18ea189296a2ad230a7474598bf)
(br 146
(br 101
(br 95
(k 8 15 0x8913a08d20cb6a761412c24dc7f49c225511434a42d42f89f8b525c2629b8f65446785a91219e124a6a7649d4b02756726e4489b8bd08a17cb08fa4fc4dd4d0790288f29b8448ad4a44dc7d4c44dccf4cc1e527152358490e615a49820c792522684092a24e2a42a45d22419a49c3995a252548b513a988378a19314cc1529882a5bf0a9694890b714d4b1370a922499a76252668a20a94dc52ccd07d2f49719e4881c89b8d28954c4328a88fa12a99b0633c4cd6b17749cd9)
(br 90
(k 9 19 0x1351214ec978c517325e60956b393718a33c44a7653d270469274dd5b2a257499833c9fa6e364629512a45349d8909412b6bd8c52a22a299ad236c0fe12e378cf15e9b86353713a5cc56a5e2422793329e27e524448a9312564dc9a328a53cbba4e57543032a8a09b265370f23641069b9520629374ec992a236c998891b227e549022762f64c8c5041912548d92ad2d04e94515e4dd270af3046794f1274bc6292912f04f274948148939129b857af21124a44d5373054312f16e5742ad271275341453f3646daaa1372a45b8970972621dcb58672ee13c9d89ba3a13a3141dc1f4b393b2625587e9381ac6ca6e4749d8de2ce5ba7e16323a9f8be0871662f45f062a7e4e82b89d4a45586ca6e49c5b81a84dcc11063e96716e50c4dd31131182998de27e3064e9331832ac49cbd2764a44f53c21c21c8106b152558d90ad0892344383b97a9482cca926a1bc5f02aa4e2521f4449520b449cab11a4b83188d0fa11a4b93a12e21cc509da7e5546282f89d18a1b57313f2b4a784e8d94c4b74bc50c274690ab0b3274991354a4264b71b21550d4890892346295e33d4b)
(k 9 20 0x9b846853ac21bca916e5bca285783e96e29e468bd4a41e54314328a2bc690488a18f62625496e4083c8b72640ca5398226e6344c4a686d1292cc1292a46508212a26ae22f44fc9917925260a6628a6d8fe0950536241529489d1444c8c5286a58c4a8a09eb78a881655113b49ca92f2262448328890892654b0a31124a84a4af13b1dc5e8b389d8ee5189395208d2bcb3048a969f9821122a49d1271526c82cca18a266a6e4b84c82249b92e5e895106314264328c50b318a1344a86525c9114333411a634a58a889925c008354dc1464b9511122348118a548d94b449c4c8a917a18233c2a4305692245ed790992b4224bd4dc1824bc4d5044dc5693a4a427e4bc4889d2a41662998b29e26c5689113529ccd0ad0ee25c57a4e33c046ada978ee15c3785d5a44b9521b4a289d2244fc5984713a2a43187709e5e89a84dcb794f4d49d96728acb82b83791251c9f8548634ed7b0c196d2b29baa233c16625c224a88ee1348d0c60af124a919e29e53a5e0538de9b88919e13c9b0af0af515273054b0244468e6c98c10b698233d4b16709f8fe63d3714704f52d4f03ba6e1fc4c53f1bc0e659a5e12f224c6a5a2da679520b31944698915a0fe4d99a316296b392f13b5a4ad8b327e9a8978af19e93a66152628166328a919e52c4d93a136608b38b319e4c8274a90a9174409371364a8c5364ab)))
(k 8 25 0x17a4d4bf25e5549b8998d913250d291665c44cc554d9544365491295043653924615f0af4dc6292d282679352469892113915617e3024485352d1122649d92e4e51b0ab4fc9782725ea36275432664dc29c9193516a0b71572724298a4d4b797e18aa1855a4218a8e92725e52c998214a72de55ca0943276bc8535232a49c8ad8b094e504aa92314f4ec53c5b55b2aa2feab97eac8a08aba46276aaa6a6289d8a097e4e4b494b2468e8932928d9374c4262999374a42b4cd11b2cc4a4c71b25889484196a608264bd2360a920c2ec8d1262f49a95a0b326e41897254a094f0b326c53409946cad2e656ca0a462f52d11b06529e2bc9792e4a49a94e314db))
(k 9 23 0x2660ad535370b303496626e6096a5044d89750c4dc9914616615616656a421ac418a312d2644849502acb116a9b84cca92cd2908d8be9069b98297890a3a17307b13b12d2664fca32a5434a42529da72141214236a492d1ed212fc2b4544b51360b9a4e295af0d78fe5f98d136989390ca5b4a891d24e5ac2864fd8d58c2ad5b0558b549d3b4dc5440fe9d81943fb5e2bd551169392e04fcbf4cd311334bc4fc532a256c2d543504a913b14d0614dcbf0ca1565549d0a92b4388970990d25a826436a82554559028d84bc4a5272d428eb38ab09709726c46ca94ec1dc830c64fc634b54dc1dc1f49b16a999820bc96a26d271521365e426529094b1aa1a6e1372a5331331322951b4b4cb0af1760a93044c97326e554a2a4255c8d2820a0a6e468a946c46cb70ad0b3a3646a5a26e2749c81829ba5e4ba6a59813e15a304b34843291a358252265491314b4579664a852521094a469693528252c4e91b1260b34d446859a360e24b8950ad2a423459a5a9b807727aa483fa5a5989346cad94126a4ed6720c4a45682cd1b2da4b409d4ed211664c4a589d86f0fe5651b57c15a9684fa762a56f25e18e1dc9787f2540ee13e59a365cc8d11b16e4ba46a188d88353c2dc4844b5310fa53c499062344b936056a628d93516613b29e4dd1b04a4810764dd1b28c9a8a191b16614646ca88652524d454a6e9792e2369994e13b4a425d45129274ad95328625a2864ba5e01f4652a52d04b99a2b53116622460a3617b2a453c96a764e4a89352864cc4b52f52c2d2a78af2de4c42f52928aaa846c9d99a264438bd504cb36c0cf152a089fa624b44499619e5895529e48ca191d2424f4538bf3141292d4a59964c446d1d13629c629412464dcd9)))))))
(k 0 0 0x0)))))))))))),
(br 118
(br 112
(br 114
(k 7 15 0x16e11f2cca08a98f625a25a4c8a693558453450ab22b2265252dc91a36059932142aca5a5349096e2151b14e30c92a5e0bb13d2c29692510a8d855a42112214a48c315e2ac5c8e65189a92311f484a88692b40b347d1b099594579492a651c9d9233040a34b51b24e48c2425049a96e5851f2aa23e929492762bd39)
(k 9 25 0x57c4dca0874aa65283ba7e1220b2909662a615e4b4b30fe2949face23a15ea992155c11a9f83baae4dc1dca52ac24c25a4854f09617cb18af2ac970a512e4acad99705089727ca6aee2ce598598a532e2b84b8c63269b95727e9789c9210f217a3e8b501c43c92606d1942e90652c31a9e0c60f24996356c5192504848e9264892d2c632c4a4bd16a4e53d0508ba5692e12d494494592ba0c6264998a30ca4b5210995a424529294b70378a30a98ad176559870c68d828d2f2c654c32c6b23e2fc9f0af2724b4c386f23e91855a7633c970cd996236296658a095e9093b04f99615e9da3e4ac112585632aa4ac9ca4a2729488da5a9b815666d2157c92890a6e2824a55312948caf1662a6658cf46ca49413a4a194b2fe58cb39210bb12e9788da464dc9f92b4b49d82ac970ee8faee0484af1531323b8a992e07f484ad2ad1b1254dc3d86f25e1126793b2564e55713b12e33c6703192e4bc5d8cf32e15e9b94907747c3393b2ae9984f4225411414ac146a09760af5e5592a633615e5349eac64ad250a32b22ee564b493d574256a08b32ca565214b42da5acbca424b4a6a7227a4849c91f25697a361662865792d266525292765b8a728e608296156a7a5256ca193729a58c28425e4f88313225c52a5a4fca68b995624cbb12f4d44d42ecc14945a855a3a8d92323e93830c3a49355c30d470bb95e43874afa146b7851ca32a616a43ac21123a4a514e2644b85b9490f25a42dd3923a3a4651492720932ec4493223a748c120415c26493025d2d4ec5d84ca8e0974b493272112a082a69c92e8e93524a5b8748991cc29a9298614a6da6e29a3044c8b114221c9691d09925c90853c2248eb122bc3c93920c1061daf21770c6194971251b49c9265b80ec9c96e1cca346ccd))
(br 144
(br 148
(k 9 32 0x25a52c17697a8a4749b94a1572ea3988709550c30413e6089711209f2eca28b4a3a17e9594a14a3044690e5081ab265854ac4b11a5296912b132ad9430732ec934bc0a5614ba96d4bd3316911223a528528ab14e59c14a8e92b21c474972842be36d5d2762d84ac6d9690da398399823ba3604f92b57c4f444a8e36c3c813ecb943304991474bc730225771ccb393b46c1564ec4992f0f23992e1715843c91b11255c978be8f9a61023e823a17641a3655c28646d3b12a8f84a94717625c4988727c0f6609b609307ca18538b9a56284568b31822584991a2561e51f4bcd312f23a29c304bb0c111b1065d8b311a4f48f94a2dd2d24425e608870a592b0a524c4f23e25e4882d257c96a5e8e8a78a794a21d2b12b36c9734ca30a091b12221c1828fa866986994a14a9b869a6613e4744746da360935cc4f51f28e4ed414ac28e474999a65986097e2ce51c9b9330fa5d809724d9534c3b85094609334cbb1665a4146698a123696851a820a134cbf4bca909d9a62ac5d94d2720bb2b42e697ada36ca594529a4dd430db4cc1694bcd3475272461b60a14bcd333c2442da69a6e5149692332c46c27c8738c12b24ea18244a5050a5e4491e0f20a5124a10aa14a2822954300b575296a1ad2488515432a4ad34c918cf10a5349c8b719638cc317119627a32d2709e9a68d8939524e429e57c2b55d46cb0937474998b7246304af1ce1430c328e4bc8912e6984494f28e958db0a39a65d93b246204509ae27e49c6d91d0db25c6592b1432fc30c5194b25a8f83d8cd896a869788fa7629614a2855f282958b334c4ec1949148cdf0b31a638c2364f949142519471571466d853cb689e946282a4a464ac4acd31234ec57cbb1c629e46ca696d28a6d98230c27c488891321792da524a78db3041249928c36cb323a24c6196e66828a5495a22c4889717613b4f51b10a534c9)
(br 141
(br 102
(k 8 16 0x28c57c630d321c9f29a1621422a4a31c6918578d319c38823d4d36c22434ca92729d8e7046a7257c5ac5ad3924a518af9953064ed790b236c5d8d12dc57c2bc10ec496e39c918af966449950af4ec27c9293527a51450d7911f11f5056505b91a38c4195e39d3909f16b2dc9d8db5342bc718d31ce5498227a9192513b5e4438a72c423457c9d8534a34e4b12dc2c8e31ce36c65c498592ec688a12140a3234318770c14b4b716a21c498a1053cb716a518831421cc5393e276698e724638c99)
(k 9 24 0x25a1824b46f95e0f21be57a462461a257857a6e33c970cf2d40bb53cb72ac15653c245412bc9b92316a36c678e558c2ac9c96e0b72ad4110224c5888d2bc5a8609b633c6f8e5025c3c9b65a4449222a4568ab19638c728cf4dc37d234ec37c36d2d0bb1be395370772ae558fa15e33d450969370564a11e53b0508558b29429da6e5346252d3044bca30992d29184b9526d8d115e32c6f94a13936c23e15650899304a51462d4578cf1963947190e1224b4548752722645a95f2820b532c2cd2d17648ce51a237d1d08507d2ec498b715e38c6f99212b2da53d3728630a9999102f84b8ea1b42d05f304528d08bf8ad29ec2a8a5454108ea6e112a1a6a26e4d5790474a15644cac21829881429596b15f09f21c4b9435dd4114e55c4f42bcaeb1a9b8c299204c97915252a562ba2bac98528ea9b8ab94f4f426e528be0a12ae1ad372ca0fea78f62cd1d2620a1614ab93d2962ee30e55c730bb24c438af57d351850791cc579311928f9561262c4b39610a792e09724c98b1a6a4bb10e15f24c4c9652a229ca1827a5a4973425042f2c6a6e49a9e1371611948715a5289baae2ac196439668e8b093d2ae2b45dafe15e648bb9670bb15e4185d92221c29e41a3a18559cc917f55c67460cad31a59c24c3b9764c464b423d8648ab27a5844993147d3b03989927c60c3988f1830c62949b93e0a24894208323e1cc9f2e61f8296514a79511469593eab88fa7632c0f22b45894a22437c9116a2a425c11a4b84bae6af9a70970b12b53b53c1cca793e26e2eeca8ababe5052b0a508353c959762ae17c9d84c93b1cd1f181256989260972b61ac4786094e5152b14614f5cd1d11d4dc1464ac28c892f25293124c53d3b18132c874bc4745291f2761cc0736344b9125685684389d8e22951d2a4504c119267853c57d652a2514ac898aae50c53d69169584305730a747d3b36cd316309f2ec9588d12e1125a9610c14f4e7))
(br 113
(k 4 9 0x28e30420d3b196699231ce2dc6192f)
(br 155
(k 9 22 0x12b33418666a7647c8e92f26648c2768e9272b652c8f9332562c4df1ce394678ab05589d95e2cc619ca2ec9192b0bb29e19e938e713f1bcc11272c439c256738e649ca18831664ec57a961692b29d94b13e6f9961493344bc0a158c9591f4eca194a4fc439470b33349a98214a4c4df0c14cc919b60a1a3ea392700f6a19765085d92614a8e8e5099286126b9ac60872856b051cc1a86bb94f10e5ac2951d1caa485852d2be6342651d1caad95715b28e52c28645ac63951f099296296ad996978a08cb26a394a3956196197176c2951282af855865a82ad8cb8bb2b632a498c116d32d2f14925aa3830410e509329792d5dd2b0bb0a50f624e558632b49894b30c1969388eae227aa086091a052a3a5084c9961424691f4bc12e8e89115e5c48f962286a38e512b0a14bc2843988f11d264cb21c37ca18df6acc988f0896549e92719608732c6852f4aca5047a5e32c830df09722d1f12f16a06517e2b4a528432c399225c4588b185295a4488e856a8632c6f8ae1be47ad219332c6f8b482c4351528e8df2562352f0cb49c514aea3ead8b19714c4930938ad8b4a5e4d4892b43682fcad2949898608f95aa188f9963945d9569d84bc8f95a678609474ccd3)
(br 162
(k 8 27 0x52caf4e4508a91232cc28c958db292618a0a4a66836ca19472764e4cd1664bc938af0a948c3c8e62ec16648c9f23c36ca32822dc2dd2b334989270db2fc2cc4f95e2464ec334db15e2486692b2764c49389715e2d4a0a3e25a13e669761432c64bc598bf36c578ae12f292968e66085042c44f8a51524acc1334810a1a4655c5d9272764ac5692f474182669ce2ac48ccf139072224ac99611f504e519223e050b120ea4ec679732b42b4711945489d943142398bb4bc5584b855a8633c6d84b8cf57ca395b23c14aa194f2b663c4bd7328252c3b8af28eb5852c650e650c4bc8f1ec23d57051825d95276bb9314bcad92d2829582ad570a48509632be59c4d2cabf98d28e10e958cf2629782f24398d4bc2856726a55c3ba86039b265649796330eb087d14a4b45852b0a50971cc6d8cf156a5895aea1b6ab89793b5041565395750d1f3044bca1996698d1)
(k 9 23 0xec3d95a27660856ad2979a624e658609b639435c2b53b0d347c939431b6196918728c399a37c678b31631a24acdb0d732c37d3313114a37c7289599a2cc4c51f13b32c19a958d130d2d1430c136c568cf1a22d4578e512b37c65a46b78669ce47825a334495240c337c812f2244590919be4bca90ca1a6524c10668969be408c11cc35c6d8cb2c46886f8e519a344699120911262cc334db2042048906d902248204db1cc37c66952345390cd1b632c990e5564344728578df48c2944892e1662ec729322341626f9392d46b82bcb112b24636c35ca1124409250a4851ac65b449304524bb0c1264cd08e99a2bc474df1a233ca90c139c1161ec5d869d634b435ccb2ae5452f28e25e9884fa7a25e13ea3a3e28e23a55d2f1064b4668874ec15b564a12e24f416aa393325e8f9861961872ee979472940ca5293e0a527c978da10e4bcc11652764b5310a130c4ba5633c4ec959b66991eb082842761ecdf2ae4992b24e25c5d94b1162cc68ade3946999204c46da4ec593b15d2da28cb082247715d2daa096162cad276ad8b347cd306b8d147c9395e09334cbb10a15f34c939965345b92527248cb7850c296b293d25aa39352766996f24616e55c2dc51d4f2620f84189f21c07d610439062dc9c9464f4af050a46678cb18b39c2942ca234a551c2949730e2565b9b66084c8c9394ab))))))
(br 150
(br 106
(k 5 16 0x37cc92b2619610fe2444b9511161be948b315614321c2bcb30f22446f982344658e9)
(br 141
(k 8 21 0x914a4548a110a264cd2d20a308d2dcb913219a68a72564a89311560c6a7255c5184a8792448e9a256c4b8a99722cc5297614614228cb7053d292cc2052327626a5b853d292ec205390bb344cd0ab95e5592f3041e46693139c7284f4af9ca64824ccd0da1ec41833451aee61c33467152304b309f4dc5383d93723a5d9271564c4e90284a51ec3db0aa2a9a20c558b31b4204970a5166b18409411d21422e44c9391e53105b94a9d84c8fa154264285311d22725c9222141425c89185dc9b9425c8da2a617236ac61ad2e446a8a1420d20da6e48d25e5ca761d2188970b31141a427c11a5c95617208e3c89f2ec6d2522641894a10e2c8d130429e3a5792522ccb48b92c22151d011ca12e44b8a790e4746893b1225489d8c129a28c28c60a9e0a32a4a50549469184bac60a65999a6d84e493955286729310872e4528af176658df)
(br 92
(k 7 27 0x53d2b14b284cb0cb28c5b8930df2cc5446f25e30c8e87916a564a488d28209199a27646966246459592961ec9392b09399a5d87909928c5b92f3040934ac6086f16651c578a3334979230b532d3909e9965645d92714298848ccd2f64c49587b2968f8989ca0931862cc5b8a1524a0931324558609ce35c28c1bc46847a5248c558a13043347311647ca592f23a2ecdb)
(br 85
(k 7 26 0x9ca3e050d412624489947c508d707d30443946698b70d71461fc6198328e6588ea760a3098aa69c854d852e64ad712d2306989462b6548a10773049e94b50c28ccb34c16a6091d4ed270d32ec304db1ce3a4928c91a248c1429b92b2462a4e5)
(br 148
(k 8 21 0x17ca90bb092a794936cc12ee514cd0669b64eca78a12dc2dcc313b49c1669d97529a272939451869191d2864bc36cdf0a51b6658e70db35c3049b8db1421b6ab85d9392ae59c618892961769e81ac658bb54c5eca5b2e5dcb395756c4f4d708551c29e9caf2060585474255475eca299f1ae32c6f94b50c17b0b3265614749e854a729da5e0448b4ae22846d94627236c6152f26e4cab6171282518a12944ec54d2f25c28c9799625e53c2764389f25ea1850d5554c6d9829386182a64f8b630c182a18d71ec9cab651c9e8c2a5e0b0aee979395ec4e46087b2aa54ca38b0a5ea5830ca30c34e4db47c29e97a6669815e4093f09b8a3a76409662b628c911412eccd1491226092725e16691866a3e30c659d214134cc9)
(br 71
(k 8 26 0x4745b09b9669d859976748c3152284a185da4e2be978e954c45893aaa4ec2ec54ca1a5eb089da8a04aa76979271d219a60a6e1525841ecc128a4dc978609229e9a62c61826993b25e9984f82a66093e668931d247434cc329a25c5ba5615b25e17a3d92b12b19a60861a72698e947c305250b32764ad231271d29889789ca6225cb09ae39c6f8e5029889044a924949ea826f93116e3a4c909d8a108926ea98508a34ac4ec95982698990d33a44a88124626e49cdf1ca6588f8c112537c534304a68a95843049da56182ba860822a76ab86096e0a94ed390a49823299a6d8d1)
(k 9 28 0x5b82dccd36c548a124a4bc9191f1ae39c9393118237c6580d652a5e07493e608af0748cb2443897616c3046d2b615e2ec7b0db1964b88906b19652a4e37c5983d89519a4ac6d8df47cd30df1761424289916e244418e71d24c45999217628c618a92824e4989ca0db3345d8e5344126668c31522c2598b517628248c6884f8873a4c10d147c748b33121c4428a914a264cd0e95242ae74a865443353912e2845a92f47417674a4e19a739311b632c30ce51920c915e1f45491d1422949c93154c6d8b324a48c8f8e937c810b71be34cbc95913516e1a6979792b24949111248c34c9195932c37c524d324a48c53c8f92b1be34d4130437c4097929a1e4a49234c4334a9141176534598e726264860824c8e97e29c419022d48f8cb19234ce905091d2c224aa092323e4c46d8e937c2a47488933434cc10df32c73864923186728e634545050c5f8df2e228e6091f0c149cd3194a893326230c09f304498a124a2cccd1be6d8669a21be54850872a4e0ca4892f07b2ec608df0a5a5e69869a566584c527029a554419026093e2544c99a36c264b51524948f8cb3a4224ac9490f2196989391322445482dcdb3048e86596619a8f86598605d99a609d21764ac4ad1d0be2bc27d270da126978c30c123a32c7b0cb27252c1ad5324e4b825d2b25e30c939121825993123e698669a22b84746b9425249c93123e14a668669d22a46084745846594a97832d5b49c2bc2bd272244ac6d09d8cb2722a52f24e4b84bc872cc27c54ce925e6093103da5e8f8c334c394d11cd37)))))))
(br 114
(k 6 22 0x26e304872aca18cf49c4e45b92747c21d2f13b14f24ea5a621424dd1d32c9992b1591452622d43c8a32444c867a3a4e4558558fa8d8449862a45f92319a19a30cb10c323a648669a22724c4b9)
(br 111
(k 9 34 0x4c49784bca517e2b45a8b71662ed3711f4ac99840a3a4949392309591f34c28e6992f26649589246bb95b0d24fc39839aaa1a6a59312822f44792351434da903d9a648d8b047d4534c91b321a623cc486523a49499847a46b7847c9d9a62728e9252662d491ac22a623d7909f2762dc6d9234dc1cc4791223e26e23cd329649499ab227247c570b3204910910244932953711e36c409231e42b64c52b13b0a4a76296988a38f61d4d329a1a695a3e1474ac3992f26ea086d8b4aa61e527266112919252841514bc2842845c450a7622c9328e1bc4ec8f47cd312f2ec99927246204990bd09323a17a9792524e23ca193313936c91a6e1232d434ca592f28653c8e93317e17e918db4dd3108e89d9964cc959230572cc6da6e2fc2ca8a2821862bc489962d248d1d204b111d2a414923a27a47492aa25aca58bb24e565455a45457714556c4494d24627e266499770972d227630c9592354d252b65349e83d97634d4109291d524a2892aa208e8f6a498653491ade648e90c32560ce1e4db26e2245f84dcdb4745d8990a92848f8cb0bf0bb296a793d10e302a1897a6e25e618db1314ec17a97866d4730c6d85193e14ac98ae843abe28e27629dad5f442844b4a1423c8ab922302285414c52b0b6a5e0bb2f5310a161455d371314ec21c4f8c08bd4c52b12b5c49913b26223a48898a5e2844bd472562964e4c347cd309f152194b49410f22fc5089948c74a521372568e82c53148c7481dc5e8af1869192b296555390948a7a964f8810f613ea993f10e4749d89194a12321c3396a49c2d51f32c30c790b12962d448cc32864cc518bb0ee508a68e9324b909989317e48c45a8225c5c8a125236cd5)
(br 105
(br 141
(br 103
(k 7 13 0x1121668f89d8b51d5732a42a4bd4e415243afe1460695052f0891561a4792b449c5489c90e4d49f0be81c53d146a89370872c2564358a3504a92ca8e81e4892942ac4bc69043a6e0f653c56cad4bc2b45185190ec1818ca32151d2ea0ba4f8db28427a4f8ad14636cc1043a82284c9)
(br 109
(k 7 13 0xa35dc6c5652ae625410748b1156aea7698898a8a2564c539098a823d8124910aab12988a94a44cc21d3b2568e82b89d8990a34a414e21c91104264bd5840ec1ed732a45896613155c8f9650b3514a18558b309755c94a7659c2ac27d2913b0ee9890e16521c47c774e4c1)
(br 151
(k 9 21 0x4c4938b58ae0d656c6705897a2a41222395a2ec3e92e49824ead92605e4c5790d21d41229891a1464c94e0cb11e2f425cad0bb15a2f8228ad19c25c614ad0da2547f0ad2249309329c15a49849afa234958a1262bc94a14e608c91661761372ec988c114a4795729e1cca123e4e41e426e3c97a13cad0a5304648489621b42f4a90911523e8488ad14a1f44d0ad1424292e17f2b49894f097474329460570fe2c4489262ec938be056ab61f42b4a52624b85097632467064aae19c1fc6910a598f60960e219d5f0732961b85f19211c2b8b314b18505da56a58b0aa2bb93d2661262f54f25c0370e6a59512fa958428be6345991d192ab84a4a32564f44a8a28e62c4a78c6aae17a648258c929d4117f29653d271bb24e02f53d7905d1623a46088a0c1114a102f08a988cb23e17a5988f95f3256907d12b1763994f08925423e4aa7212a8e8e90a52c452c498a911ecf89c8be9b93e1661ac4c84f91d19650893051166538958baa825ecd8865a7a5a42994a0a524c4f897196a2817a278da12e489272a410a598931965a8b98b08a2a5650833a762141b4498912f456c9ca6612b5945e8d624e3d89d92732c8f0c2afe2be9c89c8cb4dc4e4c6ae63248e8498a109332c5dcd593e29d2b0c910a2e64985ea6e4ec1b4cb0bd126b4a7a2b857427a5eae64dd3905eab64cc658a727c5b51d1921221d2528891654c45a8cd982958bf8c92563685e8c0a6215157ca58c7a8a958c084527a8e8c9614166304a8a7a27a5e8a2a5652c2f5370c2aca2ca9e94b4c53519487)
(br 157
(k 9 21 0x9995714e98852af207129c5da7a0fe9b8538e309507e33474b4e1d29889714f0ca29c5689c9672243b85892eaf8528890893a459d310e915a5385d92e1521324b8a70fe16cb119abb92617725cc982704b84b962634749261b46348923eb484f4e90ad23c24c7f12e52814a4995e0dc658771761fb1e1313a44b83cab21d4564bd14a1d25548e88315a32c528a703195a1b45292e588bca96334571822cc0ad304a984c85d982324368fa9e8548f24e45984b92a2c42a61cd7f272448648892bc4dd3114a5589383385292e4c425c4492a49c25c528b3262578939d213125477162d384f41628ea6e54c8fad211e4483c8e929425c138ee0a5162225a11c61a4a186d2a647c9ca4e12a5984b9821834dc3f00f1924755763c13d4dd5929649c2d23c8a11525787716626e4f49703523a54d570b313925c5793123a588609d22b811cbb11f26e55c1d24e48915caf0a523c4dc4aa622622c4748ee1766081b47906d0ee5887d0fe192514910776341dc330a92546855725c47c57966bb8f61274f47196711d584299272ce2c44881b1969e8b30e94747180da6ed085cc14c9ea3a5285892e2e66085596632c7186a13d5dc939673aaa189e81a92e648714c94c4aa85754f2e629e38d5514112655471a86143304a724e9c80b64991232c32cb30a62bcc18a72660e62cc15d310bc16632c1d23c1822b8ee132a78578a70632944cc538b21b42cc8d03694a1d2578771822cd5d0cb0c62ba608b308a3a4b117a328578972fe49c51539192719061123a4658990f6262194b11392f4548c1099afa26ecb88d0be32cb302d9822343056924e1dca71a487)
(br 85
(k 9 21 0x3b8b588eaae9382aa938c913155d3523e0c92f49897a17a3bafa5bc10a16d6b0eeb283aa3e2aa54d5711f1262fa8212e8eaee0a369c18249c451452ec8f82f0b63b8ab86d12e2b88f03c182ab83ba4e2cc3f0c7a82234648b323e55408aad8bca622cd5315304549c64ad24f8988b324e474a714123a1573041ec9518514f4f46b09c91225c790995442cd1d1573a5531cc0fa4f458951142a084c4a88fa9a83da3a9b84985e8448b114f17a24ca8aca17c3aa8226a4ad73028c8924c988c94a418256ca29554ac649422e68e85e8a12aa475375ac8705d85d92ea79832de6dc505a713165c09aa7a9394130ab58c931e69c2d6a0a9e12ecbab647ca180775cc2c54156d771271769883692e0bd5308ead634264aae11e2c4474851129b95e08f12e0cb25c7108f12e1fd790970fe2baa608a25c2b4bd5ac1423891f29c5982bd4116b2553707514116b28c36a561d28e90e5285195723e09753c1b8448b513e112548448da2c4aa91d192438a756c23ebb843a8a55c368be26eb484489bad22d432c6d1cc12e47c2daee1129b9572d2578448ad23e55c23d2b14b15c538a092e5282ed4b14e4dc948a50a11462b26590e10e4dd831352c41dce930428c55ce90a8a962852b12b3249c8bb4c55f)
(k 9 20 0x448a098253c8e89e94a1122952b1272ae9882c41f9772f257898aae12e53c9a839a820388ee448e2428f24c8a928c5892e2f45e43294a16d7702bc2f44711453aee2642d81e11d694bcad214a1f8264695295553124c0e62bc1cc53d7323e59c972ae49c930a0a4e1624b94a52c29ea09355a460b1e2cd530bc92626a08e9264c8a50ea2f45552954c93a7a31e8f88e90e06955331e62d6b09929c9310e95853a862f2a58ae26234a0a325c1dc7107723c578948b655c93025da524cab8c604b24c398af29c2ce498aea98ab8b392e47c1b8571432bd8f0a98a9a9e2a695926bc8c910eaf824c52ae6215370a512b4d4988a58a734e60cad893aaa25c5984ad4b126284c18c1aaa9a84b9272ae2cd1d13526253c9998323ab48cd92b0c108d24ebb8cb55455d870a123e2bccd4a5530b32d25e89385b2ae05756c6089394f12e0ba4e49897a31eab88a2864c42f14e04f47560d7709653c7114f2cc5ec4a893946334aba52a98c9504475370b3aca438bc838979135266608bca62ab84c4112bc95e266a78ce0e2c5ace1d22b8262abaf24b88f898ace25c2947369450c53c52ace25c8f8570eec78ab85889925cc916f16559c578970af63c3b85790a2f46590e26271c38ccb11d08713119c5f0654ac71b3e28629caa84ba56c589584b9454a51f0aeb0238c4756553c0b621487135564668e6c3817c60ce590e29caba865f42c29ca3e10e5f425cbe89666c2fa52c111c474a5610e6cca99a530610e2f843afa10e5889c8b63a5310970ee4984c8c11d22949495a0588b625c5d8ee2ba224614c117a13128c976949a96708f0ca12c8713155c4ac5711452cb291d2aa1464e45896716f21d432a20c110a3b8ad4d44c4a71392624b89ca9ebc82588f92e64aee0e3554196438658c115a52865aaaac858aea2aeb58a78ad24cc184d48759c5d84792a3a53757c9f))))))
(br 113
(k 6 17 0x559964dca7945051996a08156659454ac60a7a1969d852ccb4c4ab8cf28e4d452d430c14a413ea1a6612916243a722562ac28c932ae10e4e53b13933d27)
(br 85
(k 8 23 0x25c4bade584ac83fa6e36c9d94521c61c9b8e655ca78a715335cbb84389e94329628cc119609f304bb9312a2ab85ad5735d2914330c3046594a1960e2748b11b68ea560a12944a5312924ecb48b326e2bc9ca8e11228616c1c45883c8731dc9e91233c17a58966294ad08911c538448a914217c478a558423caa9410b14e45046d87b2ae4dc7313d4a4529822bc0af03c9129cab64c4608ee294a30c10fa28c528af25c28cc39960ad56c659ae8f89c8519824dc74a6a0ba28c2da1cc771ac8f8a51422a629214695ab62d454d3115330467858a764f46da7215a2c5690ad0ad28429214128eb4ada4f4ad1472e2949121124c82b5692d42253915b10e4f46d15310a4f49c9292ba4dd3103e96b2d2a3847a7636c9b8a3055d471f58b0b11b6a9839a52608478ad1822bca550c1b413ea991d28c959751423044ac871550518da2bc60ad6524b10a352c5553b32d27)
(br 71
(k 9 21 0xa51b64cca1a521ec304890a54744b8cf2621394a41e474a3a0c90aea8e5e8ab9ae4e52914347425c6788707e10e34a760ad2854905724c7b09f064d370dc3f8f6252615311ae17a4b8c12ec2cc3c9330fe25c9b8cf12254cbd09726e2868e94210ea48f61522ec930bd2156b1531ae19e649632664742d29493713767c9995756c47499ac20c926e9e89ba3a28e44af6149584bb1ac4a48e85d89112923a6189f045224a10c92141a4cf22c26e5e8d712e52425d8732d2f1531d22b42993d1530adad25684a8ee14c9e8f611d15a504a562c3a49bafa26a56c4bc65a9219622ca527a4483d93d25c4bc4f98205a52f224608cb1762543b8659d2a985327a98807b244ad56c528529d21d2388b48e9176a08a113b32c254970cb4c460ade2764bc15a4bc7b26e30a9eab61123683d92e25e52851ca130430497a622762f4cb4a415a5093b1824dc3053933d270bd9331ecc58334518c356c97a860f66081dc9b8f603b1e42b4548ba29d2f13d2541e44a8b633460a7609f4bc25c3da7628c4bcc909114629498823a5e6189d99e45828c9f13b4bccb028cb30f6b083b8a9304c29b68f84997126a1265484895a50455c9b9423a45bccb09114232cbd0a912728c27c872ae25e65897897a523580fe5088d4bc9511d196748cd294051aba949632c2504a2a5e49c504cb12f2769c9551b63a53111f25e10eaf827d9b1bc27d5306b18c292439293343353b12936cc10a98cb182264268851b6584999451bc6493725d2b)
(br 57
(k 9 23 0x23ea39651494eca885556927a55c5aaee66c3a4c34ec4f96528e4e52709da3e286a49812a227a959274bc0baa4ebb8c33369d8db2ca57c9c94723eb7852d372b2574b896512f4ecaa8c128e19a254aa95b1b64aca1a3e13b47d3958424e0439694ed272bea192b1573a44f4cb11f0bb61d2f19e9ba8227217674a6a0cb4dc52c9c8cb47c95a6209718349d5b0bf4ac524a1850a56122748cb2943a430c3d8e9282528cb5a42646596633d1d05d14a33c4ecdb26e50ca093126a21c4bc2964ed2f286286b8a3e32447415e3ca3e56ca10a53044bccf2b44ace908713724ccb51449c6b8af26e07f04ca3a5389f4bc474e912f4f4a08cb29449c6589d8264a1474658a94bc3692e2b62944b8cb0911969791212f0a53a4578b51969396127a2242d4528a72a295937276285310991965989389f2561ac6d98218267832c9305289124c538a916a1c42e63d95a32c254b34bc2543c89ba5ea18958ad27c1745298214a224c319e36d1f54c244508bb0772a425ca70912ae47c6d9662240f22f43592251c24835aae528528a08495a42a42f454a5e13550c4955c17e508ab8e22cc5b0b4a5e5054500dc24a5eab850ad2b08448389529c82f42287f1062a4458a7082978890792d2618389262cc91097a826795a272584a989589c92b4ec4ec6d1529789a93e14a2763d8a39370854bc9e94f0bf49c9f0d6ab82e89793e8f89d99e2766d98210e17a52d2f32d29)
(br 50
(k 9 23 0xc123a01ed3b4e4a9828c972766589ca8655c4e5472668f88e88e9972141468e9615ac2cd391820b11829d87b47c25ccb0b18bfb2e8f94752c5244b97697850c5dd1f294ad8e918295a8a0ae8bb614a510a4e44f4ae92e634a51962ec9c8a992ea4a5e664b8a3a12e5e86d13922432c584748bd93d32ca513912e448c34ac5246144bd494acb89472ba608a3a660fa4bc12f52c9f2b61ec2cd3b12e2bcb119a1e4174c347c304cf4dc1372cc162544c093d4bd692ee5bc9da3a1b46788918223a95a6a05288b28c4999b17a56c3d93927636d1f13b304b59352863a495a6211d05f94a4f53b13e1d26188926a4e44b83d8bf13e6093109f14247c6587517624c5789a97a4ec618ad8c119a4ec498c30e94c47754c67a6e36ca386085095a97a4e25e19e2cc30c792b428c57456a5eb08678ba166052c31584c0931574a2a5e12f24c3b8da38825ca31ec28e978b317a19e1e4ad21406e079284bd0a88b3574594bc569352642445685f15e122598bd4e40b624ca32722fc5993b15e2f428ca10a11ec4e4852241b419a3693e08f94636c2e93e1b64c85094aae8528915c44ac518db4d467895811250a561a52f272439822e21822a99917a4bccb12f32529)
(k 9 19 0xbf14225e1e45381681b9423d85b1a449ca50a111d272938b195347ca31392762768f817ca3504989353042a41c41d89da824c52f23e3245cc8f92f17a2bc14a22498a4e4ac28cbd0a323e4c52f2764884f8618db28c51c5692b4bc27c6790a08949c5b0cf4dca108f8af0ee158de824455142518448a525ebaa4e1422b49d91d0f64b8cd0ad1424bc678790a32248555c142979310a716c4b8b31352b4990890b315a23a5b4a28b327aad92255467a7216947cb794b26e2aa938bba564eccb1922489c899a5e284b8832c4686d07a2844acbf27c6152f19e23e6d8922e236ccd13921cc14a412e49d3b0a507f4bc27a4494556c58d691663044e47b1860895a41964f98212e27a448659829d8a18e930cada4e51c13c24c6592f143196a29624e427665a7a15a3c8ad99a19627ca9a961624e4c347c47ccf4dc09917674a4e5dcad9452562cd351324ec659552863a450474a4e23eb09354dc4dd4535214c5f93d25698821c9e86594a0f697897856a7610a958a29964b847c3f8f625c5f19e9b85889919659a3a16623e2ae24e5e89f1664885e89214a3fa5e1dc17a3c88e93121c2e8892729d8439420f22cc5d87f12e17e0f29787f2841e45085995233c4102ed432844901ed7113712e5e9351e4598cf244ad0a0a721329793112e4289c9570a127255d2f12f1ec17466a3e10e678db30416421d7117a304cb4a457)))))))
(br 141
(k 9 30 0x1424c4529b62649c9291723a4658e30e31aa1a205c8992dca78b114a2cc5754d0da9893925e664689b633c65a6e17636d270989421b69d9270e332c5382e4db33d233042762726784392905b0b91dc20c65cbb8eea5a762b21729da6e1724ec94a3e6d84394132c748d13044291d2ac10e245512624e44789928a14a5c8419562aa24416448972358479626584b97615625c5d86d4f416228a9e8ccab2659851764f8b714e5749a89c89c95668982474949ce1222621a233c3ba8249c284cb0b919655833d1f19652982214a30db0b933c2726d90e1425d8910a09a28e8e72a42a43545593114108738c56a4605596ea085da6e48c2ad3d3445052902acd14e4438b12a238ce71d26095e025ce70e7264468ab2b24f4209821accb0f22549a8a31522c45791d1d236c7196a050a4a2bc10e9294639ca910a1e44483b9722dc49416ea0af2608d127a1252da5145ca829a8a0a3a26436c5b49305c8b724d1d0c14941762c4498a7494af0a0868abe92841a9a38d1f0b915e304a6860a4a36d4f14f23e29ca188e9669d85d8e339d3918112217625c8f0578b32dc5bc9f08d48cc10c126a25447c8d28c2e45d93212e1b49d8c115e19c4192328424ca908708727c4b8b715355c2ccaba822829d9b638d290a51662641cc9f02351d2cc930af28c15b474af50414a439571321664f8770c128d290a52ece9334194276429c62a4c9)
(k 9 23 0x24a12326a5c4a307d2dc296578bb2cc48d3b2ae94855d291469582be0fa5ba525d8a0a4655ca1828a4fa5628a91a4aa498224c2cca916209f28c2cc4acbb0579762044f8a313b08d2bd234a4c10a324c1725d88108124c449322a42e4b14e427e3998614a25c0674fcb187923d2505494a9580f29596e2cc8524603e4a45c8d72920a9494670861225b853d291722a82c52558ca311f08f4942929c9452a6b694f15312523e4f957175525290a7a9a27291aee58c47c598bb4ecc136c36c5d8928994dc4dc4dc894e44089b982688a284485d94a408a496e11247816d3d27e1125b85f94a27e24c4f9761416054d0a098127d4f55c5787910e2341b4a496e4ec52c9d90660a520af49453d5b176302a682bc9f12221c5b9822b69993b4e451c24c9d89f96e14927cc10672bc2bc874a45d966469572ee4fc4294d2e60f2ae8aba82634b49450949269c859aca102a49334dc3044f8948bb2bc52c8949c17e9489490e9185b8498951329da3e1372cc3383b94616628cb70690a311e2cc8d03597e9f94a14a09310a3597e16d8703594a3c89f84889ba7e1c4b094a5d85984684086121c4f8b756c2056b08917c9f8a517657859a468e9d238ccd))))))))
(br 116
(br 100
(k 7 21 0x28eada6a5a4ab893a8a2969f88c93f4dc9c93b09d16695847a46232989ca13729e57cb99233949f9412728f92924a0579662ec8caa22c4ad8812e62329894e2a21565143e9961245896a135464588810cb2ad7908c95e15cc33949291f25236d2d25e0479313951914e4fc8f8db25e4a4928494a710e254598db28e4fc9b85792d4bc11e8c9ca5da3625a4ac4b51f1764a44a8d124a23c599d626e0929d6a794623c4889d16a2ec9a8af23e5b8e7)
(br 143
(br 101
(k 6 12 0x5044c9ca2744f8af1522ec0a520ca90a51634ecad96e15e4193e4dd3f06d3945a99a0c33948e94d27a5143952713e4ad1917728e2d4b389d48c4fc4dca916e51cab)
(br 109
(k 5 10 0x1761452fc294d94dc2ad250bd2e4d91824ed232824b47091d)
(br 140
(k 7 18 0x1861331a220c9b8a91169a9d649c958b709f26609f27a5b88d29c2352713153c4a42ba294792665b8294b72665589f16aa289e84788b2943ca8a5c49a929091091234a50ab14d2045286f1eca70a5224252288a527cc3022a6a758479aa6c82ec4dceb186354a691d3449992d1064ac5e97e38c0871e44194123a234c3246098afe2f843906474b595b12a5b84a9762fc759ca39c2b69a93d17a254e1)
(k 9 28 0x1811222945789b8bf204295310bf13a4dcb70a4a9e9e8d127c0b70da4f8fa13ecd92a9f84e4a51375a42254129248c54d4d0ab16e9f8549312bc4a41452529f86d13f5ec4fc3692754ca493ea08a52ed253342ec6898210e99935027a5fa52689d64ac5e8a683c8994942e42d29b85bb225f4a515d0b73343353128a9489493626eaf95619a4689496a0514690b927c832c6234b729e12a24a5b85b97226cab1293352308d1451a44a5590ea2f4518494a728a529d609f16a9285591a619b202dc48c1bc2f9234a4609312ed3f02f93724e4c4bb5249f15266a5a13f05592a04aa62ae8a727a4b4bb2a29a92b152262689d630c09fa5a594a297a4a4959d6a085ea6649c918bf1b26a861498852939262ad85f98230a10650c9f13766c2ac28cd11365fa7e15d344950bf23c1854fc4fd251724f8790ab2544797609b15659c6f2bc204a29690d124a528c111254ca90bb24a26214a929411825f84f92aa499a26e1365b93317e968a71863551d1c206089b4741821024da3ac48cc96128a54d312fa5c4b288e84d98217d4d17e4e45a92d2dc758a31622f49a8a71862ece51c604b49f504cd2662a46092926a4ac5e88b23a49c689ce0a989b94f2fcb39271462bc9d80ee5f99a1943353d0a5234518b54a4204c3094ada4dcb49454d4384c127c09a8ab3843293e1dcbb2624dc7588f22d3f1312a427a9a93139c5e84d49495f26e5f85753539c66866a4a15626e5f97630cd1024e9a93e70a5a4ac6c8e50e726a4c49288311a28c5f95d38d1b))))
(br 151
(br 109
(k 5 10 0x31c96933182364468a52ecb2873282474638a91364b4bf)
(br 95
(k 8 25 0x4948114a1529693728e24aa989333425240892a9a2942965152527624a5da9219a2cea49572628d9663ac4fd230ab98251429440857857902929231264cccd4740965289911d4b4d314a2651b11b2145952527e2d2a28529824e45488d8c10c61fc9f8af4745993309b9a62cd2d0ee20475a6a0af34cab92d15624c408772a68c8214498aba8a2d24f4ada6e6989d0352a4474af0ee1fc294eb10229259a5639c6a82bc8d89926a057ae25884d35a23d3b34c57c910af4744752d1d655c3b853c7107d2c416238a660e24095d14f2b68e8b99067388e933334054456c632c49313e2a4479a6b88812529298e10e2bc274c124a294918a909d98e8c8a49767186991b2521dc668559d6688bd)
(k 9 30 0x3647282ec0ea2b64dd410ee494b314a20c49cd14a44c88d93b2349f09f21c24a5046896626c708a52ac1665d8831ca8e84b45a96647452847481252176b885cc52966989414948f33436420ce530c23a9a9712ce574a99491352a44189f13d026d4927ab39792c652d351675cc52c6a99b08f27c8da9e50d270a726a688438fe4ac729a60d123c938d317a4aceb1c61c206f524a98a50e11414f49695514e8d943256598e325249cc897d2d257ca59412ee4b4a38a72aa2ad1b2929c89f98714a9893502ac608ad8bb26a598cd46c379c229d1d0bd26a38c958a746411d464ab25a49ce5029549129474a285da7e49cb31524cc5e93525638c72a4a2b6618d51b23ac18f4d423c870873ac4488311d29c5892a1b4388254a2aba5f45691d09291d2547127a9584d492824d5d53c49d1d294a084952b2c44d8a7119354a909b1271562288727cd32bc15e708cd39c2345e44b42ce49849b024b44ecaf2c48e97929c2681065888d132c0a560c24743893111a478a898f4d4d329a2cc15e5589923a48ce5252252474cd047afe27622c0deada562c4298388eea78a78a8ab611a5a8b12cc1f48316d4cce704ecaf46421c378ad1160e2a782bc8b24c24cb539c544b90b527c4c8aba467182762452d0af322758e21332bc3ad4b23aad89584c8ad56c559a615e34c5594e1a62344d4eb13b59d19354c7)))
(br 147
(br 109
(k 0 0 0x0)
(br 115
(k 7 17 0xa89291c65d8a98a4a3a292a688c8d620cb59332fa106389622923051d4ac1494752b16a16aa385255d0de1f52b5ac5d93b16a52d4d5fc1163eae629212d17c5a96620d291c22a2534949331454645353d276718b78931622a42c49f32cc70c71c6668d1)
(br 99
(k 8 18 0xa784693f1312bd2d266334234539792ba554a486a85da922c54f24a4792b19b07f52c349330c229ccb04fc9aa5a6587d05799699892a565745390611a11aa48cd14e4f49aa4626465244a285f08727e234b113f29e3487313f2e46684993a29657996162d794b25a62c6694327a53d470d62b4ae96e27cb504c8b5126918832be11a9e92508f2bce30831322d45b8539aa8c84c853c770aa9712bc5bc9f2c421d351710d215e3b91a1623583895126247a5616222c9a94f14f46ca70c11622ba9d93327a29253a3a14e2d64ed5917f23a418ac932232caa862da658969aa698e1)
(k 9 28 0xd923a46c4741415249593f1ca8ea7a12d54d4f3347588b27e126688991c2365291294d45046a8d113298825a4fa525a8305491b24fc4587701bd2914a6691e39523236598296599475246c8eb04e96a688e1236928364759aa8c849821d352666a9a606f0d94b44d95d23a48cb300522485ed4f534b310e2944c9431d6a48a9334958e5236464708fe1a623c3ac5d8d34b49291d2361ca8c89f1061fc5a98601a2528b52cc9193e49496893152668eb1b246c8c8c31a65181329b8811fc5e8334b525a4785aa3210613711e5aa5a2745d90e48c6989f32c5ec4d46a8b153c6c848a322328d8988535452364a43ad372b24d4d91061226a9861b29186888d246464b5014a618f248c4f89926a6c9760eb3552d030c4f94a5645e8b53649688d4948e8e11ca16a364cb13d1862342d24f9530a546ca084f8a8a369880eab393e6089e9161b24cc954d446c9695d2a616246c99a625485dc691371374f4c10a4a6a989a21525c8d51ca6994e1767182ec25a9495353c5a92514f51c99a92292a18cb27e4d49591b05d93d05d93e4d54924a8d8c30234c12cd1d17a4ac999c23946c8d50252a29828d95f29a4d49c93127a504929c602ba38452982bf9c629c5ea8a5549293d25623a2f4469ca3651909892a4b49291d098a6a4b4544d523a548a88d51b24cc770d91623549291d2a226a99ad24f4224143544832944ad3d27cd32bc24a504ae93b1a2598b515e4fc958bd24646423c599432be4ac0a52a24fc99939534b8a8a4a53716a2ce4dd2319a014a3caa28ca9a2d44ca4a246ac9b216a9a89294127e2f49a92b232968948d1474728e100d23696a584a493139413f2d4e519439446a324dc30c4f88d36436523149334cb0254419ca55d1938cb7))))
(br 115
(k 9 28 0x17e29d1d11d27a1f4c6a6a23aaf9a24ac3f982182579192525d4a285484d49317660931292474949c60cb08f0b132ca90e111a4e821ce32b45583388e9821024e88d1c25f823a3858f0e65f94712617e4188b1c623cb595e998474305492522689d17f0ec2ae469692aa45858933116384830a78afa66589291c2388a393332d2b0988fa2768e9792d64a44a47091d11e2767192b4cc11e959168d98e06f0c71964595f18695863a3250c9b94126a23299aa20d12fc56c162ad8cb1492b659a562fc5d82594f0be568ad92b2ac56d472760ab1f445a3663824cc70de5484cc9497e8e97129a54ca49471166389491e23a95822d492cc5d8bd26a26a718a71aa50caf246a583449d8ad16221c5797e38c12226c5689927aa297630c15f2f64f9a514f55427cc14ac5784f8958e322c22cb146c162c395f4cc5984cc8d1554ac53c9f2b4c7022d1b252276a798e4cc5289b5441962cd2b0de26468863a6611d1029994f2bc9b94127431c10e63a6614f31d7d2d24dc9a95248d3f079045a562524754f08e9024c470a66638d111b2a44f48e87918e4ac9a955304295230e1464a0a721260911442e84ac59922544308275711963891a06b4ac4ad3f13f4a4718d212b2e651c9fa9a4a53912b16d4a53b0a89c68d822c4791b152574ada6619627e0a42a471196a495b4acb11c263827d2b17e4e48d8e114e2cca098248c9b8d12d415b5f44ac29e40a92256ad8514742925a52b234302958a78b526622c5993f2c48ea9a1625f856c56c83102958a7a3a2fd3b0aba3a4ec2d54746c2929993f4a47098e4d4918bb1aa9684fc9f1654cca694127615229e9fa464e45352d236344cd)
(br 99
(k 9 27 0x998932525f96b24a2cc4394f10615f4ad4706aa962665fc52c9997e494b786f1069d84949d9965743e8a71b2a393326223c6c9290b62c4958469ca28e65a5a25652c162a39962fcab53c51d452be0a699622d2d17e25646aaa5786a85fa7613b35499a9e5144ccab256254928871061b2a3a322de26a9994b28a5a8579770961aa3994f10e4ec4d53307d08717e9d8a72da524568c792d0aa962438958a22562e87b12d1a49c810e3687d2ce588690ba2b5330999629dab21555f40725790e63c8d060a569aa8e6984d49488926622d43135266968598af4ac574a793308b2bc588a94ec1332be968af4d4b8845aa653821cb151ceb187156156578458990fa29625aa79291325595f4ac699552668e85f82765248731e699351022354715f4c42c49a9224a51b03ac9c89d2fa16d2c53b1022764c98927ab88292969622cc9e89d0fa25a4c8758d22055929a4a54728a55c488b5a3a27d23038c51c8f1d6419570ca0fc20c6f48c5794f11a08d32cb513534c4f91d2e417d0cb5acaa86590e41841a6623a50cb68e32342a232c398610fa3048d53c2352548c1ca558cb0cb20d2d0234cb24a514a78db48c9111d053d2d4acab11d4cc8da621960469969993b2ba2cc0da6591614c4c5250fa968e323657caf03944ecd51f51d2664944386a95e5f8958959330cb48cb91b65a8d34fc2d416a34a664b49293106109116e48cad95f28e5c46f0614cc5a87d234438c489f2ac16e2ac3485591a1064f99613e38c9888923c27c71a862fc9910254c2d49289f93b13b5241bc65865a4619699865a7aa78b49711969291aa684b44897e13e9884c49297e2448d049902598598d20ee5b4525310b5584cb1c6948235491c632c102a48e31222641bccb53c1964ca7a0409662654f06f32c5fa621561522bccb25a99a3a668e1)
(br 95
(k 9 31 0x5343b94a9283ba664eca92464b494806521c4f95311aa4805a235a116e408b515250d4126228e91a92574a28b889115e2822924888a28e9186b481122988b52ba9489e953046a92a09432623029494b0b551ca2a9a9299a304077295492762d4eb0234a999a244451525149c81632dc3ba922c6bb89d15e668a927255c5325a264618c1474718e12cc013aa1b0e2ed1d21c4a4b74ec6a94d12652492947236689350a68a693e28296a4a24a998968fa728bd0e54ac6d84ac8e943394a391b27653d1904ecab8ad817c17c61ab6468a52921315245295b544262a8a764fa361828e89ea4a5cd3525a4ccd32522044b4b30518b50a55a4ad8eb4d43a8811322c4a09392523342b66986984ed5d28ca598215b2941dd713342e2a4a722bab29334740ad91a474529a69d96527223624cb29392e22acbb09933499a4a688689291d64c492859a5a4d5530a58689515241cc0f4d124a1b53b09f2141626891213b56c8ea4624647452952182968a389f1823b9a63ac948811669585d82b64fa6a28e13e5691d27a16268a76699392665944d52d1022cca98599d68c8e313b23a728688e52f46a8528214a7474918a936d3714912927a50c988a685d89929a50427cb528e4cc23427c77495290990b31763ba3a23a548469caa489285a8204bb4749e8524bb4949f1a23948502442445b8fa2d49f182948e5059a4aa08a909193e8ea5a059a523b92d4ec045295252bccd1c63845e92b1aa34c51c14552421525384579762f4ab8eb2764dc9885da3a34c15b474b2811a408a527d29246a485995e4ec4c4409370a49324a4578b3474a993b246ab82a52551c2042ae4fa5234457a7a66a3614a1828e8d336d3f)
(br 91
(br 149
(k 5 13 0x15e4c45593b394ab95f29e51c5a93927e4b41654649a8d11194ec5ca6e2d4294c327e4c4d9)
(br 155
(k 8 22 0x8d0368c12c69a92324a4f4b6959276488d1345451e47f1cd650a28febb834ac654c2d24591e1824fa322329489eab209f4653108130c5744ec479863449991a4fc4d46886893d4942b2a2a4613a94956528b500ad2464eca51654a57f1fc9a829ac4afe57cb8818aca4d48f4641221d44083494a5dd1911a30d6f1254fceb04193e0be5588f2e4d90ae93309f4fd292aa4e44c41cca7a7e3841e54d1d6224a09472a6929451294b413d534ae92913e5052528e4eca994925a29a1029684519614b32d2553cb305d8ee2cc9506c8a08ce1e52529e4ecd13341960ce0a7aa6ad8de50c929665bc4ecd11266688b09f99a5d80de528933349a8bb13a38c6d8bd1463c821c6892d2a65245d8953343988b146559332464651d)
(br 159
(k 7 19 0x4b4166a4a9e294cd03e8d14a53101a54f1a21f5292acb394312d25255455896a826587596a25a9c872a760cd4b4949674cc9a8cb1b22544c95f2820b4aa665d4d282b28ada8a51c11e5988d2822544f8cb4a432ce5334334b51b64cc9da4a13156c559792ba26c4f85999650c6f14315b32d2506f14f28a598cb5942cd2913d26272899077344cd2668e81964f8e5334a185f2fe1b24d87717306b146a78b927622cb32ce918e3)
(br 163
(k 7 23 0x1732b64b5492c2554ae8a7a5225aa9945026cb32e62652528a52c608b53944a53914925a574b31ca534cd0b34a4618e11535144953916a3ad3d1254ec504618bda4a16562cbe95525aa492927659c719534c43944944b54f1c232c7197f5243b96748c5e9191a236c9a804ccb19a4d45e9251d648c3b8d125236d33)
(k 9 28 0x16614a688bfa3a4a40a9a8652c919664c452cd15fd5b11d1362cd970b309b2fe54c99a4a50c504770b365c24aad96525224c5046f4745cd8f524594a499623a26c2cccb11d196cb9ca2524ec8e9532461dca58a492d0fe1a229636475afe0a61844707ead96b27654cb314e2921667299650c71aee063394bb852cb30bc0bcd10b323a344948e514332d7f1432664ec770fe29cc7b3e17c1413342d9730e52524d4cf92d246a5997072ab636c9ab0e599532661774cccb059a929d8a731e38c8f18f2468c87289291d07363c94a8652c47472865a524953b19711e5dca5b3e1a23946506f28663c9d94b4b41a2608e520cbf8b52324f832c4cc9b3949491915338c5e9352bc1494a4b30d10eb0eb534948a192917a4b55b2ccac9531c24ed250929ca919350ab1534b4498bd15e2923945a4a98e52c6574c128a52c5d8af11e4b53b2468e894a664645385299638d6f0af0a595e2cc75a325bc4f92359c14a5049e93950c9d92326624a98899125394594292a092d1971ca48c5293624c57ab65acae9731324cd1d2ce3845144c4e52ce54c9d93332c32d3517a4646d8464af38d5f08ea8659c9a9332464a41ca50ca9872a96274458a347494967276598af14e2468c8cb02bd194cce355c2ac14d4944993b2cc16f08a499022452506f51420494a460711022ad250de48d3d040a522352d276598991c224a52933272a48061d5b24cb3266515492ca1dd254c407f15623c518ad0ad11e308912cc4b5312462944b47286706a4c4918a526c5787706327c49a9250d1d059a4a4745289f25a4cc9492332c4a4929a26689e87711a4c49d9d61968c93517a36d4f)))))
(br 87
(k 8 27 0x9994f334469432ba54d3117a0a595532cab3949d9352720a994a5988d14132c588e117a38c558186728bda5a54c3388732d3326a29c9da4a071827d4124a338873342b60c294159c6f2eccd0ae29cb78e354c4b53b2cc5e9352660cb2aca092d3951d09eace51c9d95346c2964ec8d947494b5053ca395310e08952c292339530ee32d4f10e37824c6f2c624aa3a92c095d28a54d41334495391d61aa9682049346c51c92a7622c618a716a5994326a9484754934c47496896a6a286a584d4eb1b29d9411ca08e9312c65587938ca18e129e4b4608d917634d3309e87591a4b45e9333547096728e4eca706191d14e50d3320c9284389d0ab234cb07195918f4c53323a53c6586191a51c538b313eaf91b46459c5286684f996598c318202951d1bc5599a4d4708cb24a5d854a362d471865a663ac6c8d34fc46465d33272574968d92ae57ca794724a384619291962d48d93f09534d2b)
(br 83
(k 7 21 0x10e32c11b30ce51b63f9672761231234745293b0d13ac8f286c784dd7f2a64ec9186f35e46ca59432ce2f85704ed8f23c91aee246a389b8db2764a48d98f28eab8b31527586f13a2f4688e51b22626591d0254691a27586f4a48d9471b648c4740bd231d630452925236698b553c26a2ec5e8d11c24ec65a3246c9291d2661a69194757c1d634ca8a6a5746d8e526e4949d92d23a48c8dade13146c9f)
(br 79
(k 8 27 0x4c40ee2ed6726e4993707759d412cc4c99a27e6589d9a28e8d91ca378408d107732c830534811963945487d1371961f4ae8de3444c89f9766695609b8892cc498a517214f2cc6f13f1f4688a33348d26a0728bb5042ecd112666a360bb1ca668cb48c95834423a26c671bc729664b459ccb01dc988d1684c7899334659561b29181fc4b4e51a26691a05c854956658bb019cb353c17cbb1361cc6f06f54c32c833349d9232561668d8e14fd250cd2d40339a731e0ea5a93b52416a204a0afa58d3714a48c4389186726e929660969025998f54c53ccb07f14a0de0774948d2ba4ec1bcad8378fea796629e0be32d2d2764944397620c2ec9915710e06f1dc65a6e3e85d96a9f84f53b0a79314dcb589b0ba428ab344cd4a43851905994d27e4eca188325a474e530c15717a7289d1763849da324fc9c92b2524945a91b23a718db0548e50f68e9591624d4958cb0cb1dcd3)
(k 9 24 0x4188d23a0de32c7192b2ac1c6598b91561bc990c327617c9197a04753719a559963ac718bb1464ac91a7e2be0b52d21069a9392362be4dd5915f56c57d311668c899a5a494c32761520cb4dc8d9568e88e80cb2649ea6e55895146618912764ac469234fc2cc7199a3ac7f16210a38c1caab872a5a3f830c95ade36c598474d317654c6d87f4b46f06f16638c4d85f25a1ca3f8db1a43ac9291b1b634d3f0728d34fc770d31d64989fa7615638c5d8c35240b54fd371765bccb21c474066a62658b111d282618a3394147186c99592d292a363b92b16a48c16a438d90cb3349191b4b432c32c870c136519012a2a44d96a11d2244c48d13a21c4d9566592b236728e1030966668fe24a5d9291d638c6d84b42ad571623449d94921c528a325624cd353c32c6c804b19c1147714151c79204378715244f48e9024dca384f47910a94a4a1d428254c810794743b8a794123a9b8de5584086f0a621c3091a08127e37891294b31320612cc5289906d06f2944749925a5499603c9252cc348a9132204ab0da224e53342ca9a92b30e59cbb947292344729a605296625525026e379666691b26a4ac68a522c49192d3ac6d8729c61a6618658b30cd252494ab2560893349486d2469b87b0cd21c9d8931d630c5896a07588b4d48e89b17a6a8759861d630c498a526a2f4468ab364354d3106494bf8214e538c244cb4648f))))))))))))
(br 114
(br 145
(br 111
(k 8 21 0x10226221c489511dc4c8b71128f937256042a864c95b0b947c5f89b8a889f30cb325622cb90de2fcbd26214530d4105c97a23ca096f26e27c4c95204c97a17a5ca3a2dc98946172264bb46409d26e22c4fa828c8b31122445c4a92627382b217a739724dd192a628d2105f26e27c5c8832841732565ca3e588d11511210348ca2157127c21c4f85c43191e21d2128c2a24387317c2c423c3589f4849704395f28c47c4acb14e4af17e17611e2053909d9469b8284399762c5451ec11f21cbb17e18c4589f20c20430e448534849eab20a61722bc588bf4e44e98609f54427d211452848e8b29632562ca9b93927e514509461764185c4bd1594dc13e5d92b11e4e4a294b2eeb2840b1e3d8a29868c827539344c9)
(br 141
(k 9 26 0xa4ab2292af9772da09110aac9771d68c8ac95f4b42324c84891927c28d2f1dcd11252f44d52130c558564d12c48e84e4d12424649b8bb17e7386c8bb0c3146438b32fe51c73873a6a8c92d26e4f4524738ab27a8e9211422be9288b0c325c57ca31fc758bd8a11530fea48bd2dc2dc2dc30c90956494364b30c63f8bb1d639c4f141085464908e70e76c4cd88e91961430c27485144484a31d6c78b99375bc2da2da2b4c314228c558b31765a52d12d13d16ea48a48c339c524bb4742b62645194d30c558bb1664dd592820bf90e4dcbb1661fc176558b31dc56c969491126182f88b0822f41796e39d2113d26a1592ec5656b1cea48adaee1a32dc164b31ceb9a329788e8b48389392842b4e704759f4e52d56c56d591121834e4b395d2d256ca9851976176ab9c324e51c73a9225a16d5ad491ce2da25aad8951e4215570a4ab6afa420bc94d484a28951e4449392921ceac927176a185656b17f2926183cb3228a1e5790ae8f2c4823aa49635acd893316b5cd3915719312e624bc8f2e18bd9495042b255ca28f22b2d48acb3262496b5a28acb83b9769282ec73a920bb524ab8a49ceb185154962c5acad8e7564286ab8aba824e45754526a28a30d4949439d2705991a1cebe93d17c58c95464bf3840790791d4418b31229286911a4845c88130c589412e6186a188f26e1868ca6226609f11957c8325e5c85d8978ad20c5188716e15a4f87f30c1065c8d614d132618850c32c45c8bd2cc17a8c93123c669b6026c758f623c7709f1863ac8546414530d192645885f9272f49d8938c726e16e9884ca76474758bf284e3)
(br 146
(k 8 25 0x504608a09565244f9575145e82e655c5e95ea2ab22a44c84f5412ba2f42ad1d2e4619712c68c8912a22849882ac16ea2b225f8a58f20b31441c4274598a247c4d99147409d28c4297e4882ad1d204c302ccab102619321311312ac4e9192fa61a6a6c8468b7906688b10d13347582bc2bc5daba3acaf97b1464fc5f8c30eb1761ec3acc117e28c771992f45982fcbd27e3985dc7318621c5b91d132a4a8a2722f42bc1bcbd1734ad4516610a5f8b1b1e1669f89985dd452fc758a2ab2a485d84d5771392928e97e2c6288505775bc5049c986186525591d617e27e2cd5d0a23ac33a57adea2aae558bb8eb2862ce2dcbd07d07d55c758c31412f48515d284142378c317a17c598bb25e8e84acb72bcb938426c2c42e44088d12e9ba62056a6215aaca6e61813327e519360fc6188147c298ad2ae50d3b25616d2c64acb923c17a8f93a17a1728f9c22322324d92b262384ab0e131c31cc588d334db)
(br 151
(k 8 27 0xfa2a45c986a48b72e65649c9852da23c608ab2b64dc9584e85c8ab24e30c5cc61843ab2a986194613d3162742f96e5789395d2de5988e8490da2b4519592ece12c68c88fa6202b5534642ae5b93f29a54461ade4dca29c24e44c88f2f4968b1015a2f5551572745bd75464969c254ca293126e475211d631c2b44b8b30b7274618b7a3a47cbe88f28a4dc759ce0aa8a35cc9b8971591dc5685eab69085e94b2728c83fa3e07d17a8c8b6a3ea085b91938423270aee058a429b93529a5b42cc5ca32554a0ac623247c70a660b315aca9411722ad31131334db0af1721762ac5b82ad591594f45a9552e42ba4391e0bd21c2f4ab1761724588f8fa2d457a3a2ba2dc5a9894c51928a3ace3)
(br 156
(k 9 27 0x27e2b2429861c4a882986b214388a90ee26ca89862851d2665049589a810a5fa322bc1e46f0c31192545db725584ad192e415e8c93a4dc909c202bd2117e464c90862e43b9861bc4d92b266988324a88b90c327c9987d16646450a3a8f88f8a11c2968b117a232192619a21c263823e2f44f8c32e53b11958c1624692b4c4709b63ac2f423a3584745092d5e45f09088ea324292d30c1ac4195615127cb323e25a479922c46388c88f88ca3a2e4464b32da4847d0775bca195925a708a288ea327381e4c323e4ec5d823e5197a22c504bb2322749697225a708c711923cdb1c64c83ac618bf1ce1ce54cb78ab56cb693725a708709a22c45e9311c61865b4ac89d11e2ac588618ab4c49d8e118e6d95a1190bf2ac5c8b312a1d47588e9020ab166205191ec909c227c4c9350db2c4718e71a260828a5f82e4c32ba8f9312423051d162504a18ac95d26615b4853b0b113a23c63a3e2669884e89b13547c5d9866d85c8cc9ce9584e8af8db2a64f4958c4953050abe18c7f5243aca199d15a474af066c3b1456147f1d60deb78b59552bd570af1725bce707b09d11628a599670b32ce5ca3a5d45f53507d5541f458c9d6745046d15a2c69ea3e0b3ac62cca995625cbf4642bcb78bf27a9092d384464959a238cb7)
(k 9 26 0xb91214ec4d4a0a62282669b61725e8c29311765b51d09a9862bc7593128256456a323443446092123a464e7026c2fcaf2ac5c8eb4643f8e7242017ed292b12abe935214ac8ad2ea2faaa8578a9a82554a3857a3a1bc2acbf2beae82565f89d5749a8ad95e57c8fa8a2b258ca2857a5651cbb0b30c10b31821aa822ba4299d2ea0ba2145f2d22baac8ad0aea82aa845aa6282a38eb5bd192765b8a095911a274909372a22b4ba94526a4c92d3846482bd450514b9262262514c34644c55517a17a5154914b47cb692b2dc9d8959322b4759c61ce09b936569672562cca08b905ca62262a09870ad1ce5f45ca661469da3e09da6658c9896e6682dca489d1b213a3d8991464dd1f172619b60852dce10599b6908958e11866884c4db1c26081b29892b17a264ac9411723049096e3851d192a68988d10e70811d657aae594739064fc4b87f11e2fc5e85f2924dc5989f1328c91f04da7663890861aa631c479311c26d87087701ac9f464378971366187f11e2321dcaf061a42504bf16219223c5c97a17e958b30c33443452d23e31c7585c94123247c988e136ca30a092111630cb78594b91864851916f23e9d93118e6d84c85097210a6191f1d671847c759c65a8a49593441935fc54d6f2ce2deb48bf89e51cae85649b1863ac5fd7755c09d59cbb95e0ec318db17c55c17c45a8aaf82bc8b49d1917e4b4e12dc1322dca293515e3acaf84683d8e72bc1021f55d1725b93d3851923e2c44f93108c9326d8d130543))))))
(br 103
(k 9 26 0x9b8518ab85cd592c4564958418ada7215b2dca3266508a95049b0834dc5a9a22de214578c128454869504a68b50a917311a54d592864b499a5e1024c87310e46d4f0224ab4bd4516649c988ac8d102763b93913946d3709c9565983b96a5889b4841431a2aca5e26d1917e618608812626685b887173090a922629d9862365184da5626223c8d857ab25f4ab2c41421495054726c2acb1a5654c5048309b17e5198211b2662dd311322bcb30958b0982524ab1661669ca328e858811920cab4ac990b1166a18d139c2d412e9784fca192eb589693749c1b8e730c4788713f4cc23d1d1361372ac8c8a32862769392d00a299a6e2628c89ba5e49cab0ab4b427e9b91924ea18a189bac62669d92725a5a986266579521521321528e9272d4578e71c42665585488123225cc346c4740a928c419364bc46c6327ea083196a15e4396b0991069384393f04086f116a09372a4968af4cca114316517b2bd3723a09b156a088327e2d53b16321c26c1424d93950456840a321dc26c7310621c49cb54ccc132c23a578b329a51c349312922365084c9432729d8b99962762bc6592d2ac739923ac0519364954129a32c3991b0a329a2b2a19492369ba764bcdb)
(br 109
(k 9 22 0x2a6598b1ab64cd2f14150c2a5352ce53c9b92b25a0990b34cca1a72054d9f0f239966978ad0b32a42f5690a94d51f13f09912259a4228a2569793326ea3839d1f13a2ac9b92b03ca6e12e7382fa6a5352112114426e1be3c8bd4849c8690e747c6c8da1322ac9995523e60a7646c26a2768f8912364bca6a6e05b922348ab50426a9080ee5888d2424d537256488d925c06912e28579282488ab28e968488a111a2c42c52123e2a4e74c447c1629785ea9a5986d05054d46c9f899182494ab12151c1569094123e30492a6e25e48405e8daa6a364e45b899256494ad93f2ac98a5a1211824acab2b61442f91f08f96e4b4519254fc98a762721ce9f898a5e304a12e45049c8a0a5648496859a6a2564b8409534fc2f4ad9352d29b8408598815045e8ab4cc4cc9787d25a5c8a089f8ad2ba5049915d53c4687502ccb72827397a1ce438739363044893556426e0994ac3ea8227e4dd3523e73969182a2a321320fe2864b89d4d4c281e5352cc3789a9372364185ead253448459832c9bab253c554204911525ea325b426e398814b44dd4d096a36a2a5e26a98829c4bd374b42b9550ca274a59411670b150c9b85e8cb0fe50d4f46c4da7625e166264a68654dc232999370264cb25ca69314bd5309a8b329a4c54547c0fe47c4f8d94c44bcb31190a68e253865a8227c589370cb2cc9746c4e91a28a2329992d0599328f8b112f48447d3b17215a27498a6e7398612f53457c97a325c43489994225e2ac9b92b2ba4b450aca54ca38a6a761e44086584b96e2cc8ca821962761d43786325c6083a9562cc4389f2a45c85046f1865899a04dca2ab615a9c8a71363da3e1390ad4d49d2cc5194313f494a38a188124a24a9f82dc454bc4fd690a32cd1909788127e5151926a50c9701e52d15a3644d44bd4526e9c8511720fe1ed4129e1662f89ca7e1b51f0b94944b947146a689c92d24a1254fc5f4ece1)
(br 115
(br 140
(k 8 19 0x14315613299a8246c46c30d4128e2acbd097272514a996918d2fa514b328228e20cb30860f645a5e25e958a1aee5a4b709d22414e97a7e0419563e9ad28a0faa999d31a4bcc10969592de106a985756c30ca70c128e2ec93860a7225c95956514ad0910974bc4bd590aea8e4485daa613e608bf0ab5dd1b3842562dd5b17623e4ba362cc15a59a5e25e5dd9d04e8ad5744bcb48761bc96a7204e51b58c46cc30c34bc6655314325e4e53356c850c30c329d3f384604c111e2a53514732455c5b86f89c96e282664c127e5c89592727e4cc9d12725eb786092f0c14cc4ccb318626c2669c95147c47cbb262b088f26e8e84e8ad1762cca0859a662825b84e95627249c28613a549854cca08aca3a4e4b307f4dc08314e54a669f8b292e4c8558a92242cca288715a5bca99822a64cc558991333046f84c8df30d1b192658eb)
(k 9 27 0xab28623459a864fca28a4a9e5049949c264a90939222a53127209d2a412e54a865642a48904895b286334b6a92296a29322862b4669824e52f046a624d4156cca4e24e37ca7aa69b84c4a914b19a4e49f9322623044690216630d4326e13a2648909924427453cad9771825344bd432642b539028b1614ca949d3332c2652b0ab4ec508988b3186588eb1350b33049688d0b71664c9a23845c825c5399628a56c9d893932a68bd27a4ac9699226613f274a19450a196646932196a08bd26a4ec608a11622e4958eb4844bc758c31928f813a4bd491560b32746094d0e0952224ab4cc26655a6206358c6184fc992be21c264b518629e55a6609e1fd5b4dc639962e430d3b142152958e10cb17264a3a152196559310f657c4f851cab4dc9591f08b2fc6f8258872761eca705e4999964ac4f8bb1be2fc430e11ed430bb1c232c2302fc432ac2accb54c1161ed9f08702f9963848b54c25865a4e10e29c65956196c593b03f99625d6328626c26c27c5f2c65d8a608516e5bc6087b23e4bce10bc96a658df1a24cc17932c708b958c9d956318eb04c8a932c708d111d13332c9594315217c8f8bf10e37c5889114223c2aca716e608b19431524c4458c11a23d8524659312ac5c85f23e23c6f9121be47c3845f2724c43d9763ac73058c4b8ab159225350b760ca19c212e5d8992424c40feb1a3a31c50ccb0c112f2248e8449962ee3d88f2623ad3317e25e5393b1be26a689062962b62b62254905ba3ab09390a6a6a369c229c5484bc164b7384970265492b24e4e12e42d4b10429c29085494d0f24bc4d53b0ea47446889242988eb30c2242727089114e2847b0cb1164b8eb3251b))
(br 112
(br 117
(k 0 0 0x0)
(br 140
(br 97
(k 9 18 0x14617c46c830af19a28d2f1532ce47c7b23a2be2922f56715a2bca791f2ae17a9291d06147f0b513528cbf46c4d51f11f474275271ec46c518ad28e2886949083d90e928753521128d8b70a715e2dd5311b17c5ca5ead88f8cd05ba5e2be1065ba3659c2257d0b0a5e92ab614646c5689f2a62dca38a2bb82dd6924a0b90850852dd6156c56d534bc23e12d2143994b4bc558558ee514be897a4ead93223e59c3d8b71350bf5ac3f92729e0ea2dd2f12d17a4085f4b726a8f8ae897a5a5aab62d62d2ac94b28a58ca196712f54ca3b0a8d8244908a318b2e52f2fa514a9854ca78a9a822e51f1462f44b430296a5e0765e89aa3e42a36bb92e26a0ada5e96ac20bb95624e1024d4850ab6c5614bc2ad414944957d066a5ea994508912f181494ab04ea5eb082b2b0a5e5c94528c12d17ab0a5e56a7e09927c8f89709919c2e88f8f60ce3f85689f2fd1b4d49393f11b15a9c8106a991b12414ec9869264a383b89715e1fca38be15692a5e30a1852651b15ea083e84b89a8fa0b08a22d95325e4e8a09728f82448f93925e9a8b94b4b712709d0974e4b725e4945e8af474b3)
(br 93
(k 7 13 0x2dc112b0a5e1029c89791f26427c5786f2a62484d48f943224ad14f54c4d5472be29e55a3649c8e84f83684b97aa984b906132398bd89f28d2f56c14649c970a30972143691d24e14247c994bd851411324d4928604acade0e6558a1ac254d2f4fc2e4132979254d451c5e87212c4d428c2d89aa3e4c89aa4a4f89295a324b308105acaf234a989713228cab14125e5b88ea3e27a47454d1f11d24228d2f27cc1)
(k 9 21 0xab46d532ae47c5149cabe05595f46c8f8f6a0851a3aad88da8e10210a4d9271474cca988e93e16b1ed1f3044d44948f8c650c50d2f09793e5191d14528213e9aa3653c4d51f24e5cc46c9aa66bb96b02f89ea9e50c6a47b46d530b08f618c908a9897274b78b0906093b064848312d4cd1b0832e423629c939831ec419569782ba19493aee64c7b2be5acb981ed2f54d1d03d8bf27221cb5a3653c5844f8b931613e8da5e51828ca1a5e49d4756c2ba4949e96b46ca987b28a17220c4cc418a9ac28f9494742e44cc812bc20c90a5e08118d4701b49092758ca9831a66428a725e2c64c95628cc12dc2860de9796e1722e8a99322b45385695e2ac14654c4f8518be25d2f12f1b452c4e5452c69a82752f15647cab93912e5789956c1465ba8e25e12f146264a28f651c54c99a72ada3a11f1332565f8ab09f1dc97a3a272554452b251cbc9213056902564ccab3051d0ab46c8904284d561494969392aca294313954d3f0a093925e1255f49a89ea5e3495d04593a15625e4b8a3136274b91225e825c348a32e52d2dc2ac4e95a15f1ec4f80b6c0a3e49cb78a087e52c5044f49524ab59590b983b47c5caa657c504504afb022b2a9a920ba4949a8b1ab65e82f94f09147c28d770b92f42f5274bcb704d8b495b1494bc4bcb92f46cd2d2dc2fcad51d1b0b73041161941e43f93a1ed5713e04e8b4ae63044ba3e54c9996e1dc57a7213a2f52f0bd4945247308b04f2f43b89716a304ab12f13a25ca3474b3)))
(br 142
(k 9 18 0x149534265410995a4b717e2244945b98208930d2f2722cc5184f8f62ec17c2252f12e192146448970c91464293e0a31024f9822663242b65595f28ca0939055912b489c8c92cc2ad530b489a04d2ad350b48b558c51ad60a327cb309b1744e49993d3244b8f613e0a30d255839896a49825f81e832833ad613e2d96620c0b61945a87b1f4a68438ce3182acb307f58c2f85886610ca997e2ec5244b84baca5f41465fab60fa20c9998212e3290a0850c626cd999317e2b65192e4cc1349c96903889a5c85c87e264244692cc166a48a326620cb7a5612229e5189906525c4f8bf04f9664d85188326654c3d8beb6a5a0872cc5180f25987113d4f13e1334bc7b025c915244297e5e828c972a612e4b4832665096e04c96a1120e6a493928cc28ee2dc56c4d1212ae1fc3241d912089524510b58ee2dc4fade2921449296517e48497864a725054d09a84fa8e448b71024e52d2141e422428c4c96755ca494d1dc272968b6b483d89093527c5197a0991212e52d17a17a5044c8b3a5aad9790a0ab6485390a7ab62a613c910fe56c1fca35ac0ed7b13e16e2b6a384dad63193521460ca383aad63b828c852ec214519352f54912d0ee0ee3c8bb14917a1122d8b718d6925c12ea4825c994b4264b713a2f4b330d1b)
(k 9 22 0x29a6192f0b0a822dd250a4a4a9a8a0982055a92225252fc5051f16612f484bb27a0732fc2924d423e25d495ad4115b292ac9862ae2ac8f966163534524ada826844d42fd491666196e2b61565f9820c0ad6a4816aac8bd5345094118d5253517b0bd1815253564c29aa4982af86657b1862e4bc8cca6a57c27d590bda82a6aee2ae0b5a9a174534b95245949d24a5b8928bf13e195491b41b4b9534a289907a0b64e85349b4943e96e8f81944e8992dd3d05d0f22647705b846ad6b29255641e415623e4f9725b97a2da1571e456ad22ee9e85fab2141564851925e5351690c697629a2ca6190a28a5eab20975940e4b35ac2b5350a68388b915ab6935322429450a692b0bb1948528aa496e97a4214905fab6c085c97aa09a10a4b025e54d51d1b1490bb12b136186166a689b2665b8c328aa092547c568b6b3a24a9a85ba928d93b05ad1f46c538b326a2ac08711f30cafada5e4a4a365a4aa8810c367459aca55c9d8ee1865793d48446c12147d252caa086149ea36a695328e4ecbf4e449448428c4184baa65355908320450412f2652115a5344b0ad204c317b51c5653546c12f12d1b26a4ec378f623616b505211124ecbf1254fc494af00aa6a4945f96615912517e24a1564b84b8ca0ed6b14d24a1ec28a4949729a4c9695dc2e4b494906d535535051b15b51c292083194971668d8ad0851ecb085327a9793b2dd2d))))
(br 142
(br 100
(k 9 21 0x21cab819cab8a326421c7b1424c57909d8f65385589f10a47ca787b2649faa248414c8fa622c44ec1ec9929c1946f30c116448712bc10e30d8124254409f0824e94512e6187328c4ecaf17c2663d8c30a12ac1421cc42935655212fc1420a127d47262bc89729629c9996b0992ac5791e0c3296464c09322fcb31c60a15241422c45387d11e558509769c84799504288f13e17c8b0bb1f44b97e90853d2121c5349d8a71790872d4bb4c42fc22c9f28c10a4b52126217c4f8b12cc2244f411208957c5f2664b4854c49c8af8a34849f14e1ec29a4ec55a924e440856c9ba5a9084cd5f292a48812a628d7903ca5ac38909621569b9350968a689157c4dd3b214710d952c4d5694c457c09228c3f3224c4408248a22629d90a292268f65f84845897e2422fa9e24212226e4b52127c21448939112a79326183d8a310e2ec17e2d98671a3607d2244cc328a12bc2662925a912266558a711616a2f82d4ab2cc870c295e4fc47c18461d1f22447d4b21c1944fcab1bcc30c338c2dab494d2ee2da4b5531792ee5993f0ab16d5a4a698608916d4b56929a2d29fa7613528e0fa9b93b27e4389fa962a452c52c971664fcc194d30d49039897164346b4847a7e47ca68de25abbb0aa785785ac671396145acc31772beb289f9512ee9690e8c865c8c96a29c29d8509d11e62c9ba662d223ec28b312eb58224af2322324e986142718f66586585c93f097274c305f9863d8bb16910e32c890892421469f93e2a632c5daee1861a41a53b09cb0aa2949534df)
(br 149
(k 6 17 0x5e9b22e452c5e902284a892f49452c910ab55c6fa321191194bcb09871370fab595653c8d94d3043042e4ab02668fac24fd192dc2965451910e9794d2361425e9322329893b25a484a08b1)
(br 113
(k 8 23 0x4bc99133514a58672fe5bc57c978fa4fc3ca4a0a9a6e23c3f996a78b914f296a489ba624f4ab0a151c4f8b113124a5b84bc279564cc1c84bc9ab06205250af6642844c8ca2664bc7b0af057a5e4c4872342b25097a28a1569999617217a3042eccb21c4b8af51c1f49381c8508ca1963d93f16b25eb8a662d6af8b09256bc32c990a11725e96e0fa0fe438af161494a289891f28c9b93e8c84b8659562a69094727e49c9993b0cb5a4af87930c12f1022bcb90af2dc55a3226c4bc12f2bd192ac9d9825346196a065a5e2d53724a8d852cb70c1464bf)
(k 9 23 0x5ad1f27a5b92729e264a6806909b2053f464b723e929472764bc17e4e45154d1534c4b72762ac24ea881ec429028c8aca62928a7a5e14e4c9866c8bb06ca4a1914945a92d30cb09370d910251d312821be2e2514244bd2a66c8599311122f4b904fcab88120c9b91f16a2345e9691126193227255a329984c4ac98617e4c4b994f1325b8a5b225849c94146c5083187304fcab2844ca660c608f10e488e62ac4d8b30458adaa69785495612259a668c81228ca968f8a0854a3e25e12e12eb4a3e5e53725a9d864c9c9423349d8585412668f85251f266564166c9a322c29892254d192c22b24094f29225cc493b15313f4949992d2849c88c8488972cc991192a611e969494c42647d05aac61f45995347d4b0b88ab4643e953364b713b0a92d42a4334578890eeb49523644894508709d2642a4ab2d54b4941660ee2d2999525593b23e1122964c8a92d5370911523280f69296a204988912342929b95b12f24abe86ca622aca984489912516a548ab2729d8548d9624970558f623e1322a49fa7623ec48a5ac64b855966276ad85aaa634a98843a664e54125a0de0f607f2a4538a34fc2a4b316a4c84597a152408a082a644952ad9270511122544fc992ccab0991272341cc7b0772f42a481112488c78871412ad310c58f617a2a4892c227e1329b82dc8d13a584732cca285993f2ac13217d2f23e25e2ac9b92d2665ec2a4af58453d4505f51d5b0488a24fca99451122649702893a1951029b9220e65583191298a9629e0c611a5f44e9565153f3651930c8d9963049081be989861494c525182484b1))))
(br 88
(k 6 18 0x15323cb716631c9b88d34412d2bd3b24e9094506f9a28d89119a2e47580aca5a469a24bd2530c9891f14d0254c347ca394f17e27d1b2da23ca192d1be648bd)
(br 100
(k 9 20 0x9f1865345592110e15e9d84ecaf93e0a916a51452caf93a9885aa425f4c30c353c0e630c9dad653cbf46c2a64dd391664c84f91e0e3066a796d54c5f156a384f2665ac8708b18c284559311222d40752ac71a9e234458b51224b8de47c1352964ba9e4cc5a85185596a4384f1224785e41225a8731422ec8d156176348e321c23ea69331532429a92d1562454f4ec19425cab23253847c4888b09e17c870de2322ac8f12e38c7b0ab14e1944642241945a92d12a368449222cc5190e13b2ac5387b25d3f1c60a3194718ab00fd3508717ca5a7e112bb93a24e4cd6d0ab2da378555355341525346f17715d2d53c29e1ec448ca14e3785709b8a915c9704494b21c988a91161124b93a38d1f30c08722496853d2d2661ecab166b494726229e156619712ca57ca388d12d1560b48f90ec281532ac39896a9e0cac2891116449310891ed694ec2d253cc289baaa52c9698626e1124e8a7aa69d8484892624b44793330a18c3a8a92ad4d0c31354c5192bccb05f47b26e9d85710e10225ca6aa629a6184eab627cdf)
(br 97
(br 104
(k 6 16 0x2fa3ac5f46424a9a84c8a90992447714b14b46cb290a32a5b8af4649cab249cb30da2244d44d53724e4fcb797d2c2594a08eb1129681d68cab25952105ba924854d)
(br 113
(k 8 19 0x892bd4b2a22048c82f5252da4eca78b5264156659314cc9c8448994842985491947c0fa274658bd464b7865a3e1323394f17e5351b03f91f286a095349c50455c2fa8f8fa1fc2689a93a13aa483c97a8d93d19613a908f64385b07d2ac4d53d17a1442be3c8ca0f22f5430812643795328e32c2ac7591b0b653c9f93b24e1b48fa9607f0992751927a1bc5794d13e4184851b1662bc5594b1d61b4972141b47101d64fc7917225c49d4915e4e8be9322fa4d51f14315955c8d820d312a6264a192747d5d15710e5c4a393f2922829291f4f51929a5b8ad)
(k 9 21 0x970ab4bc9393752ca194535253c4dc9d8f69f82886e0ee318318a5a7e2f89fa661564cc9b9664c84fc3f827922514b50de20c398811563482e63494d0fa5a818c9393f52c52d332864c85702895639814c4d8d2aaa921561225a827455a5e16a2f8af52c890bd8351069b96313a10206f25d370248895a4a68b312e55a9626e25e5596a2820fe9693749c2d415ed798f25e53c4b53f2ad3313705709d204be94f25d432a45344cc144b793a5a808d4d14d29c4ba6e16a3e834ada6c80972344d8bd15a1ec31a6e2c88931220429a52c970408a325ca9a761ec1bc632a42a46927212e12e54ca093b2969f86306e4c8112a588309b4dd490de1942bc4912e20421c27eb792552c2969f92e10e3f85148724e6644ec974dc990a78891a40c24491b0de28897102aa8a691b09a2646f83493108b2047f2a4b547c2962dc7b086144538a30ac9024dc4487319a53c16e106578f610214e9b8b71464b8a2b891b02351b25c348b48f62d29981ed4b12e5153f012a5a1cc2690243852d4508f91a25c732866542484693a03f8ad1cc668399062964b8a22964dc635c42b51b2cc2b41cc2489d2cc4497a2c214f4bd2d2ca54c9a94526e47c27405f1ccb726e20420c7f16a9f85a91216a1dc7b09d29c27e1dd6b093a5a2745125d430b30cd4fc4481b93f13f1dc5a8a75ad3305e8c60e60dc9a94529e5984bc375a44ba364c84689d0cd18c4b8568b7092334a986f13f15e53d2d0cd4dc51046b262dc144968c60324385b92e22c814c42049b825d372645584c96a25e4dc668c625aa98166489315c4a78a985a87f264ad0691342e86313a13266a8611215e3d83d92d2ac2641a466956598559654c44dca98ab1bc5aa6625a2623f8df14e19a4b98b46c24425c552f4a905109d0a293a5f47f13111a144a3a9e5586f36519)))
(br 117
(k 0 0 0x0)
(br 79
(k 6 17 0x28211b26c92abe26c4591b0b725c5a8a107d264b9464e317a24a2d49891f26e2bc5e92d1729d89124e2fc494cd092a322bcab)
(br 94
(k 8 21 0x509191372324ec5593313746cb9038d3725a2fc5da762dc978d923210a5c91b4942de3d92204ba822a44ecb726c488bf2a6464978b947c4dd3514b0910e616e2cd3312f17226c579c61bc1f45c9568c95928a2e450965464a495f2aa54d2107324a2ac54a5a12525c908a09164d932285190fa38c6c8af0f22e4b70dea189085ca829e83e8569c69b857d1914325cb594d25a8f84dc54cb193347c27e39a5a2accb15e37c5da761562a69ba6a27638c928144991b22443c8811421224ba322ad1b17e93846545051d21494a693926e938bf23e12721d1b29e4ed2b)
(br 92
(k 6 12 0xb712f25cb5841a7a264a489d12747c4f4305411325084281fc9d10246ca112511f46c97574b707d146282574b70ab8fa928ab85a15955c989274f4269568c93b)
(br 91
(k 9 23 0xb54bc6c91f0969961325a92b18225a6882748f88f959504cb2562cc910b30504cb14f50c908b5236929224f45051f25638c9749c5582b4c69550478971445c53f1334c4274a98f6938aab7224eca854d3360c2660a28da4e514cb85051b262aa89957c236468c688213c4a9251d4284968c6658a309716a15654ce31820f25988b0e32ec38d1b1254ac13349c26299aa62aa9f899a8a47c29c5048312725a599330c68d9964ac51922438a78b54d519059a8e5ac6087512523210e345275041d42d060a824c84c8e30ea5a83696a574d686f12e5649d27a51c2e87518c2646c8e35344ac5a86591b23e4ad314d42d48c847c8da4e71abe11f06921c7196a1423185753146555090a624fc4652509751c8d92b2ac4cc464a1a4e36495868a8247c9aa5a24e0a15051f1a22ac958df4ec9b119047d19182438d90ea4d468868a5a12d32c91156938978b515647c6c8c14ec7d04bc8f8d254c9999628c608d92564847184945a98d05b51f262508da534cb25630468a8209d32c518bb26a19609132ca08d949c32d315c432d4514524e4bc204cb0939c653d7d1331c650c4d94f0b55f07d2ba2b59506090e57c5d0204e313332c870e31b2288d210e5042051f0cb4bcac92b29e3187546449c1c64951f11953c20cb5266658d9256468938999960a138d2f09d4ac2624ac52ca0a5e718c12046c93b2ac4646894d04ba3228c911b24d49591f4b4af17e26231c5984d4be899465410ae122b289aa5e132165250991c41b419c9296634834902232688a09822accd)
(k 8 21 0x1451b4a695909a5f4ae89d27a4ac1f44ea32579561192ac7b1020a124255cae89d27a4cd3725605132c3e95d27a2744592b10a9293153c14f4bc5140e4a09969b92b14d484af0f61bc8d00ee54c53c929194dca58a9a66579564ac8f91b28e7190e12f07d24a47825e3ea326089915a5349c9352ac0af159494a2a322b4a194d23e46ce317e4687192f25a37c658bf15ea3a4e09b0998a0a4a6584dcaa941494a493127e4d93d25649cab16a2fce34ec488cd)))))))))))))))
(br 112
(br 117
(k 9 25 0x4949191b2548c8c30619aa5e84a8928a721c9d8972325981022cc92a3253a421194d49093f2562f52f025d2914e12925c53a4a14e909561669d92325e8f88ca5a38c29cbb135094a36214aa88da5a978c128a4949f820415aad92255c9c838d254ac28c954bc47c1dc5392d4acc112f15a8da322429b95e11f25226a429560338cd28c9e92d29a25c5888715922c40a5e1024acad1668c821495a4a4b54712112f28c2acad12547ca3a7605793d244518a717a908b330c2ac2547b28e608968979212b45987b071858a8e2bc5990e9a856a4a2a6af89682c654c671624a8590f69a82729a8672c6b3929282908569665580978d2a4a5a26a9493f2f42c694a7a12240925081484599868d97e24e05b15ea4a4a5b4c09712ba274b49592464a9291252ae2fca793b2664a4938af24653497a721d45da6a09113a334a6a5e49c524509762b519057c5342fd255252726e8d848a32598a491915a11b4d44f51919a4a859aba1254bc9d9412464a55315e4592d00874bc5fa9250cb096d4b4578c92c68d8244bb9a3136584c68af46c5696326a9e8bb2aa4dc1bcd528a5e89a92517e604a68c38b2a369792712f12f5249aa3215f24c42ae62922b6a283ba4a0ad4946689d49c9a8af96b4f44949313553c9ba762724645695e056a3219b22c5dab60ad8ee8c9554cc94a5e9684d53724e5ea425b85f8751722845783353517e5052527648c9094d0b795e2c45f8a74ac49446c4997312d504335252765349b8afa86a38e32322769083a8934cc46d4f08b48cb70cd20c26e8d94f2e22dc7b095a8215e294588ab16e9d84ed2b2d2524a1a6e4cc5245ca5a2824dc9ea364644dc95858a8e4fd23304cf)
(br 108
(k 8 18 0xb30ce25e568e323e26a6d897a423551f1461325d89a9864ec4bd2925612a11a15aaa93d4bca59961aa4f49a86b1468d93e13e9381d4c315a12a47ca58a31964f8db4640a895a938b3272908db0ad27225e908909864651f09f304294cb29c29e4e44e4a6abe5dc535531869094727a1721724993f0529729c8a38e630d1901f83d8fea98a30de2e41725198691830c4fc7b0e29181fd4f15b0ae09530d8f2ee9f89eade5185f47b1462949f02782d92213a5c8710da4fa8e8d84646f06f24c50c4896d119534a39272c24f89ca7e13e9b8a788cabe51ca696d26e95853a7a13d13d4dc8c8b913a9f89b8de91826d3f09e93704f4e5472a25dc9093e2ed1b30404f27d1b15f48c3d9966b8e7)
(br 102
(br 104
(k 3 3 0xab1462b52d)
(br 109
(k 7 16 0x13630c658cf28a2044e84b83894632cab02929428e072a088ca5e4b8810d25689c9190f243825c3ca5a5e42929694d2ae9d93728e5055323e2829595d4e45351904b8b225e3c896892061195190d2a28b482ad4d464408691444652516933cb7)
(br 113
(k 0 0 0x0)
(br 103
(k 9 16 0x7923207946c9914149423ab483f93246424d4928e608a18674bc54c24ca49824bd3b0b7099504691692840040f2144418675045faf22845045b943256b4828a421648502956f5249d8bc860a925a4c0aca4dc4bc5a4454cc4bd5d032a5e9084cc99020c439455849bb122dea495b4bd2d05ba92928a496925a1e44bd4551c5e49684bc96ac2b4a6a4082b45b90e0f2338a19574ec2b4970a5524255193043045d0851430de18c792dc3049324a0c25688c8930861fc168572649b11d1420fe5b8a60a514e3c85b15a2fc2986715e1c4428e60a51fc578954bd8d1e4c19630a519c134932641e4850a70672dc42a860ce09a5889d07929c1a4af12f0de5283c947474c107f12e58ca187110a1822d8c610e032528992b44b45952126a2842dc1cd6b14a1a541494831494fc1e8c8a5a9f9652b6a489da6625a528a1264332968cca925e44ad6915eb088e838a8290842842a92484390cc9795945789a8af3325a41854717916e0514bd69595411e4584508b09320f29d91d1494845903b0ad95a51d2f2362a631a9996e2b64b49791b2662bcc1464ab1dc1dc2fc58a7e2ca9a97d0c60a11826e52f125302a0860a76a4832a5612a12a608f21490d2294509411411e52f07915a9aad20920ca504a48a08ea44a4232a4ec276b0855d7d30541133276685450ad2ea19d354646d)
(k 9 18 0x1455051f0930e60a096e149504bf46c2fd2f2760bf28c7309f986294995942fc5283696e4744b95616e4e49f93a18614d46c5f89d2dc30d3b1323051f02c91a65855851456d532fc292609552b65dcab2be8e80e45e4991822a626eb2a9212654ca19128e9760ab1cca182f8870e620c2cac296d24a524b995e292a18a18adad29697628665a5e07f2ac448ad95e1bc54c54d5b29e20ca19370ee4acb74ec08d2fc9b8892a69da3e29209919646cc29395944e418d3b12d4bd4d25c0c495ea6aca25c08e9793b2dc890ab865a8ab291b11b5e49ba7e6190290813cab95a49425e9f8a7842aaa4b8a51654b429a8fad24c8c285591b47d39053a4247c4b855a4a46ca68b7179236448449329098613210a2824484e96e61861a728c8558731465292a15610a4985296e09d07925c25c8909d2dd1930d4711b156998968b491912f2843f84b95e1449514e65828e28c236a396e5f937254578bb2ca165254a399617e17e5b8bb1212d26192547c6d0b523e07a2aa909250cb0a697e4fcab13a8c91d23e4a823a44aca5d8ee11b2fc30d4d4ad35)))))
(br 96
(br 144
(br 107
(k 8 19 0x48c9793b27e236a599909795d204bb24e14e46c7331629e28640ade05b91248c4aa864e9252aa13e2644e95d07393e4487908913a40a6e12625eab93f29eb79992e43692716e0971bc9f8bb1263b87302dd2f22d1b0b6a369189791b176a985649fa9e9b89d93707723aab92f23632c8113b13b49ca988da6e4bc46ccb27d5b09308b28c4186315e4bd3b12d13a5b97213aa98ac8ca09322c7311d2769b8398b126e3683795324e3b8738318832dd1b1531ce56409b29646c93906c7b0626e39c9392626e5b96309f8329d9022be53c5353f0b72b224a9ca761724dd270b92a628d2f0811ce56439d3f46c9f5940af1263caba2a20e244844ab64b84b8969125c83988313724d6f13f464cf)
(br 103
(k 8 18 0x171041a864941e5573265744953358c25257a562ba282294b593e48d1b11b09b25c46c998ee5241e4af2528e84b9292762bc2ae204890dc2256b0b2294ad055d1d4cca493b08ea8613e16e9596315a8d8959574ec22c2542695e20d2311d35a2ae9da661620b2a3a5b91613e3f86718c5bc99a5216eb590a246116ab90a24c12322d5750c1e4af0831dca4899a524dd1d13319c50c9993e03d95722c48c7713e5251d14a5ad1b15b26e55cad25d4f1191332468e8475335c422c3982fc7310a9991d2d618c9f11d11d4cc56a361694742bd2355c48c419434ad2f16f02c8a726e42a560931ac224710ca18ca18b125c25c5f8651cc2664b85e10a12607b24c9727c3987a0a54cc4cd2b12b50c6855319c14c294970a51cc27c4b8c648d6309d0b10da2057f0972240975dc91afe2792b0292d212563073164224852b53f)
(k 9 21 0x2b4538a996e1571572acaf1572dc2dd6f09b29d2d4bc49d3d13313d23e4bc50d2d5bccc84b5652d256c1cc5da6697892aae50d592ee53c9eaa65f8a98aba5a53c9e89ea4e9d84589f09c83d95e9d8558ad8cea724ad3b2ba4f52706d2dcbf05da9aa985fa9ea284ec5d82bd2f2aea9a5a5041752729d9332fd2524e5342c65fcbba8a55cb5a3e4f53f02544e440ab65f89e94e28a5b89e9562e52714d55c99815e5fa7a5353f48c2dc2eec6a5e04991a9f9272fc49d3d0aa9068f9c61575945942a699a5e50d5d17f25e718998e36346751f12f4b4e7092ab21414f49695f24a5b88112d0f20ee4182bd772ae4acab0b747c2ad1d077294558418ee1cc258572bc2dd1f22d2f08b12308ea5e4196e15c5192e28a4744188b18c2dc1988d24c504b30851290a98a64b9252822dd1f0661ac5193e0ab2828fa7e15b4bc0852ac5789c8f6978931dc28a50497854cb592b126b39414b47724a8f84f89c89f1469784e49324a9f91d25c12a959250b1a529e83ba3a5b89e8952fe4e44745bc55aae23a4b8aba8a9784296e9197e2ee0ca4b4af0da1dcac94110a15648c51a5e2cc8fa6e01e58547458d572dc3d8bf24a4fc5b51f2467184bd3909d25a55852822ca59652be9c95324c4492d12e5789192206d2bc4c92f2fc102918b72ae57c8f8bf156b18a48e319f4f4a896b26e5948f95f2ec4f859d512d6594af95d1512be2644b9572de2fd4b15f4e44acaba921515252f1692929e89689d2d22445a89e93e2ac5da6e8e9ce8d8c891f0328ad13a0f492a3e4f89e92515a578d28af24a4752f0516e41532745693e15e5588e88ea8a9785d9ce27e91aaa04b8ca17c3688231a12e12a9e8ab47c4dd2505d19caf0894743b91a06f39c9f91f10227d690aca9615a234970731dc224bb08d2e4564a74b4cb)))
(br 103
(k 7 13 0x3064f414ab692d27cae96218327d3d51c3c8a092a0cf93ea092304b93e5fafe08b1cc4cc2fa8e55c9b8b724638d2f0b593e29414aa08ad4f44a87909f2fc91ac61835045795325a55c594a795751c97a562c252427c55ad22d25f89781ead23c897949254a889785ba66c093712f137524b11372ae4bca38a48630f2264971231415a4605492a227a7a8e81dc730c648c2252d0732e42e51907332cd7)
(k 9 22 0x11d48cab97e2eca3850c2bd3712f16d2d49ba928e95728212617e49d491494dc292afaca12f5b54d4e424ca292951c8c96e47c6a82b4b513252c29a5fad22744b8790a595e17e4589713a4cd1d14b2ec52d4504997eac8a6a3214d2645689d4bc589ce0a38a396252c931475ac8f9632fc578bb2be2ba0da0da3b87d20c8e94b17e12726e9c89e2ecb70b718d2508c9ae14d464e70e732c35d410bf196948499294949f02c8a79265b8af23227c9f92d2a616e8f8a28930af28e55c5587b16e0935252707e4bc4944953f15e28e4e52f0b0a7ea28ee15e2ec94a5a2a65243d8b72522da320b494529e5b839a8ea480e62ba5e2aca0aae16c55caf12614d28ea497d126156156a392f1492ae1e4b714959d5f15e03f893176d697f1c6a49472de4f5232d693a3a27a1c4ad89794528251cb6827c294b5491474fc928ab47cbf04b89547c3b8931566596625e149474b69372dc8f854425e5b85992628c9f28612a498b751cbe8b55251d0be96969452565097a92ae8791c45b4d511d11d5243892f2daa09390a3a3a1dc5ba5228e28e54c8e92a0b7475492daa297e02ed1d524b697e5dca9a5a0b70166a3a928e97e939291294fc9ba4a28e0acb46a386b0fe28ea993e16e578bb05796e3d88105791651d5705195e979ae0939265945797e57c9b8630fe08557c24aa6892a4e2948e95e2fca38b3a9e0af4752f2dc8f9c62721e44fd470af4bc22c978794745253d1474b46b82ec8e8d62148f95123228e20c499624e49f39d2b)))
(br 107
(k 5 13 0x14716e0b72bc458bf1ceab96525a54c6189914626ea883f09a2da65a5e2ca204ad8a34fd21)
(br 115
(k 8 19 0x13221c1e4590af0c64fc9c87913a358438da1324aca1a4216e2788f93f0f22249fa3e26a8c8a52462dc4ad57196252a4a422ae51d8305f1215b48e93513f2bcc89492c232cada9610a4641c4b716d14a2252b09917cadace458438558cb08b2dd212be3b829457a420fe9f95d26a56c65a7a09924256ca68ab1264fc8b0da294489350ee214bf02dc972a657c5248926e4fc8e85b9329084287312e4742146306738c9e96b21c5284e9960931b44b4392421c64c8a52fc9f09d08f8af2243e891232908870f24fcbd)
(br 95
(k 8 18 0x13e25608927c2b6b596693828c649124284b09f15c12727d352562d60d2979665a8428f208b22451cb324d1d23e29e9f847c3b96609295a599260912cc95a5e15a3384990a14212e56c928a6892a929f8892142453d15325e26a599252529693e12d24e2d49f2ae4ac28a4f92f4fca346408749d1d093464508489192b45188548c49c9f92f0a292d0be2651927c3c95615e0912bc8ca5e5244f89913f0ab2344d8990be2669790e4743b88d0ae27eab9022242049a93e428c2843935136b69572320ce4649f4b416527aa995f55c919260850852bc21c5297f1462ae55a5a9793d0b30ae474ad94527e9189353c25a25e3882b55356c872464942b6918b692324d5765c54cb5802b926494b305710d534fc65d2321c2a643ace25e4f92e0ab08c89a4395a15624d570870fc2485304295615a2942cc9321c710b32640e326487096338b6819c991c61cc8714a24c3b93e12f21c9747d21)
(br 91
(br 143
(k 8 17 0x2ae4ac22d2f16d2d4949591222f49ea6a5149684b425a4190e25aa497a2929e8ada5e2d49c8a492d4ac208cb464948c91562524499b31e57c4b8648ba82ad3d5dc969122b620c9c92e57d411334bc8b16d0451692eea98325535344f44bc332248b08b2b68ca6a2324f42752d28a54c1c697a8a464ad95f25a2a624444a6a0be97866232224718791154d0e30c654c970ad13620c4481753524c9587730c81058d2d5248c81e56d4d414d08a449565153d2f418c29a2c8658bd08322c3314d4f5531652a646416d20c8b4d44503c9061064589d26ea094a9081c63c95b1924b422c192bb95f2d62ad8d2726dd41484504a99352f4a392949409e89c93aa08a2a52325212564645a92f1049f)
(k 9 28 0x2ce1770d6494a4a6e024d212d68e92b4dd8f1212b6d79530ad9272255f017d1d27249c3186b25ca314a4f92303369bb3e6bc4dd5f2324f9232a613e4dd671b417c4f9211dc27c9591d16b4dc3244ba4254c918fe2ce4ad5705042b62bc9c949484af94d475372a64fade13559c23a2ee57c890da11d224b1a6a26a528579772de91a42495372a62ce4dc94a564082b609991290aee294ac94d4dc949190af4f4092c8a9211d4dd5f27c3b92302ee44a429b9232324a4812a6a7848caf12346411d13ca8b1e59c4749f2562ee2ee27a4d4975a4afa4215e52827a4615b485254dc20c4892d0fcbd044a6e24e12e3593e14324e68cb387710213ecf8ab4d48c9530fe5bca78bea384b92313e4582d25dc31a2ca66544b4ada32c3c8cd912a7a5a5e46344b4448da1f44ea9212e9ba420bba9eac969292b28ac8a5aca8c82ee10aa88e3484a0b36594b09372b64655d06dcb3a92969792c25b49b919534292ad91933638c24296aa25944b55d2f494896a8e3241a12525cca6ace564459652a632c9ba8a9c8a885193e514306a489f2da5a88b122028cb55349f2ba8c88c97a11956c56d492469681b750459d69232ad95e4b4ab8bd1793025159119666d210bca429ba6a2da17aa28d29852925052100b4649ba561732d4428972a622c4882449f0654b445881224919570578e26144194903395e524524b559c1291943b8760af5a4253220ee3c8428fa2d55b15b4dc0ee44857a5226422c2f89f2152d08332d21091a9208627891077156324418650ce192194610751e442841a42448558832bc224908a31222849f0a48630ec54ccb0f24dc972f40c3194224a6942a49770f25b45aa568e84d4a48a493a4a48c92d2f44d55d16a4e45152b4f52f))
(k 9 21 0x17c4b82d44684d4644649d0fa2249921c21c2fa5209721c4f0e24940823688909e4fc0fcb314a0558da46492a7e03d0b3135350fa2349907190a5dc8108912c214c914a438369250815141cc871dc05a96817d772149284f0618823884d4851c630c8704090adb92e13d4d497a6e90829e4ba5e11a0be4b90e484cb02423296625c195371061a43890e06e4ac6b0c20834b4328598711162462049114a26d211423680da4643390e408690ca1dc2585712e4e824297841a32438438e225c30d3704d49e90e235210662e9250968f8474870914bc4ea4e04b8651224dc4ea428f91d2464984b89a8adaa64b4b597721c25c4f8c309aaa655da712d25213e22d415dc4d48c941112afa4210e0764b89f25cc31dc5e89f29a0e60ee618ab0e327d8514f14f48cac9355e44d443b2e07f53c6188755c5b44b8e308927261a3e2da9584752325aa4a420bd2564e5812b248c55c2244ba5a10ecba428ca5e1672a626a6157729226a97a4248c54c979394653f0bd03b9864d5452724b49f80f26197a48d191560bd30c45a5627d27127090acead85044f8ab47c61aee0b954c5fc48ad64e4939434fc91a4a090a5e6185ea4610e939254dc8504d5774bc4853732caf)))))))))
(br 117
(br 106
(br 148
(br 107
(k 4 5 0xada424ac9293f055a9e4b495)
(br 100
(k 4 9 0x126578d31762ac9788f1ce1665b8d1)
(br 93
(k 8 16 0x9e93f04f55d29e3e89ea7e4b49992a23e4f53504bd3f2a4a3851d372e625d2b16e14724d351669285749f8fa5d4a084394e5e8618a717a37cae92b5642ba1661dd5925e9689da7e6885e98e0a51c459861861ac65eab6aa9912bc9f8b31240e8c709b364548249a25e92a579370da1dc4b86194e364254910ab3444d82e96327e548ea096564039564bd1a22a44a8ea28a9a8bc84ab0aa38a50b996925e5794326e19ca793f29a24b7e0a72f4266489a20e22c8c71b21e46f8c30710932546c8910ee5e4638bf9a23e8998af0f230c11c932c6548be0af2543b821ca72f4618c72dd21)
(br 149
(k 7 16 0x6f0592cc9e8b10974bdbd1743d84b98605d2cc8f1ce1666f89e88b069a5e928c7aa637c9d8e72bc4bc9298e29c152738c324a4bc47cd31be25e638e611e47c4d8e71be4bc574d318e448cd86985b4d308b66ca1a8e4385446f2be31c6f87360c0de9294d27a3187b11f13d4953b029d5926e295212625b48d92f24a2369e8aca6a618bc8df39d7b)
(k 9 24 0x988ba242388398be17a34d5b14e4dc928978d32542f4b59952f24bc2bcb327e14a27aca9794840c45094e2d68f89fa4ac884cca98b12ac978c315311611661855966116978578f6908599cea7824c4a90e39c6f8c322412f54c4391b11b2c49e88d8a75ecc7850ae247cbd15316e2ac928d30da2a49525a13d23e5e8b718222454aba30629e558930a929c29ce705e916116588a10f20d617a4b8de5b88faba2ba4f54114d050ab25ea6614f25ea29370826183788b12e12e498c307a3647d4844bc2f5212b268808b4f4a94fcae94d11b2b24f430d7b29e4bc34c4f55d47cbd08514f1861262a41eca1214af0972dc214ab0534a9214a709314f0c3126a28973024285391a1f46c86f9425e89505d01ed4f2ba504af1be2981c54f2f65384398612a2ac790e63642f42ac3d95250aee14f2ac53a3e1561ce4583d8a72bc22cb72c52113d495471d42542bd211a225e23c56cab925049aa68d890a5e47caf1621164d88e26a738928c31364b86894e0d129c730a704e8bd0b25748b09d254050ad91b08b56499a42239252dc698618951a21625e83797317c8f91624c35a6e5b4af11e26c9289511c2145889b25c294730731a2538578c337c5e4d30c315308b1264cc4707730d2114e242399252dd7109a9860be578a712a3459b0950388e726e908951be0af4849a8951625b9164945384f4af1860da9095204b861a6e579734848f8e70932dc6f97a0e669a8e12a4b43e8df1863448904b46f496a420295d2da242a6845a7a15e8f82946180a8d9251beb28d358c03589b58cb891f26e51d2127e3783c8f604714c4cc2f4458a63d84848b0ee3182f44593f26a99936494b70b70a65385b92d26629ce70e71cc6f8d302f55b2aa908a3a5e4fc0bd2bc45a424fc2bc8f4dc538909a2494c353c1266452f30a2c49296d31c91)))))
(br 115
(k 7 19 0x4dc26ea38bb2663c86f88b2665482cd4f116c882ecbd89d162a388712253a42256968690568a92ec2665494e3442a45386715a59a3e4acc885f2864cca893129a5493b2821e40a751d21276bf8a0a5e4b4adaf21664484d4485530e658c4b9791364ec8b1ae2dc2ad331be0a91cca71a28d8c9)
(br 151
(k 9 26 0x22c71125112a084595a254870a960c6488f88f26210e2c69b8c9274274930fe29421ca902f97a282479565d81432a6255592ac688f24f495935262494b485e952364970126909022acbb15222c13cd1464bd8d90d911c1dd654843588f165504a6854a6a4f49895105e9914849a94127a0f2969a31c44c5270d92d22b4284a90a91764b8ab26a92825c25ca91564fd2525abf89ba3209b97a5a4504a91b29097f26223c5646c8894b48c8be25a0bc92260c958f21425e84b9472563785088f17ad496948454854a32ad98612e1522f4ab0a64d824a4086197a50d2129628aa797d090b4aa095129a3449e830c9b8ab29624ca9a4a5045e93512547c5a4c094d024456b026a4c328615a49a8e28e2f45695b3722e91f484a912502557b4ad690f22f48f8d20a68b2aaaad8952fe18653cae93554c535634849eab20b182ecc315624ccb9475e430d8348479079344a191f4b4648d909aa6e8c95e145594306275210711af4944889e6c8a8856a429f94127a04dd791e44dc92ae2514d48ab29a505214b44952709d1a43656912a224989350a093326e5bc4b42447529a2ad5b1955946ca424f498ab21af22c2ed83121255190505211794cc286bc93753ca98f24d49e869137364b49312f46496e28e054b1e57a5628a5e9a6102564bf8509122a42dcb48ad2b215e549222321e8205192b65643489312c564558931641262b4a78733064cc55ae2134928ce1563883e8558a6344a89432ec4ec9b9254acc70c72f24acd7)
(k 9 27 0xb58ad2322355917a5b4ae937035d1b24e3646495d4848c8c354c5554b0bfab22948c91b2da5e4b283ca6ea68116a68bd4849b92750c0ab344bca7ea389f94b0649a25585da322caaa8c31194dc142a582ecd12acbb82ed3f156364aaabe27e2e65da3e30c8d8688ab49c5c537564090a7e688b32c652c3451b13f4dd59119294648d9534a7868868b2690ae65b49f9831a630d7f121234a7ab2224c48bd1b2a3a5a2ca32423d1915325a4655905ea4246437ad625a6186f94f08e594618aca5aa686f8a726e5b5474cca8854c871862bc54c49c870a925a4653f29e0ad12c5582b473564499472ca9094e0a91226f8ab0a7a3e5d85557d4649505d92a448a5a6e156b68d71929888f8ac93146409547c59a62aa9272a20b8ab259c6f889344a595d13f49c638bd1b2968b14eca293d24a0af24c9da562d22f4a793125a4848f825d891a6448968c31362c45e84386195e3492504395e25c5e89b14e53ca90908bd5544a89b1e44485e9a6126639220c357c26254d1b17329a5c5252bc9d8494c323c8fa5624a5591912107d24c57846a5a22414e968af12612aad8c9a6e0fec1a320932d64ccab1595dc5493d17a8f89f91f0872a5252562d223e27a5793f12e2e62cc9590e928958f20874949598f2242669f91f03f53c254d146429616699a32aca760c715255abe04fd2521c9095224268868a5a0f2124bd25661829c9993f17a5a4b291f3329092b16711a6649093d49496a8e5da6a00950711e52156cb293d5644b51b1594c49294718e9a9221472544d5211662f5692f23648c8495352be53c9d818429ad60baac95f28e24a9d94f254204a71862f4639762b23a84595a324b7027a8da8e9a823d3515e95892a3e12d02c9372caaaa6aaca422a663821c2f4930e61865d89295623e95a6a13525651c61ae61568f8ad224a927632541))))
(br 115
(k 8 24 0x16aa69332a65acb092909484a49b8b92c52b17e8c9471532f4529be23224c52a564ccc72721be948b90df54c30d3f12b12b31ca9292978b584b54d51c2c4529be29297863afa2a637d2927e11937d1f2ca9385b8df15d4bd4113308ca5647cdf2864e45ba42047c8b4acb1242919350b735c35c08958c419532566b86ba7e234589160d74845593518629c771524645ea360b19410a5484439064f4df11e1be9c92726a4ec6b92b33c46c5b8ad3344d49488f88f2ac27a9c94711a29453ab22c62f4bf1391350a524e5f91f2ac49820ca529c0bf58c8310e52c9c95e23e4d4b316328e564a0a626085e8458b513a214bf2b20ea498a519aaa8479226884593912954c5691f266026cad14f4bc8b2bc99a562a62a64d87d2665e85a952344c9)
(br 103
(br 107
(k 8 19 0xa68b511656c93ab24b4b594f26a1c43d93111e51c9f8458b749c5a8772425253913f29e51cb18b2a464dc9692b15e54c23c7b12b29e134458af28d250a984d82716122c4493f24d2715e1532d649b0625ab996304e5250daab8aeae62c22e4ab8a0af249454c6d14151d2d4ac55c53d5328e4fc77053853a5abc8692ba5a49283b9722d5233042e45881ed2d0a508911a2948b0ba51844aae3483488925423c9687e2041ec25cab1dc27a518609254b41a4b548c2d4a48b61460f63b83d89294696834b26146c184d4b514a304ab8b113628c046458d20690ee9699d31e26a505571845a4a492d4942056558c5949b92d48c524182a0a5a2d8c607708b18c7b16e1169b853cc7a6e5184fc8b1364acab8952c64dd730a716a91826c4b92318c812bc31e5dd730a354c16e2ac8b09529c92a5a08f1dd830b516c28c26c771254b5231cd1b)
(br 145
(k 9 28 0x2e44a82dc21454c2c45c8b722ca68f259c928a663ca487714aa785885b91b1be4948565c328a793f1be9e94e5cc16228c10a3ca362f41dd571be4945294e2258d1d54708126c28c26c752c614a305250bd37c3ba3e053a8e37c318ea1dc4b0b703a8df24a2fa3e26c15928209a2ea3c94610a5241e53d2ae1dcb71971c42dd3f51c28ca7ac64946f8ea4d4a716447859c8f02c2a08528796b54351cb582948958c478d128c17a518e20d692551ca35344f466855c7929a51c2c84596329a348ab947224504cd23258828c692f2254588589124648d0572325342bcb1172172469434d407914c4794e21c51853cb128628c439730eea38b999a4645c94a6089b8a314117a146294691862254712a4f4df20c234528928a39252949b95712d09327692a6a518494a32424f54d0a920419a53421ca326e4f5412ae27a2245c91a0b2a998223210615e55ca712a2ae9a841a6e608b92b213b14e6088511e5645ca9a588a29692f52b)
(br 156
(k 8 22 0x494b393155cb993f15e1be5e92116229a9988d2322fa9685194a0ea9b824cd0b3a63c4692d1620d15cc22cbd2a64b55946c17e8d93351c0a327eb6a8e1dcb398f11b0832d4689471beac88d14a8f88d8b724a51c9b93325a484588cd2cea08a09772b660ca98bd24a9584fd250939020d2a3a3624ab888d927564be871a9a23623cb10af0ba28c47d67162534be9822b29588d0972f4528b74ec23c254438cd2b6bb83448f49c49ca329e256ab9492ce236a382548d92b28253d5919a514b690a17e2d64a84aace08549c8c91f514468a519a6085294e2e4067254b1ada21d251272dd35)
(k 9 27 0x18131e57c2ca9a24c1e8a1ab229ab18b72d61274ad53125266a39651274954924a8d93328aa38ad9260510d2d6ad60696b499ac629a95824ea396b38c588a716e58cd6aa625631ea38a3a3e4b5a114d65447ca6b125196b27e4ccbb88f12b30463cb712b46c1491a54724abf9630792325245ca9a0a31827189596229d53057a4a2dca9b1abe8958a28a392b1269387714e47c28d2525a6088f1be2dcb5ae257c16e938c117e1468f85b8a228a588a711eb2853ca19512622c44ad4d1476344ad7f2c68d8b71beac810aa38b7182494e30be25635895899a8eb185883f8b746c4297e162478a72e2408ce14711f2562e453937564234712a68d971092a565182154712b28d4314d23c6f8b71d447c2ce57a5628e3a8cd2422c541085092a8e2569f96b2925945893d09349ca193326e4c48c92d16347cc12b237c8305251b51c1dc9f8f60ea9294110623c9583b893a8e2329597d12b126a09822dd3b045a8e15217e9589590a28ebf895ac61645193b46c49cb710637cbd14a051a5628e8d85f88116a51c518ab16224c538213044b16e2344ac46d4712b50c17e5a8a2a8e608b912717e5b89d91e29c47ca397332249cb119c2369594324a51c5b8b224a0a351ca492d23e609062945e8a38b4a4a2dc7508f9824fca687525a46c9288da8e4dc47ac65c535))))
(br 100
(k 8 23 0x4687d11616e92a8a4f4b385b8534bf15311655a4a29e9e85babe9385345e9462ecaf86351c25e2fd252424e4364ad0bf25e9ea7e28a0de2d4b74dc24a979450a64982825ba7a16e9289321c4f44989790a47822d471394bd1f1251b24f44991f25c484d104952f26e534bf4a44a4af1a628615aab89325e53cb389392f2ae5f89729a4948d88f1a621c5ba5a05e96ea28d10d14b4a692748c12d28d270d10d14e45d8504bd4ad232ce25615e68a7e24e4e5490939a221ca6a7a24e48c9b8872a430e47caf153204bb8bb494544b70458ac96e16c5948530604bb0e9e8b72bc5956f176345231232f429e2f49b843a7a5345da465c499a8224ead881484df09d25e50c9c96d12f4f43692d0fa46c569790931254bc255234ac24c6c92d15eb585796a37cd7)
(br 107
(k 9 26 0x272478e31391412b4a69291c6408c714630446c4392f2524e4a093f08f13b14f2a2585231362fc9513751c4394125e92824e9b8df24c5888128624a8d81be494a349c177494938b151c6f9291ed3b0952369785392929e91a4209748ca088b26e24a569c631ca516118e2b471a7a1290b54bc9392a0a14bd1b29a04795e3e8a748424c5395a1a6638a30bf12f53c0ca4bd5d22c08b4bd3b06353c9191e16f27e07192e478f62fd3b09c926a982bc479262b822c9327e4852f0e31b22445f8de0f24380faa394691830830a46093254a30a61bc908811c52514904bc9322ca32a651c9384853b25a51c978814954114e123116a3838c932469295b18e56851c4b48b1ed1b08725e2b64591b246116116948b951c252579026094a959311230a7a4e48d211c646c07138c3c92a59c3b96113615d2548123cc692d149544bc96528e919270478ee2bc5fa3608f46c8b1422b425a25a372a4a8e2869d8b68a3172b2a36254172b2a4e23c23c5687b2924b457a5e90a4a047a4a2741a51b1c64e49515a9e8c72ac50c3784d8b78f6bb92724251c242242318731721ec2756b4fc2052729e24e18c3b88b4eca3aca28ea082bd471472040e4b946c4681dd3519b49c468c19264fc950595274852f07b12a0f629cbb82b93625446a7e4bca3a4613909312a5ad3f0951843794f48c15c4a939494494255234a49692f0a746c48c46d355240ae6c93d15e5243d92d24e11a50d1b25e459410a708b1a54e415c5c8ad29e928931beb2929050d1b15d4713b5045052705b14224c948f62365889c8df57c22c49a5e2724bd2348537094a460a6aca5385ca4a37d2112122c469414c407115a23466c9d48c234b94949094138cb7)
(k 9 28 0x1351314f48c92b07d02b41232b5495dcb19314b40ca56896aaa9c8afa360a31e448a7a5e9a251492a3e052a5a9c89315a27a9791925621c4693524a698d92bc1194bc5dc4a4529572828d89a9822ec4e89ca5a23e9691e8c8ee20c2363b93611e4385da8638c98896b0e978bb838d1955c3051f4fc28c98a8e6888f847d4728cbd2bc5687f12e494ab0ab49c1350479373444dc9ca5a8c9670b8a6e51d5b137262a78d92bd2f16649c959251c66184bc93a4a5144dc048a5e274d14648f28e11e9392513529a958711371423d814a8c92251ca315a6191f03d8c1146182b3a322c628c21cc147c22ce30a330c4d51b2ae2361a29ca4e182a38ad24a5589a89aa765aca994725e5346199a1272ce55c619564d4428ad364294d3050c0ba3e8a54e4670a38fa1a53501f53919c3b8528820f24e535244a309a9464287516726e51ca692d07b16328d1b0a34e5311c62b49597a5f84fc5e84c4bd11b18250c2b5214f4292568c10bd4e4948914b450ca347ca6846c5e8c14c42f4b349c1ec4e4c115a8c815a8f8692ac8c8a32340ad4f51f11b5345e855a6a464579261394c53713513f15e23c9ca621462f4bf30c23e558568c14b4a6937186529a23646992b24a53808b48c25e48d5107d2bc21c8b294a69c6568d331c0aa8ea122a485389ca9a28e5f54928298897a4614e4848f92353c24698ad223ea19a22ccbd14a4f49b92b24a4642a52937c05790627a24622c831552d499a3e1869594546447c9728e4e45692738c538bd18e37cb101b25343a9411169e95907728c58a6e50ca7a4611927a514a692924e58caa8ad38d2f17e2924a8b302acc1a4a0532b5272326c8910ea2945893b28257ca793f2529094712731c6f91b17a334b7))))))
(br 115
(br 100
(k 0 0 0x0)
(br 111
(k 9 22 0x25627652cc32a648ca484784dd23286252999aa26ca993b25e166938c34842042569882ba8fab24bca4902618bb24213330c21c2cd4117e17a98a4623e9d9490619294bd2b14909fa465992628213a4a4812569388f92b26c2cd2106123e524959764c8b39210990990bf2f495a4659c90966091a7e4c88719a484931214ec2ec9b2451908c9662328f823a9c92f2cc5851948c06b5c4b33029582dd1d27654494829a6606b4b433895aa25d92f12b4641662bc5baca4a49b88f2329385da3e9084bc9089792312f4847b176091a5e8ca564f4b320c4a45d890a324d89584649d08125c4d8389324186714a2ec4fc958599712aa4ac8f9192c2919490b34a51d30cb90252514a197a2ec9f82a4c34ec99a3e49c4f8b29414842642e44e8bb17e5e92912691a322526394212b094a564ecb914e2b44892f0be56cb324e23e4b44a428a4885f0768fa7e49c09a9598623c0b30aead8be23c4bd2b14e5e823e9584ed2b48cb3047c9115b08111e4fc53a3e29a9392d4acb35c416695ace15b48c5144f891ae29595928eae97228648c9302dc409225c947052134bfa568f8a913e17c5392726c48c5c53b186504bfa4231c9ba325881522c42ca4a43a8892cc548409624996349c318c31214cd4b0a5242334438c713a4a52b04fc58939232599222965c89f0b14acac836a7a33408f4a4aa8892442445a9721622e4494844fc1292053f2a6116909620ea9e89d19a54a46658286284a79654a4b98994849595d153554ad94b12b4dca88c3a9a122a093b28a4c4db)
(br 102
(k 9 20 0x12658932132465412421323e89789723c5244093213e8f95b29aa092f1521322a4b13042e4b726a16b0c14d49f25e2dca713f1314d43e83e952162152a693209929c29c9f24c23425cab2d42c4989352051b0978a49310f246cb1204a691909e84851b51c991024e49a95261854829d4126253426496a3660812e2b52b4d51913130c63a660a08a491b2c52130c46c46d2115e4d4569392a456c9f1392e460a4615b14e1a4504832dc4e4990811326082ac9918e132609394c4d10990b54fc5153915615660816e4b8610fe0a2919321b446c24e53cab4ac1fc959621bcc112b23627e3289d11b246539222c2514559432369093e1324f49586f04c8ab4f5212e40a4aca0b61fc4e88e9983ea864c49f1869a848ca68ca58c1f52726246c4cc609390f4535190c38aa2449c99914546cb50c103d49c8cad20ca2749784ea9212327cc195f514a68b927227a4c430d3946c2d69998328e4e5194fc0ab4cd1914f3049894314f594204c30ccb029ea6a2962ca9f8b2a4613f46c264c1a464d53d13d50d210b51194cc2ac4fafa14f5f45aa622664e92311b06e4b84f8b52e4534514aca90a59222965493331ccb0cb03797213f50429ca68ab2ca9584e92132c4ad1b2640a09722ac990de3589589da464cca70511dc8f98231c2e432c32c53972274c11429a93e5d8e3)
(br 99
(k 9 22 0x1026d8a10db2c42c42cc47a322a64ccdb4bc20c23a13b4755b2da24ca7a662c44e54d2cc4cca53042cc56ca99b65b8a69762720549065b48f4bc0a626e3e90e5ac5b821c8b1742dd4d0408fa5f85f96a5680fca50bfa764dcbd89ba964cc8714b2dcc138c4bc60823a15a3ea5e0fa2843ba6e5a49d9c610698aba0c15755311d2924ed5514247ca389da729782aa71afa564a3a522529883d8a12fc4883561dd91292438979562fcc108e982498b392f32c5d8958cb4f53309b89b9494cc2b699a5e2baa589d97e71828996308a494d04398532cc11022840ad2044bcc117616e5095913e359c611d3053d02f8f6304438712622449997e10e5496a12f4c4262ac9821524cc5699612b5642bd4d5744ad6b2c51b0de2420a4947504979294cc5b8a08b7534b305748b20d1b0305412529991d2564984651b26c5348d97616a2eac285905893324ccda96028a9ea58a7a7e46c6b0a5912584a79334bc2de4e88d2522c52104f2a4cb0a4860a968d8b7266053cb71423054b1022946b141266534872b452c29aea20c2dcbb13327655d3d24231e57c53d7d2e6464a0a5e718db49c3129c89ca821824e4811412fc069524549664ac2acb70b74f44ad830b323c4dd330145491525fa368e8244bf1334745992b272948ab8b305996e292499411522ad4d2c4d1)
(br 90
(k 7 18 0x958a932caf8bf1422e44f8438d712312609146c8132cb7a3a2cc3e88da7a5b4ae85584dcb92c28e86d1622963e96d2ba4f5274844f8ae89c9262acb49a238cc102da5d9ae8da3e09c93147490a36504469291322a45c8b119e36d2d)
(br 150
(k 7 22 0xa514e1321322789490e24621ca72a44cc790a91dc4d45592922c69cc692290931055c1ac9152c4189f02d58c4993904f926528b65f42acaf1394d46a81164c9228e97e14a9e9a22eca892b0bb12b13351c979321332cc4d4a90b32aca709f1834cca78de0e24cc2cca722c2be2ac45a8e0b94cd3546c13295859a66a188e8a3a560b915e5397669c45a46909821392ecd723230c678db)
(br 96
(k 9 21 0x579ae4649891d292958a90b107309e4389f8fe093132bc8972f61b52f0c194ebf82be4fd33564c89352922724cc8730e9596328648ca493f126b385c93210c4cc5353928a2729f8994f42049a9332c49f09f14d1331f4b12a4cb03a8a685f96e4c8bd84c8973060fa5ba8e1060fa97aaa0ea10657916ae817e4c959274bb08719695a3214707d554958bb2ce8c94d4cc5693923a7185885894e2fc2296b2ba22c4c9190fa2925495626602da7a4f8911aab4899a3a0ca89916ea592707955c26ec0af68e8a52d217ea681525f87a1e44ea6aa4850d350f229a4c89aa963542442fc999262acbda3a13f4749994d4f53934429c4c87d23a1520a70b295e2e24b93f504af8994ac4acab2e4b30958992e41d84b0d691823a4ad7f1665593712b4cc918a722c1941c52b14e0ea919431891524d53315d1f402ca6eac95629c3a91d2be1c82745491629c4903593a14e8e87d2641321f53727a3c82a44284fa3a538770f2264b90b90b92643c9665d822d370fe29ea585da8e1a54f4459474fc1329b96f27e0caa7a6609d1642ac972cc9d15227d9309d2ca514b7832ada459321145246d13314c23a4cc3fb266a4458fa09d4cd3516293893810e2448b48c3e8a72564e93f1374752f04f8b15a4328a90a929c27c0be4f88b0fab494327a514990bc94ed282f2529320965488b5551b32c8c85748f823e2b22496105d0ec6a8bf13aae97661d1b0834748b0bb24c4f9ae23e2ae5057f0bb2e42ed2718348c265471574dc9e9392560b91062ec2e446c832749b8b593b306a3841a568cb3a07b0832751909d4aca7b1a1728e96d38d21)
(k 7 17 0x4fcb493f2749a87d11a53456a321321ec4b88faba5096948411f574a8a3248890a522bcbd0ee242244cb28a0a21324e93e2425c81e8d72a44ac9a93117a5741b448826d3701dd6b0be2748b1c45c851473246539521f42a44e88d0b947499484d50484528358872645093a0834848d18d14c21cc31212f4a6a322325fcb687122c9c82f4a688d4641e44e916161274183274bfa325745ea42309395642649097e52ce3))))))))
(br 111
(br 143
(br 103
(k 6 12 0xcd48c4a48b1364e490830c8b2424e54314527a4e46a92f34c17b6049693654c811a628d2f24264828e5ca4630a4f49199265819296a7248cd1)
(br 106
(k 6 16 0xbf3449694723a2e4a88d92324ec9492b0b91524746c89114246468a461664d89889886ca7a918bf0a19234746ba32484c304c97e5d85e894825a9656c4885f837a965e8488f62ed2324224cd3)
(br 100
(k 7 17 0x2744795924a4b4bd0ca3d9252b24e4438a2832a9215532d3f0d25e8b14ec40825c6b8872b2549862925b8a989f945137185525532f454cc0952054a92545690a94fcc347405f8f6549712a23225c4a697a56d494bc0569529c85490254c4e4c591651425c9b88910e65a7e918be8adaa64e4d10cb14f48c3297217226e2953b2ee276a68532b620521)
(br 97
(br 142
(k 9 22 0x8f23219603d03d25c5291e34c952c44646505892a4089d02882889708359d1903d4c5672462468c96a262a48408994b42d59f1a64a8438f20cb52c25425d6710e2dd311a651852c9692e34cb109b029445a624a9062861dc1ec4c88120d194bc5a432c3c88314a45b065c85f82965c94925e4082e428a322fc699620e63a92a2949104b8b146469a521332924e4a189fa5a48cb914951416a98aba15d1744fc8114917d4c4cc89face6049d18151450d614644fc65aa62a658813b524589852da54c92ae29f94d1715a427eb38d74c52902e483162918438949611e45196712a1365c8b109732d1908317226c6596a14a5b4a2871162194bf4aca9054c9f92d4c45f9625241534c48113a5481063b83c85d19607965d2325c5c53b4c4b9143256948668334a94a4588bf49c0b948c971064b45f9292925b82d53b0974b49995d2469c827e5854352c4fca5ad648c4bc66a760b94ec3b85f49494b4fd6b25eb384a8bf2c44fccb0a19232e4a29295741729784bd972764b82c4b960c524bf14b49c2fcb70e1b8e0fd6719695a32598099a9e989724b949097162a18cb0b94e49d82c45747913a16295a624fc4c89581ec8702f8458c23b8652564b8958a58caa3a624fc1942ae3ba7e9c9729189584ac92a622549c9625f812e2cd29041a7e28c988be29a5154912a4c8949312a428c52ccb3222cc50d495845845144ec36ab0a564a92e4a45847919658812e589161ec2881e46f4aca48990ca20417891983162258aa8958b32463c89992325e4ac832444a425250d3f61c4cda712f65c25297861c9760d2b0b349d7101bd2b0963c9332b252567048c791ec48d2b097256a18102548912b23c916ae9728c85b5471871dc2c45caae0b11724b9615a42e5490650c2244a534cbd03ca4619a8c891851a323d891840a3223cb794503ca325ca960b90ba515194ac2cc22c710715b412ea589b14426c25c8b494645232fcd9)
(br 145
(k 9 21 0x9d1390bf245291292042fc4a4ad93232c9d9660eaa385b95317e11c3b84892e5288703a8993644081ec12254a9611652c810b917e1d45696694a3259420c59859a962546ca9a097364a51752b29d820ca9051952489969f832ca99665880915dc56c5d9572b4d317ea993923220c1383701f9a614756c56c4bd47464470a588b464978a5a8ec3869aee04f51c172a3916c585cad623211cbb0774ed5d03db1e54c0beae87522c5f90e05faee8c83d88321c20cac9969f82ccd916252c12c910ab83b8f64a423c8b08b51d5d0914fd191391b20f68c8b20f6102459062e24653b1192521065c93914b2845488b32c972f44ec438cd0b94f425cbd13217aa292d09eb0e33497a7230e5885e852caeb0e4b92f4c46c8196eb8cd17e4b86f4a40de0decb82725c5f93d25e3b9a717509562cb996b14b12a0f65e857417a378872e2a69891455954b33e4bb0e061ca592e5e9729784785e8b32764bc971871dd433361f4b902390ead8cb09771cd39622fd1913b0bd4c496919132232979290398ee58897b3e2fc66b6e29e07d46434c615192f45f49527e17a52d9f23c978b489497d2a24b4a2a965d48327a28a33ead92d27a2b69493114b252b69732fd470b129a4e4c28949454641e4988949652aa8c898a724b4a689892d5b44b469a8a2525f4b697ea584c4bd2ca1e4a68b89b246417e2d645a6254ca894727e50ca296d2c69484b85708b12a2cc25c142258ee5c8cb464a3962ba82fd194bc0ee25425cb10832a42a4a197a30ab184c59b2d65fa324bc871ad2ea21ccd55c1662c497a322542ccb914229452c5c98b28a294d92dd2b)
(k 8 24 0x23252c99a9e14b32d590958f62fc9692112eb59651712b2232b5ab60cb306a585ea8612e95a522560971ae659435ad690d31271ae9f8d90d95a55315325234c274948d356cb488f1022e4588da24e54c5e8751622649495908c996a58b092b1b22c4a98994cc908d34c4322a18d92662744092b11e2c45c8bf1a65283792b0ae59ca98948632d4b31531962c45c85c8644b952c32ca91322c42cd292d417d25cc18d732c4088f2b262c60d612528c85a8d74cc274bf25a50d4d0732864c4658659192f4478811724cc698a9166bb8565210914ac458bd05e959152a5895a528ca8e073232275434bc5097a244be8a927e5a4a58792562043988f13a554588b92720732f415265a522c29589f94927425cb92ce485190911292a4908772d44852f0972cc69a76106048aee4a54925ca39712ce54d45)))
(k 9 24 0x57893a4212b2fca592714e28c8f0af204b10b54ecb282bd3148c97854c5f847a72588c70b1264959512922e48ca3a20c948d925a4d93711d2749594527609ea624d8bf2b2a988308124c1ed2907b1a22c43693713a0a53648b28c126b092a25a9085655348c5c8c72dc998bd81cc4393707b2044dc9092626e9196a22c246459331462463789da42509620892941552331ccb0b514248c4c92b2522e404dd530cc4ec5b8f65092d2946888317e4645ca422a4bb0498ee264959a61a659809645829648a624e8578f65f85f89312a2b4589a611e9d84c49349c06895a25244aa6698b727629c4e8699321322a6689292865089b8a1464464d935c15a699271392fca3063926528699062e45985ad19098ad62d65f953364979432761b225e0de2dca584ed6f4bcb912f2bd192a62a696a5616ea38870b124c1945183d8a187b0f42e45889d22c1ed3b0b90a72c44ea5607b16e488650de29c4192b0a70ee08b2964ec4b25c5b97259a321224985784ecb314e2bcb10a3232958ab820c791ec5648b14f0a32dd530870f622c2cd5325c9d85196f0a6947544458b752d2b2e5310b32fc1721632dc830de25ca2a9614e25c638a3564978bf3652309184393a5f9a21232564bc5199126e2b2488952928c953276344bb0a50991220a52447b13b14b564b14bc95897a8e0f62ec5987717e1669581ec8c9221bc8f0ca2960c64ac9728e5ca4608f14425cb124c51cd134d1d0d31ae039a6e5091909325c698a34ec8e84ad191424384184eca325c4ed3718e29c54c4748c92243847454c910915d4971a6bba4611634cb132cbd)))))
(br 145
(br 106
(k 8 20 0x15e0d124c24c96a62262938732fc528b913e25204b13e95953153256a588b2e46c8a52cc27c8ea3225624c9d8a52841d4988b923a90890aa223aa08909020ea9e89113223a3c83ca520ea8c83c89536497035a562545e895851c912564a95b4842549d86c9292424cd3d27ca10d92562443694117a4c456c8ea425f9862ba484bb0ce93e15e8c95b08154c484498692b2464a91a26489583a92a2c44acb330a5745789315b1322ae57cc698312d51c9519e25657845a5225a59a422422cd5307508b2449084887555457547192126224bb5940ea5788b2b252c44857a3a2a60632bd2b0be58849ac612a5d8b32f4d3)
(br 104
(k 7 13 0x264564810698832bc17ea0847a4234d1d14b2564893a10652c87095484408698e6988a9a4e5e80ee284af13e49c494a323c5385392b204b1092892a7210648425a9085d93955c5f1cc4eaa629cc90579462b4504c933c474c7)
(br 100
(br 144
(k 9 18 0x59450a7ea894329e5dd71065cabaa2b6977674c382daa0a9ead92754c29a504acab652ca793f554c298304f8a793f22c7330e15f22c8f14e49c54a7a464204618af8b9ab617a3586155f2feb29532aa33cc192e1854ac8c8bb29c376538a89592b6c394b2ee54d4f08502152d22c5e9465b84e55b49c72c146428a12dc25a618cb25c2e65d94e49d3d030e50c30d5b22c30c6588a27d850f2cc8a69654645eaae5c8328cb0a916e488b29022f42f4b90cb19d1652cace94e33aa88b295117c5f8bb24cd98af9964582649dada1229e8659724f8528488a1674bd0f45dc1264589f1762a2bd8a8a56b28ac82456532a565516340852aea895f595852722829ea325545accf4dc1721726592b2b6cb8ad8af2e64ac65aa60c61ec8f09f176186958ceaa632d5708f185204678930814ad871430b91971964f87315233c6189590224c5f92eaf85e854aee4f44094f25627c2a24b89697229aab93965c0a323c5f91952c5946b2764ac418931969f86189f9462e4a98cf0bd32d8721c24c678478c612c3d8812562aa5c85c97605caa25d93e32ca70b282152b0d55123a5a4aa8cf27a256b69391592ca418bdb66276c38cb4dd6f)
(k 9 20 0x2d6ab94b25e49c0852ed575046585c8cb0a329c6985446b2c64bc32d3727ca2953051aa2196a981a54d4dc28a2148b1414ec6594b2f49308511932c5b8870d322c215652ae5dcb28439963595310619622ca727c54d4b65c674a98535371392325e91652c2f565047b0a554cb276c68428458b9850916498b91a62a665aa252c2e23294b29e28a8c81648b62c54c1653732c9f06593725e504a293e5ec6d5e42d25145a49caa25fc938cb24c5c8d360c272b299726e27209710a5184b9265cc9baa25e84b9371644e46d05917a2e630c6514555425d190bd18c3699623230c815bc15352d3928a4ec614cb2a53f032996678a993924e544af9571624642de57cab9272325eae2ad812646425caf2b24b4a913719e5dc439531626584e98654452c624a584b8862c4cb09bae6bd850986544b4959053aee2e22a59716a49c0d24597b4dd390cb8c588a65853b7624c4e57b1ec9f4fca0a7a14e21c2729f95b2be4bc8c94110c5f8b70aa8b5aca5c8a2b0a62c664a2a7a15b4e5530c594513ac294e36860cad8fa54ca088a0cb1f414632cb16153715708728a29c4316e2fc25c5788a2769baa206188652c2d8fa172969020a2aca60c6d25e57c1b5570a12e255c589832e42c44f46d4dc52c2762b5a118565c2ae4ed855c4285375956f02b829c58b4619642862b889716e1a69b94b54408b4e4bb16552c428b112d5048127c2321126591d25a232458b992d2d2a2825ccb2e42ec8113754d51022d4f5149b92f17ea085fa7a11922c5c9371b45905709d21c4bc5191907d32ca710a1421289c9452a6a08ab89cadead8a08b25486995330656c538a88a72a64bcb691d087494969790a72969c81eccb27255c6992e56d6f282146146a093925e55c4bcd35142ec8c8b92dc594545413424e5372f52b))
(k 7 23 0x4fc3aa4a23259865a7a20c2453113e53d2905f89128e4b97a1293655311e61941132294a18b102849fa324ec988752962755756cd917220452a5261c464bd19621ca398650429c619622652b2421721accf04649796651c28c2746b05c92e5997a098a4a6197e256464a714d32cd913204acbd36525294909431628e937))))
(br 147
(k 8 26 0x15b13f32c9083292f272484a694f33c2a45c55b16e22c9b2826493d0af99699864a56149274a0aca649451722f49094324a4649893d2b64bc679862d254cbb0c351c324d52764744b45a92509925625610e1766b8d097e9891e5e82bd3125614d584504a10a74b45a96e4085344c48f28422456d2509596a98aa61265f96214e146079494932fc9d0b131c1814c49997e2a42fd590734b4d506a941292b4856a7e64890851a5a5349888b33cd102fd21172618d71620c33551926e52c678cb4a433c47519196598db)
(br 149
(br 106
(k 6 15 0x30c2e4bd34c9889f28e908bf1623449494b2822ec2942f4a592151ca99a68e93b26e252508c912928a27c4d8a51864c48e88e842a521dd570a14ecdb)
(k 9 24 0x474508c72421412849913a4dc5c96e4bc52ca39454640872fc28c50a8e17454c16f4c48f51c2596b34c5b881344495191312e41728c9865e82625a8b715b0a9ab62547326c5384d97e689450334a1344448a916a4848125e31c5e8d326e2e4599192c45289b89714a61d3b2e61a4549370de20c8c902624276c397332e59ca69372bebe8a0ae22842c5571310cd5b4a28c329e12e9d9212322fd2f026eb184da7225c794eca28a114130c335251a62fc9091959496947132474db09718f14e36c334c3931205612762e44e8c726e51ca986f0f621c5e99614a53453425c3989b8a88a715cb388725a494691692a259c5324227e20429d855c42e5191375055f1864f81854dc5192e2ec1b82c44db0e539a71ec12e9b93e534619672ae2a243a762dc52461d2109d92129257d651492f2a99335345445944f945524a096f05458728aa496f20459429c5248b61cce953484514a91b2b482e49f0b92dc4398328a2de29228c689655145bc5391e0d616e4d8a72e465a7615117215c4088f25c15d5715f2dcc34fc57c0b761d21232b2813e34a6665cc196f4fd3747404fc5289727c5f8a989fa8a5f45295522c2fcbd5255117d464c0a3a4e49b98529a5049ea5e0f64bc5153f0ad59c1ed3705093621ca68a907d27c658a292f30c474bf25c16c658690cb26ca704e88f4eca08b113b11e2c51d294db010e1ad3b36c9711e29c2752f1722dd5b32414a5093b0a108730c5b8b30ba1d42d8f21a41e4851960792cc988750b332c1a4508c316e528c711227d631b22e48e8992422f41866686d8f211d30c508db28c4086193e21c978994642325e8c315e1ec438a124251c5297e2d427605b2cd871466d84cc508f22444788515710a23cb319628d6310e30c284ba92e5884c4db34d29))
(br 151
(k 9 27 0x9ba7219aa08b1966284a195929e2769882cccd4944c8bf36c5e8af0d133c9684ecdb17a6c8bb2424645c8d30cf30c3646d8d326e2c51d1ae2ee6144754927a28ab495b0a88bd5f49d9530a289caa65e841969186408449191224f8b14742a64f93656d3f0204d92928e95209f94ebe86734429c2de8e94125c284528a68294974b46114125abba6e0a55055b27e51429c295370a714d167505370a0a8a9d87e03f1cd6f16d06d5043d8af94a0da2844285a07e25d3b2744ec9f8428f62764ba3a1375344d83616714d2752d28a2ae9d9711441cc9b8eab489d84d83a96f25c238bb4b432855d4d15d5336c34c5245a4224a4b024d8c0b22408408a22925c46105dc6b5ecb382bd8909eb1254821ca91ac9b16b27c2b4d3504504d11b6678b882bc51a7e4f92d10a2841225197a1b4b93245ec678d32762622ae5c5632a64dc65ccf2664ed5b1126149e89ba320ad36c679372324b45b8bb1a64ed6714e2fca79431ae2f529)
(br 109
(k 9 21 0x4cc9c99a494698a11321664c53b1aa2940f228c51c7730c871e41544296e2a64b8999655d453c25cb710c9b14919c20416e589654eca596632ccd2860912d2a198113251c1dd3b296284d327e94894a420b34ec2cc4882cc276594b31e52909d96625cb98ce58898aea1a41360de59897292949752046794d3341630a9262498a127666a524cca294a4853725a252464bf0b106a829cd51622dc974ed191372fc4fc9d9374942fd310bf4a4177515192964a49ba6609b1868c8b997e1a4659491524cd4114134c4c4699061a696a3a15b2744fd4508f14d274a095305d81792e30e274a726ea785283992e568a297118714e55d3f26e4da76968a29372b2534a08d51454cd1904b8b78c30932948f16d53421c2049729a5cd534ec6aa4228a2a69f8a516526654c52443b0a15312e96aee15754d6960c2ee4bb2a16229c5d85384711e21c5245b2943789f85391e11eab8ab93a4b829d3f2ae1024b89d2a53b1330c2b2e1794b5672aea289da325254d08f16f14e24d871023552103591624cb397f03494a2a41f8974ec07c9db2a13a4ec4d096a8aa6817cb389718c9d90a9ba3a33cc9)
(br 106
(k 7 17 0x35c5f94750c9b9411362e4598d34848c82fc5e4d351c1a6b88af34c4b8a917ea3aa633c30d3b08c96d30d33099a8e4dcb1afe2424f8699762326b84f9669486899225a48422ca08b30a9a5252cbd34c688a194b2522c45c8b30c325d3108b28e9b84b8d14ec13f30d3b2862ec69a323251d)
(br 104
(k 7 19 0xa386b9062c5310a709f0d32f4891ae47416a5791d0752b619cbf14e1165f8a39a635c53a4a17e8e90e35c588a10752fc34d7714e4997a13629c990d312535c8e93e9891e13b494b701412dd25284a689926c4785aa3a29c2dc52d3129a6b90213123a131494912fc6993a1622a6478994f419c4fca70338b72242ae969214fc224d754cc90b731c15e2a428253cb728caf9924c4cf)
(br 103
(k 5 18 0x17310e3292623c4394d0a91d53d0a926ca4852a426594f2a650c618b323251c4c8d3)
(br 100
(k 9 23 0x96a7e49490890b0613d15108f29d3d4b428a9ba660f64b99649422c4fccb2865145d94b25aa489f9332f44cd6727c14d2157c13e61ab21374649e93925a4854109b2425942f49089f9ae494932821524845d986a9832c9093e242548d909f4949ead256c0a299626c9c93e1b74dd194fc5e8aaaa615f2e447a42a68ad8c324257d6b1451331ae5b56f0e60cb4ccc28ad28a4e98325a204a989982e5194fca993716d2329697a3644fd6527a27a92827eb79414cc409252a430ac3a4224253d4d0c3a42364b293d24ab485eab69d80d728c6595729ea8a922ec28c55c28c8706b25cb983e9aea898516d09fb3a61c40aca90a76116b584082983d0b4aaea8a422a29289cb0a5e461d4954c2924781ea6e2e4408710c39215249c8bf2324889d89693b5dca48b908c92ea785bd3b2a64955f28a16f07c12e21d6f28c27cb92ae17e35c9daa632d3f544bd13b061c651029da42302485532a45144984d891276205533645dc6145049b8ad5ec173545191022a26c88ca825bd3b4fcb58c2a42998274a50b28b90ad2ae40b0e14d2129a172083464b3a7e13a6b93e1b2484275332a4c347425a9b8a88bd1531531375dc974845dc5f17610e1465e8bb1ec5949c9215351d03d89b4fcd913f60c12227d3f13f365790972429993d09993e14d2f5532425254113f0a293e29c5d8bd040a7e25aa09394cc5258505cb0e9084b93f0972665c9535dd1d27a9d803d0a6a9a428e8a89b20b14fd451392765245d8814dc5b5413065e49ead256cb7)
(k 8 20 0x5cae26189f8ee5249d95f14e21c9b827ea59862dca393b0619b299830cc312e5985b906334252a58b71165f84093629c52c6693e50cd91328c92117632c699374745882453723aa68bd2d256c4e4b08bba6e30d3f286294d913b4f4a98bd12228461a7e53ca99432b65a430d3d1122952912a4b434209318628d3b2862849704d93b24c538538f627c52cb183ca76142b691d2dd3f04fd4b1362b69cb2e27ea7852c9f50c9b84dd4f4ec2529f93b2d29e94a6c8bb494464c72424c4d7)))))))))))
(br 150
(k 0 0 0x0)
(br 102
(k 0 0 0x0)
(br 109
(k 0 0 0x0)
(br 113
(br 108
(k 9 20 0x2d44942788d27a4752f2d6294afa3e4f94527649c64825e15a978f227c27c4f2d49ea6228cb495f26c25c3d84d8b550c1365a9464f42e832d2509293112c9591b098a4a16d4c4234c15549b2925a85a94297a3a49c2ac20c24e4da3e46c958f212e2e85289f142518278a32d40991e49795a4e44185a93e28d214dc25c47c2aa97a664d93713524a9f892abe23a2629293761c4d4989255e44bd6b06f24a3983195f2d4c92dc46cc71a60978269774fc2d52b52c52d6713d05f4fd5f04b24a30495a3e56c50d1b2dc9d8c747416e4ac8d93b4752726e3e845897a4a6484bc358979254ac2be35a7e0b28d94f27631c458fa55c9b93e2acbf12113b12126468822c9f12b2764c96b2a65fa4a23a5085f827638ac21329093e5ac2fd5328e1eca311d24a5d8275251322964d4a694309d2fd2115d4741375841f49d14a645252e254450abe242a383d8bb03e8965dcc58af93649420caf976ae92b47c4e413a9b87b4946f092a6e1324ad2123abc84084fd614945081d84b264494a1976b58d12dcd7)
(br 105
(k 8 20 0x15d4848723615e5b52928a4cca092921c498548c69612425782bc919574855d5544dc1854726624ac6ae23a8a78a38eab18ae85781285b235472ec17323421c484af574998bb554ab19208d87d1aa5b455a4a236958bb2bc2c4558d52352713e25609351d2512509908713e28d3b2468d84ec24c9d96d1232769293e23411a9d8ce8d9391ec24a1f49c9329585753b2464acc124e9b97e0b14940a32cd1b34622c2de9d8af13b0588ee4385093e2bc27621c1b8ee27c9346d372fc52c93893ab24852b1568e828e57857a721eca18c11392ad274f42362949c88d8cb27c35815e4ec9f60cae89da3a4ccb39460a548d274dcac93d31c08f2d2918ee13e246ab96f2ce51c9303d14f48caf1251329c9ae29e0e24eca99272e227c8e92b5642369393b6444758309f2fc9e9670a0a36ab846d4f324cf)
(br 99
(br 103
(k 3 5 0x8313ea095e49c2bcad)
(br 145
(k 9 20 0x8f8fa23a23a3194a08d1425649c83195a32c9f15f0c68e86596e1525e95e28693832d371272f416a57a5e2720bd2bc65865a761964ecb797209b475394dc9388209f0a11968e87d27255c2e53f1049d84744149d4304d9768ca4211d196196578ab96e9b8a1a4e1068c89d9451822a447d3b1964b9190c127630645942528508bb2722664fca7865a6e8e9190bb25c2b45d89c96e419361372948c91f0c1196508bd2bc50d274f405bccb4ed1f4f49c89ea4eba80a518c2ed3b47c5ea7a55c93ab22ae13b12526425c5094a1425ea3e514585274f54b04da8a1962bc688a911d1710ad57c47d1d2848c94a15e47cb718c53c1364746595e15ea293e288284284cb4745a925232136469322ae93849c9b14a5ea5e2e85c8aaa9e20c5686594f1394ccaea3a1672364c94124a53d3b13b13b32c9c95705696e57a420cb20c528651362ec1322146095927a495552e422cad05c9063793904dc8d126c788d93332d1d0af13732c47465a8a23a5b4b90b9196ac812152ccb13a8e97550ca123297832c9f04c9365684c97618241828441a9e1826595e2aa10a32c60a9e176ac8609425c832c8b13a1723e8a187d25e4e46588330416ea78b092f574428bd13e4e42f444996308b38ae93b61c4b8a4a7a5ec0ba5089d2e2292608979964f49da964e4196554b926e999328ea3e25e23617a9794f2ec46d37097a7a8e84752f13b5bc2ed4f282a1a4e43815e4397a23e16a0ee24c512649084c9422bc2bcbd2728e856a4a0a147421d3b304474578e61761328d8a895a27e9c8af0bb49c2851d046c9daba8e87327208723e8e8f6494c1294bf0a788f4bcd7)
(k 9 22 0x23a2861c4658125154ad14615a6094a16924a24aa094a9c8a7a9a14a5797e9d824a2649f4eca98932d42d4b70870659424f91d2e51f0b50418cb4ec05515a8eada55c6841f438a7610e45aba2bca081f54b20c2762b4a5494bf065a764d816e579362424c96a10e52c5d8b511a13b2848323a5ca3e9780bf2ed4129a52c264a10ad15f10ea08a323a5b85f9268fa4e0872942961322d45d312a58870b58439162d4a150d2f08b28c16e50a668e89797e8f84bc264b74744f9725dc3045a82b49915e0c12851d11a0c15741424fa821ec610a549426c608b90825aa3e1422865f95749d3b28a53d3708e88e97e5ac137126274b9065a6e8e93226c2b4509390bf272608a09960c12b421cbb494a54ec2ec4742668eaa65ac4fa6e5642ed4f2dd1f1212d49704f81264c9374bd3b0a349d1f18251492a32045a5e4f8bb14b46420c3044985e85e93e4e46106d294a109b49427cd105e9063ea760c24dc5b94353c27629e14659d3b4dca525c0ba5052f2d44ec25e548a784487d50440a762842993e1325d83d8c12b427c932fc04394b2dc5ea8a9b8409290d613929e2343062ee4e55f5146893e2b5372845ea5e25eac9251554640a14dc16ac6a324f84fa722f53b0a315a5f95e11f21c464a31261414ec2765195510212e3d8b7464468459424f84c919099043a321329b93eaa8594bc27c20cb719c4644c9760c25a97207b0bb2fc2324c8a121c418b54ec2ecbd18d16a10e9b96e1729789349c1422f4a587b3065ac4bca505b9425ac31e29421c61172214a118253c65a5e4c84fa661f42845b88b29e2fca592e17e4bcb54dc02fc552aa574afaf25ac4bc8110a2d4990604a11024c8c2132a7853c5f93260a6e4cc0bf5e4a7a6e3ea768ea360a347c2b4a527223cd7)))
(k 9 22 0x11a43897090a8a4f93104a96a574909471aa8fa3209289da42308929164f8970b92d4a29921022746484baa21944647909f2a4c384b94215241890a8a52c5a98605749d24261a320a698629a9288747cc18bd324225452dc2f45554f0908991e4565515142824ea7624298a464743242dc5a814a275312dd1908b2bd3509196e8ea5e24a26a28a9288b3244c8af23a5f85d89ea4208c9062b51b4dc05c9068d8bb2dd2f0575192664f49296e8f85b89b91f16a4bd1b53c478468754ec4643442365541bcbb2568cab22b5350a6a361d44b8b129a4645aa364fc998ad2569da4a2329e8494a59aa2ecd526e2b458850a8e4ec355232561aa8d89316e908b553c25e12118d233543393709d9292ce14f504aba425b4d5050571485472662947516224641828eaf94d25e5551b0ce5b8535a52de604a59b90ce5b8752e24ec559334dd2b514af1230a290e13715d27e4ec830ea2ed452948f92f46cbf05795a6784eccf25e4ac8f933474c105785d96ea282bc5b857857926176132306b4a565b98214d3053b1868c8c9021cbb24a264bb09d30c918bf2dc2eca90bb5fc186af8585235743e9252ee1869d8932bc1ec24c4396515d24a5285d932608af93f14d1325d8bf2dc2bcc351d1908c98653c9292f17a64a8a0b709514726c5f8b11261f45c97f5142dcaf0c31261d52b464494c92d416a25661992186a59411524dc918af4d51b0123274a6a322351b2ec574ab0918a91828d84e956bf97111b58c9b8a11926a8514a387d464b197115a4ad3d23a15f4ac568af33d271232560438bd0da8f88311f534a291d2ec2eca105d9411321f45291f2625ba5e4dc4bc4dc8326a4ac9285b16e1428f8792bc1ecbf0a794517e5099e14533c2dcbb2d51b05a8c95049e91d19e28233d5f15648c9ba4e35d39))))
(k 0 0 0x0))))))))))))⟩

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

theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro c p hlo hhi q1 q2 hs e1 e2 hr hb
  have h1 : 96 ≤ p := hlo
  have h2 : p ≤ 98 := hhi
  have hc : p = 96 ∨ p = 97 ∨ p = 98 := by omega
  rcases hc with rfl | rfl | rfl
  · exact one_case (q := 96) [(96, true), (141, false), (110, false), (127, false)] closed.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 97) [(97, true), (140, false), (110, false), (127, false)] closed.2.1 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb
  · exact one_case (q := 98) [(98, true), (139, false), (110, false), (127, false)] closed.2.2 (by decide +kernel) (by decide +kernel)
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro r (rfl | rfl | rfl | rfl)
        exacts [q1, q2, e1, e2]) hs hr hb

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1.H4 :=
  OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H4_R1_H1_R1_H4.result
