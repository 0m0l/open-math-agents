import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H2.R1.H2.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2

def Goal (N : Nat) (c : Nat → Bool) : Prop :=
  ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 16) * d < N ∧
    ∀ t : Fin 17, t.val ≤ (if b then 2 else 16) → c (a + t.val * d) = b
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : 2 * d ≤ 281)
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
        exfalso; apply hn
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
        exfalso; apply hn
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
      exfalso; apply hn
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
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17) :
    Need N c j d 17 (shR1 (tiles g (low N)) (16 * d) (tiles g (low N))) := by
  intro x hx h
  obtain ⟨hx1, _⟩ := shR1_at hN hj hx (by omega) (masked_M N g hN) h
  refine ⟨hx1, ?_⟩
  by_contra hno
  push Not at hno
  apply hn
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
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let b16 := Nat.land b8 (shR1 M d8 b8)
  let st17 := shR1 M d16 M
  let f1 := shL1 M d16 (Nat.land st17 b16)
  let st16 := Nat.land st17 (shR1 M d16 b)
  let st8 := Nat.lor (Nat.land st16 (shR1 M d8 b8)) (shL1 M d8 (Nat.land st16 b8))
  let st4 := Nat.lor (Nat.land st8 (shR1 M d4 b4)) (shL1 M d4 (Nat.land st8 b4))
  let st2 := Nat.lor (Nat.land st4 (shR1 M d2 b2)) (shL1 M d2 (Nat.land st4 b2))
  Nat.lor f1 (Nat.lor (Nat.land st2 (shR1 M d b)) (shL1 M d (Nat.land st2 b)))
lemma force15_sound {N : Nat} (hN : N ≤ 279) {c : Nat → Bool} {j g d b : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal N c) (hd : 0 < d) (hd' : d ≤ 17)
    (hmb : Masked N g b) (fb : Fact N c false j b) :
    Fact N c true j (force15 (tiles g (low N)) d b) := by
  let M := tiles g (low N)
  let b2 := Nat.land b (shR1 M d b)
  let b4 := Nat.land b2 (shR1 M (2 * d) b2)
  let b8 := Nat.land b4 (shR1 M (4 * d) b4)
  let b16 := Nat.land b8 (shR1 M (8 * d) b8)
  let st17 := shR1 M (16 * d) M
  let st16 := Nat.land st17 (shR1 M (16 * d) b)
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
  have hr16 : Run N c j d 16 b16 :=
    run_join hN (p := 8) (q := 8) hj (by decide) (by decide) (by omega) hmb8 hr8 hr8
  have h17 : Need N c j d 17 st17 := st15_need hN hj hn hd hd'
  have hm17 : Masked N g st17 := masked_shR1 hN
  have h1 : Need N c j d 1 (shL1 M (16 * d) (Nat.land st17 b16)) :=
    need_right hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hm17 h17 hr16
  have h16 : Need N c j d 16 st16 :=
    need_left hN (p := 16) (q := 1) hj (by decide) (by decide) (by omega) hmb h17 hr1
  have hm16 : Masked N g st16 := masked_and_left hm17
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
  exact fact_or (need_one h1) (force2_ok hN hj (by omega) hm2 hmb h2 fb)
def two15At (M u b d : Nat) : Nat :=
  let d2 := 2 * d
  let d4 := 4 * d
  let d8 := 8 * d
  let d16 := 16 * d
  let b2 := Nat.land b (shR1 M d b)
  let u2 := Nat.lor (Nat.land u (shR1 M d b)) (Nat.land b (shR1 M d u))
  let t2 := Nat.land u (shR1 M d u)
  let b4 := Nat.land b2 (shR1 M d2 b2)
  let u4 := Nat.lor (Nat.land u2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 u2))
  let t4 := Nat.lor (Nat.lor (Nat.land t2 (shR1 M d2 b2)) (Nat.land b2 (shR1 M d2 t2))) (Nat.land u2 (shR1 M d2 u2))
  let b8 := Nat.land b4 (shR1 M d4 b4)
  let u8 := Nat.lor (Nat.land u4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 u4))
  let t8 := Nat.lor (Nat.lor (Nat.land t4 (shR1 M d4 b4)) (Nat.land b4 (shR1 M d4 t4))) (Nat.land u4 (shR1 M d4 u4))
  let u16 := Nat.lor (Nat.land u8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 u8))
  let t16 := Nat.lor (Nat.lor (Nat.land t8 (shR1 M d8 b8)) (Nat.land b8 (shR1 M d8 t8))) (Nat.land u8 (shR1 M d8 u8))
  let r := Nat.lor (Nat.land t16 (shR1 M d16 b)) (Nat.land u16 (shR1 M d16 u))
  let m1 := Nat.lor r (shL1 M d r)
  let m2 := Nat.lor m1 (shL1 M d2 m1)
  let m4 := Nat.lor m2 (shL1 M d4 m2)
  let m8 := Nat.lor m4 (shL1 M d8 m4)
  Nat.land u (Nat.lor m8 (shL1 M d16 r))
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
def step (M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  (r, b)
def advance (M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance M n (step M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (560 * 2 ^ g) ∧ s.2 < 2 ^ (560 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, hmr, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (560 * 2 ^ g) := tiles_bound g (low_lt_512 hN)
  let b := Nat.land (gatherAcc (fun d => force3 M d s.1) 139 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 139 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr fr) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 17 s.1) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 17 s.1
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 279) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal N c) : ∀ k s, StateOk N g j c s → StateOk N g j c (advance (tiles g (low N)) k s)
  | 0, _, hs => hs
  | k + 1, s, hs => advance_sound hN hj hn k (step (tiles g (low N)) s) (step_sound hN hj hn hs)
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 9 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 279) has2
  Nat.lor m2 (Nat.land mu (Nat.xor M full2))
lemma pickMask_sub_M {N g : Nat} (s : Nat × Nat) {i : Nat}
    (h : Bit (pickMask g (tiles g (low N)) s) i) : Bit (tiles g (low N)) i := by
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 17 0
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
def reject3 (N g r0 r1 r2 r3 height code : Nat) (s : Nat × Nat) : Bool :=
  let z := collect (Nat.add height 1) code s
  let M0 := tiles g (low N)
  match Nat.ble z.size (Nat.shiftLeft 1 g) with
  | false => false
  | true =>
    let s0 := advance M0 r0 (Nat.land z.red M0, Nat.land z.blue M0)
    let M1 := tiles (Nat.add g 1) (low N)
    let s1 := advance M1 r1 (splitLanes g M0 s0)
    let M2 := tiles (Nat.add g 2) (low N)
    let s2 := advance M2 r2 (splitLanes (Nat.add g 1) M1 s1)
    let M3 := tiles (Nat.add g 3) (low N)
    let s3 := advance M3 r3 (splitLanes (Nat.add g 2) M2 s2)
    let clashes := Nat.land (Nat.land s3.1 s3.2) M3
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 560 z.size))
    let off0 := Nat.shiftLeft 560 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 560 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 560 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 9 clashes) active3) active3
def ClosedState (N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (560 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (560 * off))) (560 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 560 * (k + off) - 560 * off = 560 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 279) {g r0 r1 r2 r3 height code : Nat}
    {s : Nat × Nat} (hchk : reject3 N g r0 r1 r2 r3 height code s = true) :
    ClosedState N s := by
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
  let s0 := advance M0 r0 init0
  have hs0 : StateOk N g j0 c s0 := advance_sound hN hj0g hn r0 init0 hs0_init
  rcases hs0 with ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩
  obtain ⟨j1, hj1_eq, hj1g, hs1_init⟩ :=
    splitLanes_sound hN hj0g ⟨fr0', fb0', hm0r, hm0b, hl0r, hl0b⟩ hm0r hm0b hl0r hl0b
  let s1 := advance (tiles (g + 1) (low N)) r1 (splitLanes g M0 s0)
  have hs1 : StateOk N (g + 1) j1 c s1 := advance_sound hN hj1g hn r1 _ hs1_init
  rcases hs1 with ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩
  obtain ⟨j2, hj2_eq, hj2g, hs2_init⟩ :=
    splitLanes_sound hN hj1g ⟨fr1', fb1', hm1r, hm1b, hl1r, hl1b⟩ hm1r hm1b hl1r hl1b
  let s2 := advance (tiles (g + 2) (low N)) r2 (splitLanes (g + 1) (tiles (g + 1) (low N)) s1)
  have hs2 : StateOk N (g + 2) j2 c s2 := advance_sound hN hj2g hn r2 _ hs2_init
  rcases hs2 with ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩
  obtain ⟨j3, hj3_eq, hj3g, hs3_init⟩ :=
    splitLanes_sound hN hj2g ⟨fr2', fb2', hm2r, hm2b, hl2r, hl2b⟩ hm2r hm2b hl2r hl2b
  let s3 := advance (tiles (g + 3) (low N)) r3 (splitLanes (g + 2) (tiles (g + 2) (low N)) s2)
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
    (h1 : ClosedState N (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState N (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState N s := by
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
    (hk : reject3 279 g 3 2 2 5 h c s = true := by decide +kernel) : ClosedState 279 s :=
  reject3_sound (by decide) hk
lemma br {s : Nat × Nat} (p : Nat)
    (h1 : ClosedState 279 (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedState 279 (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) :
    ClosedState 279 s :=
  branch p h1 h2

/-- Closed for colourings with the prescribed cells `l` whose first `m` reflected pairs disagree. -/
def ClosedP (m : Nat) (l : List (Nat × Bool)) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal 279 c → (∀ q ∈ l, c q.1 = q.2) →
    (∀ j : Nat, j < m → c (128 + j) ≠ c (150 - j)) →
    Fact 279 c true 0 s.1 → Fact 279 c false 0 s.2 → False
lemma up {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (h : ClosedState 279 s) : ClosedP m l s :=
  fun c hn _ _ fr fb => h c hn fr fb
lemma vacT {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, true) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.2.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ _ fb
  have h1 : c p = true := hl _ hq
  have h2 : c p = false := fb p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma vacF {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (hq : (p, false) ∈ l := by decide) (hp : p < 279 := by decide)
    (hb : s.1.testBit p = true := by decide +kernel) : ClosedP m l s := by
  intro c _ hl _ fr _
  have h1 : c p = false := hl _ hq
  have h2 : c p = true := fr p hp (by simpa [AtBit, Bit] using hb)
  simp [h1] at h2
lemma one_bit {p x : Nat} (h : Bit (Nat.shiftLeft 1 p) x) : x = p := by
  obtain ⟨hle, hb1⟩ := bit_up.mp h
  have : x - p = 0 := by
    cases hd : x - p with
    | zero => rfl
    | succ m =>
      have hb1' : Nat.testBit 1 (m + 1) = true := by simpa [Bit, hd] using hb1
      simp [Nat.testBit_succ] at hb1'
  omega
lemma fact_bit {c : Nat → Bool} {v : Bool} {a p : Nat} (ha : Fact 279 c v 0 a) (hp : c p = v) :
    Fact 279 c v 0 (Nat.lor a (Nat.shiftLeft 1 p)) := by
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact ha x hx h
  · have hxp : x = p := one_bit (by simpa using h)
    rw [hxp]; exact hp
lemma pb {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (j : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (128 + j)), Nat.lor s.2 (Nat.shiftLeft 1 (150 - j))))
    (h2 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 (150 - j)), Nat.lor s.2 (Nat.shiftLeft 1 (128 + j))))
    (hj : j < m := by decide) : ClosedP m l s := by
  intro c hn hq hne fr fb
  have hd := hne j hj
  cases hl : c (128 + j) with
  | true =>
    have hr : c (150 - j) = false := by cases hr : c (150 - j) <;> simp_all
    exact h1 c hn hq hne (fact_bit fr hl) (fact_bit fb hr)
  | false =>
    have hr : c (150 - j) = true := by cases hr : c (150 - j) <;> simp_all
    exact h2 c hn hq hne (fact_bit fr hr) (fact_bit fb hl)
lemma brp {m : Nat} {l : List (Nat × Bool)} {s : Nat × Nat} (p : Nat)
    (h1 : ClosedP m l (Nat.lor s.1 (Nat.shiftLeft 1 p), s.2))
    (h2 : ClosedP m l (s.1, Nat.lor s.2 (Nat.shiftLeft 1 p))) : ClosedP m l s := by
  intro c hn hq hne fr fb
  cases hl : c p with
  | true => exact h1 c hn hq hne (fact_bit fr hl) fb
  | false => exact h2 c hn hq hne fr (fact_bit fb hl)
lemma fact_zero {c : Nat → Bool} {v : Bool} : Fact 279 c v 0 0 := by
  intro x _ h
  simp [AtBit, Bit] at h
lemma not_goal {c : Nat → Bool}
    (havoid : ∀ (b : Bool) (a d : ℕ), 0 < d → a + (if b then 2 else 16) * d < 279 →
      ¬ ∀ t : ℕ, t ≤ (if b then 2 else 16) → c (a + t * d) = b) : ¬ Goal 279 c := by
  rintro ⟨b, a, d, hd, hbd, hap⟩
  refine havoid b a d hd hbd fun t ht => hap ⟨t, ?_⟩ ht
  cases b <;> simp at ht <;> omega

/-- Root state for a red first agreement at pair `k` with `c 128` red. -/
def rootT (k : Nat) : Nat × Nat :=
  (Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 128)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)),
    Nat.lor 0 (Nat.shiftLeft 1 150))
/-- Root state for a blue first agreement at pair `k` with `c 128` red. -/
def rootF (k : Nat) : Nat × Nat :=
  (Nat.lor 0 (Nat.shiftLeft 1 128),
    Nat.lor (Nat.lor (Nat.lor 0 (Nat.shiftLeft 1 150)) (Nat.shiftLeft 1 (128 + k))) (Nat.shiftLeft 1 (150 - k)))
lemma right_blue {c : Nat → Bool} {k : Nat} (hk : 0 < k) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) : c 150 = false := by
  have h := hne 0 hk
  simp only [Nat.add_zero, Nat.sub_zero, h0] at h
  cases hr : c 150 <;> simp_all
lemma useT {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootT k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = true) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootT k).1 := by
    dsimp only [rootT]
    exact fact_bit (fact_bit (fact_bit fact_zero h0) hl) (hs ▸ hl)
  have f2 : Fact 279 c false 0 (rootT k).2 := by
    dsimp only [rootT]
    exact fact_bit fact_zero (right_blue hk h0 hne)
  exact hcl c hn hq hne f1 f2
lemma useF {k : Nat} {l : List (Nat × Bool)} (hk : 0 < k) (hcl : ClosedP k l (rootF k)) {c : Nat → Bool}
    (hq : ∀ q ∈ l, c q.1 = q.2)
    (hl : c (128 + k) = false) (hs : c (128 + k) = c (150 - k)) (h0 : c 128 = true)
    (hne : ∀ j : ℕ, j < k → c (128 + j) ≠ c (150 - j)) (hn : ¬ Goal 279 c) : False := by
  have f1 : Fact 279 c true 0 (rootF k).1 := by
    dsimp only [rootF]
    exact fact_bit fact_zero h0
  have f2 : Fact 279 c false 0 (rootF k).2 := by
    dsimp only [rootF]
    exact fact_bit (fact_bit (fact_bit fact_zero (right_blue hk h0 hne)) hl) (hs ▸ hl)
  exact hcl c hn hq hne f1 f2

set_option maxHeartbeats 0 in
theorem closedS : ClosedP 6 [(129, false)] (rootF 6) :=
(pb 1
(vacF 129)
(pb 2
(pb 3
(pb 4
(up (k 0 0 0x0))
(pb 5
(up (br 142
(k 0 0 0x0)
(br 151
(k 0 0 0x0)
(br 153
(br 108
(br 166
(k 9 39 0xeeab96d28e26c4085b1e632c1f9a727c23c1faba5a4e396316e0640987088b0e2314bc8a511e0cd1e42d8e712e1bc2e42f80319a294d597b1762dc4d89711ec094734a624c195d0cd674508d28bbad2894d689b30e2ecc48a52558b3c620c25cea8b718e2444d8433d2614fe9e335a5b4a38a138628e2dd5d4226a828e308b90daac96d1a22a43883f00a172c0963186624bb8a567c12a2243385f0b604c529c204c9cecf83f5643a8f516e26c4b8814dcaf2a602381f01a004790c3b020d35ac5185f03627c3d97b62cd19771bcf389b2a6126b19a713a6385b30651c078b73b605284903e1a43185b08209401b167080f18b1021dc668630be16c2080f04e7aa1541655cc28bb1f228e176d29aa1c23d4a38b701e10c5089f13a60c448810ea16c4aa6e57afe66c19801574bf8a90e21541c82500a624d99af0ae084bd89f08e6d4f49b9342174158111a658cb68d11721c2c098513a23cb48b712e1d4bf)
(br 163
(k 8 41 0x5f8b70e70cb0be0a4049ea0d51f47086d0ee034648b71521c4328d11821a4af13e1ad1e63045b8b503e22c008770ea5ec428590ae14c1c83339d373b26acb58384e7604354708791123443284f0523245b8910e218c1c8330562fccd574ca9731f203195e7c99a1d42b85309210c159e683cf99df2f61e4338cb40e3243886d0ca0d0ab279aba85cec9b135669ccd97f2d62d45485926e27c2544487d03a1c4368650be13424841062034e742a2fc5c93a2f4f082deacb3a13e2999b2e680c5cc158112de2d42c8f313ecc95305b8a31221ec2c8e15bc5f89f0aa39c21b222f4c09ab32a5ad6d)
(k 9 50 0x16a6989f08a0640981bc4781701e0155d2d26bcc73d4528f93726c4738c517e2f44b8cd15d31e59c7c8d51722943c86507270aa6734d29a133e66cc097b2e630c5d8b715e17c3845b8911122942de9b8cb1921ec1c8333cc31800a618579a108667c6083b7046a84919a4e9ef3ae744dc9a3326264178070062042d84f01e27cb98850c20d42984105a12627cb98850760746a8c116e2643084d08205c0789b18a639c92f22cc3cc698a11261841780f0b6134038c512e0d468899122064099bd54c708390662fc738bb674bd8c285b802e1240e8a304a27c498830860ec311822dc5288908a20c2483b03605c4fa6e26cc3166794f910264c3d9af0ee54c4285309b00a638d31964e80f1c20e4198bf1ce2641a801017c619c10e67a8b713216c2681a41582503a0640b8135dcf3274738cb17e0e41980f614ea9c96745d81505f0fa1c43586509a0940283d1b430a720c88368790e215c2082904a2140b87d00a70ade5e4ba95313e14d373065ec2d9691a658c32e18c1f82538432e12c0f81b00e20cbbade86c35a053ce774eb9c534a58c6589f02e24c4584f17e3144d89130d3930a10c146618d367c5b82dc24815196b7a0f3d6774eb8c93a664c6a87b0da104168af40a614bd89310a1dc2983b3cc1372bd772ae82cf39bb36e66cc197b2d63cc028d316e25c4287b05614c008770ba15c1c953066739675741a6334528991161f42483f026c796f5b559)))
(br 102
(br 119
(k 9 40 0xa915e014568c311607c5b96d1a228c2882b01a00c5f829ad22d2384d51060b758c3b8a310e1744287b1060dc168d10fe18c209022754d2ba734d599532663cba96f1923045e8b513e244268398ed01625ce695d1aa34404087ec382726c798a331c488870c60b1ad2359391da3445687b08206c048c529a29c4f84f02e5f8a554c179534ae8c9122224a98810ae14ce14dc15e2fc2c8571962143f8770c608445865302ae89d122205470472c65ccb7979096054079710da344b696b1c20d40fa314cb2d264cf39db1a262c648a71221c4358630860f5530270618aeab89b0863245f98e31e11c608458430720941b82f05604c0880f01601c0280351c5684d3542ba0f41b81739e2b4c1422734e59b5352694ca9530fa1747984b18e2042981d0811762443f87307a1e4c09b30ee3245289f0f64e9832e2384058d116e0ec0789c8d134a124f69d72e23544b8c9112574af1da077102eb9850660ac039c117e28cca953122ba83d83f8d504e01c2b8bb26c708c72de54d574dd59)
(k 9 41 0x9f0620c155c659c137e6dcd09912f659c5086504a5344686356414a2057931cb18871da34446841196084da99f15a22c418631aa16c698891221240ca9a061196578d3116134c0853564ca98f2ce2d4dc82acd313e26c2c84f356a3822c2182b02ac8aa60b58ab39e28c2b88b0860bd4d5e4dc9b134a684ca99331e5bcb696716a2442684963415eab88904e20c208690c615c188d31662ac5486b0b610c1d992708bd035af24dc218bd13a25c488210c75d4f39c537e6ecdc8c51822e41589f11218c0270a6aea0f1da1942d859384698c11722b4538a513a25c44869564c09851762dd392d205f06e0d40c81701601d3727217a0dc1985f2ae1c4328551a21444688904a5b4a38611821ac2d83b54cd89ab3425acb38c91622a45086308213ea68564428b515a14c01ade324cf94d0aa13c188c31520ac049a63462b4c695e10e34c618710810275a4af36e2b44882b354f50b589f54cd69a533e25c648af14226c0b2b484088b04a2243886d0d6164298410660c41681101ea682b354e69c70ee69c768a53024dc1523455d3021b54703c8550961242083d05676a721420940c87a9a2354ec9b32f65e49c8c90c608913a08c1081b02202c048033d4d313624434cb58c514a1c4508d519226c4887707a0ec19b1e5345f8af564f3))
(k 9 62 0x2141687f0961142182903e06c0780531d4d16a1660e4198a705a09400a8e54c739c2764288c9062ae8b91622b44186509206358d3933e0e712a094038690c617c2984507e0e41880d384d530a5d4b493518a3045d8b713a25c4783442f8311aa2b44287f2bcc88cb1161dc158488d13726cc658490820740d817172714da97d2e214c27821384bc8c95644e4f917a1ce2dc4c8850ee1941782518e05c274b92ce22c1c83316b30cef9bf3726c4d69ab34e324c898d30e5fcbc9711a22f4588ad1522343f86b09a2d4f309c86e55c738b511620c3b86d0c63442b85508e2140d9632ce3255327a13abe9d3396264b69a534266c6a85330225c0dcbc97502a2b43696d2d6144188f31ce3445388b10a20c3e8770c606c648d98beac8c31cf3726b4d584d35268cca8a30fe58c548f912e3244684567cf59b10ae8611ce6e4498d10b2004c117a1fc5c8951121a41298909a5e47987d1922343b84f2729a94d1350548c2ae9f73be73cd68ab112654a994d1ce2544688b0fe1dc31a8e47a1942675ce39bb30e5ecb98e118e12c1481d03205c098605570c5aba4f45744aa72714df8d12daa99690c4aba5a42985109658c149791f208c5c8ad11a1256b3365ecb98ae83105608c078651aa1241681f1a22e45689511a2243b87101201d470548dea69e75fc6580eeaeaf22e44e8951121c42f82d06a982ac99732a634bd96911a2b2135392c66242d4c795728e154068e1032024d4843b5e31c568d50865f46bd690be7bce78c900ea99875bc2744987f02a03c0387d0ce1345e84706a0bc108c903111e39c6584f18625c3f86b05a09c258c90a951c2643f87d0ee1bc2a81d274b7aba1563445188912a234169890025a99515a5d4565392bcf5)))
(br 118
(k 0 0 0x0)
(br 119
(k 0 0 0x0)
(br 105
(br 122
(k 9 66 0x61cbd83515223c4382962c08f62d5f19a2643c8231161f4338610aa11c1f83905207400823c4b82111221c3f8530ca16c2b84306a0a40e8190265c8870d615c248690b61342582d04a08c0e89d03205c0980562c7ca1542283d059f13ca774148830fe1dc2f83557cf58cb15e19c2383903612a1f41781b11616c1a8850fe11c2082d04a0a44e80331c6f43a85cdf99317613a33c568150f23341488709620c3f85307e0bc158270360f4b28d936d570a910a20c3b85f0860f49335a5cc06caca1742d8570aa1041882904a05c058050062745e83717664d5737e614cc97b19a2d4348a962d5d1566e4739a72ea3cc5b83383305e09c0484d19939a65c6c86f31a5a49e8f91121c43485b0aa10d6556c5bcc79852c628cae8e717620c348551722bc598a70e223c2598b624e48ada6a1b91c2264228850ea694209792d23642a84f04f1320cc458851061fc3a8690ce18c2288d0720d41481501e0059d58cc29351ce2ac4386c84d0f2ad8a75045fc448870f21942485a43c85109225c4484b03a6558b0d60640298113a5ec5d8f915e2653d0ee15c23cd93d63ccad8e705232c598ab1065bc1a813cb79b52b62e42584503a604d90f20d45d0baaba57c418772b65043284b05232c7c8bb0d61842a8493021141a8fa6e46648d0d938456833cb32be56c579b9335590519ad1fc6c89d0ea5742b97319e87cfe8c104e1acb49973ee75cd595b15220c4798f34632caf8b509e047aae31c0f99e63c0981b84b08604c438bd0c615c1f82902eaf9db37e6e4d19752822ac4984f62cd39891e61ce0db62d5f1e6334658bd0fe7c4d195b1161558702f81736c5c85e84533cf58cd1161f433db31962d448804e4798562d10999416774ab87734e64c3c8765b96bd0aa0f3c671c709871325649e97f1f2364668cb0960a40e819026c7ac609d01201d592c61341d9355bd53)
(k 8 41 0x17233c1a93d16e25c4585d126224428830fe1ac3285f0a20e41881221dc3a85f0b61442193ace8f33645988d1b62b42e4ab88b0e21ac33847072064e735a634c39791622a4268365651f25cc12636d530790fa5ec2e9612babe98934a5cc2aebca2e5bc6cac601f57d55d630ad0329e9c51ce5855f16616506a064098c71524f457c6396116212c169851465ec678630a61340f83ea2e09410afaab9db39a6fcd69a309e6a4d39891561ac2383e55f366664c49931225845897315618c2384291708e0ec1582900667aa62bc598d915715e2ac5184f066594b18530e21442684708a10c118151b2584148915758b01f48d62c569eb3aa39c638b30323654103c92a234438710321ac2082103e0740d88533a6046582900a614ae8f906a0957b4d9564e10732cc3e9c2794ef9bf36268c1695f35a6acd399b32e644c68c30825e4c59872ea5a4ad8a909a36c5f8b5172314608bd1762dc5889d12e224cd))
(br 124
(k 7 58 0x9d98a2cc3289b10a1fc3d8770b61642884d07e0af3cc12eabb162bc4988b04e5cc6d82513e05c6cc2b85308a05c4b8db04a27c49a6e56d5916e45cd19832f67bcf09d93626ac4185905a2d4a08bf15226c57cb79730ce09cad8bd17e24c4188b58c5987730cea9a7132594a98390660bc078016741a9ad37233c308550c316e2844d8850fe5043d87709a36d8d1c232c5d841)
(br 94
(k 4 13 0x2f6b095334e3045f8a912a24c11a7623c1f963)
(br 115
(k 5 18 0xaeab25dc4487b0ea1c42c85507e0e5570ae95713623c2b8550a60dd614ecad9532823cc6d877)
(k 9 54 0x18606301e0245784d0820b41481b02eb79eb3ba6fcd89ad35669c1d9872f2584ad95315226c498850ee1642e657c288850fe1ec3b8610660bc10aae56ca99631cf254af16620c3d8770ae0d41982700a2e6b78cb446174c195f0ce82cee9c10a2214299530720940088b3364ed591521a4e116a16f564b73b2ae9e13726d4d99af3022e444806e146a990257c9b8210ab9532c213c1c82b02a244a515e5945f83b31cf884286d0764ec4883905a0840a95d174619c22dc4b808a02d37076384c73d62dcc798310618c0f8418630aa0f41a82b1460956337e1a40a10d20ec1b81d02e04404b3a62c41853322855078655741fc0d81501e00c578a5306384bf8bf04ae09bf302654b08b90aab78de83d2c615557112ac99a504070aa659577302574248bf13610c1f99a1bc1d88b18b3c620c1d9813ba6e4ad8b955cc49690c22ae9d89d28225d8d0670cd58cdb1822ec30a1241e87b07622d532764dc5b8af0be56c4ec618bb16e16c7995936669c2ae1b55927654cd3b8232e2dc0487d09aea8c2ab62242dca9334a08990ea0a23049b8b7957182214f489911e104c48c30aa124b99832d256c678930f60bc0796307d0ee4a9d53726045d8331120e41a801564de832e4099ab28489c116a2cc4c8891061ec398550d218c16a8204a8b32745087306a0bc1680f002639ab3065bc2483906633cb289908a22d0484eb1a0ed536742de1041d82900218c4b88b0b62dcd89a133e6049d8bb15e2b6af99ad68e10c20816845d88b0f61dc3a861055cc34dc009e71c20b42b84b3b668c1c821af664c4285b052204658f304a196035753ba04d176579753ba26c1c83300208632c5b845305119a57cc6d8930b795737e3848f4465ec4983319639e268bb31c3d8b98272eeb1ab26b4d395b16a2a49d832c668930f61dc388650820fc1d82f05204d5915222d53574f5)))))))))))
(up (br 135
(br 156
(br 122
(br 105
(k 9 37 0x33c538a308e09c039a316f594fb9af0ae79ce29b335665cc78c11521844684908f2ca3dc248cf0720d40b8ab01e6a451857116185693926e4db9b532ac598115e24c42833c318570c213c2380b62c4d45d82915a1fc3884f1b2074058855bc3b8b7af682cee9d92ea26c498118ef1c212c0e81701e59c6c8290362cc4987f09e0e44287d0ee1c43085703204c31abe62462c5c8ad146264498770e618c2d83b05e23cc293a32c5782e85705208c0e80711a26c3084919e2bc1a87d0c60e4668e1665592f211a654b48852be0c46c8610a2074668bd0aa0d41982b18116a28c488890c2064b909e2b43884701a5755b04e9852f61c4c680719e2d4079792b6334658a912213aca8850fe16c0bade18c26aae31604c9a8708a713a0b44a88b0861cc378610820c41782731619a2243a85f0aa044c33fe4795b1b20b6794d183130a1fc3b84f03a194258290360ce498e10be0e11561d48f1822d42f84b0520740c81701e33def0c10921742783d0620a40e865036024708931321d42f84b134ad86088907a0743284f1522643a87109611c078bd86c2d4c38b30d613c2581d03205c608d927a07c70875765029e336e1842a86e59c654358610ae1542884f0861041381b1c233c6304789b03a11c148130663587083316a2cc5489d11a1bc2083d0620043494e224259671e4664668a912a244dc8710c6e184c8d91c230cb38b916a1c42a9d711e1e4f5b6681cf88b79572fe1842a84f0823844e9852b6074e19a719e764c48d956553)
(k 9 60 0x60457c9e8ed1026c4cc88d0ea4d9b936e6bccd99330a594558a333cab8af12a7bc3b5352ee1cc328792f661cac8b70f62a44e89912e0c5ab255d0aa0f3ea7c4ee9d93961ecde8990e654c4485d3aa6a45a9791661141c83502e004d696504e618852ba56ca58770c61343f849056054678910c20cc33c4a8930f61cc3885d086409811762bc4f4c38731521d41a89d19a2bcb937218669cc99bd3065fcb996f2a652c3a84915e284488851021cc3285d09a0e417827026294678953c4d90ad9b255c5e8ad0861045d8ab1460bcb288f11a21c3c86506a09c9a9ee05f0fa1ec2b8530920ac1081900ad689d05d0860141091e8850399b2e603cac9d93345a9c30310567883330cd789710218c2d84d16f2dcdb9b134a64cc49873025e4548852964f49a8f70fe2bc5589912a24c4888b0ee1d4378613bc1532d4c095f02e29c348312f61d4cb81916e1c4f186508e0346c8af30c102bc8ed16e1c4cf0ef0ca1441399d32c52847ab26e4e1))
(k 9 49 0x55c398650be15c2a84106a0bb9725b8d30ae6c95d2964d43c86d0c613c1cade804fa9ef3be1bce79b936e6d4d984135e67cc998930a5dcb99612963dc5f8b714e1ac278a113e25c458831021fc3d8770e61b4318610b615c2682d3bc5d862c2999115a5fcbd81f02a3dc5f8890e61ac338350061fc3043483b0720ac2b8550820dc17813196664bd8b51521fc398db52c15cb98a713e26c4b8730d619c3184f08208cb2aa65845ec2d8db15232c158c516e2d43581d15e10442aba1755655f3bcc19671762acad9c32ae2e45986d8b91660d4578a71221f42e95f14654cd319e2945cc2783d06e7885d4ae96515e1c45e8b72c25645f86b2f6bb9b22b2584658af0825fcad8ab2ce55c678bb1722cc2e8d91522c452b026687443282500aa58832b630c5189f0d654cfe9f138a6c4cf9913065cc788032c2664628a93b4bc84a8b90222b42083b13607c048631b270cdc8d317e2deae97d12623c0f2604ee9d73826844c9722c4c28af14e1b4278471422142288d33a6346c84d2ba1c4318390361e5162254428610a60e41487d0ee1942f85b092bb96714e75c8f3da73c6689102d40980f574488655dc6697b2e62c42f9672be33c4584b0763b4698a7126635610bf0c617c2d84506626d533be7255733e60c5585e55733e6a4c59832fe5ec5a8ef2c257c768cf14e22c3886b096364668931222f22d4e79cd38e6acd49a73461acc298b30616cbd8ef1b2334b08912bec0a962dc1427baf27650597f3d6124e789534a07c3baee7a4f39cb38e70c5895f0761e5069e33ae12c768b510a5ec678d911634c4989118d584dd9533722a6ca9ed3be724cb8a556c3765597b11e154288310560a47797d26a1d44287d0c21741d83303a36432ecc98e5cc5b95f0c611cb08438850c614c238cd34c1b4711163dd0e9532de26c2780713515a0a4558af45a6bc5298310a1347b94b2b60b4039bf0c71863895379c365a5564e1))
(br 158
(br 122
(br 118
(k 0 0 0x0)
(br 108
(k 8 32 0xbb84303a0542683d22c5789712620c3f87307609c0a8c62ecb2aba172bd9e138a6e4da9b332e6545285504905203452879045326594a98cf10a1c434851032b196309a12402b8626d149dd35e0a4c19771722dc498830b612c2383f04e3dc5dabaac9ab31e534978f1097972534e09b536268cce9932ca29c3586309e10c1a89f08509e1242383502aae84d60433caf89d1021e4398711e21842e82f04ea585b94b2ee2240b87908627c4d89104620c3285f0a2104148051a515e24c3b8530363049d41e644c69651921841a9d915d2be60cbb8432c6154ad94b12e0a44f8830f60f40f40c96e244349aa1aa32460b6a534354459b93c569)
(k 9 53 0x58d6d5c4488750e218c268470620b40283055f1466656935e4bc508830fa14b2e5353ba08f0a212c2484302e03d690a92f4ff9dd37a744e69cb3866bcd6993322444c68b31321842383d02a5949a86b19e2bc2784e8b53323bc658b714e1fc4d96a1d43282102a0440780d2be01c1865a8290ea54a2b34261cbd84305a14457b126c4229d9093594c999116618c2d8470b919e32c578930fe1dc2595905a0a40a97a6dc428615741760a4564c69110562dc5484d5bcc33ba2cc2d87737a6dcd699b1ee64cc38b52b632c488850c21240c9820bfb165bc4586308eae98744285508a0f40e7ac259e73b2714dc9b53666acc897d2ce4d41689d12a24c2f8492c663cad8612b22355332a534d3102062cb184702e0343185b08aa98255990ca18c289ed2d2024e78a70ea16c2283f01a47aba7c4f39ab19e1241a8c138a32cd998f15e6d41e40d80900e014b9372684ca95929a6982d1622844f8810d216a789925dc4b87b024d4b3826d4c88c313e1145b8c68550921141c83504a06c0a81157d693fa774e89cd39670cd79ad34e54c5089908215f02a1de2ac0b8a706a12c158670820f41c83302a0345c80f34d890427543c81d1e2874b18c90c2ae82ac5b88b5744a9c91266d42581d182854c187719656c678a73ca2341982eeae88d0ce17c2193a2acbd8af12e1942584d0562540e9c336a05c079a930627cad8cf05232c538a10820cd991725b4b29531921141c83502aac8810cc8a712620c3484b0220355d14233c288b912a1942283906a0cc1582902e05407827400869624913ca714da9b33566a4cb98f2fa3245888d1021340ea226e4ca94d25e6a8a5)))
(k 8 53 0x5a4ae859019e3e98621c4185b09e124ae95329611c648a31822c44a8770e608c4e95201690a5c8d901e19c3c87716a5ec4e95b32228c4187309e4d98305e09c09b14265b1e469cb30e20430856c1f8112dc678b513210c4988d10e1d42083b3dc5688f0a58490860bc138155dcdb0d911a2143a86d2bc5f8d51a630252ac66dcc496517618c0b92dcc48cf13219c2f83f0ae1242083b364ae86b0c61740c8d514a22c0596f1762ac3b87533a64c568a713e24c46835062594b38d33825c4b693514621c3685909eac91104e98117a1962bc6aa226041997b10e4d44d84d1b62ac3a80d2be2f46597115e28c4f8692d2aeb3a85cdc9b331e5347896115210458cec9d739e714e19b93666c4d19a11521d40b99731e1ec398af3563c45889f29ad79866dcca99330e18c3084930652c3b85b1ee2944b8851021fcef02844287b0f21cc2088f0e21b4318610ae13c2683b08e0d40f80f002b186b604ed))
(br 154
(k 9 52 0x11a1342583105211a1b43484b0ae11cf5126584ee9d337a6dcc388b1a62c45e8ad0c33b47b8bf18f1922c45683d1021c43486506a04ce113a0e10079a67a96b1061c41a95711a3c55d2c281cf89ed3d678ce79cd38e6f4dc9b5366344608891026acca98f30a59c4b8ed1622b452895122a992f05dd995c4ae8ef18a2f4559792ce2cc4e89732a4bc638ad11a1ee604c28b388f10a2047b8ef0c2064f125eb698b5bc55cca98d2f65dc978970f632c578ab0da224c59895d4cf98301d4369e25e505a033de7b4ec9c730a57cbd9570f2184708bd12a7a82eeae9a330a29c2d97f2de4bcaf9571622b4528870d6194e119e36d109b517a25c3b8410ab3b4c497b1762cc2ba689e2c08812ea3144f89d342a58b70204af1ee11c1e8113d43365484082d04a054f50ca1346489f3b27345f8a32ae2343586303aae8db36a694b095325e3bc5689d12e31476a9a1ea5e8670aa1141081d34c6494d2e65b4b38cb09e2fc5d8b71662844687b0923dca589f12e20c3886b09a0e41a82b02e054078051a26a4c097b2e233c40833031c95284e110a15e6099530a58559)
(br 202
(k 0 0 0x0)
(br 151
(k 8 49 0x548ad1061c43195b08609c6698133cc38f731e1fca98f53ee5ecb28bf1662744c89712a1bc288ad8750d618c7dcd888b09211c6798717e10cb38c9356644a989d1321d43886b0c21756118624c2f9691ea1523344c8790e21842882f04e604ce9e2014d90f735459c2896118a2fc5689d13218c4481f02e2144a86f09a204ed58cb69c53826fcdb9a334266ccb9791762ac5389f2fa3444884708603c5785f11a2b4548952d23043f8f70c65fcb788f10e19d632222cc4b89d1da29c3587109e09c032d4d364e1584569690d618d8136e5dcc98bd156172b69c134265cb28bb13e0b91121c43686308e04426cd90c2b08c113a23c09b365613dcb299f17a2b40b35dcd915621c418670be12417ad217619cf1334534708d51da01c688c117a2344086115f15a264168a312e21c418670ae04419e60acabc9110e114e2844c8970f61e43785306209c059ee694bd8b513a23c399eaa596b)
(br 165
(br 122
(k 9 55 0xa712e22c4186f05e5bcb69652223346086d08e2f4588ad146274338271562345b4539aa0b915a14c1784708601c2e8fe29c4686509a0cc139c211a0cd19220c3886102617c2c97508206c058b55b4cb9a302a5e505a033d2764e99cb36a64c5288110a604ab8c11421f4588950ea0c42cc608b514a1d4388610be15c2083b05206c0388157cf108d3442c6a998934a66ccc99330659cab8d51a23045782f364d791115a16a364e133cbd88f0e61850fe1f43d8650c2164338570961241591ab49e26b4de9b934a264428513025f4ba9630ea574608b114a2844a8710de0941181902a17c4d9d3396594408130162a44e8970a6364709ee17915a2544982f0222344387d0ae13c1281d594ed03041b81762cce9852fa5e4ac8f71421dc3985f0ba27425c4e8870be074bd16a26cab15a1f40ba25c4a87d0d25599270ca68a510a1fc2b821422956709eb35658c338610aa11c1882b016045807002558b111a214338610aa11c15817344a333e66c768812ea1441fc1b8c908a1041a82f0460440599a57c278330af32cef)
(br 112
(k 9 48 0x2ee33a55cb79961342383305604c44b4a1945dd813b2cc9e53626b4a99ab3463b4208c916a834f39d12ce57ca68ad31a724c497d16224c458750de2e4bc8c50d213c4a8990db0c20ec3e8b186b0be13c56c35b02a68b50ea6c8222ac99a32cb395f2c63b45684129a3145c89912622c3a86f0d213c16ada181364a9183023c3d9565788b0fa1642b84f08231d059e733656c2e8550760cc188130160046d8cb2be0e59d2c25f45481fc6381916a13c2388f0e61c41c82b03e0547b89512221c358430625ed771773bc0ba58c778750d213c0e8470625f46881910a1c42884d07a09c0f95f5dcdb39633c5f42884d04e2d40a88b31a864c98a7316684ac86b1a218c57b1268c33d9b6040de4d8c51aa1ec1c85b01601cbb81310e11c689672be3dc5a88f0e612c1f86c88d09e12c088bb9ee6dcd181b192674b395f112564a68850e21342182d04e6daae1aa28430828c03996214b92a623c268c194d2fa5ec098b90fa56c4c9530fe14cbc8931021044385f2ce558658a731c1723240c8850da5498d08e31c3184b0861041782d04e01c558710a2134db4455d)
(k 9 69 0x4e8c15dcdc89933e5344085508e0c45d9633962b45389705602cd52c2144638b90de19d592bcf39db3626b4679ab34e66cad8930760e4ab88b32e5d4b796716626c4287f0be1742c83302636c2b8c516a172774dd9b135e6b4cd96f0da594459570623444a86b08e044608c516a0bc6a8a70c609cd91da57ca98b101b99e2845a95d182144518991261ec3c8770a60ec33c58b027ecb795315a274478730c20cc0faa69b2788659590d6529a331a016410813022014ef674194cb2a62e4488712ae21c678db2ca3656935e69c1deb488735a2d4528311b233c6d9cd34e5bcaeac67440bd0ce3545c8810ae2a418a6d84307e0bc6a9b2bba2142a77ccd8233da614b095b19e29c4bad22b45b5573d268cf38b510a0c4b2a053ee76ca69d139a70cd68a516958cd79a73dce58a104f99e07215c5d8b514e25c1485d06a04c0880b0fe1c4358690c610c1d82f04e32c679b20c45dc598970c62ac568a110e2143985b0ae1342183105e06c0396505a09cae9b672c588b494d10e1cc6d8b514a1ac319613bd810488810f21cc3683905603c2b8690a654cb794d1a221c3f86b06a18cef15e33c5d8ab1aa584658b3172214ab8d956476854c5089d0821e4348390225ca226684f)))
(br 177
(k 9 47 0x1590fa2143b86f0b61342583906eae86255d16107d0b9152c48815741f511085564ab8b08690860ec138b91021f43881f2d61341a82554cd90af0b654c258a511a1fc4086909210c518a111e21c3c85d09e60c910ca708b115a6e403998e70b4e5acc186115e22c518770d219c3182b01a63c358bf0fe5fc56887030daf0a60e41981b03204c058050066c972794e69852b655c4b85f0b6104beb025b43a9650c509ab48b30c507b365019ef3da79cd796d17e5acad8ad10a2044a87909e334328b12ca55c468698530862c4b2897354f706cb1a5942e9af32e63cb996b2b62043095910a444778cd2da55c7b8ad14a2e4468791622a6b481e88f0e622d812fa7a8548b913a224428810b20bced0b30139866c8990ee79cd985d06e094c19732d65a4118ad07656c588a30e65c4438850c61841c81c42e85709e1142183d0620a46a811016c496907e09c0396d192184098c533cab80849700607c1c4128fe98a679ed2e21941d41085f13a658c92ba3d5019d73060ecad8ad11e234428790ee1cc3185b07208ca930e2042ccb485f2f656c5688f0e60ecc399a1461d43986f0ca1842f85d0a210c2083b3dc2a44d9d730e5f4b08732b63dc1d8cb1622b44787705e09c6298e2ae2841d89113a3dc7a89b0e60b40295b08232cf89ed35a61c438852a61e4b08af1921842884b05e10c0ba678a51220d4438790e60ecc516209c5ac8d19a2b45189911e5c89b06e084018250aa01cc68350b2054a90672e512a1d4067c4ce95b0ca16c2182d19220c309d719a61c3998315a2744c87b0a207c0b8850f20ec4086309a09ced1691321e4328531422a45285d14621c3b9533bcf1)
(k 8 48 0xde1342583d0760e417825032044cf5c4ac953132244888e11b634c5f8b115a2944e88b12a2342e98d19e1845d8550960c40c80d3d4be96b1561d45186b0fe18c168292ae5e46d8c717e2bc378650a988916625c488750e219c248210e6618b68bb3d4b99b52a4409a133a2c4b884d3aa2dc4e8950d90fe154268415656935e594ad8a102da6789912e24c3c8510623b43686909a0e41788f3c5571b634c638bf16e2ac4a861604d69a72c22ae0b3b42d38ef0da1fc2698130e5c43485cb068a4e89b13466344397d19216ce114656cb09691e21662be1e43097b3ce5cc409712d22ac5188f05e09c6a8ef3c4888b712a2144182156739a71cd88970de1ac23c428810f61ac2684957cd79a31061fc55b4e1522bc0c86b0c616c268476a4f08548cf13e25c358650c60142e85109a12c5584305abe8172d39b2164778a3142264438850ee16c26ab27a9652a63155d))))))))
(br 136
(k 0 0 0x0)
(br 123
(br 156
(br 172
(k 9 48 0xc70f61e4338730ae0e40b9370d618c2a84f15a4d99a064568a70f61d43886b0820e43183886d55cd2a2d3da614c093d146224338650be15c2883110a09b15a0c41781d032678a30820e4d332225c4184f1de6d82349b86b0ca18c27936489d73124d44988b2de060b16274568770be0656930258cc48bb1362142787f0336449de608ad0321241a82910a1dc2b84f0826787b06d26a6da0f34e20417a6db3e1f42de144089853065d4678bb16626cb195b15a27c4187f0e2135690da4dc4283133417269aae7a82b6d998a4d4a51f20cface4d45289b2b625c3185f09e064db4ec2843188d0da5786986b09e1341c8b993b1662bc528830fa1ec338bf0ae13ccd3cc1656f44dccd13224c348312761241ab2e0b72e45789310a1dc2f84b0720c4b3b4a3d4278cf1121d42086684f096124218410760c42dd9719e1dd9d0ae32e27c0d8cf17e15c1ca7a19c2fc6293b1721a41c8356242f47c8bf1321d43886b09e11c1c8210326995d3642e4208230023020d53d0cd03205d5d2fa06d4f4be93b1722bcaeb12834f69e716704286d0b60d4208630d61942f8512bc6687d04a014334d90b20ed770db07e0c4128a10ca1640e8a519a06c9b8ab0cedf9c91816241dcb3aae4ec7a8f613670c3e8710d619c129970ca13c03d4dc8155c9d88b1ea1041f8d31562e41b41f83b04a0840f81b4f45691a0fe284338650c605c2a82b03e0740d80107d3146c93b2c256c9a85108a084698710d911a1642985109210c2083b04e0941081f00a9e8853e4e1)
(br 165
(k 8 35 0x3141f82d03604c2d9b21b619e624bc9611321d43584d04e6cac67143c4679de68cab9351f22ac4584f055624be81cd3d5bcad9ed3364d47cb02885059fd3be774eb9c936e664c18c511a214408410d95e5009fb3463345386d0db584ab9c21d12ae364508830f21d4138191321541e8810da16c2083705eb787b09e5dce49c334e3c45289315e0d90ba1141a8ad2e5890cf1b2264169651021ec3883519a3045e8850f2194308530620bd831891b229c4284f1021e4388650c20e4c19c24d4f5)
(br 171
(k 8 37 0xad03a05c0388727d3b11a11a0fc1c837016d2a0f1af4d4bf8190260de28c2a83b03204c01ac613cc53364dc7c9b66144287d32e33cb78b112622c2f8f51e22ba364b78731f231c5f89316229cd311eae84d0920695dc5cac2604588910aa1f4b7a0d3ee7b4f49e7396724e19bb3726d4cb9371f222c3b84b1ea0fc5689303f4ec2e4bc9a126e09cda88b30265cb78b11261f42c83f07d2ba6399d5f4b386057d33c1f45680319a2440588d2f21c4228c734ce1)
(k 9 50 0x7a8182234358670ba13c2583f176125dd5dd6313e2a4e29a33225a4798f114e1e43282dc21b5a3141c83508d016bb97e2ac45a0d3f67dcf69e93ce78ce59c938e6dcce98b12661cb98f514e1f42d8590a613c258450860fc109c2274438790ee1941723845186d0ca25cc599d3265cc6c8870e2cf86b0c613c1c81936c11a0940e81709a07c9b1c215c2583f17e77a760e11026c8a90ba1045d89d12e2344488710a1e4328550a6b7818d8933c62cd30778315dcc398333e22c11973072594b18f51e60cc788d91762e44b99a18b625372ea2ba1142180711e1e42b83f07608cc0851ade7a4678770d90fa1e43b85b08a0fc118cf63ccb8b09b30966643b8cf655069f73964dc4589b8412bac485bc2884f07a0bc0d813364709654427dcf39cb3864dc588cf11608ccd3da724b48d317625c4486716f17e18a23465ca110e7089114a13c2e4d69751f22143585503e1342381727a2b43288d1061ec388230da0e40793733a3043385f32e25c278c70fa16c298b71624d89e8670ae0bc31ce133c4481cc588650be15c2884f26ccd17634cb484283305e05cf158c9a81220f41586ab382ec5597914a21c3197228c4686d09a11c258391362240b8b26a4ca86b0fa7f4f69d739a6e43a836cb919a2f45287313220c2a8790da2ec4f8971162243e8751b21a4338c10c216ca145671c5687109e156234b187503a5dcae8850ca0e41a8cd17a05c408790da184278431822ed6f3ce5a43d82b5890f61e4328610b212c1f835062044f10bd1022343d8754d4b29370cd41a7b4f49e73ba764eb9bb3726cccd87b06619a0d4f111a63cb496517a4dd9d3d42c25a4cd8890ce65cb996726a3d445b1e2ec5b8b115a0744f87f0fa70c2f85b09e10c047abacc8690ca1141181d0320bcdb1b20545e8b115a2944b8910fa19c2db3e3c43da76ad9b5))))
(br 165
(br 122
(br 172
(k 7 29 0x5d80b5bcbd87934cd394d1262143f82f97a4d8ad0ce0bc5584112604c438830ae0d44299e624b187509e0845a4b31a2284408b28850e658c418810f61d4378370be284278450826d8354c119a5ec3a8670c217c1983101630223c3a86f0aa5d4d31a213a6d8be8fe744e598926a204ef1c22941661842083b2e46087b1a2334d9)
(k 9 43 0x17f1061ec2d956174488852b62ec132beade1cda944e7cce89672ae284328450264b54f4aeb32274e28f135a5d4678ad05a01c1b11a22b4538930f21cc1881d34d6525e694b90db19e5943d8710d609c789b20b22ca0e44699e204b197713a25c778bb8af13a34c3788b0d21dd3541e82f0165945087d0f60c46d88b10a17c2e8510ae0245a8e13bc594cf574364708a913a2343d86f4bcb7af2182234268810ba15c78a6a7f4fd8890354978ef0a62ac5388b0fe7896d27a474708db12e2544185d0b20b2c0a9a68cc997710e1a62644187d0b61341281d00e1ec6c8a109e09c4e89b1de2ec578a712e2344486d2d4bc8b130a16a1b40686915a1342384500ab2975069afe23a3846d87508e0342e86d9b23444199e594c385a9deae9c50294d10fe4bc3b87d0e21b42b82d03a064f14d5890b183738668cc18d109e2c44381f0b62c60ac9b07a08e15c2183b06207c4a8d11a310e1c41881f0fec49e27dc59d973b259441b9e1c43085d08209c008f11060446886d0b612cbf85709e0fc1e83102602c5682f55ccf40671cbd97715225c538790e614c1a85c88f02a15c2785b07a06c39b162a589442855079f33e27acd19792fa55c418790c61842f8bb42271d0587716287cf697b2b6b787b0d512e1fc3886d0a6578304cf0e66c82b82f03e02c679630be7e4ec9d338e60c6a8d109e2b44180917623c3d86f06e594db0af0ae1041d82f02233ce99fd3c26ccec9651a220c3785f08e0fc1a80b07706a0cc1781701e02cdb0430260440591e0d51521fc208af0aebb9ff2acfc9f730a0e61dc5782f10e19c308510660c40585f3361542782b12eb788b3bd69))
(br 142
(k 9 52 0xa68310560640880b5a437e6295e33c5a8710b212c1d97f0de1b4338650660840c8131a6b4aae22426c9331661cc193d07e3cc5a45a55936a61cb394727a0fc5697a764d53826b4d3883142624ba8f91662a45288d10e2143f85f2ca2ca354288a70fa2744187905e294a38730ba15c1b8bf9771126746a81929a31c5d9af55cd68a131225cdb0182679611e62ec1986305e29c4b85d0ae1e43a8730a613c1b81d0de6989f1061ec2682704a5b4c49832b65f4a685b36d8105396a33c568a10c22a4b6a21416804fe9fb3ca784ef9dd3ae6dcd098525e5346d8d518a2e4468730ca18c2383f03e2244086d0d2134228410deb127ecf69e511677cee9d736e6b4d39a53423542882d00e2245c88d1021b42684118aae9c218e32eb2869302274e297728e2d42e46286304e2bccc9d72ae22436843574604594f29c335222cad9df3ae724db8f30da0c4068e129a638b93ba7153d4163e440813e3189b12622c3a8690ca12c1f833032034cb97231c139851a60a904e06c048070022e8710d61a42d84f05e67a0f0d314e22c418772ca1e4398570aa13c178650bab7a152b6b4808a578bd32e64c0c8750aa629852c656cab8c112e2243686b0ba10c1d85719e36c5a8930ca0fc108c49a669c418b4a7a384fe9f93b661ce69af142264248411570820a55d28e334d50af35e69cc981b3025d4ae94d2ae2143b86d0ca15c598630620142f84304e0e195e0342484300a36c698c11321d42e85709611c3b8410760e41b8210360640998abf98514a2844988917f26ccd88309b33c574418750be0fc6386b0d21547f564d9)
(br 112
(k 8 41 0x181057b4aab92f3c2765993ce794e89bb3626b4d59872ce34c1d8b115a09331c688d310a0eccd9832b655ca392f19e12604c6792f58510a0b4027f4fd9df3ba75c6a8c511a2043696a5342d4428810e61b43286308e1141f81f2a419e4d45896a55d10a0b4027f4fd9e13be774eb9a133261ca68db1aa314468730ca18c2383f03e22436845634db8690823361a42b9892c21c455cad88b1a61ac478030ba0a41ecbf82d172174b517d2c21bcb195926a04c778d118e20c3885109e00c2684b05e0b41381500e678cd3da685815741ec1e4308434bc0fd7f3165ecb39791321f41c94703a04c038c186b0ae154278390420640880d016978b544a875039fd3f27dcfa9db3b274cd988b1060cd61097ac2b793d1260fe5c8b382f04e094098030e2679661bc33cd51f21723547c86b14e2643c8530e65bcd31630a213c1383f02e972204cf36cd9)
(br 102
(k 9 52 0x3bd811b659c4886d0b21542683905e3541381904d81b60d6918e234cea0b18ab69970ae30a2f4529cd0aa06c5484d55c5082bcb91aa29c0c85eac2845069e336a774db9af33a634ba95d1422344087b0da1ac2684704e3bc068715945c85109610c2283f0560940880d1e60d40f8d13e27bce999b3025d4568a909a0bc628c110e17c2083906604c6d8638790aa1cc3484d08e0fc1a82f10604c0880b3bd0f87f1e2b49db3a21a22cc188a914e1fc36b3256c2b86aaae284d69a730e29442aee09f32e2e43e8570860e40d84db0251c3c83f1061241b8135dc6a9c335e69cab94d14225c1d8db4527b4e89cb34661c678a52c222c428313640db1360ad9d2ba6644186530a60c198b32c656c2894d17622c3bc059aa2b43fad228507a053a26bcb08a510a0c43146888b10a33c598ad0e21942883b062638b90ae142bd86d0d11760c4698c112e2344286b0d20a4598db10e18c2196959407d36d7f14220c3883906e06c0c81306933c2396f3a617c458af2f6ab8578db04a07c0582fe2d8971161f43585702e6287906a4f9cb34e614ad8332de0e4678d5112214418650be0fc1881336559)
(k 8 39 0x598ba6c8c50c512e0445d83f15a22443867694f693d11a2142de2143c829364d317707e04c088b30fe14c5e85f10a25c1d8b113224c438831b6b28650832decb86082d9b25a4099631f229c4b8830f217c299892fa0fc0d8428730be1741b82b02a3645e8bb96960456afe13ab78df8bb0be664238ab12e22c3784b2ee10c534a382cdc32ba3e4608a712e10c159b27acde97f2ea629f13a26144486a8c73025d43885129a58c4788b11220c2f82f2c23e58909f0dfb866285f0aa10cb18f905e3f8b491a0fc188a68a1116194069631021041881d02e02cef15a0c5354cf1264d44389a8750de1942f84103a06c069a2214af5641fc2b82e4bd9612b634c158b30a20e4be8ad126214368710b204cc1564b293525e3cc4587b00ab681e4429b22ea578f903225c6d8d119e2844983b0720cc428830ca11c1f83506204c029b22b4358ef1762243385f0ba1642bab23c45888d0e25298d)))))
(br 151
(k 0 0 0x0)
(br 171
(br 154
(k 6 32 0x584e12f65bcb58351e22bc4988b1020c4069c24ec6885907e2ec578930d23c44e8991161dca93fa76cb399531e2440e8d319e2f4468550e25342da5a9f2564ba8b1)
(br 155
(k 8 44 0x2765f9361c32fc3982b09a2f42784703604c5385705a02c56b4a33509995142064b29b65ac3497b0f63445786d8cf15a2443d87109a0fc1a83105e0b40b81101604cd507922c588f13a65bc7c8b50c71711221fc3d86b0d217424a3a2fa2343d86d0d61640880d564ca8b519e2c450946628f51120bf09a0e4188190470f205c039b61a42e98a70cdd9911622b4488891e23d4c097519e294508851065d82ea4eccd31a00cbe95b0ba534688a71b23545e89902e2343a86f0c610cdb376644588851e23d44a9811f22259712614c17918a1b41c8313651d3227ece99cd38e6ecbe8f51762544087b0f2574ca8752de58c7c8d1162224b88a12a429a6c97d0b61526ecbd9d73aa68cce96f1ea224228bc84715e0740b83d18a29c4984d07e6440dae26846a8710a9364b5959574dc99515a194564058ad1aa1c41e8690aa0d41794d03a3146c9732de344588af334e1)
(br 157
(k 9 46 0x2ba0c44085d0420c5584a686cd795b4668770920fc0980b63c5f4a909e1bd0b9fb3621acb39595a5138a12ba10cdb43e864f99e738e6ecbd96516a22c1381d02e1592fa1f42a87b0d61741580b31433e62a1942e71c5096535e7dc4c86f1af574db3d26c4c29810692a45a8632f62da5ec4087b0e61c43185b0a212cf514e2149f015c9f314d93362c44985f0320e613c1c81d0320dc0186c9cf41e7ccf69ab0623e40a84b17a2c4508610420440285daf62b4418710712c20bca694715a20c4587b0ea12c2383b03e0ac0aada66cc79aa84c07a6a9ab33e604b391d15a2141f8350620bc0b8110166687f12604c518d13762a45297e0448652e46a96115a4d89342676cdd9af3563e46885506a0c41781302217e3644888d0b2074a32ce2c43b85b0860fc1380b384604418b92da19c2f96109a06c098b106e0cc0c9e20b08b916a2444485f03a5f8a112a20c2a9362c4568710d63444f89d11a1f43c8770b610c1f8350620bc1381302202c09d5a46089b0fa10c2d8010563c41097b30a3344c8770ca13ce18b111617cbb1bf5b4258b513e17e498e13e663cd5376294574584d915a20c5288d0da194a310e14caf)
(k 9 34 0xcc3b8710d21242382b04e6a93624c438851061fc338530860d41882f026044058365612fa3d4688a911a1dc0985dc3a87340a2243b84f0820bc0591e07468aba6ece115a5d43c83f010c0c817016ae9721c204cb28d509e2b4548a512a1ec358693140795e4c511a214388690ce12421961182294508951121b432a3a3d4584568a50da154be8990ca224669cd152b69b60e126c258a513e2244187b0261c43484f0820f40f81b02e3541f8470d6bd84d80b0cd11214c0995d04e2a4e13aa3445889311e3d45687713e1f43585b08306e0acd510e1e41f95e3c421c23478b665ec6d83b04e2b2165665b32c20f2e393617d2da479c704e096629e53be774d895b09a3c45a8beaf26acc78952e22c59f34c34a6c85e4498830de1641e83305a015691a2264328430826a86ab1a63cb695b10e5f4a39810cf57413e33a0f4528850f21c42383f06e0c40999a1f4378515b4548d313a134408588a91321f43886b0c21742d84707e0f41b815016b18933c54d))))
(br 157
(br 119
(k 8 44 0x2742c83905abb84b05e02cc296500227c4187716a7b4ee9cd34e644a683b112174398a70ae29a0fc1a82d03a05c0a80f4745dcd085105627cd684f33a644be96d2ca5349e88306a0cc428c11321dc3a84b07e05cdb3fe5649a82a4508890f61cc3486309611c1f84505e0b4ab3846688b12666cb18670be2f216a194228c11b15a45ea192fa0cd773fe7b4f29a1322564c094d0fe1bc5488710a19c268610f115266935024aee5f4c49cd2b2534708990ae2dc438770ea19c2f84b03e6d93625c09a5f8630aa5841087b0b61cc4f88f10e1dc338650b20dc079bf0a60ec14705a05cb5302708bd0c60bc6088710a1cc3295636cd58f52b24d478a6e34458c23caf17e6acb585908e04d9f)
(k 9 65 0x5b44b88b1021ec3c84f09205435222c1b81d01a57899314539cb322004ac8651a926c0983f4427d4b19dd2b64f42c8b512e24c448670660bc7a83d46082d27c499593626acc882f2d658c3483d06e06c3d83f2ce20cdb8d108e04c01b3e17cd383919f35e6ac689b12ca2f4538831021948f05b5b4278b72ecd53020348013557b2da21c1c99a7fcdd98b28e2844287f0ea1c43785109a0ec0c84f87b0726c8669c266c2984b0a38951161cc2583704e01cd901340588a044d908e1ec2183f06e00c1cc1581902a04c01bca87cdd8a73da78cc99e1342564ce97d0ee154478458f251c5a98a17a3f9910b5234498172c0b1654827cb905a17d0860d41e80706e0940580511627cc513225c0889310617c2282d354c89470fe194269e20f20b41381f03204c018d511a6696d16e82ccd8850d6344d395b26e4d44386709e0e4199e618961c408204e691e2a46c83f08609c0e84d02601a91e628d132662c3384b1aa1c42d85109a0bc139811b2c4b3e6442783c96e7b44286505a09b1a2cfa6a3850d9b72da594b08a70c6064db0b905e05c078cc96139e6a4c697d09e0bd9333656c2742596b67d0f9652c60e781b69c1989f11219c1d82f5ecbe8032b21949a91d14e2743d8b90e61540f83381702202c038495acb289711e56cb183f15e9b83191617a1542784d07e0d40b813016499bb06711e67cdd99111260cbe89335e5944a96116e1bc2a84f07e0bd473560c42f2b0937015d9f4dc0b847112584e12da25c4585b4e113a25c4487b0ca24d470b50c21ec3983b03e1a42f84705e09c0b80d0261357d396674a308511a1d42684705e2756708b23a1840896312e5845385f0ba15c4087b0720bc0a8c506605c668b50265d8d103981301e6a84699a2a4518850fe1bc269373ccbf))
(br 158
(k 9 61 0x1611ec1288b0a62bc1181d0362d40686d0d61a4188511aa0844d8430124dc6d8d3624678930f212c1d839052d68675891a64dd6b3da6c9e73c2754409d136251c778ab11e2343a8552e24d44387705a87109a11d8931a34c2283905a054c28d696715e2a43085d04a0146f4ad96113211402851624c28331a61725a9ed365813fa6841aa578d3116224408710da1742b84d0720cc1080109b05e04c409df3ba744d787f07e0d44f96717e29c4b8770220223545f8891021942184104a5c9371b60ec189b24d42c8062ce8fa70ab21b223c438850a20a46788117216426aca00ae709b25944086509e11dad2e20557b11a564f79993ea74ce596f1b633c498a90e61ab2b621c068c11762a4468750aa13c2183b5dda558c0b5385815b47886d8199b10ca69ccf8470f6674ad87d1322543b8690ce18425841072044008db3266344087909210c6786d0621521cc308250062dc4c88b09a2043e87b0f211c209c20d40a8578470760a43c86d0ca18427841012b79b22ec9a8bd3423bc23c6c8ab15229c4a8930f21d4308410e66083881d05bd996245c9591b61d4068288a907e0c49d4226444b86108e0b46c9d9342194574462543c82a41682904e05589114ea9b726a214d309a84707a678d33c41124e8cf0720cc0880f1720d4e58a134e23cc689f08656c9b85b8bb81936225c418770a20740893a6a4d38690ce12c2183906a05c4c8b91dec4a1d2c615e1886c8810f43641c87306a0cc0a8651240c4550ea2b2309470f25b4172365593040e4f1354f5)
(br 154
(k 4 10 0x13e9b96112a6a4ad8811e62d4468f1)
(br 155
(k 8 41 0x7a91e778af0821dc2786f2fa1c4ba8b91661ac348d90ce17c1881b1735e4c096b29a08709610c1f83b0720d41980f00677b425944986289f11622423936215592fe2a47882d6ac9b261cb89611a2234438f115227c4ab126ac0d6a3a6c8d117e29c4686f0aa0ac9f1aabd84f8cf10e3443c84711e2344487b0d61941788556c1b26a88d10e2143d8550b21a5812c2344338bf07631c628890aa214268730da1041387b0c619e8ea1f416784e58ef10e2041ad3657b5e4ef88d2e22ac4786cab6564e08f519aa69c22d45bc468890f61546a95912a1cc6d8d11022b22d4c53765843bcf50e099e3bc5f97b11e2bd10a013fa75cb78d118a2042099d4167ecef9dd3966944486d1ea5646a9bb2e2234e11e63c547)
(br 163
(k 9 41 0x4d85f0fa19c2d85709a1241281f03605409881032ac9bb2ea59c4a8830fe11c1386d83303a708f31e22a42183b3641bc4f8bf1061fc358630be13c5782b2f65f4799772b6664ba8e08d10ce27c4287b0961e43286308a0b4ac8c108234c668950667781c25cb32e781142b9c256c358650c217c20831056b08f102f4b93348eadac083c86c85f04aac8cd2e22556517929a3cc608bd12e14c498751a20af19a304508930fe1dc3485b09210c19801365592b62b2784e69bb356534c595b17e074688950626ab3a06f0c66c8e117a2ac478870d6154208310420541b227c4b88310217c3f8770c60e48e99f30a59cbb87b70411e2cc3786b09604de33161cc3686705609c0f80b00e684b38632eed299d2da1c20ac0e81518b0fe1b4358630be17423936bd9755e4005b165a91e20c408750c61fc1397b2b618217466c6d3b27346dbca5341be111a50fe1ec3885d0aa5342884f21466847b422f2bb9913e273da93fa7ec448708db0f61c42382b0da1ac278150021b65f4a68d312a24c458850ee1d41e8e12a4d399d09ab88678850161f43d87309202403b3e5b41a8ab0662843285702e27c4186b0be13c2684b0823bc6d3e2774e899d1022dc318e10de3027c4f584939e5d44186309a5bcd90fe0d15ed7d564f5)
(k 8 55 0x2fe2fe645833b66ecc286f11a564638bf6240a65ac0398730a1d4c18f10c20146dac6334548a710a2043185f04a674278435fcb49d93a672cdf99b34222c379b22ac47887066034acb4a7b47986518b2fae0831563062ccf9851a21f43084704abf98309a10c0a80f18e1bc33ac63c4199b2704cd8ab11a22c408652d2684799595ec18158d7f1deb28468450760e4088012d25fce597d336614d59815cce797913e06880b3657f1e208e7a9f936e7dcf69cb0ca76cec9d317e5ace09a12fa234b28f318e22c4786f56d039b110618362cbc8bb1061dcbe95b1e234c5485112a1943196119d58c6342ecd39850e25cc268ab73d0aa133e25ac408630c2214c19632b27a86c8650c631457a3a59567))))))))))
(br 142
(k 0 0 0x0)
(br 120
(br 156
(k 9 76 0x19614a07c1c16742283906205c0a81157dad1da645753e20d4369e338a6c4468872ae2bcc29f92fe5ccb48ad11e57431c4f8730b61542381f01a0245788f0e20f41b9373bc0ba4b8ab8c533cfb9910ca2743c8304c313a23c3084f34c4c9872962b4428c29752ce584a58c11222140980d4b934cb11533bcbb8ab8519964f45689911e2143d8730e2274ed06c87130a234438b51222244285b2c208ccf2944084d16f1533bcb995f2ba668bb8b511e3bc5288b10a1ec628810c2134a595eb1818c3385f09e0940e80d0124f89b1665cceb9c9356644518910f61cc328550720dc1581b03204c028032ecd932e6c4d39611061ac2e83d2f6134258b13aa6e4db9b5366674cd99931e2341d97f1822b45288710a1e48b8770692ba7ccf588d3aa6acce9931822b4428830f21dc5a84d162ab88f1e662cbe8ab12a16c77a764d40a3012c4a2143a7643098f422834f79ed37a6e4c889110a2043184707e0c4669d73926d4d89a734a6842598308a1041099e1fcca9732ce56c5d8751722ccbb8ad14a2743c86513e1cc9e827c2884b07a05ccf57cab9870f65ec9d89912e032c9f2ec4b87107e2644e8950f61d432abe0f4098a51866e45797b3ae5cc399b24d4062dad33ccb84b0be59c2784d086669e12ae1dc9e8550ef2ae1542384103e04c07ac675d531b26d4d89a52f62bc568163574953644e8870e61c41481511e2b41c8356242b42b85308612c9912e1942a67789730c9a9a67a8658ad8872a64dc8b8f31da3341f8ab14e1c4378530a20f44d89311e2142582f0366789f0ee1d41321641981901ace89b1722b45186d0ca1842283d0760dc1781131cbd8af12e1cc14619a3d50ba0f3da7acec9d13be72ce49b13365f43f99527a4dc418b110a1bc2881d19624c2199e2b431a0339e68cb089554c9d91711e1e4238450820fc11821036034579d736a6ccd39a50f65ecaf8ab0e627c4d8990ee15c2a8973bcff)
(br 127
(k 0 0 0x0)
(br 171
(br 157
(k 8 31 0x9a45c448830ca294cb97b44e75c18a11c1c83705606c0c81330cd510a18c973665ac3583d01600c568584b38a30ca05c2be6c9c7322224be86570c61a072da4dc608a527c27c6287b09a1241e83906e0ac0d81902600d7f36e20cbb16232c0f8a10ea244398131261ac1f8710f21341798a5d95d032044bb96b16a24c398a10ea1c41f81f28e6a8c11622b45288f1126044284b2bc9a8870124579861b26286304ab09eb0827a4cf99729a674fe9d11ea61c5685796b1b208c0c8cb5a4c994716a2043082f344584469792d651c2c81b16202c568a113a26c3e8710ce1045489910a0bc408630fe1dc3084b3b44a85b)
(k 9 49 0x7b0a21241b8815c4688a507219c4883d11a1b40c85d08e0a41280508d18a548990ce2444687b196194168b909a5bc873b6714ca832b9257c638b1092074648a50cb392604f09db2be1a42e8cd14a27c4888d534c3171574ee9530e23eeb09932ee52c6a8678c715a20c1e82719228c4886b10a0ac6c4be85b18e1341882d00e174568831361ec3b86f07a084468891527e442859072a699930a5845dcc29750f65bcb095d1522443b86f09611c18aa60c7334b089116225c1c8351521bc218311261ec3b82d2e4ca9872e656d692f2b69b736a6bc509473d22543a834c951a21b41c82500e574ba8d919a2945089110a45c4087901680532c5794b0c20e461cd5432824f89df39a704b882f10e2142d8531a21ac3184b07e23c2a41f82f102b69eb0ad8270ba2143f86109a0b59f05e604d316224434c418810da1a42e85909615c1d8390660440399ea6821414ad22c43b8a50e212c4f8991222043c82f2baa997734a2f234c4887109e3454732a2da614bf97b0f610c0e81734a214c099530e52cbb95f2a632c5896713a2343e8714d4f50cf4027f4ef9dd3ae72cd599330e1ec6a8ad13a1a42799511a20430a6e0468f50522b44b851126b88a108e0ec7684d2be1ec658990e618c158a913aa68913d27844199d02a0576e42483b0ba57cbf8f50f60a46c8832a46489111a1c42682d02a23c2a4c084d0960b4138055a46685119d04e26c4882d03a639f13c22642a48bb0a0a5314e8a0f402784bd95f13209c4898133a32cd1534eb83930c3085b0b48911061c54d2da8a4f09cd3966dc6c84b2d63b4d78a513a2643caa6774cc9953265e4ba8c116a254315611aa5dd63))
(br 122
(br 119
(k 8 43 0x15d0af1a21041cad2284408570660c40581095310e1ac3386108e0c4178d10260440780b06916251a033c6784ee9d135e51c508810ea0d4cf39657c192195531690f21642083d2fa124fe9dd3a251cd533272cd339a4d4978a51220b528c890ee05c2b89b0e21ac2181f33c9a863046074088991aa2a43d8750e61942e92f0a611cba85108a0fc108150163242ac4d88d10e1fc288310165795f15a2743243f96d1222344586f0da19c2380915a69b120d12ac678ad14e284528790d12658104d9812ee2bc4e8810f60b4af82c8b11021d41c9aa4bd7926a804fe9cf39a344668890d2194cb)
(k 9 61 0x21c2784507a0ec198250320540987f5b41640e8190da15e1661640d97d1421fc2389345ccd9930c254c5c8ab0763044397519623c3581f0864d83f8c61c4428d114e0bc1144a8493b26dcad9d53a66a4d197919a2143e8750c21648d14a2043122c43287f0c61842c839234c084b0ae56ca98a50766f4be8c90520940c81502626c40a9a1b95a4c097d2ea32cb795b28e1c4648c116a1145382502a02c3f85106a624f09d939a72ce08d914220409b2e2d29ea0b36a0c4cf35e2749782baba86f082534a386d27a0340486125e3646a8071a229c5285f11a1f4149630ea1c41799e14d5f0af0fe5d4b695b25e3045c84113a24c4688b1121e43786d0ce164238ab2a40b962464a0b3de7b4f39dd3b26d4978850b2054cf2ee1a4c395f1822744087b0f21b43093d4d4bd87309510e06c3f8750ce1942f8430820f41c8250460444c83505201c028a91222e4048cb15e1742a97913a00e2b80cc028b31522744387707e0ed9f0ce86d0ca133c26dcbe97b14e1ac3184302601c19d632ec5f443bb27cc68b12885058c10c251d0e8c98792fa4d4658750ae12cc387f0e21842a88b54c06977dab2f2764e68790c6674a382b1822e45786103ad8aba0faba9e73926e4da99715a21433ebc83eaba29cb689b10e0845c8850af08e114049521462140780d1521942f8430821fc1d83105a09c0d8191b4e69352b618433c8b1a2a6836979356754e49c53726d4d99972f632c3196f1a221446b327b4e393d19a1aa2544387f0be12c2184105204399e5d8b906a2b4218a90e61ac578a71460ac478530962b607c03ade0d268b126a4ba8cd18221459c598ad13a1dc4d8950b212d9b16f54cec83684d00a004148cb0c20fc1a8cd1a256c9e8ad13a214468071aaafad2604d3))
(k 8 46 0x6995e1530861041d8390660743cb5659cc995b1365dd07a0d40a784ec8493aa74ce8a0736a6b4a389d0521de3b45389b0f60cc18961604978a105a658713d26dcd78c914a2445a40d32c41b82502e26c428830ee16c1f88732c5a8a908600e458371a20a4f69e13a2734dd9af392584c995d1820249e9ad05e0b4d39831da3245885d02a044b79960d41299e5c8470428b10ea184cf0d2334568991122043d8730da1342382701e508a5016cb925e2846288900e664c695d14620c2382701e234cf41a71c269771de184688990b3324ee8ad11e1ec528811aa579fb0e21ad630bb9d336e104a692f16227413ad09812ea34caf3d258cc295b5a5029e13a2734e59af35a69cc39831da29448879062ce8046ae92f33c5dc136bb97f096604ad82329a45c5c86d11633d6934e61cb78d10f22944183b06266833cb9584f69a328e4f44c86b3649a84f)))))
(br 118
(k 0 0 0x0)
(br 127
(k 0 0 0x0)
(br 105
(br 122
(br 169
(k 9 38 0x614f18cf2f491674cc98909e3643293d1522142681d18527ad798d18d2cc9a8e113209a114c68932d2594108ef16613c1c83502a126548d95e45d43e8750261a4388290ce1244495210ceb86c87d0ea1341484935aaf8b905e17a189af3324f42b97f61cf19b719e824c48e10952ce6d47c8b937a214dc9b734e734d199b33264cc297527a2ac5184719b0ea11d871795fd4b11663c9a8c362c61c6c8cd08e3043183105633c429351862f44581f3aa21d5d3e20a90c615c2a84507e0ec0b80724cc984127a574188032de36c3a9b30449910ea11c6098618cb395d27a154b798912207e4c8b310a1845bcc79670424f43884908a0fc1695738409c1a9b6479b71b20de0fc1a8011721c4d49930b602c0798919a17c108570e61140b8b315a23c428752d2062af8550823846d8fe0ef5e4d588b0c617c2d8032de3b81b8568cd2ba478d927a2f4115b900aaba2b4e109e67ac60f216c2b84f03e04ce18930962deb49651b22de6143f9b30b658c6d8d919627425aae2de26c4c87d0f21942584506e054039892fe3bd973b269d59)
(br 183
(k 9 38 0x2f45742185f08b2f4f29792b632c20ba666c43873053b125a8cd0f232e1c45389710a1d4398690ca1041f935234568778578b70ea194208311464d45695d0f20ec9514e234c30a75642a81f26a7ca2d42a81cfa9f1336634438790e60ec179d10ee16c0288d15a6f4ae9a12fe5ec668cb08d00a26bda2a409ac4b0a2b232c598850ee17c0f97b15a2542b8870e62645a89135a634c398509a0d6aca5d40fb16a59353623845482d4ac93515e25c3a8692ca1958b624d385641f83b03e2654b37e754219c516e33cd099d1c22a43a84113a0cb0b20ec1681900e5a8ad6249a9c334e644618856043340ab2a63cbc8254871220bc0986f0f21fc14825046014668c10ea1cc2b83b03203c0680915a2643185b06a01c4b88556cab0660f20ecc797b19a10c5a8a910a0941320740a8b22f44a98f0c261c658c10fe2bc4488504a334ab9351570c21a410815564b1ace854da9a914e27a2f42a81d0a27244c85b3aa71ce298734e304e19e32f62dc4e8792be684ca81b10a4d41e4cdab26150898f2cc574008610aa05cab8155e456972169166c5816ac490e274df9a730e5e40683b1c22ec038ad12e22c4287f0ae0ee07d630872c67c42f9a717606c708853962ca15c0db022b4baabe176224239bd2f21942781f1c258c3c8751662b4548a707e25c4285f0860ac6695ea599332215e08c0389108a2243a86307e0b40685b09a5a47983d16615c208ef1762a43088b10a06c3f8770beae9a132a1670ce17c029861fc3085b09aab9350578b657ca58bb12e1cc249a32ea38456899386322ab9a70fe58cc489d5648f)
(k 8 45 0xcf15e2a40e8790562344d8971261144285b04a9e95d31e21cf38473aa6e4c28a72ae33470861664afa0d38e6747782e4598a71f226c4386f14624c3e86b0c23859901aac8ad02143c86f0c214c1e83504aa595d2b225cd3a073f21a4b923c07f334568a30a23840c8991261943084316a5c822a7a365b5456644c69690e213c59caf1722cc548870c215c0e8530760e41982b04a5fcea9cd38a13cd79a93466147089b07e65cbc81312e3bc53829cab12622c308030ae1d42a84f0660c40582b026c399b39271d4b32263c428468991261341782d032254c08db0ea364708c101e2443e8610ba1141a815006004b287104e04c7c8538a92f63e44c85709a1141e8354f4ae8853426444f4d29a332258c7083502a3344984d09e57587072af9a732a4d45943785197b0d63bc3983906a03c45ac652ccd9755658b)))
(k 9 50 0x274a98b11321043e87903613c1983b80932a3145f86f036186a9b16264ae9a73222143f80b12e61cbf97d04e584318b10960740c847b5e45c7c8bf15a1dc179790b089510a1dc3784706ea993a14c23d3d36e314bd31224c3c841196694bd9de17a638b915e1841161141d8390660942bc4383999a27435ade26c3b8372be798db2a63045688d06689712a12c0e81700a1cc3b8610ba0ac1281f032b78b4b2e7748b8bf3b269cd29891b657c3a8c71161bc2b841126778bb08f02165c0a723c4e93522e0d45f8ad15622c3a8570a212c2284105e0740c8093bc5b808cbd2b62dc4b85d0dec0ade2c20cc1882b02e03dc33ae5ec3c8bb1b618a1e43b8730ce1642a8410720d41982102e054078010faab8b930d5931a2cc06c8154f4beace734f99d73aa4d5009fb3922141f82095f47d6044793d57ccc8db52c2fa3e85b15e2440c84555c5b8b0ab63341295311a06915211c0a89b10a1ac3085315e6caba77456c5899331e62c2598122e13c2494b1f236c598af1222141488d27a2b43585fc1782b5f456a193f27c4ed9cf39289cdc9a73160644a89127a5743585e43183b10a11c1286b0c20ac138210321741881500aae84d32e654c79672ae52c7c8990ca154249b27355319a2b62142984504a0840088d17955c8f0598cb0d61a43286308e01d7d16e08f0960fc1d83d54d8f58563055825032014019223346d8c71321d420826c1a829046ab93d1b633c5f8b315e0445689903e5c82ba4aa7a7d4e69c93826d4d39a115e1acb09572961442482900a6c8f9564e1))
(br 122
(k 9 50 0x669ed3ae72cd18750ca304b9372684ce991306264238f915e25c3886b09a1461742c85308a13421833c548153844caba5d4b98cd0f627c3e42e84d65c810af833052034cb1461c4358530ba0e4b71761cc2ec598af13224c3e87b0ea1b4c32f60618630525485785b2dcae84d0961fd6f2f62449d0668fe10c1280914e2643084507e4f42a9591f2594ad8c30e21ac2082313e6d80de2bc0e80907a518b930e614b48cd03e32c209792ce084b98cf0022cc078a90765b95f326594f334a1c226c2d82dc6dab21a42483b13610c548931221b6a59b31bcec99b07218626c428750421b43584f09a0e4cf31e0deaf9b90a354c4fb164ec564bc8892ea52c9d8cd132214368452ba0544086b0c21342382300a005630fe4b9db3ae6e4d799b326634c282d1c22443e83904e03c0484f07133d019a12f65ccc180c55f1822a4bb15f3cda70a916e4f4668052b66e427c4599e5ec4286953d0fa0d4d99b135669cd19a133e1d42699b32663c4c98d30a60cbb97b2ea5cc6686716a0dc5488513e184af95362c27c03805116d79870b730e5dc668a713e20c279532ae66cc78670a61342080b0126d86188116336ce69b736667cc79572a6254458690ce12c2183702e1242dcab89d4567b4ed9d1182714e09bf37229cd98cd12216c409a133663cc689315e27c3984f3465ecc389926ceb9bb3260d42046d86737e6e4d89a7346684ad99f33617cc998f30a5ecb995f2ae2143484f30e1041d82101a70b3a3cd37)
(k 9 58 0x16e194249670e236c5e8890da154198170261a4172cb8c53465840d97b3ae6ccd287713e67cdd9b912610cee8b080564d02a033d66143a86702a2ee19c2383901e10c0b80113e29c4c8951261dc3a8710c21041d81902aaf95d1b6ac9b13562d4358b785f09610c2083f0660c4764b486b2ce2242081331a2a5119eb3ba32c3b9b95dce59ad30a4f47c8cf13224c3a98909ea598f1367997f2ae54c8b8c117e2ec32e5182985908a09c0d8af2dc9d45285d0aa0f412804f39d73aa6e4d88830e21b4329ad352594b08cb1822643b8690aa1041c83506605c0a80f0022a49eac67b473c1981b02eafa0336668c118295592bebd89f03485901a1c43685504e08c0d8a107205c0a80f002628a90a21041a83355cc68bb30cbc80a55dc1b85f09605cc730255ce49b73425cc9b8690c6154038ce63d059dd37269cd195b16e1ac298639813ba5ec628bf1061d4358cb8850ea1ac328410c60355922cbf8c08db2f2a58b508102316e69c5a8931221ad876acc18564308590760941081f02a01c59c24cbf4f4f39dd3ae36c028c531c3b9831f21ac318b70a62a60843b8090c710a184048bf2c2054c196704a12cad8cb0462e4548695745b98133c58457c1a8bf5642e4bdaba1ac7f0db15457c31c31dad2c22d4618a9062ae98f0aa3e4359166ccb982ce1041681d5bc4d8431b630c0f8a90a60ecbd8a331ccb99a55c27ac09593122a4bc8f918a1d42998352d63030c678b916a20c3f80d0ce16c95604aea2141a7f4f39df3ba764eb9cb392704da9b1342654c39832e62042884905208c038f90c232c5b8a90f618c02831c7b294ab8c504233a574cd31e5e43a95e708b18a91422443a85b0a2104008f31612f665cc598930e57c7c8a91421842d8513853b)))))))))))))
(pb 4
(up (k 0 0 0x0))
(pb 5
(up (br 108
(br 125
(br 160
(k 9 46 0x15901a0cd31c4e89311e19c2680130a384748952943e8230122da2c24e86343a85f0525e42b84f01a5b42580713eb096541e4d4518972b2384af1522b22a4449470a210c1c9a62acb3584c9a0f4127a4c89831562844d80d39e71c2e9c132a6744a8552b268ccb9730d61943085b0a20ecb1a25436804db99b1d22a41f82572427c348630921040087530a2545e8930ba0fc129471ce5949b8a901a275bd16117a28c168070a66e4508610827cc1f83b28e68ccf99b1561acec99726a094b38a90ea58c7485b6c50f8b0831c9d8c31762a44d8371065988507e09430c5183133a224498830564b9d30c607b10a5997e63ccd12a1d599025c3e95e3ccd399f33663c5d89110a18c2e82d0a60e41b83304a074cd1852743a8614e46dc3a86b0720cc0b81101a01c5285fc7317e184198830c61342198f27234c4a87706e57c378690ce0ac5ad8b4167f4b68e958c4b98516617a1f43b8750d20e4128312dab085b4f295e34cde9b733664dc53062e61a6b68f312a224590cd0e6624cb9832723a4738750ba34c008950820c5595a412224c0e8a52749b9bd2b22045d87b1361842083f06a0bc0980f09d0922543d85f08a0f46d3b2224a383906611e06c048070020ce0ac1281b00e4e9d9362644a38a91121043d85f08a0fd1719533a5e4b29591121041c87b08a0d41780f2fd0a86535a2140a84e9b33626bcb28a126e2a4448850ca1842e85508a0e40a8fa2be2ac498891a5584a397a384f9)
(br 163
(k 9 42 0xae87709e1141280d012d59d336e6c42a99d2f25acb281f22e27c388a307e0e41680731ce38e91c23245484704600c5f8d33c670caf8479330a24d4748e112a2244187101a30eaea0f2d62ac5184b0be01c4f8584558a112e7396b0971aa5f91710615c670d2aba09f39d8715228c41b9e13e2944a89101a23c4485126a20c3a87105a0ac5515d0e60c4048b91121f40d8565ab13e12c2f8f26fcb593514a20dbd16f2f2114b582717271cdb9732fe5949a87130e614dc8211a1172c09af1d22a42a9a60b92f4498f314620c3f87b18e224408550661f43c8750e21bc2e85309e0f41481901a1243aa6749a8a11265ec998e900ad09775745a8a914a2549d2cc604564008890d218c29834959244c29655741921d4348490620ac088d557434cbd3c261cc29650c20856d1d215413e5ecb78d51922544287506204410aba4e8b51612945c9821b308a0f41d82b5843f87b16a284448810a2564dd9b72f65e4998a912a4d4528712ae384799f20f31a6125592ae6dcd89ad34e62c2d9870b20f317e28c1281f5645498b13655c62883082164cd2d6604124669811f220c738e12ae34d6106981500ab0a6a0cece9cf13a004748950c8ade5ac749812ae4d47389b12610c564b788902e584ab8f30f61bcc8b3e33a254ac957152644c396f22e34c3f85b5fcb283b57599)
(br 171
(k 8 54 0x1f2304448750ce284ac95d2be4796f43e0740c9c737e6ec4997b19a314548450262bccf99d2e65ac2589b2ce1dc1180732e1735b44e95d1922a43884f08a0fc1982303e054c70628b916a244388650aa634148030975a40995e78442859072304ff9a733659c3b85306608c0399d18e5ccb58e10c60dc6a9a604a87f0e20fc1181f03a9a95e738bb161002037b8672c2e85509611c668970ee14cc331c3e84e8430467c8e11767acd58851021842782f0be39cd398b2ce18c1ba6e0628710d218c1b82702260aba0b29aa661ecce9a70c61341b8251ce194c29931d225c2393b2750aa1141e75ce89c73866c4249ab32e5ec9b8992f2284b295926a3846a8c11762243a86107e0e41a82f02a04c078010912d27dcf59dd2ca084bf9a716a2a4428710925ec4dc998a9002c298d2f24d4b08e1574dc96306393a19c0085506e08c0a8af33539)
(k 9 58 0x1a15a4cc83f3f20e402869052825029fd3ee7a4f386506645cc19d12e6594388c503a26cf19e13ba6e4d499531259caf8c914612c0c881002174738433a6354d18b930a5e4498af87d0e21a41281900217c24c0087d0f63cc5d95e174cd3023a44a8272b795e15f4dc122c89793fa7ec1d9c92f63243c85308e7dc0bade6a4b39172e6608cd0ba16c17c7384f01e3cc428770c61742585b2be1b32cdab5dcf4815612c1f81d02e0340395e1fc1d8192d63540295f1e6b78e708626c4b89310617412ad2019ad20340480718216c4288304e0840b8e115eb79a62fe66cb39b313e71ce19bb2ca6444987f0ee0ed992da31623c4187f0d618c1f82702a4dc2b8131560565cf70cc107e024c598930e59cb28e119a2043f87d04a04c3d85d0b615c238332e608f17ee18c343a85d059991522ccb98cd0a659c3f8475a49b83b09f1aa2a45086b0066ac2483b0720cc049e6b79b734610c34239c5a8a90fe1d43586904e0449d2de4dd5f05597e4dc668bd0fa17c2c8570a612c2182f04203c028e734601c3982c9923ccb9aee9d809aceaee1d4bca173d27942e9c918a604239e336624cbd96d19a04c3d9671e60ecb48d32e69985dd9f0c157cc19732d25948b8e91a628c268ab0ee2fc3d8e396717a85cc1965272134558a30c615d3b2da19a2242883d0520156f2f65ad855744e43886105a266ae98d3165b47c8990b2b181c228c4b88f0ea0fc9f037b5a70cb18d510a194308335bc32430c3f8470760cc3db4225cbf16724cc0843028c0880d00e004af3344f89907e354428331ce34c208c10fa1d4398710de17c1c88f5647ca76594b582bccd0e61041d83957cc3ac207b0720cc1882b04e0740c81701200da117e85d019c938e70cd59972c63cc5a8930ae10c2ee9bab24e4f096b0ee5b4df9b936e6d4d799532663c1d9852f64cc5c8a513215535))))
(br 121
(br 105
(k 9 43 0x4a89d32e644c68ab14611c1c80723a19e27c3886709a07c7491d15632c2387d0e619425aa64d4ae9b30b923aac8c9013aa69998102a4b912a5646484705627c098f50ca12ccf39e32c2789d53c28c3085509e11c2283302633c258390323a45106b16e4d4558391461dc2381f0bd0bd33d4f3324cc659591922f8678711b49d9471321e42762f4448711922bc558931d21ad691695643a45b85f15e24c3684d0a6999df39a6b4d39351350a21141e83923a39c255590cf54cc3a8251c4c84e98926a1e41c91d13e104b4939266354678c314614c2822bc1881d0f207c1c972b08710ca12a31c3186b0720455d1d27acb39590b930e2ac658a313e2643a8710da19c2684b08e07d53614970bd03a28c618953446281f48f19228c1581d0ee1d43886906e14c258450860fc1482503204c9f26a12ccb9c938e704db99b30e1d45a81901a2a43085108a0a40e8132d61e41064d41a96d1aa2d4068ab08a0b4098010ea1dcaf53c9999d3323242755905197a13409a8e6289110a17c11e2e9a21ac3283906617a274ce9590321c49c9331920bc1481d1862bc548a31060e43e8790ee12c2282b0265b8972a633cf9)
(br 78
(br 180
(k 8 35 0x32c04e5298e24c2f9594123a43c86d0ca2bcd999b1f23244d8b730630cc08630e28630ba1541d82103205c028f65847c85704624c2f8af4126946187330218eb599b16e6ccbd814d9d43e85c10a134027acf29e12f6214a78891ce2e45189b0ca355594e4bf84f9592ee5847c8e91263546486515e30c548750be1653b1532d601c5987f18e8e9a12ce3d41d8cb0d630c5487f0ea1942084504a2dc298332c202217d6f2a63353b272674cb98318e2ac3b857d3916f4ed593b253cbf96b5740e64edc52a60af63561156172474e28771222143a855156738b09930da4743a95378ca786353b23a2d4548e92a653c3b83318e2ac3145e9ce335d51612b2b985932e60c3e44a9533d541)
(br 160
(k 8 38 0x1917a1d43786d11e164b31ce47442b4a8950fa1b4027acdb9a326a2d43985b07e0ec1299d18b30e3a4428b716a1647c8750de1b53929e1661a436b1a17ac49cf3363d45486508265c654a38790de2c2c38990ea1b48e8f51361043585b1d22c2164658c71361ec3a86d0d61a42d8370520840e80757d019cf36a2d49b8a92a61941988f1cd2a6b78aca033e27ac5a9b73363a4618bd08226c479cd6f412a134228330520840e80900eaf8530820fccb8b51565858d03c9663a43283311e154b79121663a45a8a907e2842c88f0ee1d49a96b0830da1642882904e0740d81900a00d533a673c4d9bf3369c94f0761ea634198793e585)
(k 9 52 0x13ed0aba9d9e13b22145e99532663c358ab0ee4dd11a1d3be71cda9af33a60c998c71724d4748e695d10aa3833a40aee604b38850de18c3483d13610cb085d23a54c9d88f0ee004358651862e454c9b86b0ce4a93513e2ad593c60561f457c14c378b71029d8ab1855fcb989b5746186b2ce4dcda85509b54cc1828c2c83d06606436a765850ea1b42e83d06a073c2204ee9c73826d4d799d32a63cc196b0ea1a42281130a2e45a8a913615404a6a15f3866bcb38970a6314031644c713e884fe8e915625c428869ba2b146784e89bb30632c5787b0aa00c114ae98930627cb39fb3c26ec42b326545c860c3cb4288d10a1d42e57cf49df3766542997f1d259c3182115e604658b916a2ac348455bc4d89b87109210d932c20d55757b19318a214318b90f201d3515d1420f44d8770de0655313742e81cf29d338e0cc349b535e654c796116a54c5c85513664cbfa76ac8574488051562145089b1260cc738b731e5849a8b90aa0242dd9d5642996b3b262cc38a91871320dc148772be07c0280354cc0a725984e4558630fe1e43986f03a0043b97b614ca97f28e2149a8d51922d44a87108228e15612c3ba6e54c738711aace8652c28a4ec98b30e3d43e8a9224a783b0c282d32a26c3b865002aca053fe5ccec9b710a4d45c98117a53c334ce9733b26dcd38a331661c5c86f0b29c8f51922a40b58d2940278fa26c599cb0e267ccb89712a20c218210d21442982901a4f87f0361342584507a0cc0c81700e6187514a9ba0336e64caf8c90f618c018af05f51c6aab285509a0f3b26fcc589930e164d393b29e1b42a84931a1e4a98f5152194f9)))
(br 87
(k 9 48 0x7d2ca764e89b135a694ce98930e604bc8f91d239c4c89512223c3a8730c22f43796f2d66141d80d32e5a4328f51422ac638a313e2dd6d37a8ad009e93ce17cf09dd3b2754e79b73666bcce9990f21140083b83fabe19ce89cb37a6545a8408c72f61a501997306724ca8a95bc618ab3345b54f36a3a44a8b089c84301e32a0ec6181101e0055f694a79b70ca594208c71bd5a4ce97aa08c90128730820b411801564ce87733261cbf86303a03cbc87d0925dc028f90f262c7a8e91522553316f362654c38ab1362d2a796503a2951d0748972f4648b91521e422a6a29e6744c8b32d6324549653025848e8c70f25cd5d08f07e0693661d54126a26cb98b68cd0ea1146484f0d21840880732a4d46180519626c3281d002df9770e2b09d331e6045281b4d493926a1142083f056b795d37268c5b9b332a6147389b08624c1cc4a879584c08e9564db8b683d2ba474bb8a330e6a8efa033d674cea8710ca2849c995312594618c90023e4748e71322543785f31a2f4d49812ee2a48e809aba6dc634618bd16a0ec038f9354b982b57d3b09709a0ec1a82d01e024038a905200c4486281d1d2354388da1bcae80138625411840824402813684c28a95745846587f18e3144495914a78ccd002047115932cca78f90599872d66044d81332e5fc998b716a2a43a8730d21842d84708a1041f81f0220255d31e5cca08b91120ec0083797f2821dc2a83b03e63c7c973136584009af3262e42cc4486317208c0095f0fe1842a83b03e66995302d294f1d2294328fa2f20fc03845086104058ab32663c999ab0da1847c8d516e244389350760ac0e80117f0861dc388650020ac2f84103e04406807584b294f14a04e074128b30560a40c81301a02c5c8ab604b98c72f547)
(br 195
(k 8 35 0x810ee16c1f9990d609c0f81b0811663e47933a0fa6945999d2762a9df2ee2f4224528f91663f87d276599351362f455a073766ccd197f2ce5ecb68f91261cc3085b082055334b68bd0ea2dcce9952764d4748b510a54c4d8730c216c20825504e699b3024cc8e8a907e0eca793e65c2941664086884d06e0a40094a6ecca9893025945589927c0ce4f81325c2599635409601d1d11d1aa15c1b8891261fc3786309605c2183105e0a4118ce1442487d09f09e0cc0d8b9052064038ab2cc1f43f86d0c63544a8690b61242181f154e7)
(k 9 48 0x11ec29811922143085504a6ccc997f2e654c9a8f518a1b4238b51261a43185b05208c018a51a50fa1c4068af86905e08c0e80b1ea564139731922842287f05659c5b9531d20846a8cb16a26c3b86319f5fcc2983186ae99314a2bec68284368690ce0dc158fe2943184b06202ccd2cc7c808a5a56f2760fc4b85b564d69a731a3d44c9852f24cc628a914226c498770b21bd59146044e18212f6584ee83f3b274ce79bf3626b4d398b2f23d45489b0f61842c80731a5a43222842a9660841f81b0125a44d83b1ea165410ee4cc9f26a26e23c559331360fc319970ee12c3982d0121eca98650760e41996b574db8d512a05c0435759f1125049a8a112a1ec0b8730ca18c2b84707e0bc099ce0cd5045b8a512a0042e8d133c16c4a81fc4f99a3143b8650e61bc2080d30a18c738a30b60ec5297f1365a44a87b137356594c196919605c398610821ec3b85b0760255d1aaac9951ea3265ac7a8e91125a4b38d50f60ec658c910aa98a99a7336654b597f2f63a4658231123453326a18a154258390620b41481501228401847166244428630a26ac308aca3a3d49a8950b2a08f2051ade5fc6284113616c2183104a02ccd0c20ec528e91122e431847002a38f905f0de1ac2b83b2ce24c288070ee12c0fea98930ee17c1180327c63cc084932624cc287b02e1cc2386b0ca15c1f823026738cf5b59929e4e45e819)))))
(br 115
(br 142
(k 9 45 0x2ba09208c1081701e00c0095d3ee78c188b90e13223443f8650920c4168090bf07207c04801595993d65cc2d83b51c575a71814cd0aa0b36a56c6787102dcbf11e0bc10aba55cf09cb39271cdf9bb36a674c78572be24cb586507e33c998c71721dc2d9934dc4481bd5d172c48d529e29455c2e85b0aa1041d82901a01400813a6145a8ab14a24c2b85301659973604f29dd3b675cd48d51126744084905984d0920bc06aee614679ff0b6ae9bb07e2d62942e89d0fa1dc3284908e0840980d002c180651b4068016058533a624c19770963a4098d518a2143e88109a1241f83164d3717e2bc3b86b31e014af87d0c215c258530920344f8810225e4c28553a66bcc18b90e26742381889f0c21742b84907e0cc17829036035932ae1942d83b912295372f634c4b87b2da998c784d0961242383906607c298998c508e04c1baee7142b8cf3767fce49830fe0ecb58310cfaee5acb288910a1041981d16e27c3383719e794e49bb30634c4d8770d6f997b2fe5b46145286d1d21dc2380d0c54ccd589f0d29663143f8490760cc1681701abd859ada744678651a6df85b8730620144f9761663140689b0ca1842983b06605cbf99b00a23c1b8773542140097332e5b45d8331221e41f83b0720346288f09a044b29ff3da7a4f198930634c3285b19e25d5d01698a2143f86d0ca18c198310b70d619c2683b2664797b1763a46a9ff55d99165052a79175640b610c1d83302255cbd8b914a1fd3b32656cce9972be63cb595919e31c498775a460c2684b0860c43b96b38e6d4d79911c22641c8230d319e314408651762844c87b0721dc338470260fd5f17e2bc3f85504e31ccc8d132651c0c61fc1888f0ca11c1bb32ac83ea6e12541)
(br 174
(br 112
(k 8 28 0xc53ba6c4c890f2721cc2b84b02262c31c578250d2174558930c60b45f8290426145a8891790c6114108052ec3185708a10c1982f04604c0280117e245990320440e61ac952bc9c83395f13e24c2b82115ec381f49534c28ebba1541a7d4ed9c3322624c18ab0265fc4986972c36669991002634c19170d615c9d80096a10d8526410cbb8576f438654c2393312615c19a8e5ecb28bb0d618c2881f0298370660740c80b00a005594dc9d98d22e2a6564578530de0340580126e9c9aa0954ec3e8690a62ac1682b1ec34d5b2cc4e4cf)
(br 62
(k 8 26 0x498830ce17c209cf08e09418c9d2a60050599f10a1fc2e85306a272c391707204eb429d9590ba14c1c82b0f21029b97b28e45c2793309d08e0e41482301200c8300ebb9c709d56c17601c0098a6984b8b516b54caf9ab2f61ec318b4ab26c43ca2937e604578c59610b256cc097b10a2f42e8530722dc4f8930ae9b80629bab22dc3c85905e035a12da18106e0ccb6b4257cce9590ee3545b8b52a633eada8e2724dc4489b0ae54cac8bb1420740c869abe0ccb984eb4e45c5b8af4ecb30272b62840e8950fe1942c8530661eccf)
(br 182
(k 7 34 0x18eab95b3120c4c385730a60cbf9792d257c5f8b31321dc3185b1aa26618c0c91716a2643f8210920ec0e81754d6b01e57c9a88905a1a43285b08e0c4109611060ec0e8011361dcbf95b29e2d43f85d0ce18c1f8ab02e1665ec289790920840e8170d2354188af2b255c3285708257ca78b50fe16c1d99103e0440482d70c244c281716a6995351c60d3b)
(br 72
(k 9 41 0x4ec8956411e0a40c8012f431877176284298790d11121742984f07200c628ab10a1dc098bf1762841b83516e28e2722155931ae790f2be0ccb30a38e92cc6d0b9ab2b4aee28ec08d59d5392644bd9652be53c878930ae3d89a95928e284a787f25c54cb498728e2f43a8292c22b2e889329e1642ee0044287f0f6195590b20c6e8a728b42763a5772c234ca787f1261e58130454cb4957142744a3a073d27b431bb22e61029c93733c2dcab91704e3a46282b17625c408770de114188af05202d352721e4b49613065946a8995dc0ee2243c8b72d21bcb29610c22bc3d85f0b6bb9cd30653db328e15cf4a1540e7b4f19c92bee59c70c08b74ecb995f1aa594878cf18e1fc2e69d9331aa16c2b8cf18e2043f83f4dc29e14c1582500225d811d23544d895112204268312765a5570ee2d218c9da7234a5ecafa8e16532214c1c8790f99822dc3181b0be15c29831046b99fd3b66eca7a6e34ca391721e664eeab2d08b496130e284bf8990fe51cb291719e2ee5acb28a14e49b9c77944ec168130164d44ed9928e059b863386361c1f9570a611cbb86287908e0b5db21e66c20c3c8770562dc1e87b0c217c2984716c4d433c3083304a04c05ad651cc093b34d5b)
(k 8 38 0x16889002369c918e1942d83f07612ab480d12e20c19b32aca1740e764ea9cb3166c4c69612b64e48787503269c5e94f019cb373c3186b0021343284507e0cc4bb0e17715f00eb488781b0021ccb3564d38bd0ea4e9ad0b20bc87b0ea0bc0b80d5ccb32b625c2d9b11d20fcc1b0233c1893543f8510223486508a1376045590f0b63541f8b71061fc1886507608c04895112276b48811424e80491858b26e304288d233c098b30fe10c139612be31c5b82913a0445a82308a2640a97a4e42689a86f02a134168810925dcb58c70fe16e3554735a59467b5209b4ec392c28629810c6144238075dcab94f2762dc4f87f0ca0ec1780d06927602c448e90560a2d098281c2d8ab99e9b97b28e45c878b285705e0ac599471a2144629e339260c878972d2ccab25785d)))))
(br 112
(k 0 0 0x0)
(br 94
(k 9 51 0x15703e9d831e3e8810c60f41182102a2e43083f03e04c07b7a1fcc39932be56c6086d2da6a4b9961136a99c70922ee3044787f0b62fd473a26b43285784305e09c0fb9aa39f11220b4069d1432124e487f0d615cbc87d07a132d687729e814e09bd36a684cd9831d22d436851032624999b718e69cce99721e2ed8119e16654c6a8951121343e8770c61742483d06a005370b31aa2042195322e31c3b94721e25418aca10487f17e2ec5c8c71361842283f026a996b2e65945b87b04e07d6f45b81515e1445289100e1ec2b84d08a0f413a9e5856903d95e679cd26e1a5584cb8511d2654b28b50da51ca78c70febd9933d6195411613123a45a89d1021341880d2f2224a09534d426c274188131a63045f845022244e384d86d0ca114188230420756554c2743187f0f616cb49725ec2f21c423aa62043f85f17e2dc418b90f618ca7b5a2bc138a78390e20b4af89f08e2944d87f0c609460ac22ca0b30c6d294f18e07c3885b0760b402957176314dc8650c2b09e937e1fcce9331d22d436b9a0c38dab285c8af6f4268450810c211c3e8650b6015611822d4d50ab95e18c2d8bda826fccf99b0ee1745849d4dd39)
(br 48
(k 0 0 0x0)
(br 214
(k 6 37 0x6d51ca990f062b69354027ccf09c537e694d19e9306004678890cf504ca8d52c27b4ee9d93aa73cda9b335e6a4ce93926e3a422895)
(br 182
(br 38
(k 7 29 0xba55b0ec687b18e2fc1288908e0ac6a8d315e854f49330ea304b48998bf0fe1cc1f82316e43c3b8af06d15660a668645b87705a1fcff9eb2b645cc489b17305a15c2884b0669d9e93c2774d499d32a0055934e61c6781e8528ba9a848ac2cc8b49410520047d)
(br 30
(k 8 34 0x6f214628890d61942d8410720640380e4b90fe11c218ccaa623ca79572940c4d319e2fc2586987908e1041f81900e33c4087b06a0c411805244388344348810fe1bc2f8570961241d82102e428b504daa6528cc95e3683445f8070f61dc218190ca429d130a564a787f0e21041a8235842e47d2cc558971021c42d85707e0cc0e81b02e1fc579692ca57c678bb21e16414a368534cce39a532a584a09dd352674c48010ab83f1b45c9a91762043f85b21433c3f8650be0e4138011f4c7)
(br 22
(k 8 59 0xa386b0861042d9a21724096b1aa1fc3883f0ab2a62b2a38da43c0da528c50b60740a811002ac85744e84d06a0b40e7fcfc9eb3ae77ce583702671ce29a928e1a43183b0463545c81717ea99b10f61240c9a530e60c389812f666cb995f0be9994f09113e1bc3285b0820fc1d83906e0c41281900aa09952f233c1a819c558313161fc3b8651421d42c89b0f25e457b32784c394f1a219ea0a0d28e584075814d43e83187d2ae43c138bf0e61c4238d507e33c258c718226c3f86387f0e2368a0aa653c3b81328e21e50418a6a6540a53043c86316a1a4238190263687d1aa45c40857042004c18cf0fe2fd9b0a996637a0e41982100a074c14cdc1)
(k 9 38 0x2e62e86755cd89790e226c57a6a7f4e39a33222cc2d9a53122fc3b9873065a4b289905d57c999a933a56c6a8ab05a5331933565e4b58731120dc3b8630767241782302e04c9a8d517e1246d2c2cc869a2e81cb295b54c18ea08b91f40d306a0640780b66cc898e834e28b511220c388470263546ecad81717e0cc118b2b0e0143d99108e0ac6aa2741a7143881916a2e8cfaa66c4af8690b3585059eb0af12211c15817694a08355a51f54715b28e15c1c81b1a22fc4c8490826043885b04602c6789a8da5ecb08af0fa2254f0ab17655ca09351061bc2c8510620ac332ac95f28e13c199c337a68ccb99133655c4b87f0b60fc1d82b1061c4698bf17425caf06d1f4a9a762a655c9d97f2f653c1294717e5843188130a1fc0280133a2944d8490f660cbb8a10791a62dc3a84107e094a78cf41e66cbb95717e5e5ab06a2bcac9331aa3042b60146aab209b0820fc1c82303605dd30c72a61743385b0ae0fc198173146a8113da72c8b8da6c4d399519e6343a8591665e4c398101b5bd685651730ae1642583f07654d3b08517e16c6288f00a2043f87501212420825046b0b320b31a65cc3f8354ec6387702ad8f664c19792e6584ad83717e0fc6787f0e20d44d93b54ca799f5a43e81a0ba1322144cc9a823012014d105f2e40087d182c583697e82cac85b85f0960ac6a84318e1a4608bb0e218c2483f04a08c0f8af0ee14c0289b12e0d59d3e22fe2bc498770ae0ac5943e80514aa38a39532c226caf9175640ba428a50faa08cf0a980921e2e89703e01c028af0e226c2b8232829a96653c1d))))
(k 9 48 0x16a2041f8370322fcc29af2e651c4c87f54caf8c116e2a6ab9f93d660cd599b2b64dc5084904902f89118e2d4528770920657710a0ed3340e71cd080d0ba56ca09170e201c57d6904281f00a26c3f8770c61742b83f0aa24c2081101a1cc5ba6e1ec24a7219951c0de20c3495718a18c2d81900a25c3d95f5dc42a66724e39a12b643ca09170ba01c3144888507a1f43184910634c1687b0ba9c80d185754ca87715f272b488a6244783a4811561544985713e9ba661f503a033a2724cd97f2be2144d8d30b60ec068970fe1ec0386988f0fe16c0388310a1240b87d1361a41d81951ce39a132a56c8794122e1dc388b52d24aab2026d7743a835039fd3b6724e29bb03e6841d9853366542b90f3da18c5a89f12e1c43481955c18eb9a72754e395b2821dd594d40ba07a1742b84904a07c008b336e624d19a101a45c6985b12e9a9695642c995272814f09d93966a47498b30e5ec3e875604d382cc4185b0aa0356915f14a26424869aae1fc32a766744e43681d1d226422895092a98a104912e20c498772be7c4ed819322074e89bd36e65c9c8b50d27a43f8e905a704288430da19457ccc9972e62fc5586d0a21344cb0a2842042484706209c628bf1422644886d2f619c2a82d0460254f33a06718a1342183f04eb4aa6a0859805065504748d51421c41f82d4dcc093563404f84107e0ec0695b12e0cc3f8770ae2285d08eacb3255cbd9e13b2744e59a711e684ca99331645c878a50e21643021320a40e811012a09d10feb082d3826dccd9972ee144ceb1a2b23045f8994e43698716a1d5cd42a83c9d))))))))
(br 124
(k 9 52 0x6b5a461c3683358406820c3184d03e11c0d96730c4c86d0960049a91716a2a44b84503a504ce97e51c998c911217c4d44983706645c5585f00a504228b70a609441ab21cca98c10950ee17c2884d04a27c5ba1334e61ca391701277c4c88312612cec84524412c6a95308a264198fa2142a62ac2eab220c4c9412c259a1541e1949d018ab5b7ab496511228e06d4130a20ca986514110619c2f80f00654cbf0c51666c4d39a133e5e4b18372b6174c4967176504328391563245b8310e22144482506d03e3e9dd2d254c60ac25e80c94112a224098710ca1342083104a16f6f4a9ad2688046c68570a610c1f83b066064a087500a9c9331561e423ad24ecdea1541e7fcfc9dd3b2744e69c735669c549630d24d4388c1132224368650920f4129472a64e9ea0a099916625c3583d02e2bc448730e217c278b702449f16e28c34807112cda6a479631921940e81317a6fcd499d32a45c128195bd059dd2d620c3e84b074c2195f0c20b4b58bf106d2969504ad94f346664c89892b20ac038c10ca0349aac222e13c249aa54c61c608071261a4328630ba16c2c84107e0dc1982d04e0840280107d02a8fab091e6640982d5a517e244328590a20740c96b09a124068050026a9973ba6dcbc9530e2a3ada2c65acb28c316e584a78391361342184103a344178690ca0a4008bf0186478970b60d425825042064d31361fc3083b4e4328c11a22bc4f8472f42289c9591ea3445789f0fe0940e8190262ac548a11021d43785309e1159d2ae1660dc1387d0729b99919206d665350a08dac699e5ec708a5)
(br 122
(br 105
(br 198
(k 7 31 0x9d00a23c5b9b135665cb18990ca16c2483d06604c019353025ac6a8cf15e254145390726b4709aa19c228150ca184218410760e41782d0120040a5573325b45d8930b61b4a99672ca58c8e8d10f202ac9f04e07c0d81700e0156f13a54c5483d0222d4b32c60e4098d50ca16c198094ecc0aba2da11c6885b0720a40195b16a1e54f)
(br 142
(k 8 48 0x5bca98d1152aea2d41a61c3899b18282cf69e73c274cdb9ab2be714dc9b50aa6bcd199d32a64cbf98f2d60e46a8b90ee1ac3283be5993e5fccb9570e21841d82f33a08402809ca99b33ae6745b93e614d199732a5fcbc8211524799b30e0644b96307204c6a8b90ee1ac3283302e31cb5ad26045784915d03931cd199703e24c2a8450820e40e82d3222d4238030022143e99330e20c338630920ed8b2de2bd812b6195149fd3e2714ce99531e5cca98d50622e434a8e53c33a598495042d83e8470860fc18829016014cf)
(br 214
(k 7 39 0x264288970820342485f0ae0640b8d50ca16c1d8d10c22ec098af1060c4c28890e21346782d16a31c228710760c49f19228c4486b0ca0e40c8170260e11060c40baf2ada173565acb183316e12c6a87d21e2bc2b85cc2584306605c088070c69d9532cc4e4b98650ae12cb295f33d5d15b674fe9c50510560a41081f026a09e136a6bcca8b9)
(k 9 58 0x91002a9935342654bf96b12e17cc38b70a613235467aae2bc54c3b84b0920f41880116a0cc0c813112a78aba8e774e69650b70c216c208cf07e25c4184d002a08a78d5266d2807063c6089307e065535a4d59a934e2dc2d9a1336604ad85300e51c9a8990920f49d0951f4304af85f36a6acd49a7322244168293022642483d4e4708c908a0e4268570a60d41781d27c688990b62240a85d33e8750da1741612c14a073ba764e99c736e814d99630263545a8651520dc498750d21842183303604402834256d390d209cce9ab0f2044648a373cee963362184c881b2ce344608052f266419aca03393e56c6886908a0fc139d336e5b4c39b335665cb193909604c6a8930ca10c1c83706606c0c81700e9db12614638af09f16608c6481902e2d4328af15202c498770ea1ac348610b606c0880557c11e20c0b89904a00c548770ae0a4098050d2ab98930e5fcb18930c216c20ad668c03f132214308270ae24c2584105204d6b4e4c38169921e4af86d2da344ceaa62727e4559d53a66c4d59a51a21b4d19b333e66cbf9672c62bc4b8790c214c70a6627255c3c85353cc081a21e43285b07e0f41983105609c0c8075bd3b2ae0ec6494f2662ec4984b05e0240da4f98282c308390265ac3429c98e43c578625a533c28c318570960fc1982d056a9a6a09d19218c239821bc2e85704e02c1d825012072c29ef0ce61c3e93b16a20c3b8305c30a22140587d0520743c8750c201c2984b08a0fc1d819026044048055bd14a1d3fa7c4f29a50d25fcad8312a63542d88951d5d))))
(br 101
(k 9 31 0x1022942a8396743c83b06d1261144487904a1742a85308e3241595d2d6b48cf09a50412e08c01b320d23549d1a21fc6483f95e384678528990ca0e42ac6d28e774da89d12e608b70b1a8213a55c7087f0ea1cc608c71024e49a8d554c64947674282214318690ba134a987922e33c68ad2d791e0a613ea98b516f31e2ec5a87b0920cc4785707257c61cb987d03e57c6a8cd152144398490720cc0c803102a9a762a656c3d84908608d6d3562ba2d4298c91462644188105a0653319c609ab15218cd29953265ac9988f30a3441c8090aa3245c8810f61e41490f4d46788e96d2be644b587d05a5947081902633c5b8970be10d413022bc2be19c3185708e10c05973605472cc36a1a46a8b505bc9f4ccaf91d36e634bb95b1aa4ed5313b55c046a9963152094648b753d691c20b42b6c4aca2deaea0730213a5053559c3345a81531e1f4348550b68b996307e024dfaba9d94135e5ac998cd5bcdc8b794104e295470c16d430e0ec1593e55c9c85119a05c5d87d0e6194248330261ecd58c71825ac0c85b4a51921244d87d0ba0fc0c80900a1a4cf3122d45ac648991261a41d82558ca3aa623a6042490f2ae614b99652723845489b08a0fc1480500213e4ccb582d36231caf9471761841983103205c008b7092668b519e052578c12e579)
(br 76
(k 0 0 0x0)
(br 157
(k 0 0 0x0)
(br 195
(k 0 0 0x0)
(br 91
(k 7 24 0x2d64e8566386a8670fa13c2583b0220044742e80f12e07c4787f09e1041a82b0360440598eab9d53826ed5d3566549a8b90ee16c2a83b022024ad9571aa3344085d07e0c452a8e59c05d20cd153c16958cc7166a0807d02e014c75056315e2ac5489f12619cbb)
(k 9 48 0xab1522844a8710aa1241882f04a0740d89a85904657c268950fe1c4108ab2ba214248252b645cb98e119a2bc2f85b0764e4a0ac66eccf9371411aa22e5a4b29531c20cc528a10f61942280d12a039204aea726356330256c648bc8bb2a6104479af32a13cc99411720ed3533e0ab26a005412ba56c708d51922545744a84f22ea98d166464c5d8b914a25c368d10a21142083b04207c0d80f4dccf33651c0aa10a08d330fab496f34269cb295d142004408973363544a98d3021c4248250ab94103eb6a6a4dca38e12b63447905753704204c8b8bb0f61140cb026e4d79a933a66c4b81d12a0c4008a52d258c878d51722243484b0510069c81441081902a04d530d08c903a005470725bcb584902e254b49672ca58cad91708e1ac6a8a3574fc9c734a43c6783b04a2c643c20849076034b582134a9a9cd15d4dc2a62143f8750c2074088da9c99d062639b5304304da9af356654c99471721f45787914a15418981023d9d082084068091522440e87d0da06c3284d31a1e4578292945595d336354ad8c115b684c0957352b493a18e11e5acc98a305e0ad3331e19c31ad287cfc9df3a271c409ad3565ccd38e113e224508491061f553416774c6825036ada9a9cd302594548970be302a38479350fe0cc178d58a90ba275473e6634b996714627c448830ce18c18aba16f026354668a91462043e86b08e0c40f98ead81464cc4a8571e46a8d106e3044f8830fa18c0caa62bc548970be04cbb1410fa05c0386d0460144b84d274c097b26a0ac508810e61242283906a0940a80f07711e13419aba5e4b282f026004578cf176639b135663c7089f11220c338630aa9c98316a1a4b3)))))))
(br 104
(k 0 0 0x0)
(br 182
(k 0 0 0x0)
(br 112
(br 142
(k 6 30 0x4885f09206c2e85304e144268390660c416813082698ae82bc0c80951c5a95b1761a42fb027c4618b9312599572c61ec3593333a4dcda86987d0de0e417a8260c6a82a91253c354cf)
(k 9 63 0x2045785d06e0cc354c70a10465f8c33062d41f89c99e66c308390508a502a584ee9630b60f40087d32cff9e530630c5a88910a1a41f82517e33d410b089135266d3931660cb395f0ae45c108c91560dc3396f112184a98790af0720441081900214d3b06151c2cc9b8850ca1842083b04a0054129eb2814cb302e0342042e84303a0140086a81500a00539336654ad8c91225843e83733c308b18af13e0dcbf04513e14c1f83705e0a41081d02a628c329e4ec141114298390660940d96624c1b8850ca1842d83b01a11c529530fa58c5f81f2b630c5d82941981702600d9915e9d83f26653c9c996ac99a624c089912a23c3a8730de0559330a23544c8730ba12c1e83303205c09b4219a314af08f156c29660865f99b29e43c58d5b0a60ec15f08a064158013023343f85d02ed09770a30a22442286b09e05c57caf402794ee87d08f1462ec488450fe13c0c82b01e015774dcd38ab15232c2b82686d18a1dc2c8390022ac3e85d04a084299732ce30c5d8a90d611c1581f01a999ad2b61eca984dd6b4e4b321e184b1a073366344298e60c5a8b183304d0da07c3486108a0ec1081b01e0153729e59cad99eae82f2368c296f0a20c4038c90c65ac1e8cb12220c2b8470fa0b44f9613ca0842ac2eab678cb332e09a5ccce9d137a6c43484711e6acc5979066014af80b22e32c5780d15215c10a7255c5d8598893221e42b83f0760b5532ce58c61823c6f6841396651cc096527257c5185108a54c5d8530ea15cc2a073ba70ccd9971862143084115216c2583f05602449856cb78a301678cee9812be54c8f27232c5d83f15217c2584503a01cac97e45cdb83d15e58cab83b4eca78af8af10a16c1f83b05a0245489f0a66790f1474cd5d3ce784ec9b936a6bcca99331e50432855092698b9))
(br 105
(k 9 43 0x598690b61041481901a00c9112e20c358170fa17c268211522b29c89910a50433c3485118a2fc1a81314609c088931822643b8b30c20844b94712260433c4b9470d2614ee9b718a60449863564bc85bd593024cc878cf0ee25c3584d06a04d99023ade53ca38790ce18c1b8b306a04c21bca14630426947152264bc8972be4cc59879066085530ac9dd3a66dcd89a52fe5e49980509a0d40c8131aa43c2da727b4cf9993020a4ad8990f21440396b0ad81500e4f8d50a20e41081751cb18cf68c6045923c3483501a1945984504e61c2c98122e18cbc9732d659cb193319615c2582503a2644e8790d613c1e83916a0cc0c817026428429532e651c999171962dc5a8930f21dc3184b0860e41b83503a06409a6aae86d42a8cb16a2a53913216c4286d0c21442483926a6058d17207d0f26643b8c5574c08b90ea12410b5a6e41669d95f2b679cdc9af0ea64c6587d0aa04c08e6141b8334ec3e85712e1ac0996333255d059a937265c658af0ee075693466742d84906a0e6a98cf1aa5ac3283555d51c6443e86b0aa0e41081902633cb59630e257c2d95b1861946a9810beac85a54108e0d44c867042354618c50e216c249590aa114168230220240195b18224432a9e4cd1d)
(k 9 61 0x1fc0f8112055910a284b396321e1a46a8c117e2d4478195bc4d8930c61742c83d15202e902004068971f44180f2c61e41b82903245c608bf08e27c1782102216aac8b326a764d988528e2ded3981126164ccaba5040990f21243685d08a0fc0f93a044a0a133ce53c598a127c1a81902e03c6a935266194198132d62fc17aa609f1f5ad1723f2c399d33664cb98a110218c4da8288504a053fe794f19df07e764209a93125dc5f95b2ae1246288509a0440221b5415a4db899086354d89ad3320b4c09792ce58c618bb06a0bc0a81301e4d4308550a2c69b907204ead20fc5d82300e2cc018a31061141a81f03a0540487d0a20bc0893b32a1ec3986507a084479991321240b9590c20e40795718251cbb96b2c64cc5083305a04d5301cc2c85b2056928e14c8b8a10d218c169aa2a62bc4c8bf5e43549daba6051d002b922ac89709211c22a6e5788517e14c198050022f4478c13c669cad85907258d5d09bababc9813d6784e89b936a6bcca99331e26cc28b914a104b48cb0a789b0f61a42d84700e5782100202892257ab2774549c533e66cad85918217320c2d84705a08c0389a8011aa56caeac6774e299f33627c9b8089827345997a6d420a720ce0ac0d80f0162d24d42286504a004f8ac6a08579636343a85516326e1641c9d53da734e39b33522fcd0981092574ad9571aa244388c12ee14a26c3d82103202c6a8670ca15420805002ac99f3366142ea3a6797f))))))))))
(br 135
(br 115
(br 156
(br 99
(k 9 49 0x4cc408ab0de172cc84d15a11c3d8371321bc488810e61742784930a0a4058408370560a4089aa82cff9f93b25d4b495f0ee0ec708b510a03c3e8714cd7719e26c2dab25947056b3d62be4d4488e10b61442082d0125a4b5aba584bc8c50812b216b3021b41c9262ac2f80115a27c2082102e33cce8a127a72cd697b2ba25c2dc658531367fc4b86f2f616c1089f59414ad99665dc70b3257c5e8b51610ed5944d84105a27caf95d17a5acb99a310a3842bb86ad8498ad1422644082102e0044b8b31622ac1fa820598811721ac308ed17a2c4248a11221041695b2b23843283f5dc8f0b615c1b81d03205c0980f0558970e61442783103a12c1782b006d780f24d8b90ca2c42f82f2c20ac1381f02202c006629662141faea2d40da4986507e09c1098203e4e9b11c213a09c0f9a64785302605b05e298d316219450b8ec99ed1161dc2b62043c84f08e0fc1991eafa171765cc0e08a110a1dc278410420cdb923cb08650a2504358111da5e4ac91705efb9772ba2e44e8730925cc698cf03a0645d85f0ae14c1b82703e04c0780b5ad53)
(br 105
(k 8 53 0x458ad04783305a0a40882100a9a83906a0740c81500214c06ab2794309812f24f4468790e214c1095f0a20f45a83906a0a4069d22642a9b92ca03c559d32c2214568d507605c098275531aa0840e81902603cf537e32cc109f18a0f45a80515a1c42a83b06605c09a2e5fc17856818523cc154cf52ba45c6285b0965e8b906313e20c3886f08e19c2d85309e07c098ee6c4a08af0e61ea0a4098c1412794e99c132663cc097f2f2684b094101a00c5c8af10a1245e44588d05e0ac0c8b110a1c43185b09604cbd18ab499531a38420c2384113e678c795330201c4189d0de11c1ad7316e18c2ad5b11e0591321c40b86904ea99851621542789d1963045c88d10a144149352b278ce99a5342604b98af0a6c9870d5b356214d39932f211ccc8c52824d4578735fcb3)
(k 9 48 0x112408ad132594018f508e0fc0d80117a27c4688b00e20c2d85702614cbc9752c25049a82b0220340f254c4e9aa5989b33a2841992e4e91ea5286f48f1612cc2b8412bc224911da1c42eea98b10ea1c4258bf89b0960e45b8b11321d44783755ca79a53865746a8a10920fc1d8253143f8bb8ed1361c4379c32ae53ca987f0a24b8a98990661fc3a85f0720640a80f15a1f43d86b0ce1742883507a1bc4584b3844286a8b92ea504658c512e19c2d82b0760dc59877c5f38e654c18011662343185b08e02d53386674388ab33ccd95b09e2b65e41e9812d64cc8b8b70ae0b4528890f605c9e97b0fe624d699115e53cc29590ea18c54c4888d1161fc3885d0aa0d4079d204c559f52fe28428830e44aee2bc3c8470660ac1180700613a22c1181315e2843a82501a5994f0ae57cad9aa384a08f510a2a65ac708970fe164cf0cb1aa5f4f89725a8628e91621c42e6ab9332d2594358350023b44387115e2ac44afa60c5a8852a62c232c5088506a0bc9e9665fcb595f0c505cd57314a99792be4f57d1ea264448850a23686313d2a623c288b704a2ac059a50be0244c82904e1144e8750720347a84c972284df9a333665cb58b1122314ab94f0ca1842083f0760b4d50ccab655cb999b2665a4af8e78b11321841c9aa144d688910a194318f522c3f8438af15a2944f8851061fc388e92f42a6558b12f22bcb59692be0cc748b51960ac0c8bd10e1542884b08e0bc0e8b933cc1)))
(br 96
(k 9 66 0x23c628bd17625c3f87102603c5881b5690aa1341d8370620441481d02e04c07a667a8953c6734289ad12e7445c8790a62b4d59831a2234528bb34e1940c879d6914a25c4886506e06409ada71ccf97309e3b47487f19e2644cc225af1321fc248cf2f28a4ef9c5176034b9ab22d2c88b4ae211e5a44983b06e0cc0e81901e2d2b59cb38e1fc2781332661c5d85a83716625c3f86f0d6194318270360657935a69cb98cf6f411ab4b621590ca4d41d91e734e49ad2e62ecd398f02671c4cb3255c2b256ac245d533ca70cdf99715e2843d83b41282103204c028592e5812ca56c45c1bb0b214c2584703204c06ab6cc971564c8a270d26ac5d8af2e6144bf88536a2c42cd6126a5b4b29f539e6c4c798b17a16660c1d82904a08b56c4a87b0d209cc091e7d4e99cf3220f60bc12b6a2ec429bd0b71061342080914a27c4b88d0d2144128855646787f0b35ccbb85e87506b5f43f85131e0ce2acbe9712da34c4b88b0f203d9930e2dc58a6610a74961025afac5ad269c26a0e45682f1da04c0789316a698b495f1da5c8d53b66ac4b81955d3d1970b26044387b01a62c1d9a72f632c0c8130769530025c8951161ec3886d0ce18c2584707a08c0ea6a71c2c44a8673145085cb4a30605407b52095016014b95844c8e92ca56d4f)
(k 9 67 0x3da660f62cc5089f1361c4238b11321b4348670ca2f44984d0e615c3584f0820ec1b833354439bb33e68c4b9a734a62c4c99b15622c2e8590ce63cbe85b1ea144698b710a20c3b8b913e1b4328bd0ea9998d2c261c528cca2e64419d10a1b41bad21ac3385108e01cf531e19436ab4baa0cee485eb4a2d22658d2e61ec674b98372b622c338a100e1ec3a86508e294e938e5855f32a31e1ec3b8730ce18cb099932e64cc38b70de5645588150417634c3480d5a4be9613fe7c4ed9cd386704d399531a5ec4987502201c0186d0ca2c4528a113625c3384f55c57d750af85b03e67c4d8750de1044cd8b42e854c39915a44087938e70cc79732b655c4c96130619d5304ccd32b626c408070f6b4a9e1621542282d01201d350fe4e9b93565e4b28e115a04c05e912c48790aa13c54c54c689725fcbd8bd15ea087b2ae6744c8e933665cc096516e565753ca77ce195b14216456cc79832e22ed3d29e0ad18a2dc578991261fc3d8175d4f49d713e64cf19df1ea999db1c23544a82fa9994f0aea996b2ca45c0b8cb13e2dc5789b1322143f87b06e024689570afaee27c3b8071a61fd3d19e56c70aba5a8ed)))
(br 118
(k 9 54 0xc117e2c42396b27a04c4a8210fa1cc2b83105e0ac1381d4e4749532ae59c36847afa67cb89631a21122c4b89672c63446283f04a04406807006594498650c60dcbe88b1061442390e0740680917a2b4269cf3866fcdd82100610e5b8ab933176064f531e5cc8b8b10960c42b49d02617aa99c708f03204c078052fcc16bc2749a811e1442481901eb289d0ea12c2082b02613a0ac1281902603c03ab20c49a98267cb590e1f4c7b7a5b45382ae2ac4186b0960bc1581902603c850620740489d38a6ecdb82117a13d23c5594f3d4c10ba15da10589571ea3443a86d0a64481575bc8f2fa314498b117e13c5584b0620ac0c80f2b204ea9a727b4cf9710c09569e9826c5931920488270460640a8093053918a16c2b82f05666829c0790e3d4bc8ad2ca2543b8730ba16c2bb0a654c69411c202949b17e29c20825012668b91c23145e8b115a264378351522543a8734dc2f41d83305e0840e8170263d40b95d57933a6fcd999516e04c5880918a0ac1299a5ec4b91717629c528a9aee6244a87301722443a8610a21342480156d991e42e48b40a7bcee9d53926fcda9a7316054be97b26645c668bb14e0cc148113845ad5f09d1a6ac9b14e4b69630ac8f51360d45c8b112e1ec3886d15260a6a1ea4e4f59dd3b675ce29bb3726c4d39a332a03cc598930a5b48b8bd16257c9b8c917625c4a8810fa1ec3b8b90e61742d85708a0353d1591161f43a86f0aa0ec5b82504607c04a826381a20bc1282103605c009a603c5e97916e2e49c97b2ee4dc5289b12e608c517e2543e98660c5087f)
(br 122
(br 77
(k 0 0 0x0)
(br 105
(br 96
(k 8 34 0x6e4378670ca1642684908a0ec1886105aa991e5ac5989d3be74cd29a133665cc08cb16e14c17ad62dc3c80515629c428550a612c1e83b05e06409a9e794e597f1aa19a29c5584505a164598910f21d4178650c214c26ad29c8c902e0c706611c2282b04e04c08aa663cc09792fe59c3c80f0ce14c1d82f172be8568450760bc1681b02e02557067026b699f1a24f4d881a40088606d2540d803166489a72c6614bc8ad152af8368ab1061845a9a92d6334c99852f25d4b996716661c5686909e1144f513a1d32e5acb1957066024369850ca59c4186908a5d456ab669cb786795f14621c3a85509e0d4148b308e0ec1981b54c2d42a84f19612c538756e4b694f192b2814868ab65b45382716ab88368d109e4f4e68c913a2544486904a00535)
(k 9 59 0x2e412c0786d09a1041580957c418710521ac2784702a04c428b94f4dc9752da0b46683c8170124f5393a665cc98b705e91e1ac459852fa5d4b98770521f43a861036014b88493d25b4a98871a22a43696355d0a821d532e2d78b897d2e61d4258cb0c26e4cb99330a644ba96d0e20ac098cd0d25bd670b956c6485e8c930e114099970765fc368291962bc4186b1565c4b696b2ca56cab8d111a2dd4f02542383305206c2693a5e8d11261f43a86708a0e40a80f19aa0ad2449cd38a704d59a732a634c097926a31c5681d022034038031650c5abe6446386d0921d4688851922a4d799932a1acc99812da2dc558a31161dc2380716a2be1442486d2faada7a6acbc9752de1a429c0f81b03205402aa669c3445c82b10a1ac148ab192334d69ab34a06cbf8cb15e21c2983d026684e99eb33e5ccb68b53fe574e39a73022b44ca6617a14d411392ce31c2a8191926046586b16e2bc5687d0da14c168134d4b31c20fc342ae9410bb2d619c318ad95631e08cd79ab2be5742d8332ae2ec2aaa634a3842596f0ea16c2b81701e31cb598d11614c2784d0820b40e9aa27d392fa3241792e5394d4cf))
(k 8 50 0x9b84305606c18aba2b4388330420453926645c5d8b913220c3f8af0d229c4788d0ce19431831c14825574d799b3266441a96d0a203c1c81d02a9e96b2ca29c308c90ca0bc158130afa7a6086d37233434ad255cd286713253c4093731e3845c8ad00a4b335e784da9b135616c2083b38262cbf84f594d39a534667cc898f2de5ac998a70d255c06d2cc20813002d9aa6714a78b916f18e0756901ca7a1b4278190122744381d12e1e42284105205cc1132372154709769c9aa60c18e14c2082d0263344086d0c2134579aa57c6588d1061fc5a8b315a27c42803922ca108a0f41b8350660b41881d03605c04aba2341081501601c63cd526e2f43880508b6acf39d53966fcb48cb15a11c0886745d8b716a29c4f88910a1c43f85755caf2be25c3482a851305391926786394f1922c44685105a3345e88116a27c4187f0c615f1662c4468810da1842d85108a1045783905a074d533cd114a504ba935)))
(br 154
(k 0 0 0x0)
(br 182
(k 0 0 0x0)
(br 105
(k 9 44 0x18e538429725f4268d50760dc198050d515a27c3886709a0e4ae82703606466aae68c5f88933ccf99130e5fcb89672c653c3686526632c6489912623c3c8770e606917e214388650aa13c268250420149d1571965d45f8b50362bc328851061a42884d06a61c5891204c068031720f41483285509e11c108175a4ac93a354f89eb3d2744e39c5386214de8b507a6041481301a00c5ca7a2fa369ad32a6344c84e4ae9933326545f8a916e28c4585906e0853d066598ac9810ee1045196f322634c397f2ea1f42b8a91321341f89eabe5ac6286d0d26b5332f2384244549d138a704dc9ad32a614108c11461d42783927a674c89892ea5c4b39631922fc3289f1121c43384d08e0dc3699e17513219c2683d02ecc96f2ae58cb886d0b35f55b0da8e110a1824995f2669c9db35a68ccf95b32a624b89672c6324598990daa98224cb0da254458770e61442385f48918a04c5c8af0920a40880d00e00d5731254c708c9132a79413a4688bd)
(br 97
(k 6 34 0x7d0a60f40e81b02e015391722243284133d5906e0cc628450d555cd19712ce3442685040782902601c548830ca06ccf4dcbf97b29e3244c89311e1e439933)
(br 112
(k 8 33 0xcf0284c711a20c4087f09a1659901ba8267871334d087d30e3a46a89912a23c3994f0d22de0f4b09fb2be2c44c87d2ee1423e667c628910ea1440c916674529613de79cc09370e2162234228cd14a084b089113e154b299d1762a4d995e57c2383a4af1161741b8850b2154278330420146699d38666cb0ab26b53715221c1f86107a0bc0d8052a670cd899f33657c8b87d09611c1b8330620740c8cb504cf08b14f0d21241f8a90760941181f0220f4cb2fcbf814e1642784d0565284908a0fc1b8233341d82503e1f4c74e412a20cc68c918a0157330685d029e13b631c2786f48b54cd69a32ce58caf8d1574334648b913224c4788b0e61bc8915d033493146604228210e606cc7116694c498366513a0b2fa344648b916a0442fd8715a58caf94f22e2255b)
(k 9 60 0x18266cc89792ea5ac628952ee18c3085d096042b66a989511a1ac1e86288d17a2dc109721d4388670ba144278458af0820fc1d8332a46086333612c518474e4ce995028c308212b25dc5b8a113e1542399d2ea2cc4b95e6a45f87b06615e9e82c4238450720dc198015cd5d3866c4d69a7336504a995b09e9c8599531722c40a9ab2822fc2c84107614c039526fc3a89c9829b865cc684906a0b407ae60bc1581711e17c1c823002be8a355cae9e338a6c4d499f2ea25c3d83f2be86d089f93de7acea9d339e704c38cf17e2ccad85511a6b4508190bb9526145d8af0ee1842d82507607c0a85b81301eac81468bb02624589631761fc2d4d59630d216c2484505a05428ab20eaaf8cf15f0a210c1f82d03a05458b1a774ca82a42b83d57cb48b70e68241b9b333616c6799730217c0999317e28c16a72be95d06a9e9f510a1825741181f19e2fc598891021141a989026d38af85188305606d571760ecacade2b29989901d42b83f12e1f40e80f0f21842d84506608c348130a60d4408770ca1241d82103e06c0aafa9c95913a144ab9b313269d4f0598a307e0e4b18690ba0ed6f504cb04e81549d5a4fe9e93ba084308194f4e89b93626bcd6853356694cf99532262cc196f2d60bc1588b0b254c6286f02a4dc5e8b90ca2544988706a03c3585107204c326518030a61141282103e06c068b309a1041d83906e0cc57cb5959022754dc9ad19e0e41b82d17a094508c532ca99a729e9c99b2b61d42789c8b927a5a86597e1c4d5025c609331661742884f05e0ac0c81502603caea0940e7a4e89cd38e6e4d696317a0b4349a719e2941c82932d3d356654c888531660cbc8a10ea0d4ba96f2d654c6288b0e21549b8950de6497f)))))))))
(br 105
(br 156
(br 124
(br 116
(k 8 41 0x6858d14f012a09592741523ec2283d06605c028f30af2aec693a754d896326a384678670a21041c82f002157564c59531166145f8b311213c238e12b63cc14c60891062224178a93161a4ca84518a2ec4584707a0e419a76664ba8abb1a69ca091eb79ad0ca8550781501e4f4618350262b64ec3285704a2cc708cf18a2243485108214cd5027c772dc3184908e10c498452bcd088b0be02a134248450320c44485d0ae07cd527a0d47d30e764e89cd36a664ca87131a6143297519e3045f8bb1662c43482704a07408808aac95e2a45188b1061943185d0b214c1988904a16945d5713d30a2244185d09e0956b1575ccb19871661765645993d1e62fc5499d41e76cd38c10ca0ccc3abe4e80109d54d7d)
(k 9 44 0xcf15e4cc378530960ac1081d0260046a8710d21942f8310a08a962ccea153d67244c82104d1220945493d08a064998cf1621c41c8212ccbe9a703b8690560944c85f0860c40d89108a4cc588951061c43595b0ba034b318633c308851f4e113a68cba9631822f45a42740e8a30ae06c4c94119e304448852b619c2e83905e064098011412ae4cc798b311618c178016741483984b2be58cad957182264138870aa13414819002a996a664ca84508619e0840f835026004149aa855078e12ca1940a80f0a91415bcc99652761949987d0ae0d41c8a316955cf198708e064098ab44282cee9c737256c6a81462e91ea982904a0ab03e04ca081b164b32f432e20c79873092c58612e6144ad9d50ee11c5b9b543a80cf58873c2674e59b936227c4581222a8950c213c2682d03a014d5594e89cd2c66b4ca8930820a44ca7a4d4f505f4b50620455913a2a4588710d20a4254348650622ec128130be134178191621c42a8530920a411aae5049a8c116e25cfb1590d54f458871042064bf04a82102ac6a9e2d4588130ae0ec9995f41e71c7d95e7d4f99ef3b222cc99d539670cd29990b26745185304a03cac8992ca54c3583906618f64c2b853026538cf17a1d4c5))
(br 103
(br 122
(k 9 46 0x6688b112184168013a26c4ba99916a19cb98bb15628c1d81d0322ccb78c68b30b60645e97517629c518890e2134088091572b6609b936a5e40e8cd684c98471e654c4f869092b2808b04a07daf1bc6a8c113ea98af07d122644c09750222cc4f8850ea13c268475a41ad73042aa6b193d63c2f54f0cd1aa3043904485504e14c2184906e0d41481d02e00d5712c56c62d53326644c08af096c49f734a04887d6845687505a6b4ee9c10ae14c2784906a05c128de76cd39812ea39c6682903e014018ed97a8a50e9b518e56c5d89f0b612c07abe1ad2b46e4539d10ea13c2581f03a5ba820920dc1a82503a00c458a7007215c2781700a16dc329c1782903604c6b0be69c738031166381ac911f4f88bb0a083502a014b90522bc218a30fa1342584707201c56869046598670538bd02a488cd00e2bcb184d0860a4118170062cc5684942282cf89ef3d67742a95b1ce2ec4581f03604c2f8413540ba5a80519508e57c9531e634209751762241281f0d215c0296309a3843083500664c3884928266456b168850aa114167c4f79eb3ba22c2f85b036704c092231e2ec209810d21842282503e2b4244bd112084c123d6b15d3ba714dc9b132a154c999114e63c2098d15e53c2784b092504469853021f535)
(k 9 51 0x6bc1f952478332ba20c3a87104e18c268510860f41682b052074098e92d23345888909606437a53aae6acd488d06a674c494f0d611ca08e90aa2ec4f8570960ccac80d384ef97316213c0c8133422acb493d26a2cc4b82905688b03270972334448c1214c886287d354ed9750e93ccf68b70b71621c42384b29e714dc9853025d42b83b06e0a40b80500627c5499d19a6cc9e8b52f40b523c91091354e29bf36a6445d85303a564cc8ab0826142d97904205a91e354b3384278f307626a074b903e9221d4269410b23cc558530420740b8b10d21c4dc85d09e0ecc50910e213c2483b03205c9a8aa18a674c89852f25ac798bb1161542783304220c244b90620746137a0b90e219c2d8570960b4bd0b597a2cc0c81312e1d4388532b4a08bb156104ce93d0de22c2a84f09a428244b313e0840e9d21223542f85117a2ec558890c61642a84f0660740b8e90760ea0d41982903a05c0780900e00cb9304e703e9224f42584104207c028e130a1c2548bd3225d41221e8850c216c278470820b4e7372674b087109a12228c108a715216c0798e33444809c5b95938a704de9b533264cc49853025d42d8e71aa07c0781719a2c43a84105200c548970ae04c0280114e224639727989f06b2acaf))
(br 96
(br 125
(k 5 22 0x4889511a0c43a44a93a214dc9751323140b8a906a0740985398e0845c9652c2354308cd)
(br 122
(k 8 38 0x549f0b25acc88b503204c1c8052b44184b13219c4b8870ca154278330620bc1095d06a07c6f35658c5b8b95e4e99b727a06700a2e57957cfe9f139671cdc8d51222b62cab7a09406764e99b53562d4c793314e09c27d5316b0ce0740b80b57cb30e208700a2f8790d219ccd86307607c418d7abe6e4d98d614e27c2180326aa78b28930e213c15969076aa624daf452865099f93ee604f99e518e2ec4387302e09f54c028b75bd0e842afe58c2d658d6f2a618c338e719629c3489306eae873c638bb10a10401aae2a40b8ab11627c4b89309e0ad3d1690aa0c41780d2baa793516b42e824ee93b10a6d4b19752a62e45a8b315a1d4348050952762ec328611322244186305e2cc34855062d78a957c8f)
(k 9 47 0x1c8ab2343885305e0540980f06389f12619c318610aa0dc1881356413e19c318511460c5590aa62cbc93b22e2dc538292aecc9c52fa224d49ab30e57c418710930c60dc2f84503a29c308590a6004129526b4ed1355740b2598274f45e86283c8150266581b81301e014b32c62fc6912a09f0d60f42f8b71121545a89510a4e8a90e219c1c8350e63b4dc9791660bc0a80f0f202a3b4739d323cd68133a445c4184f89d0c619c1584d0520e40a80f0025991e895099bf34666cb488706a0bc0c813015574cb9570de53c208ed1260fc168478ae93a7d4da98f135674fc9d315a16276819026628710ca7393d0970d2274a717e0972be4793b0d612c589a92c62d4498190aa2342b224c45274b48bf0e20d42b2b497527a1e4388690aa0f4148193424d55d1990588055a55d26a1e417a2e74c099d209a4a8ad81eaa6382854f19bf2de2ec4a89311a064ad2f4910c5056054098a30ca1a42782f17a66815aad9da2d44e8970aa0d41982102629c4c89530c21c588bd16a13c0e80929e2dc3284109a0ec1c82d0066a80b339d7f4f4fc9f33a665ce09bf3465e4ba9631762b40e95f29e30c518690ca22cc58bf12a2a46a83519a29cb9)))
(br 89
(k 9 40 0x574c7314429b53124d43885101a2c4ea9d135a6acc68ad0ea17c2a93316e10e14c6380b0fa1c43185101247afe7e4f988b3a671c8b84b3762145d8830bd2fa6345d88d0aa14c0d97318e1e43a84b06eaf85e9621ac0c81315e2b4999224f426454c9e93306e09c0e81902e04c3597a5a9851410aa0d41881502603c0a49a8990d20840e81706e04c9997a5c99105a91e25c578690922b41c82504207c4c84503a04f1e55d3f22f44e9aa0ba2ba5641980d01264cc088707a5a86645584313e4693d0420358d37a0de4f40f819022035af3a22b414c2582103604c069521142549e98e7fcaf85fc9916228cc99872f254c4584304e01cb793b10618c5f89f01a2b4348a912aad82c5612b604caf95944a2ec912662be2445196f0e24ec5d8630520444f8ab08e56412a3c89f15623c4187108e1741e8cb0ae0dc0c829022ae9f93ba754e899d31207c5fb427081e40a80d354998911061c45899a12209c0a80f01213e1a41280912222c1986656f0de1a4318370660ac0e80d574afaa63ec5786b0a6064d283c8bb0ba0245793a04c16e0e41280d574589aa1ce2bc5b88b1466041881502603cb915d17212c2480930a6e4c9991302114ba9331762241c831032055ad15d2d6384d0935026be85f8ae8a957cbea7a7480394f4d557c4f8bd15a1d448847056014b78cb19a2d44286909202c0de0ad5b3165cc998cb2ea20c3482715b11e1a4b7abe334e0ad67544586a8cd0d2124238350169da0331e17a19c2a849026015413260cc8a906e0d41591ec785385f06a0bc1582903a06c0880b00e4f8bd43284cfc9f73ca744e599d0d6064af95d2b62ec3988702e7fd530adaba5e4658bb03205c0986f0d613c248c715e2b4548a70fa1d4109330a61141c8554d4f5)
(k 9 39 0x1993a46a8bd1722647a85e86f13e24c3888d33220c3285303a02c279ce584585570270ca47a21416754349bd3766c46684908e0a4bd0f23a42285e9727748b8bf03a2c4be9b504a84906a04c029d2504a918617a15b00a00c0088d0721e43285d0760d4169d21a414aba124d52c217a0cc0c8130a7a825b95914e354f30ea33a2bc2996135e5045c8790ea1c4e75a416a064099d230c0486919a2f45c8ab0ee1341480616f4c486f16a2358b1161d4269ea2ba1bc468750c20542482903a504269596750a9912b64f48b8c317e16a275149cf02a03c2e8790ae5fce198f3224ecad9752de5044582518674ad226419d3d48f1d27ace39ad34e27cd08bb1061d4298b126a0f45c9992825844c86539c56b0a1410533543a8931061341a9d229c4a8293ecd5812a1a42384507607c0d80d2ac4786305e05c5f88b0d60840e8135bc2fc3b56f1626381caa6584208d517218e4f46a869162224418710aa7384f83905604c4a8191161cc1d8210367489aaae045c098792546188f16e58c9e8930ae1041280555c0f99d2ea56c5f875196604e91723342ac579ce0af0020e40e88516e7397a1d2334638a71267d85bcb713e74c57885082184a09973265d4a78770ea1a43184306a39c9995f0f21242380514e12a22c3094127639c338631762342484103e2a44f8850960d4128050d2379b50e224cf55a4d58274a926a354a79410f231e2bc4983713e19c099ce30c5f8b10e20e432c579d3386704d283b2b230cd69990a209465ca081b02e32c618bb17e15c1a8050024d4738a914605407972604e915d2a6694cd98108e4f4538930ee0dcf30f328254ca79171861c45f83914e668798570a631c308b715a29c4f89909a4d4228933ed8525c70807)))))
(br 174
(br 121
(k 7 33 0x1472b22ac13a43aa60b26696d08ea983905e05cb788f11a2141984719a1bc648b72667acac86b1d25c4cb981156b485a4bd1aa564748c31460e40986f1923345582f68424c4185308a3245b8a313222c4399908e0f4a396105e9e9ff3be6b49a87d0488b115e27c4b88d1161b42d84306a0b474a7a714cc9852ea20cb78c50c254cbc9611524746686933cbf8d1)
(br 125
(k 7 52 0x27c5b96f18a01c5988b0b610c098bf15e0fa0e41b8350520840d8155cc999db2c630c7096119a044adec083300e2fc0b80d1461942083b10a1b43c86306e0a408858b4269ca389311a15c1e8c5031ad21c42188d1121943084f07a0740b805032609d732e21c9d1c2749d906a04c164d53a271cc696514e1a41d258b0a58cb08cd12e1d53b2da4d4638bd)
(br 122
(k 9 59 0x16f052a39c332e17cdd9a508e634b98a33564ed0f9f12c6334189993da734e59c73225b4b59670e227404833e6093a2be5bcb28bb11618cd18b70ee01c2f85d0ae0c4519573025d4d99673766acc39730964d48e8af0fa025793e26347087104ad09fd2fe53c6a8d11120b404fb423846a8d106206c428c90be9d84501a01c548750d60ac6381316e2bc3482127a014c096653d890429822bc3b85d0ae0944e8870d619c1d8210da4d4f898d3025d4a791d1ce38408ae27942d8316608cd0fa12c1481d30e0640b80b0ee2f46586308e1040d99104204da10419466485b2fa09d6f0da29cdfa1b4167a4e99b7366614498370be93e3542581702600c5ba0b40e61cc29730c206403ace764198e74ecd197f15e19b06e9d89d456845059ef04e74cdf83300e6ecdb87734661cc284b03a064bf8cd15e0a4098b386f0aa1b42d85700e6aabe65c35873d3b3ca2d4f49d904e74c1b9b71161dcd999d32205c7386853b2750581b32e6146686b05204c0298d13b354bf97315eab8c70d4abe16f304c58b314e1b4238294cccf94f54cc09712d605783505e0a40a813016244d508a2a44f8970da1842683b70cb28931162143284127657cd280930259c5e8b5106012c4715205504966344139d326619c4999b10665cab8b70ca0256b45681c1f8970b680cea9b13465b44f86b0761913243382f032076324d50128ac68abe664195670522ac324558610960a4098071469d97362d3d5a416f27d53054cb307502e304058035e4cb87101259cabade85cee9d91ce24c1b8134ece99752d65c4a39651aa0cc51d7f36e6040de2440d82b02e598b72c655ca38930ca16c1d809276384148cb17a2d44b88b1061c4308410d61441f83d0661f41882701a02d3d29ead8378624d518239c3a85b0a213c1a8b22144f83d26a734de9a72de58c4186104210c0e89e992634708b315e37a5a9f1356614a79532f25d48e8cd0d20a4cf)
(br 116
(k 9 43 0x57c6488701a20c1f82900e3143485e5c3304e69ab02e2bc458471660cd3b2c6b79a30c65fcba96b12e1ac67971034adea7985039afa2146487d0d216c1d95b51cc69333ea74c67c604c10ba16c1d82c97d23a5ccac8cb16e22c3e8770b615c2383b06606c23a1044585708e0fc1d81d0b61f5a12e6014e29592fab7862c198275bdbf4166dd690d2182c29630cb0d214c2381f0061dd332d63024ec648af1322243e8790ee1742d8252b215c1d8c0b0aa396f18205c5988d11621c2984707e0cc0ea765cd149673a682cfa9dd3b26dcd99a331a604ba9712d624c3586306e53c738972fead93a08a032608c907a16e0dc1982102e034b34f41a81311d2ae45c3b93331a0890da1841489144e824db81311a15caca7668cc69710325ac4b86b1ce65d690e753c5c5470d4b129a8cf54c13b0ca1542383b1262c428ad25f4b18031c23244c88d0d2448c515e10c1e81128e0bb07a0d417a6656c458a30ae0949719645c1480708d1325985995318a01c9d8e113224c4688b0ca51c308590aa0d4178f20e409c5641c8332ccff9fd35a69cd29972c653c5b8991261f43085d07656cb519e104d5)
(k 9 50 0x1792b20b400b0a4ec559c32fe4f514a0940a7fcf29e33be1f4b09ad2e24cc6883d04219d00211c15829012999873025ccbf96b02631c9e91709e0e41081d2ca2d40389a82f04231c5d8af09e0cc0c80b684b286903a1dc1880d2662c43a9a70d61742598a6444480713b2d4bf81327a45c5a4bd16e2acb31c25e432813e9e86f0d21148708f4ec5583705e04c19c2680308e04c06a9e2dc26a4f96b17622c1c8371692e62ec9a9331261949103205c0995f13553c5b9596841d82ac5bad28e855afe60853c4a8850b61442082904e07c0596234429eb4979026d097526a014c49d10c21822d41391d28e1dc3285b2feac853d331a4e68e16f42f40e80d0125842fe1942083f00a5841b89d21c2683b02603404997304a798d0b6c29ce3341592d4b091d1622542f845614998250420440684483689ead254cb28e116e21c3383505e0540980f0796150e9d13626b429839087386608ab2cd0394f1262441f8410120af12e024638770ba16c27ad2629ce194d519218a184cf2c630c0b09324897951cdd96915617c098070d52c22ac6842082d016638cfaae0d631d53384194688c74d4678cc9c331a614b286500e104a38cf0ee1741a83104a16c5a88307609c068090d53845ba7a1a215c119732ce58c0b8cd11a0f40c81300eb7851ce753d5b)))))
(br 180
(br 158
(br 122
(k 9 46 0xbe81c8b72fa5ccb385108a58c688cf10e0ec168251927c96d10a17d17204c578050e21441b82d042064009927146a88b0ee1741589d11a21c3a86d0d619c3285b0aa1141d829474d89811ce244448bf83b1061c43284d0962f44598105232c0d8c70da02433c1481d0366444fa213e27bcea9bf26604cdb85f2fe8546588b305059b12da1f43382f49d19619c3283906a0bc1281902a04c07afa844b98456842d4468450da0b56517f05a99e166bf84531a16d7d0ca59d159f93ce5b4e98d111a2143682909dafe33cb683f04ecc9f5196ad8f310a21ccf95712e064498750021949d0c2134e29c134a644b28cf05e474078d10f23241c8150120de2d43692a61c3e84e9226c4228a92da1ce24c0188f2da594648791a26083502608a16a3042d81b0061140084305a649892662d6e29b12da32c498598cb15e1f43b85b08a08c0a8c9684c741656c338382c587d04e0643b8710be1341284b092104029a32e2f99df0467dc0981101711ed79a908a634b395b19621c34617c0c8132ca41bc2004c397f0cabe84e83cc5793a24c3386103a04591196885059f72fa5b41796519e324148b90ca1141c83502a6aabe16a1141a82d09d0f261cb18770be06cbf96d2ca3441c82f02a33c6586708a0d40980f57d41)
(k 9 39 0x57ca086b11a11c658bd1261dc3085d0b62ec228411560fc1d83305219e27412e0558b04203c1696508606c0995b22e2ecac861049afe33c128973a668ccf9972764cc3084f08600c0750920540782d05220c6f11209405aae126af91e61c8b8bb6bc659e51560720e84e82d164c12e42cd9d1620ac9666a8b71622ac4f8931061b42083f1a25784b85100a584cd99730e55c5d861052094558931aa15c5798d3121741f81913a33c2d84107316a844f29c53720a43b98d3122c44184a93a2bc2d857032174b92821142e4bd05589f304d121c13a2c44386701e02c558970a60bcaf9662e48b9570ba11c1f83906a0545e8fa30216633c1758b3025fc588a306e6f4b90a91460dc498891221f43b86d17e1942d84d2ae0a41dcf908d10e20c3c84327c6791e0a974c2a45881d0862e46782f166c58773026e4098cb17ee1815192679726ccd79992662cc2181362d0a9f13de7ace297f17e1dc0d874c8d05a03d5942277cec8156d42883e891052054588132d516a0b18622c338470ab967066094c68f90322cc3c84f00256c2c4649671223e41680157c9d18619c3e41f83906632c5484d002474c298109e68cc496b12e2ccad86085f07201c378c93ce3e44b833002af91e5fc67afa0d40b42981100e00c11c398590a61341b82103a094f9276474588b509d2cc3e49119e194d53a46341824e8e9abe6c4cc9870ce1441cb16844f79eb26610c1f8131aa0d4fb14e17a32c5589f13b13e124218c71861c45a83f15e22c3586d0b92e21ac1b9bf17139cf79e10ea14c63812a065590de0ac0295e24c2e8330421344688b0d61642980706e0ee07c0880d2459d57ccb8a308d172474518c716224c438531962dd6b11d50455855ae62be1d46386d584c093a344f3))
(br 157
(br 122
(k 9 44 0x8e8510ce2ac3285b02e634228cd1521e4308690c610c028ab8ba6fccf81b99283cfa9b135229c238330320b50b65b8c9096184668671564286d30a6e4c889309204c004648bb10a0ac0c8890ba16c149a132a1f50f9bf30a04c39d5b30e12c3e41982903205c0082e81b032d095b32a6149d06700a558930923780ce134228430660b40d81902e04c0480555db32fa5b4c6817a06c8f55dd33b6624c397309e12c24ace17d11a1c42e84f0520757f1f232c5e89711620c368271aa3420143a85b0560747c8290063446586d0ba11c198170262f56f3b6764e98cd0961256517f58c798468610ba1541a8c98ad8bd08e2744888d0ea1b41f829126634c288767cb68f327cf58771793860a44e8910e20b4c698930e344559b71aa334b3b1e39cd796309206409aa60bd0ba0ac5a87705e09c4382927c6686349f1a261cb688d0da6145c8870720640b8070063e45eaa66dc198d50273cc29c972b6124739af2c604d5f05bd8f12e22c2f84507e06c5593e8a50c8870b605cd9a133ae6dcc28192fe594299631e639c275a13c61d42482f0262dd41)
(k 9 59 0x8f054c6887509a0b41480b00a47b3e0da5941881300a2c2034c29795f4d89911a2bfa170062faaf9826245785b0322c4608de845039f53ce77c0e8713b666c059932e657cec9672c632c618670ca15c2e82f01e1041c831052094c29cf1726e4d89790a204c0de6091a19242815191244e994106a2b619d30e604459730820d45f8b316213c15b421540e8050855bcfa9d932257cc12822ae0dc1a81d03200c258b905e245532c65e45787d0ee04d1d3a4066bfada11ec683042d85705a0645b861274098d12f40b311a0ec3e93a12c2483705a0a40e81915e564e70266a81b4b694112a0944e85d0922e4c6b0a5bc4287d04212a635d517a3446496a0ab8c11161749d10e4f87102e00c8b86304a2cc27845062064ad8933a66e4db9b330e614bc963106504198bf0a211c208392a63546182f02a04c079f20c106e0cc1180b00aab97d42a844b39d930e5e4b98350262e43c85507e0e41791d3ec538578498c90933e49d3022dc36a17c2a8410624e8b712e32c2381501e3445c8930f219c24835026024be9d9372684c29650ca0e55905e7980daad8b715e0d43e83b3a450458912304f49912ca29c7c86912e2a6c68d117a3245595205303e4f8af00e244cd))
(br 173
(k 0 0 0x0)
(br 116
(k 7 45 0x24c3e8790a21141a80757cb98bf14622c3986f2b21dc3a86708e10c1b81301211201c088b53161c4098b90be074008b110e1e43884b08a0ec118cb08e1041f83706a0640b81339d3342658c218091f2a98fb19e8550786d02a03c1cea08af19e8e8b1b7a55cc097f19230c32802c2383906a0bc0a80f25c1f43085b06a314429590a60dc078cb08e2fc0f805126114208a911662ca9a665ac678c9112a797d)
(br 95
(k 0 0 0x0)
(br 171
(k 7 46 0x1ce324638bb16e29c4995f0ce194238391460952e4c896b09a12c0e89d3966dc588c71761925f5039e53626443297519a25c369a1336604148d117214c178133d4af9633042d8572b26e50aa1140e7acf19bf36e59cca9910960bc4a877056334b78c90ca28c0c817026a98a743a694d099b15e1f4299712c62dc588a9224e997f0e702e9ce5e9cb1761946496f2ce58c6397f0ae6a8a99f25cc7d8c3)
(br 153
(k 9 59 0x18502a12c0e86718a1b45880f13e24c488470720d40c8130d628c5b88e84a8b115607c239ce608893babea2709718206423ae26dcc885b2ce2146896f19a30c79810611c218fa2da21c2f81702601c008372e4d89912ea0fc5b4ce9cf0a2134049821723444b88705204cb589311a48a1339c648a714604e2542396b1aa1d45c88b0d60cc0c8130688950a21344883f27cf58cd11606cbc9e336e6a4c89872d63545c86b0c60e41981330427c098b90162145f3962ec0b83587d57cc685584301657c1398b43a865099f93ee7ace587d17a064da8a91161ac0b96637e22c0387531a15c2584307e0a411ade09f5f44988d052439af0922d60cc0f8113222ac0b9750ea16c2b80b2be24c4284703a2ec6587d0c206411ec795f0b60640994f2d42283f0ab0de124288451222143c85508e0540880f305099ce16b17a2a41482303a6d40d89f6e50fa133ca5bc4a8910ba16c28849312368c59b914e04c3b98e7aaa658c3041f4ea9b70d605ce79c532a624b881354cb58c716e2bc2d8571e674cd08578b3354328cd2c630c5dab238abeae20a42180711a144339bb2fe0945589106a05c348133d618c1782300a5d40680130e6bc328530660acfc86ed7d3d5139d739e6dcc88d110a5bc2386a8c102a03c3683f54c1b5bd3ea7bc3a99d1465ac08e0b4158250460840d81501e01c00a9eac9cb34a664b18bb3e4b98fb)
(k 8 40 0x9d166864bd396714d89872f245c1f8072b233c498790ea1bc2a85309e0e4098112da36a0642f84703a06c63822554c688770620942e84b02e0540980765cdaa293e266cbf96d18e5e59d18f5bcb534216d1121f4028392d410cbd6f43a84d08a7a9992c204b0720d40a8133158d058c1288b0e6244438790820b4148070065c9ea28c3a85b07912a634558b71261d4b530e45d1d089172668c30c30860a4009ea2bc518190b215c1782b0362443481500254cb98c30ee31c6284d08a0a4bd3721d41c81315f234cc9610f2161274a994f06639c248d119631c5885f08e0e40a80f6350a9790935b48e8448110122d40399a2ca12c238210121c4448bd162134088cd16e874d099930a654b08970d217c2283f0860a40099e7984e83f23a0e41a88f02a7d8a9839066024b797319659c8e8d113e31c5589716e72ca9))))))))
(br 74
(k 0 0 0x0)
(br 102
(k 7 27 0x1922b4438710d217c5884d0820ac6283b04207c0d98d27c5b87103204c359562745a94f17a034162559672c657c2c8bf0aa0842d95719230c5d8530820bd75059b326a86a9f62bc678b90fa06e42184107e0ec1482100a5ca8255c60891096195751532b655c338d51923044984915e2a432859664f509113e3446482116a2743382301200c6287d05a32c148073cc5bd33)
(br 106
(k 0 0 0x0)
(br 186
(br 96
(k 9 50 0x692fa084049da684738d116e29c4888b0d60ac0a80931c5c8670c611c052c08016e4388553d4fe96f1120b4b0aca1040e85e8f52de5aca994f22e1c4168270163245f8b514e28c20a3a6144e817256b5a10a0b4ed34a684cf9850d25f4b58bf13a1040eae217a7c96d266a39cd37668cb18fb1d230c5d85f0761af53cb18c71762ccbc96d0ce5cc648c316e29c2995f0e91321e42482ac4486707209c1780f0125f43c84706a06409b32488bf10e194b08d12da2b4bc8a70e92ae4cc8b8b710611c138130e96bcbc96d146124de9852e22b41081d1967680854745681f0267388a345019ff3966f4329792de3145f8a714622c438750b25c8c951c7d8ce9f25ad592ce33c58818a32ca79171d225ccd867026194308530720d4178cf03203c049ceac9812c205456a0330e2c4bc96f2ce58c688bf16e2f4548a71462642c83b032d8117629c1682703a0644488313a438690b20ec12809006004146344568690ce18c1a81955cd996b2c656c5f89314e20c3584f06e0ac09ab26b4c98bd2a62c4109793b464855ced30c35a31cd0805332614b98132f21a43283f1963a40e8c517625c5985509e0cc108b70e60d41782539c439723e535)
(k 9 44 0x3a44e8112e601401d8736742984706605c0493aac8bd3a6694c89872d6264bc91717e2e4429f2104b68cb0266143445e8cb15a1e42f4244cf04991e29c5c8ce93a54c598850727c9ea45c0f22e44c8870c613c2583b03204c37aa653ce585504a5c4a3a214367ecc397f2be2ec3b9b130a2dc499ce2fc3e4e95042dc63ab62c453c1813e54f2bc6883317a54cb30a60a41081715a13c1981d13a1b43c8ab13e08c1b86b0c216c2b84107604cc897f16e24c2a9ce55ccd9631f632c588772b63a45fa6a28e20c3c8730aa0a4018e9030b0a14623c3885f0a612c1c83333c2ea8207208a1b40a8910f219c2a83906a0cd411d26a4bc95b0a655c8b8c91662c43a8710ca7c8d105fa6a04c558790ea114c08a709e024b98910e212c0e8073b47a82fa0cc03ab654cc798b2de5ac0c94f2823ec348a31e62bc5384b07997a7ca8e30c3a8cf31258c8b8bf17617d652a415e7988505f5592ce28c3b9531762cc5489f0a67c9f135a66cbc9632ae31c5f8b100e2b4428352d4b691d1a21f4388f54ccd0961))
(br 18
(k 0 0 0x0)
(br 68
(k 0 0 0x0)
(br 100
(k 0 0 0x0)
(br 160
(k 0 0 0x0)
(br 169
(k 0 0 0x0)
(br 202
(k 0 0 0x0)
(br 235
(k 0 0 0x0)
(br 237
(k 0 0 0x0)
(br 238
(k 0 0 0x0)
(br 251
(k 0 0 0x0)
(br 254
(k 0 0 0x0)
(br 256
(k 0 0 0x0)
(br 192
(br 96
(br 122
(k 7 43 0x6645681301a33c238f91221141c81500a2f4f696b1060a41380b17222c1896f34263cb882d01a3e42287c8da245653927142da1141b82d052064098095945caae824df99f2e66744e84103a215473aa734d287100e6c59722a45e8b50e219c2684755c1581d4f4b382653d58cd1833c2884d08e9e95f56c053809665574d48e8b51561c4268f94cc1f2b284d4f95b4e69bf34a56c738710962754f)
(k 9 57 0x5649f09a0cc14867cb39171761ac3083b31e0640b8d1ab2bea113de714c895f2665bc4293a6e4d89a72f253c3c83d06a04c678244d113a25c4981d03204c2798522e2ec1d8210d6047b5e13e4898504232c0e81902a04d4766516a2729e2d4d39330d227612e2653d44e684b585102605a639cf38e6e4c783b035afa34402a8e03451c164598599c90862b44ba2104e034d098504232c5589311a21427a8e4793322e2ed1d56413a2d44b83301e57c418650be0ec1a81d032035590ea2c4bf81300a0e4e93625e4679ce14f02a03c3c8bb16e20c2a8650c61841a82f056584188b5564568750760a4068094d49e89d0560849a8393328ad0b9f93e66e4f39df3b274ce09ab34e66ccb9932b25f4bc8692663a4658ad15625c4184f06a09c0580300f4993d609ce29b93666c4d499316e5940b9330863142f8910f214c2889708a6388d38269cbc86915a0b52b4418450622444385511a1a4d10910f21a42c85500613c0580553c1a91e2ec0e84689d0b21a42083b0420140795906a0cc0aabe7389e99e86cb396317e22cb78a91465c8c314e10a3a43c80d0a20f41c83302e2fc56897116024268168912ac21c6904209f5bcc341613e2dcad94f2662ecd09872e6064b796d2c657c1a91717e084098bd14e074658b10a21357d070d6f23d059d338e6fcdd9872e645c5881d0323984b0620d1afa53cab88d0d6084028a386f01a00c5683b01230c5b87107a0840c8ab5bd5914e264548853e277ce29a934e61c5e8b10524e8086688750a20b44e81f07a28c13ccb23cb988b1560c40e8548d626a6291715f0be0e45b8b113a0c4148bd10a488ad09a04709204c9330c1098e7688e84b05208c0e8192c22fc5d8b31622a44c8610262742a42c8b10c2144218190262fc4ca7a2e4fb13b10a1d43383d04233c6185f3422ec328550760d49981502603cf9))
(k 8 42 0x11ab78850760dc10ab2104798110850c7564b59ff3be6947d8e90265bc5e8ce839032b79e556509a0f3be74cdc9b336263c3c9ad352614d381502662c7a8d11522142681117a5acc38993e42fc3e89111a2144187109607d6d51c5954f053cf35f4638bf1762b44c88d10a1c411a66634564638bf17a2ec568a91461dd3518504607c028012fa32cc69892da3ec4893513a59c9991d1160845e8bb10a20c3e87709a0347aa7a2c44f45586105a1cea795f23a2dcb18bd17e13c268f533c2dc678b10d619e2dc3082103a9e8e1a9e89cfc9f53de73cbf8bf11a0a4ea9d333e614bc89910a3455b))
(k 0 0 0x0)))))))))))))))))))))
(br 96
(br 124
(k 7 47 0x1390518d61e89b12e23c208350520740a80909a6a9671622ac5489f0da9e9b930a5e49a84511a085234588051361942c8550960d41882103205407b02324ba89e8af1522542681d022354bd16a6797f2f64ec4e87314a2fc2724f42080533cc897f2f65e4ba9632764d4998b703a2cc548a51261d4278b90e619c2a98661cb696128e2b44c879)
(br 115
(br 156
(br 99
(k 9 48 0x1a311621c168010fe0dc0f81d1352ca0bc1199b56cef9b72ee3ec3285f07e08411e49aba70cd985b82f8e60f40e8bf9db3a26f4438850221cc3f8650860842f8ab1ac299611f665c47ab287cdd8ad04a06c34e0bc913fe714d48fb1aa1d44c8730e7ab22c41081d01aae97906a32c4b8b71ea2e41d4268f53c27047d8b71622b4558714f4b307d8e607917c4287f0f61941981f22c7a96902e2e4f59e338665cbb9d71962b412aae13e2bc4c8450ca044558850f21441e8370660640b81300a1350823d4488753b4b59653965a46a8b115e2841c8b598515e78ce39a32ea5a44581917e04c55837056be9ad2c24989704a06c274b30b10ea044068f504e004ad17a6ed9302b55f2eeab8ab04635e9a84285ad372af03a2508a0392fc3c8710820840d98514a114ce8b716a1cc25a6a25c2c89f0a60945ccbb8132faafab2998cf0ad0011da354428b113a70c2581d18a0dcbc9650de5cdaf13e094bf4160d40d8da8950296933a5840f815a08400b5e2745888b2b26743796b06a3b44f81f2fd353ce6ccd49972ba55c7a8bd12e1e4398590a61141586d4bf0dabb60ac83510d930f2584cc86f32e134ae87117a2d44c86104225cad8591422148b3ea69c8f03a064659c32ee09d23c588a10b22641a95d12e1e44281d0325dcb30c991e3983767c17a2840a88602ccf07957d53)
(br 106
(k 7 34 0x2695e2ac4b85307e0a40b8093d44e8b722c4988d17e72ce197f0165840a8111762e45885505e2be0bc15a2e0dc0e8af80e95f4cc2f41c854cf5574468531b45a97b15d08a2f450831052578b7172599bf08221c588a10c20e4018270320240980f01a02c2c4915745d8533ca45cfc9f53a670cdf9b531e2e4208253721341681531427618c5c82f13225c2a8410360540880b244fb)
(br 69
(k 8 39 0x55c6314a27c1d82901266c1096b3026948f2d2014da8b10820e4a50ea0849e93500a004588971121fc3186108a0fc1282303e749e33a671cdd9732c213c098bf1762bc3d88d10e12c1b81d0323822dc588990325744b84b06626a4ec5a8b30f21624cd5d12e052568ed23c04d2455d584f18184af19e25c1c8332a62c40c8ad13224c2c84f08e3b41b82510e2ccab0b32b20bf2459d4266a4b495f1f62d42dc3787b0ce0cd5d3f265c568611560964393a62865)
(k 9 44 0xb509902201c008a50a783d06ac283982b0460740d815026005355f4f199904a658710c0afa57815d23d7d4ec3585f0a20dc0e80d0123d45c85c85310a57cb58bb1425943583754c559bd0910e21ac1180306e0640980763c5b89dafe3ec2c43584f02a1341280d006378bf01917257827606c0b80d23c4e98a3d4d69851421bc1781d0260245cab61720640980700a9e9661fc2142895d26a0cc628b51120d41182115e13c2584507e0bc0f81d00e0dccf0af0a20ec179592c23d9bf37a6ccd39a33363d4568970a603c4788910e2143f8790ea1942f85105202cbc95713711e224ba8850a22cc9db426a46856532261cb0b320c554cf69e92ca2841793d16a2bc2598729ee095f35a86c06f0420740d81519cc52ae2dc4280900e2acdf9a934666cb297f2c24f43283f1060ec1787f16aad861cd49bd322594428790ca0ec998890be675a142e824fa9ad2fe5e49e87f0c2144168f557414f13a674cd95b12e65cbc81d19620c3083b15e628ab1122143c85f0a20847a87f05aaead20da20c1b49e85509a1b9a91534ccae81f9ea2643fb0a0a21562183f9062d43d84b05e2bccf27c1345581440680b4d4cf15f2cc388970d62bcdb9af3361ccc187f0260bb07a1842f8850a212c1781f21c20c9f16668cbd87109a0344889745cbf9372663ec3781918c4d40083713e0c43081cafa61cad8ad2c20740c81f812ac24d45680506e08c0c81329e14a23c238250462c44481f35256c5a88d0fe18c2281154c8719e594ae81b8ed16a1842296b29e1cced9c714210c189ea69cbf93716e2bc488710d660cbd))))
(br 174
(br 122
(k 8 40 0xcf95705931c998ab16e2d4248372fe595129d936e694c3b1656c4587f1a1664c296d23a32c488452fa54c1bc168230260153b5a461c5a88513a1441b9652da0b4b89a730a5d46793723a065a90478cf12a20c2f84105204cbf8375a4a793732e4d450861032c8833c5d8b712218422b16c09ad28e1942fa0a5472a645c5d88b06233c028bd16e4d450af27740aab48b58450820e5711225b43c91d3a271cd597503233c9b935142349cd055d99344a989d12e2548b8890f61bc3486100235499)
(k 9 47 0x2be4dc4b88b01a29e5dc08f51cb367d331765849d89bae661cc19171650694dcd69791d25f4ba81917a27c148166378e917a2ac4e87b0c21040e87f0ca12c1dafe56c2f83f19613c458830aca6e56c8e86d0625e48b86507e3a4658b10ea104bf19e85c2ee1953757d7309e86b24cf99e72fa6ecd696d16262c3297907e23da312e53c0e6b9a763221cc1b8c5a6e4ecb49651561ac5c45081917a27c4c8970ea12d4f2bea98124169962fc4a86f0c65ccb68c71760ccb58b30fe1cc9e8d38e92a65b4468850ca78d5f1590960bc0caf2664c58659532da22c168ac9aa68c7258567d3321ce385596a1fc3788308a1b4ea8650be10c0896536e33c25ab254c5d86901a5ecb68973327c45887505251d109b135a69cc598730645c5e93b15934a5d46788b0fe1341593144287f0ca18c29839052024d4965604a78d14427dcd883119e76cd28d512a225373ba09f28e1342084907a0e41981902622559664beb420d4b424748b8bd1760d45a86305e4c8cf1420c4168070d2e5862870d990c60d4a7932ad991067da162cf2a2d44e884d89832fa45c9a84b06202c7d8cf0fe0b41380d00e2556115b15910a1fc3184f6845ba133ca65cbf97b1265ac8b8cf08e53d692441833148f0fe2ec109571424cd099c733a5ccb28fb0ca2ee45c7d8991222244287f0ca18c2f82d17a5582c45f83f1562844587f0ca1841d82b01600ccc9594f42be1842582d4cc05a8e10c5e98e2be1324cc3f8b75dc4f94f17a18c5fcaf9350c22ac248bd16a1941882d052034058050fe688894dc1d4588871561ec3282900a22e1cc5e83f16e2ac1589f0864cb0a1332761845e8bb1562dc5a89501e034b297f2be31c4b83102202d6905ba662cc3281687937a1cc058a10ca0acb293d7049d831564d69610b49666b4ab93716e2c4508950ca184209730620658b35406f53755dcf2be12c6384700a2d57333caf))
(br 180
(k 9 39 0x17710a27c3a86f0d21441a81501ece98b0a554d0a9812f62e4588790da58427cfb07a0e41682502a03d9902600c0cb1b41a83302a628e67a506a093c26c4ce97b2ca6a45c8b701a25c4a8632c23d45a88930a15e1a42982f02a0e4139aa1fc294588b51161c4b286b1f62ec558951221841682716e5eafa2ae1642984b08608c0795330e1995657f5b410e2940388f04204c06afa62cafa133ea7bcea9d339e644748d111a2142880506285106e04cc8b1e2fc30a4eabe09508e0dc1682b04e04c03afaa79b10a6122468791bd2be3a46889511a14c26845122214288051b509aa61ea2945c8bb0d2164de8bd06e2fc4b8730de0fcd885f86b0be1642a8490820740980d53ccd98b30e6043d97b16eb6814ca79966dcbb8bb0c60cc578bbabeab9731f69983153332660cbf8bd2e60694cc5e8111665fc199610aa60caf9170a213cb99aa64433618c06afaac8853325dcba96b1f631c5d87f4746783389317a2142983f04a0c72da3a45c88d116214418790c6344368614ccea98f0a262c2cc588292da61c748bb0c61842883d03e2346ab86af9bd2762ac10a5987f1d2d999719e2be185830b708e0d445ae61963a4028bb0a667cc88511a22d4168b111613c678b986106e5dd6b2be5fcad93b55c3caad8c70c20b4c798539e65cc89812ee5ac7d8bb0fe55d651571f614c26847086044e780900a0f2528cb15e344448251761a50598f0ce18c679832da4ec468350af13a084558970ce14c2383b01a004439770af1722dc298ab0ce0fd850f2594ab8610d097221cd127606387a5992a8b4ad8bb86904a0357d1f633cd50a208623c4585301e63c5c8930f21ac2884f06207c4ccc1b9e6ecd297d2da45cbf96519e0831960fc0588622d5b11d376bd82e4468bb22e0dc5b89d106144748cf6bd57665591d53d208ccca1f3527f4da9810fe3ecaba053c2184168b15853d)
(br 74
(k 0 0 0x0)
(br 106
(k 0 0 0x0)
(br 186
(br 154
(k 8 54 0x2662259d42a84d07a0539a1ecdc8110e21b43283135a69cd098b30e25cbc9710c6344678b70f21d4298350520540980f00a0e40890660840c8174dc1897903a21cc08b712e1ec25863564ed1625b4f89cb362644be82b218d532b4b699130e604bf97116e2c43d8730aa13c1a83304ab08bd1533a4bd91715e0bc614b089f0ce4dcdb9b1342644b699b1765fcbd8b706e5cc2244f8730ce14c1b83303e5fc3d97b2d65dcb087126e18c2783919e54c6b34a45c7495b17a2c55710e81d0fe06404972161604b89f133271cd58912b4de97716617e0049d3422a6369d53626445e99d0cb224172bc9d2a381221d43781100e0049f15e33c5f88507e0e416972564b699117a2c54f)
(k 9 50 0x6749d5642e611c0c81701eac9da1d41786323a3161c43586505e0925946281f1261ec2880b0621042a99116a2143a835052639f139618c6d41a61c7a8beb5a57c31c5984f0562644984d0223a4ce9c734219c2a84723a65cc795f16a1a41a8196145e85cced23a7fcf59e10ea6b4d08f517a1c43483505262ca99b132261caf865344b587f15a1ec338390660bc1297d02e04cad8264c71b4b283516a6ec348192ae20c3286319eac9fb19d2b6184ee8b90c62d43886906a0655341a22400c2adb26478830321cc3385f24cc1ab287ced8cf0aa094b99c709a2cca99e10ca124d106d062224418650d229433835032c29b134e644c58bd0ea0a4092aca0940a78ccd9911d21d5793e272cbd8f54dc06b05a09c1281b02604407a6e33cb58532fe2ad593e272cd99a116e0bcd88990926b4d399131661c7697b2ae3d45e8970ea12c148cb53c58869c4f99131e1c44583f07657cb981936261cc194f11218cbd867474ab82d19633ce68bb18a5f56105a81d0265c85c8b71161c43384706a0bc0984b0da1940c805002aca1332255cb595f1f60438da13e1ec3283d0760e41982502e04c0398e0bc0c86bc5580113a19c0f89f474b5176ac9cb34e644c597b2ae3d454d654dc33c578b50aa1442691d1f62dc3284b3a4588bd5c42b654d735b422c4486506605409d00227cb58fb0e20cc098ab2be3b408b8232c5a85314a1ac2a83b08202c338e9092629771b45b87f0bc8da14cbd98e8344b89bae21bd0960e40583131c3296d1d2224418670123326a43883d37a65cc997b0ca5b433847056024a985333e674c79792e23a45aa8e53c5d8b70d20d40cb0a18c0af65c63a2d44681cfd9b93ee6ec0c81317e1cc0595f2a62dc3f8374dc3284b0cb91e0ac6582f16e2d43286b09a12c1b81d03227c09a9e674b69a299917))
(br 172
(k 9 40 0x57c09b82154248410460346d1574f43442953d10e7fce39bb0ca4cce29bd37264c6789d12e5f4b28bb0ce1912fe19418c125f4af885704f097902fa8e2742383b10ec2b6a60c4cd4f036aae2b41882b04a06c0a80b1962fc1b8b31569a81e4328e916621c4282f1061a42c83b05618e9eb6a66cc79832f20346794f1762ac318352e49d89911a06d15e12c3c82515a1ccc714a3a45b88d10618c2389f12e19c2c85301a2b60fc0c8130cecf83717b10abf98f19f2fe6287691d34431cbb8972e233c4686d0ce18cbd85906e0c40880d4d4ff9eb39a60c5d8294468630422ac4286508e0fc06a8e0a531c0c8630a611c2081b2ae3ecf59c70a20357331e3a43385f99621c5d8748310562e43ca667fcb29833761725942989710ead8cf4f42444385301201c5c9bb0b26744784b2ae0af1560edaf1221fc338630be14c0fafa9db3235e2ae2944f89d0ca12420a7a4d4c295f2fa5e4a7ac2bf81515a0fc128830c26bc1d983066084ad81734608a3697745a89d06a0b40e7ecec94f0e21a41a8ab09f4ccaf8b50adafa5ac998bf1561440b9cf2be5dc0744e8bb15623c4180b0f61842183f05e09c0a89f675098335c4bc96103713e8149da0304a7fcf09c13766e4cd98f1565e4b081929e2fc5c8790da0d41982f02a03d35028599165099f53c25845f8651720a105a0940f81b1649981902e2fc1181316a1053d42a594388af09d172229fb37a6ec2945f8b92ee594de86507ec282744910a0ec3c8af0ca14c1f83105e03d350bf8330164983704e0740b95f2ae3ec3284107e0ec6140d81701e998bf18a4d4b98da5e42ccad31c318ad9772be4d4a78451561fc2f83f26655c9d97311d106024c78271722dcaf89f0c617c29933122599930ca68873d7333d37)
(k 9 52 0x56c558a116a12c13821018e6288d0f218c358152643a8650820d5ad23a59a2d42e834f28472ae3ec3f8650c21041f815595139f538a6d4d89a52f666c568a10e212c1682701a01cde8594368352f225cab8cb02e3d45a8b114a284348652642583f05a09c1080d00eb68ed13aa3a0b34e11d2653733a2ec45c5a8b114225c438650c20d4108ad81900a3b45e8b50362c44b89f13a0ec1281f10e1ec2086508e0fc1a98e55d16a273ea69c5d8694f4be97119e0c40584e81d02e0540980527a2dab285fab615b4f4568a50520742743997d0565ecbc91718a1e56110e1941f83b06a6382cd4757c9b9a719e2ec0934f4be83f06a0557304a08441a253fe704dd97117657c9d8fb55cb903194704a3b45a87900a1cc3886b07a0d41181911612c15ae660cbf93b1f62dc5786f0be154599d20b2b069b89d1962c4528a112e21c3886d09609410a9e4cc06159b8740e97d032b68ed3aa73cbb9370b20ac27c0e85909e0fc1c81902e0540982757d29e0546782f11a0d4428510720740caae0157109d28e68cc39772762d4468850ca0e40286917632c0e81b2fe2cc5f8ab0569e9792e4d899d3222f45888b0e21b43384b08e0f535))))))))
(br 176
(k 0 0 0x0)
(br 104
(k 8 43 0x7908e03c018a51220543f84f3821b41a8610620b41582102202c3782453d08a0d41181d09904e4286d3ce5d4eb95f0b20a508a04c4888b10a14c2683101e105594dced9a92a6499c50ca0e4144b8a1541a804fb9dd3b675c389a905a6944289305654c9b85909a11c009ea0342e55902e024b784d1ea12c18827092c095b33661caf91715a294448830d219c0a80129e54c13500e00d6f27624c3f86306609c0689b56455c0f83311a4f41e972774618a70ce54c2dec085f98e2141d80126655d0aa013ba75ce29b12d63d4338892a6cc91e04f156ac8f514a1341e8310520740c8b2084cb3b4679fd19a60cae91d17a2bc4a8254488730f21853d2de53c0e8652761145e8355a45a8b3)
(br 118
(br 101
(k 9 39 0x12d474cc128090f229d5914624c2391e5cc5585309e0c41481308f4d4e19a10764f4fe9c537e6ec5681901a1a53826e4ac9651b4ce83140a774e19bb172064098b102f87908a0fc1581f022034018a723cb284d0822ac118091622c8ad09b4d4d9a7271c0e8abace04510e1341682704a08c0f81b02a0343691e62851cb396515a29c5288508231c5184b13a1a423ab223c4d4478850d219c31aae5bca78cd402774ed95f1922240082e24cc648f51622745686951d930cc97318e29da14d5753fa2b25cc9e9c530e3d4668b115a5e42c5534266b47055f29e9ca1b0cfa8e57cb78c316224c27831c93106004318c319b2ca519a934a9c96716f55c54c428550064d40d9571eaa78c38ad1121a49aa7aad824c3686709611c1081d69c5e4b68a15bcea9cb352294cf95f17629c3084d0125949e867d593726c4d49671eacc953199334fe97d6149f27606bd794e5ad1730452fa2844182b5e42481d3025d4d39672f656ced9a934a63c5689d04d83105e09c0f81b026c08478c50362ec5c89d10a1e4338310269c9f73d2784e095715a14c4b84903203c4fab26c5990d2089002ccb0a0daa79711ea0da0435e410e044019465ccafab27c4f39875d4f49e53365ac9d8b901a04c946ac9730ce06caf9ab35269ccd9872d653c7a83d052c09c5162065470368316044484b0320540980118e9e8c904d96f28e0a4109731ea2c43983d03a06d8118a2b40c8132f253cd89ad30e59cad89c8730860240194f176065754363253545c02e31c038c316208c558250b20541c8ad14e184188130229c8992f24d4668a101a53929e51c5d8195d4be8cd142184b29635bc6483a2ba88504203402b82595139b528e1146481d2ae0ecd89a730a58c188091621049a96d092334b393314222430aa65c4bd)
(k 6 34 0x22c24ab214c209571221165d8c317a0ac9b99a65c4f84b13a7d9c53025f45895b2a653c9e9351ea2b44c88f10e1cc37875))
(br 76
(k 0 0 0x0)
(br 86
(k 0 0 0x0)
(br 102
(k 1 0 0x139)
(br 106
(k 8 45 0x54c0a211e18d6b1762740e8970ce0fc1b83102e0440780b146d096555ca99630c2155392b653c34841574d899d2da45c248c938a6d4be96723a2c438825c3c89d0ea1542781309a09410817022025571570062f42689d1261a4288251161d4d181d03e5f4ad867856764da93302a81d01e01c6b2bcf584a81d2ccbd96d06483503e0540195d12e55c6798e2f4149f72ce6ecc798322e2e4448690ce18c2883105e0955f41616605cb73669e9b908a2de4e4ad91717213c12aa638a5940891715e1842a849372114098092eca7ad261ca393b)
(br 156
(k 9 44 0xc20cb6bc2c93b2be2543d8451161fc3c8750a2034019c909a02407a1060e20dc0aafa21c3785300a2a46d3ea74cce9dd0a31342a88511a678651624f43d94a2ec0511bc008690221d4a13a26b4d49932ea21c0f89f13625c4487b0820940580900a488b323cbd973032011ca30ce0ec1382101a5289704a07c0893e24d0d9f53a673c4281900a1af45c2983d04a065532c62cc1187f274998af0832dc19e0a52749e8a91421ec1793e14653ca983501e21c1d8850f60cc1782303e00408a2e1fccb2662bc098b10e222cd398316e0645986b1221bcbf0be93a20c3786b0660bc0b81301e2143c8510320540288d166254e09792ea4d4998b50aa0d4549720724a52f4da98115e2ccb987503ab7a1d3c6764dc9b72f626c4981901b4cf1721e48f3ba6a4ba83912e05c098b315e2c44484507e0940f8e497a68c2946530278cdf97b032be9f52662dc5483530c1462143d86107a164298450820fc1d88704207c0d81701e02c0491e27a6e4ad94f16202434848aba78ce48d797a3721daae77cba83503a065370468b9152154588590a60740c80f0b91521541e83b0660c41281902e0340293a658bb3062fc5b8b502a2543c87106a04cc509a479f93ea7bcee9d338e704d283733e5d44d83f0be24c3182318a114c397b2c61fc1a81d0262e43d8530322740793d37e6ecb995b17618430a4794f27a2cc1189b0c20442283502601cbd1ccbf8fb)
(br 125
(k 7 39 0x15d13a74ce69bf3726d4d89ad34e64cc382510a4ccba9730f21a41482303a5c45e98b2f65acb38bb0ea11c16e26c1e8af1621ecae9330920156917e2844287907e0e41482302a07434a7a7a4e89c70321541a81304314a2743a84f06609537)
(br 191
(k 0 0 0x0)
(br 180
(k 8 50 0xbe83421441a83304e9d94a4743083f0460e6499f536e694bd9630fe04c5c99719e25cb885ec2183904a30c3986306a09c0980f15e9d8b923a25cb89632be33d5936a5ac23855c2c8310826d4cb81b00278c6d2be5dcb796b2c61ec1d8af16212c1980f2945a9a507e1e4b88c917625c4487f08a0da2240687f0e61141f83d04a08c0f8012f48f37e5ec5985305282b04607c0880110e9e8732de59c6bd5318a2cc1293a04c13e4e8c51862bc3c85102a0d45a972be99608a9997529e2dc4a871)
(k 9 54 0xfebe96f3be74cd99a93421441a81501e0850ea0d41180d27d1d3de4ed099b735e6acbb96b07205c5a8550660640987309f2d62343c83d02e014549672b62cc428730aa0d40c9770269e811e4f97a9aa0104f89b0fe1e43284d0820ec1a81b026be9730692b25aca784f26a1ec0d8bb10a2d4548790c6154268172be0f414819026a9aba58c998b18612bc1b46045b9a70a67f4fb9dd3b675ce49c535662cbc96b29e314be9672a62c42a8a91121442281d0021525ac5b82d13e0dc0d8850b20d40e86503770d0b9fd2ce2255d3d672c1080f0ad9067acf09db3a617ce59c137e6ecdc9af00a6741d9e511e63c5b9b329e25c2280f2a6aba6e6b4c286709600aae86f15e25c3080f1365dcb896316e1541e94f22e2ec52ab2224e49a73162c4189bd1734f4fc9f13d6774e89b936a6c4d79ad32663cc284b0820940c8bd1521d4228294d4234b933c2c6b98a329e25c2580b05608428c2fa9e95d2a4ee9a510e18454c4184686323a2a42380f0022ec4486709a0941181528c4383b0364f99608d2848b18a2dc5997e08e89d5741b8d264cc898f30659c9a8790de0d4108a53f27b4f29e13766d4bd94f16a1842c8250220241364cc8516a275593e22dc2a8950ea64819c028010529d9d30fe2e4fb94f2e65acb181902606d4f5159f93ea7bcee9db3a673cdc9b735257c288452f229e69c588531521542284708713e11c1e83705a0ac0e81b02e02c23c8d17aae9df15d6c49a9f737234e56c548051121d42a85308a10c1282303e07409aea9b84f172678c92662dcc3))))))))))))))
(br 116
(k 0 0 0x0)
(br 124
(k 0 0 0x0)
(br 102
(br 118
(k 9 52 0x16e1792ea0ed3908154c7b14666cd999732a5fcbd9631c20ec618b702625c23809162314b295f2ce3242a95722e51d5b36a6ac308b18c317624c238091e6b89a52da3441ac59449829042ad8092f2ac9333d272466430c5187f0820ec1380f00a0a700a0042c853056025532be705793724ccac8f34e46896d2942c6b983905228d4131cc394f2762843486319902ded7aeaad856c9f1460fc5888d0820ec12815314fe9e93b2724e29bf3726d4d89912ae30c9d89d1762fc3f86302f96b106b78630860ac1382303e0adadea993e04d204bf0f357c61af29c8890c25c4b69a52ce34413ea393b14e24c4183f03205c5f967426834f49b7356764e19a12f25acb187f2be30c5d86929e0c51b5391a2ac86880118a0f54132c26eb291718a2c45589d0d20d41480706389d1221e42b85364c5e87708e1645b80714e24c45883294318231767d83ed5929e3d465809031d4114652831c9f55cf09c531660cb18a90a94ecec9a91eacc9ad0b38410760b41582501219c34aa657cacaf218f564a796317ad281340880108663aee08c32d5b362045b32ac8bd1021c420ada5c46bcb785304606565025ca13225b4c59832fe3845d8b71021842082d012005411f655c999171ea1642382363585)
(br 125
(k 7 49 0x5bc5dc055c81614ad2bcf19a733e1f4c38c918a30c5a8b11220fc1a8232ec389170f21ac3184b0f635427856a8e4089108a1fc2083b06a0840f87b0e217c2e83700e1a4428bb0ca24c4580f00268c9c8870960ac118488310524e4438650be0dc0380110a22c5d843042564ca95f06ab091718629c2245d8b50362ac3284114e6b448845022034d531a504bf384299692ea5b44b8bd1722dc4e89b)
(br 121
(k 9 46 0x27611c2182b04a32ca09331ea30c5e8b115a1e43880d0d218c2484117208cd104cc5b32c639832ee5ac3890614c5a89102613c1282300e0441987f0ce0d40780118e2ac548f518a30c498790961040696e8048e8395a4c295d2723245089d0fa1dc2281f05715d57d15a17416754e89bf2ce134369693ee6e4db9b315a634b68a323a30c5a82f05602c2c21ea234428711621242380f01a145470aa26c528fe2243480b16f27c6281ab31da10aa2a44d845042004468891061c43484d0720c40ca8202c338c305e0942cabe18e02c19aa613e1241295d06254cb386928e314618bd14a2b4548710da12c1e83903205c0980b0069d82157713e6fcdb8c51862ac158bd11612cafa6e688630ee5980daac8053165fc4d9712da584638bd15a6745182302682300223a8e794e191d1ea634b32bc6bcc7983186134998b91221ac298390662c20949d86d15a1741b83904d51c35891564c696723a4dca98a31124b84e5532b25a44684f08a069564af122104118acb325c4b68ad0e267979)
(br 186
(k 0 0 0x0)
(br 104
(k 6 42 0x15918e59a273b6704de9ad32e58cab9171862fc5d80d14a214188650c214c2783f07a0b32b655c6184515a0fc1882b022035991529da2d40e1a4c69c33362c42082acb3504f09a329e16c1d83301265871)
(br 112
(br 103
(k 8 43 0xa11127c4f09c5382764d89ad35266c628b516229c3e87108257c1481100a0043482289f0be12c1a833042164458a706b1aa214538a90662941585d88314613c158273c22f2504672b676599432814f290215cd099501662c8b8c313e034488330420540095915a5dc538470225046384d594f39bf16a014af82941c8350560940c8c32fc1548340eb1863d65027564df99b32a11ca08c31622a448835066d5942025393a20f42be15c2284106e0a4118210c62ec5484d07a0ec1581b00a459631862d42481508b20ce5aae15728211c2083d06e0cc0b8150160253953cd293723a3242b22b41088500e1ec2a8690a211c2283b05e0045657305657c208050558da115414e4d18a704a2a4b888904282d03604400ab229c2f86908a10c208051525041d9ab31e81cfa9d53a26c4308448450820148141272c52a6e1021ac4f83b1862c4448650ae094008a70bea791d061324af)
(k 9 53 0x17c578c91521fc2884504e094118210930fe2bc4887d0ca1840f84908a1041282103605c851466c46a82bc998210220049b9530ba0dc1395f1561f42c8f670c2182f1620a6509bf28e28cb30af0936649d9cd3222c4b186128e79cd3987022844b394f0ba17314c1381702603caf8ab03253c419ab15e2b42e8115845480a8392be2a453885022a0861c0188a63cbb8ad0c6064098092053b2be6acca8a522e5c4b58871464cc8e8a90d224c3e83706a0ac108cca8e70c20d5336e5045885d09e0f4008a707215e6a83305581f01a144a11461ec0d8930a60dc1582704a639660c213e564248013a66cccd9650460640b8132ae1a4499170fa1841595f3ae074d78392ee18ca78c50a60f4792c68b50ba0d36e5c4b59671aa2b42e83356ccb00e48b0f64cc5483b02a0453914a0d4308552ce584a393723a27c2784509202c5649c841076214329b10c2094af0a9272644b896123a6b41181732c348528293245397e0fc2ce2942d83d0720cc178a723a2bc568a30ee1040b823166cc87d0d23540091216645ca091d1620345483f07612c4985998e61983))
(k 7 40 0x6cc5d8b91262241f87b2ae18c2d84105a2f8af07653c34ab654cd884101662cbb8ad12e1241081502235eb195f2d22bc2394f3fa7d4c884506a09656c598ab03aae9c533d3933a5b4b38b10c214f5a4c597326e2e4568a10c610418a66694a387127645c64971)))))))
(br 156
(br 115
(br 186
(k 8 37 0x2e42283f06206c07ab62e633c4f83b06a06c0988b1e666c4b9933025a45d8b915e1841683f0660bcc50ca2be5e9171f617a3997d266644ae86f04e04c059371762ac4b88509e104c699e21c2d8472ee5f4c895b19626c4c8930f21cc3284b0523720ccae8cb32a3cc2b83f0520a65f4b49411321c44986f11615c1a81d1761ccae98a1fc3284797a04d9f2661dc23c658bb0ca2e427815156214498230260fcbf2bea9838240b3a33c5b83b0f21c40780115a0ccc084126a45c658970ae14c5dd9936a654498733725ecb486653726645c2b95f1962d44b8715f4b0941172ac854c8108a1040887b04606c0086d0666443a8250ab05e074098110121f97d1531ccd093334a2ec5b83b0274430f21d43784107a0d41882f026a9aee3eced)
(k 9 45 0xad0da084038b32b2574af09f13228455c678bb04a25c3b85b06a0740980d10a57c6584f20422825046044d299732a6040b9792ca45c4f8bb196174208a119e0fc4b8750e60d40998a2642f80135a0230f4bd73c3142884307e084009c2ce8b10564a52bc4b8cf1665587d8111c233c5689b0ca3f8ed2b614c1c83308f0478970e20dc0d8bd0fe16c2b84b082678ab0f619e504c69853024f4378d50ae0940b8971561ec2d837036799a31f63b4568790e61942383b01248f18a15c2583703217d530472cd9f26624c3b84d55b2fc6d40a2dc098408398f27acea9cb37e654c48f330a3ec2d81317217a22c098a11620fc1181f19e2b47f0678fb1361fc098650b615c1181f03605d592acd6941056579dd33a1623845c9771f61e456877166429c31962a65ac1e9570764cc0c9371f62fc4995d1aa09713e1dc3885b082ac8510760341695a644c49411693d4768850fe1945fc328471da0dc0d97a2c42fcad98527a3ec5d8ad2e49d6f41b43544b93a3ec799bf02633cc09372661fc3982f02a0445799d13e5e49a8a52823be0bf11e1159d0323543683b1420fc0894112e5850a8b90ae0c4ca9a11410da15c168116349d19d07a06c068f32c25044583f16e1d418811172579d53620992cc4b82d19e32c378bb0ea0ec5289f0225842d8570a65682f02a04c116ac95710e14c0982fc4956d029e10ea4cc2d83b12e5e4b08fb1960bd5d3144cc058f52ca5049e8113225dcce8fb1962ec3985705e054099da1760bc1680b0122ba56c058da784ea9d339670cda9a932a584a08cb1727087090a3461443585b0820fc0d8050288f50ee164269662dc4286b23cbd9bf0fe6ec558708ad27d0b93306294a1cc3284d07e2dc1681f022579651e599))
(br 125
(k 0 0 0x0)
(br 118
(k 8 32 0x55c2820a5793d5008053da74c5f82b09310a1d4d299d2f65dc0d9570924f4379371221141a81d02a0145484988535a5ec4881b002595993be0d6034428710ba1442684907a0d41281f022014f5052ad95f05f13e704dc9b31622acc09592661040c80d2945184503e23c793a2644b282b00a0f623c2689f2b26fc0c98110a0ac3b85656f1ea3844d81f1260ac13ab6594ab8314c497b2663cc5d89315629c428510560740c81517e52b326946d27a6745f4cc94122e2ec558571022b4538530660649d0fe659b105bc7955c4f83b1261dc1f83703e05c0282996f03654d5b27a774e894133a4ccc882b13a4b8c3)
(k 9 59 0x16f2be1341d82904633c09866c9b8ab14e1345e88f12e184209d105a4e9ea754bd96115a2644881508f0991222042081518a2b4268b70f656d6f37e6944d85105a33d9916a02f2cc3d8730820fc018249ea5fcee9b936a68c9b8b11962d44786505207cd98b715a1440295714e57870d6b1af6cd6322e2fc1732fe615593fe78cd885d10a15c2983305a034a9ab257c4a8610720dc048f514e0ec4784f08e1140299e2a4c69d137e0d4d698b0fa5e4b08b115f55d5d15958cf99d93726d4d79a332a64cc097b172104528650620acaee268328610820344781d12a0ac4f8910e245c2c85309a014a982cac676cd68353da5945dd5d186584af83f0d50f61842083b0720dc1a81d036678da814d39a131629c2843281d196094ae81318629d0296155cce99517218b2c2314a503e33cdd8a705666cbd9371f57d0ab0a9aba19b33c3785708e1142183b0720ac1381b00ab29db22cbf8a92c67ccec9b92f66bcca99330257cac8b916a29432831022ad8082ac8b98091561fc2783d03a06c0980f33c2295f352b18c683d2ba0746a8cb0460446183f15212428c5595d08206c658c307e0d40884907a08c0e8da2e42281f01a5782fd6317227c1288b0f26342281f01a3d80622842189108a044158b9564c698b1961247a8d506a30c30d5d2bce59c333e2c41287d0a62ac2c8332cc6f4528a30b606c9b8cb15227c2784506a044b0ab69e9c25d4a0935))))
(br 118
(k 1 0 0x15b)
(br 115
(br 180
(k 8 73 0x597a44a97d2f60855916e13c1f8330520443c9cb32e62c8b8fb0b63cc4386107625c3a9a93362ac4781b01a6a8b142a804fe98d2c2474ea9a5312604a08a508227c4287f0da0f27aa7a77457cc99853025d44885107e1fc5e9720b20fcc50cf8790fa1dc3a86b07e0dc19819012a08bf2b256cab8d50ae57d53274dc9b12f25b4b28d119e1cc2983906a0bc0a81301e0af12e0840fabe17a22c308550320ba15e0e42eb6a0d5cf0b91eadea2d4025b44a82c8970b61041780f00a2942983919e2ad8b362172bea7a5d4d999315f062daf0da07c0393a1e41c83501e1f42095d17616c1b82f032054b98bf2b255c8b8751a226c398570a608c09b9e354558cf0bd6f4b2aa656cb5)
(k 9 42 0x1e53706655ca38bf17625c4287f07a0c4ea8b936269c3a98513e15c089ad1ea5b48b8b706a2942942e89d00a47914a11c0c9a222e369e130a25c48ab269c2944b88b0ee1c43683d4d42cc7927a2dc4985b0ae1040b845ab6754e193330a3ec678bf15625c4283d05602d590e4ce825cadab22483503126a4cc8b8fb19e2fc5d84112221c1c8d105608da96041ea5c49b81f16e1dc1d8350660c5ab0e659541070972c48b10b314a25c4295b0fe0f40880914118a675753125f45f97116e38579054d752f24747d83906a05ea0972c69910c284f13a1ac2b84904625d592be69cc697922e02cad9572662c4558b22f41365e8ab0ea1541b4e12646a89503baee27c0b89b26a45c5b8ab07624c4285723a0bc7a81e40a8952ea284b68452ca45c688cb12e2142b82f02e0140093d09151c99021c4c8590a64889b12e54d029e122e044c516e1324e9892f617cc282d479354428d1564f18ac8790a2604ba96510e1cc2683902a04c078e135a5b4b093516214c6888506a0bc584355591960dc05a8e6c4c697d2f23d45bb422ac0696602427a4c93516e1ac0699b016ad83d214c2783b4dc490fe7040b9bf33e55cc29712da45c4285b1a20fc558970ae4d43299eae995))
(k 9 47 0x1650b60bc0980f0b212c068072e60743083b06a02453857ad206f2cc3982b0d61842d84107e0d44bb7a0e4558a30522ee0ac2f85b03a03c3083f01a2f4208a71461cc3583b32e0e41a80951cd882fb4a0f2cc8aeb1a23a28c3686b0be30c2884d0b21241782d05208c01a662e604c3784d08e054b280354c2d45e8a30820fc1d82f02a02421a6e71c5682957508f24c0d9a22dc27c850ca0b5344428af15a1dc2884507e0944b8a10ca2743e9226541265a4b32a54105a24c3a86f0be1141782b1aa684cd99732a614be9632ae4dc9991717a2ec388650c216c2083b14a2844f89b07e25c3e87b0ee274354079274b68d11963245e8a70e60bc0e9aa19420a7a504c0ad24d4569ea01bab22a45285b0a6144268410620bc1081d02e7986a822cf30ea1b41d8a112a1f42784702a0440586b4dccf9a70664d40b541186314548610f65a9952c6584ad95722e2f45d8ab13625ccf2f22fc2ac6ac0843e87107622ccf98919e16c26e2bc6d0fa12c1291e9e9bb2be4cc55899122ac91d3621ea0f41a81f03205c09811152a397910a1c73122a4bc9711ea284b396657cab89f076004ad8850c216cb1aca0c32bc4785d302474bc96717627c3e83b0720cc4587f0f60dc0d8f52a631458961036b561dc2f857092674c88d131259c8b81719e30c3585d17e284176d582b07a0dc0b89501e5acb79331a229c3e8010af4f45dd4723a54c6796a78cd09611462c21f42c85728e14c1b9a12445581b4a909b95e628bb0ba094008f51aa33c658c305acc85a9b10be664b89671ea3245180d2c24596666c428610820a92546a8cb1921341d84918a2143085105a09c458bf1621f42381127a58d5b5741851962ac4f8810c21642082d04e0855d4f58d32a504329c217a2643285109e134fb))))))))))))
(up (k 0 0 0x0)))))
(pb 3
(pb 4
(pb 5
(up (k 0 0 0x0))
(up (br 154
(br 156
(br 112
(br 172
(k 8 41 0xda38bce6195e34c7987d04201c30ab39772e63fc4d96f2be754ab94322e36c638a714a1d41b85303a0044a9bd18a154ae95b1e61f4108488d318a32c678b711e17c218b122e569e9049215f538a574ec88114a69ccb8a70ba3fc4a8310022f4799950fa0859d19303a214c083142e83cf79d334e1f4a98cf0426b40095d40a3cc1287132a194589d94025ec3a98d8242c86988b1660cc108598830fa1942f83105ab78f735a3cdcd0c51736642a995452885009d93725ec798a510af09422ba1942c841032034388f2024d2851)
(br 169
(k 7 46 0x269cd1362141d83903e064068090d307a07405b563dd0e9dd346664598510fa33c428c518e29c3c845284b98732ce26cc09d13625fc768d114a0ec1c81f0320340485686b0ba1642a85109a0f41d83305a07c0a80d00a13656c598850e611400a2628c69995316314b518f2fe26c399812ce57ca18cf1da3445283b07207c0c80d0121e5e15e4e49b50c205cdc841)
(k 9 48 0x2c5e117acd97740a5fd0ba0d4027f4ee99915a22c4287d0a21140eaba654798710ae2de2c45689310a1ec358630b20cc0d8870fa5ec2aae677c3294233c6758f3a2724d88ed19618a6f42e81d4226c47f8810c2064768710820e40f81701a2a43e8cf0ea0ccdd8cb0ca0ec7942a344284b537265c08b66db918f2e63cc3996a5756d0d88870920e40f9f10c616c29b9a7a4de9b332e184208352f6694dc9832fe25452b0a68c42845086024658b31221f42a85307608c6283dc5485d34e22c3e94287a1938626cad8ff0b605c068cf0f2ae9ed3b2744dc9b336265cc79852fe3cc288ed1b62d4588a50ca9d82ce6382f03e2140d8cb15a1ac2798f10e194d59a32fe4ecdc8950b6adabe6048b81e4458510222d463883452814eb9ab32e64cb98ad13a26c2499566c1a4cf97b1671261941880f018ace2847113621c6ac03b3e61afa0ce8710c608c26841012d48fd0a25ccfd96f1521944e99938e64caf8a71361fa6dafa8a4e29a3122214b117d06d704d08a733a3b4508916340cf4327c4e79bd3260c44396f01a36c54875006b399917e074bf91714e26c229627ccda8290ca704d18fd32a0b4768850c216ccd8f36046047e8ed1522944888310a2043e8650c21742d8590aa14c2884507e0dc0880f00ebb85f56719e604fe8913e275ce99c53466649d8f30e2144229ee7e44a81a43695f00e26c3985913a5f4186cebea774338ad0a20872fd771e62a4a1432834b68ed574e8aae1a622c1788710611c3086505a1ec1c83703e2144087d0e616c2c85508216a17c5889d0c61240498f1e62043985904eab81eecdaae5cc7e8f316e2942a86b59ce89b735e65cbd93b1fe25543)))
(br 109
(k 9 57 0xdc82ce674608bd00aab80e65181101a0155719455ada7fcec8952ea7b4d884934a4ecd79ad3162cca182f4598990d61642783d64553087574ed2262dc2ba638b29a668c359c33726ccc28b72864ec6585905a508d114a18718621c178770ea18c0686998b2fe5cc0f8091a220c1b82702a30c3783d3e27ace498318a2e45389d0960356f2f4ea8f31961ec38841012e1eb02699ab13a2644487b0d21642381d02a5e94256cc39731e60ec0f8d1196294548a713e244428830ce1340c80d0121e4398710ae1442784107208c0baae0bd28c6d3321140f21b44182d186074538850e2dc9670961045197f2f227cab8cf1961445c8b71662744c87b0b215418828c3688f0b632dcb08e0dc2187b6456d36a09161c3f8750de18c2684b07a06c2d95735e6b4c58a700a54c9d8b312a1ec368530a2104ed3d428c638b35f45881a43d85fd591a67046789134229c0a8a335261cbc8ab18e2a44e8951121741083d83702a04d57286509b134a03413a2cc1588710a18c0f86f5659141a04785628c3085903214c1d82d0520740490e11e2f8c71822cc06aa61a106eab96714e034c59853065e4ba8c73222ec1f99f16e2ac4b8230bebe84c87f10a29c3d8430460de4b8d103231c608ab122224069625e9b535a6647987908a7b80cb12e044478830c614d9b3c668c638bf00a16d7d3fa7c4e99d138a28c2f823176694c58f510a0e417f6a42d87b0d21641c83703203557594d89a730a60cbc8ab028ca15e4b2a153d277ce89bd362254428670760e40c817012695069c901a60d5b0b799f30e2744887509a509913866f4d399b2762cc5489912a054068a350c5b81b37942b13628c4c82d02a56c6445f12a50aa65e9b535a664ca98913e1e4398710ae144278450823b4fd)
(br 118
(k 8 50 0x5b4798c11021641381b66cc49772be0a49d8f555d019e33b23fcd09ed3c2734e39c5382654a98fd05e29cbc83f3626bcd58833466644d97535a69455827c5e8f12ec878f316629c498430820f46582b56d1e21441181d1822d43e8770da1242281101a1b307a07cbdb123d41f8bd1122143f80d0f21440aace71cd89ab0624ed570bb5d4c581e25e89328cab8f5156264228370460355333cc18ab9f13c2774ec9cd38e714d386d0923142e8bb33e664ca9832f65748b90f1e22cc558a712e26c1380504999e2fc5d8a912e1ec3b87528cc730e50c4a873)
(br 120
(br 90
(k 6 35 0x2ae064b1055d896a4009f55f49d88530a824c6a2b3f27a4e79a72be3fc478bb11667ace744d69a532a62ca98a7087aa65ec4988f03a03422aea68cc38c71361ec4a875)
(br 105
(k 7 31 0x574d796f0322541c98b12e1d416885177032254148f30ea1cc16ab25f4dc953176629ab2ea644409b134a6147b8cb13215409754ce58bb15e23c2982702e30d750c31eaa19f93d278ce391718e6945bcc28370525dcad8c31ea02ca197b5641262642e84b2a6344658b30760345882f05a31ce58a312e1d55955c62cacaba2a666cf69dd3ae694c39431a22543a89306e5dcc79ee6c45b4dc99331a5dcaf8cb18e0fc1c813322be97a224d6851)
(br 52
(k 0 0 0x0)
(br 99
(k 6 52 0x15c1482502a6798a26c3799b32e644c69873061fc3b84504606c0880d1565bcaf90f1060741e8790c20dc029531765dca18ff0ce0fc7b85f132204d28cb18625c4a8890f61d428873)
(br 98
(k 8 49 0x19f07a05c3281505a5b43d83b04607cca95f04a43ca98b308600cc3372044d89af35669c0699331e074608ab14e0143787d10a1cc318490ba16c2683302f5532ce344608a509e12c2083f06e0a50f058ab243c688b312618c188110cb86b28c6188f0fe18c0bace115059cf38e6cc1e9b135e5bcaf87707e08c0e81b01aab81f8c30e22944f97d1e6014228430620b427c42ace5d44990f362654af33cd182280f01a5d85e8c306e10cc795b1ea3ccc4857036034578411560643c87109e1141f8c132cc1895)
(k 9 51 0x49745009f531627ce29b130a4ec088832fa304579622145083d06e0c45b4b996f1021fc078612be45c7f8af10a29c5288307e0f40e826c508a50ba06c0c8b65096f2be20c1795703a2bc1a81f14e23c3784d096064049ea7741eab279ce79b335e04c068cb3622c4beb7e24c5642cc3584b07e0c40d81301a01c02aae56c578ad9a90a6614b995f10605c658b314e0f40e80d0162bc4982d0460840c9ea6185cd5930a6c4d59a931e57c428210a30ce0742f84707601c6080301a32c2e89b5d4adaa65e9b535a654c48ab1121c42b85109e114208ac85d09a08c0d9532864ec4b8730de1541e83304e0743d8450ceab20940c80f00a0043e85d0aa1442283d01aab98738a6ccd39891226f4d89a31261d4248110578d67acf39e33c218cdd9a934e1d40c80d14e2ac3e81d396704cb98b2ee24c2d9ab32663cc38212fa56c4285d09a01424c1490f12e21c3d83302a0145384f96d09256c8b86b02630c5389311e0dc7a8adaae6acd299e6c4a33460150920c402801122044069866c4be8b314e24c0e9766bcbd30604f8c328cad87507e08cbd39e6d4d29a332a624608890f61442283d03a034cb05d8af00a29c4b893116194258f507e08c4885d82b03a04cbb8af08600cae93b14e24c478810ca07c06811564ee94336e1bc2cd532f43883d0a2294d29891121d4398453dc4a8ac88700a7f9a266479879))))))
(k 9 62 0x67c1eaae254d99a730e2a4bc9431422643a88f1021dc2484707e0ecb791ab39a33426543c869046034c58b7156564cc8a713625c3f9ad3565d45786989139a6ac5b849574d2812a224428670ca18c0285f08e1141f83d06e0d41882302603c0682b59d571f406301600cbf55c9d0598a90aa1141f82302603557294c898530244c3082ca69cbd2da7242ea113766d4d098b2ee57c2097b15a13c0c81300e008b1a0ec0c98b2f4bd80d1322b4a99f53e26d4ca9852b629c4987309e1142082118aac87935a6ac2b823c2e85303256cac8c515a12c618b302a2644b88b0c216c148170065e87f28c2b25785e97b0f20c42e86908202d6f3c6704dd9b535a68c538730ce15c2784544c2f44598f0de61cbc84118a2645c8b31522442b2b7a26774da99531229c3985708a558116c6ab244cfd9ef3926d40c9b135a6acca98914e104518730ae13cb733221422c594e89c738a70ce09a734a6845983904605c0a8b3aa657c5b80d31633a56c0880b0125ec408c501a2655939224c0c97a0aa6350a9f102a724da9b132a6244985d1022ac538850320343c85709e104ad08a22630c5d8b715629c4983f06e06c4d9726b4cf0a20b90c21248d342664c29810fe0fcf334ccf87b3d4c182d4932862cc208a31120143d81f03a00c3b84707e0d4188790e20cc128690c217c5098e1a204397a699ea2ecd59a533260cba93b19e30ca98a314227ccb00c404aca5e9913f67dcec9d139e734e49c738a6d4d79ad356694d199932a624558a713624c39845116224428570a213c0880d12a1041f9fa3fc0b287738e2243a97a564f49d71362543222642c839062054019670ca034548950ba0840c97a2043f82355cd88bb12e50cda9ad3122142884f08a104f534a664ca97d2ea574638bf14e1e43985734cf72fe43c5886d)))))
(br 171
(br 118
(br 186
(k 9 51 0x1e9861ec018550960942282100e5a8790be064178055bc478613421b4318512a64dc098851fa75c238b906a1a43e9f93225ec2083f0910e224c478810be1041e9372a65495d02443486327dd11d1624c78850ee1d4cd8510ca99ea997b1891862f41487126c575771893cc5c87b28c3043383302227c6195f14e08b21cbf02f17d1383d9364b821c2784d07e09c058092ce54c5380509601c518810be1041d83303205c099860342fc4883704621c1f83324d139eb31e2143f87d0ee1742d8510220ee2142884507e0749b0c61b38b42f85d0b61642983f07a0ec1c83104a07c0b80f00ec482f43c33c5f8bd16629c4b89b0ea1b41582700a19e5198e0873465ccb785907a0dc1a81b026678c32f657cbb9371e6649872861cc3042d8410fa0bf04e3c98e3c4d5044831166638bf172214358191fa18c2c83721e4a8bf84da1e0342d817b3e0a5068670a282cfc86336668cb896f2be5747e8d517e1ac2c84507e05c1e82303a06c0886043e8610b21442784506208c0d9423ca54a0d3925c4b68f303a354338550760e40f81902e0346443d3621aa074068071e4ae92e6bc6085f8570a61240f8470e209c028cb31c28466d9d40a68cc38310e20b41ac2583100efba093ae57c219bb362634309af2da0ec0c94304e3546389f734db)
(k 9 45 0x4485180307a21d310bf19e3c4cc8752ee074b796b2be08c0d84515282cc387b0ee1cc1f828d9d384d485907a35591346314a1a1b0fa1240881ec08865982618b90c61641e81ec1381b66c87022c7721c658f515a1742d83702a28d0c9ff33654c3d87512e0fd8930e50c708b58c51723043e8630b6164138f135505ace18a04430c5c89902a2443b85909a0f4791aa07419614c2684707609c0b8c300ac883d136639cd0973050d9b643c67b222b41682718e6a42299d0c893ec9a2143684cff9f70e62cc389ed39657c28977102304e492e33c0880b0061fcb79f138e6ac6da213ee7b4e59bb34657cad8f51822043182700a6599911a604fc9b10fa124114608a70fa1943185b0820ac118f30160040280313633c4780911a1cc2883f02a5dcc943231419e1d41387307a08c3283f05a0740881e9b6c8b9a10e0cf30ca341671cd19872ee57c0e8950f61cc2883f3c4a1ae2764db9371421463044f83f2d657c1c80d2763f42c83d02231c4b81718a5fc339371722743485d08208c0e8d50cf03c81b0c66789706e4ed0b96b11e1041f83d3c4639dd30e3f46a81d12a1ec709c917237a7d4f59df35e234c981b3a65bc3583f19e3041e8ad152274ec8450da5ac32859325673565c410ace8c136ca98733c229d5d))
(br 112
(k 9 43 0x10a7b4f29c331a134048cb02a30c5987504a314a988104613a0921f4598a71061144082d05208c008fd6741244296f2be29c1493700e26c408571a6f0b3a324598830fa1dc3a8730ce0b4118250e207b00e004c32be1c4168c90ea0a4fd0bf5dc67953152508890215e113a5dccf96b31a3cc4094285d069e536a1c42c8213021d4b68cf2a62a4448610323c83b5740527e99131e274588a30a2314dc98d1e63446787d0e21957d0292d40548b313622c3b8750ce2c4192fa8950899714ec89b9436204f69b52fe1f4ae9535b516a193a24dc5a8950e216d3ca4ec5a85d0aa4dc6587111625444b361dc3983d04e2dab39b70fa2fa58a2d2a65dc324149fac09f91425681e45f9872d60c4798932ba16c0887d1943c8190ae0d4068c7162664cb95319e1f4318330627ba1b4327dcf69b52feb687116a814fe9f93a6744db9af2764dc7e8950aa0f4d53b22942bc7b8c70b214c1982d04a05ca19d73466645389b2be33c3a8051bd1430720d4168172b4fc9cb3821d4148070e2794529971222242c803002354fb9992e63293718a2cc3e867c4986300a1741d82f02e214308430025ccaf9c921e034628bf0326a87f0ea1642a85303a3ca1b4327b4ae8a30a22ba0ca2f4488810fa173604d193b0f7644cf99732650caf8f311e1741e80f22e3145e881372ce97b06184b0faceb66568750e28141283cc4d85312219d9d10236c538950f21d4388650ba1641290a144189420ae8da0d4108152b4268030027645283104995a1642783104600c008c98d3062004d79d72de57c28aee08a09e3d97744264c29851006004114c505acd9ef32e33d9d0fa31c3c992ac9b1)
(br 120
(br 106
(k 9 56 0x618890ca34c2e83101e0fd6d07621e3045a8a511e2143586501226c4b873053a2e324599a63d44ea2940a6dc1e9620be0cc9526234431e274dc9b33565fcba96f2ce0bc069431061ec1f85f1921a42684708a06c0a813012344d18790ae2c47a8375b4699bb26e6bcbb95321e0d4f73d24ec2bc6593a26c4c85909e24c4888303a17c2183b06a0ac0f8d285508a0d39a6ecdc9b5346664478f71a633c6480d18e124208390660c40b81101e03788f05602cb31a46d3d26dc389750ca0142641a88f03202430c9d3d274cdb9770725d4578a53042bc3d40a2540744e8970560f44a8650be11c22835196124068b788503a734bd9a30b25cca18cb0f61a42486f0aa0acf34225d5148faac829c4bab27acd59a3326174c785705e2ce699311e62d44487b0a20043046884d09611c1b835036054049ee13ec49b707a254d895b234322698c70b69367b9b701a4c43083f05a02c4a90f2e6274659e9276344618b9975564bd1a12d634c2a8c90c21044485f07a0dc198770e21b40686507e0d41896f052024193684af0ae30c2283505270ca993b0aa5ecba95f0e61c4308430820cc1880d012ac83b024c06b363e9bf37668c8b9892625dcb586304a7b4048bd07657ca988f0ca0dc1a8311a62749d90f11a2245fc19ace4a8d109b16618c2382f05a094058af2763442281913a2244187d0e213c2483b04600c4f82bd591666790f0f615e066879752b64c44d88930c6b09897a1cc388570a213c0e84506a094118610262e8013ba019e578270420949b4dc4aa1f41677cff83305201c3da033de73cc38c90c20fc1782d02602c008d13da66498b3a84d08a053c674c3985101a5fcdd9ab06a5dcb395321e2742b8453dd5d)
(br 105
(k 9 41 0x3aa5d43180759c6887315e0fc0a801342c982905e034039530f20740a81130e2cc4d89707e0c411aba29cac9c71990ea074068b3304658c90b26285f0c52145b5dd0f51322043085f0722840eb9a7a4d89813224dc2da1c90fe36962764e99d139a714db9af33257c9b87307f284c53d26c4c88af07226400a6456d2f61cc2699b15e6845096f3624dc1c80d0972b64dc409ab0e657c5386901a0fc7ba0d05a874d197b3225bc4c8395c4ec8f30a15748d3024c59d0c50873ccfd9e93ba734e39ab33264cbb8a7136644c095f18e2cc5883f1ee32c4c8810c217c2a83301abe8574c5162244578851021943085f0aa1249531a19c5742f82b10a1d41c9430429b33b26e4bd94318e2841a80900eb38cfada71cdbb36774239532ee18212c1c8290120940e81901a01cc326e32c2147a82d06a32c6486116625c4a83f01a126e29e53462a4329d936e6c4508750724c404b2257c2ba0ec068f50927a41a809302186c687a714688cb16628c4bab20be09c0d80c813196b897b00e3dc2381d01a2ccdf99b30e56c2e267b1e564db8c715e284ec8092c456c9b8670760dc518cd8a33a27fcd19812d656cac8c713619c318e697d2f6214b695b18e3b8912c41fccf19219e26d530438130361d41681902e054058a90de3144b8692b645c6381d15e0e406c1661aea5e889)
(br 100
(k 7 38 0x971261b42684107a0e4168210120142142a84b072104028031320f46091a1f43989d3026e463801675089532622d454840aea784c38c30e214422810ea983d0190a208c0e8c726cb88131623d42299e68c188f31bf32cbb8973366546189d5b43a85eb3a1e42b823002678652b61c4f59df0f6104fa9ab09e11cb88132be25c639fd3d23cccd8c30e6654c39770ea1442281d13aae895)
(br 99
(k 6 39 0x3b28c5649b1a207c4c889106204378670be1542283d066678f33d277cec99b32261caf9430f60d4398c30c20fc28c6187f0ce0fcb697a5dc658970ea25434847)
(k 9 44 0x528310560a41281f0b20640880d00a4dc7aa114127c4e39c52be2a44485707a07459c0c80506a389b90ae86b09a0ac0e81715e30c4197a624a98a91121c42b8232ccd19930ba1442281241582910a1140d8112c42a9c934657c9886d07a26e0aae885f4c79592d657c548a707a23c3f87703a6cc0d91adf9b92622941a93dcba83114a4d95f14e2c49f07e27623cd99732de29c1f81901a45c5783705a4c423c8d14a06cb30a3136a997a15e0fe024a33c672cdb97d2be56c1e81324c388182218098a7142204ae975052064a32f4f88b31061e43b83f0460740364695e664ca8710ae114c333cb397526e1b42582933c509df38e6ccd799b2de5ac9d8991221fc3b85508a08c0e81b02204882933c4097b1123042cada4dc538a12e65d4ec807276598b134661ca19772be2741e89b12e1ec3a8732d414a0f41681d022b38388570ba3d45287702206c3c8130da1141d83510e6e4db89305a54cc48a111e0fc1e83103a00261828c4281d0f2044078710de16c2c84b08a1041f83d06e0b40980900206caf186ba8069e303a2149d9932d657c3183f07a0ddbb38e2c4529cd4561c4009311422443c83938a6c47457506e2cec494606e21c0992682ce39af2de5ac3b83d0460740d9b30221464d9a32be1141fb3e4dc00491a2f42784b0860b405946294baa25022ce83d0461c4b69f52a668cafab2679770f662828cbd0ea13cca9892d60c43e8932be2d4548890a21141e83b15e08c0e84ec618a7132244448850c654c2d89b28c1b86196b2be56c498852a60f44d97a0bc28d5938e1467a4ad8292b20f40e81b64405ec688109615c049ea0fa5799e1eccb1672b20d40e81b0260340282a97f1520b5049dd3ee7c4f79e13b2724e39c5346654ad84b132244428710b205415c07ada03b28c4993714e2142583d06e09c1181d036044c52b27a4db8890266787719661cc89430f21d43986107e79895)))))
(br 121
(br 106
(k 8 60 0x7b83d0d60ec3987108a568cb14e24c178210cadc8351a6754d099b1b6304189cd635029f73e268cde9e533250c628850b20940e89d4368642a875c3f3255937e6c4d598f30e56c9891707110a074648890b65bc8d04bb3ac4a113ba2e45a86485f06e094078091a20c44683512633c4587b0760cc0b8690d1126c79e32e656c8b8cb18a2e45982240e80b00eb397e3d418205cbf0de16c088b303a2444487d0ee114c98f511a22c2a84925cacada0db116344109ee25cb796522e32c638c51722cc4886f08a0ec1a8648650ba15c1381100a00410ace0622e427821192cf864ab2ae80ad63dc916a4b85519e31c6285b0b215c1682704a0740580500615e084378890ba15c2a83300e32c348251662fc538730a21040680b2b2b79872f627c1d824cc957575)
(k 9 57 0x4584082cc0f96f33c2b84712e22c3d8750d208c0d91a0f4638130e634c27d59344ee93115e2643c863c1f83105a0740081f03200cb68312e6aba6d8d2286b29932f62cc9d80ae06c0c81702a034038ba1f5651526787b13e0bf59c8d1b12e208c638a705a01454869afa124138453443c2ae8d11661f42082d2f6064b6ab2629671b689d0aa0938e29ce4a2142282cf19dd3ae73ce59bf32e61cbf97b2860540680700a63c1297327631c9b82d152628a30f62cc4b8891062043e86113e17c2a83305501a02c03805344b930206889b234d31b66480a336c4684f10e22c3585908a0d40caba6285784905a064234ad34cc08b311220c950ce1a64c4388cb09626c3b9810fe1ec3983f17d1921440e81b0d26d9b71421e459cc687f0fa1ec3885107a08c0daca7649b83256d15aac82548d2bcf505198a11a1527a8b336e6893105188b0fa1c43284b07608c10819314be98d2f619c22aba6c4c08af274234214568c766c67a130ce11ac49e137e4c450875096594ba8af2941827256730e31c4d8390fe19c0194332a764db9ab26e29c448950b990e17c2a83b06600c6a53b13b67cd11425d4b5))
(br 109
(br 126
(k 9 47 0x63465b263045f8b30f61a4338372de13106b06e09c1081500ecc8610b26a4a121c5496741279ca19d739e6ecc69872e60c47b8bf1061b41386105a0a40e81518e18c1981101601d9108a2c4ca8a70f215c0682959d0ae1f45480b2de6485b5d4276608c714e1ec2c85709a0ec0f8450820ac069916243ca31c208bf12a26c428630ba13ca1b228950d9f73965ccd19af04a6a4d093b0d21445399d31245cf68c133e4c4cab021931360146385909e30c5f87b04645c378690ce14c2582501600d652de29cca9810f215cf6afa7046acad8510ae29c3285b0a60b41180d016322cba254326843d8690620bd09e4b8055f4138251ee1322141b82d0462cc398633a273cca83b0b602cb28392ea4c40489534c8b815cc931c0d4af8310ea2fc3d8650462a43689911e1c4288250b61342083d2ea0e4069731e426cc1312b8829c248112ca50c4d92e67c4296f3826a8438911921f4398710ce13c1c82303a15c61a1737e6ecd78530760c41682704a02c028030b390e0440381902e2cc1c80d14e244338630b66985e952144a984532a27c29c3385d0a20ec1a82308a639f13120a1342cf9892e2594a993105201c3e86f08a1041d81f03232c488730c616c1c81701a2cc4d98200a144049aa04504203c068a9012648f2ae89d)
(k 9 44 0xf62444284b08e438a907250ccfa0d39e59c6a8a702e034bd2763445883e81d1a62c40b9927c4cc9310e61441d84504397a3782305985d0720740b8912f4a513e15c3884f1060a50ba2441f84b0820ec0f81901a5e93a654c487906d06d1463084d8fe80cf49173b6624c39731a21f43d89f0e211c1e40a85eb3a7d4328570a2624f29b13426643e8716041e4913e232c588c089e82423c5287113e04c9d9311aa2544187b07a08c7332a1971b45882521415b5fca313664c47a1b416824d19431aa2cc3585108a0fc1e83703a06c0896f38e6cc5bd5f32a08c9706d31a2e4588a51420c4988bd12a244a918d1a22545e8a53b22cc319431962fa4b9a32be4ec988d51221f42881d2741a61642183906e0c41680f016b782256f1321f43a85b072034058a52f5019cf30e27c2388532a1fc3d8184bd6042542884f07a07c3c845046044c91527b9ea31c0a96d4ae9872ce3544885906609c0b8052f46493b26227c418790e21442280d0e61ac2b84f046878bf))
(k 9 64 0xbf865042034008672b64dc658bd12e13c2186f30d6f4127dcb59eb36a6a4bb89f32663c5c89b0c62142d85105e1f4679431fa7fcee9bb3626acd19973122441d80730e57ca99311121a42e8570aa00904b8da1942982102201d6d0a20dc14815324f480d0812844480922043a8650620ac1480b012b397a3f4c487308a2a4fd9f1346734ca95f2ee15c118208092e4ec9d738e6d41f9370a2012679c533232c4284d85107e0e41b8093245390e2ce50c9b9310ea3f46587308a5ac1d81901a01c5d0284ac83f05204c0597a438ad346664118a93121445c95f14e0359130e11a16633aac9b11521341f839324f297d0ca0947e8890ce1745c98d2be4c4488f22b22ccbd8af0de0ec449312e2134129d7102114cc99531256c3a8650ba3f4548a7122214288b92542cc4a8ad3e203c5e83d04207c0e82b8090020e60f58d4427240c8c943232ce5ab2774c4931354d58538630fe0fe578594612f61bc078072b619c3184301230ca988133c449466993b00f4cb0d65796204e87b2ca0dc4187118218c1f82d00259d592ea1447e8b502a1e81344684cef9cf3560d4bb9530ca07c0680b12a15a3090f05eb7a093ce6c4d48dd83b0261acbf8e627c0af22c9b16a29c4f87d0f61841f80d2144993b0b38590a20ec0182b052094048071121e42b8470820bc1080d0022748d574d53b2654b88a11021d42984a9922cc3f81fc01966c097d1521822d43d86709a0ac588553625d4d489f30e3d45687709209c4a8b682f014ccf3361d42684105e0fc1c82706a0b41081902a04c009ea50c318c273c0687f016116c0a093766c4c382441d8310560940780723ca912643c608b116a1364295d34c579db32e29c3e8c898e2cc6a40e81702a01cc914a5e82f4610ca18c2d81f02615c188a93426343b98926e5eca98a7112204179467b82bc2f4d30d30fa1d438851324cb93b3d4d1))))))
(br 174
(br 173
(k 6 44 0xb39e236ce999b15a16c708750de1b42984d08206c0c8c761d06a0740a7acf29e33b26ecdb97f2fa5d4b68cf19622c4387b0962260ec4a88d0d619c3185906209c0fade5ecb896526e45c798bf)
(br 157
(k 9 71 0x3c4898b709e2cc568a914e2844d89910a2043f87d0ce18c2e8890b61441482303630c3f8330d217c2183705e3c82b13a1ec2e85b05204405a210ca154118012b2224339a509662cca9792622dc4d8ab306304be8bf12a214318411ad3fcff99b1521d428d8938e6acd18a73264dc898fd1721922ccd59a506e2f45c8a90e21941e99330e604559832ee5c47e8c514e2744a87b0e608c348633b4b28b39e6bd9cd34e6646d9d337621c1d808835062714d29990ce5acc987309e6340f8a70e216c2598713622c3e8770ea15c2a851086094118568b583f0760dc1681902603405af6834e49bd37669c1899912e12c4586314e2241a82f17e6a9711e25f41872ecd52fa5c4018811c229c4b8750de13c2684b0820ec0c8631e62fce38a9344ca85301f5af3cc5d89910a1dc388211420fc708c9146144cf10e08b13213c2384307e0dd7b16b05e6a8f33de734dd99932a29c4b89310e1d439a6e0bb354fd0a31761cc358670ca18c2283b0720640a9b67b8cb1770ce1cc2288109a1ec2d8530622842599b42e79cc08a938a664c49652fa2f6684cf99b302174be9650a607c6889f1e21942f85531213c2183304206d8b14e1d44d9cb2e2264378708f11922ac4181317627c4d8990e6284c33da7943b8cb32a5645c8cf12e22c2a55f10e33a6d8c58db1462844d8930fe1e43784d19e22c438831021dc3aa627ac1c26d8432f64c4578a914e2345ac399652b24c46888b0c632c5789710e1ec25a2660c5f810c019c23b45c85506621c3f85b0961cd775cd0f)
(k 9 51 0x5dcb58c102e2fc5b88706257c5987315a2344286f0d618c2783514606c384288b30826943e9752267c44c8890720c45e8c117622c1d82511a27cc69952e225c3983514618eb98690ba0af81101601ccf2ee5e9f53ce6b4cd89732a2743c85103a1ec39a0c41799e0ecbf80113a1ecf69bb34e68c4b95f09e67cf489336e104ec8c9354519730e678b3a774328570690f611421841042075810c483b12623c1486d30e254458890d21641f8c7096104628190ea2b2708b712e1f4bb8d503e1c25e81d43cef9d71a66acfc80c95e4a1604988790323044b8910f6104b78d515619c2783907683502e04cdb112304558990ca0c41987f0861040f81b5ccef9cb3125dcb59370762e4068ad1261144688b10218c2c9fa3442ea31c4e89911a1b40297a5ccf112685d06a0740a7ccf58993ca6ecd598d3125643d93726227c1a8c13c627445b0233c419df2ee31c3b96d39a6548988d1021b4b78d51a21e4339ee13665830e7e97f2e644c5386736cb796b0c64c4658c517224c488891021656554c799832fa5ecb38ff)))
(br 190
(k 0 0 0x0)
(br 218
(k 0 0 0x0)
(br 157
(k 0 0 0x0)
(br 189
(k 7 64 0x33a68ce284b0726fc299b935a65cc096b18e18c2180b1722d43a87109e5b4b98c30fe19c36f01ace66cbc90f5bcee9933ae754e49c33766ccd49a734267cca9911fa63cc39852fe3c4708ad13a57cad9172263fc768cf17e2a45189f)
(br 169
(br 155
(k 0 0 0x0)
(br 183
(k 9 54 0x1770323850c8b534c16b0a21ec3c8610b615c1f83906e0b413815644b380d0e670989172bc9732262540c317a01c588a711e18c2e83305e0b40780d34d8d12220c3d84d2e60c46489d10e1444287d0e20dd590b3916b29751822944b8532ce2743784106a0c413807002304588ab026254168b705e56c338190166d8b51121f42d84708a0e40687f0bd1920cc2e8510620b41381f36c609b1332654c685b00a624988470820ec1c83510ac08cb16a2242280d34d008d50f618c568792ee63cb583c95b3d4f49c71722644688104783b066094029b6b29fa18d36257c6882101a30c368311ea3245489911a064bd18e704ca8713125cc988890bd10e8750ca1710282d0399732a2242b80d2e656c4187d0f614c648b50720dc138c69ea1c56d3d2274f12fe02314e254468270be1040b8732ea6989d0ee25c598db3ee66cbf8cf1160429a65e8c913213c2582d12a114139752623046781915a2944e8830fa1ec388530760dc23cb30284971821b4018a714a1e41682576c2281916623c139b6439670d511a1ec328430ae0ed133dc76844d750618d33f47b86b03e3045b845076014568b514e1f4238350f218c2088b05fc3d8590060bc138f700a6d8632845386b1161621b43085b09e0ec1396b1da0dc168db19e1e4358570a21140697f22670a055e42f4f1604ef99331227446845a5080d002768fd02e0cc788d514a274468890f61e44a82f01e25c2f44487b0f21d4298973dd8f1a203982f5d4c3436804c789d0c676cdf97f1aa34446ae678ce38990e397316e25c5988d0b33dc7897a1cd109ad3326245c8790e21ac2b85109e1141380d016b69e904b85905a0142a8132f43c57311a1455907e89511e224db5950f)
(k 7 32 0x6785f1367897a7e4cd9891261cc6195932a5e4bb8ad0da44c5c844c62c8983b07207c0994631ccf4367cccd98712e2543d8730d212c149722cc5689b15629c4a8730b225c4087b0d215c1c84b05207c0e81700a6180cc619462e44d85907e074bd3ae5dced11e1d45b81ee4bb025ccd095922630c5b89f0e6194439b61793556502f9ee5ac6183b15a1144d8810c624cfd064cd53dc3f8790c6104d3)))
(k 9 53 0x6187f13a1a40985b04e00c3d88f36c4388b1021cc2b8431c934a5dc6082d1323c4688b515a29c4788d1021cc2d85707e0e4d331e254239710a11a61b42984d0960cc0680716e11c20817002ba9971fe0e62f41c81731c318176468772bc988d11862ac448870ba15c1a82917a2141d9b114219c5c8810fe1d4262114108870fe11c1191a6c455879192314508251722c43a85d3d47e95f010a10414817016e3bda3b8fd18a3cc688990fa1a43285904a0840a81301a6d8ff594ca81897f16616c208390421fc2783705a1e4e12ee5d45287d0a233ccc9973065c4898c114e20c398708709aa7f4e89992ea5c4608bb13225c458730d214c2882531c31c2782f05a0440680b002c68f182101637e2243185905e094229aa664ca8733dd9d396344388570092ce98e709a33162fc428730d6194e38630ae0d40dae63cc1927b4539e118a1742584504a084c099934c6187d0e214430c1080b33cc19170ea345099e533665cb98f30e62c4f54dc17e2b4558a51321cc2984f0860bc5083912e2343e86d08a664318870d219c2b8512eace8f540a305019e13be72c798d10ea194de87156c87ade774eb9d53766ccd498519628c4f893)))))))))
(br 126
(br 118
(br 109
(k 9 53 0x17a1540b89b5bd413025e46084d13250cca9172726398f2fe4ec5987314227c4888710a1ac328630c30ab04663cc18d518e1640a8a513a18c4387d0f620c3985b0860640082b98f072b7a822fce398113230eaf9790a510e1ec3196f05a274ca85d0326b4c498330210cbc8cd17e1441089909e9c85055d2da57c338cd15601c638c113a2fc1d8a51321f41a8194c48b8b6a8627cbb31616610c1d81702a0f2284428730620542183b0fe1f41080d14e18c2e85b05a02c0ec108271c22ec338a513a13c4180b3ae74cc58b30b673423c3384f0860ec10b1ea096119a05c02ac63044c8892a631ccd89f3d645ca187b0a6519470308770ba0444a8814e410a0f2254428630ae03454a72284c517d1421841cb2a54c4e8d50d50da1542281732218c2c8494c4970279869d82700a50d570bf58cd89ad34666ccc89d0f610c1389533aa08970a21cc2793943e834fe9f93e67c4f59d1392604668991221d42e8490722760bd674b18c717e15c24819314419611023344c87b0ea1cc2e97d09e0b40eaba69cca95f1aa5e4b98a13726244f81a44287709209c0698a4ece897132e58c6a8a112aab830d5d6143e8146b197aba82b65e8570a213c1c827016a0aa63050f)
(br 101
(k 8 44 0x15b2ce1f43b86109a104ba9732e25acb09851c23546486503eb78b314e09c4f8911162143185d0761462ce5fa1f4267c4f09dd11619c3184d04ea09bb3726cc618c114224c3782155b0934c4538a11aaba8b507278d009fd3be704d89af32e644b395314a2744187d0f608c0e80505e84104a054489469c8e10b2734d998d0920fc6a85b08a17eb79932d60f40d82eabf8fe2fcc896b14a20c3d85b0c2014fa9d71aa31cbb504afac645c16705a0940a80b0029c8b93345f9f93425acb085d18a2443e8770c61043c9711aa574e897519230450aae2ee1ec8f8e10ee17758d5d15b6144183f1766fcd18ab0fa64d3b)
(k 9 58 0x15d311562a44f89d0fa1dc3785d05616a9c95d19229c4c8690668a70da0ad6f17227ceb9d536667cdd9b936e6d4cd9972f25ac3b82d03e59c9891713a264458710de1a42b89350cbe85ea82304c72fe51c9d8ad142244468870d61945d49b9bb3726accc9972e61241a82d026034059772d658c628970721dc2b82f262784db9892f21c4379672b610c2245e86d0823143e86f0860ec16a7257c608ad0d214704e0444a8a10e61b43486108a1041f81322c5b4d79a133a5bc399912ee5745388d1421b43486108e1041f81308718e12c2080f01a014b18530326ed75334608508150220343289712a0940494a0a657ca185102a5fc028b314e1242083105203cb880d314334c917224cc313a26448851d6d0c9574d555cc5818a2a43985d0a24789130a604b982102e29c448830e21bcbfac65e4c19711722ac3d85b0356a097a24c53ac61e4388a113a25c3285f01a5f89f3723043e97528e45ca18b31321fc3b9460cd4e45e84308207c0e82ba7625c598232be21cbf8790da1541097d0c25c4b796717a27c3385f05a0a4cd574d59891261c4c197913a56c5c8890b654c4885d0930b61041fada356644c59832fe1743882715629c4d88b3122e45686114a274448832fcd89932d63243b859c2483d1221b43485d0b61140e97aa087d13b354c29751822643fa1e1423245c87f0b60eca196d13e5049b89d1221dc3885d1262fc598ad1522643e97663c42863)))
(br 112
(br 174
(k 9 50 0x1753908d2d2584af90f1ba1dc6d8c71662443d8790e22dc2b8a90508790e219c2884f0322b539615019ad0da604b59670fa4aab622c098770ce17cc2a2541a7dc368851666a4c983d30651c38855192284498890fe18c0e85d0960b4108071961f42d8490460d22343b8710de1b43384b09210c1e83303a044229ee7849ba760d4912ce9cd2d27e4d687504a58c9d9fd38a664c496f0fa1e4398710ae144278395040fa468b328289d12a2143e7b4e29ad3025e4b38ad0da1a42a85105a084038cb0e208c64953092075b52da55c254b38a90760dc038c90922043b8670c21542985110e30c10808a1bc3083b674538910a64a85b04a699df02e192a087b35a634b18db18e17419202c1e8770de16c2a8530961240e9ee08a63851042b986d5472de5b4b190f11a2cc3d8c7122204248db1d4b582142881301a01c01b3a0de509372e605c5996721eab9a51ab05e65850aa60ad2542c853082334a997f0ee1246d87518e2dc3883105e0840e8111961412f6cea112fe58c5b82111654c548750e2164c49425840c9a50c29c8134568a713623c6388b0ce13c248214e585654009c105217e1665e448aae60cb390f15618c2996b0488a70be14c1080951cc386330620c3d87718e59caf85505a2cc1c859aae664bc8790e61445a43d8770e61443785310a08c05836ace18c2d82105b08a0b41482305e7b8cd1a10a65fcbc96b10631c598910f61dc318514dc2cd5703a57b3a03e92a6385d316214d29a33425ecbc95f21e084038cd0d218d731966b4a998500bcc32bcf69ab326624a09371262142e87d0b61567ba766a97d)
(k 9 53 0x54859584f085139a714dd99f072674449911621b54100dd1741c82f11a0a40c815022004a56554105f8cb10e5486d2d634c568710a21241c8276d5039812d247c6688158cdc97b2f257c0cb0720b41282103e0040895211a30c4986d0722fc27825585b542610cf6851332604b789d0ba0342c84d18e0b21342182904e094b0b2a17a1bc368430720bc168130223362342483d0720bc1382503204d614dc389c12d656c2b426ad2ab829c5496a36c568890a21b430859046505473421a42082a43996a03aa86584b985d18e1e40680506a08c0e8092be2c4268d517e2b43e8730ae09c3f8512d4cd0826451296719905a1b4af8bb8a91121f4208a751c16a5eb4a65d6f014d7755c2ae5aa8e6b4d2997192bd85aab62860dd1261f43c85b09e03c2e96a26c3084107e04c3faaea98db0c60a70d222c3286109a12c178b1079162134169aa54cd33065cc4e83906e2a44186e86b0ae59caf91723e18c6481316229c498790be1441c86d2fc3e8a99b61ec8514610259c0d8ab0c612c6d8a300270c459b908257cb12ce57c1f89d06a29c3f86505a1d4109f51461e41480d0021b4e28b70b66ecb985330624cc097d1925dcb08690c22b4354429793fa5f48f8ad0fe0f4408c92f43e8db0c61054706a87106259c8b87909e1b431841066005432be56c6d8a305aa9ad243c6581a64297a16716226c5689d0fa15c2780d2d46aade7f46d8693aaa096b0f70061ab7d46a86908e5eac600886a28cc08bd13a194228adb4a57c589c532e63cc697f2f65e45b8af13622c3e8750ba074068051a51562744284908a504514421526e96a6f4ce86d0c2105395b4fc9d112a07d56d31261cb79631160e43c8610a20fc068a530263cbf95315a1b43485d03a7344a85556cb09170820c26e93b4e4e89b93225ac6a8c91831421bd372fa1671261ac2d83b05a074088011869d8f710e19d6914e57d85))
(br 110
(br 156
(k 9 38 0x18e284628ab13620c8f8bf14e61449853055c57883264ec83d35a69cd185721e32d9f01998a294b296117631ca98d316e6b4fe8ab146092054f53343b86f0c50aa0bc5d81716a294378450660c4038a30164b19422fc5d8b70da1941581715a2d4870ea4583901221e154be95705908a0c40780911a1440690f574790af2c656ca08830c217c2b8d31966ecaf83f01e0345d8ee584b781501ccaf55cb785515a614bf97714a584049432a657c658610ae11c1d83506114a19c4f8830ea1642a84b08e08c039162ec4ea2e3325741995721e2ec159410da3342098e2556718516e54ca18bf1766b44a88d644c330663c7b8b08710ca05c048a90920e4bf82530e56ce280f04b1155d36254c1e80d30a2fa2e85d835062ce83487701e34c5d8b70622ac518630aa0f4198290eab698a644c08670c21446148535a2242144f831694a183340e81101e2a56d0ea50c9d8a706a0243c9571962844a84d0927a8ad8664c5282be8f512a2143a94a05d18a2143094257514a093d2744a19b5362694c68650725b45f86708a1040f81701b98e5bc8b8f701a2ac448bf0d618c1188505f83f04229c0e8b269845264b08cb0451ee30ccd1432da584388650c21742c84d2b63a8389853a250cda9a52c24ec3a86906a52809594db)
(br 174
(k 9 53 0x594f72de29cb18a90c20342a81d2e6804e69c338262c5689b0ca0fa0f41982f04e014cb05a0a13143a8610aa14cc33e2254c68890b68095cc12c5f98a8a510a013d2754dd98b1a627c4d88700239e5bcbe87b0ce0cd653120b4db0b737e1a43385708a10c1982d04606c1860d41588759c5386705a5d9cd38a66c4d8530604952ca3246089b05a084009862c6458ad10a1f43185b05266804b062a42584d87d0ee1bc1e89f0ae65889043a1e6da761ee6fc2284306608c0d8bb31a26c338570960a40080ee0a40a81302203403976af8a71366d99b10f32cd282d6142fc3685f0a6134258350660046985518e22cb189f45c0bb27cc90fa2243483102a0244d8448091a66d88b82d0560546989313e194278092fcd683504b304bd832a9d8590d21941e83b02a0443e8092ec4d819060a765bc8b90f18a214348672bc378570af31c1a91f30a34c950f26a8548690ca1541e82d0460841f4228391060bc0b99d09a06c6989b0ce08c108870ca11c1d80105a6d9db1161d42bd673be5949dab60308d610cc32f60d4af88509615c538931522242d82f04b14e6daae1175bd9d42e84507a0b3be5b43a86503a1c4c097d23e36c4d8610ae1541d83506605c0098655cfb9cb34e68cc9853306504568a9126224408850fe1f43185b07e0a405536c2994111a22c448770ce12d950fa1e43786d0ca094008264068712bc1d9aa5f42c82d3dcaf824c038010ca15dd134a59cbe9411ee0b46a9a6a38638790e61943186109255c7b89b2ca58caf95b21ea9800ecf9aa12413813b1ac952ec2a85307e0b41482118e074038d33dcf299930a604be9530fe3344387315a2a4518a110213417662c3e86d09611c1f81b032004638ad09e1fc068790a613416813012304209ee1d45b88732537)
(k 9 46 0x2ce24c298111ee28c3685b08a114f53aa714df9bd0da66ccb8c70a6186ada21406804c68ab17e6d98b326585413d26e4d29a333a604bd95f09655c8f8cd18227c3c8136034c31b63dcb394150cd49973125fcbe8cb17e1dcad8b716704f13e5fcbd9772e6584648770de16c2981b026ab8a913a20c3d8630be0e4579831261f4dd8648ab3dd47019a45a86ab8ab01a0143f8c732e5fcb095b1962a46486316e3dca098b126a996b14606297eeaac6b69fd3a210201d36c6483c98618e2bc4684304263d6f0b39863544287d0162ec558890d218c10af65ac1bc6d96b12622c26821205432fe2fc08902202c04805002caa862d4638c50b2284af8c117e1f41297f0f210204d53356674c38af22e1ddad2fa56c518d88f70ba1446a86d14e20c5086116f5fcc984b58cc4aca06689b00e1c4378550861dc068990c217c7a8530720d40a80f30c4984b05e325572e651c5d8a12823545b8ad1569d93712a276c285945a89d1121ec3084107a0dc1a82f0360540980310212557142154549853065ecb991f11a2ec5b8ad12622c318a312a17d0f)))
(br 109
(br 156
(br 98
(k 9 40 0x4ed430e61c41f82f2de3322643880b1344d8754122dca98ab122b286504a376e6821d5d654cf89d1cd2a62dcc196722e29c528850f20d41698f614a13a26d4d896d1661141d83903e0640b8090698bb1662ac5182f05ab68bd0322c40e85e8a30e21a43285709e054a116e254c2b725842080eaad98627c4a8850c616c3d80515f12a1cc278850c603c3d82f00aae96532a2dda50334228410f20ec3987105209c12823032664aeb56264724b18a70de16c188275cc9d84fafeab9e934e694d19d31762ac199852c22dc5186383b2de57c5f90f16e164299d359cd898b3062757d18732a64cc58d31561ec3989b2de45c5b8b30d26943285b0c7ab61fc1381730e5fc0d8c71762dc558a70ba16c128191321a4328215b4d087116d5f4e29b516f50c5b56131227c3c8b69bf33262cc394313e1cc3693b072214069b91425485bb8254c4a8228ab13621c3985504d92231c558a70ca0845486d04a5e831a761c40c879072824b299905180b012114118015ccb284103205c9d8ba27631c558a703a27c3984f17e5cc9957541)
(k 9 52 0x26cc196d22e32c318590920bc0daca12cb084317617cad9431ee074428950a20d4c89122822dc5383489702e66cb393b14608c558590ca034c399d2b631e2fc4b8830f611406809002d29c521e604af87507250d652ae01291232b1a3341ed9114101a674559a55f4a987959d574d08c708f254bd13a0162fc4e8630b209c6455b22e3dc2d8f518e2ec598a7614bc8025155657946a4cd43a804fe9bd1226e4d68bf0c22ac3d84221283503a00585195149f13de734e49c334e684cf8c70e7b424a8853826444e8af86f05e08c0d96f13220c358270160045187711e64c5b861156372c297a7b44f8790d213c0a80d16f2ae2dc5389f1321e43084f0420559d0b25e5068730ae1a920599595149d539267cc889510a194f50a2508684b18f71a623c3d96f18e54c1699122e63cc69812860f4009423d42c8512da704b08b70ea19c228410760e40f81902e024beb2a2fa60caf8bb286264a08f513e2143c83722e8650a6508cd4527443a8592f25845188710a19c2283b0720640b8092fa1ea1954136a27c3985709e0546759941a694ca879594e094a0cdada2944c86309a0c40697a5f42945d8a70c61340f89110a174c28ca284598793a2504208952a40b30de0d42f84f6a41ee1a42682501628c0089b07a5fc178990062ad415b40a105e0044c883042035e92f59d2a6142c2aca7f43c9b54327bce89cd39270cd399f3222dc5489d14a144208952c4c4871))
(br 157
(k 9 49 0x3d42884d0820fc0f8170f20da518c314e01c4e84507a32c4da82284118110162ed0e9cd35a6a45b8770aa144178290e612c24817314af8cd1821d412e61aae7ace29b934665c03297d086104cd644af9d33521f43482535a6246a8991226dcbf88137a6c4379a518a1c50f3065cc5d8b71461767dcb99711aa20c3686908a0fc1b82303a02c028f7504a185f59419a194288430420655712e76ce99c93622a42f8a33826b4d59a534267c4e99d28e63cc19731762dd8130a62c558951632ca1bc4287d0725cc6a8ab12e254298b39953063fa3242882d43cfc99f2c2254e186183f0720dc0880b00221e21c2284103e0640b88131e60cb083f1aa0e4038c90d219c3284f0b2094108152ecd28438c36dd850faad8f713e0f70ca17418acaab94731650d6934e3961c4318150d210c05830c0dace56c5e87d0c60d40a8892be509710f205c4da1141a5843984b07606426d930ce29c988cb10e1bc51c1382502a02c0196155cb98af9732ca584338cb16e29c378730c616c2181758cdb8b31730d210cc59c336e5c42984b3065f4a086f0322a4518671361d43283b1ee58c33a47ab62e22dc1d9832fa3dc6183d12221c3382f6ecff9b52622043884db2669d08a0d3c632cab96143d5d)
(br 160
(br 174
(k 8 35 0x5bc4f99d106d58b314e0bc488570620b40590f17e2ac3184f0920b18febf9171861ec2d8230de0dc1a80126231c4185306586d08a0e41a80700218c4b98a88ccd98b2a61347b8495bd10ae634c4d88f0adafe64c2488f1ee76c5997537e31c4f8830f614c1b89719918656c8b87b1ee31c4886f06a1a400877056175672d2714d196f4520b56504d1861cc2292a634448670b1ae631c4f82513623c3986d01200c7b8c318b1a6194069750f6004b48f714e13cb7aca254e69c13126a9470b38c31762dc2d81f0260350f3b62fd078df9ad03223cc997d3161ec8b8c72cecf8b39967e4c693114e5945c5632a61a62ec418651020843b8690660b5ab68c6596322e3dc378b30d61ab5d60945a8ad0a9f93ce634b390f15629c4d8670c6b782620c41681702a2ec04aeab78bf5ccbd)
(br 177
(k 9 43 0x63cb98b70aa064088d314e2fc2884b05226dd514a2c510a154026a4c898b2d23dc448830e219c3085f01a10f2f4698b31061bc4d8710ae1442784b6d44084904e05c398408c595b13659c3d86f09a114088052f41842b9a632cf500542d19609c2ec519ea65ceb9d533e54dab45a8acc496714e26c338630ae13c0585189b1766cc80c119ad1761e4519421dcb887d09e0e40b8cb05d825ade4787b02e7ab1e854f98228210bb1460d4f517f18e2dc5f8b310612cb79673ca26c2297adc8b083d0361dc3884f07208c0b80719202c009b35cd751cd0f510e1042740d819022659b932e6245f85515b03603400ae6628951122043384904e3559510a0ca26c0b8cb45a875079e938e704d498930e5f4ad8d318e2dc588991221e41c8730a21040687d0bd17f0a20e59f0712d256c1c8c717e05c3e87b30e1ac289617b4f985714e26c2785e8790e21ac2884f02e035b943a10ab987331408100626406b1e1844e8830fe1ec378670b608c13857012478baade624dd8cb0e60fe17c2884d05ebf95b3d417ac39892fe5d4a99311963245b87d0f21c42b85107205c069aab68b6a0306e0245482144287cff9fd3e6774eb9d139e6e4d89ad32e54c508910ba1242fc1382303e0148787f2debaa09332654c489b0fa1e4398710ae1442783902ec68538bd1e52d20de1242283f07a0941181d0360157f17e429fd0b231e5fc3997630e5f42f8690b262cbaade08164cf286f5b565)
(k 9 46 0xb397f3fa714b996122e30c5f83910a20d47196724d799131a2944884d18f1c126232c638c30062dc418730461ac338275a55314e50c67ca387b19614c398790d20dc408950fa1b424839142ad9cb2ca6a45489906984d3d21ec1cada2a4db9af09e68cc997122e29c5284901ac5d8810da1040097a6b56d42a7fcf49b712a1cd6133265c1752f56d35e2741699704e1ccc497f12a1f43c83909206918ab68ab3ca764e99d136e6bccc97f2e620c3b87109e2c4508a50fa19424837066254f51964c4ff9e936261cb8aa61a513209c028a12f58d06d3265d4b991714e20d7d06d0660657d17e7f4fd9f93e67a4e89cf34665cb996922e2941680511e13c2583b0e62843d8652fe2ec3f84506267c068912c21f44298a0e46a8c912aad80ccbd31615c279750aa6546587d21e1c40a80b17f176034618730ca02c2784902a648a10764c50da5b4d485f322635612e631c4488301a6e4509870ce124179ed6b44c8ca9ea3543259938a5f4589695956f)))
(br 135
(k 0 0 0x0)
(br 161
(k 9 35 0x15728e1fc2397315627c0685f0a60c41682704a02c0280318e604df9a518618645c5988f0fe14c258470760343785cd6f76c199b3406b29bb3162be31e6041681320d5942483901a02c674c33a665c2d98b05f2ca31c30849302ca83481d5c56f4066d4cd84719108e0dc0e85f302cf9a62ca51c488d51760dcd388137e60cb987f06609ccf96701a6ccd298b08e7b83dc068deadeb68a14067fcee9d93a6744cb91714a124db8b799f22e51c558670322a44e80d0be14581362694cd98b3065cc5daf22ae3dd870a98a70c61041c8271945d8b30ae2c44387d0b60f4604d484702a0342c9b331e694cd8212e645c4f8790d2095653b262cc19950a22cab8b1a1ee57c6a85306209c1280500631c1680d01601c698c30b287b3862746a9c937a6dcc380d2e659c3f8650b63b8250a20856f34e5e434ac20ca274288b11522043e8670be1e5311530bd0bea39b316662c3798722e2ec1e55f0c8adeb29b73bab48a312a2a62ccab85b2be61c608c7aca31eeb97134a62c5d98312a1ee15c058051665bccd9932e6034c59831762ac3485f5840b63043f83b2e6aba6204d84b7fd9f0f215c3b9933f66dcc59730c25c4b29531661bc2dad228d75)
(br 93
(k 0 0 0x0)
(br 178
(k 0 0 0x0)
(br 195
(k 0 0 0x0)
(br 163
(k 9 44 0x1ac1181f026034618c78770ce1942a83906e2944db3e68c4086189d1122143f87d0d618c2e85709e0fc1789b23c2d2044bd06e1cc308570a20cc1181d2e676c4c8911121f4318850b613c4e94283c21c4e8a50b6f98a90e20750960fc1481d01e0356d0ee10c3484913628427b8264c67c6542c84968cf39c52c21ac1b85b02e54ccc8a714a1cc319735e4284e58b10b23343b86d0aa26c279933be6dc528630e65cca98a713a16dd716d09539a2944e859674b0b9210e13c2283f05e05c0880713619c1dc0fb3e83ce38630b6724f69e9372784c995313a265310b085b8ce16c2984307e06c078015f4198a71221cc3884f0da15c2882903a03405827b960aa1d42684b0660b41582501201c793326256d0695756f406784eb9d536a65cad8370a132a30c4d84f07218117e2ac3089510a50866c1280b326baa273da71ce09810a61041880538a5b4428c9072054bd5a4ea9d136a1956055d67c724b78c50ee1442484506209c15b2842884330c155891922146a9f103d1922444085309a0b442962cf9530d50e60b40b80d186f79c70c616c1caae699bb30617c102348630861041b8270420740b8150be6940d89910e654b89893062dc4f8910f61cc388570a20cc419310fa13c428790c59892f2ae860a6283c559732fa294f99e3382264488792844e81dc0297a20c3d8370e61842081532a60cc097116e1f4388630be15c278795b41c8c08750e212c278330da18cb385b0820e455c4187f0f61dc318471360a41081d02e0542aca98630b61442584107e0e40880d016b49832e6b697135e2043e83c9532ae1b5313ba744529ea7b80fe214068710a60c43085d0be13c0f80704f574e09cb3926f4dd867082694cbb3e16c2591e27c3c8172e6854fb9c736e60c8b83914e2944e8911061f4a3)
(k 7 36 0xd6b184b84f09209c059690d619c2d85331263cbfade80c4f8f70fa18a5a43d83731e254419733122243085303483705a04c07b720cc1382303ab39d10923dc52841322634c08810b2655573623566a8b70ba0cc0c8171520f4019bf36e6c4cd98f2e630458889156204c08a50fa0ec0f9930620b4058050a6b7a033ae634cb051ad21845e8a507205c4c84d07a2444087b08a2a4f5))))))))))
(br 84
(k 0 0 0x0)
(br 139
(k 5 30 0x30c4e895106504dc999322624bc8b71622445d9dd34e65cc998f30a60cb596326e2244287d0c61742d86f)
(br 122
(br 100
(k 8 58 0x1320ec1a82f05207c0e81b02216912e0dc02aea2642b9673422b42082d28e754e49c137a69c499872b62dc4284f33eb880715a184188af0361cc28837046154148171360b40082b186834d3a053866e403b3342983f06a0b411902a39d538a5e46a8c51760bc068050ab2cc5bcbc9651aa2dc2782b2b6a99e132e5a43885d8971aa0bc3882d15e1dc1b80d28eba96b14624d6d14e698cb1624ecc88a530a58c9b9830fa05d83d0520740b80d00a5bcb2ace5ac9b8ab14e26c4983f0b78b5072c78bb5d46a9a6854ee9c735e60cbf9732762945889f1061f43d8655040bd5b4498bb0e60e43885109e2043c91e25c3f9e33ba744e396b02e2341fd6542a6bc8f8d52762c4c297314a20cf7)
(br 101
(k 6 30 0x21a7225c3497d05a24cba9712d6174b48b7a826d4cc9953120dc578ad14e22c4285109e1e43885734c4f93b)
(br 91
(k 8 61 0x2141682b04e58c4680c2ba8f71aa1642384105e01c02831504e99c537e694c596923e09c0d97ab7a274166c4d48b92ca234f09bb36a774f49d5366674c497d2f629c1b89712622c07a5046a82d01a0940c8b5316604568930225e88b01601c4283300aa39d726e28c2f4af09e28e4e49b8ad14e2644688509e0d41482703601c00abe1cc2b9a64ec4f82f44582d0c60f41983116a54c138730ae698ad14e28c3d89f10a14ccd16f2ec16f2d48111a15c1f80700222c6a8230ea1a4238cd396634b29391765fcbc9732762cc588a513e2744d8830f6618c5)
(br 88
(k 1 0 0x163)
(br 102
(k 8 50 0xae0840c8130220ec009860950420340395607f4695d5691021d42081134a5ec5784708a234068050ab594ea9c93726ccd395b2fa3543191a7b4e59c938e7142d9c32be0e45a87505a2bc4d80909a0f41881902a044a98d545a814b89dd3aa6bcd39a93166042286151cc88409534c4b180ca0440680900aa1957594dc9a73426449b89506a114168152a69c97a664628ad09e15c1b4d486909a11c2081728e1cc2883585104225c2580d07a0c40e80906a04c018570a6184629c134e61c5694258c07c4d8512a62340082d18a2ec0487502e2b42083f0720d41080d00a9c9d50b6a8e5942885307e0f4205432d656c3084d01a014791aa254c88a704b31a6ec1f96b1360048f95302e0443c9d53a271ce09bf3726441a88b2c625c628bb14e28c188d54c4c334cc187d)
(k 9 60 0x9f23e2e4128ab13a04c4588508a0d4198110a09632be56ca98ab0d20d41682904e2743389f07205cd293b13624c3084d0863c8bb30a4c45388d0aa6180a6b791f11a22c3a86908e1041d8192c60440190201a4990a60e41882930c5987f5bcf481f36602cf09dd3aa28c8744275ce79bb3966fcda9872f65dc5685b06e0640880d00e0145f4a39b5366644599572f64c4c28ad01a5798b076b39fb38e58c45811aada724c45aa3e5e95f08b1461c4368570a213c1382501228eb79fb3ba764eb9d539e734e59c738a704df9af356174d39a5326634c598730a5ec5683b032044069632ae4dc8f89b00a24d9f0144c2902194578750e256c269d535e11c0099d322634989690c203402ace1a47909c8690ce0f5532542725e956744d196b14e0fc02715a07c0b8ae4086b1465a4208a718a2ec3084707e0bc06801045a8215600c3fad202cc08933765acad8bb85d15624c4888105a09ca09653265ac5a89b0ee16c1c82517112a1b4c898d2d656ca0817aa6b783595323c4590e5ec2d230c208ad11606c0c81101a02d433665c4168af0520840b95b26e47c628b30c65d8071465e98500aba885013c5c8930f254c951561a41cd6937a6c4d497923e3142b85505a0a41182100e004c2aea166b6a1516f594e388d354264b288d10a1d43485509a11c20985052084272478ad12a28c458371261041385944586d23d412f60bca39b736a5a4258972866bc3081713916d2d218c1781b1322344085307258cb296705a28e4b8b6a722556f35e6d41b98512622c6f44211e25c0b815016cf87f09c96f30e2ec5982f50cbd9671566444ba3e5e9313dcd3))))))
(k 9 37 0xb19c127618e2f4448c10ee1240a8970d615e5dc0b96312e0cc1480700623e59cb193119a5a4b918e2f45b9761d43482f8830ce1746482f02e9d82d0265d818c5b8ab1061a41d8132edcb3fe68c3a86f0da14c2581918e24cc58cd29d5d37a5e45883044e8671221742b97e2c4528990fa1dc3a87312e16c2983751c2de538951325ac2a93b2622c44e88d12611c1d82302a22d4332e262a999b2ae1341560dc1382102202c018b700a2ea5f97a43c2b8c728203d2f59d32a2aec69e311a1e438855c2382d02a1a4bd574c28c91761d4278a715d0ca11d6514347cd315d0950f6a39df10a6545c8cd16a1dc488ce8a097514763c49ad27f4f99d131a61c5d8630665acbd32216ab1a1737265c63857161594538a509f18e0dc4c8b916a294468931162143d8750e21942883b0aea18a3a620750e21441985709e09c1189f12aa39750be624f9997082644c68a72ca6e4c396b2c61f431aae282655099e73b26f4489ad1762d4558710ca14cd298f34e62cc18b112e0bf0be5e88b03e27c3e87b02e11c3b8710b615c2a8530a210c3a837066a39b93666c4cb96314a2753723e2ba67ccd9992c61e43a83b3222d45587332e63c4895731651c988b114a1ec3685309a12c4ea7612e12c2083b6149b))))))))
(br 122
(br 182
(br 156
(br 171
(k 9 51 0xad86b03a06c2b80908a0fc1e82d0260a4118170062bc2480d1ba57c6582518a824ee9812ca47c088b515a26c3c8770961a41a84e80522cc33262e44885d1522f619abb85d08e0940c8130221a4c39c530258c2d4468cd18a194c08b908e0856516f02e6440ac5182302a03443879564dd8df9793ce0b4289d538a644c087901a2a41f8970860ac8f8c510e14c5a95e6182e965152af9a603990e50c6588304a04c0287914e618750de1742d8570820bc1181901a0bb9650aac69812c656c898c51221740c97a2d43c9892be2e4538710e615c208231027c43a80d3326999513a14427932214564408790e215c2082332a0e41680f4578a71322143c9a61fc2059d2f28b5079f52b6468190bd122064628211460b4428830fe0443c8710ae08c0a86d0820e46930258c6584f04c9a613c1c80f6242880d08d3442bc068ce849052044179910f215d1085d0320355900d1a42795f0469a22043f8770aa1142883f07a0dc0e80d1eec49e21e9426834009fd35658c098a70ee1a43380b0065e4af9a61045784f01a345039950a232c5c87945ab299e45a1dc2283f04607405821c6a4c328cdd1020340730226e9862043b86f0c61842d82f0ce578449666f42881466e97710a18c3085d0ae1442282301a2d48d18a044488731021d4d112e1ecaf8cb1722a42693e0af59c33d9f22668c4d87f2b2798a18a19460b4c483c83f02603454ace1cc0e85482901a6e8513b40a2c486185106e08c0f87b374644548631221cc2884d0523c8f318a204db)
(br 161
(k 7 35 0x2be36ccf99932a2b44e8730da5042b85113e15f2d4bd87534a654c48932e667c6d99b2822cc5189d30cea9c910a1ecd33de7b4e69c30720344f9c51361741995f13a344e59b333a654c197316625c4988710a20c3986f0c613436ab215936cde9bb0de6acd484f31261cc097928215ce18a90e62e4489ee1a6798ed)
(br 160
(k 8 34 0xb78730ce164c49832260b46180d13e3743d86d0ca1440d860c2b8412ecd988d1122043d8750da14c2683d06a06c04b3e1021d413a1b5c11760c45e9a53ea56c19ed68bd2b61ed9f42a7a4c188328c32c5b82a9a6314b98a71061c4329952456309601c4a3022768991e261cad89111e1cc0e85107a034698970ba3156338e714d189f2d47985735a2143d8510820a40e81758c63c10ab199eb399d43a854e29bf37a68ccda1b32a60cbb88323e3cc7887315e2acc289f10eea965)
(k 9 38 0xcc8410260346282880d045b3eb796514e2743984b1c523e82cc99c734660c4187b08a26c2982d042bd9ba25c2346289710e1cc098111021d43784d19b0222043986109a0656f344798316b39653dc618ab14e6cc409b662c8d33664c5b8311861cc328093321c4168f332e654688a713617c2783f06e0342d936144108d115e0dcda81d0126ccd19951961cc068f314e21c3c87100215427811186c69c7056724f797512628cd302f4d318660c26af65fc498f72ea1bd7716516e14c0285f05e47c4b86101a36c038790a22043a8730de44c2e84d0963dc79ae60810dab7abe69406a1b43184b03258dd53327142884584908a054679a26a4fc85ecb28770a20fcac86f33c3a8730ca2a4438bd9a636d148f31261e458dd51acf599730a1c457c4f85130a184c18cf116564798af0f61b4319d50960fc138ac99d16a1d42c83130e194c097912260cba8530462e44e87b1e63b45484306e65c1982b2debd97708d05607c6256f1261ecac87509a03c2345c8b513a2442984f0560657b67c63cfc9873de75cf485117279cc197b19a2f4448850f61e43986158d670234c30ae1441e81907e6e87f0d38990061bcaf8c31522444582b2f44b96f31224c2081f2c663c4285b0ae1441f8e78af33c3980d34c3d8cf8513667542582703605cdb0a33b4c1a3e01936ccb98314624c3a86f1a6864799d53665943d84b0361b40d57b18910a0e5633155b))))
(br 160
(br 177
(k 9 42 0xcf8910f610c8f0de0342884b08a0545a9ef2b66e4d2a1d3e6774ed87138e6ecd09953061e4398633861641c96916e40a114118152d201c658c31261ec3a8ed1921841f8390422e4d285c85d98916e29c3d8750de18c8b8590960e41082513a4c87323c3484e8b50f620c108b711a184458491121cc3484307224c048651742241f80f062084398071c4f497332a31e33c768831962245c86913a234bf9830f65bc398710860e41095a0bd16622c3791e29c398710c61241c81d02e054028b135403300e3f81107a0e4118170121b43483105a0940a80f0026d8930a622c328211da11e6a8cf315c10b489d0720c4068c57b500a2d44a87ccb9952b61cc488690ca1442082982464d751ba214136678db3ea7a4d099130624c469693be5cccb9872de5ad128750a21141f83d04607402812300b1e5bcd322e06c6ab16854354b49171da2ec5c8b10722344484908a084068b70e636628c3d8770e62dc2c8311920fc0f61cc811ee2c44284b01a32430c658b70ee2c4138315d4be83f1760dd0de034368630960fc1681b0021cd89165c911a1241b4d09953065f4658b71621fc3d87506a1cc4ead27a4d49916b4ad8c885d0420c40c8259322e4348290ca164fe82e41882304202cd98ed6b45a8650c216c2a8495d4bd1830a200c398b11b63245e86f0c612c2082f5c43088910a1943d8790a618c1283faea45c4991e3b512a1b3f67a4259e11aa855019f33866ecb495b086374658b70b60a40e8170690fe1441f96905256c658c30ae04c078c516e5c4be9893c2024cf3061cc37baab3965)
(k 8 45 0xf2e4ace10e12c438fe0242286911a2dccb98523e17d673f6714d58cb38e5f41f8c4ad2699771626956f3d275cea9bb0b784f0966983701a2ac08e4887a81cf49cb35269cbf9171ba2c44e8650a60e409b2660cb989f1061ec25c7897d16910a13c208335bc6e8a19912ea214288412fe59c898dd1466cc3f87b54c1e46a89f12622c3d87747cf733a3b45d8102c499511a16c229175bd0ea0b4127a4f39e13ae6ec769a5126224d999d3065dca391313e1ec3284b56c032b4985072035872ca774b896b))
(br 101
(k 0 0 0x0)
(br 177
(k 0 0 0x0)
(br 181
(k 0 0 0x0)
(br 194
(k 0 0 0x0)
(br 163
(br 171
(k 9 33 0x3540c81701a01c4f8334388610820f4a18b525c678d53765dc5c8b109916f19a29c3a8970d61441680d354af14315e1a42b82d374c30ba03385d22c62879334af8c9086834f09cb3125e43f8191621dc3880f0de14c548af1221ec3986926c3122744c8890f219c2583f0b6598750e61c42b84707a7b897324b4a173ee6fcdd96f19e1dc1c82d04e014018dd2a63b45c8a70f614c2182503e02c25c538910ee16c2882904e02c388f2784c484d84305a5e43395b2b244c3b87100a33c6eafa47cdb0cf0de5d4ad9432b23243886501e2bc308ad1321dc3985d1aa36cbb9e612e302024d995b23e3145a84b3d25e8a70e65c44284695286cfb9b515e1444084485b0a21341f82f03205c028408a91362244c89110a1c4328610a2134148095bc34a266543025e8810e21642881501a015751a233aac9d70d52b633c4886909a05c068b50971021342582f05209c6a8f23cc2886ab96344cb97d0db47dc90d50d21941d8a70f21cc3185d06a0c40a80d0b315e2143c85d02ef68812f654c6e91f19e71cac97544e2a4f10573221e43980d2e230d0483d2f67247b88b1e636c1a98115a1a2e28650bd1a22e8cd9692be44c798c514e25c428730a2054178795d4114d5334d3)
(br 118
(k 0 0 0x0)
(br 184
(k 0 0 0x0)
(br 238
(k 0 0 0x0)
(br 189
(k 7 36 0x59c1f83d724469790920e4109812ee3145c8b511220c2684534a15e0b78f2cf8251e42f8050b62b4488670860dccf356324bc8b11ee1cc26869354fe9830ae0bc3fe579a20f479a0532e604be91f06a0ad0c21559d0f10a20d46482f026024f7426644b3a2d44a1c41882d03259d6b4488610aa10c7916a194269592ea69ad215ead8a9)
(k 9 40 0xdb1261c44888d0920ac07809012b3a5d4bd42e624168ad09e15625c488830f618c1c82d0e617c604598b10f618c1c8030be0b4bd13a1222cc1a80912e23ca986309e12c20839066044db15a1a41e8b384b31260cc09732b244c2b81b1922744187b0c61cc088710ca13c2183d2860cc2f9e2654f71430260512ce314ac8f311a094bb8f7126245028770e2154298313120bc1680d34c789ff67cfb9730de13c258788d36ac1a621c4285b09e0740680767c598db42a1cc319ff2e612c5a8830f61bc2f83d25c4e8da078b3e13c2684b08e0b41582904a0740b81500e00cd316e2c44e8830e62cc679a20ad34c1ecf110a12c1e95e45c5386756713666cca883306604588811e22e45b8631662d4be9772e629c3984b0359aa30d09a0940a80cfe8b70e65fcdf9b9302224438630820f4068ab306b48a903748d33c7f0348ad01a3f99d42683ce79cb38a01cc78733023546886f09630c048a91360ac31250c56b3e73cbb9a31a2369c735629c30c4684f01a2a4428250122d40c8d51a20ac0586957c3241680f2ee2242582b04ea986302cc2e83b04e1842798108636c1681f026144088da2f4a180d675099a51e62dcbea1741e134ca8d139a3c4329895a419e3c8db0c20316b5131a21949134c132fe5e4f683f3d673c669a934e264308b932a1dc398631a250ca98ab39a71ce29a330626c41959356694c097d2ee5cc2784b0ab11219c2884d34650d049a532a1cc579731920cc078cd85306a0cc048b710e0b4398410265f40897f2ee18c5589110619c2f84f01a654bc9a52e6274a19893022c41e8d11b6cead215625c2784b0565ccb53dd6f))))))
(k 9 55 0xbecfade1aa1e44f8990c224c3b8410560346d98618cb2a031662bc0b97628d0f9e9396724da99b32a64c459531021d43786d0a613425809316564198289691e22243381d1a21642581b16a13c098990322e45482d0fe1342083b0d20ac0698737e374328575bc5688d0e608d056618d5334499590ad09e12c2183105e0ac1382500e00d6757ccd857b26724de99516622c16eb7a031661bc3084b06669c72c278470860bc168230260347f43a85d068dd1322342de34ace7ecd5a0b3d275cea9bb36a66cc595914624c1baa616ab29a61ec0792ad5940e75ce19c137a6acd399b31e634b9987306374c09171da2e45a8991622a44f8910c6bd8b29e608d0f210c108530920dc3b8750b20e45786302e034048b70aa27c4b85109a12c0e8151660f5591b626c5651f42a6f4379ab312604bc8b916a2443984f1750e625c3383339259ccf8f11722145aade6ecc39ee774b886fc334c08830a20b413a3e3022a4af0ee25c5c8548ae5c4af97b1626198f0c61751625dcb28b31321bcc32ce1dd6f3d664c2e8430fe07547c458cd376604b295f3c21fd0b98f1a219c798204e49c337a6ac0b8c50a23445a80d10a064c795f2a63745985d0b60bccd2f22e4548996fc1fc408730a2b79931221362de3c8d11462644883721c6241d8692de89d0fa1b42e844f39d71661cc158873265ec5c87f2ea5c4219652a601d6734c1661a4288051aa22c3f8730960ecb291e1bc17a2cc3b8710b61041f8170260340599f04622c178730ce144d347cb39b33125cc5889f13a20c3d86309e0e4579ee165324598c51621bc348670a20ec1482506972c4b89d09e22e09c3383b1a215c6281501e2c44e8830de1444b8690c608c2d84f07a0bc12b9a6cc1e44481701a7b81e49b05e21cb88b9864c48f312207a08c0e81b0220256936d57))))))))
(br 178
(br 156
(br 110
(k 9 41 0x2f655ca98870ca0fc098072865044a8391ee1bc268b51261ec3a8730db34c6b06d8f719629c4d883042014c599e24c3483d30a60cc09430f61d4398956245643a8730d2b984585308e1041e82102a03c06807635531b68b5059ef3ae1ecd29a3306174bd93b12620c8f8cb1760b40d83344385d33d5933a57c5789f2861d4b72ee095634048159131362643b82d032044039a531e5fc3695f1061a45da25422824f89ef19627c3a98728258cad8ac9410ea1a41081d79c2e851835016abb962b657cd69e53465dc3485d012fb84700ba5ab52358a103a2644686106a064ce86d0d26f44f83d9560d61743f2b232de10d300a1fc3d8770521d43485d08e0f41b86d194bd0518a711221c418690a213c1f8110021941a82303e07406b1a04a0650de5797f27633c5398910615c5db1a248ab9430526d44d87b06a1e4c29632b629c3a86905a308cb0328510220258d0f50ca113de2ae1e4a18ab13e0344186905e105bd28224c47c234af3461e43998502657cad9411261a41f83d05a0246d03d81b02a3444a91a6e46d8570320443486507a664c08cb3342be504369430ca335672d4c3)
(k 9 57 0xab85081f774ce8bd91a7444a8b94568a507a093f27147b9812ea58c3c8750d27342880d0022a647c898bb15e11ca18f712e0c415b5a29ccd3fa694bc8c51261bc308350ab91a688991221dc388689992be1dc229b914e0f4509af06a1e4d689332663c5985b042604ba8f71221fc3186908e094098116350398528232c2ae2a8c515608c0e97b2ea59c4c88908a0d4f88114108771962ec1395b01a1bc0091338a2add9039224c296a0cd06a04c0196a26c14a011121d4dea112267f45c8697d425c308756e450da506a422bc226c3499a0f740e7f4af9ed37a6aca98a11261bc15a866344b89104261cb191319e2e43486306ed6a291cd564bc8c523416a0340091e05c088b90cd2b2315e100980155c970c2244108310812110220d4b511a314349592f2614ce9f10f499ad8b9632c3d0628bb1261a41d82f0c228c564ab9f5442e5899734650b18696c4c2a825e82265d4448230121a58d1856c4628750c696aab97b2f4668730e22698901e8458cf04202567234d298930a604ba94114e1c4309e60bd2f6144688bb16e1bc2784d072564128190f2f082296a68cba91f1262443a8650620b4108091991321fc378350a21342283905a0741282303205c048b51262243987972cc49852821c45d34cc197f2e61ec0a32f2564448372f4cc87909e08ca102e33aa0a29316614ba8a50820e4688032822c09420741d83903e0640b80d0125eb1a694c487136c55c7d))
(br 157
(k 6 24 0x5b8c519220c3583906e02c3cac619c2991336caf9bd31650c5657b3a266cb38f316a21c50c4b86702a57c508991021fc3c87708a3dc3141a82d01600c519b67f437aae2be504dd)
(br 160
(k 7 43 0xbd0d997a5b9b6d8a0f41a7bc229a93d2324258730e215c0b81533226c138930da1e43a8670a617a6cc2e85702a69a092d61260d4028b7b6245c418c30f6a189f0a213c1c87bb3a6546e82de5ea8625c3e87b0f21942a96a294e28f30d8ac6ad985)
(br 137
(k 0 0 0x0)
(br 173
(k 0 0 0x0)
(br 190
(k 0 0 0x0)
(br 177
(k 4 8 0x1ad0e215c298a32e211418989)
(br 172
(k 6 23 0x23e7b9b630c5288d0d215c2083f036054604288990f61dc388690861051f3c2344bc86f2ce1741a86992e2eedfaae5ac5597b)
(k 9 45 0xd52de7dcf89e935a654c79792e645c6485318a2043d8790ea1446688f95322e3444586f12e21c3d8770e615c208c31e618664cc78793025ac3b9752a647c4085b0fa1a43185d0ae1541d8350660840d8db0cd32601cc78552e23ccc08d106204c648c517225c408750e217c2e8570a610c1d81901ed4ace5d4d342200696ece9710165ac3b8710ce1542884506e1a90f21542984f0e24697708a10c1d8250460640981101e02d8d3ee104ba8871b654cf73de7b45d4368550025af34c6882d022d49b93126045c8790ea1c5b102e88114201c3c857032154669a65a84b821012624079730565ac8f81518a2ec168c30fa1e4c687700a1b4308570820346d83d5a50786508f8b50ee19c328630960f40f80937e21c3ead25dcb89531862843f9753966bcd498f1b62042b8990c32ead898914a1c46e86119d2a630c50891635cd03f8710de1b42e8570a61342584506601cdb1ab362354b48790ae69a62b79dd36618a25c2d43f86d0521f43d83b05a0ac0586055306a25c318830d21040583b03a5a46aaea7d468899376014bd02b9a64682b89f08205c0798666cc997b22e2e4038b11221f43d98f0d21741084307e07c1787f6bc6d8f743681cfc9f73ae5e4518630be25c2983b59c1fc328610820b41582903a05c0480513e22c2f85108a2bc3243a8650be14c2883b002b39173a683cc095318a05dc49675e92e22c43e86300236c288293021a4688b909a1e43a8652d254c62b762d44b89881d356674c69770e60542f829046664bd8b915e25c0686309e1141d8050f6004b49170fa3145889f1161e4288411aaba86d8972ce45c3d84f0760e41b89f112374ed8d101a17c118b916a234458790ea1cc28841174cd1671721e43a8713cd5750c16a04433a1e43a82301201ccd0de314218530d20ec1a82f04a2a611a668b90ea1c41d8351b65a56f42e699f52f22642ba8661cc29832fe5ec6596714e24d5f)))))))))
(br 190
(br 160
(k 8 44 0x1db63da959d6f3225acbb97326e44c308a333a4ec768a51261ec25813c7f0065d8b519e89d0fa093ce5dcb996f2d64dc4983906203cc51e21a42e87911a3dc3a8dd1622b4448810c2034418670be1241381464d87305a02c029021861442083105a02c592d217406828c972de18a5d9b6c499105689932a2e4c99370be4c44d83f3221fc1c8790c215c2d2c79b6854f49992d62dc538730e216c2891e17622c3c8810de14c2884d06a04c7899e0f22b44587318629c3a8690c6184288470820fc0e8075bc62c3c87506206c388570a213c1c8171ee32c5d8b714e1dc3985f694d358c4f83987056732e2641e9c938a6a46e9a732229c4d95b34cc58ed14a1ed47)
(k 9 51 0x146ab9e26b4419852d647c4980b17668c539932f21e4d29832ee3dc4486101a2dc568ab0db0ce26c36cf7284568870de0ec158171e21d4389f53b26546d8091260fc4b99741e7bc5c8770e6194ba98909a734ab8ab13664cd19c738a6acb88a734a56cd351cc6856c3886f0c60445684b03a698b384d0960ec1c82704a00d3b2c645c5babe18a2842f405989674dc98714e134218d14067fc588ddab689cc297f0521bcc196327645c5d89f13a20c3e87b07a9b98b05684306a0c41482501a788b70ce1944d97f2f256c398612be4dc79865d5736cd389331631a084688f10e222c3f87305e5ec8f8f31b62cc3c9793361bc2f96f2ce62cad8a32ea24c0f29b95b0ad97ace9e11e6b49a66146581c4af88910618c309790be16c2782f01aab8f315a3745d8ab0f2204338abaf669cc29832e656c49a761ba15734c398791022944e8830fa1bc2b85109a08c108b10860a427a6e864669712ea60cbc91716636c6883158d593522a40bb86509a12c04b2e2ccb78770d614c1880f5a516a174167fcd49a13ea7a4e59c1372694ca8af14e1e4088a90e2624568991021bc7b8c488135e6a4278a93025e4af8f31321dc3986705602d6734cee98b3062c44e87b0ea988ed))
(br 118
(k 6 39 0xc5a8259c0288503a65d413149b85912a3542f8352f220c4091f19a2243c8610922a5632f66f4d198710e57ca998d28666cc296b1e655ca3917)
(br 109
(k 9 47 0x28c8f9171e61ec338450760d5431722243481d0c98f71e62e43d8abb3ea19b9356644c7ad25fcad91319e2a4538730ae2a601c7b8830f61421e55731660c1e8a90bea39a70afa8e50d6f2c632c5bc0695f4269c9ab0ba154ea9bb30612c0b9732e20945b8b30c60c4bfad245c088c91062042f85314723e60c2ae1842583d5a55f3ee1bcc788150cee9813a27245284d2c644c5381917340eac6699eb3a26f4d19873061945888333650c5c91f1562940b853504d38735412be56cab91f2260e4b39435bc1595a5432de11cb195b22633c538830b60dcafaa66a4c28cb15233630c70d412a612c372509911561658d14e28d390a38c31662a45186f34c684bc81523e31453967102044648630a6094d997119e294548670ee06c059d155cc59832c614e5d9a730a32d312f4c48710cd1521c42a85305a09c128030af97651c9891718a2cc428790de18c2b80d0960f4518e6866ad215c2880d55c0198b1565bd430a90e61c401aa658c6585cc5889b0da19c3284b08a10c1682b04e06c0583558ca3a8256c7d)
(br 121
(k 7 40 0xad0c656c5589f10a19c328590a61441e83906e0c4178170c224caf694318a71460ac378570a60d40a98909655d0ea153fe6a4c095b16e0a40398b1021cc1182102e5bcef9a65e45298534e2d2a08cb1524e42b4054d514a24c438670626787d)
(br 62
(k 7 39 0x17b0ac99e6a95f3de6dcd59832e6104b382b0525045a82f026504d29791564e41f9e213928c913f268ccc95331257c898551922d43c86d07a2b4498710ae1440498a86cc397712e2543d87328619e2bc478412a61548f9170de02c428713321cc288cd18a13c2683d05a0ac0d8d29922cc348b114a27c3b96e0f133ca995732c54835)
(br 105
(br 94
(k 8 42 0xa180be98863096cd9771aaab99331659cdc9ad34e614b59a52c656c898930d50225dd372a663c5c850aee0640b8151927646786f0820cc17809122634b58b5154c59fd3e27b4989c52f22e4448af1560bb0e5ad2c60aa9b9bd30a56c2442a9aa0aa564c296b16a1bc2f85b06657c558a331658cad8371124dd5304d9e20f123c8f8cf1921b40e85e56c069f93621340c8971aa2e45786f07607e4898a1aa5e4c298f0fe18da55a465880c1496f12a17cb493173512a093e621c1a99d08647ca199b15e05c2dc2a9b734e5dca18b902e2bcb784d23e354658892261841eace2d4de9a330e5ac558b181916a28c478890be16c1b83554ce89855045dc1f82f2867e4de9af3265e44b98f3163dc5b8b31161e72d47cc4983f02ee582fb1a7c4bb8470953666ace79c930a604ad8cf19626c5c8810325681e9864dc628a354c8985796f2be5ed5917750539)
(k 9 39 0x272054008408ba034c38b70da18c2b85d08a0fc1982300e57c8122651c7b8b31225a42d84715e564988cb18a25c068010c52622bcb4992d685c4810389023c4068011931662dccd8b916a649d5196315ad38a7b4c8b9a7945d8690aa1690c217c0a85508a10c1e8350ac95b23e15c2184107603455b66a996b17613ccf15e0a454c2a83d5dc548971950d225c5382f01a2842a84103a6d4628a94427fcaf9812ce1b4028453521344487906a3426a4898a1082004b49bd302134628356b4d89862c60bcb785514618d3119666850cb30761542e82310205f0a210c1e835334694367b4d497913625c3986f0ce13102a2dcb49ad2de0d4cd0aa0cd0e40e80d002368c530ca09a51962459d0b88f11960d41080915218c1e82902203ccd6342d261cd99b135e634a99a934e5dccd8f109a0540385931e62c8996723e744b185d082775ad0c60f404780b15ea18a70c615c108012f2b48cea6e6bcc69fd396724d38413e262c8f9633b26f4989dd6b4f296b0c21541e81a44884b19e19c218b91561545d85f07a15c208290029bb0a01cad196504d5))
(k 8 40 0x27c1782303a034028aba6e18420ab25a4b393122e51c499412a62b2af9811ee6243387106353715eac812a1cc338310c20a4388651ee0cd475ed109b934665cc683d30a5acaf86331658d693ba6a48f89711212c2383b0060bc0380d2f4fc9f137658cad84f3125dc028c914a2143c8730c61842884105a08c0587155cc39533320bd8af2f25cca98b30de14c258715a4b798923e0745c8a530cc784350c03d9225b8cf0962cc5386509a064368ad05a20cbd1863245282110a1e4398710ce15c4485109e1141c805504d50cf2a655c4b8810a2658a9)))))))))
(br 88
(k 0 0 0x0)
(br 118
(br 174
(br 157
(k 9 48 0x6344986f2ce584358630b6504ad9831fe2cc5086715a0bf67c1b633c6589b1166ac4392216d5f32680cdb9832c22cc6e816c95234ff32a5f4989130ba2f45082b13a26c0088b10633d149f735264cc09852f25dc608ad0ee0b43883d03e2a46e89912212a3343184106208c539aabd97666ca382ce6195f0e618c2e85322c439772b62043d85f052ab9bb1e61b60c31fe1341c8bd0ea29c3685d05a5e430851172274438670c69c9613ee604a089712232c988db1423044c88358ccd8f30ee37e5e4bb9711362644486112a584608b914e2743b8750e619c3185309e2442183305aab80f6b198ae09f53da664a385f28c2ee33e9c95b14226c59cb08a12b616c6d8cd19629c48875086ab9f531a60455889106184d28770be519c262c21c379391ba3342e8a11021d457c3785f03a2cc3143084f03a6d9572822244087b15a19c6fc548911121bc3385f0a610c1e81d03605c0980f0060d21ec3983b17e1c43383d05a09c0e81b03202c0094e708349aa618990fe2ae36c5988933c06a668bf054c021842884f0962ec1681d0160046a8b314e2244586f33cc18635ed0f)
(br 160
(k 9 44 0x43cbe9c537e6f4d79a331a2ac3089d1061dc1696f2d64dc7989b0e619c2c84908a0fc1181d03601411e518c303a06c028a70fe54cd798d26e1142c8ab0e63fc678a904626c339c10926388907a0e444c3b8a909e24c358211fc6d88d1aa30c4e88308617c4798d0725c45387303a044bb09618c2feb19312a62ac4e8890ee5199b2d63cc4f83f8bf116224378590920ec0e8d50e67f4b58cf1020e4c72ce26c338c389d11a22c448871021ec3784d0720759d06daea87ada7640db56c3298a5d4559710ea0bcb58f113e2743384911232cfe9d338a6b479826ade6349b8214148236744486b0c61541e8a93842f4b189b0c64dc988f30023c4448b91521e43a89f12e22c408710d61942d8551aa0f46792629c468730ae0e5a50c731a3fc799d500a24c5f8810be59c558a713e26c338630ae0bd893f218a6b4d59a3342664be80531a5c49c85917222c448732ea54c1381b17e1b4108b314e2043d84905118e2e4558910ee1641e8370460740290882703a6d8c48ad13e24c3b86b0ae11c168050023243089b0b21440eb0a6f4418810f619c2f8b6aea2744b889092354d798d14e1d50f3a225428c0bcdb0927f4d69ab26232c598a70fed297703a8790da19c2d80b31c6a8a1092234438850ca13431ade8f947)
(k 9 68 0x66814d5f0d519a5f43daea6dcd58f30167a44282f1c286c5486536a584598730c6352bd9bb3c264cb69171960c54c48b8872f63546e8730068997723eab9c134e62cc09851b626233c4c86507a5846d8a910a2343586358cd29832ce3fc24458c0b99b3125847f85d19e304168a91121cc458670be07ca98510c305a01400a3e02887947d5b1d4f79dd2be45c3f83331cbe9af16629ce49b5326634468850c612e0ec168270425f4bc9530e62cc3b86f0c61841e96117d36cf38910cf0ba03400ace6d4c6aae6b4c5a720921821b43583b06a02c3198a61c5c88f1b6234418810ce1842f8950e65cd5b442844f79e70ba0bc168271ab384b08cd13a214288c4ada84c8b8b3112b19d93362ac0920bc0f80531c618850ca18d7b36a6b4c998d14e1fc989c92fa44c798334be9792e6584a98bd17218c438790ee1bc308550a69c86253936c489672ea44d57316604b88ff142324c294602483b05a0840599e15c288651aa1426697b0ba0bc2143782933614c8986d15274cbe979182264008568ba99e2ea05c6697e312be8b32c229c4c8773145c94615b016d59a32f63244c83d046354f33d617a5f4508991222143587f0de18c2e85b0a60fc1e82f25cc98448a90f608c108750e21943083f05a07418ac4afa3543384107a0e4314308430660b4dd36d5751c334438910ba2342884f05e07c678b911e22c2b81d1965d8402ea863036014472fe5bcb085912a3845681d1361241e8b932a09b7542483d072376caaae2443c4148230022a4c489711a22c31b4a2243157536a6b4d398d31654d0f)))
(br 157
(k 0 0 0x0)
(br 194
(k 7 54 0x1eaa6878bb09e32c4999f31a60cb996b2263fc7987909211358caf9bb3666b46483910a69cbf9a33360fcc698b2ee5ccb58ab13e1dc3c8c580b15629c338b913a23c388610be15c2783505e0a40e81901a0156142a7ecfa9b935265c6e98d15a1cc268090f213a2043486103e1244287f0f219431a3e5cc988f10ea59d6f078a3e5cc5c8bd2c2124708dd14e24c458730d618c59aa66ec519712d644d415b49b99d32a604bd979)
(br 186
(br 156
(k 7 21 0x2ee43c608850fe1f4348631b661cc494147cbe95326e1a50c212444a823344587d2fe54c2a6604b397b18222c5a98e27c3084b18aa19792f456834aa088907a43caf9171fe3346085d0722bea997a2b68f80533c798624318510921041e80558ca9a0b3de694ce99522e3fc7989b83b05e0155b24c56cd695334a63cbf97d18609c26c1e4518bb3147f95f58ccb)
(k 9 62 0xc4a1e3c4bf8630be5dc419732d624c279130ea32c648b517a2142887904288f0e612c2283902e004db19612a0357363c488550e20b4dd9ab1aa2b4d981500226ccf90f0ea30c3f84b2ee54c638830ce0e45cd6730623c399716243c9a52d609c284658730aa12c1e83905e0b41482103e0359158c00ab1a1f41260cb389f0da1a41a9731aab08628350e619c3085f02a2a59733a51d4144a6a4ca9811125ecbc8492be56c8b8f319a304ab80bd334c73ce13c0b80b2e62442e9c331a1642382f32a64cb398f2f251c398c10e20ac128d50ae214378690c612c0c85198f31a5e48b8a51221f4398710de1a43184307e0e4128091aa15c27aae50479ac2754dd9b90f267ccb98b3125ac788ad14224d4302ecbd0eaa0834231c2f82558cfaa0939a074cd86137a6ecd19770ee05c5a8ab1470d6a99c513e5e96784516a1d0926a4ce9890e615c2884f072034cc9953025fcbd9792be56c8b8f31aa334608790e201409f1e21842383f04a0643d952ea97b2de0b4178710a21790ee16c1781902212c0b96a17cc797b2de1fc11813153214ef9bb0c26748987b0e618c2b84707e0c414b327e45687d027c8533c1682904606c009920146a9771993cc3144087d0e214c1e82d04e0940580536c5caae3fc03b81b214bd09e0540280d4c50ce679c53123fc1c8b933a51c4481a9921242445d83d03629c4985b04217c5c89f11e20c3384904a07c0896a075410ea2b431ceb9d537a30c268a33766ccb999d32e2ac4f82732d0c9a9332654c097b2f25dcaf9171e6354668c16b4c38ab9b322e3cc388c10d612c2380504082f04e3cc0985d1922143181955c6d8c51762ac4187d0a210c0288f81d032225ad334c68d53165ac7f8ad1260b5435b430e1cc49aae5048b8ff15651d37))
(br 156
(k 9 46 0x11e2b68f9f939264c8b8c114e6243b8b30dd0f215c148190ca55c0aa4c8e10ea244558c11721e4208de8f30aa0cc5e8bb13e244608c481117a2ac5380d08a1e4dd2a5d5314bf8810a20f43745aa1103a814fc9f53e6734b99c938a6a4ce9872fe0e4c69611e232c3e8710ca18c2884b0920bc1682904e064028c78db1860fc169f5346674bd97318e47c4c8890e61c5996d4d681ac6199a59c268491723146da86144cc8831822645c89d12e21c378650c617cbf1b616cb08c340a7bce49b51126b48b8a72be65c0887d1e664cc697f2fa3c4658b30fe074b1b4a62c2b44888d01a25c3c87308a09c1022a56317a66cbb88f0e647c5589f1221dc0396a43cd18f32de17eb09cd2860f46d9bd31a1f54132218469c6589f1221ac3385b0820ccf18730de18c1d9cf352724e29bb36a65cc98613225f48b8b314e1fc333088b915a0a4488770ea1a4308410be89b1220b41081d664448770ea1bc348630c210c20902645572fe634b099d35a62d95)
(k 9 55 0xb26042483f172234448790e21445685a8590820fd711021a5811521644480f0fe234ce97d2ee45c098571922e41480d12e17c2884d07e0bc798810f611c1e823030cb53843585d03215c118690c616c2683f44c7885499a5844881e87703602c029b6a399113a184146b888105ab12a399d3425acb0b2a19a63aae6b4d29873063fc418bb0bd1121dc2d853052074089672a651c9888d1221f4be8f31e2274328810ea1a4318ad0c21342483d50413a2043e8790ee1c4338570a611c16946bd98b0408252d41265a809e5a85e99636dc90f22243486309211c2083f00e755049dd172da9cd0720a41289150512a113425bcad89d0fa654d29173225ecaf8cd0c2b188546d84d87b0960942483505e04c058c50c22341680f01a00c008991e2a3b32714dc9a531a62cc39832f65dcb08ab126504348410222ec5c8ad0f21d4d503844887105a2143b8730c610cc506e9466daae204d29c131a604448830ce17c0e9410851265a8d517662cb5a8611f1aa1a43083d5bd0f))))))
(br 110
(br 178
(k 9 44 0x5ed5917d0b64ec648a72bce99c532263cb598716a2944387f196504d195f22e15c1f859d590ba5ccb89171a23244083517e19c25845086024558a70462943786d0c2584af89b09a272ad9ab18a644b598e2825c4b595f14ab7829c1d8350660940781b02661804c1d8bd13614cb593916a2ac4086f0d215c1a9860ad6f28224cc99b331e57c9d88710a18d43031c5e9ef0ce5c4d89a319a05440957067176094069b63256f33612cbb9b32ce1730466acb88cd00e31c5a8a10ea2643284310e1b42c85307e04c08ade28caf0fe1364f93b50cb18b889511618c0980b07e8798f30e614bf9130e8a86324b1a21402184049e73ba75cea9bb36a1dcd99a319e2fcce99b30a59c9d91305228c4f87f09624d4115601e58b2ce844f49d73aa71466993306614329811565f42983d046bd8750e60fc0c8134ec34ad4a2930689d0fa1741e7d4ef9db30e5042b8d119a2843484902abb9673029d9e53965f46d98937e0ccb72b2044ab9992fe5bca98d318e1fd5d02f4508630820645d90f12a20c3e84d02ae58d6504b085715654c9d87918e2944583504618e36c6689f0e6a19a332e17a15302adc8a10a300ea19b119a2fc458990b212400ae658410adc84d07204c01801049634d282d19a2fc0dc0e7744685e9365b87b08e17a156295b941a63cbe8af1165042483500254c3442984b0921141a815012254039435cc4dbc21441572a64290f0a20f46b19a0c45084d28265d059d1276634be89305a04c0380300231cd29cd13e0ec0499e0c70e61a41885105a04c0487d06a044b0ada81cdb9b135e2ac9d8930020da04c08809006cb87b34a50db50084a10ee18cdb2c622c3e8670a247c305572262fc578ab126234349a505ac48c495919a1b4328512ae54d5d4e4f7)
(br 123
(br 106
(k 8 39 0xb6ce82d6ceada22c2b88506a024388650a20f40e81b400ada8f8453a26dccc81126e0b46984e82d2fe2bc2a8a706626c2782503a70a82344608ad0d20af0720cc3cb3aa3801e88511a1ec3b84107209c9b2bcd2a153d6654bb8830ce59d05a0334e68cc189d1a23242f8570aa0cc008c1675475ec09b3de214b68a705a2541d8d687d099eb3565cc4187b0c21641f83505e04c058012ee44cb38d16748f8c90e636d572a643c26c2b96e4dc7884513219c258b686d09a113e27bcf59e73be6f4db9a72b20cca38c917a224428750c20fc1681d2ae17a8799b0ca21e0740c81702a0340f233c2b83506608c0e8150265db52264328113125645e83b18212a11c2281302202d1f0a662c3a88b28e2ac5384d8af2e63243c86d08a084ad5ec17e33c218d114e1d41782d0561dcaf3853b)
(k 9 53 0xf661c1085b0a613c0e89b3126acb795919a34c6889f13221c4081b2ae824ec9a12e229cb18770660b41197b31a54cc596b1760a433c0c80b0a387b2d644c0480318e29c3384105aceaf62a44e9611a20fc5d98910e0a53723e43c2e202c028d105222c3783d0760d40c8a93422542590a634c18a721e5dcb584123e2742982302600cc38b70ce624b089310e1cd3b0c726e2644684327634c8789f10e20c3b83f0660b4048ab23e0a4c48ea15a26c3989f15262d6d3825f47880113913e20c3b80ea6499322643c2784b06606c4d88b0ee1bc338570a61242181701a0960cc4d8770da19c3185309a10c0b80f2f467af67bcbe9733829d8f110f19ea996f2da13a1141d83906608c1080106987703e709c137a60c788cf13e22c268230425b4198010eacf81b3a25f4b086f0c63125b4a99371e2704de97d19e26dd531a5ac14a82c2a011821f417101236cbd2c21e4388570a213c1f92a58c1081d32a29cc698930e5f4b587321e2a40081bc6d8cd0222a45383711621c2984b08e0fc1e83503604c018450571b61bc1e8af14e22c438730ce12c1b8110168793703a66c5f92a564679953c2704be9631e29da0f0d68c133e134ac89d11219c27843052004ca9890ae0cd3b41e73ce097f2fa1ccb796d1e23443f8d347ccc8c76945acc39a713a1b43184d0720a4b082f03a58c7885306a04c018d32ae3045387523e0050c9ff3ea7bce996f39a72c4983f26e4e4e09991b654ca08870e62b2344458cf19a304568871121a41a94711a0243c86d05a0056d2fa1f465))
(br 127
(k 8 50 0xd285e8c10264a8ab09a5184307a0ac0e81b03202c29a7674cc986938a5fcb68f113e1d41195b38e704cc9712d626c2d9872fa21c3f8cb1675048b83f17d17a26c3cade004d187d0ae1410aa5cc952e25ac688cf19a1341582331c0732bcad8870ee154298cb13e1d42b83f04606c4da7631cc517b31222c448670c216c2996115e85cf49cb38e664c69c5326604ad87d1522ac3484503a26c2383d27203cce9bf1a26bcd19872d645c4f8870ee15c1f8230369b95f)
(br 112
(br 106
(k 7 38 0x678670960fc0e97305e08c30d5939a2f45389326e7dcd28850b67b4c982913618c699a7346504c19632a61f42b8010712a645c168d31a220c1d8790d215c2a84905208c10807002639ab21e32c26e1c46d0228ad01e59c418ab14e1ec0b8070675ecc296b1a21cc3141781301600c23a76504af34e26cc321e68cc19630ae32c638cf16e5f84dcc719e3442a8ad0f61ad13)
(br 202
(k 7 28 0x24b826a4d388931661cad8690c2004a98632c62a4b080a12551355d892fa5ec2c21bc088690ce18410b9e429771a215730c6d9d134e64c5b86b0c634cbb9d30c262c9b8d1156204bd8d32bcd79a734614c898db1020d42b85507e0cc1d96105205c584568670c217cc98432f60a557002cea8e694c698319615e0955cc6588b04601c0091317e2245489b0926397f0c608430c1d83304e01c008d30922e6b194662cc697d28ea090f)
(k 9 42 0x5bc284330760dc188bf4e4b596122e22c898a90e20a40f819002ad86731a1ccac9d53a259cda96d2c633c538572a6074177274b18bf0462141f96d15218c268012de184a09d532666cbe85f4e4c689caa65ac67ae6604af8810ac9530f22a41b93910e1cc3185b0aa14c2884708629c1282303a004d318e06cbd96b0ae624b79612b633d370be86d0b6144258450860dc1181b00287813a11c0d80d0c213c018d629c098930ce14c2183f0166195e33ca0a760765f433c3185506a08ca38bd5ed059ed39a69ccc9832820ccb19a308b08d4e50f05841b8230369da1e85cb687b09e504a391715611418622d7b09e11c1f80f2bc4dcdd9a303a45ca396d2be29c118cd55dd51b504a80d00e51b12734b5999282f284582901a0046d95f2744dc3e85706e0cc4e86787507209c06855504879992b21c4c72de56c16131d411592f65849b8ab02e2bc8b8cf0ae2744d84501a5042f4be81d11615c2984f08205c0a89d31cda9994e42f4d18852be5041f8234ed850af1961cc9da0b3d2744e69a30d60345599d17a584d698b30a60c5b86303895e44c669e53c268cc99832da26c5e8850fabd9a70662c20050f2be0f66384a80d00230a24c1d8bf02e0245e8b706a0ccc315631cc485e8550a61040085721e64c6788b13a2143e83328d3905bcdb31c5f8850ea1ac31831505c5314688891730920b40d80102142a81b19e29c4595f16e04cc532619d733ea7c4f29df3ae70cde9bb2fe6244d8830c213c2382a90f3be6d4d795f32662c8b8b714e19c2fb3a754d697d2c29c86244087d0ae0cc148b705a08c00b3a585470cf05e6598d15209b08657cad9590de02c3085b09e0fc40a1e33c459471561141e81b05e81b0164a87b11620c3185b09e579a315219c11a760bd31261c109611361cc3385f0ae1442782d0520240089d2fa9c8658af1160fc1185b4ecc6861422744cc9931065bc548cf615a5)))
(k 9 44 0x54c068d292a204208ad02a30c5186d0ca134a083904601c0097a47cfe98114e1e4388570a213c1081d2a669995332624b69572763343982906903b0d60c44d83caae72c0c89d1260fc0286d34e58ca994106601795e0ac0c80b0024589f28c5b4c395f0663341a81717629c3985103a054b3a1e618518710ae1442781d0326989515f0aa1041c8232da0640a80d01663971182628d111217f674878830e60045585585508a0fc1e8350660c41181d032054098110029d95300bc9f1ac1865789f182628291a6664b18891061f43986306a8982ae9d83f026044c32be2ecb191f22e43c4a87d0de18c2d83505207c69ace60c658b989d0ca0d4b795328e22c9d87b0aa58c53801504d51520fa26c3b86d0c6144258430760e41982f0460640a89d95726e614be9170fe0f4148011421569c9e53c6704d4989282134228d6754d195b18e01c11a628f20699164689f1361442582903204c089466acc09712a633454889102184cf)))))
(br 123
(br 157
(k 9 30 0xab36e564d398730a5cc988c90422e44287509f09517e334418690a20bc0faee1e42489743cc18970f61d4299636242e44a875062054b5b3e84d05a093d279cda95919a2f43c8213124a99930a5e4199652b236c669ad17a29c4b8550f611c3c8215a50da113de75c9888910a4d86504483304a0549b01a02c9b83f06a0540680b1e4879652eeb491f0ad0d20d41981d1c4ed84135269cc48d11927f4ab8991590d215c1d8013c41642b8470820f41c8370520940d81501a00c1989508904201d9d37a2d21040683e9e21e4cd98b2ee55ca39311e63244f8750962e4324af2b41d8cd13a2148d09f0a62e4538890d61541993704e03c0383c83d2ae2b43d85303200c578cf26c3a82302617e5b90f17c0f2255692ae15c4293123e074088bd15a2642088a3042e629c5b34e60c2583b17e4c43690f0ea11409ac6bd82b50f04600429c5e85f0ba0bc1682303a004bf1e61f45a4d10aa0cc2bc124bf1a21f43385d0ae1541982313a4587708633ce1)
(k 9 50 0xb6815e2f43b86309611c2281f02203c058335bcc99e73ba6fc4982d0a700e699a933a8f9bb097066045a33fa75ccd9692263cc708cf1161360f68fa1f41e7e4dd9752d259c3a86506a0341882d0165bc078e11a922643c0e8c9092264448850ea19c3285d0760d41680d0164a9b734634c678698bf2ce7e4b78f10ea1940697a04c5cad62d61942a84708a0cc1582554cb18b79630ca08c298216ac674088e15cc2e42781d10a03400acaa098b2f234467c17ea081d00232444c648351a60a616c1baeeb4975675079fd32a54c398710ae14419a8e15e0d41880134a2143986f0ba05cbc8570820cc02ab209f10a04c058951e61dc5c85b0aa0dc7882102e03d0e21bc328510760940a93667953062a39bb0ea36ce497523e324638a70c62622f4d331a61cb996b2ce59487aae1691a655c4c85313a1ec168211e60d4bb8b710a19c2081d6741882db4a85d089f33ba724df9a701662c5c8750ca0342f41587d0f61d42984908208dab41e5d4ac8f11a2324608710ae14419af67ccbd99362510a1f43684d048213ce7243a96119a2244286107e02c3c9b509b51ca0a114167bce99bb36e6146483505e0b40980d1a625c5d8652b23442fc2c84106e0c4118af0f61d4359c22f613c2383115e2ec4b8890ca14dab34e58ca985ac1a82d04204c058ad28e29cbc975675079dd3aa5fc3d9632a6214ab8d113e2743e8b498730a5e44e9632c23446087518e2ec538635ecbd0639793842f85505a0ac0f8331e6654c69752c63c4648c11762e44c8971161d43284f5cd37))
(br 121
(k 8 42 0x32634cba96d0322744b8851562fc4186716629c4d87b1930ea1641280d0161cc17c4a84c8b793664ce5813674f38791830a62442498b082034b395b384af28236c1d86d801c3795ece9a62ae15c2a8530de499bb167704ed8cd2bd0ba1108283d059f33be774df9a3092564328f11a22e43a8710ba15c2a83b06a0cc0b80d0160057b51cd389f0db0de194318bf0922cccb02798e05c5987738287d028333d6764d18f11b60ec678b912e1ac328555cc0c744ce0b126ecd69a734a62cc297728e5048b8c915623c29a6e2d69896500670220356733ca38633ba614ac8b90ea1c4328c93923057b16112623c428531924d9a54427bc634538533967095e4dc6883512e2b629cc29772e64dc688c906e23c3585d0ae1542983b06a0cc00b0e6ecd39411b608d3b)
(br 92
(k 0 0 0x0)
(br 109
(k 0 0 0x0)
(br 178
(k 0 0 0x0)
(br 157
(k 8 50 0x30da908a0a40c8130221c43285f0960e41680f01608d7b010986708f2725069fd3ba764d399932a18c2e8cb2c656c988c117a2dc1d89710a0740080af22ccf384ad87523e61c4b8950e60e12bc3850f34e4c44f8c117625c3295f16e83c8f9866546499a7b4c29413063441565cc148910e61b4d38630b20ec168035ec2bce130a60c5b88931611a38459a1e7255931216726e3346088904604c2b8ab10626c3b86706a15e624e39c519a664989732b25044480b21e19c22976789bb28e2543125797718226c4aaae29c3c4cb392614259832c2214678b70e616d131690b586b0260440281457b2aeb48cb2b657a0f38e26c1a82f30cf79cd2c6174258cf30669caf94116e15cbf)
(br 152
(k 5 15 0x33a54cb383d3826b4d38c92f65e4af8cf1821a466957)
(br 112
(k 9 55 0x2cd593122f4478672f65dcad84f1362148b8532c212a11c2082f0520fc0face7f4e99c939a29c4289b0b6082ac9ed35e664c9a210e624c17eb4aae72d9d037986d596151caf41668caf9532262243e85d0ae1541d83300243cc698730a16f34a2ac3b81f02e6198926e45c5b8a713651c428750c616c2984f08a0a54130632cd396306a00507100a4aa273fa044c498d2da05c8b82503e33c3d8430be0744590f17e29c6697904e5785382fd412ce22c8b839674e29ad3425e46697a17e58c9b8cf0ea1c42a82d04a0746180d56c2b86756732d089dd1836acdd95f1a21a457c5faae0cf4dc878d10a20dc0e8cb1161cc20aa65ecc70b317a1cc8b879336634c397b12659c2f8c72d657ca990f0de0f4ac83088b22e2dc3785304210c5ec2083f06e0840981133ea39c921e61ce285e81302201c3986f0c619a144108075a4878c716e00e085412bc1743c84107616c1f83304634808d590f226c7705b97a4284dc64d472f42a85b24cc688789b44c2b830e9b9795a4afaaece9631130934dc638730be13cc385fa82634bc95335a14dab16732cd3)
(k 9 40 0x10cc38830d602cc336a2b42b83b00e56c499ab3260f46886d0c61641782d04e0055717b05780130d5751cd398511259c4a85d0d5af62ac4986f0ce10c1782b01629c03805122884399ed3120f4bc8c32d22f2ab824c488750ca1741c821012005571572f4ec9a531622cd59db37a6b4d39770a613c8ba6e6140f4ab8b30ea1c43285708a0340484f1570aea399b564d304997a18c5783b00e5dc688c913e20c3e8710ba15cbf84501a5d9631630aa0bc0680122627c418530ea1bc2285f0ba0742782d0ceb1257cda8cf05e0b5573b20d46686101519e2cc4487109e0b4049a6774ad91731c34cbf8232b60944d9792ee44c6889f13a20c3195f0fa1ec298bc98e58cc296b1565cd5330643c31c13c1a83104200406244c0c8bd12e579755b4c587b6741699507a1872458919e7e4d396f2a629c3886d0ca18c2e85703a09531c468230028f94711234a0e41182100209117a22c2782103e0056706f01618c0084f44c218cf38a29d9d19d2b654c1d8bb19e08c618311922243886d0aa0e41a807002d59f938e074d32e6a08638970820345e86316658ca98cf1920740089f14e1c4188891061ecb786509226ccb)))))))))))))))))
(pb 5
(up (br 126
(br 115
(br 162
(k 8 55 0x1724a8750e218c2b8470860a41181f00a45c588ab0ee16c2583f06e0bc1081d02600418f1b42b84304201c9737c3381717614223c128b70b62b45584f03601caf34ce89b73324ec4f89b1021f43d86109a1241685c4568850660546097234c2684905a2cc538670b615c1e83906e08102a5c90e11c9c82f27a744d59a50ea6595d2ee2fc358219b6504458be8b487b0de0c49f42a6cc42877136864fc9d138e134d29992ba5049c8db0ea1ac1b81309d09d0ba4d9be05759d3b0e216633e6d9b73626ac4d8331be2dc1b8210262ad1d2ee2fc0a767c9c88f0a201cb11be2b43d86307a0dc0e93323a2ec008b71362cc5589d0de16c178b8aea5798a64427c24c4683b34a4e4658ad0ee16c1a82902e2ecd33325dc248db28222c3a8710d6134f50af2764740e89f0ee0cc34cdf1362043d8610b312615c1a8192fce1)
(k 9 48 0x1bd39166254468890d60c50ce0fc5987b326aba765dcb99371261571061fd3b3fe71cd89ad31a624c29792e25043d8bf12601caf1561dc5d87053d0a107e0cc128210aa9c8ab09e698b7015ed9966ab812a0e41480155d3d32a634cc97710a1ace138e6c4d39a317e6b4cf98930a60c558770408170129c9672c245c3e8b512a2343b86956cb88c516ebd84f44a87b0c216c2b83d0760e41a80b55ccc9672ca2dc3b9415a42bc4b8850a66a4ad87f196004b38770c215c1c829016648d3362664c698106a2ac458930d29e8c118a7643697d12264c5e97312a2fcbc84dc2a84504270a7227a9a8b7574ba8db1531161f43d86d10e16611e6987b15e5d4af89d2d25b4708b51320b28750c21441b83504606c048032cc9a8bb04227c3f8710ca17c2d84f0820f41c80f324694e11961a4148db4f44d4b3ae654c22d3b2f21a62bc568911169caae7a861cbe97b2e622c7a8af14e1bce10b14e4b88c51822dc3d9754cc1b6ab8bd9572824dc7a8ad1322344485b1061842f84f0463243686501a12c6f8cb1722744d87f0e29d8bf16e1dd1d))
(br 112
(br 155
(k 7 38 0x57ccf98930a5f4bd9171722ac3583b06e1bc58977017b023d53d1812ee57cad87b0c20ec0388f1b69c858400a7a2acad95e6382cc0d81700e6395341a78ceb9b9366644be87b2be29c1d97e166b79a731e504c58ad122234438830d21943185706daae7dc1288d0662e4cf87912a104c584199f43218c2d9ad3266145186b574ed9cd36268c2798922e2ac1dc6d858aae12a9ca7a69ca984a9ea504d326660c9d92f)
(br 160
(br 156
(k 8 36 0x6185098e60d0c9fd3a2704c79a533254c7a8b30c216c268450820e4378508bd1661fc1f89306e1840c80908a1041d81d32d0286504217331c659450d2724df99b0be06cada073fa794ea9bb3626945999d2be2ac5b5c543227ca98910a163c2c62bc6d16a29c3081d0360640b9be634bf0bd1421e4358390820a4009a61dc2fc1d82f2fe61cb684510e20c3184105628cc195303205c588952c25146587b31ed6a213ee6d4b98a914a1842a80958c31c478870be14c1e8372be19c26845002cf9e50ca02eac6508d306a0840c85537cdb)
(k 9 54 0x2a439871046ad8b78790e61ac3283d0660a40eb3e184559f53aa6acc88b30ce5ccfe9f93726d4d798b13e5ac9d92f0c718609c2543784906e0a40e81734c31c398630921bc6186b0c21542282f03a6f93b59c3823693b196134108395b4538a528a1e512a093ea7c4f59e70a2784e69c73626a44a8890c20740a96f2fa6342496d0528449e8da96d2be0649e86107e0ec1981700ab296108214624cbf31cff98f31660c5684510618c2682b1793e2734e39cf2c257c3e9a527a6f4d498f31660cb68830c6134158ad0c20a428c7a8a50525bc2281b2a62d4418ad09a2843182b2f4c9276244468870d219419c3e86308207c254b382b2c2514208bf10e1f42b83906a0ccafade2f44881d0af06a0cc0e81709e5489b0db18e22c4387d0aa14c2583d28cc302fc5728c249a72a668ccb85d052594c98a72e609cb695f1ea21c088db1261f42985108a0141d82103614e06c3e85307609c0b84531cee86527a074cb0b29610a61342583d00e4298f312254a297d10e32c1480d01200c2bc2687343285d099db356664cb96b30e5f4b295310e16c1982303a05d933fa744e693d06e09203401abe30c2cebe8164a3324b5ade1a311a5944487109a00c2c85306e0740f81b002254bd3fa6542884531a29c3c8550820e46134c2842845888563d0e9e13b26b4c998b03a5b41795f1a62d40b8870e61c4308550a20a42582d04e0442382c4a138e8750b9f50e6885099dd2be1fc178af8116acc597f03a21c348611162c9f33521ac19847aca2ca30c398690ba1642a85307a0d4108a905e0ac508da0630a60bc1a8de61c2a85109611c2284105a0a41381d02e0453b37d63))
(k 9 61 0x1161242183903a428c781d40c81701a6fac621c3c84107230c45c1c81f03a0640a8011beb78b315631e1541781501201ca1605109d9356684b996d0762ac4a81d03205c3c86f8195bc208b79eab383697314e2242683900261c2bc1d81d0260142eb3232c2daae0af14e2344388309e1640f8112841881d5757d3fa7e4f99d105215d0e65ec6196f1ea0a59f0ee14c1c8232ceb586d8950e614c0599a0e6a9a8a6dc6486134cd498d312594b08bd16a2c60e4659731722ac488454e4c197f2ee4f4548a513e2043e87b2764bc0d22542284107e0b409aae09e88f11615c1181d0360053955c6f8c91121bcd330269c5586d0d613c5f95b3065dc4f8698548154f4448770de155871870f61b430845082b79852d659c16a5ac6f8a913e1a53d12a2343585503698930a13cd33065dc2097312a2443597b2d659c238ab15227c4087b0d2c59812fa5bd5d0114d362c6481f31e1b4349c93866c4c88cb17e2a44a87706e13d61d7730a60cbf9732de22c419672b627d5315739a2ba6c4c18cb16220c3b8450860dc349af4f4c09732deb191d1630f61842e84f09622c6586d0d217d3b25eaf89b)))
(br 187
(k 0 0 0x0)
(br 111
(k 9 53 0xc5604b18ad14e1d43886b0ce1242383d05a0245785b156194468830fe15c1c9421811b4bc85700e5d4b796d2c61149c8af13a20c3f8650b60e41b81d016ab99909a57545322624b29611962243080632e4d305781902abe9867e4da8bb0fe1ec2d83915631c4481d514a9999322184669653565fc087514c898930a60c5387b0f21942d83d06a594a119631cbf8bb11220c3f8710c6184db2aeb48c796a7ccea9d131a294488810fa2ba1541b81f2daaf89f0284bf2e4528a7382694ce999326644338351b62bc3986b08233211c1a9a6124ca9892ba1d43884d4f41a628c1d8291862e452ac66480aaa99a53164743182f03aa28c30d30d618c2a85105e07d673f26f4d599131260cbf9711761e4b29612be4f45a8a711a2244187f0ca1842f84915f08208c108af89b3245786488d0a20bc15aca62cad91708116adca0332629c20c518570665fcafb1e61c146508530820f41d83906e05c008d34428750ba133f26a4fa9f33ba764bc8c71861cc438bb0d60bc0e8195156331a2ad4107706f06bc6f5a45180f09659cc898511217c1c8bb14e0dc4787f58cf398b33681cf18c386125cbd85b05e30659d029b53622ec0eaba754e39a714a648870d215c1721c4d099d3326445d88909a124238295a458ccd3e672ce39a7336624568a510e1e43385b0aa1a49c9d135a1b44889c84d07a08c1081f10aa297b2ba15ca10c92ac5941e83904e08403861cd799106e0d40698f1962e4448753622bced9b330a5fca08bb13a1840983788f0fe0742984b0460544dac6b49d53a271cd3801324528a10ae0a4b531a6041344f84908a1041f82f05607c0984f94114e1845288909a0f4178033250a9a130e5b4138ab08113e00d91336604b295b0b60dc2d4358ab0b612c1b99a1b43496757c2c657c1e821284a989d0ee09c5196514e70cb08bb03e2443185b0ae1148b4ec9a933)
(br 157
(k 0 0 0x0)
(br 109
(k 9 74 0xcb2ce594b093d25e2dc568990e21bc1c81101a30c3084d02a0568310127a88914a20c348232f45481b2a62643c82b2ceb19d10a6724df84d37a32cc79830fa66c398630de1542884f10a10aa28bf0f6509c536a6c4d49a1332654ba96d2c227c3383b06e0640b80107307a0849707209f0fa1ec3681b2a62645b85b35e694c497f2c21dc1e95f11e2f43886f0ce114c7314dd8870ca00fe5e99515ab18a513210c4b84f284f541680cf59e1392714df92f0722a4de9bb36a6c4d49a133a664ba96d13e2144091d0fa19c298450820ec1b81d03205c0980108f08a1242184106e0840e817026a296117e21cbb31a4f54134e334598062abe59cad91d18e2dc5185109a05c09a8261ac62cea285b31e64cd798d2a661c9e8b311218457ccd013212c2081300e24c61ac65eabe7ccf59c933265cca98d30a5ac0e8790aa1442788728a1cc9e8a710a2dc379ea6980a557c4d8570a20cc1481d02e7a8a713a2642f42b4188c50ae1bc3286306a0ac148071460944d80110623c2684b04207c099860e630c3780915a2644985509a0a41081702612f0ba16c2283900a0fc1d8370c44785509a12c2082102657c7f2d61f43581d08625e80cf49e50f215c099e33be734d29c72d64740e87b0162d604c05b5e65c0d81f2a630c3780cabe639ea63c57cc79a6a0985182574294cd58cfe9eb392714df9bb342674cd8cb16627c4b85305e649350c5abe3d434cca8872a62b44c98d2c256c658a5136b19812ce4d43c97918a1a410aaf85e9ea7acf19c137a6dcda9b3332654c995b26a2742b8474e48e94555c61c2ca4f86f27215cb593527a6bcd99ab35266cc78bd1320645388f0b621c418690ca62c3386307602c1b81f08e8c91621ec1081f27c4781100e1bc5d8a70ee26c4c89302618c973be12e5984c9a656d5730a45c5f95d3064bd37)
(k 8 51 0x2cc4486d12220c308770c60c41682b031c0780759d8526eb791d14e2ec0c7adeb193d36a6ccbd98526e02c038732f25b45582d10e5b9331962ec598a70f224c1496a5ac4f4ba8a71061c4368670c61242283105a084af33e674af9570ea1462bc4787f0ae0dc1581d026638610960cc10a7a7f4f99d1392714df9bb33a66cc59731962644b88d0c61442184105e63c59d3537a69cd09851064cc9b91d1762ac3299211a1392544989903a06407972704de9b530211c8e9792da5945385706a0b40f8050021d43382904622c24c1582904e08c1081f02e6499d30c1e4368991221c4248b512620c398690ce1141f8348610be1344283f2549c95a12a0af08e0f41882b04a0740c81301e4a96e2b41688b0c2324cd007e004c706d02601459505633025ec4b85c8971862ac4c89300254c458871061d43684107e0cc0bab66d4b595726a4ccbd)))))))
(br 151
(k 0 0 0x0)
(br 153
(br 111
(k 8 42 0x11e3140f81d0c605096a70ace764d49a533a30d670c616c2b84307e564c88ad0fe14d6f3365740c85497e6dd450b6ab234cae87d55cc99355f50d9f93de60c8895339e624a68ef1aa3346389b10a1aa3bc5185b0ae05c3346285708e0b4148090066983d84b07a0e41b82b01e02c6a9831de3443b8710c615c2984905e07c0486884b0562c4cd54c302b3986584d295d33618f186604be9752ba1c40b91102231c6a88505a2e4c280d5450e219c3185b59c6997e1dc2984b5644442382f05a0a468aae64c4f87d0e61722ec3b8392e2244ce99b332654c885131a58438847046024c486b07e34cae91111215c6a867092134e718d0f61cc2c83d535692fe3fc079204ae8c114e0ac5491117e2ac288a1335049f33ba744e59ad35269cd299f336664bf97b18a2b4388550525f4708bb15e1ac1f8c3324e38a5)
(br 96
(k 7 58 0x3347f80b63d0e9f33d6794e59c337a6ecd980f2d658443885082ac95736269cc29832fe5f45c89912623cb38bd14654cc98c314a1f439814a2c42284905e08c0795e0440cb3a6dcd199b13a2441a8330720ac138050952e250853334f29c310aac9533e26c4d59a7342634c39852fe5ec5e8a914e264318294dccc9772c64d4888f918e2d43a8b31561c437867)
(br 155
(br 55
(k 0 0 0x0)
(br 169
(k 6 27 0x438c912e31c5a8931061341d81b02e6988b0e214c239b31aa264ae8b31361f43b8ab8850820ecef1870f61a4c89890e660cbf9111ea2e44f8473847c8e7)
(br 166
(k 8 60 0x2c25ac259af346624bd89734e654c698718a2ec5c8b71622ac3b85303609e0b46a9830162dc2b8550820ec40ad67c4f59e33a271ce29a734a0c4bc81901e2fc299a933626c638c515a2941427f8bd13a26c398550a60842881712ec081e9645693fd7335a67cb095d1bd3465844d8c705e2dc5181901e25c398530720cc1381114a60d593960bd00631c2984104e05c05b7a164288370420640a81301e01cc3aae778d13564445c8ab14e24421cd32fe5dc5acae8b712e28c699e62cc0a1574888ff162194528bd0c20740c80b0810ca284fb9dd396714da9b13865f95e7e4f59bf1aa104469b734666c7987d0ba15c2983906a0cc158271873523144a84111a204fd9f70fa0e4db9a31860ac5286908609c0c8f269c488528650c214c208392ae0f40cb56344088d18f31a22b4518472ae2c40c8ab0ee6bc2984134cec9c2668cf9ce6147c899)
(k 9 57 0x77ad65d4b98d101e2d4538870fe1cc348570a602cf51865c4628ad062574888b91662944b8b48852ea39d0b9ff3a272ce39b935267c5683d2f25c4588932ba314599a6264b08166488490820d41882304206c0b8013847844f80f0f200c5cdcb2f2604f59af326574568c70fe75cb59b307f55caf40668c0299b1aa244198270ba15c2982b1751aa2c42987d076174168050025749d37e6dcc18f307205d1aaae9ad0a6295bd3bc689c32ee2e45588518f34c598a707f8091ad604ae88d1a6344d28d52bc648330ad1621e42b81d00a2146883332213c528c70e627c3d85d01e32415aae66c7987d0a67086b4e112e234b9a226682bc4683506603c1582704a064098050a10fe2bc3084f05608c079a631c5384d3345899b192354bb8d136e684cc8e113223c3a8670c61043243d87309a0f41b90a794c289304a99a2c4688930fa1e43a86d0ce1044c93a1c4be98314a7a82746a8b70022ac1187f07e578b10ce2643885d0ae14c1a82700a3841c83305e0ac088b901e01c019392e25847988b0ee73ab269cc497b))))
(k 9 68 0x31c888b900a2ac548a313e18c1d86a80fc9d05203c03a225e41993916e26c368af19216b02e3555916e2f4548850820943444187f05a09d4d1872723445b80d1061b42783703a00cba8410760cc0c81701e02462aa630227c2b89b12a2043f8650ba0bc0c813016bf9de5f8b51ea58c59ad205681b2bcb795d5cd099eb3ca76ce89c137a6ecd99a52ea2ec4c89717228c4e88f0d2072b498135a61415e0ec5381517e1241e82b00a2b42a841564ae9d13626acd398d09a09cb68b90d23e4638a918f5ac23459cb183912a63cb50820fc9c99d3365657d0c72c67e4fa9f338e6f4d399b2722cc19b0e6842981566683c9c2615593a26ccd59871223e44c824c58cc08cb01e2b40c8bb08a2a43285b0a610c19ade6e5059d73a62cd7d33a61c42969132244148cd31eb39eaa296117a2b22fa604079792c23e4158c717a2e45a8a914624c3485309a70aae1a29a9110438850e21bc278ab09a578c395d0763e47a8b91561345184f384f59db36e66cb088b0ba15c1c8350660ac088bf34e68cc293513a26429a9a16f15e29c4c84307ea28e10c788f0ce154a68c713224c488710d214c2083906609c0b8055145d96f0c27fcde9792da2c55916f5747c9b736a2f432870aae69cb09352226a97118a2dc1bc2d85308e1140f9eab38ab04e19d09a073f2774ec9d739e6ecc89711c23345b8b1056074098cb0ee31c579fb3e676ce69c336e6a4d29a333665c5088d0961fc3083f02e07aace2dc548531421fc368615f4b5ade61ce89c714e28aae96126a4446889929a799891920b68850f2184649ea4787f3d679cef9dd3ae84cd89712c231c628bf2ba534daaa603453930a5ecbc8072bc5cd9f2c23245584f564e39ad2e22dc1aa2c58f514ed9a71e60bd0c61342382f00e2148f59cd19892a632c3b9ce698a5))))
(br 100
(k 0 0 0x0)
(br 136
(k 0 0 0x0)
(br 181
(k 0 0 0x0)
(br 187
(k 0 0 0x0)
(br 156
(br 105
(br 122
(k 9 49 0x16933c348a30ce19422835016ac854c298430760dc0480336c0cf2342e99a3841c41282303e0053d2da23c6589700aac9df36256d571224d4c48a916e5045a8930e71662a4428790ce1142181d26a3cc708a709224c27b0e69cd1836c2983b0720a41381b1223345689502656cab88d2b2264b99813225ecd18a927a0756309eaae1dc3284d05e054098030f2739373d612e4f4a28e10ea4dcca98d2f2564c88790822e45589926a10c0f38a684798b30688b2224cc9591320543c80315ab19c5342594ce8f916608cab8470be6348f3ba744df97937a6eccd9812e656c539351e639c708131561b85988b04f012b184712c58dc70f9166031504e288336a6a4cd8993026cc219533ba744df9a133a24cc297926a3e4708b323c798ab1bcc38cb07c8e115a2643b86107a00cb6ac6504e89c537e6ecd099d1ce2f45584306f16aad9791e66349a8cb16626e4d5572bd8f08728a344638c30fe1cc2d99d0aa01458c438790e616c21817016668c78791862ac798736450e8bb0ea0b7334388457150b9931c206181d036024019a32345987928a06400869334659ed172844bd8c715a264478750e21bc3084105638433ab9ada834f29752c6146d6ab24d56f0678852da56ca998919a39c658ab63c688ad10e5d4fa9e537e504638c3002401ad26a4319cb62c9b82311e5e4f68e70ee0ac0d8872e6884418c7186854d39892ea17c1c4708c315a1a44c879046054a996535a5d56330256cdb03f89340a794d78870de5056944285507a0b3fe7c4f69dd3b27441a9cb38e6d4d69a934e3845689907a5e4b996f2ea39c658c71061dc2f81b2b6d083782e53d19a4a83c88a8a41a8254cd126384388350023440e8b2604658615655f)
(br 112
(k 9 48 0x24cb197d31a104d794532a0bd0a60d41882103a429450ce174298a910e1645185109a1041c8210322848550414df31c9794215d70aa184f69eb3a2734e29892fa1cc6f8c31660dc048030bf1be29c288416ec7c87909e0bc149b665c738ab0c09261bcc68cf30a54c6f8c716221c3b8550a60dc0b8db2c632c4596d0825147c8f31ce06cbe8190f21442781d029b1e58cec88b36a66cc98df152514798c718621c3f87306605c0de2a42798f31a074738871be33c6388b1061dc30837036af8bf2c6764a2afa7e4f995d2d53d03290a2349e8e717e2e41b82903600c478091962cd591b9058ae632c128ad05222c2d809122259db34656c6784f1952ca57c568df17e194008330426b46584905a16637ce096510603c798cb15a25a1927a13c589422ae5ec4588309e1241b96309c1860255f0b66d82855928a764bc9e53a26d4d496d2c20dc049571a22a4208350322e8b537a28c2de2b4168b1156064078791a20ac048af0a60fc1d83906e0840e81b02e0355902eab2ab9e53be774e89b135669cbd93d17a2d45486909a104bc8db4dc2a49e8f316a28c1b8af15a2ac4a8632ba5140b87361ccd)
(k 8 39 0x9b839062054c50b703938215c158cf1166ccc099917e0f41b81dc5f0fe1a4278490860dc1581718a0245f8ba5ec9eab27942756d3be6698930a504388610a112e124124c507216221cb088b0ce10c2f8c11721fc398510960f4168290326b4b28471a2684ba93d1962bc5586b45583b01e2c8d1564cc8bf3349a9be2be55ccc8b526e2c41882d05203c0921dc27ade58c5d8ad06e0ac1480f2be55ccc99a69cc69851722a422cc13de4d455c9e9a92b669cd29a33426542382904e664c489d30a5d4a080f17e19c2f81b26a6d8b7132344638a71266185f4b5032579e911a1dc9d1266bcc79870b66b4c99652a633c658850ce0bc0a8110024f42f8d126e1fc3084101e1741c8333e45e8b315f0e20ec2f85316a574338650ba15c2dcd136268cc49411e61dc5e88b09a0e4e7)))
(br 160
(k 9 43 0x2923c6d89b15229c028730b233c4483d19631c588531862ec5c88b0fe6cc4f8772a615422818e19c2684500a708da20c408750c20f41c8352840e8971530aa14c2683b07203c2bca98971221d41d8171861cc3085709226c1c82f04a0143cb16714e181d2f27641097514239c60cd78ab1061dc1781d2de5e44f85b00ebe8c71965a9cd1de1a41f80ee5a9461745f89b12e17c208cb11618c2282901a39c6d8b114a2843486107e0de27c60ca543284d029c31361141e8cb3ca774d899b1de1dc2a8c310e1fcd987306b4b158d7d1fe33c0da5085d0961142083b06e0b41381d02e0340480136ce10af1022c43c84b07a5c8c72b44781b02e578ff15229c29825122224338570522fd0a9d936266ccc99730a084ba96f106194a29171b632c638c313625c3c8a10ee1a4308b9274d0867d3b0cf1b6084618e13ce714df9bb342674cd9971de27c2d82904ebea013f231ca28e70a30c614c2283f0520941081f10209f03604402b06e08db18e32c73ada54cc5)
(k 9 49 0x6684707a0e41782701ab48659a72f62a412b026748b8a913a1c41282100a6299531a624b68f916205c048e13e66d4d49852c2104ba8b9076618bb14e18c284b196112e45c3c95318e2ec548a70fe1ec388630c21742d84d0820b40b80928ce88d106e0740c8186e0ab20c308eac9531a27bcb28f91521ec3085b2b6af99530a51418d8f3e69d831c1882b14a5098930a5ecba9611f236c5d8b10de1840488f0ea05d911063a6604c293d1f23bc608bb1722a45389704623c1780b2de0ec418610b6074af07355310618c2695d18e1fcb295f0c20bd691f20e4708d115a0ec0e8151630363845d8890be284488150162953b61c2ea2c41a82704207c6289d1121ac2d82b02205d27a70861284659af2ba2ec5587f0a10fe5bcae85b1821ec138bb1562340c81701232cff1a218f0e60ec158110fea996d2ba56c678c11761c41b8bf0d618461a76afa093be6dcc294515e28c0596a6cccc93508a0cfabeac93d1752b2a999b0ad1822bcbd8cf17625c4587f0f61dc2c8350625849a86f0a60ec1790628a5a81c2154238375149daa671ccd9351fe6445db662a6564bd8db05e3fc5d87b68ce703456333a634b087702ab4a133966043e9ad0b2114009ab35269ccb991316624ab8f919e31c568a50a60a51063e4638b52fc5489f0fa1dc398650b61642a85303e0041ad2d4a10ee18c2c85506e0653d0688a712e1740c84d04e588830d60f42189b2ba45c6282f1722b44f8870c216c1c837052ab8ab08a1561a43097900e73abe0ae98a618790c21742d84d012519b33324d57d)))
(br 160
(k 9 37 0xd66ccd89a532e62c7f8a70ee1bc3483d0760e41b81d00a18c17d2fd3b32662c2096d0ee06c2983b05e0740bac60ab01e0158f2bc2c8174a103a064d30a936c618870e6058c5789f08a0cca9284698b914e21c1b8770761cc318112b4cb3aa5346382908117d13a508190c30b110e15c288230420740183d97eb1a763bc684b48ef01e33c5383d0726ec0e89d04221c2b8230162855318e0d322e2bc3a86307a05c00b1e6d4d29711862ec4687305e07458c33a152fa275099bb36656c5d8690c601469ace06759d3b1de384cb29a628244a315e3fc5d89f05e2944086703a474619a9322614538890be20c3f86f08a13b046629ad2ea5b4a68c710e45c448830fe17c2283754ce298d0c22ac3d8491dece93b59c5589f0b664cc58af0d245c548231060a4428cf2fa5c4b78db1a629c4788b0d61042a83f0720942d44f81d19622c2f8450552944284111a69c3384d63c0bf1acb505208461825384ce94d1de1c4f9117042054c38e13ca784e39c537e6942483733e644c694d08a6143097d15e1ac2ce8b88f11620cd31561fc7f8bb0f6474e7)
(k 9 57 0x564a693d176244578a711a1341896304a0ca0a40799a508571b624426999372225109a5156392538830a12e5029bd2a623c3a831016c79e93b26c4ba8712da474318410760dc0e8170de31e5641d94d10e59c5395323a2ec2d85706e0d40e8618a70fe1041581105a074cd2fcda8c703204d98654c698730c20e4cd32c0ac668710be13c2583103a9d9850588ba1cc3085306e0740c9f204334cba96d23a31c318410762c41b81d02e01c11a5f86f072658af30402299a5bc2d98b30a024418430723044784906203cd31b61eca98c513a2243a87109a0f46749b0de1840581ac6f2bc0c8171873bc58d3b156c7a133ea1cca68c73544f87d02ac1e82f02a3683f00e22c16959cb936cd38672b66982e5690811a636c3395d2b61c42682d61c3143286126c2fc2a85309e0dc1982b05203c058870b615c1c93d27627c3983b05e0840d959385530f673834d8f32e64cae93b18e30c438bb15627c3f87d0e6184178579ce5a9c704ec0e81958c4ecb18cb11217c2281f03205cc3156054bf42672ce39ad35269ccb85b326644c698b2ae384678ad0ee1cc2c8550a60e40081c24394229c0e8cb05a164589752d22ec5583b11201c67c5a8a71462244186f0ae0f41d83703a0640b93a1a50c9a9342674b89590c639c6082ae6d8cf11a0cc08959284f49a915619c3183930a064c30cf02c59f2ea5aa154167acf399512e72ce09a129a17c3b93d15632c389f22ec5488f0ea1a43286308a5781bca902e39c658ab0e6144238a705a034608bb1622744b82e40780303a60a013426145598656815a548c5982ab84f1962ec5599d47436c5883703e0740c80712e2b26199923a32cf48e715e629a631c4f87d5f47f8a5)))))))))))
(up (br 135
(br 112
(br 156
(br 172
(k 8 52 0xc317e3bc2d84f16e2342496f1620a45ea073525b42a9351a21c40e81910a794ef9b515a024498770ea1841d90e764e58e705a5f43684118e614c197b1962e43780d4be9530ae36c6584103204cdc8370121e4d30da13410835a50b0260c4286d09a5ecbf99515a29c408191a2194ab953334bb8ef6ecd29611160e631c5c8bd13622c3184103a05c038478911161842f81d02eab80da228cf0322fc008bd0ca2e4588a3122dd8c312623c458630aa14c238091e12c21e40c8a5126084871a20d9b7a36807126beace11ed28ef2bc0a66b4d398b3063bc5f8b715610c53bce694f7)
(k 9 63 0x578c503e23c3188d30e11c40afa3dc658bf122184278452f6b38cd0ce8a713616d6d2de3dcf59d33966acb99c936e6d4d89af2f62c44a85566c335a93420db042b6af27e45085e43b8710de18429b1e36cf29971ce1f43726243986909e0cc63adab39cb36e6c4d09730aa60cfc97f12aad82f2b68af63ce99cb36e684cb97b1ce2c4508553621cec19f93a25fc4ab3e06b58f5b55b1b629c3e8770de19c7b8c71420e49a9830aa30c3f57d3f26d4d89af34225473b2a35a5b4bf8ed18a2942a8391bb55cfd9830c26249a97d36a6344aabe35e59ceb9cd35a684c28c715629c46841102b08ababa76415e2dc488850f61d42783f0360d41681d0b50b615c278410720d40e89b04a00cc734a5bc5e82197e68c2e866b0e81ccb95f35655c1d83356c568e70aa754d799331a5fcbe9351da21c338c30d606e7baee69c77855c3584f05e034039862ac6389b10a1fc3a81730e294388630c239d530579870ba15c2783b0660744d88b08a36c39b3e1ec63ada694d199b32e60c5b87314a1c45587f0fa13c328570660747386f0c61742283b06a08c068db62450845823654fc9d93a62c418759d6d614d897f2c278c3f5990b60459961e4398710da1ac2e85b08a0a413adab79d539664c4a8670aa6d4d79a7186634be8f71de3b4539535045ccc789b09e67c5588f33a1cc538668790ea1cc388570d618c308590aa1442784104e0755d32e60cc097d2f65bcb68f715e1bd8b))
(k 9 50 0x54b025b4b095f19e39c6a8b90f2314538710a212c2182f05a0a41381d2b20a139a69444983032144bf87d2c6884e89b12b613c5486924514a0938a6d40d98d30e3dc778211b6324098412c231418610c0d90626c129c73866d4d497f1a60e41480537661c3085d644646093fe7558d33a66c778b71562042f83707787d09e05d593241946d8ef1da104658ab15217c1eb4a794ad8c53ea66850b2a68cc496d0910a92f50ca113626a4ce98d2223dc2582f18e1842c83b06607c0e8170a10ae13c1c83506609628c3585b0a213c21839062054d3362444d48f718e2dc0f8610760740b99a7e4d298f312064be86681734a2c44987105a074618fa2ba4281f4c3861086074cd1262249515d18e2e43898f03e064b98e75ec529ab2c23b40b10aa2b41c85307e05420c068e18571061cc2a82f01a02c56b2261942894d89a92da584888f716e2942d83b06607c0cae08c89422142d83917e4799a1340b97d1721dc38989032734fc83730a1840eac6c0a9a6e42042c4b5ace3546296a2ce1144989103223c418e70f210474c25ac277cec9d73666accb8ed192204fd3160ccae69a9573666acca99131e59c768e7162294328ae9fa6148888d0e0b2257c4881d02e1f4189b116e614b096d1923145e8b912622c408770e21342383706ab19d915d31eb79b931256d5303f85b0ae13c2584305e0a40f817022658c980c6ed8c715e2444287732c53893136284ada0b1867b51297f10e1b47b8950f635ed29cd3162d4a90de0bc1480d87f16e2d4538c30ce12c2182f12a21c3886d0aa0a4138175bc19ac67ecdb9531da23c28c3281101a01c3d97714a2542988315e3dc7688b372845079fb3527e4fa9dd39a71c638c312629c47833067c1782d03a015792b63dc52895112124008458130ba164258430520bc8f58cf59cf38e14dab16a2ac508172f41a6c7b0e714ce8730d639d41))
(br 172
(br 119
(k 8 43 0x39ebf86b0a609ccd0f61842f9530e615c2a8530a212c1782908e0ec1982103e0740984f01610e06a2fc4322f90e5ea170d62c4cd2fa2fa25c2e85309a0740b81101e689af0829c8c92f2354bd9a52e218234c5687f0ca2fc178ab13a2644087b0ea1742c8414f4c188b0c207d3345b8ab1321ec458750ba1642082d05665961222b782de699752f422ca142681d0085d3e61ec3897f0e61bcb986d86b09a9a9850825e4b896122224c4098357cb5832c9d1ee1fc3785d0720cc0f8bd352654c197d26a1d4458bf2f205c3596d2c24f4558730e2444208e714625c268db5341994f56f29457877)
(k 9 49 0xb69b534a67c279952c220cb89631762c4688c712e2043e8b705f5572e62dcbf8c71762ac528810369c8392e45b43b84f0921041aa7a664c29832f25d4388508b112623c378670a61442582100cd39304ba8610a65c9d30ba15c2d218208400a72b396116e22cd313932220c0e8190fa1041d98b2ca584538931161ec268950f21dc398630d615c2a8510424d97109e0e474c2720ec4783701e24c2981b2ba664c897b0e615c68ace584d313671cd79752e232c5b84d30c4e5532f244417617b26d573a619c9d36a6b4d498530213cb08772b6444c18b70a60cc1ca9a7396f2d62fc3045886b09a1141581912e15e06f012b39a62dc1d9ce72cdc9b535a6a4d39973225bc638a50ae13c1a96314d2de31c608971621ac2b84f1425945284d08a58ccd1b65e4b0953222344658c30ba6a859cda9a934a6043d97b2e22c44d87132e134b08284e681934a664d98b112614c28922884ee9d932e54c648710ba13c148210c11a623c4b8931021742d8570aa1341b82904217c06aea26c39837e6488f11620c3786d00219c2a84f076ae9d336665c6896715a1a46a8b10e21741493a5c4b0aae71cca99130a568a1342614b98770be12c1b83505e094ce9950c20e41895d136084d28810f61cc2e85932214c268490520041c4609af34e5ec4f8810f61dc3185d0b61346442689b12e1f43d8670c214c1b8070460340095e65cbd38e5d45b84d8530661442784d092005533325842ba72739832de31c528a30ea9a95f))
(br 177
(k 8 49 0x2c4332888638c316a2b44187b0e605c0980b57c5489d1966698132a5845f95b35e594ae8b70b483518654cb086f2be3b4c78bf36cf599f2f65dcb78f116a29c4e89111a22c3c8531267e82281d34c5785d0c50ce0f41b82703e0546a81543399e604bd8cb1622b44e8970f61e43985107602ccd0c756cc398311e2a633c4e9525ac2083b03e064d785105269cb08bf0ca12cbd84305a0145e95f35223c6d8370e23546487505e09c6298660cad8ad1327695d2ca34c5ba9a29a1ecbb9752de5ac5f8b515e29c4888d0a614d34cd51fa304549ee1dc0c703e04c088793b57535a64cc39853065a44c88d0ba574698cb16e2d4588af13a2143b82bc4689110e14c429eea68fd2e4bc8d103c5ab3f6754569b332262cbe97f2ee5acb09531a60ec638bf1422543a8d111e21c3886d0663b45c8b714e154c31693dc3986b0c659541)
(br 59
(k 0 0 0x0)
(br 229
(k 0 0 0x0)
(br 192
(k 7 47 0x27a174ed0b28850ea1c42684305a0db0f26185d09a3dc3f85b05e014b98a714624c4887d0c2125392c209706a02ce708e0fc258571461cd352de4445f8a907a6198f0e25e43a8152ea3c43f8630ba5aca69872f60bcb091113224c028850c216cb89daab95d35a67c778ab30631c5b9ab13915e18469ab669cc598930a042ab6668af1de2d4738a713224c458750e21bc2e82d29a9eada6d458819)
(k 9 44 0x55c152ab8235573c4f29c31a63bd8d3d66b4d39a533e62cc49852f2584638c505e2f45c8b71561d42891118514a0247798b0ae2042c87384e98a644c68332d61ec2880f619c2f84105e738894d42c81d02a769a71de31c568ab0cf57c529e2694cf979222ba8d0af62fcb49651fa039d7511a045571b63bc5b82f4d4d298930a5e45f8fd18e2b455839d3d1353c5532d2ae81723c8870d619c3284f59cb981f1ab66d059a332a57c32c049e229c4d8910731da2d4a32ee15234c658b515e29c4c89111220c2497e4f4c48ab06d86b0d219d5759455d6134e62c5b836d575747798518e9c85d45eaa6614448ef1061ec338d503a044698d118e2fc5c8b71462a45289f2ca234b78db32e5f4b88ab13232c5d8332d64e457a8209e86b0a62442683302e054088a701e034e715219569102354779ad35269cc296b2ca4d45f8a513207476a9a15e54ce49c538660cb29611fa34c658bb12e1e4398b49b67a4ec9af32e64cc697b1722cc2343282d1de2ac1f89b11e19c1e81d322634c18b31862e45487f04e024019da62cda8a7034a8888905e04450aea7f4f69e9392714db9af3065846a8691fa4e4ed0cb066788b72ca34c5882ea5e85716f32cbfb3a294a9a110166e4fe8ed15a2a4408650826bc359cf0fe1ccc698f2da70cca9611b62fc5383d15e779b14f42debb8650ae144278233dc59cad8891fa54c5689711e12c4d87f0f61e4398650ba134168a95b43e8630b212c2483905e0a413821032044078bd17226c4b85509a144028850fe1cc368650ba16c169da1da2e45182f04e6d9af2ca2547b9b53422c450aae0d612e10c089ee3c4d69a934e594ad9110623b452a9a5accd)))))))
(br 136
(k 0 0 0x0)
(br 156
(br 126
(br 112
(br 171
(k 8 43 0xcb14a1cc498812bccb97b1ea3b44a87d0ae0fcaf84a81917d59c9a95d3fa71cd29a332a26ce187059f37e6dc4186f00e5ecda86703a03ce49c73866e4d19952be3b44d85704a08cbf43279cb08b330c2cc1d82d04663ccd30e4dc1a85f09e1241e82903602c37afa66ce89cf10a114d29a310264cc395d09a56c2e89b0c20e42e5771776550a97b2c20b167dd719a7250c93731ca98a70b60930c3334af3366949b8f56ec11a08d6726a7e4f99ed3ba764e89c736a6a4d29a32a6654af93714e26c4985b07e0bcae9a61a61cc369b50b61fca98b33565749d84f36c2c42bc0e826d771625997e21c194cd39265c7a855034b362c4d327606e46907a05c0880d5b59b04e0747a97336cf7)
(br 123
(k 6 27 0x14cc796118e2dc3983902ea0829967036b9ac6794458551ea714ce87d19a684c28813166049a8b915a14136d3b)
(br 105
(k 7 46 0x5706843c85708232c4988d02ead8a08670ae104118172bab1b5a6e4da9af31a1340a8d5aa68849a8a70c25f99732639c56c6e4b08650c2154beac6684c29352a6634aeace2a66d4d098d07262c8b8730822bc5383f334ab2ce5841d8251ea8850aa1141621d02a013f67ccf79ed3d279ce89c536e6a46d96319a32c568450f21c43085b082074468b6abe774ec9b535e64c1c8e72ba54d3d)
(k 9 49 0xa1735772ce1042f80f0ce1441593b32a7f4f69dd12605cf39d93ae724e29a10964d45585305b4b093b04e24c2981d02ee6ab679cec9c51060b4d99a10f2104bc9352bcdc9b5336634be97322e0f559c9d99d03a5dd4106b5ab5fc8b0f517e12cb99b934a684ce91727a6049a81702eef582703a03c4756c2c43d4b3aee19d633726d44995e6359f1731162042985102ea98418a50525849d8f50c612c378670320bc598b114e244438511021dc2d8590aa14c0381fd6714226cbc8873726ac5295e65c5b87d04606c3321041e8391ea2145289b0b62b43e86106616d67d5b0963b45b82f05a0a45ea821632855d31a6042a81d22e07b1662dc538a50522ac3e85f0720cc168210ca50a7ab78b389b0fa19c3085b1260bc1181d14e06c2b916126a99964dc2e830c3785b09e12c1387f0c61842883301247850afe6d82187961c738334082d28950ee05c2c8531ea2dc408232ce1145684d0560749b8630aa3355b172579870d25f4768a50c21742d80b5ecd39a32be0c395e58c1c83504605d813da79cec9a70ae32c2081d2828542d9c938666c3e8285812f266c309872f62142e85b0820356f038ab6b3850b8e804f79dd3aa6d4d79932fa45c408670662fa694d19a104630c4a853162674cd99730e17c159812f63345a8b90fa1d4269852da4d4558810b6b99df1666e4538a0ac2634079675772c66c4d79a931a1040e97d2c22e45a8a7066ae95f0c38770c21342082702abb9bb36a66c4993d1b62e45a88f11620c3987109605cc985d54cc7))))
(br 122
(k 9 55 0x1cf284dc88d31668c122b3aa6844ec93713612ad69a907e30a4d5911261322242e84908a0840e81b12a0644b89307e03402a825e9a51351261941b82302e02c019ee664c69890e613c9e8a70aa1443c81acbd0c33266bccd81359ccc9790aa6349e9a531e4dc658a71265a99508222cda8850ae079072699ce67cc197f2e64ec548a51021ec4f8830da03d08115226cad89517a0e41880b00a6689d55ce99b93626b4d39853062dc048ab27a50417a1141f83303610c2083b05608c0e81902e044048b22156331654c17a56c5b973176254448850f61cc2d84102e0256328c29855d5f2a67aced9d33c6724279c137a2acdb9b53626944299b14e154cc995326614a093d1ce28c4d85708e6985e8812822dc528ab12e214f73126d817ab39a62b45389310a1049e8952763dc548a513e22c418810f61b4b90fa1ce78977062c499993124f4658570ee18d5334cbb9730de5b49d8b7152214418810da3dc3e8e713e1ec578a712e22cef)
(br 92
(k 6 30 0x2f43497d0ee1cc2a86d2ce1747395d2ca4d45a8af142264428dd8ed19629c3d8770820cc1183d314338650c217c2882739c5189311602c66a7662cc28f716e34c54895)
(k 9 51 0xbb8b38b30a628c218ab12a2343e8550a20b49e84103203c02856c1f83704606c08ac668cd099313e24c54c148270320145d96115a24c3b8750de1055732c30cbf3163bcc39370ba09f2be22c4182d04605ccd2a65e4a08ad13a24c3b8750de2a4c73b27685b95e18415f3343f8ef2e6504558930ee1b42e85b3b53b30a4d47b8990e216758cd196107605cd798f3162a44a84d07a3b4a9851056195026584bb30cdb9a530a5044f8750de1e4f599b01232c5f8c78b3986594d69a70c662cc49853065049e8b714617c973424d45586106197a5740b8c792e33aaf9db3a66fcd99af34e5cc5589f0160241861dc158430be1041182116e29c4c85b03e5043081d02e024aeac65f4d18870aa056cc9e32c24d40989d34a7acbb3121860fe3340f8bd15229c438730c60e41781701e5d8b13aa6ecd99a719663c5b98928209c0480307f58c2ca2f452ac678ce49c53866742d95d37e6846582713e05ca33a67445598a0ba18c3084d1961ac0e81b01a02caf8bb3d674cdd9af34e6049a8ab36678c1389911216c029da62d3b0a60b615757d6314615ca09350562fc558612a6638ef063cb28210165fce19bb35e6845d8950a209c0e81713b1764f97355cf09b134e62c5b8ab12e10c9e85f334e99b71462743794134a624c297926a1847793718e7b9b60ab12a4f4db05b5572a662cc48a703e05ca08c727a28c4c8530a213cc28270466d99932e2dc5589111a618f715e22c658931413bcd09350c2698b517d072664ae8ed1762b44c83f30c598a70fe1ec2684b1361741e823016ab81cc9736cc68891061842f85109e32ce397316e022c0880b3155737e65c8b8ed1962dc48833022628bb59d0a9e73a26545999131a604b08a713220c338650be1441781d1b661a1738eb69b135a69cc49853065043b8b38db076694cb995322634c29812825dc9a889106194338610be14427839006c398f27a34c7795326e234e7))))
(br 123
(br 160
(k 8 37 0x16f2762ec4b85b4bd05e0b4048050f215c2a85109e124208390bd0249b6cf9a73325dc3d85509e08c0e9c23e44887518f0a21040e8071622541180d2c23e4538a109e0fc1c9b52fccb8530e131c12e2eced9bb3660840d8c70fe0dc168270062fcbd16229c3c8730ae1542884f0820e40b9a60a52f47c8750be13c2093a0ea9c25dc4c84f23c5483914a2dcbf9731f22bc2682702e33c4a84318e0745f8810820b4d11e2b18f301465287917e2dc27845046074488b10aa2843e97312a1a43284904a084088c7012708bb9732c233c5d85b1322244087d0be14c6397a17a47b1e0a41081d03633c4c8953666c4cc8552fa5e47c84f18e2fc4687f0e61041c96102e69ac63c4e29a11e627c45ace0d358c7789f11a22c3e83918eb299d)
(br 172
(k 9 56 0x2d2264388430320f41c81502203c058032f4688850a2084ab98114e24c3285509e114cc84106e61410c6397713a0644b9750ce1541099517e29c518650a2724568691321c43082b26a4d8773ca6bc2283f06a0bc0880d01634cb99610f6b78ab0ea19a579ef366614209de60cbe8a50f21cc9d85742283902e025671662b4538870de13c1b82300e0f2ab9733063445d86885309e1242180f07a0dc1382504204404866cbd3d53509707e0240396e58c6544387109e0fcb0835146699751023bc13212c2083f06e09c0f81d03605c0780b3bcaba6e6d8698d126a2bc3e8770e2798155771a233c45877096024428588d11722dc358a70fa16c2783f03a0244895a714d08530488a311621c4086b0b618425839012368852f41083c81902a2ae2ac1d8850d618c048ef0be0b406aee4eccd052a6e334e09a13325749e93b15e2dc4086b0c216c1f83d0720dc148096fcd28f532a26e59cb181b19a6cccb8d311e12c3e87734e0840e81e4a33d5079cf35e68c3886508a034694528790e61942a8510820941081b70c9d8b909e0fc3344788b0ee1c4378670960fc1e80d1670fa1e43a82b0e21bc238cd08a0b40680b0420fdbf55c8d0cd1e309a0dce79a70324d43a80d1b61c4279810b60fc14809346654cc98527a31c7786514e2fc4d86b27632e0fc1780d4dc7f1e60e43d40e80d00ebbb361c31161f4068b1294df9a71de36c4887104a08406a2cc4887d05a668ef402794cb9852fa2dc518930ea1c4148b10de509a526a1dc65cb39e12c629c638b73022c44284b04606455c652fa584bd06d1661dc2081d01a2c46d95a0be9d8f51ece1)
(k 9 54 0x4d8d10a61242183d042064098b10220bb2762943f8770960ec0c8135b4279ea5f4f19d936a6c4d78a10de25440831165033e4db1e5c84d87f0c605c068730a20dc1a82f0166683fa76b6860942204db3a66849b88b0334cf1721d4388471a22a45389d0e6194f534c0cd06e084019a6234ec9ea4ed069db3a6724dc9a52fe2943697d15e29c4f8151622043e87b10a5e8609f25cc6397717e24c3e2549770e08092b41b83505e0840188d38a31c3c85916718f67ce280d1662c427823294cc8a70c614c2cd7340ab69f93b26d42b44087d0ca13c2281d03626c4a8850c616c2a85307e08c1080d0169d9a112218f35e634538830ca01c2984f0460840b97301a2b4598275dc69a0d3a2714cb9670aa36c458870ee12c678b126ebc8cc86505a0a4078bd15e11c688810321ec6d8950fa1d4398712e613cf513b15e2cc538630be0bcb98bd334e10cd9460640680b00e708ab13e1e4478532e62243185b0b213c669873a225c4d9cd38e5a4608990ca5b4d59a934a68cc98a710e0b608c1080d08602c6d85955d3b1891a2194d781d12e13c1b89b33664cc197914e21c3db165fcb78c71660ad28c77c0380355cd199932621c3e8790b214c22821156334639b7316bb8669852fa5e42383310e5949a99b19e29c5183d13224c3e8770ea1c44d86f0c217cf31e2136779371a6ae9750b78f35dcb689f1264dc5d8f10ba2a44e89912e2243b8710ae1441ea7a2da1943185f19538e5cc9b8c71762542fe6ac5799507e03db34327a4f29cd3225a42d8c11762744c88f11213c2296d5f4da86b17f1762844087b0e61c42484312a1056516d1122143e8733d42faae25c9e9752de3c4c5ac62ce17700a1ec2181f2ba1c4d284f40a7e4f99d1342654678730a61442484504e084c696d55c669853067085744988b0e61c41d8b10c210c1caae6996f12e3cc4ecef2ea24561)))
(br 105
(br 122
(br 172
(k 8 40 0x2f59110adf95e894e495b38639cd39975ec7985d1de33cc9a233f67d4f79d33a2674ca9752a636c45937402734e599b19621c3782b0adbc257c2181f30222c058851e63445b8750e2194168190120ee2e43a86f05a1a5088410322bc2140c8790ee1d420b225d43880939a3cca32a659410ade16f2193342081d1321841c8110021e4cb8851ce0dd9134a594b18db1961c42f4708b910a1c4208096055712601912a12c3880b2a60e2508db4422ccbd3ea6541681d2ea32cb38932c63cc568a70e615c2784105e8326880084685d06a02c028228d105a5e991196cb867ac62b4cd0349911ce2bc298351962b45181f2f4498311161d4378570820740489219e1d4388650921a41c81515a2a828c3897a2544785506a0840e8f31b632c3b8730ae144028b91661043a84f0922b46130a12a4f4850951e569)
(br 171
(k 7 28 0x18d0d2094ca839c65c4383712e5bd67136c785b38e58c5d87309157d6d2a66bc3766d82f12e22c068730a239cb3af219a1bc2d8510760d446b022342d85104a04cc69b736a6c4bc8970725bc4a87559ce3a0d3527ecec99d0d208d0d2024cd654a9866ac626d65)
(k 9 40 0xbd2342d565362684ce8ef1421442099105a8a919e58d8b2da644c689310e0fc138571962cc4898f1deb484696507e6c4d79a133a6449b8ef1b632c5382d1421d4228392f6105ad10a0030e205c078095a4c68730ae21cd69a91322241c9651de36c658450020f4538850f21542884f08206cf91ad1de18c6787719625c2f8450820d44982d62458d751e237615f05607c0880517a668550820fc128ba8850ee1a43083f0760d41782d026b69a531239c4c8930ea1bc9eb3a855008cb09a024c2851af230e3cc738d11862ac0488709a0bc0f9b64d41695b4ee9bd36e2b4d08c32ea4d4788e719e7543181f1325797b3d236c2e9a7035b1e08c3c8650760844b85b02e72c6d8c31761844c87f34e79cdb97b2f23343983758caf8873360cf58caf8f31ce32c43843066d9acead99302f40b95b26e3c45b84117230c3c85b1c2794a315a1cc2283f112624578f914e13c788bb0be2143c8770e659c2d8550820f575254d883958cf99dd3a26a4cc99d3363cc738db1b1336664c28e7156654798990722343a843594da9a33423bc43a8216f2ea4d8ef08232c4e8f91321bc788e71a22dc4983f04206c9b96919d61c389af1796340687313730e384a08751912ea6245b8b30ea15d690255694ddb731e3c58b03b946618bc9852824d42b8a91f23843a8710de11c5b8b313204c3982e49eb0e65cdd9b733a624a08e111621c3a86303e59cc79351e22cc2bb167ccf69a32b632c61b667c419e5bd059fb3e27bcec9d73766a49b8930e60dd752be06128c6d8e11321542881708a09c1081b5e41c5651a20fc2f47042d8550820d41081701266a2d4066d4bc8f1196224398650963e4af8795a45d46d89d1261d42283f0620b53d58d53)))
(br 112
(k 9 37 0x2f5531f229ca099918e1e42095d3ee6843999d336654c69351e619902ead8c73125f4438233aa5848b8cf14e1056d17b18e21c3c8452ae0e41898d336764da9af342254302d999b1a2094cc9791260c4c680311a04cb18c708e10417afa584af8f32ba1935b4be8f91661141c841052084d89611e631c2f8c30f21cc738950aaa095305b54158cb08c316e1fc3983302e604bd95f2ba4d479865082c5ace16cc5afa30ccb8ab2de6346798930a0b43c8171ce2bc5186308e1142082ccb508e1041f97b5b4de9b732a3cc638730458e719631c1d89310e18c0b84507e0d41882d05205589604e29b533a0bd57c5a8e718e2ac3c86308e1040eaba64ca9a7a1a55ecc593719658cc093518e2dc3985d09e11c1c81313d16f2f4a136a1040c9b9075254e28a7382664be8f30f208559141032024018b70a32f41782936c2aeb08d115a1cc508450820e41b81915b1e62dc2d8cb5b4ae81f8370d60e59b32a664146c58ad032194da9a70ae0ec5f9612b64f49b8f31b633c5b84f04a32c1b82b0120c30ba28c798cb0fe0b4568852842d81f012c0ab254ccd)
(k 9 67 0x2bdbf55cae8970ee13c0588739caf8bf16e2ac518850fe18c2e84d0320bf05600d5b3cc638930c2045c458030ee1cc2e8450720cc1682703a06d9d19d5a50aa1141e804fc9e139657c568970e21ac328610121912f4798a709e07c6795326a054608ad0e21943085d012e39af3bd0b9a72ce5845d8b708270d6f0de56cbd8bd9ce24c10a57aae36d591662de7c98928209d19aab98930e614ba85b27a3bc739411e622c3f861196788b78e716e174b283c5575ec9e9d134e24cc798d30e5e46d8f91521343c4458751ce31c4987f0e232cacab654cc49850c2505950608a11160ec0c80316a2744b85b10e1dc3a8610720cc1081d00a5e83510e28c078790e606cca80938a0ece897d0866bcd085303e5d49a8970ea69cb095f01645c5586b0be5ed059ef3726ecda83734a15ccc9851ce32c4984103a05d59326214378613bc6d98f30e2dc5485d09a33236cc393d0662dc5f8a909a2d4209e6624598f96041de59c5b85301f8b70ce13c1d82303e05c048af334079754a32be45c3986105a0740680937e1c465cb696103e45c4c8730c21742183b04203438aca6a42b97b0ea104ef0deb79a727aac8db1f224cc798930e5e45a8b309a3c58b00dccd1a224c3782318e29c4c8750822755927a2d45488d03263cd29a130a1dc3085687939cfc8bb18230c6d9892f257ca09726c42d23445d8730a611c1d817016669f93ea754d79a734a624c39852f224c3b9592ca584ae9411962a4c08c717a1845c8b716a1fd63)))
(br 115
(k 7 37 0x13b0a61242383334245c4987302b0320341a80900ebe9d935a69cc49830ea1a4e787730e614ba9772e65a5670ab98a32c5088313a2647f8652c4de8628871061842c85d0a20b46785f16a66cc49852d24dc8b8651a226c3380b002ae9a532a29c3d93d2a6504798ef)
(br 103
(k 9 41 0x7f93712a23c3b86108a0740d8a985109611c1f82904a3bc099350367a8ba8cd0ee0ccc893d196304538530a20f4cb885106134c798b22e23c3784b3320fc098c52a609b28c2b6b695f0a212c2283f04204cf5036b7a0b35eb189e98d182294a09171da0ecd28cb00e24c478410c10da1ac2e84b0822849a9a505e4ec8b8b3126519b53723cc428ce1ea284ca94122e3cc778ed11e1444287708606c629530123f8b193b3da75c4c99127a3cc599a56dc4d4a98930c10da10c1481b0024ecbb30a5f4c89f938a6ccd798d1a2265ab5b4628712fe3041481301a4d4228a510a1fc3686b0ba1341f8a119a23c3b83b03884707626c1f823036ad9ea6d43153b27a3ccae9c535e644c6868abe45c77b3e17918223c5087708ab18f52a66ccd78f326ac989f014660805294b18289868ad059af3265cc10ace29c3183f15f1460fc8b83114e669a526e214a9857c0e81b0320356d0fe1f43b8690a20fc1881326a7aaae2ce3345883f1361bcc797f1762945085b09e12c098ab9950460343886f3225fc608a714a2844388509610c9b9170c20dd633fe694c98933161dcba8b30ce3fc6b4428630920dc138231ea19cd28610960fc14821504c293d137574798ab05a8cd0e21846086914a284ae84507e0c4068c556ce293732263463d574167a4ec9b735e6843d4be8f316629c25a6ab78d12bc24c688990761dc5a84d18a0fc4a9910fe1842d95327a3fcc7)
(k 9 49 0x1ad0fe1942a819002b68ff10654c3182d061b3213e0ec1b8230aa0d40a81101a0045bcab89f3e67c4c983f5b4f69e938a6dcda9b13347f875046b5a568990c22da6099617518e29c4281d13220c3f87b0be16c2a84909a0fc108155b5353164dc4a8710da0f52a65749b98b0ca0f44781915e724e29bd34e3045682914a15c4884902628cb480305205cae8b315627c2a8490221141f8250420740680119a234c539e54c4c8352f61d4aface2b655caf88304654c2482103a06c06a6a69402191ab68871060fc128210ae0d40f81935204c0697b2d2ab8af15a2ac3a88b0960bc24b22619af32661c5a8610ba061c4196326e0b4768b314e21c1f83b334bb2349a86109a0f4ff15d254314c73440af30cbf95f05eab95326e5e43e85d09a5d4ae8950ea16c1a8251fe2d43f88b0f21dc378690c618517162284054d6f5dcaf9861549d89710a1348b8950fe18c2e8570b66689f0c27782bc3f8770da1ac3485d0aa0ec19ab679985))))))
(br 127
(k 0 0 0x0)
(br 126
(br 171
(br 154
(k 8 48 0x69b3e19cdb08b0d21442781101a1cd651522944888111a1025896b0698a914e2944f84d2ce12c0f8910be1041d81702a034468891021ecbd0fa15c2884f08a154f713a1e42ca114208310365899526e2f4058ad32e29c1e827644ad8bd1522644282f3c61d4cc85882f04604c05809006bfa1b42279ce686f0ae0dc028a72ca2e2af9370a63dced9bd36e6544e96135e6d8cb37663cb588b1229d8739e20db30c5c8a70ae2a43c9a933664c4485f0ba16c298cb31e5ecb59371e22644282f1221a40288b11a2043d8413b4a98c717e24c1540db02259b22f29d336e684c98b916a204388690b61667b85f07a0c432473ace56ca99c20d31265ec0e87d166709c73566a4d19a53265bc5385b07d092084b796b15a59c209ab2762bc408590a6114139ee764e69712ca57c4c8970d62c227c649992e65c4ad85b2fe6d8f12a6ae975)
(br 169
(k 6 28 0x28e769692ca2a45088f18e57cae8991061d43884303f99a2fc4a8770de5e4299b62d4739d937e2ccc396b11a15f34cf51c274cbb967)
(br 155
(k 7 44 0x5681900edf8a907e16c2184107a0ec1c8370560a40b80b36cf51ce5d4b788b32a1bc638c51822cc4b8810d31b66acc695b0f21bc3481d02e0deb199d2d65bc63aca7544982f43785319212c1f83b03eb2b2218cbf95b18a1d45389d1362540f86f0a61442684b00663cb106e2ca4b9d736e39c4599b3265ecb58f11722d44989111a1ec2fa765cc5f8ed0db1ee56cb789311a34c638bf16a2bc3285f584bc85896338436c39ce118e22d5d)
(br 99
(k 0 0 0x0)
(br 157
(k 9 38 0x57c6589b1122143d8610ba0bc3f9772d62b4168a11261dc3a8710da18c2f84b08628e0bc1381d0ad0962143682f28e284498bb843574af0c20d4e138e0a1012669762ce7a8669e261cb496513e2744c85b16d0ae0ec7086d18a2e44c85fd5b3a66ecc698101e5f47086107607ccb8cb8bb32c2d84b0bb2cd671671667a4e99d139a6a4d185f3021fccb9932ee12c4d99131a3d4768ad14e264448830ce1943084f066234953ce694a39ce2fa0e41786759125d12a0b3fe58ca38ad0a21c43285d9992be14e0ce5d9bf30265caf84d0126e44a8b484d00af2a17322774a38652c2e49d75fc27cbf9eb3ce78cdb8ed13a20c1b8c56bc3e8bface1710fd93eb3a1f42e7dcea9cd396604d29a309e034d995b38e6dcbf9af2be264bb35232ccb9471da74452b3e0ca0fc1c8370b6c79bb1c214cdb051c9f18210c5da0f3f275cd98472c63843a86f17a104ae802b27dbf5a4be87517a2944c88710a1359f3560f41b81336cf7)
(k 9 52 0x1a367cbf19a7b4e59e714e1dc298cd9b657c3dd61384739cd32e5d4b88c513e1ec358f51e23b46089d13225c0bd1221243d8550226186907ece9772e62744c8851061bc3185d0b60353846489f12213c4087b02e1bc3185b0720dc1782739c3097d15229401f10e164428630be16c1b8010a64d9c27b9e33760ae02c0480307902203405803162164ca8810ae02425c3980b704eb85307229c3185b09e5748f13e18f23cf73e66ecb99b6854788cb15a1041f8350520740382f0023dc768a5046709ff3ee7bcf39d1396714cb97b2be45c4f8990c23d44b8770de1642a85304e044028b118216c1b857cca82d0c2cf9b63c4dd8a715f0fe1e43a8610ba16c1f83d05e0640880d5d4beaf214a2c41c8310360543841e80d016bc9bf07e29cbd86106e66c2d9bb2ee5cc348f11321bc3185d1ee2bce082f0323e9610a51961fc2e82f0320541488515a2fc4986b0c60fc2fcd342e5cc2d8294c322c30caf1725dc5e9bb3156d))))))
(br 177
(br 160
(k 9 69 0x1ac6f5bc0d9e32fa0bc119e12b616cd69db016014dc96b3d26d4d99693320dcca8b73123c4658a71162142a84f07205c3c8730ae1449e8459867446288734c2f42b8550a20e58f31a5dcb99611061f4328431024ecf99bb35e60cbf9170f631c528bf1622a40ae2ec5085113209c3985b05e05c5b9460c91621b42e84d0961142083906a0ac0f81900e8b88f37262c3387903a05cb293d0c62dcb99530f61442183731e7a9fd3b608c7b8d338e6346186f19631c5f9b60cfada5841e80564d0ba09386074bf8891ad6c4b585531a17e124d78cb18e1442693b6944a85785d07623c1184f08a2cc9d9932d614c1c81d10a26c2d97f11615ca985381f0f62cc4988b0b6074cb0c608e08406b1e65cc18870fa18f2fcbf88f28c15e23c3d80b00e004358c733e60cb593d0ca13c1f97e7b9520a416a30c4987d05eb988f08602c698571af76cc196b27a26cd2829c1e8a10760e417829042074c34eca98871cc1fc478430720742e6224438733620e40b80515a549d939e6349e8a711e194258292fc288950aa30859d5b31660ca98231363d41a82934a09c5387d0660441d88f0c217430ced0e2154288efa2e6bcb58b316710e4f43e8690364a85b0ce69cc998726e0742c2c381eab6254d30c687d14e074c31360ec478870c6214338610ba144168291da16c118e61ab2bc1d8170bc8a1112175ab11e1441c8b314e26c3380b10e1cc3c8630ae1542784107e05cd312a584b998d2fe5ac768a50fa16c7f0291da0ec3e8110c20e41b80111e014c395b1922d45387107e0840e80f2b98de15c3397e59cb593d13613cc717f0d66ac198f545a60c438650fa1a4f75bce1)
(k 9 49 0x370430c0bc6f02e6d9972e25b44c87b28c2c58f4262d4229c32e62441fab676ce99b335e69cc996b03a2cc4985b44d87707e1fc3e8670c21742b83b0720d4e132c5d8230c357c7a9b932216d3b2f63dcc597522e0c50ea1c43183b57cd31e22c27696f14e10e57d16a2b4326a4c996b13618c209b931e71cd283b35e29cc59872f62644786d1522543986b0b20cc30cd32fe4dc57c3785b0961241d8374ecfd98d2ca2dc5a89d0e215f30c3a85d09226c0e87f0c216c3188531e11cad8892d60ea5b98126e32c578910ce0a4119ea17108601d5f30a29c7696d33265cc983b316604b389b0ea15c3784d07256c2884b026654a98d289534cf19c12c22b62cc548691062944e8950b61441b87d2a63b43d84303a05cbfb1e32c638bf36c7b8614d296b26e324548a7102105773061541096f1b634c6688b0c2064e79a50fe16c108c72bac081d02e70cb6a2143a815009fb3be75c228c90f222c3099526e21c3b8330566eccf88111a20c3d84107e69d5b05ab02d89dd15b0d2654c38d331e5b4768b114e29432ac2764dc9910ad2ba10c1981d142a995f3853d))
(br 157
(k 8 73 0x26a844fe9eb3be2d4ee9db36a034279e73aa724d29610960c409b52164c296715a0945c85d0429ea0b3b2bd9cb38e68cb995b17a2843f8770720ccc905cb064a88b36264c348670a609b70ccd3a26ecd39810c215c118011ee74cc68ab1461c41d95f10e01995f1664f82f3265b43185306e07c0d81500629c7784d28e3045489b10e668411927b4eb8bd36e314d59611466a4d39852fa4d44c8193121dc3885f07a04c6195b1ce1d4379b60598a708202d7b3860acf389b1562145b88b09651c9b8431722b4cf864b0e5795f42a82cfc9f53de74ce886939a72ce39bb34e68ccc9932fa56c3f8471b61f43085d0ae0ec1c83506608c009c266c65893)
(k 9 47 0x691e22b4418650b4b3a32c548830fe19c208234f4ee9c914206767446b16604af18e7bc6d8970ae779cb34e68cb388b0ba17a7b95f2b62045d8b3156668c08bd0ae32c5d85f1922dc5988910a1fc318610ba16c1481934c5a8698b70ae154078490023247783514e24c4087d0f617c0b80b0b22fe1f43483504a08437a7a8acf39d139669ccc98d2c232c598830722ece707888d116124408733355309f03602c8b9534dc5c97d0d31922244086f0c216c1f80309236c1b8b71161dcad829d8b0321241b82c84b0861041e81d03230c0195dcc351cc989314716e24c43885042074c39a61dc639cb2bc4f55b2be1859d41e1f41984f4b095f15626c1d81902e004ccade2f4498690c21742c85304e65827a57b3a5dcf99e739669cbf9612be36c5a8a90fa1bc2e83b07266c19a6e7c4f697910615c51c3d8710722d56d010e3a82d00a16c1f8b907a0a40f80d17a1a4d351c5993742a79cc69873062143d9771065ac5487d0c212436c2983b03a05c6996d2c21842581f03259c0ea5f8b710e16c298cd0fa1dc108b91561842a85109203404805032312d681f4f4f698d2f27b81a42b81362c5f9672b616c658a70de05c0095f5f45ac1d8210b6638456042de6597f2c21ec3985309e09d530219832bcc096126e29c498470ee1842e85b07615c1c83506605c0083025b4b08b70ea0b40e8192bc5384106e0bc1482503a06c04805006579920a25a9b55ecfc9cd12615ec39a33361dc3085d0760e41988b42a82cf79cb0d215c1a8210029e9d134e54c6587d39ce12e60ce9610b2244af0490e21a4318a916a1440f8e71221d43085b08a0ec0e81703203402859604438d33ba6ecd88212be54c6596f4f5069c533260cbc9731b6214035af65795f1b62a43e87b0e21a4248210369e96f1ee2158b2fa2f535))))
(br 160
(k 0 0 0x0)
(br 123
(br 171
(br 154
(k 8 38 0x26d5d2fc6d8590aa34d9b1622943986508a0e6182b29a113a2444588108e64c1c25959d35e6accc97106aae8a731e5853b2de0b55742b86908e04c048072cc5087d0e6194318450861041a9c23546085907e2ec4f89d1322343786b096bb99103d91e1f46784d162034e115227c4e8991222244286b0aa09c0e8172d4468690820d4098c12e25bc3059d0a907a0545a84708a21c1a869022788b32c2b699529a12a0f41b8010c6855072054bb344699af34a2cccd8a72ee664548a10ea7a86d9772de31c3385f0760d4148072d65eca68d10fe1d4d299110e14c289712c26a4598e10b234c7a8b11162042e85709aac975)
(br 155
(k 8 41 0x604ba9711a229c518910c611c4387f0e2174288698350b20bc1181d02e03405807334cf3321346d97d2ea2645a8851627a9db15e27c2797f2e61cc7c8b314a24c4187d0f6067b5e12cd307e21c3984f1f20740b8b30a610c788930fa77c238af14e20c3f87b58ccd8810de2d25844295d14a3c4608b51220f41b88d0ee17c2e8571f22cc578cf18e2fc4c8931161fca9073c9b17a044588a71462144087f02e1f43b87506e1bc2f85b0b21542984d08e10c1f83b05e09c0f813006bda762f6584698671a20bc6385308209c0c80d266b36ae8b12c62bc6a9e13b2684bc8f91ea1dc3884318f14a2443280d2d4e1)
(br 157
(k 8 52 0xac2e81301600cb4a2743a7fcfd9f93ea7ccf19613be764eb9c736a6c4d49a11325f44082d33216c2482f1c218c238a10e65645e83702e5740055742396d28c17a0b3f67e4ec9c700e6ccd09912b258c588a71121cc208690ca18c1f82108a3340e8170165f96504e6bc5743349b02602c20c3b83705e6d89917a1accf15d04b0d22c45389510617c0780726c1f82f03a05c0980b5ec058b1eb68750b61241782d04e3845e8710860f41b81736cf50db16a1ecd139a0b502e054bf16d17e3d45a8b10f6144cd15a2543b8431b684ced9bb35e6acc39671f23443083f06a0bc0981101a02cd504f8469a276c1aada644439b53666c4d786714267c0d94712a2042283f06202cf105f93e2d4568a7146274488830ce1842384306e0f40a89517a08b17a106679ef43e7345a9872c60aaef8431596bcd51466842283986308e1144a80307a0dcf50c13e45891a604549d93a667cbe97114221c4288102636cbb)
(k 9 41 0x4eaba3445f89311a1bc2784d0c1354f89ef366654c897116222c3d85f0ba1642b83b056ac81ccf535251c4c97b14a2154d332634b28b50a9534d3336664c9837172174bf97317e284b795d1a231c608af14a22c4187d0f613c5357b39a5d4b889f0a6134b08ae8d118e2ec548650360c231c5d8a50c615c2a84d0ba044d53821aab39cd326634b896b0a65956d2ee2d4167634c08a702ac897f2e65645c87b13e0345884f1065ec3e85934a68cb88a113a5d4b785d39a2bc2682f54d2e61446888d3fe774ed83139a72cd49a507e68cca8af31a5c4b789d2ea5acb284d5b4cc9932ee2d4f5334408334568711462743785108e10c1e83b06e0640686a9a2a69a33265d4ae8c12ee2a4508931021d4f11f20535dced8d52f61bc218411775e4458bbb3e834fb9ed3861dc6984b1f22c4fd9cb366194c88a5122654c79730d312270cbd9730ee16cb784503e36c3787d0be33c6a8a50ca63c5888910a1cc3486308208c0982d4cc9666683d2f26556d06a85d03e064478650aa08ccd1a6604e49c52f6704be80d2f25846d8b914624c3b8750e21bc588530861055900a20f41d82d04e0559133581534ec9670ea8d10ba66b1a3d4e1))))
(br 157
(br 112
(k 8 57 0x17c3986b0ce04c20d792d50aa1140a80cfb9d739a72ce39a9306124ea8d10d211c068076fcb599d2b20746a8890c611467ccd11624ce98b709e08c18c1181d01ae79af3420fc1780b0cd0c60fc0996103e074be88b2e6634448512ce5649a8ad12a1c437869146558172fcc998b0fa1dc2a85308605485906e4684900e2acb538a034e08b707208c5f4693426744484507e06c4d84699a7a46a95926a13c1780b33c5380fe134d884103a064058072bc548ad3926f4c083938a1741996d26e669a930a4d4518930ea1c42f81c43f97e7ecdb99331610cb687509201c298212d45c95914e22c6a8d116e1f43b9e603597e33ccd0b633645a1f3b66ecdb9af3566a4c497326a24c688b70ee1d4388630aa11c1f83505e0440680b026778db)
(k 9 54 0x312548b71321941781900a689650965ec9e8bb1122ac4087f0f219c228bd845334bc9a930a2f43d87714217a2842c8530862f62fccd9892c6614a385107633c2589339a1044c9cb38e6ecdb98b0ea2843985305e2f45b97236c2f8453549a87105e89503a22c4183302ebd84e8971060045f8db2c62a44387f0c2134c487b19a684c598167c5b8a310a204298cf0de4d8a70238c48b515a29c4b84f07e0bc0b8132fc2344a84f12e20c3c8730aa0fc0e8b913e274da9890f604c5688b02f334bb03e93e85d029eb3765645f8a701a1a41f84712a1dc3986308a10417815026274f30ab1365b8d1354f29a13025f4b88a9146224438851021fc3784d2bccf0e619c3197743e76cc09631026dcd59a72e613c2196712e1141f81101a02c569ff10e6bcc587f0a613417813156794dd99b2e251c3d85109606417b334b88870fe1043c81f0ee1ccaf3ccd097d15228c3a86f0760d4689e206b2fc2ee5ac4b83301e67cc48990ea10c03af664d0f9ff3b66ecc295936e6bcb98f10ee1841f82f0260440680b03c83d87509605c9b5dc5f89735e7bcf387330a5643b99f36a334af0ce22c15e4d9853064f40f895026044068f116e2b43486707e0cc16a8e11c67c933544383517336cbe8056b59365ccb688b07e594b093517e2dc1780d01620c3b86709611c1a813022679ab1a21bcef))
(br 112
(k 9 55 0x2a417a2fc1d82f03e02c0382967df53966d4279b1106614bc81729a18429827032a3b0258cd696d3525acb08d51a231c5384b03a14423431a4699a15c13ae6664ac85ed4703f8921842e8570660c40e87985706a0cc1681101aa6959234e99cb1a22dc0c8c76749a835222c3084104604c04b3a0e4ac9fb09a668593ba85d0aa1141e72c638f319e6f4129852da58c6d8b915a28c498770ea1bc17e16c4387d0ee1642981501a084bd604fe9ed0ae6b45b85d3125841e9350a20653d023573334cd9590ae0e4498770ea09cbb96d27a26c27815ea3aee0ac678a145a7cc279c92da5ece29bd35a1f42682302611aac8db1a231c2b839032ce98926a3684688910e13cb6a2544285d0a9c938a31c5b8a111620c3585103204c124d541e6f42682335a4dc5499a844b18692bc51c9bb0282cf69852c25f4bc9351a610c5c8a31261dc3a86f07a0ec128f213621c4187b0ba15c2884d2d656451ca13da724c298312658cb69611b61dc638b712a1d40c80d08d0f6134448551b60e4198270462f45c8a31261dc3a86f09e0f5a526a34c3490a1c403d1d47f0920940f81d15a2ac518950fa1dc3786106a0245ea21416804fd9dd3b673ce588134a64cb786d30e34c5c83902a2f612c0f81900a2b9ff3da79cef9d70aa156a398d1a23540511ed811aa9a97919e5ccb5)
(k 8 54 0x3045e89ba7a4dc2d85313e33ce682530617c2c80d1a2ce8ad42283cf29dd35a5f4b386f2f65b4a38b910e1ec2884d1463cd0a96317b0420440c96319e104688b914624c4385109a115653025d4b88890fe2ccaf0ba2155931a624408f10ae2a4458b51471162042f64f4d53fe60cd18870fe1642680d01153d3bd593962cc6983c8230e60cc0c81301ab69872ea2046d8d167417a468650aa1342490a2d42e8704bd1de2d4548851021cc639422b42b8510ef362664c69870820ecb48c70a60ccb58a712a58c5d81d6045646d8c7106584598810d23cc788ad1521742b851082a680ddb52bd8bf05e0044586508e0b4d51b62b44381d10a1cc3484d03e9e8ef102175650f32cab9834c638db17e02cb18a7564d88d11562b44f88303a5cc598af12a5ec209613ca61ce59bb3565fc5a8f1152204c69474dccd))))
(br 157
(k 9 57 0xdf89107a629471ea2b4338d5192294418790ca1842783304e8550a612c2083f06e07c0b81101e0340291a0cd15e12c4987f0da0fc3585b09210c1691a15e04ccf5b4f49b51c707625c498630b608caf8830e61bc3485f26c5497b0790ce9a9b76450d9e735e2bc149e33ba75ce38853866ccd29932d62d4418790aa12c1982103a06c0587d1aa574c097d0be5e47a8930da1942e85b08658c1f85999eb68a93d26c49a9af34657c11b762c624c4186f0be10c953521dc3a82be67b3e16d1aa2444a8a10261fc1893513e0eccf32ec89df36e5ecbb94715a2744b8930f61e43a8730c611cb130e32233cbe8cb1821446283b39c3885f595122574e59c93366444c8650b60bcc096b2c63d4768a507625c498850ce1842f84f06608c04730c5d96304ebf8850ee184fb84b03e0cc8aebf99e02928c4987708a0fc1182103a06c0583363c10225c5687908e0ed8f1da39c5980b10e08c498c31760dc3f85300e65ada7a4e98678d50fe0743c8630b61541f83704206c0580705ecb833c688930e63243a8690926c4318411da20438847342e78d52ba0ec6297d1061dc3146abc21e42e8571af0ba15c109cf12a1dc3093a3d43142884d09610c2083b03e03d874d567)
(br 122
(k 8 52 0xda3541d8bb14212c1684334cee9cd346604b58292be26c488830fe1f42e85108a0fc738cf16b13620c3e8710b20fc1d90e1ec58a9a664b89a516a17f0c61842d84b0720bc678a10aa27cc09731963245888315e2444287d0fe56c14881534cd0568350620740cad215a13c2583906a0b40e81902a6497d2f60a4489732d656c738d50f2264098b114a2056d3525dc6989d15221c378150ce134488750e61a4239870820ac1920840a895345670a201c8d4427c4f69c536e6cc0e8790ee04c3885504a06461c1096b0223244d8810fe1dc2a8510960740aa9a7f4d49810fa1b42e8b69aa774e39a32be2843d80fa20c2884b022678a310a2042080d14e1cc2388f1961e43a95e25c1d82930e2a42e85713a1ec348c69aa58a6a19a26c418790e21b42d83f0660bcb183f82903a034b9ad264c279992ee5c48b8810a14dc5a8b10fa1ed532ea1525d547)
(k 9 44 0x21cd32be5347686d0720a403803182678c913a25c3d8650c217c238d507a0754718e61cbb96b1a2057bcaa38d116a2c4568650a66598d0d32ba12cbf9792b66945a8ad106144bb87b05213a7396918e2943281d01a2f22944b80d11e224398510960d41681518a204ba9470f65897b1a20a377c3c8770e61141c8370360940580303c8d36742384507206c6b42a65c658a9092084146a39695e45983f04f93a2941f865092ba9a96446a821cb30860f4038a30da0ec148c70cb33ccf9171a62ec1f8c51a253418a2d45888d14a20c36a6aa981e80f01201c513325e456ace19e29c52873072094588578790a60f4b489d314f69c915a1b4699fd396634b58652ce0fcc08c718226ccd30d6d3264dcf49d93a66dcda9af1422543a81361b42584504e0941081f03a06d8d0a13341da09c408770ea1141d83305206c0885559c3c83f0da12c0f81d19ad89f72b6604334218292c4ff9870a2a68c510a664c99792ea5c4608b512a1e30e2654b996b1960dc648b31222244187b0a231cc309a0841a4648c712e24c00875066688ad1aa0bcc38610b60e43146982131a3242086b03a2ccd59872e62a4498830ee1d4398710de1842d84306e0c5372f22544286316b1822d4418770ea5e42383b54d693525dd63)))))))))))))
(up (k 0 0 0x0)))))

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H2_R1_H2_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro c hl hr h0 e129 hne hav
  exact useF (by decide) closedS (by simp [e129]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
