import OMAReductions.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R1.H1.R1.H4.R1.H3.R1.H2.R1.H1.R1.H4.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2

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
theorem cubeAll :
    ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, false), (92, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, false), (92, false), (82, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, false), (92, false), (82, false), (62, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, true), (131, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, true), (131, false), (111, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, false), (217, true), (131, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, false), (217, true), (131, false), (161, true)] (rootT 1) ∧
    ClosedP 1 [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, false), (217, true), (131, false), (161, false), (111, true)] (rootT 1) :=
  ⟨(brp 145
(vacF 145)
(brp 133
(brp 155
(vacF 155)
(brp 115
(brp 179
(brp 112
(vacF 112)
(brp 142
(brp 67
(up (br 111
(k 9 14 0x13f29a33e09510a2949d22c4782fa9e96915d4ed9f0b598323cb1961085191614b48b50a516a98972a78f602c94a2d4429724a53f304172478ac88c96b0c1262be8812b42866095115125c4e9723583595d05aca5544dd0afaea262a89452e4514ca94d02a4773745ca82b189e94d0548be6e8b194128a5a4b967c7b31c2a41452a248906568be855ca795d2826894f2c6538c711e355110d15647b2d45445a93f1752d2514ac827e5a9515d5111ec52825d2128a4197217d29c5c8d515d31c5349d85aaba0be9632e4b508f3554f1ec458a50a52c24a46a8c68ab969494644b89692fa57d4f2e483304cf0c10ac95d3045053f2d43043f4488c15ac5157d2b45382d453d332ba544c11fa4e83750d15a274ae95113b61ca296977c3766ad8753c5659f17c28a204ad64c152868489aa10d2a5691fa04e95a6a8a91daa2a7e4582b452969304a68d51e6374a51323c86e8368c11d40f29096926634eb19125486094d27451426658c1375c5f02e4a51b414f2c61fad3972528991e45349d0a7a665a4a28dd0a529a7e9311ab594a910c2d657d8b09d0952ca4884ea8a15128a57cb1972354fd69d3f20cbf0a887907e8be9f9720a94fc9082b29f9ba5a9a21da152244dd0dd0624a55449095d534d10b50ad5444e8d6638a88a08c998b09d152c6a7e2ba4854d344294a29210812a4dd0a513a2ba2baa889d444d512128a08d514a0b261126e85ca620b91527e9454fced2fc53c9e861d63266574b2a860a72d462458cc9a866aab20a75a429c308f21512d23a9650c25c82f89897e23ca92942b2468585990dd2fac48a8ab29e8174308b511a59454b1a5c9da0b4aa264d331331715453d1833162665a47918d2d260d634fc14ac695d2d231d4d0a888f294429692a511304ab)
(br 103
(k 9 14 0x254569a215a6e85485752918e38cad30415d24a609422ec569aa1295d416aba854b2a53d7555c2d55d141514ad0ae94f55cb08312de96a4585059f2ba2aea7aea79855ca78b527ab48598ad0b315ac48b55742cc568b916aa29aa0b54f40b567d890ddb7aab94357455c9d94349469c376b49752c6cf833eb095d2d25c5bb0bb62d5753cc15f437410a5c8dd0a79164fcb53cc92855c5d18e5844fc63aca2d231d250a1aba17223d4f15d18e9296a608116a29511452ae9faf228a0c72ae48aa292812250c9f8c7304a10c72ae4fcb313f07d514b557467c5a93f2aea79aaac85a45a4ba95743414e868c734427eae8ddad26a8a093d2625c96a0b55d4a902d43d98e15a5a4e31aaae867ccc98b55c31d512d2928ab8ba9725a4254e30b492e6aa9e60a2228617d302608bea429e87892153450cab863982a88a88a69573542d25aa221165d428a2d4f14fca89e62a25d4b18c69451aa9fa86bc816c8f1e62422d458d4325c04b965304489062ed8b55c664a298303054369c116d39e6c89694fd4f0c09593040a7972ab88f18e60ad206898e488c1544a2a4a2a251431d930ba9692c66391e16331d43504a5)
(br 99
(k 8 13 0x60aaebe8608bd5a455cba86097532a575191752c6c8892ad2a685ad7533258cb4a821522e45a5991a11413b4be8beb362fab5aea34eb1a8a199514a89872ba2ee99812cb323c544bb8574a2941044a9a5a5512cdab1774ccc39e604ea8a4cca89da09d2eaa286084c9fa4c5515ac1251faa2bb64784949996b16a1aa4e899aeea29e6d7878c7996b111575752c661c99060aba928d153432a5ac889ab574b4a82047b326a8cca4a03c9665ad993cc2645c8b588f3b4fd5159f2fc182b49411692baa695126627a574a893369c61cae861dc7544615335ac05f4ccc10d3abaa697750d5f)
(br 106
(k 9 14 0x304b49511ba18750c5f16915a2c21612ee279825c8309690a2a865acab8912b42aeb496b2ee09750cb59825c8be1dd4f055cb594a6088c9915142d2634c120c5a8528ee2662d4ae96b0a19576646f2b455c465451825a45a9ba9f851575049569534998b48b54f4c10a195125c2665a53d16b5359f57c224575111da2665a42f25acae8f25a5452ec1da5e5751772d2388ae9e634e4299164cb58574b58da0ae7e9e645850d772d65a4ab976788498ba87b15d2b2a18acad6af8a28b5ab2c8862cca95d55c5e4ae9e6b496a1260fd31a2d5895ac2b2af9513b4b48ac8b58a8b4eaf9694cc6245acac91157c3cd6934a19f3ccb4b22ae9829f9660b52ba4cc4f027a53499982cf91e266a1abe61c17c2d258c7b1bb2c647b3e286c3a9e1da1892944ccbc9912bac985e4a7ad2575bb1ec4ccc697716a514ae8a28fd6ec3f563049b2a5e4ae98766d430ae99f644b483445ab364985a54d3060c23445ab1216a4cd59294f34fcab02ec4eb3ea294d0634912669f833e3c8996545ca8a08b2ec6089f919274950a2b3e61c2745ca7e7ead616b2b664d9f23c13d28acf94f30e4fcb519f29e0a7b322d4930991222ac894fcc11af0570d12ad3f09f94566c2749567c5b3ccbf)
(k 8 14 0x2ba9d96b08c9912d2aea9a0a696b67d5d2d261d5f0b5b3e14358cc39565a54f13d0aead653c47b3e61cbf14d15d16a60830e60a9aaf829a528b530e6097753c1822d5110b505a982c6a861520a9294c10c3b7664cb53cd3f0a6aea16a534574a6a4a6082c2ba8ae94d3059f57c2825296515a1412ba4a4f315a5a8222574b52ac31a5a972608568498ac95d3cc2a4ad2d4f14fcb30c10888a53054d2eab0aae574b19ab191534c3982a79770a90a1aee5682bac89412d51109d1e26e44ccb28b52babb85a991232c69829f94e027ecc93a3c49093213f2e42945a9e260ad615b060b3221b3e4784fcb506097767cc382a44e94a2b2574b54fd9902a53f63490aca27e304953ccbf34405394f514868ab3ccbf0568b33442b2376a29873ccbf2d455c28220519514bb02d45a51161c50ced0f3286a79561432d65a54f16b2fce3304dd))))))
(vacT 67))
(vacT 142)))
(vacT 179))
(vacT 115)))
(vacT 133))),
(brp 145
(vacF 145)
(brp 133
(brp 155
(vacF 155)
(brp 115
(brp 179
(brp 112
(vacF 112)
(brp 142
(brp 67
(vacF 67)
(brp 92
(up (br 95
(k 9 14 0xdf16aa08d5a9e2825845fd3d1ab53c7917514f2c29d86f96124a9e9820d55fc17516ab89bea7961276169014a42aeab496120cdf505631872d2042aea584df2d6a79594842be1691e44ea822f97718d04a982b09312d21824c4b491e09d18223c262c79d762c830d9983304b49566fa9e9984185d8a906f956264baac616e3c8928df1e64e94a24a67a8a17630418e3cd2514e1066fad233c3cc20cdf4c42d66e4c4a66504a5182c985381aa254528be558c49066fad20ab37c106b59fa1be79a62c5831aac898b126f8a29fa585630316418ab5a4624d396b4c4df53d510930d904194a214b289930420cfd04c90624cd55ac037304282549b2418608d924c3044ccd92acb70a2888881276428d6145504515910791a72d2624a28b2dc821a282d3b161b84490d17c69c5146304f2ad4f21434e132b595f13ac59636348337c1be3584c81b84f2d414a254b29822d4d124c264304549a20c8b4e61d4f37c833cd3f)
(br 144
(k 9 14 0x5a94f0c73f4294b71870b529e7e8cf28a5290d09753c53cb508f18e2acdf0bba86514f30c913223c6f8a504798ea394f3f57510c614b486891e1a267858c3fafe5b84b8678c56f42dc5385596161d692b24f4b6862ac2cc90a16151cab93d16153d7537c584176a785b8a537d8528a286515a5354654c381beb4ac25942ad7551c58498a862d22d264a9e7e8f20d5192265910a39652d6c898764c23c6794f0a5085324df0df3cc7ea622ae1aa998a70254c92e2ca8c5aea0a52e2558cf354df5a55105ba6661ca78af94f14f099ac27e8f316e4baee16e14e798fd29467c13350d7757c5b9664e82d65998e2d634467d3317c05c57d4f59f5ac2be6459f4cc8f08f33c1912fa998f620c29c5585595f51d9f1310ab11e2d641a7ac5814a2345f2ac0ac88a558f31325294e0751122f82d25f459294a72dc7305295617f2ad872c29d9be28629c2eab296d2a2585910ba98f28eb09432d6af8ab8615b95856953cc1)
(br 158
(k 8 12 0x4fc2c6be9411255a42eabe9690ed58d7d2a25a48f5fc125304494f32feb4abe6382f8ab8c723c2ea608f1684312ab95156c1825587f18729c5ba7e6884fc85047ad205d2cc514c69691dd3f2d419f4ccb48be2d45a42d8be95f4cc5a91e30e15762d6916a9f9826a82d2a890a2d42d4d10ba9512d23d98e0f60544f31cc3cc9d8f65294e0b48b25289493b1ec1645488d12a4196e2ea0b71cc51d3b2c6b4857d333cc5a561029c5d2941acb511ac6956609be1061895a49f858d8d10aa89452ac08f10660b1a14a62551344514b1815a54aea1aab1afa54488b2a17d2d2544c14940df222ba96958c58d51504cf)
(br 60
(k 9 15 0x5c5a753d312b25840cf31d751712ea564d917715631cfd50c016ad3af214ab6b4a889b20c74c414a324df0a9444cf5d5410df1660df30437ccf17c584acac617d33d4f19934a9daae1920f32dcc582ad4767c8f0282bdb3ec297757c614988ac829456b4aa0b322c27e8d98ca95f51c17c61473316a0aea6f8cc83f497055aea60ac207e8c15c5990bbb225f464aea98a9e99822235591564a082ca2d5873046487986c8c11e6c8a620b537c4286c9e6a0aea1592ea608ac9e6788c39650ba9b22e262a627ea7e16e2c606c8a56852516acc98755c2ea6f8d50c50648c51aaca9be1be99ac2a38bc97515955d3f1750b696a92961504214798d51711e6ab8fd0629fa3545f42ad47305611570c5192538c38608d937cab4954f5a42621aa3453f17104196e29d3f0d918ed294a6544aa6215766451d615a4df17f0d114e478cf08112e2d239833ca716e3d8830f30b22546a9612acdf0df1952e22c8d50b896e2ec5390a0d5344f34fc5f6cc694c19950ad1954454158c5d42b2558b8ad26f867969504694ca834a34eca9066f86a57534a1b2caa661bea090a9f8594b59be0ad4ccf31fa98b1624a1aa429610ba9822865d4929b25ec1716cd75199495692ac10a2b53f29c55c14aa18d522255db91e6584cf53d510fd1261694945a4fd3142045587e9666c86c8b53542c63d85ba525846c8bb059963314102599633648f63c282929570928f650d7717912e2ae3cd852942ac7986ed251fa4bad2a782dd430ad3cc2e2204a7b225a4fd02dc5992e7e99231453cbb8c59b329eb499116a6aa7e1925845e4a085d48f53cf30bb16a584d533d45)
(k 8 13 0x1831e637c18e37d3318f1bea2b320df51c366d099355c2aea78c70ab18e6f8b4867d4f2ac6391e999820c485fd99495690c89695fd932ac2ae2f99e16932237c67b6613a33c304a562cc754437c608cf099182214304b30c994550cab1140b3156688d9294a28be18219116acca2218a2d4f30c9a8655855cbf96b3046351129c934fc494768d118337c344cf17db3067a8a1be98b160ab5a42b4cf53c16155d3b1512eaa194f0ab05d49733c5588337c5aa8ab18c4867aea5943f5292b20c919e19e6f90aa88ba8fd15a354354cf5153f0a8992126638629660c52a25048f27e37cb727431c678c6999025d19312c6aaeb285f557024d5753cb5a8651c2be2f88f15f51ca7a66b08ab899b0a2c6176a78c88a196b57d3f635590a39be27e998528b749411e24a5849733d4f5a411e25c678b73545acaf94f19eba8c394f5942b4b49734955130495))))))
(vacT 92)))
(vacT 142)))
(vacT 179))
(vacT 115)))
(vacT 133))),
(brp 145
(vacF 145)
(brp 133
(brp 155
(vacF 155)
(brp 115
(brp 179
(brp 112
(vacF 112)
(brp 142
(brp 67
(vacF 67)
(brp 92
(vacF 92)
(brp 82
(up (br 144
(k 9 14 0x638bf2ea28ac8837c478fd182549595f44f4a8abe2a21aa3044ca7abf8c12ae22c62d512c6a6847823c29d693041cc47aa2558514c91562f94e2dc28a2f8a2a76679166f85f4a29512a42fe55c9966417f2acafa8655d590a895927a558a893d30a4cb1276b7e0639be355472b22eaa18cf81166aafaab858ccf1bea185f8cf5d5450688d517a60d912d258d515e45d4664d3b6662d5106f97f3654d14d50d91062ccfa9a0d516a79a8a4f4bf0bf0e629cdf5cc5d4608f3306be85d53d2a233e62d4d57d6b0be95f2d2ac80df6ccc7644b485acbf0ab37d8b2bea88c183cd7d55c2ea312c2b3eafa7a99853816e6885b9325a54d2fc2fc7997f286af8c588b0bf354638a69432ac544a18a695f67c2ac314af92ec58e60bf2ad3b37d870c91a233c62cc11fa1ba33ca286ca9a6a8468d514d514df14314d3066f8bd1822ac29a4197ec385ad512ca0c116b2ec679ab1bebd9875355f199017ea6b3e6a91e29aab83058b18929a868678bf354df5a54f)
(br 158
(k 8 13 0x58c2fc6fb0e0a962492afa3120abb12be95205aa7e5ed5f2c6ac855855c9d18331d870a92b2beb026083161ccb188f6bc98b324482f4732c64c96a0d11ba62cab06095633d7d0d09a22045e98e54aea0c3aae5041aac3a66d98505b534ab186f95f6a4cc8dd264ac8c3aae0df4c49fa6606b54136ac49875357b62d5119906a8df61559185152bea8a12531c0a916a559be514dd1991be26637d45092b324345fc929751e461c928b25a9aa16a4941bec28b535423c2c8a90ab19e2d58d15f306638f35f426605a956539be55c928b22a59930569)
(br 60
(k 9 15 0xc153c1ba495991822be6c857d433c55906f97e3c41ccc91b2a083cc67829cf153d592761e22ea3c5792b2a6aae2ea0e3364304fd64419eba9e20d91fac881662fcfd3545fc30a6a9fa78af2a685fd910c595638c86b021333047982cd99157694d53c559033cc95d431633d753326c86c8c93f5414fc46434aa194d56450cac97529e0a7985364acb4a5d54d4c450c5f4bc9993f415a534d905b9b2324fd69418e18e2acdf69ca685a8d933d755056316d24a364494a798a0df2aca09252ae638a78c29413f4e30a793324aac9aa1415d4ab83ccd518e92afa18e2825340a794d164a7304df0c529a7995627e494a69aac586e8c50d52ae5a9254356904c9830d51ba3253f1be19e3cc644a098e1a564c9286798e1e62ac679aacc82ad432ae2f2798cf3c433c2ec5f8cf3542ecdd4345f6cc644b68ac94d06ca222b4a6a82d2ac60558cf6d45a5255b42ae5acc7182264f336467a22354609221333cca09560ad14e5586796920cdf69427e33dad5d4b286a4ba9aa37434a644d51ba86837cdd2a43f5ad5358b04c9c61525586a85d4355a720cdf2d65f85395f324494a19692ae5d8ab97b33d4f54414d23416a6a96e16a31409e4e84996a6a89996b24a2d4c73ccbf0c29aa3243f4ba8a18d51b2bcb220614d92dc5686c8852ee6aaf20d51ccc1ad68c8c58c917e1852dd4d504535694fc324a68f31ba5a45a82d2a6943314ab0628dd1aa5a54d0852ac6e4bb9325d8468628b51aa7997ea783646395a30a254d50638be14e25d3b3cc3542eac89772faa18458a73cc15abeaaea794133d45)
(k 9 16 0x166a69aa16a514f306a8c74cca69452742cc514cf0b318e514ab93acc8be97329a0cc98524acf95753c63ad20cf8be558c74ccc10326c89695fc64ccf6cc0d133caf98e29a4e8bf95f19e60b161822ad4f5444443044c94e3cc060b22d9899b26a18688c53ccab19e9f8a29752a23c46881e2609455644ccb2a32288bb89fa9e27e0dd62ca7aa2889322f41822d63455109358d4d0609c6078932a69269f8b4a76bf89d8c10c120c2764e9661825596e0c1534304c3a9e2d46387e9b7326b596962cc394f54418e2f830e5a5b32ac5d4b4b16a7a660a94ccb490d0d13c45a853d5116a31ab59332d253c931062d255ab26aa7e18e2a42145a8a95d42d454a7e29e1326a8b5275453cc086b189d13328a5a45a56308d2d2c5aa227e5f4a68625312d22750d14f1512d257d3f169534d51331fa29a2a2ac91a182355692ac2a417d58da71dc2a46491a29ab4a8a419be13a1da37d511452d237d9304ea8acf84e8b51820acb32888534c1152b4854a8acf82d8a904320cdf53c9d831c68a9a3062645e84c9062acfd07f08d2d2419beb191e5f82825585ba8a54825cd51e6788629fa1be28a5d45b9112a40ab564d53c45a40c75057529a4485a4c52a4fd58c164c68594b4b7a634a298e0ab37c889520c7354f1031c89354fd544374374688bd0df24a3b46898ea880bb2fd5143450419eb294d54434476aea6385a4c5514a9145145063aea5149950c5a4ac9453ccf101ec399325a4c7063ad2629fa2a8a28bb0a290d33c5b8ab176548378ac9e6788b48a10b31766a8bd3f48b1690cf4c46355913b0678dea88b491953404ba9e37ccf5a42658d564d505658d2ea464b4a9a31a5ec635872d232261cb4a9ea89c61922d23244ccab98d265590a396b30637aa27884ccb1ab25944cd4716323224ab4a9a07324c5a47b544c730495)))))
(vacT 82))))
(vacT 142)))
(vacT 179))
(vacT 115)))
(vacT 133))),
(brp 145
(vacF 145)
(brp 133
(brp 155
(vacF 155)
(brp 115
(brp 179
(brp 112
(vacF 112)
(brp 142
(brp 67
(vacF 67)
(brp 92
(vacF 92)
(brp 82
(vacF 82)
(brp 62
(up (br 144
(k 8 18 0x364b30d52fab18638d12d217d2d216951ca2b22599aaba8b49821692dc7e8608b496e47b1e1292e23ccb50c117b2d229aae851d693366954d574769823225f49d6ac14d644beb2a2ee5355d2d25e5752cc3145842bacf9575f4b4987304a7058d3b13a53412aa698e3d80f2c898e598535912fa55c50ca394d2ea58cc705f61c732dc2d460851c51cd0b365f59f2d2ba83654d182182be96958c8f0fd0ba8b52d24496e3747f5fc35427acf93b3042eaa1aee18230ebfad2059af6cf86955d564654609755acc3a9aaf8c38b29872d26086096328623cd50d39612eabb81ab634d55654d0c11aac88b0860aaeb49761921692ca649fa05d58b23cabad26094ea7867c608f60b49aa608b51751591612faa3982689560c1314b70b094d61c252b49313245842d4b29564a4c129cdf)
(br 60
(br 180
(k 7 9 0x548b516e16a92825cb73f4c50b711116e5a8a136416a88855ca718e7e8bf8c78c8a7e9496e21a4a4639be6487186295616a444ab863a4abe95b5746b4b512a16a6e5750aeb426e5254a453da9574d69c50af8cf2557508d14e2dc684c8aba92ac260831ca11760a15341be4b89faba9482553f1be9d96e11e05f4fcb71be5585749991e5fc534a38debf8b76ac4ccbcaea133191574b715d55d3f2ccd5)
(k 9 16 0x1412c216161d5704a96e0bc966a69aa3153f02cc5d8ab564d51712b25e4354a086a959535631251aa999b21aa16a315310c7504b29fad289f8c10378f316e2ad3f0b891a32456464b4a594c10648d61924c53b7148896a5841326384e88f1312b4b50beae256494982584c50c10c11b2aba4ac08b28152caac2d7863d61342a78d0a7a56c3362f2b5b3e2dcc5a9a2c2322a68b50a94f4534be93153c769790ad192344638888c933d4158c3042c24f4c1166d0837d6164c58577262998608d51712325e430464a52ab82ac94982998648ab0a69666a9fa10d282648d50b89aa21a6b4c94a4b505697621a38cc596e1a21c63c46aae2599b29faea0bab2a5985994d31c628314b32b6c78dd0684c55346ea9e16129e6a8538b529ea182cc538a95e4a08b53cc2fa2faa194d2b45e4a79aab185a8548d55e43cd410a90d52862a4972aea7aea6782ccd50a732436464a820b725454a3219316ea685b8c93f416e2b4c91ba3541762d45bae26ca860ad33c558b73cd914fd4514d2822149d818ec89872fa9886a4bab3619f3546c9592cc568ab1753565b98ec89875342cc33ec89a5535475fc18b33e1322f82158b23cb30c52ac2b25ac479660ba5586acb31821fc4792663a9aaf8648314469822d4ab0d51562b255d4d2625dcbb53c4ec468ab25264c1a2558a705588362c322d39a137eb193b2dd4d0a70c72dc558b54c4df0ad0d519236411a3544c8a650c354f325c3225949911a2f88c94114d1324ec2b26a9453cd911bcb30c398a06b27637977324a70c105e4d518242a8637c354629e65586c8b518a3542525146a8be58cbbbae1a92f2c39412145343669497955d3b2dd3f06294e2b4458b511118a558d09932c615a0d53046b1a52154d09510aa086a86aac63254517c1925681913549511e638912cc1663796a258306b0b2229aaf95717b33e55d7d53c29c598bb2fa12e182ab8df3253b33d5d))
(k 9 17 0x494a79715a43026f96929e9986785eca737c2fe538cf2faab8534b31562d467867a9ecf8af8cf31d5d09916630457c515693141c6274538ab3048896a9f84b8bb1520bb3226a8a91a22f85a9261615a4ae86e8d15d43145b8b551416e3f5290b55642dca96d5630648990bd534c995b5743f45bad22fa584da87e8888b75a5950629323f40c9584a916e2d4df515630b72ba3f4788628cf0b72d2644c95153f033c16e31d25222b48df324b50d11927882dc679a237413f4a4b722237c2cc8532476952ba8aa1293442c2648d11ba29aab8bb2a439ac24346f86f98a3741929296a355690688429925aaba0a93cc19e5498a24a6485b8bb355451fa19e16928a574999666a8fd3c48b161161161325a9040851192644d58d09913566aa8a18aaea320d15d4354638b518aa286285b9923446aaba9484946aaba1926ad455649d02d66a925464988685575940342d7b3e9daae29e99a3226694ac229a2d6322a7a7e58c29ed588d4cd596341612624cb5217f19eb093132453435633d435851917f2be33c9f94d4a57516118e25231c19eac9292d5c514f1be6a85854f16125299aea19d32218b33ed0ac24a54d2fa17d0decf8b74ed255a45849886397d0cf0cf2ee4c97d585a904cb1a5f429aba95b27e595914642ca5345953f6a4d0a5231a684b995f0a1a62be87186d58d22cd48f3645590342b098a645d50c897d7246ec9d94f6852505eda16ecc58326bb961125a971569574c12541e26a82e2ba9e2694c102d4d524a608594929822f5810b19311b34fcb52821a1344f15d4a2a5202d53f1335f58d3041825a8ab963354f105ccf12fa6aa8aac8304264f116aba9450d11825145a8ba548494bd0df06397d5c44a8bd494c10c3831cc6ae2254c149427ec5a6637cd55a53d))))
(vacT 62)))))
(vacT 142)))
(vacT 179))
(vacT 115)))
(vacT 133))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(brp 181
(vacF 181)
(brp 163
(vacF 163)
(brp 157
(up (br 190
(br 167
(br 171
(br 142
(k 8 15 0xda8c1060ac25a51918d0c11bb63569033cad5e45a58d5742d4548539fa2742f6c6892b4260ac2b3868430ee09a5635691890d997b634c1584cb830474d935e4b48c1354508dd05cbaa102e0971314bb0d9ad265c6e94e35e64c2f2c683c5b970c45b2e67aa2978618bb8b48c1584a894e1c10f2b5ec49975742755117732e18aa896130431218269aba6aab6898304698d08b55b5690a91929a85c86786795a2ee26cd55e434c30416ac689b314354569c2d985a8c5182d2ad21672d44e8c695b17e4d4c16255d0d7b125ec624d9ad20d9ad212a264cf2d4312629353055d0609a626cf1584396305931cb61ccb860b12060b5ec48dd1aa182528ad7a43748a8d98bdb5e15a2a59733db5544f7)
(br 146
(k 9 17 0xac93919230e2b27b9363725dc0df5a4f7023c5b29c5649c9225883267b99f5a43dc7289d5649c936d984e5872b23026a4e50c9ab27baf6628b49fa2b28c82d4eb3261823dd150cc985564b3a720e55644e4a507b8e55651526c1c13a4d4b02326048b66678c98c519e60aba1ee0b518262b7a18672a2aac87b8aeab21b359dd1053ace19eaeb769c9622e264474833c52a727ba6acb89c9692e219719e8c864d5d4e59119335e35e64d9f2fc3c669ccbb161e334e534a71973ae6bccc99eddace0b95840c56cd870d49870bb1c6d7b82c59935a52f1613323262ec60891162e09992e2d98d99af376a18489a6b48d99773269c834c244699626782d569294b93dd8d0b50d33f48a8c99673043a450c7496a2328a8718589591192648f1d260b9a2b25a474833c9ab021a6b496a2d2294fd0618bb465150a1935232d78352b49192c44c8574b4b8664d5924411ee0874a6a6184d5812ba634635a92e4c162c5647482e581062cccab23254307b6cd692d45a4749992ce7e8464b119926464cccab21aa23ca513711e758c695d19931ad49726098ab287849c9a6272de834d713662729a99719726a32ed79b35759f0c11cb3326bce9b3e5f869814a568c908d304729e20c517e4684c9193949d0648d317c2948717e5c9761ca34c608454c51153445e85e9824789c9191924e8332dd9d65a4698c12e4a702e5d734c172d9b3e65ccf59c2e4649990b39c131477ad29783c49c97f0bd5a45c9760bf11e6089f1a6719d22ca5b49a96104799e9c826e418d32da182a1962b483a4316d296d5a54d0d11d22ec5e8b49393151526c33c748b68dd8df50d690274c52f49aa72528244608bb33c4e46089d294b93dda11a932e34c176628d32e43866edc1058ada34d935a465c38265c991626855d0ccb2eb882c44d9fa695693a55b)
(br 140
(k 7 11 0xbc971534585350f122a08f1aadea9a0a719e65d350fb455396440c1534d50c135e62c7da6a18654460a2a1793aa5c54d09cb7a664728c14d59f2fc1767e861c4e8e567d150c398a33e8a9c13148a8dd27411a4e8d52ec2f6354c10c534ccf534b2ace22a04c9be3051554431a64d150d33c41391825a5bd314a7535130c584c98a0df64ccbada7281aa60b1aa681866799717a274c10136a897665db50c167cd545559)
(br 138
(k 9 13 0x3147e8c99873426486297b382748c399f18733e588cf8e49922a5b561db931ab885b5871b51b516226d8b2eee09c230eb69eeb48748c319130e5fc34e6ab26b6af206e97e2ecd518206a9227b8e5061b2e60af632e0991aa3a4f71cabd9360e90a712a608a68e91827b91e1c53746093a0912ec4e98b22c5d89d32665db533e489ee2e263417627d8d162ae9826a98a03148f37c26c314bb354f7385591970f719e17b1c2679aa0c129c384f72743045f97b38de3030cfb5b4c683956d26c2c4749fae6861d7b0c31ca2f4e16842ce5384d8538bb61c65cd29ee4c8c98b398565c344c10fd94ec38d9b3e116cb99e3262f44094e11a65c9b3dc8f1970749672ed870bc97e37c264bb3dc614c13545ecbb811aac9a1614234e53749d3153907b8c518264830da118208f7246098a74867c678bf1eec58c560432e19361ccb98a5dcf71d29ca6a0c517a3249b18b09b65d2f053b2e8983f4a706484d9aac58c290d3549b2640993549b3a4bb18161c6e97f3664c8991aa69c9b1ba3a58b2fc32a64c264e56cc1cabcb4e65c32ad99a732e3169791325cc578462c62cd7b2a182265930c165c18ac397f32e8984d8c13a5cb0d8b1613213612f26c99354bb1522b2136978fd2f464c37dcd159362136264529aac597e27230e62cd50bd99326d2f22617b4e432e5fc9b0bd374d556436664ccbab24bccf315b508f18732e898cb9af64423c74b863866bd7b0bc8c94bc13a4cab23a58b30d51)
(k 8 13 0x2e4bb3545286aab21a106f314bb3a429c614538dd65c5eccb8c11973543dc719baae8bd8e517b23c047936cf98a6bcbf1a6c99ee38d4d44c1825d8d7b2e9a87481cad7b260d344da7624b886c4e5189575790cf1ba14a2f4ad0b91226a86346e8e53555909915b2e5130bf1ba74aa20f165c2b4f70d33321ba2955115b2a2789d29a83665ecdd61c64c8b0cf34c294f70d334a1a53147285fc7294ec994a1a614e38ca533c0cf6ecb13ac226bf8e519e19e4c9bacb8cb98535e64c898e91932fe65cd3ab2a882d4cb93617726cd519e1325484b8f119e698e898905f9da0bf2a44897a4785d8790bb1ee489aa11325c7594d14a4c8c999935269c33d973126ccb1315794e50d)))))
(br 156
(br 201
(k 9 14 0x3dcbb1ee31aca9e223cc50a5354728d08e94947e82ece918d1791d2709aa0bc98a694699ee47a2a22a354bc8da9b130e7843ac7eb7ac18545ad0c38af2c46eb065f82f26a86abc60da9fac09793150d4bc182d38c3b0633c2f643ce998a1aabc8578c54359744c49421a628fb2865e465dcb24ae1892ad27bada0d51a67e89a97e306878e91ee2f28985785ece567c3ac5797e19e898e91ee868c187b9833142fc7ba1a92ac21761fac18314c292e4c59718332e7483f4e50488af31a628579fac1869cc697b2a2c197e183354e90578b93141726ab1a7ba1a0489623ddd102c4911d667b7a30626a5f850c6d3dc749729282f6545c760c31a5e470ad27b80d32ac579aa434cf1cacb8cb8d7823cbd5e4cf4d51357429a11eae98a2ba74860cd532e1d276a1e1991ca628d30c516a34c74865ce52a24c8b61991a65a865c8f314710daadaa6a1a1a5314b6812e33c57bce5a99f2f6182294c51d6cba4a0d32bc1325589d1c232e33e558b697e6a8d378c11e7596918567c08f74d851ca1d62d454469af686b6a4c4c545559)
(br 207
(k 8 13 0x1670455791d65dabe062abad2b0632e32e928558cf15e32ec6a2a1a13a41256cc7eac2c18d986a9bd3661825c97638d6769c7b16718711557ce30628e1574b0b061313dccb8c108a9eeb48758f73326ccc516a6791902f4c533c304578f70c565d8d455676ec8f072ccf0deb1ad183a4e330ed9ad21fa5e49a8c11b326a868e23cedd9a505f98a3a49d2f2de87acd9b065e4e55857f06787286848d33d5f2f20d2922628bd99e2f657cdd5850d1fa1fa5ec6546d4c8979294608e5067991654645d12c4394bd57c5ec3b2cb88689d6d4c8abeaca2a978b383555f4d4728b397b44c2bc2c4b38b3942374ab0b398247a2a08759c11e45962928346614d998a5ec494fd574bc818292b66464bdac2c1858862b0e494bd8494c558430ac18c1af25ec98aba56439476892b1a1626351506651970cbd892b66d0ace53814d6355d314709350d10811676ccc526a8a8366b48aeb060f6b398a4d5253dcdf)
(br 225
(k 9 12 0x35e679591d26f8d0997092976f3b4265ce90cbbb2aca861973940c55649765dd335e8a8b68b09ca86a5e0df17b4bd152861ee92850c455693dc5a47199744c3141bb25d974352f5b410d2ec719253a489abac386f8c38685a72ec664ae8dd65ce90332cbb4e37d1556433c2c4c39cd2da34661db54552f57c37c34e869791e261ca48c297b08ab2ec088a9a761cc55b43a41d66f88f2c432edd85e4d798a6fa261af0c51cac297969c6f4729871fadda1a1af3144d8fd4955d0bd9be3423a46ed0d71c182c695d2f6545af0bc8df3ac544729ba2ba60b4eb0b060c6b4add83758110d1bb4558d65c314c69a15a4684dd26207710e5d8ab6bd4314d2621ca6e9131b50fd4c5154bd8734e1aa314718d319715f1c61bda71ec65c16262a2a0fd2c51932e3acc52be34c71b4e4781ee6eb5e4c4de9621a63dd8d0c56850d18d19e2c52550c5341976648b0a761c684e5434354315871821a229cb11871563544e9ba8aa5e4b868431a294c525c304eb69c6846ccc561c684cf1a131a7b8708e518131a5ec464708e56846d0e10e117e8a8fd2324c83acc291e25c3ac529992fc29a6146e8f624a7594e1252e46a83dd8d23ccf3158337d67)
(k 9 13 0x30a55afe17f3a4ac9432ec564a70635d32b2113314b3b662ce226c688a859cd344db333c1153155924ac19be075cf3925684e92ec34a162e98e997734257acecb833ccc8e52c474b5ea1859ccb9ca34a08d15267b3253465c534af12e72a1a39a6a46e5970c16bc0c5355516d413aeb83144eab2cb9868aa5ebd8c18d386f97e4bd150c1b8a50d7b14317a494366bc9437345e4f16c4878a6915030cdd0c194e62a1a979fa07eb5ec188a8454bb5ec7eb661ba6cd43025dc735ec19be13160c8a8dd069a2a494494f134a665831153dc435973158d08ab1a1bacb8578c360cfd6ed6704d58d2f66085aa62375831773158d1833f5bb2f63420c52c53150d0d06e977635131830df2866e874a6287aba12f6ccd09cb0a19d259c1b559cbcb669797624a3468a97b38d5f1a306f9a159cf3b6611524ac681ca454c56a5796ec2cea18d9a5e5d8634698bd4549788a831468d8d0e5685b3494df0d19a2685433dc0bd4bd1524a50ce35a587))))
(br 168
(k 9 18 0x634bb6cc65cd19d244d7f0304bf21a50c7492f12f25c2ca5746a8e5264c591d37da7179312464bd1352325741aab092f0b0b065e460cdf3443045293a8e83dcd3a8686b1a0acaca8c83726aab209b15e6a86a9ba9786e9d28a8898f70678c6956e3a5e8ead20dd0dd4bd1521a75837d5b14957415e275153a434e648af1be2d28aa5e7eb2615d64c79c0af274912d2c99d218375c1aa5f8f73223a411d60c7b98a435c764c1d2c98464c11ba3ac7290f08e9723949760da7584434b48869d2172564749ee10d5647bb26a18264648d505656d64cafb4614e0991d2489ee30c32e9895e26262c97375150375651aa314c10dd18a5489d05c95a3045242b5992646bd5f1935b4b092232430412ec998a30c314b90bb14e25cc93f43aec5ad28ea5ee18374dcb260c31c6324fd07e8dd434b48575a71fa5a45a531455933a46bc3145c88a95d64ce9089ab606cdaf2d2c6a3a7bb126f8d89a534e21a2b665cdd0d99fa9a8cbb4674afe2ba5a47ba860e90d55e423ceb0caae2594b69fa1921aab686a8e91becaad28a8624c104a8dd30462a620c55245c9a36e4d8a62372525af36a182315c12be5b4910c12623328a9fa3261af186f38c50e0b626bcc970c15abc8539be62425cc96cd694752f61c18575d6118306aa3ad790d13505f93a3245da2a748b08e93f5930ae9d22b2c483551d584df0355591d28691923aa181325e8c11aa294628c905e9fa2d2324d50bd23c2b2e298ada82647494a564649868a8304b49aa0dd182625af326192b498a36a8a86f87eb8a32e6bcd522a326625b52951d4bd7b)
(br 174
(br 146
(k 9 16 0xd09ee22ad998332e1592ced98564b098ac1868cd995e1a65c8d98c296971c9b3dcdf03dcebb5ed0875b2ea18244c292e34260cc122a3ac0af32e62b763d862862b0634c71865c718cf34cc18718cf6f41a1604e931213631460ab2342634af31469834d8b26d690b533c182628c69a626cb93dde323c1892c58b062916b38588c59b359ccf0685692b26258b06a45c9361eda15ecf709b1812c2664c51fac19becf8de9970a734c2c4ac96732e4b8cb8eb2b64d4d289aa9a578c1864ace16727581065c9d34a4b94d1d6acb4e12e56c15933d8b0ef1993f58319c332c18cc99759c7b6ec644cc9690192f395ed09973a462ccbab2a1832458ace62c1a729a30475ab2629991993f58315f0b4881634c19592541a6c58af8d9b3e564648b959cc19626795b37dc3074983314698cf8eb0fd1a13a475983605a71a10d09d2169684c6b52608eb8e31ee59c3527bb1aa68eb50c306648b90b1172c081d65c8e956d8915b14306a98968cd99362e48e9eeb49bec388682c42f44c98a34ce960419e6f4b11a730e0d315e7e9d2ad8172788da19e31a35aad8c6aca5c96a7bb120684dab02794b11d2cf872c312e29cb67cddb0215a2d460a3a7bad20ef0c178c33c794e09e32bc2bc608cf244c51d6cb83ad9759418339418acb983304699223865eccf9692bcb110d19218aa68b52d21973147057b4549b56593)
(k 9 12 0x684f109b64ccb9833a41d260cc532e56cc198a5c9627e8dd0df32612e3ac8f0c9a865d83554365d350c106bc60b265dd795341ee33daf64cc3af215b624b937c326624b50315c1172ad92274a260af0af0c961d6706496a7b9320d39932c5993f41a6bc86a9d23c42b45e4d5394192c19faa6a1a0b132e2acc519234c32e479794d465c2745d8c938465cbc98a34d59058b320b130c5d9d232418a7483a4b1306c096964cfd1bb3263945a4f70c9ad2634d304d9ee1b55646d56964c136324f71a31bd1eedaab2634df5ec0c56a4b10c199232618ac19d2c0823ca71c6b49fa1d2604354354608d20d22f4648e96a413a7b8489d270af29aa9a8a833d6717e06846cdaf61cbd9933058d3dc3262f2de8d324434c9a9892f610e2746497964cb50f71832f64b8c689133cdf1a1524d49690c6ace1c73dd93624c52f61929a982b0864d991991776243056159cfd18d2ca65c314254264bc98ac68c94c45eccf50d1d))
(br 180
(br 138
(k 8 13 0x9880e0bce0d333db564ccf9aa3a5595fc2bc67cc986e86d31a1b564cf73141927baf66a8e91b34c52f0e33f42bc34cdf1762f62f66f9ee1863445b4e50c318a749560d33a4e30d317a1be4bd870d138c678688382e1b1667cc38daaf6628bd97a7b91e32a64ccf862b1a1c2136b88d10649ee5882f4d30b8b3e382c99eeacb6a6aa9a0d52be3f4558b1394698629ee29cdf0749a61c5314f723d8b06aada3f464838258ada3f481069ab23ddb50e972cbbb261860d53265d8df0bbb264898a34c64cc588f26cf76d4ccaf63820b1102e09ee342b38e9074b926edcb06a8a719238d2f3761c53266f97b1a67bb6ac386ed8135217b302e29bb32630e394395590314df5ecf708d17b29cb162c2fc314699ee11e3f4c0962d79676d4316b886aace6658d67d25)
(k 9 16 0x2b272856ce93f432a30ead9fa98913037c64d43564e51fa056952304c50b392a7e82c4ac98214a5d9aaa6a3218d2f232437659d8d2f25a86258d192684c15842ce5ed612fe1612f6b399e1676340d56cd8d584f737c376b09fa04795a304c498a6941aae08e29936cc0b918723c6ab66628ef1fadd860812e7bb16628af8fd354df0478d533c718629eed2b1a0b098a294a91aa37661cb696abc8c997f029c5db66629891fac3aca97a3a25e59c7b8b88628d161c314568569a27b8da0e9664314569eed28344648e92ee50ca50c91621b4c515ade83144aa3a14d5ecc3850cd99933ddb91bb286d194a0bf38c2ac5f9ee61cbf99f534dd84bd7b4dc6f05d8e361c33ebd864d7b3142b5433dca51b417f2b4b11872fe529990cf9a35ec5fca1b324a8d10a1ace3dc7497ade82f4bf8de584bb85fcc5b725dcb3a3a1c664b4a6082e46796206791a315933dc12e33cb1172979670bb1ee59c15e1cc538ab314b396216259cbd304136a0829c5092e3042accf2c4df3942e2394cc98a15f394b896230e1bb3bc7e86286a97638d870c11813959370462c2bee19bb61d714bc15f33de334a19f332c38d320733dbb037e0734a34d9f11d61c34a979760df2be6959f33dc359c103b465dd93060b0e64db31932ce5dda53146ec6f8b3b3e1bec38d9b266990387060764c705c72ce5dc354728ad16a37670cd197229460b0ea19eec686652f05647ba864bc75dbb62c3dcbb8c92b2c9869838cfd2be978e961cc10689bb62c0c13454336634ccc97714318a624f764c624dd8c49eec396ab286f81c7625c134a4d81ca6fb12628d364c3823466e4d298ac9ab20af13634d931c109b2be528c161ce956d25))
(k 7 10 0x34a1813dc704b3b066f843465d8b1c90df604c56d5934941826182646a9ca316136315d73ddb50f73320c93dcde999234394e08c114a2d4f71ca305c5315974bd590da8deb3e17e61d831ee6483dd9f3a4df0275bd1ee6485d9d297ae233eb38cf833e62b7a6f99331a0d578c69838437c64c8f315c93ddb55654d))))))
(br 175
(br 173
(k 9 13 0x16a6752520e20e3a44dc0b56ac72a4a6f8cc8ce8e16aca11d2e3a0e9e838e8ab123866dc33a6f96a92ab2d18e1892af21674a4929920b91aa2d4348e13545cb129e87ea520b54f4b3a4a6fb0e1d244c6b49e8e911d226f2b0e78c09eaca495a172c37c9296a37c74a7a16a3a51309296ab3b6e6bddb059d1d1fa948e91871be6953d2b21e52b23a4635672d5256ad7f03f5a765411d6b50734e1b734e37d6106f94283a7a20eac88a9d2d18d38115385c737d890f2b4e26a74837ceb13e3853d0729c289a0ec38362c89d219510f37c76b6e11e2e4769b16ac6747490d61d3d06acdf2f28a8356bc9aa86ab20c69c269cdf1d21c269d873c611531a374d393537c74bb689afea88c688e9251615447e98d1af060a3a495692a247b4661c0369ca5fa4a3f413d6c4c6a4a3f5872a2d3835492b1a5a408f6ace961c16ac3847925182618d60d2a7a928b493d61cac83a4991daa8be618631a2d4b49aa3a41cac6969494bf5fd27)
(br 113
(br 125
(k 7 13 0x1152ae3224f47e8e958c4348aaa2143574928a91251ba9c874a2a3f4af09f11e27a598dd0bf2b24f48e82b2324a53a45fa2ab1867823d3925e22a5b9a22fcaf2d41fa544ae93924a59833ed193535464a2a3749d02fc4f56509114a47b0e2545b96ab4811e58b3eab93919f0488b92dc558af3a42d258ab206a922479572fd5d49424a544b097e2d2978294478955a4a89634f51d07e95e17f34e55c5bab23a49104c88d2445797e18b55ca5454c1)
(k 9 14 0xcf82d468ad2545b716949c71cbb8bbb5603dbe6b497749c5a4c6b6e5b87e89c8495a10d8ababca4e6083046eac24e47eaa21b14e47eac6d38495692a231a2a216a18292ad29e85a95144db708aab21375a53d6ac56416a6aa7ab1afe1e2454ac822a688fd6d55105a8d1455394bc0e9244bf2261fa2ca6087eb0a1a331ad699f2264f51523c2fc31a1ef6cca51acaf05a9d23f49293e07eaa2c28474b50b5495690c6a7a8a96e30a2a28a85e4b524ab491ebf8bb86095d4948a8454bf1c365c1baaeb16cf84348a96e09d264d98b52fd131a11255a46e86a98d0e137460a2a9eaae27a2ba4f52509ea4ab497750c58cc295127211d3565a8608db96a92ad213216a6485a9aa344545a313d272c68558af1392d42cc57939264dd4552f61c3049c8899222ba4e4b51fa2ce24a55ce9226bb8594dd27a4346889c9da57438213d305c355c2f2cf8609d2ae8ab99f05298274a7292b4230e3b41a615969ce18d3b3e609874941222e4b155d5d055c9961c76886aba2f42ba60a4a7eb0a1a24742c25fc97a3a5a82d52f27a16a70ce59a309114a23cb32d45749c8c92edab1e40b717f61cb52726a821de71664dcd12bc162ac93d0b116a244e934c33e74868cbf8599372d5ab5642942cc9b96a5953d305255a43042c6ac86c5a35440c94bc74aa22ae3053d61c624ababa4c858c0f26a8b71d2b4a7a2c62725a5a30b6a7255d9556455d5d2d42d29e8e193d55c5452f12f4e4d10d5159304346ac95e1691923c8ac95e18b55cc12952545453))
(br 103
(br 111
(k 9 14 0x366a88e54f58b056515624928ac86d5156ad676dc25c33ab49b10c6b62aeb862c23123229c9611acce8455392c2b3af63421b16355d1ca34c189565690359862cc45abad585982acc11615446b5ed8b15131a1692bae18574c127c7b06447094a27c574b13548b1510ac98a2b52918925e584c59252e4459860455a1634609511ac83956d1b8e11d1ac5984854318d1ba9c8c09e570cee89cb8e7158d4955d09eb3255c645511569798913d2c4ae8dd704a8939524d88c14bc9e8e5584b38b39915758d5ecb185453d03db8689827ab495d70dc71630172edad29e868aa2c486558d58492b6ed18b495d02cd432ca6245752548497b5618d71cf3af606b18122c69be61667289e86ea42a8aaec5b5e04388b1ac3046991e41d5708a982394cc87286896a22a2a4949c2b48d79675ed3d1a31ba4d55d1352c262c48494939121252c4aba1895ec11e6652122aaba7a2a8316395a3624b0a7ab496327224238e59d8957408711627cc11ac5986653d23c62c72a0eabb1a1894849c87295716a9e8578d316604aacec493920e558698c134662c8f4555904f8e516ab48609071a617213e684689822d48f55c27cc885ab560693545c88f34c72aba08f05ca4211e58b86608e5058ace565ab4e52567c6cc226565511691212b2a88a8a2659db36dc09eb5ec68a88d6c59db36e0db9915446b6cd5701154f48f6bcd1c1eb1824ae3ab20dd22a29521544b38ac876d6959c8f6ad7f)
(br 131
(k 8 13 0x12513529414a768dd24a24a788294d5454bb02556926a0bcb3e9aa724559911d06759f30d3d58c1da3853d08e9155ec9ca5ea89520bf06eace45aba272ed956294438bf13930c5749e8aa32e1a34749e9675a4ae8769154e48b66423a948b496d4f41163f8ae93d67c8f58cb517934605ca4a4fb8633e2b22c42722d96367cbdaae4783b57b2f22f23b4aeb3e43c2bacf85c88314a87b46558b28d515d1f4494a506aaba272594ed26a11a929725d8b495d0d52ba439630ac8b111eab95119f58ca522c2d25448b0ee32e2b2c590e26a24a4e47174427a5b4b52ca4e4ac9676944949a9155e4b19866082d4bc9aa2a22f29c95605ab8667cab1668982ce6a91616757444cb39595e4ab384e5)
(br 151
(k 8 14 0xb489c862c59aae544bd9694f50f055cef264549a12da244c0aca76a4213d58c2c666585484332395af4e50d19716558ca88cc8c12ae1561e29eac60ed1862957b0768a53464c8c9595516bc55d850b29ab3ec3145298632a5e4654bcb1a6acb55a51d0cc8e55ec5a96527216a654bcab22a23149c9790c517eac9820ca96a5e55943413958cb505a85a9796ad592a26284e45eaf230cc10a8b4627a4e4b13448f04598a68c31a598712d4544d1355150b28585ab2da5aad218b67c18a5898d65c30ce555d25)
(k 9 16 0x34c485511692a260834d690b399726a698c8982aea4a1212262fd51090b463ecbc86ccd188f4542e4d49592d268c5f88f4f56306ea2a0c6ac668a7a21a65c182529da15e434d14846acbf544d50166d59a25a85aa7a9282a2359676dc24a0af3ed15565ab08aab2b1a72bf8087394b1b3e5f83ec768d15445a8e54f42ec20d630831667283945e45895d615971635fcbc9952fe5756933e15970c3959f6158b1911152d29e95d0c8922294aea42d791613d2b2b19f66a835e23d0d5e46cc0bd23d1535eb1b2216367cbf97e22a57559052a1a22a354479af58c23c6a9a690a7219735ee18634645a162df30d7b16438588f10bd1aa2c52116acf8418b317e33e65cbfab216a9e9ca92819720c2ba74ccbb3e5fc8b6cc3b058ab20b15e52118513d342b084e52522abcb3e5edc3024a574b920d9706bc5f21cc317e3ec3bccf97f3422424f5af18d1624d422a6bccfaf2ea8b2b0a2b22b258935574d522d8b0769161392f2929152c42f29291505695d6bc4948a93567cbf6442f23ecae8c345559125022c9f495a52c69e892915185474244618a52c41dad28cf9b735e5aac29091e60aae21a3569c96319755c24ad79a11a14e434292836210e7d95ed78974e412e18d4e4af495696ad6702721a321c15e3d99223c5996ad5a4ab4ab232a6c4634d8b4632e62c788e555c3162bc729a34947dad29e82d4ed0584ae96a8e8a51634f42a425ca52ba2d50d2644f4ae85aa3a608304a51221992924e5af2d2ca9791690d5b2e625af57432e4b8af2eed19aa2ce65c0d5575af0d516ab4b5631a55cae855c9123c2d4b91566085785a4d521a2d4b934d2548543))))
(br 93
(br 146
(k 9 14 0x25e4b89c8bcaae2f97213d1f4bc8769825688a9360e555c5a4ae85dd5d2545face2d20c122ad394357417e67d8755ce905c5a11875a55722a97867cbd9ca1a33042cc6089b394694598c117216a9bb56b48bd84d93a8aab262872cac99f5a49c85baba2ce17e628ac96634a574484b4b1a5c8bd97722a2b25952f3465fc811372425bad257bc2272574bb90715d2728a8ac8b10b55c4594bd9a57045fca184d96e908b389b20e2cea1abab4b562ba2ba67d7719f2cec286ac5aa8618d16a9e95d33ef389c98d16a575795a455c6256d32a8ab0e27256415767cbdab20712ccbf26c5ecaf1690bc98755da70bf2cebd8439691365a859d771592ceb4a725c9ca6a85eccbaba24267c67cb2ad22babd8598359862d23e8bf1212d252aae60816e5a8c497f45460860a86b485a44b92a59c455a704d97e8386096950d5d6ac5a4cf92f2ce15720ecf967575873241caab859cb157413a3555705b962aea421595fcb3859dab35ea18b75a4574ab97f17f043b66ab857490b5655d4368416ab695905a89f62d570b3b566bd435a4b30b72fe09f2745592213a2ad271722ae50c5ecc90c694220cb76bc0b955d2124e61c6a4acabac28d58b12fe2ae50cc916eb49822b25fc2c4b7454d3)
(br 118
(k 7 10 0x598c0aba5b4b51571594e41a4c089cab22fcb3aba628cf9591a14bc5998a354608dd3a4166695514f42ba5a8d309ca5e62a528785450716155c2ae585514f469d670c2aae374322594bda0e1c314a61b5ea8a5e8e82cc748749924a85996a2943a4dd19f16625cae95d324a495127213969cbfb966e9794e4b09432ae5fcb2aee151704ae8488b31492a252b4e5658535521)
(k 9 18 0x1350ab92f5a483a3a03250f2ae2f5950d8b4e55ce112f475511072fe34e5fd630c689b35557565150ac8e94549083552123aa181b46acc3ad23046e9aa4d4628e54e434e8e9390d55644d46a9153a5071391150748b7244709fa1ba9cb4e1353046e9151ca1152b259470b1622ac882cc8765db3115115564cf86ea42e1aae0e92722fc6a8ac9ba4da0e45aba027507544355214746ac395571212b22fc4845fb460d55fc72936a8a2a1652a220e9c9fa0a8a0e6152f2ce8e83a426d2f544b3a2a22a11526c4f872915294b29aa0c49aa8a9c29eb0e1d22c425521068d852ee55ca1a426a8a186a8c118a5f8bbace8e8e50655a73f4242608e51d2ab84d8e90d3936aca0e8aaba4c8285391d21cab09671150a8a3a4f472ac21ba2b23a4bca2a9c87487492119cb382944aa4259c484671292dc770ae982779fad383a45f15927a3f4748d659d7f011d17cc134c72872da735ea8b162d24553d242564bd9af17c7783845f83c3f47489d0b28be608dd22acbb8658c4748a8e50950c14d47289ba2a9e88a91d5e5d355c0d67e93d24214a0fd5a47598a3046ea3a39426c6e8628dd2ac1baa8a6e8aa5e137544c396311514a4e49a93a09d4a44bd1d05649b12a4ea2a648748595514bcb398a839860b19727e80fe5c9813a4978bf3141873741c2294e91627ea721aa2dd3527a878ae86a86aa0e5f815a3555720eb4a7a19d2ce5e43246eb0e58cd5ad297a3a0b93f46ac575631572c6564aeb0a2f216ed58bcac6b49aa15d14ca19a61691fa4e4ae9596acdd4842ae9a8708a54f416e4bcc501dce958cdd2ac2b2ca98709f1f44b89e9870a54e58d26a31a56427a5fd871575749f025c8b0f2ca9874bc9b09c9160f24e58705644f22d633741a7136c38f211d122c395722cbf3540bf475070caa722fec3aae1892e274a7a1d225e55d951575e44e5a35649d454b5)))
(br 203
(br 43
(k 9 12 0xac9671ca83b8638630e39507624564b399f30e92847507166a186a861d2f2268a8eb1b333e4bc9eb66c38ac9593544f226252979ca5985649e9133942e49e9d23748988aa7ac384f5851ba72b866185745749e8fd25d8534d571c312f24a55c4f4b28abb0a6a8c30624b3354dd61c4546a8c36643a461c4947684d8b1354976142dc11ee1b1269cbfa2a69a42187344395c31ba1871f6d99794544348a8ae98a2ce688c341d87162628d12ce628d141c6a91566469bb215767c454699d222a90b960e19d267c9096730c1d170cdb99f2c459c5799f3a49798a0abb66599a6d0a7208688ab4ef18bc98574d571b72ba1076341666895d375db12f3ec2cc8987bd135fc9c83145c88a9aa375654bd876cc05c95689a0e3549c88a8dd4bc0af44d7f27230a97b0e30adbb461c134e8a855cc49394555903a4c341d3d0dd2ae6252108a9d208aa1e6281728793a6186296e83a262ca4e4768d18dd3452f70d51)
(k 9 16 0x60a424f469aae1432bc3128394334eae867ce92b24bc21c9795e1d2644979212b261a720c32fe48416515e62a3a71cc2a5ec38485856dd5168c55c27255d952d4226394cfaaeae8578d3494165272608aba2a41d251152f46e8d518ab28e115d272d484547e93d2cc5594a2ae4bc2ac64afe8693225e50c7650704389793d23cb355cb561c67c685392a22fe50c4e4c69514bcaf68c272839a72fe2fe0e14f5572722ae13d242ab93961cb518727233267c72aaebc89c821c728be23d57574b3061d511a14e52f2ba57916d981591c28ab121fa18692b4e09759cc4a0e12506a95e90b5e41d4357430c1672bc7da86d78ae9250869ba7486085a95d1866ea4267dcb22a34ebba7217f4f42f2879d2484624455a708b41c8717910722a61a5ea8b56286344928d305e4aca2a61818672b0acc8728fd34d570589a3494bb8908628e550ceb0d39fa069ce5565c3494aba2a2ce44c38644cc5113394ab41d5d0729d62ce67c2f2575673ac9781cae1ace67c97a0e62867d770e541cd11a6159394cc8d3455390fd070d2f1d226c9a98652876c30dc34bceb02f28e8ed136979591352ae8998a32507061aae097986d18fb6dc37268d5927a1d241d130704c368d2f70d155447f))
(br 63
(k 9 16 0xb518a18a8e864a4a23ab186184747eb6e1fa6fb46a884f4e124a12f30cbd3942f6908e5064a4237d6306290d30c584978fd3b469c479bea88abaee27a0c54745eccf88f08f59d2534c1be8eaa21622ce5e9cab492e2c64841bedb9a70e925e2749b26aa883a5892723f49788eac60c33f437cd1a3aa884bca1a7a2863f519395690a1ac62ae50ce55dca5072b121d2394979255a4b18c08c8a7216e302d3a4a2d258c07717e6298672a5eac8619af0c59865e5370df2fc3225f89e91e17e56417ec89851912b261b3e7d85f9af2eebcac6ab8ca97909a86f936abb161860a5644ce84db166faf605fbb66f8748bd18a7e9390629be1956bcd10ac97a3243a464b860479364b8e52945f98697b46a8a2a1594548e87684548e9be3b4c90c693a13a8a9350d697e44cdf1da6281564ea3a454d1544169312509392f259cbf1591794d45e539159494c50a8a2a494d1395070494c911d3149b07e8b54941923c8b5564324e925e9298a05a8c91ac3c887494d12bc1673ec478b268c4f5612dc2c22c29eb5e05a8e526cdf13d4bdc712f1d2bf8688c517212a2d4568bd172b0ace24a0ad17a928fd59c8f30c4f45647ea321a92ceae8fd09cab24f4b39a62d41725b84d9be72a4a19225e628b54749709ca322727e86fa7a1fa3c51d037c8f1e2458688c92bd252943f4ae93512f0979fa7d98a10d23ab09a21622549a897959314b705b8e53425a5612fc5a42d28e93d1ca978869354e4484b39fa6189a8162584bf484ed1213f4314688bf0c52c2b4a3a6f9d612559c5f82f29293959cc5b4e3a57709c95d13a39445ace4f431424a728b53452f0b50b52a28e8e527a2ba9297e27c09a93674967314688ae9512fcdf41dab)
(br 111
(k 9 15 0xe16245f8c59a32ceac84bc2cd674945ec18225cd12d45fcc4868ce684f8b322c5fafe6aa2aac91d04697e5644f89295e0b11aa474711251aa5648d304384688284b31622d4579aa8aa7ab481fa3b492966b38e90b51c70fb346bf96d2ce8a8ed5653905c8b50c92bc16a4d83e95e6aa4a3f48e966b483f4953ac3446a81362bd8b2ce5e4d5565150c90588f25a85fa6e18b2ceac9aa6e84f4b523a2b23252522a0ba22aac9aa1651aa5988f0b52ca619da60a4213d242244d51da0d56541924eab28a9351651611ba41c7586aad28e84e84891d2b24d8578bd8eb274dd454bf097b021793468aab22420913544084893a5fa3a38837460a421d24745fa0e2b238412e2b4d54756917f0bf68c68cbf9a726ee382c8488c315e6eb16122189154aca422b2879368a916a884558b3222ce18b2f25f84a5e359da741c1d62d46e8c105a5a92ccd54849aa861ba35e0b1634acad26a9074e41aa316644dd4842fcb4a3a1ba17ec882fcac98abca2ac48136acb1659c6bc564c309718b45483936e18d780b16051520ed396562c1822cc4b962b3856464a2a68483b22458162d79820c91629089bb3e5656920ed489483251520e5e49b1372d2304645152c4bf4955d)
(k 9 16 0x758c38eb17715d2b24897b35460a2a3ac2ba9c9ba33b4e0608dd22c7d8eb5449c8305210e95449c8eb61c1aa609770b5375275fc2d2458dd0f38c15a413a8a8eb545874bc67c544ae83755d67c8b0b513a15d2725a8c906d16a4e9362a25289e9d6c3a0e0ae96a6086dd250c49aa10229468a4a5a8e15a40e116a564e96242ce5655d0b69aa34569495151870e930e3441025a8d1495691a304dc6496a92ad2ac87495911523a1154849eb0e4c8644ac9aa4e4d11212b27daa2bf8122bf879c8b5e45fcc59a2a881a2478d54547e87d8b547434a4dcc50a53542f4c9495691696852f0c112535e26a758435213755d159092b5eb38b3b0e9c83526546e9893555d1671f67e835468a429e8bf98713916ab3a4ab4a865782fc8b0bf61c2d4545611c73be22ab3a7211535464a4a2980ee6089e59c7b03552122ac3812e6a9a21a292ad204b96ab4ab223a09b26a6a8e94544548e88ab0e4c825cac9aa4e4d10972b276aa2bf83b4e9061c9b2fd5d030e1e4b5182b49aa9ea0e1591256a486aba0578e6f389734e092b5e57ace9c86884f4ac95e92824abf9c538e9093d62c1952d4ae9252bd675a42724f432468a42d080dd3f5212d4ae89e9671671d29ca4ab4b0ea19661915444557b0928fd5a56706496a45424ab49154f423a4a9391fa22a74aa2bf8b08bf8bf3742f259d5d6845e47e81623c91e5a8c10b12723f49d45462cb3aeed38c887089ab16644e90c113a70cc3ace17ea882755105a9c2b4a7a838608b509d3165e51508a8b55a53d16924235e18a295694743463749d455514bcc3))))))))
(br 191
(br 171
(br 113
(k 9 15 0x5d8ad16a4b82dc971fc59856cb50cfa4a3b49a98234c8f04e8c13ecc382f43a46096a9e81aa4bb2a61cfd48466c6795b14316e3f4b317e56c9f61c16526a324972b63a47f34c12a4b8bf305252e413961c7913958c2ec68868952a88264d50fd1ba27d870d51823f4fb4643046bce6ac62e27044e58d61c6347487499f5dd790c90fd2a26a8d165515027d871923c81a29c9596f46ed9927466426ad0b7a6342c45b8a717e5a93915931a2fc1b44a962e485e48f17e67c77b5e60a4a5286984f5512a43546e93a2d42ee6357918d13a27d87454e10fd06a97e30aac9770c397e6e861c6092a1825fb1a8a9a130a6f4a69da185354132479827e8688b51821aa5fa2a0ed76c3f48a94d1aaca88a8d55e5770bb8cf30a768d55840b561c7d9fa11e769621aa304dd48429a6982c4a716e3a46a89927c2d4564d105a8ed614a69a64785a8dd1e25fa1a0de8b4b425e5211d260999199366c69590779a633c06b25cef19e30a484ad98d23cc12c46bc2c4ac8cf159305b7585252441a6c589f04789f0ed25c5a8c134dbb0c68dd27460bb606097e34c8f61d13)
(br 173
(k 9 16 0x22cbf1c11d277baec98599930382b3b7a618644c31660e96f56107496e37c59aa2cabc6db8e09a506296e34c4949f7bcbb84f8d617e34cad08e93d22c699de32a61ccc824a4d5a132ade8a293d26accbc661b7604db0e65d1372c166434fd0704d55e459a8a3628a8dd97e0de125252599622fc22c598d30cf1664b8bf1193be2ca94986dd88c8d31295a46788cbc6dbace1252d4708df2ce24a322ca8528e137d9d0b31aa86a7a14511d1da5149d22a5b8d5151151151674e0b6e2f20c51aa37545705bb37d1306294a0df204e11861661acc488992537666c66c6f30c7791617e22617c5f9863f84d4929c161c1864545ab2a495b732e30e30d9b0dd17e4942a2628dd08134c6f18725258cc372c9b3a45706a8fd464868e6a2a1b135e1862b579464bf0c48c14743f4d2a4a12540e78d19312232624bf634534b4b72179534949250c49160c53f4788c130d192c5670bca8a1874d5150789a68681be4db9634c2d4c3494e91513126c41deea8cc88abba545cb0698e1354708d158c3854d1511c26fb96f98544c4b1a16a43492b32f1b5e40e1e2182949693321bea8b961516546652578db732e17e61c2c2d2bae14d7cdaf66c2d45a463561474869156ed3d0ed1be37a544709866bc0d551599182624a88232a284eaa25a5bd332304c30de951655b778c18a305790a298a454df129785930d30c398a384534a29a62c3038628e178da50df060986bc987465bb0a29a6304c38cc87891561d89115182382d88de9995e4c3a3232a1be634618ed32ad7987545cb44c8f)
(br 103
(k 9 15 0xb522d990a7122728618e10a519f3225893d0b2b3667cdb9b3565450b515931418aac93d3952916311d242a88d32e4df0c508b2cc314a704859350c14a7690d22a9cac613d21a908d099731aa2892a72cc89290d13924ab3a8a4648693922a66492ab224a9e9ca11922a4355910d1722f52117e4e5512642cc1724686b0a10c3264790b1b3a59c951ec1422fc5c9763f867c7f1de6cc1e35e59f376cb91683825c5d8f612a1ac7784645988d65c242264b53bc6294a4746c456458af2709166a85148a82c54522ab3852a426ccdf1aa23a354928ac8acbaa2b2e0935514788598a114e1be29cb9484d305d8c325c4f81213bc9114a4d4d522cc11791da312564a19352cc4348b1450949692da929792d4ac96530c179494b52ca4885156727a0cfbaaacaf2709ca0e6b6eac8868e14f437c354a51822e5215458b1bb36e19f22ce584e4b130d631cb336a884d44d5632a23dbd62da4d44d5630bd15a66d5104e51558c7895130c294628b516d4940b14a4c51866f9163f8c10912421522d44347910c11d72d210b493959ce59216bccd8f6a18336232db9bb564950b499547492a7a1aa2f45945a85aac25ca42698684c6b76342cd84e5150ca8b650cb324210d22a9e9211ed631b308692e16637ca94f490aa21256cc49426a8e9154f4372585a94847b12530cc110d1691a147486a7a16a1be5ca4269c4615964c4e4454c69995649e8c98b1485bb0664b15e59f65c8f)
(k 9 16 0x695a9362434e519d21a66cdb98b5441caa2a52182494396b695162c66d9d286b48a899926e1c124a6558b12564cf1b6e0ef382d49933320ef382ca84956d665e310d3326a4e098b7bdbb0c9b6a6642a2435d717ede8754de9995b5bb66d591a50d0bcaf08688a53bc9b98b38215134aeb859551382c99636dc332b68ccb4a1a60bd1bad08c599978d6d1653f5e10528b32c4b08df0bb9613246e8bd3f434cc38dd695b508eaf20d08e67d852b16304c90fd182699dedd824ab496570464d510b2b820d31de294b717e305632863986986f9252866886f9ba2b8ca9a90a89fa304bd09b2869281ccc91a61152ca649363426a46094ae0b16e5a420608e5ad29e837a60b966bd212b2c58d29430dd484acb2604849734c70b260c122cac845a42c583a5930d30c11c13a5bd0e961d8b43dd709b1de0a7484c393d72c61daf2fc33e5f8699512f23f80fd654bc8ca979362465cb67c2424a5951d2355b758c274698e930e0e90fd1d269b3e3f867c7498a354bf64c57090b2a2b4608ca8ad1d241c7f17e13622c6447088c93575472da11fc5bb269b8e59210eb9cb545951cb5e4c390d3a49093d191242f1b7ae0b7a6c4a893d0a89d23052172c5b5b733e61c6f1152d2362322caaa214d22a619ca09118626c5f1911791728692e698fe1516bccf8608a772cbf62e0f3665d89e8166479d2565930c99a661c0a29623a5cb6f439461c72b961ca34d452b25c5b35e59f10d24a61c564c398a1592c424aac86ea42f28272629b7332aca1ab6892858b9a0e94d5875c408a982ac8e56e4078b96598eb1824782cc609a120e3addb3d63aa21a354928e5705ff6cc3ac60bc658af2dd826c4bb266ccf184588a8e930c4d8d31fc5e49f44d97))))
(br 168
(br 135
(br 195
(k 7 12 0x3a24c56565c0d6594af1766e87e9651ba3547690d7941d2cb86f8c129c5d8d55b5a72b61a23a46aa1a9e85989b0b2baecb88694d1ba1ba6f94e9080d55b5a365c262cd96369c5d9ab0d1bce9c8558bb06e9221ba529aab2a5e20730c59880de50af72ce393636679441ddb2da72c3847490d5c59710d56d13)
(br 213
(k 8 17 0x16127a0dd2f464a5e04c96662da707296686a2611521ac18979131c24793d68c4bc8990d10d4849e83754515e3ce6cc5b5a762c62c59a0ed89a21311d24589b18323cc583949a9723a4b893d18b0acb4e9e93a3164d49e8c593d26ad391ee688a8d51312b64c8d38b90b944cc18e941db137c62cc28a293941c6441b723c25e6186294a44da77946f0565656458d0a739622c25c3588694ed39baed8b296e2e4568992b65647496531a0bb3a4dd5146453d0e92c2868b2a72e683a50d12f4e5a33b4254a293511565ce583948a8d51beac82c26aa1a5148a9d222a2c286a422b25852f77c2c2f3b1620e4c47cc5345651526cdcb8272cb093569d79)
(k 9 16 0x3625a40dd2ec559a33b427ab0986c18d78ed56c3044c8c309b1d2374d18c33b5e71a721a115694d88b9156b696568d2f0868dd68d212b21916cc21a9093d68cbb0b6b460c33746d49e86f56d2ca97822d0744da3694366226d1acac6b2e1976cce599b04349e9162eda30838df22c4b8bb6cc1166eb362b865d1327a4847090d01c272a0e2b26a8d1272eb9976cc4bd9b2accf1a518d6bd5b76c2c2594b6b0622a434b2860d6d2c2978a6823d835b4b0a26d19590d999e2ca5b5832b61154bc9e90d11532490b46688594d38d999ec58594479863a49ec16d39af332c189e98356c1729e8c526215630d8312127a67b460e12c25941a762de75b5831612da67870ab6d89be1a337a488b90e91492723a4a51491d2a28c19db316acaca1bd65cc288993d68cc58c29cd346c1ada064a8ac885c8e92b286ab6768c188a8acbced3868d2f2b229a6143153160d391592263a4768d10374e4bc61d2c19cb37d9156c60c14d3bd8339656daf1832b67486e4dd19ec5ac2cab6e2624f486860a4232a76cf98688dd4f45846ea4232a1d56346ebb61ba304648de98ad1a5ed380539a23d862916ebb6610d1c2f183bb4671c4849eb665599e1a237d5b0835d73626f5cd3e637a27a6fbc61f33bc5e4ca87cdd519e4a93d30daf0cc83d2c6b5e6c5f334ee6b8e37a6c49098d1d233a654bc8c69952b5d5195615b360d63)))
(br 147
(k 6 10 0x434608779aa2c231a3ecd511d1ca618ed2ca9c8d560cbf0c11ba1396350d5643b4434609869e82f230ce1244e908e90d2ca5e4990bd1ba3a4fb0c10c11ba6a8e93b521)
(br 151
(k 9 17 0x1651ca2b259472b1a5a41da4d8e531a0af3446acc3375450204689aa3245eaf21a2db9ab30e0c48d51d2b29225c43144c8cf08f30c11ede96d344eb06494e163274b896530cfd68c18a394649d6354b48648c33f5b909126217e53826d8b09b32a61cb334460c2647497e619ba8a87180d579d6d68d971ef0b194a1ba304bf6bc9886a89514a315696ac3ce1e761cfd1d6b685f86c4970c92a5992f24ea0e3746091579ca70d88ccaf24bb0638d6369c06abcebcb561920e334a354fb2f2d5ad231a2d21697a4ea9a32f262b56b08d88c51a219276995075bd215ae09995e5636f4192db8ca8d39ab3440eb69ce3a8a455990ca92e15e5fb82362655b758d91169192182d18624af1721c63ec2e4c3305d504b9921922e569182e08608609f60d2982324fb1dadb871b0ea48d59871923b4d88c998752461cd88c9704d183acb498931461cdd161325e92a43723246d08f3ac1a76dd49514d15951d0a28a5324534b48dd35417661d6d2c214d354a28c39a31ba8a8d18dd2956369c23a6a8a707f1892bc4b9a223a2f47e9f614a1aa4086785b8bb6dcef2620c91cc973b5bd0664c49a2067b1a26cd517abc8a29850a525cdb9dab1b220a5354304e314e22a05791e304951892951d17a68818225c5592a8e9f61d6122c998514a14a779310c91762f4678c11aa564488a525ced59521)
(k 9 14 0x6a9ca868535e76d40d51be9091372d7112122a22a70ad20a49be908e15844344354d0534c51ca3f47f44c908e91c2183534709a23ecaf0a529a3943553d1c214a3151537d691851ba3ac314fb1833443162b2d1a323228a8294fd1da909beb287081cabc8dd44c1167e8dd484af18ab0b563ce0d31867487497e3f85d8e908ab6a7188a9211d2c1822cd50c33a4bf2bc564c1830d83454df58c1da14a6fa42564454e90af11537cd10748fd454868698c91ba35474a42b18908c1a32b08c1868dab0ad186c18649bd1c2349be2427d8ac89ea2a22a9086fa2668ad2db86c46c4ca92e68d1d1451aa60c56c274608af1bed58bc99360d1d30e5f837470b0e1451a330e2751538462cdd30c60c38569183262b19872b61d60e1454728b95a5ab37c0b32fc67952304ed4f468cb483824c9ba5e545564186a28d513d2b260c61b461862bc5d9b5374e90d119e13a30456cb92ca4e4acb1a0c130c728394c122a6f8d15a434ead8cb8cf396c98274c30e93b427430caf0d125d796ad4544d07))))
(br 162
(br 177
(k 9 15 0x568fd2ee3a4c68c68a1ab2878568fd47416d2044b8ef2443bca54840cf1aa4b8df59c5f8e90ef1d23752105f98d59c0e359cc8aee8c9211d2f49f60e93147e89e8779435650f0fd4745b4748e5a861aa4e4749de9086346ea7a08b29c598458c341c479622321bad991931a4a83f4ceb66464b11d287b060d3b82838bf56cdf1f6e687e8e90fd34a70474850ce096260cbb8dd1d2b4a1e13637450d294741da2d46ea8619e77a4217e1832b66a82c49750cd106e9fa61859c2ce6e8b3b1a4a83746a8ad59cce962c19be8cb621c131a698e09de50c3822549eb4a2b47482ce839625dcfd2864d5290e31aa60c0df1facc8dd342b39596f429c1865dc6eaceadb4e0ad1be355672eec8a321aa3a4354e08e93bc8c86a5d735e69d4348418a3451524250cbb9354e59504c8c1b4e879211a715b33e4c8e08bf2b51d0c319e0e0bd2d286a9de464bf00973555b4648aace72c9508eb6212e132e0867a86464d54858d1b31d735e379ab083b666ad59396137356f19d7396396c68454ad8e978cd59cb69d990e90e9242eb831472a0e3547797e0d52ec354d3b5697b824d8368116cfa0e1d7755b31b3356a1834ced18a0e156c679aae0a1e1c119e6aa421be4e415e4b87894a6aa32588464d520e083bd27544a8cf97eb386ec619ff33eea9993a5a50a517e15eb38f2a4217e34c778fb18674874a0ee082eda750d770679aa37c1f4e94d579)
(br 213
(br 188
(k 8 17 0x354ac8e0ad20b71fc354928e51e318a232ea9b34e4970b524a30caf59c0bb5b4d9ace595071c12da5c43be7056d1c223261820eea9bd6cd9f07559d6cc9759c3a2354c89a17543945a4d51d279dc15948b1c11192da2bd671de2ce8397e2b2938355d53321d2939cb56c382b28a6ab20c56cce09a509cb4a6199f59c19e77862b4a2ceb697e0e0a26b68769a11aa0d5264548ad18ae0aca19329ae0ab23c681c2da7246a9b31628399e2c4d0a4a354a698aef95e1bd342628e167d6722c326aca4e2ce724ea83846a8e922683834c6abfe78d039a759dc10c51c14952756de506ab22057b8250dd11c569c1a66f470b820ad1c23544bb827151978d670e29aa50d596340c556c76b8265c64ccbb761d272d2133e09776c186d79a77cc30c708c51a615a57897704382ffadab3aee34e20e3a422c61a26b287491356d35)
(k 9 18 0x12168539594ad97106e93918a3a4b8b7a56ca6ab21390bb9fa5c49c98667d671395945dd5b0e913228659c6294d6340b317e25cd51b416634c4b9aa78899097314b1074a4e314dd565db1272ee69c15a30d190af12ebb99f1191fa232354838fd2864b84649915a3546494307ea326195e6eace1cd1ba5b53916725e2da898a1b5e68841cef2ee3249a96919d4e4c3595b104bc6347f2745f86e8cf22c6947e9432421aa5dd197a450c708d512112e6e9776c56705a9162bc72ab22d2684e08ef0e9242578e51692324e474959315653ec19349d591592d2ad817633db367c0b7294e09162da192528cf30c7f03f8cf76c971d136657ace17e3c26655910726e1aa324791e2102355c10bf3942864a8ad345bd2722d49b0396a6b7ae0962b496d01ec678fe67c56c4592e618b48c93222d49c87e8b760cd995e0d99c122cad95e15b3f45a49cada61962b3bca0a1a724a438ed09993821e33446a8bf6451959d8d03149c8d11fc2d24a5f30f498a3985b5692d49c95e162464e50eb15e67cbf1191a1332b68b4b8252ace0e0986b38b3a523a55b5dd25))
(k 9 14 0x24a1c1594adb6265406f375b11f615b674d0a4ab483f4d9ad20e138d6767c2f2ad8619255a4c6a4e1792c4bb8ad9596342caf0b4a1155e426c748fd774d99621cb5e5775a462c2f2cd87099137cb16cccf0d51d23f4e359d9f17924a1652d2dd99f25c1d2dd83a5a57cd5b49c67cc69bb19f1b333a6b5592c465cad9353a42cacb95b44c67c5651505aaf2564b29760a7594ac8ad1de67847858a4e0ed3547e8e93bd5b7cd9334c1ba5ddb109e95b366ce8d8925685b7044ddb362b297729a21e69d5b0384df1aa8cacec686c4a4aca56d13362494c19ad382b48dbab21972f2b2b963064bc1f65e4d529a4e492907564ef64c7541bad98cf59c07b4948386ea32362494fd77431433cc1a7216270b66b499767ce50bc91356c382d98c8ab6c6959097b4266d691672ca56c342ad96532eed81d244d5b705950ed8c1959735651be4e45686f9868cace1254645494956d8d1830ad4bc4ab423825b5677a4b12ee929cd5a5b713924211960c0c92d5493a55b03ed395945e55b6340bcb069c8e930c5a8fb15930a92ad2938e68cbbb66c4c68748a48e923d5b29a5c40acbaabcaca5c4226565c10d123d5b25c24a3a5c12ca5b41d24955960c2d4688588e92b276ab67783625e5131d2b2b96c983624946ebba6943edb36849487a5252f2c185c47db06634cb86a9970629be3558331a36660cc9962bcab20838b32c46eb662723365e5190928cab421aa4e456af2588dd6cccf1191fa0e93847e8d52bc634d338d6767dbd0c193d73437c6a92f1d260d790b131a1a938e795dd60cbb806a96267a32cdb3eb381694952760c32ec998326c3b43559532e5898d564252628e92f23bc0f2a4a7e9a50d50e10af2c4df24a8cace059cacb822d59578c69437cb3bc66ec89b4e83b6e0fd1d2ca9b10d29be3bd932f20c51d22ec344cb8df23de32eeeda1e1d23540c360c5f9a11832b269c9d26cc69774952756d99)))
(br 156
(k 9 16 0x74a6acf98331a0fb1c27ead217e32e748cb9930ed6cd2f0f08cbb7a37a4c58d30e76a42b28d58628d564c7286f9a32c639449c6dc6a8d321e41d932c676aca1933ac989621aa6eb5665cc686cccbb7ae68cb8264374af6ad27093b56332cb98d76c58c6ab9a7d8485971ab14a16a67cdd047b3e664eb49cc6b462da60cc6816a394395932cc75b06939976550d16313a31265c6656d2d45b4c699765459cdf0cf1ba634fb45424e65ceb24204b9ca6ac698c11d64852764c37a6ad272ce3bcc499767c68cce866cdcb561b967db3312b38db99330668d275a52556435686843d652c674835452ac6908242d5b263acc6892ad21da6550f5641255a46d4e3b1a61dab0355b53f46d4295a11b11bad5a1ab1acea1817697843d7964d6d0688d1b4a628bc9ca0d5b6e34c6ad8723d151ab1a237c7d9aab4818ad29a30314a719534661b426acfd0b694a3552106dd6d34aca8719ab68d154bc83ac618d33ed58485a11196ac435b70644fd2d2d58d5b1aed9f60588dd684e30da99f12e718c699f2421aa3c5691a56e6076ad8708a8c52dad587191967d7959d4d)
(br 180
(k 9 18 0x5e41671626fa2a47461cfd4c41c25886f82d4b159cfd17918759d1d4a40b935449cc318937db1083b7637c93b0e9e8382dbb060b13f4c48c49aa186624f10df34a4783248eb4a2c4475892d56702c4b3304d28599a51825a836ef29c7332608618d519211e30cc16f58306ecf1182de8b53a52749416a9e82c6664d5b826a8e94542327293d12922a8392768c454fb0b28da1a21c12ce369aa1896ac589a32f5bd0af12211a52877858b3e68c705651b466490867cd51a32946d0e6b3e79449da32f5bd3048a84ddab34660c67cd18664d18b16dd832b60d537c9b9a36adbd3941ca5c4394758d167cc50d595e794d1b1237266cce98b6ad673ce60cd19935b41b36dc62b56778d18af0579c656cc115b33664cd349cb5495590fd0c396a37c70a7a02d4debce1b92d4deaced59a34955906fa7a4642b293a4ab2a860dd594484183355212943ec6f987324709fa05ab0e37da90d55b470a7a05b9b30c19653ed277ccc12f20fd484bc8cf99b3665e52f1bede87d93d3063066849eb4616a385796641aa4bce32b6c3a3aa4837c6aa4206930478a4a34227ad19a50d19a56dd8330e38d6d1251251ca528d598d3466aab21592e260cbc8294d0971162c19132b2da9a531437c788d11826a837cd5484728d086a850ca5254694d097af487a4d1b061cb186368b117ad5b8207494a355ab1a63042b4d13c4324608d30694a19896acc195e1a662491354356b68d5a864647794a9085f8558f12c4356ac9aa72a4ade84959f1190c18acb568c8a522a6f8fb0c137a92a6e61c0d598737cd54543c4c1a4a8393e0b314a2b4df1a246413d2b235b56316c18e08d10d5394b106a96218959d8d61cbc82c4df13623c538d10df1760d16acaf1ca9b8e368d153854d)
(k 9 14 0x356524a731238c3248c85798b29ccd8d09890d796d3043550d2bce359d4d1971fa354614e35940ed3545654324ab28769251fa5e55b1951ba3547d821a729d63755908e93d21aca979072a7a1ab3c42c4e56b52556d610e31aa24a3a4394c6a7aadb0e9385f837c8a97e0fd4a498962252454e95941623a4fd0fd2f22fd1d0789d29aac211537c6bc868e958494a7a0675270cf3bcd5484728938d9b1a9e819e1da93a426a8f11d2868bc835474a1e699a303a579346708c110d1826345e437d9f1f66a86acc1b3e7498ad9835460ace8c841da31f6060b7669c83b1abcb128aab223213131297a3a4d41592652926a464e511d0ed16a344728d54f49a9e21670d29994bd295b49a9fa0dd6d4132c48579aaac8374b50678a5264748dd65433c6e9aa9ea42a18d29351873468786250d2b2728d29351d619559d190ed30e879e225e30e74991306186324342c3b123a46ac978e9306d2a1a18331a588618254c3654c3ace8c9fa19114e588cface19f10d4bda31f62ce56d876241f6ea9a30fb624ca88699521ee0ab28a81fa5e8c936a3bce5a86ca9892541b550c7e89b1de768a189b3123bcd1354192654a70c919e7d867d19372122c49a28a83f4c91ba3bc33c50c7e9aa7684b9891de7d9870c192e3bcd12952153563))))))
(br 151
(br 171
(br 103
(k 9 16 0xc9ac66642d4568569623956717e1422b4728478e52c59714522a2c265d1d18b5949c830c5988f6bc23c53b2ebd8635970a115a23ac685e8e5585af1fd5116108eb361bec48c36bc7545a4c4b5e11e645b71af6c4cab1611d3eccab2e07b29c5644e4c88dd32e635db3b41ca539b73160df6d4c491d22a478bf3f62ccc36bc455676c42ce64ce198b75c565b70b365d955ec372375b10e52a237a5edcd1ba24a664b165c1626082f5631825a8395951ba1f6394ca962cb83051d24a3741caca8c108f182d89252c5676dd6d23432259cd7af667c6e98d0dd21a31a59d1d0b090d28a3752108b08b3dca88a70cbaca294c1475e93ec6bc312d7b1623acf84e4a2b1a2c5975e459cbd88b08b2ce1675948a902f086bd5101edaf17c5f8a75ecc30dd13d22a4346e91d6bc1bab3b6ec48d7b3ed88c58458b31868e88a8868ed23a22c9733e4786656732e17b30d51264434ad654a90830bc906cb8a70a51ca868264a68c11aa18258c7bb1abc8a695905891e4346a886ab2132354816e430cdd07b9325349cb1acaa2a16a5a46bcc5aa22e2a28dd18116a5445445ab2a5e5611611525e4869716351d11516a0c6b82b2971304252b39ca3dd2531408f30c30d613b45282d4c105a4bcb82664b8982c68608e504a847aca608e562cc305a9822d2728b28e518b5a58d2c248a4a1850b55b59908f14e3c5630a75441aa2d57906a95122d8b63454561474ef)
(br 113
(k 7 9 0x16113a8a925304455510d50fb172609fa11ec48ad344609528691530e2d410e8687f3b42ca5a4fd1de92976534598c12d49290d6345907311e2d9a21fa3bcc10a918259962182b096e1da59ca886095166c44c182a893218b2dc5b48f2d42dd2561c244c496d2a27d97e1612445a89d0489fa2a2898244ad1de9284f58d454c10b1125584c905f8fd15a30491374a7)
(br 123
(k 8 14 0x528be5a85ed2522a688455af17b33614a162295156bc6f3140d623411626422ca529a2f9366a8dd125136021a475b35e45ecb8a4a418bc98726daf1bcc52ec478a88454a50c107d9792a4a8ac28e9922f409b29460823cad5b52504098b2f22649b45453426d15434d102f464b528a860a3a434dd06e94d4e42d25e54d182079514b494a9284c8b110208d102264df26c0f6204df1326341163043f2c4bc94a8a85a4a522a132584b48c13743ecb4840b2a4945a5791ed1d314a70475932943364d8b145418a3254d0a69394348e8b4a4a5284e94e37c9298a1366a89c9a232515090969272528c68628df1aa4d8b1454816d466c24486a9a162162488e5294ad1821211824559704557b6cc4748ab160a54348a91d64ddf062936316475b1064a3a434fb30e5e5af624b7)
(br 93
(k 9 13 0x2c2564a68534b4acee182e497053af62e4c162c62d150ad1722c432665d510ed3f4870ad12e2cc17ec5b1a2c42d2d989c8992349b61c31a585510a53f45b8c39971512da1512fc8d64c11a5e5151df18762d696cc9b22cd5187097166d88cca4a929872a2a29510fd25d851872ccb9027497614a684c966308c99871870fd1aaa8b16b483f4b5594a89853b46a95123ac38608eb3b52130e5c4514b6b329291a1e218726cd55a40f2c29632a25a41fa4b9365cb7224a30e2427692523461cbc8c38c1495692c44846145946a8b56c4bca3a05aad2dea4a43561324754c398518716d3b5291952e232ea8a8a0b4aa2635872c20c696ab48eb04ca52544b0966ca80ba54b825c57947426e5ecd98d51792d25646a9396342046ab72caa2a16129aca8c497917b1b3172b3a7259494b0e16d139614a691526cc696158c72a1a14a169704bd97161c2b21e4c092918b5a460b8222a86b7a2d2534564949973ac166304992d2204b93952531414ebd89b06aa2a47486b0e09b3a4538b09712d2564b565431a242474ca985544cb8c221a48448486a724693d3b4dd)
(br 83
(br 253
(k 8 14 0xc52746f8e51250b29fa648df086a72514c525c34412567cc393622cdf1ca0c58c56cd8733e4bad218a1215949c9f62524e4e50b131a2522e4e54f424a728474768fd3ed21272c281ccc31253bc18b754b3b0e67db35a4c10d29b12f263477dbd1a561dbb0728c119261d7b10d58c30d5927262486979344614c509b1fa5e8c925da70b1b0acfa9a0a916e688294c294d23ac38b4a4a628608a913a394c308d1022dc608de96330e64869ccb98ac68d3997061db3294972c48b1a732e67cbd88d09d30a5ed870cfaf261d6326d15060b2e30e1827d90609d2647e8c130c30e4356326cdd)
(k 9 15 0xceb2a34292bbe15a2f2dd85e5652720ac9393956d2f2544c577d930a88bd9516547d9256146156166c2a2b69a12c2614e090d151676031cd0a567459bd6bd9790435b51515e5df64c29a2daca979332ddac6d385e4c50e0aca7e8704c56cc5348a9b30182d9a4a454c52c46eada1666cc6cc9b1a92a230a9c9baf5b0e33261c728b29393044f43049093d2ccb11360b526c274a898a24a2d4a889d3242c42723950d3143b4868b5162689662ca1729087d9b931a92982c985649cbc628a38678d131871ca8691d3140c1734c3a42514a8992c28a898715919227ac38c38e5654b108e9250c1564c509e962474d1192dc822c608e53158d45451409d265954542a27ea424744e456499434dd65c37462ccdaa20ef4948e9820c168464ccf99773464ccf9975e4534d086089d31432e13abc98ac68dd29422a544b49251695e4c50b096958c5855113a648c2892ad267ccb8fb3051d05451d304b4866cd399f61466d695843265a4c5634b91ec16e374c10fd11d3043523990d2a4c90172294df73459472872af6545b124a4682445b2dc1ba488b92a4d10c69b333e1385303e8810f22b86f092af667cd38d623c430f63524e465d7924a31666d690272e47d8e6629663121ba5840e65b8ef304454564b096d494e52a2c58494949ca1caebaf6159272c29150b11ba2427d8305991ca92bdecb8c29511971de2e4c1092b2e684a691509762ce5072b423748aac6d398614a5a42c24697919b32e4e4fb0a56649d0455a733e6290d3621725a57958c27469c38269cc92d214a5cb16169294c537c04e99246b165a45cb621a762cc99972d230a5a4b95e41bac99973ed5126dd3))
(k 9 14 0x4745f11ed786f99b59c7b0d134e3149b02f46289ea2a0e65e4c894ad79365f814accb0a3625e44f4728bca2ad3ac61251372ce634e55348a84f4788e55344f472a2a14523aa88b9189394ccbf6d7af62c25e40a517c4bb6ea88db85348ab6e67cb08be25ce562cc30de987314588315d33c64d83948b13613a61cc51aa52832a25c8b30e5884b9870b513a628d126d150b13ac6083be7bc705b322c2ce6153961c514949ca1323b45e51d187455513142a46ccf19168e8bd22a4b93622a5891e3741ca275933421ca544dd22a4c9a227213911a5448b39424258915139634544dd27414a9c84598726c7284d91a5a9aa1293945649c95137a688655392524f5871151452a2304c51a235404598a545bd6cd955e408b3145a8dd1ca16a394d54e40b54346e9a2152648c148474ca88a28c12a2c9a3a7d8865987289b11e1ca5884b8b11ca528655511ca8a811a9293d23acc98d1ba2ca4e4949ca1213ec92b7a61c3946649e8e57ec3324789b78c09b54447bc6ca9875ec4330d97))))))
(br 179
(br 162
(br 97
(k 8 14 0xc914d064b565e525272628344648688c927472a4a24aa0af60695bd60dc30bb306395b70e533241da75b42d28e8598628e55a42bcc9494fd1390e5654928768e52a41cabd9972dc2e437a535ab5e4ac9393158d0534678eb1fc16e2845ca4a272535a925dab0cf12560ccb86799770c60ccbb320eb69c7f12e628bc99565c097494c929a7eb564585ed1d58c17b2b415a2ccbda4a7e9973241974a4a695965429ad5af219770cbd8c914d6ad25314af1b116d059a52264ad059a525644c98a12e2544c972929cadc8ca94124a0eb2dc494c56ac495c30ce8e929aca94104eb561ab674af1ca92af619969c192929b116934e65dbd125394ccb8616934ede9b1125394ccb6e58d6d0c28b4b7a185325ab0dd8b35a4c29ca929fa588b496304cb2a4e57b0b89596549c98a3f4dd)
(k 9 16 0x1635e49298a3445d85eca71a229a628928bb192505b72bc3945c8152295ab5e4ac93931450c4e4c53558d11d11a2e409530ad5a4a6485357908d1faca8948c90fd29ad58ac9ca9298a2726ab72332394b185a45cada4f4d135618a35468833cdb9a75ecdf1faca9410c55e42bc7e82bd7b6f422c2dc6295e3247eb56929620df6f4b19ab16908d18aacb2a3eca09ba0d12bc0c522d950b7505130df06f8ab3148b0b49f66546ad791bc6ea3a0c560ccb97b05d9fad58bc929172c685343956914a628664af14a64841ca69692bcd11bc4a4bc82ec7906494a45b56172729629295a22a6acc69794947d8cbb2a6285899734432e5899e0b6b06b498d141074d255a46794ebd860db358c5a441db919e19e1fa539621e53f433a53af6695d71c5376cbb56578dd0495a1306b498d11d19eb18598cf0fe60cd3af66f819735692995314314cf059ad26ab721971faca9411a11ab5a5252c433c60ccb96632a5d9badb841da70fb36233c58b861a22fdab09294e07ea4ac598370c5e47d8675793626546ea8632a374fd17917b14a929390f49953146a8dd3f5d76acaf1df0a769c34e5387e8c560c60cbd99ee19be0b13447281becaaf64681296757b34a705951ab07b20e33d29494c5062b7224a588dd3f5b71ac1ba5d8b70c50c914a378cf1250bf19e2ed071d65898d1fc634045a0e2946f31ad5af20c9172dc8dd3eca083144c8c91bc4a58d494af0474ab15e2cdd30db97b654a097931ac18578e533cdf2b45e49288e8bc95e6282dcaf34437acb84c9593141a44c8b93558d0929ca2e415a929921be5e47d8409ad129395253142dccb9aadc8bc869d9505395e92af63620bd95e929416dd6d12512569d4306fa2a1ca325253f4344568c51fa504315790234628a629caf0c93f52565cb10c19fa6aca184c94318a3f5951f6504dd25de1))
(k 9 15 0x18731ade84e8e518213a302729996555902f4e54948e816d2d4d54541a2324b5037caf204508c13940b91aa6fb5604bb5633cdf394186d5982dc866cce9ca304675ab2c52556437a17615ad59831860b730c7330430c56589286306b685b4ac95e1952c4912b260cca91a254c35ec3545885b9ab2f5bd395251ab1ca61cc48729ab32a30e3957b2c51553569033d2522a24a3546e8768db8d59972bd256f437aca9ab1828aaf60305430b12ddab49569564c38132869923421fa192a1b565381ba869fac18264549223122ccaf38c49436e9295e1866546a8929820e965432adba4a57b7a2b21bd324acb6a39265465492b7224a2dd5930dab0d5983685875ec60c15ea18fd6ac50cc496d0a1b56caba61953f4694354608bd50cb6a4ade862cc11832bc0d56acaf65460d875ed6953521033d0d5ec31a18a61b7a41c32ec6a623ec2dd41564c38628e534a3625e59b1a56ac694c4b1a06aa425b8e18bb1c6395891690af4856d0694dd36ac18395837147185e88698a5386c4dcb6a10d3142dc5d9aa11e618868d511e38da56a4162628bd4c5ab3f5870b6b62052bcad58e550460ce896d61d7b535390d9862579454c508a9a76557b0fd0fd1aa9093d0d518a0bb1c6c39791c45e4c69ab27a52a3a3566bc6e987071b0e98a1aa18ca89c8f1312d8872832461b42c39953f4374ca98706dcd3af619e34543654c492a1876d43f59529450c61cfd12e6aa4219d60c538db97b1fa69d9517b0bd6d46f4bdb0ec6a2aa683f4b5030db735e1ab4e54d1babd833d611bad88648d50c30e52ecc18785a96acdd3f50d50563))
(br 177
(br 211
(k 9 15 0xbd605155444854528235e1ca21e4d8879456e5511de115182538878c11ca1591d230d7b1d68aaa23bda34f41be8a9651213bc4546a995115362355c10a93521ba35595262a08649c1514fd09b0d123c538b306f94a988a28d10d50991d2a29313b4caa4230c59931165624991cd36268cb91a32626499547437474826cd168c6fa2aa8b220694c49c1454c51deac8c987045da0e77a8a1aa31435448475b4617a324a29368a8d28d522a1363adc13320a5645af1213623ada3475515e42527e886a722f23244c4b90a717e718909ee2ca3143325e51d64c23c37cbf0c529d1574c36a30c8a8e51be5988798a33298b8ea8819522a618ef6a4c49521b50a51951ca58986625154e448414e30de91a28a992a686f8e0af22b4674bc83187f29c31453921179455d330c77a8ab685041aaa8a7a878a6a421ba34a3954d4342f65e47598a6551d58416ac68544a51ca688e30605b56bce3861daf0ee8e8ef0528d53b45aa4223a61c1fced16107f12e2c262a525a94141cbb061db56bc2f25049730e839c70b299519cc39c65987e89896a1fad287eaca51414524252b260a5484a2a9a23a514294e541cd110d18915a2647e94a6e89883c8b5152604514b94a4122728949fa868bd8b50bcb3aa28529fa8e98a13143c9084c4a5474c129d43)
(br 219
(k 8 13 0x2f62d53d0bb3f4628628bd96d15a67a8a30a15230452aca654ed0ed3f5510ed030cdd192c292a06e8fd645950dd0cf3b4c3b0a5285447789b3b42a2c89a26aa9a1a22a25b4dd06a8e93bc6557b0d519e6a452b2219eb69daa2a42159262c299d18319d71c9bb2218664423ccf3560cf30c1dc7199e314d593d23cb556431247826d7b37c33cc3545a31c12c4a88e92b2c28a6ada185544a695919d4f5ab0a89d22da0d517a7eaa29c959645950594bb0df3dc718bd982a8b0e8a82526f8ce8dd654d8b0a2f6c8833ced1be3445b464961312388c89a322c1a2ce8f49a35b4c48324c4b9a68d91295514741395ecd58d5b126886bd7b2da768fd05d99519f2f667b420ca9a54e464ada2f6b08d8b22c18bdb5661833d7b2da3c42a4e50dd0b28b5324594dd1b5355913f5410d5b4634667cc518522a3dd7b5650d)
(k 9 15 0x6acc6a9a4548e8346aca2a4d8ac8df60c5d8a71be4d843483b22675953622723954108a91d67414d22aeb84549979ca726e86b4614d11511e3055929c22a5e99528a32a14e4dab28393774d7b029ce3b0a9c98d0a73666acc4a72305a31be14e182d2868ccf62579454272c2a9a1b332ac281ef03b766cd79514c50454b16440de58b0a0868d56ada30a75ec1864c5b11da3524c5a310d654195435ab2f58553436a684c68d532a1ba355ab645413f45143a431a67a9a768fd18d474ef04c46e9523f50d0fd1bb1fac1a1e3121425e45c8629792725588a9c636209b18a8a91d29cf768c68cb686751d3dc9cb8ea88dd97b10d2f6d1810d6d4a7372d183f50d242545c7376c28dc9b527a0e4992192b8b06dd8d18e31317ec8698371d6d5344a49890d0399921222745a98ada8315b539411a4f5a507e89d16a6484c4fd315b510d25272bf60fd314674e3a3a3661ba635c7434bb0d516a1ba3051d06aa423f45a8dd31a869c61c709929d0d3dd4361c6c4ca867c7e9c137cbd8cf8648d51bad29c16c4d09993526e5b305a58330cfd382cab0a3621be7e97b64463431a4d9c10c999f754c69c16ccc50a519e474ef5e46941ca548f10a50b51aa654d0b227ea1a1fa5ec11e2ccc69fa5ed8319e878ef50431460c37cf71761ca35475da118a61c9108a9b5644c294a0f1322636070f3b9a6c4c3b0661af60e367c6d4a299530c352768df1861be98b0a7e833cca9da77a9a0d118639462b466ac30a644b097930d8317b33c5e4ca86e8fd0c92f276b9a13132a769451873f499484356644d11be19e4c8d1868d91764514ca8bd19534652b3a6185e46e93217a324c31be98a2a33a5e4355610c3075b463f9871be18637cc3b065f8cc9693222d268c18a4cb1abc94a8eaa20274c916a37c7311e5b8ab04849768c1823942945c9e2635a32accf1ee2ec4c4e350daf)))
(br 189
(br 172
(br 219
(k 8 14 0x5348a95115134418538290b46314534d13dc1da495d90508614c993633d0d4842ac26c304ab2d51568c346655850d1b7a22a39424af09bd2a2395fb615c510d24a454395e3764c365c30c374b48eb2bc244578728af2cc4199e16e33c578a68dd1a31be8a9367b815e4699e22a7b86e46acdd2345b8a89d2ca8a890d5045a58b322624b08da8d526cbb08314d0d537c9b1822ecf74945f0c4a9a18a4348a98635634630cc133c3448a8c13b622ad19ee4782acdd11e3266f411e26cb5455a31e330d9777c5146e85449d45445467b4628a6881864ea8a176a89da13a3948a811a2c4c11ca5dad292a0e18214d38219e64d8b3b521282185274d5832461b0a64d2105d98239569494ef)
(k 9 16 0x6addf08ab56d18729a31a309b454f70dab46504614b49151cd29cd1b56346326929eeebb163560d1b0ad5a723560dd18a4d9ee13272a2a868395b536632a6e96109c99968c3b2da9a32c2928c29a365449429a90b467785a58b0d1a2ac2961314121494af0a73dc326929211a31bd33292a2a4e8c99693449b75c0ed41c356508c5072a728694ec2949086a42b0bcee988a812e599aa768c9a8230436ac988abb2588688e92820ee25ced3745040c541cb715e32686a7249437ae28868cf24ac9a4216e3246282ad9f09c98a434972d51568c45428a455d92641da909153041ba598ca8d11da628578e54353919320e32690826cc54552529c22a4346e8e5614272654728908e549470c86886bc2395a36144342d4e91ca304315256f5c506e9bd514609150c509916e599ca282454d1aa2ec986cb86f49d1153041666f8c294d26460830da3454e50d4a8a484a88454c1115395c104c8c1485430e5435e71df06aa42e6941121060b0a62d1549430a4f4395b57ac5b4b0bbef397603bdcd282e090d61429a37c6086fa2a53b16d581824b8ee3742a2da872bb24348a8dd2646a8c125cb314124a5586088a93ad18274990868e564c24a4e8e541c315151fc2746e8b522a39464cde9a2878c107290d16626d93125132648c111514564c6088990d4e4c51ba4b94e0ce18a484e08c2b161ca8692e11e62c8688a936878628eb1d20c5395151fcc365c0a7535450ca9761ba538609721a237c608dd1562eca5484316558bb0a711e314a509298a35429cdf26d153dda7))
(br 176
(k 8 14 0x37a494435ab53437c62ce9a4a6a431692a82b49391830c6a3a494c10c11b51866254d6ac1aa474df24a7b816e2ecab1aa684df2445c82cc31497352d08c5254469ca61a4a475692722420cf68cd886ab868eaa2d786ac72a8211d37c37a2f4689822da244c58b33952502f4b51ca928d5505690609da0dd62c6ab4630a63468cd5026dab324b4a4aa6a420e530cc2863472b164f4df0bd23a635b10b93025b4de818660b5e41c6ea3ad1aa2db8729ab0e50e54f43446f8c51aa8eaa23dc544545850c11d237cd88d5346495bd18524a3554d485a7)
(br 178
(k 8 15 0x768cf1ba3946a8a091d19d61d690d50d561c5b469c67999382529da0a7324664c39a28ea422824a4304cca4a3dd430ef8b49496bcf709cb5e7289c8e51a73b264cd78599caed9da1baa0a8a2863b26182e4bb2723043049c8e930c12e6ebb618a50c74b4676889a821ab62c674b68dc8a49b925c72939734ed36223a1869b88a9928e89917262462cc91d2355210c51d26fb461d63754169c0c945462d1d68c1ca2e48eb466886ac7b826cf7356e6b16354df09723a23a62c11a25d45172648a498b204c33b430d416bc6748e890864a3ad183726251d1ca1866251568cd10578a51723a4454749360d119e2e4ab11526da3166c584549b354df0b689114a90823d494745c9da1aa395416dc32434e6aa422425c8c2915172e885a4d38c962d1d0e0b0a4556d61d51)
(k 9 18 0x6d515306d189c9b970c324a4860d874e5a70c9023ca53b46ea9203047297af098760d396dc22ad588eb463466746751518776447593282cb8274d10b90cf2946291537c779410474a56d46048ea2a18b37d4530daf03249c9ba6e5c33166cc60c7bb463266f46f4dd1bd2f5971070cf172648ce8294df64d4906454d326e98cf33a4553914d1ca514de8618df455b96dc392629870648f39025382e44e8e529db517e14a304a69de6889089b17e76868cdcb0614e7b9be5040c568c59bce3823627046f5b97ad831e737a5059730da75b5510f7186356e982c4d114a9e892876cdf24a728282fd97637cf76bc24a2f5ab0b114a3553d67c35ef2b0e1b73dc0deba692b3e0294c114e14a7ba4acfbae61da11af125294c3a7a1453245e8a526cdc9cd494ca828a4da4a395411b73ae37c6dcf7986d78d894108318626e30c9b04dbcae9a4acf8929151fa35430c5f9e2c3b56c5814524aef88f78460ce998b304354e506891e15a6f9ee61db75b467c3dd870d550414ad794132a32a39587684704c394132ac1a9218b1aaca8ce8a688114d6e59530c674d89db32a31623ace9b132aef9be1aa3946ea82075d1d362d58f762d8708e98361c688679c1145316379be505af54569))))
(k 5 9 0x3147bb6a1c60e31ca538bb69c7badaa887294d1aa15e728dd29c6a8e31cc9286a8529a9494729ee2d569)))))
(br 135
(br 171
(br 103
(k 8 12 0x28a2b445434db737c6094e33230434483166d7866460a6a2a45e4e141c336728c12a24558b37c1a650d9b2f61a6c593208ab166f862cdf655b717b0bb182a185458b3265ec598c5b2adba0e1db64c81c6e8b170c2ba9c8c10599aa8ab76cbab20d362c34c99182316db83046aaf2654454868122419166a8c12c46eb2e1be344434b908b20c544294d11452e46b0439aa1166f966d7a421b762cbd8b918605ca865ed9b1cd2f6c58654bd8d362db729c386bd9950c3172544b48768699511726fb9a6558b6bc3745459565d3d)
(br 173
(k 8 12 0x345c119565d450d7b3665d5d0ae97234c6bd9b37c545af32e5d8d31e22d4624ca84e8bb5741c126d87544cba2a1fa5941923846996a59462aba9486e46eb823c41666eb3636e6bd770deaba3b434dbb65d453a43b63a54525216634d950d28b316294aba1ca43416e86aa21366955d61c39486875d79023dc1304729bea6834cdf09d5e4cba8a1af1c33149b07b22a5b8628b70b723cb30694cb9c12cd2928a69abac997744c76cca8dd9971bb16d2a2e195a6bc594136664df70d891512d216a5c9951651723c4868c48b71a65ab02e5b0e0a5136688609a60ed34c65cc49a261cb366d3d)
(br 93
(k 8 14 0xc962ccbb7a31665d271992e42d4166868caa2a193315455e45144e4a2a4e0a890ed3972768615872f61074a46e91562ccbaba2ba2a234c6a8c12e493a8a574cb9b72f65dca88599a6cab220de8d64585e5873665ec4a48a8bca8ac58949516bc5f09b10e838a68839932eea29deeb9d241e0b95e5d30dab2a574bc8c177c32a22abcaa25758b060b7a41cc58caa2a534664c2ba6bd85759336e76c12e869451bd6546f5792bae1b2eac84348a8e965404eb164d9d2ae8c104d9d2304ed0768379d2598c134c684a89971826e85e4cbb7a544bb83662f8a8b5e65d8b22cd548454430461b621ba35e69b2a0b2b5e72d8b0b4aca5b5b316d70d870c393a1da61cd514d35e69af665d3d)
(k 9 15 0xb493629a455af0649363166bccd9862f8314c323c2262e4649364f5070615452725349e9862dc4f4d30bb986ed9da22a11526c26c5c9926f823c970bd27a3954d09913a23d1530c69b620b48e577d8b35e04ea8a534729be34d931071cabbaf20d7979182e188a8dd5642753d1151823752130c4d8d30575e330ecd9cb2cc32a6653d30e48461d711a530e6342cc3ac838b3514b15e44e4bc8c2b3234c6646e8b308a9321166a962ac86e9d21aa61c2ccdd1a690abadd82746703150715c8b18204e8ae838c125c3f818a4d93a304b71a61952ba458e59b361cb344d970e0ac634c58c699723042dc60b9a7585e5c1454a688699d15d50ce9b363be30a395d35ec41c6ddbb060b66ef869d7974d930ae96920e9487290730aa2830ce51828ab160e51a64c9390b9304654615790434e51a64cabaddb2eac82d2a1b0e3420dd585a91155649488a8e5182294b2ad2c58ce90d05698616e688d305b11660b162d2664c3a86cd82d26259d61c33a434304ce8d36dcd9bbebd84a4c4b625a45a46eb0e0b72f66188b304604b49a6c5bf60b2b86c3995187332ddb2e9e88a9bd0c169c435b30971822d29e9450608b722d1562c342b68d8b6e614528ad17941d4521a304182a8a2ac5ba628a29a729150609ca2f486b62252514ed0c1332232eb8d35e59330e09d166454b71852b45146349d27a0bca8a629ca838948b93059744c454ca8dd0b6b76286d089961c1a65b8df1ba1726084546eb621a6768688d31822e57974d9304559d1ba435df1150e6b266846e9dae9af61153046e8514528c13742a2648dd1828a8648c114a769bec584349e9a21952cc529da3042cc8a8a51825885b93637597484a7))))
(br 187
(k 8 15 0x32641c53467ac60fd505610535452dc28abca0ead83125ed6932e58d0767c304594b095e28a0671152bda3575970a2915136574af14529a3b4ae98a11532e3385a8b914c1dcb734c7f0d5a8a0d31823746aa726056129a1aa2f569115065c5b9bd75d8b64c68c314ab13a62d0718a384938d51ba454cb93a166454d369d5d2ec1365b9070514dda0e57805aaba57bae8396e1dab6748699691395245b430472ad2a69971071934e41992d50733d5d2b689819e9c9615941af3b46a8e9595450cf0bc90d3545ba721151da354d305b93a10d64c5b9a65d9d2ae8c68374c316d3b5ab53521)
(k 9 15 0x3bc5846f5596ac185504aeb8ec1af60a0b4264d8358c29219e504c18c3584aeaf60628fd182478c360ca18b099eb1827ac19935842dc3025aa7a524ae993059b26a29d2adb5e18371c4799367c1af50c44d6d1211d244c41c69da3544a083b4a09d2a1aca20e22a3a46145059322a86a7232629d4356460c60d071bd1ca5242bc699d23c2394fd64c64cf190d0565932ccd31af545390d31511a67486e8325d937a53ab237a1ba68cd5485435757b05742cced346c99621515043b6a28e081f48d115784af0d198a355991a6aeb260589151baaeb76c49d22ba28231413674abac98515416750756d9716d18b54433ab298d38262ca70a6ada6bd8311512153429cd798359429cc1abad383568998316d3129eaa22ca1694f5fb52465cc1aba838bc86749890d5353d2420d9a0ebc84f59d326e3816274af25b5bb60d6305a8e13f46e90d27a455893a42b498989074b4a6255d5341625358303148368c6e83146aaba1aa454e121ae08a087ea625e8628d53c4e964c22ae08704ce9d27e8ae8e10b760c9ea9a05a98a594fd03688123d151ba1aa2d53d08a9c2594374b544d8937c1765885b86086e95e41827c6e95e2e4bb02ecfd2a245462bae3749b3a415d2dca89ef22c324575a526d1319d0a893e2d4e94f50756c54409b41c988599baaeb2e29a374b486e8cb96a14d4c46e98a20e374d5574bb0a706ab726642ec53814ed5af672ad265c3557154437c688dd1822b498ac69e83555116a1da374608b50c91ba5294e0579ba3ad5d65d2150d87)))
(br 207
(br 171
(br 103
(br 197
(k 8 13 0x2a5071be5346a86f8838d52d55d1291aa0d52c4c6af2a28464df4841225893d076a42464df05eaba4d4c912a4f432e4c9624d4b51671627882d5b92c22c521494122162908b522cd534c191495791694f49a8484c69795744f8aebbabc96a58a4a4d4ef32e11924e929351b12f25745d09127c15d6942c59731a92890a3a4d4b534c634bc8ae83c96a26a4f91e26a31529052a4a4549a9c6de9823125745f88c8e1564232d88d8a4a2d26248cb7a1591a54a5252d46c49495d384534948d524a8692a2322d24a4bc90d2c449d3d734e50e13124d43123849a9163f8494831f618a242564d522d9706a9422b46f8568d50c11aaae8484bc95965c9aa4a4181bd1d26a18d2b2cb9354948f34cf7)
(br 179
(k 8 13 0x182e1a7a76c375b111523abc8728caa7a1f65e53965c0b53b4c11aa38632478c162f1b86cb829d61172d9a4a434d315d2722f257456494886b32324b170c272868ca9794540debc969195584aea3a14a5a90d564bc9ee4e5b915d15d5e5610c108b1062cc910d32e4b1495b315928a474494ae8aea3a7b83dc5fa4a9c8a6939435a502e49494d5750d22a4758931428a3544a57907904596a7baba8e8574458a73950d0bb2f28a9c21821151cad0b620f134c2522f4a716672872872a52de82c4c11ca9c86a8d31e227256452982c8a4a1d37ec454729d31c21829cbc61bd1a6664b11ca1cab0b8637a6843946f4cc8e54e52522a475b35e519)
(k 9 15 0x1b337ac887d90d30ab0832286a521954d4708ef1f69e8c8b1a23a0c54e46aa1a0c1314564e14557958c5a4ac8c4877ac64d43ec34d255c5911a51394d49286c5636842d2d29353129eb0a31a4644746ccd32324d5cd08c97a3c5b10db9856949a9b3495610a717e1fc698e118a8691d0fe34d890539a68c81aaa2925312589633bc10d23c83a52304484ac94ed98474a6b12465775e5d31591b322a4d4464d996624a4549eb3a574464fb0698a92b45f89a91e86b2209ca6ab18e515d1c62724d4ae91ed08b4a7ac284d46ccf72428e8438eb1c2868494aeb664d48c88e91924ec68728c172cc295d3147db425f831486b4a27a635eb0ca92572cea95d1631a639470a1ad994e33a1827d9deb089288a90d23a574bf11d29c8398a34c77b6622a4e4908c123a4a4aeb4a1bd23b039b3464938ae9a50779070c31065f921774d2bf618271aeebcb760f649c6985f9ca3dc5859b0ae9624843bcd99822c2698948435613124d5e308b6cc699ee0b15a4ae86355d6441ee61589366b0b361aa10d22a4757932ad989e89e979252584f76944e4609294d56323c0c51c237d614a449cd983dde35857970c3ec699c6d78628628e5a4a588634f7072a52644b1514ac8ac8acb320d318a928fb2f20c54948a94526a479eeb88434dd1b30e164c6e9ee4d49082b2928ac8b9435bb192342908728728d337a315255e4b157597)))
(br 123
(k 9 14 0x6f3122a4c69352f423a9a84f51d1bcc104e9691520812445484e4a522d9309aa7214a928b51523d98a34c23a5488a91d092ad23d93531426a439a66094e0d52ec548ae86aa2a474e115d32a4f460a6a02345b65c9b9361794546e83d91e11d5a45295a3042e42f2585b35a52529cc5092b424f4bc84949e8d29a947569304d327c11d1bc9a9820bcb96628c10ce9672f2649611bae188e9256a44543c89c979274a5314314549823d86483d89a94a6285a4584dd315b322c4d44746292526a609a65389a8a6852a4a3748e98a1522f2366b498a2d2608f62d24f411e35569304d327c13d13d4558926a5a88a86a8e522ac49a234c0bc8f6b494d4942d2c59850538e5694c4af28a98a4d9be08d5746e84da2a1695349511307f294c9060ac205d89b31ab494a92945072af259d156cc4f47289c93d45437cbca3a21a4f44343a53d294434dd05895937c1f6bc93d3551526c30a4353915d2f28e8b399d30a5e51531589041a2a29a1391743549c91e8a9361913168a89ca4a4f4a506f9523251d4d4bf)
(br 113
(k 7 12 0x1c24643ec4956927a4d4c10bd14a8a925464708b18529272744b9aa0b11aa4f58b12d2726a609660332cc4b8598c126a538b494d13d226c6b0e6989093d0ad0c59aa4f5871e46f45c4ae93d61c9d18d2d25e49e85392517c32a5a49127a5989734c9f024a4b87b304c59762ee24425ca6af269892848a424f4a73bc3c43ec7684951961c5516330e3c85684f4a529a2328a9aa1aa2b4dd27426ad788c9356cc778928fb2f24f527304bf)
(br 93
(k 8 12 0xbc93d0c2a4a1c535e6086ab7a41d5d62cd983052927a6146cde137a664366b4af2e986a9451a6304ac8182cc98770d710deb2649cd98d5374c39991a63049a8b170d5d65c182bc8bc8bc8c50c3b5e8cacee181bc4187f7ad630c3bd66bc4646286e91518217c6f59db30294c51aaf28c3a1a62c37a3958b49c644c38bca728cc1e0e576c1b35a47298a145314355691ca8caf23662c29a826ce53328ca4ae997e1690e55344d449cb4a4a60b161bd77d7930a2421ca92b16ee93564c2f2305eb58c494908c1614a6af20b930483aba2f2305633866cdfb13d3163941caa294d5e41072354529a4f49c8e53b437a614ccad21867293d495d3083a8a304ac8cc9955c441c49490982ae93d65cef)
(br 83
(k 9 17 0x6cd5d29abc84549e90d6444f5850aca7ace8474971d630437c9ca2abcac6f581393bda12d25649e9f64345149e97726a26a86b2217e3424f4fb03f5631ca758dd4356109a8839de6cd3d674192929211151071255a460823c830d65c98a394474ef08e9255a4d36cc314394ca9696cc1825f959325a511523a24a4548ead22b272a32bcb7608a9c2464d11590ba1d45885a5b32f44084756922c6185645e56122a22a464b16cceb31430422c8ea3212527a455b33acbf06086292e375c30f5a3ab183445f881060ad22e49e8e6d99633ac13d3ac314528e51b52f2de8e15a4c92ba4f4a291d14a644709a70b09d692b42d99166face06492e5a52520e129574a68494c2bc6455693f40d31ca9eb620d31ca6f5a1574484434e55e5890b09592ba4a4648b521a0d344cac93d17c26d0778cc3b4a2ba9ab1619231461d950b518a5c8c11a64f4494698c10609a66648a9bd5645649eb1a15d1f64f59909eb9625c22a9c92527ad9b0e304b10c54d48f05e4c58fb26d251190bcb7a30472a4a5882c5850b93052127a77b2e1ca0c591d63458c7289c8e522a5f921182d09977a4fb0b09916cc7e8c28c28a291530a5a4b133ab18628fd30a3944e535584df1351616344e4b08584df1ca9ab427d9977341890bd1a63053561437567135585a116721a94b621f656430ab4916177644c29972b231a5a4d999759d991610b0935684b329a05d1667e8b55a4d30315b332e3f4699352e469459db318b3bd691973ecc114d1693d66cc9a96236630c4d860a324d4bf1de65ce549428a6291523a22ad98314779a50d36cd2529a455691251be6645148e9151beb185149c97e4e865c77a4a609f611d58c9285692534c6097206ccb1244c518626c454a69be0c10f6929073bce55e5d3)
(k 8 14 0x2d26649e8b90e504e88f2c51524a20e648588b0b9a332395793149b0b194a14a264322b184e88f294fb20e39449420e9a8ed1322f8b18624b11024d4e51b45149e92526a529be4d83949b0c49be3244c8be18a18a8993523a21d0722cbf047ad21f64e8c48fd16905e91e4b8fd0fb295192420c893d37dcd2f28aac618a1de928d09693f49e88eb124d59913d15916930ad2a4a4d425d190df454e530c4d459cc293d6c45a5250e55e426a618bd17c1da568478b12ce6f8b49191676945e49e9de9292e698618609591a65749aaba9a9593ed9978c56462abade8d364cc382ce9c93527ac38a2af2628d532a4f48b6ccb317926a1a626a5759978cc323c182bc8c393d2d41aac3aba30a24a5759330e6993e04db0a6188e8a299522a9c93d08b08b664c398a11613d455873540971d630a6849d2e49eb3220e4549eb0e6184847486aab24f4b334c8f15c1624d49c8971ca454c31fd97))))))
(br 179
(br 111
(br 123
(k 7 10 0xae8aea4a5148a88a96119ebc85caba5e4cf22aaca4a628a911d22a708b51aa3148a91e25c18734290a9a5586e8c505aa7a35462ac215e15e62a4a3daf612157418d454c54e48e834cc6a264554d025c8b06a94d2bc8e8f66285c9a692b4a1255a49c8bcab224a1aa1aa92a421796351553418d3548a9a64744748a9c20a695e928d488b474302d48bf454c557589)
(br 103
(k 8 12 0x29a76cac847492ad24e40d34948f0c514a6aa9a2f2ac822a70dbb38ec6870c5ca4a4546eb420c6a3a454e1072b8627260460b521c24e48b315fb5758906e9612bad09791f3272c683849cb1a2c65ed3d81c2ba5646b15228a4955d2c2514b52f60d644d393144748a9c2fdb4a2b237a38418a478d54e4bda9a06358b714e1b7a1a2c882acbd95e1c2354d35342bccc8e54e54546432a8a8b4939494bc8708c51a16240e177d1d070a3ae1ac23766845845898a92aba2f26c42ba5e46f1b133a5e4b11ba9c82952116a394142344af15a314698a51bc18a458d32c525515b3)
(k 9 16 0x1611152bc2d292892aba62878cbf35208f1aab493953478d5912505fa4a5855d1692725654d314161272379662bcac9c2bd8a68172618b498ac68578eb16625cb11a95ec139714af6cd5d3f43544955906ac0e06a88f78cbf5ed4d46439439469ad21614756318d20e1390929ca34d6925c8a9072c54517111558c169494c3156728514ad15602592e3b96269a9a0a68fd5a4584928fd574970eb29a7745349298b1214f57b05a49c98aa6a3261849475af62d229a9291d1ca8c97ed58fe1392d2b08366b496116922a58a4aac8b093122a24a584c51613841ba9c9615ec4948e82c52122a698dd1151ba649faae831464a2a0b10f692af61a23047e8dd1152d26149c971352628909928ca9a0a51ba648c118a18a4b8648a6945314608528c16cc29a584514dd324464c117c2ba514c918228a4e4c525c8b0454e10dd23a8c9a2304ab0c49253147eb76ae9390a69394948a939694c51fa2b28cb865ec24aae862ab2d98464d11c23042729298a4584548ea323f42b22c55d0b1534c51cceb1190a911523a708514a69ba11a2c525464d11632d25ec49445aba2ba4555909cb4e3669294d14d5e4c6a8a62966fd8b481ba649fab18495212c663423c558e54e4634588bd94a24a4848a992b4a9a29a0d14e434d2529a4b869cd318a18a34c8ca4a5e4b312529a3944e5a56346c46958d3754574ca7)))
(br 131
(k 8 14 0x18a28acc845b2e61c0c693a22d452bacb9660a293a5357b15d0376629392d44ea8a5744365cc31452ba272d98d99c21dd574354629bb514a69fa1254e40dd3a4ddbc6ae81623a4c522c24a40986a2b2e1692ba8e92522a0a6916bc8635975741ec2057914aa294d2ba45a4a628629892f608b515973447f0ae992186352ae8ac9452ba295255ec5148a95d1252822c6ca8b93f59100d6aca4a628dd4e4bb2bc2eca295d30e30cd58bd95228a24a458ac98708122cbb2ba0a295d30d7b6acc52fc574514aebb61952f24e4d8a8a312a695209c95e395250bd95e22d4d19d072a4a9ca8a16a4e46082bc45a72cb85788b1821925a8578b94e5890af3b63057b574c509c9b1514132bc95d4545a42f29c845b62a28355611ba6355d2d45e4a09520ab15eae9b128222ce5384cf)
(br 71
(k 9 14 0x3f5450624d118aa691558c5348a9a613a2725349c93a366cc963574c5125272688314b93040ca9faa68c158c1825c94d4e422a534b1125272c6a8ae994e22a2f6a686a91d0699faca8e1574e30c122a53422a534c52ac5348a9a613924a5344598a0bca72629561726992e18a14d272628c129c7b3dc18551418a53a7224a68449585585b31854848a9c539270d5d2c65142c26e4e90c51aa9ca9a7e81aac29155143146a8688d518a2fc69a8a5ecb1a9a8cb5622a115115634242719976255d28a7e82f6dcad24545e4386c48fd6346f4cf22a2cc6098a3f4b15740f75a4464cf6e41691a2ce98a4647e9620cf4658d515251211a231470a8a5a51916362425c6089094a2d234ce15ec3226d46ab56bda420a56acdaa4abd8fd5a43569286aa323f5456e4484b48aea2a13d5a4b1b1237a3843f46ab56ca94158c678d51c230c68b56a2a3223249433c6097a0a720c62cc3166d58598cf4545a48a8c14f57b2c45a457470d79624494ca8e10d51c2345452c68cb1aa68464f1031519534fd17b0494bd6f4ca8e14644741aa2e45e8fd34d255056900bd1aad59faca8bd98931a92a9a9086a82e4cf1669282e52523a354c50d538424ac58d55ec38c928d50628e15a425cb93dc3045e4609aa1ee9299ec48316355c90c2a1aeab561a6354e33f55d585e306ac182949a9312c68725ab32e58aba3722c48aa8a7e8262aca1a03b58d65c678b92c4c51aa868e15748a8162c285e4b15a51922aa2a7231257418a355ab4e40ed694d30ca9a6354fd48430e27ac48ca9fac6a2a14e33c2f4709a634e4e5b91b132a32a61c3f5416ac1aad58cf2d2bc9623561aaca88a9451aabcb1a8ca9a19e356ae862a7203045cabad29a60e3356ae9fa9087e8608e11faaea3a1851953146aa9a47519585bb)
(k 7 11 0x27292837539514e93623f4535950d98fd515251fc908b918a3f84387f7ac0f23fa32d589c84858924aae85e4a0a722721927e8bb98a92a8acb8a68a691d11d1aa14aa2852a9a9298a384f71212324e42d205c96a4a8f7574c54941426a87f534cf6ec7b))))
(k 9 18 0x14e29af59b33064f415d434514acb267483123755d485611150d508f2c46a5b548464c1be58a32a282c4758dd465413f415e29c5d8c53f4c48322c999d5151541d370a4985316b4868cbf32e272624d39d260d5d06ac394f71826f89ebb62f43942f4b88589cace818234c8f78c83834d710f7344234e537d8b4954d06fb3a19d3f54120eb186acdf17a50406895e30c8f0fd2cd414942cd631a74856119709295e7b892874b4e3d865c305db3dc07b2bda314e34d256accb88a8304af1a62e5253dde30f7316d391e14e356356356d3b165f9970d597665ce941c4844540b362cb0b563dd2169c62c31609b2ccd56a45fb5618a3164d8b93dd2537d5d4dc38eb08575853bcac86c4de959614ce82cc4bb0a3acefac262c3f46f4eb19e3046843a5bd574ac838c679823dd6978c8f1593465859349d7b017ebda0ed586c5931cabc8938e51ee64c83a921933f47490703bc8caf2645391fa129614c897917930ad2a0ea28c6a9ab183f5a105ed69242d5a9a3421a53f5630ef0bca4ac99075a424ad083dda55e4d5a72a0ac224a3f4609970d0ac20ad24a3f8bf5e41c231441a72cb9ee0a090d65c685610628d3435793dc0d337abc9a32eccba6e24e0434bcb12d59a649dbb069874853a4260b7677b4e29824aef9975e4a083a4af0bc94e282495973dc2bc30c31a608494c11252bddd1ab625a9484729de0cf49433c33cc11ee90a4edd8938f71271eeef80fd1da60b76355213bda71ec6f4312cb87f6ac27c6f4af0bd34ed49412ec3469a8609631ca6797b01cda35ec0e6d1b12d597e1822fc6acbc8c107f394cf44d0757577)))
(br 215
(br 171
(br 111
(k 9 15 0x5f8d3332179455631b316727a22a35bb61ca6f4cca4abd8545852865841ca665251a120ed8ace0d32c423a4bac290841db11723ed9166c5a4484972f205f9513ec5cb2244c54469969485b50e534e76cc6979625930d3059c9eb82694d326a368ae86b18612914a2e4b89fa69567314514b29351fa0c3494a6834c9704943590262986a2ace8c8c38625672a218916e385874f4991bb15d312b398a8a834c8c8c55144a43cae19813b6c4951734d0a7a575870c49364646988c9a52a24c8515c13125443ca375c131aae98ac9a26ad8d98951aa6642b4c12c634c11624a698464956344e4c695d584494b123c22a4786f55d7ed7b59c30425c4f8b30c12c634ca891e8e9150b09a6624b48b4aa225272b169e87d830d7b1165446b166076986fd83b56114a2c59b1513122c4b08698b31722951d64c8f11903788b2cc61aa2116608618479722ccd362d2133c5749494d0c595a14d62d5d5142946e8c13165ed3d0b913629426c294991651b4d50a8b16684dd48426a52833cb10a8935244bf07d12a5b80cf23cb13855d0b104e9225f8b76248b0368992d42ba644b11692d4d10a51022f2354c48408a53a58b0c495d6a4a28da0a523c6a9325f85e5d73923165e5b5179179725891690e93123ecb4b92ae98a4da2a04795a698568bf26a2c46d07b1692725e5b515a6286284f84799e408ad17e52823cd32e52506294a30409f3148f06ab125442442398a5b8f611e0ad23cc106098ad49a60a913a13a6a94a1891326281e4a516e2d25a9aa8a85a8a93749b474f7)
(br 119
(k 8 16 0x4d4a29865e44d46a9790fd3ed190a68c92f267830ccf03391627cc112e69860838cc117933c9110719e618a56f5250459aa4d48384a4419076f4244838bc94acca4a5f818923c9aab6cd9952b46a96916966456c52969544b1a3a03045a91e678e366ccba4a9e85d85db3207898652869b2e09109122c4f98208113a4f599294bb494ad9d20c130c2fc14d644c2986648d30c365c7f07e8b5654ae8609da1692cacca4a0245650970de928b9305d734cbb05742c5253049107e92e5c9c60b54740a1244594a5304ed018248962324b50b49991656f4c1295250832a22c208f574b10b50832c4a522cd533d21)
(br 103
(k 9 14 0x38c458c30b31162d4619a61aa41c30cd30ad1c660b7a1865759902d50d22a5ec8f58c354c5907135232cc97b047af6b18cd8869351aac58f120ea88c49351b324eae9825f8182c098d4942f24948b1f69c87297933234c70cc35143c6c68868de8d319292962ae841c8b08b2fc7445994d22c8b2c46198d6644341e22d495494d30aea3a53434c34cc3494c123c232608d338d9b0c30c122a394768c36c44a4434949ca34d5d5ed6714314362c3944a563332bd8a28b525231a4d48a9822a2839862a230c58cb56545ec23a4c8b9182c0854951182395610585812d45ed451ca949da2a25a42b423cc12c6549f626a2521822d569172698b489496a7285a8e52860991ca4d494986cbb3292a7a2c634c3b45eaa257434c1728685aa2a0b5244664a53b48f4e41c62e42f45c91e69a4a0bd8b123d630599bd2a2c586992224e65c469892a2529166a85ecd11723ec11e7d97962414a47850c8f76c20cfb72c23a938a19272445c8d357429423a32e5eca51dadc9611624792930cc148422c0d5312459063ec3ec1a665de30bcb82d9b6a2f23ed8964cbdb860494a112521a569062fcbb0c495d3548b1f6c5812a9298a2944548e92518a488528a918a2f27086cd79624ae9161252b434c8311615d47415a699434959b15d5ec6f1ef10d1c23f91d050d692443d88b66cc588a8e165cfb23cf7)
(br 95
(k 9 16 0x264544cd86284d9894549d1ca7d836859c9116762472a2a136839161251b42a23946b0e91cca50b513a3951530c312545931991892ba49cc1127136294e913a664729631825756731409b3b4ae9d26e8544ae90e20c136c984dac645987355a7121092a32625911891ba5756706f4b12c2929892babd8c28c4ace3129eb0ee185749d1450b49aa312749362ba489161163b5511ca2bac3b165d8bc9251772c609eac6d3bb626a5442a24d51d4f489b0ee585b88f2ce2ca27a5949908ea7a5ab0e0e0a2aa69515e5890d516a3941ca8996731411a395151872ce8eb121222e4c88e54d46452757422c478cd88f49c4d82cc5a8e50c54548b2dc3c458ca889d454478928e51b4125664a88e51aca51fcc356c2b65e5251060995e4768ad58c064b229295a12249c9a8b9574c12a21395ec535192a21322d4dd02953d1724cb122ce1222e4b75758704e4a50a54545993a0a523cb50494b11322948f304fb38c2f2a68c11723742f2928fb2941362725e4c56940c11524189e976c38c589b2f2688cd98b1367daa211529a5dcfb0834953572c6544883a2a89252f61f69a9223684749b09911a2c45a4a89023442725e4811326a9228a82a24e49961c544d13745c8a883149e8b720c4f49b61c5a85c57b0b72725e5513445ec9aa4a18a1929a9f652b6a16e3044548f04848a91d1bae183753d6cd6704789a98a8a91d56d8714d1ca4744348e972bc8a691d05b92226d150730e91aa4d94a7db121b330413a2ec5a91d1326a83665149a9163ec4c9aa3684e8b50589021624e8b53a44c9ba4d81163498a5ec264479368981ca474b7304b9574f7)
(k 8 14 0x4e8c12a2748cc9511829093d1acbb030469be6ae92519932abbab618245418a34c6eb2a5a83047b13618b6ccbb10d2b669aba1822d4488529c91ac418569a6929ee1950cb97970c4d46eb5218a44c9a91d56d5d119272242648c54942b665d5d15d494c16f414a2e4c104749298a50c6b2ec5e43845d8b95745ec9a883132929c67b86e593545db07e9976d454465d1529a5143dc514a8b1665d952d2bc80b726a7b9d2da8ad1a692823c4d8274c518265d1356c7b84d8e118a6640d5374c99367b9760cba26ad83546d2ec29a369ee69aba4582cd0d24a30a56c92ad205997656d0d1b52ba9297208a9c6352adabadd89a9392ba1326e8628b92645a9822946ea3a534574624d9ad20e1575bb4541724e4b72d239223c172ae906628e31cb2ba2b4d3494f70509a60474d31bac098956c990dd1c608e8dd60478b96ad8c4ad25aa7a11e0b524a6983758b1326a86a972718718609a6374f748587)))))
(br 147
(k 9 16 0x15158430c0f66f55d14a30d834941aa2d56158c4945d8929ee136494584748d523d5b0b1ad21392c62ba485613dd771831ee4f55b25c56c7e9250d54e4a5016a7b9215dd5d08b56cc12dc2823a5631790f7192928e912505a47b494609ee6458956d9304746a92131ab0aba035aba9081ba35521574a286a82f228473484c12dce332e0e620c17c358fb1ecf75dc57460cc9ac23a416aae9693263dc9e98316692ab6dd8495692ca2caed80dd6ada30ae9ba3146f1ac574574a493d68ced9413dd7b06ed7738c5745a85a95d484f758c1ee38d630719ba5a5513121ba1829286e9693dc494352d58374c965dbb0bd0c9375c54855d61d43092ab60b1aca544b19c65ecc1aba9c95b0788c128aad8bb9830e1af260c59ab6aea4a1c656c24a488bd963484c115d1866e8bd95b3ad6115b1636d41253555b6259303faba594182b2823a3b5213055d38c156f99ee0e9121304182355214e55d58c584116f986358760c70cb2b2692ab6dd8ce16126ab182d4b4a4aad85751d086b069c8e90c18bc88cb4ad38b3326ada4a628528b30c8860ac2718529eeb182d89b02da4a2d4b30928da2cc8b56cd523c0e50b6598eb182c18544d51892ba609ee02c6b0a3aae98271830c1828e8d51ca59ac20b298a75860cc3b4e122b296692ab65b97e0c356c5743a55b31619235474aeedd80c9494a49395742caae93527ab19821c65ed77058d833f474ab6d383a460ac665cadb260af38c7cc1c6ebaf658cbb50cef16317901bc9518a8eabadd8bc91d64c64c459aa090aba1215743d9415ddbb16364d390305211ee76d5d0c193d22c2d42445a91620cf705e5893dcc1b263060b54f47b8f664dbb56d2507baca58457458415e4c8c11aa6f55d4840af575212827baf61212cc3d83da7a15d1f4768b50c8bae3784845a8f6d191e2ad6350ccf)
(br 155
(k 9 15 0x89aba584a29211bb16e0d8aba2c46e8d3575452d224a629d22a2494575153dd9356cc18a08b0a4a2426448990707bb4e41cd5b525055d5ec30c24a68d6928a3b6d5ab658c1a2a8892ad21ee65d5d30615124ac494504946091e7b84d47d705151ad1bd75d253a55d56c0aeb22589fa2ba0e095175cc8aba8a9d2b1b2618330cc495b1253120d30f6bb967575ab0cb8d33363255d312c98b08585673961c6ae9833f5636ec574b087cc6a90d5752108ca8a584535b508b3c6aeace12529a575671694f42ba928aea2a5a4e956c4844856158c29aa08306b4a9a92af615b2c660cb10ae83829aabaada2a748b495d44d932dc574a28618d128a2266a4d6991574575255ec4f4169544a29d25049e97660d6341caf14d1fa0d53f4b10bdaba8380d54f4c98e95a43a55d5ed250544fd24a5283f551033af664c584c9ac6ae982909de0315bd53429a61a8ac180fd6d54d5a46947e9610b937a1fa6948b4955d6ac6ac728a68b4a8a2c229ab4aa2618a6861a8a27a2c2d19b1282a8828239569534599aa314c48b9282a88c4abad58d611326c6988a8e56749ead2594b38454c322659d8d061b421a66accc91e18635a4ae98fe064aa253452b6a14d24ab49211672a28ab120578fa2e4c129a1928a9411892c2d4aba7baf60c34548381fa83a825148ab063dd6314d05454d1fac19892543f4b487ea8a588a680af704e964ca6aba3066182d27b99164cb393d62515027c578d3624c1b260c52cc698af01224f8b3314e915ec9aba5152556cdf)
(br 179
(br 111
(br 173
(k 6 9 0xc69895340c358d450fd1913146e986a2a9a5a4c4a320fd5749898945468457831447b7a34a5a9866242bcc68d38af312172794fd2c55d1bd1bd464d28b49991196346846999d2c5c351525)
(k 9 14 0x6d4b307e9a55a44e543242b081824788a8e51fa244d55a41a24787e9aa908bda72a688e9a13ae23a24ae29610d498d7157b314394694bd95e2cce108119231a1729091d0b9494bd9862ccfd1a92d2376715fb3c60af18d475a928259a86ae83941ca8c986a28a291514d1ca30d1958cdb850d6527a37a684cca4a092a8a729636357b0b4ac2262a187289c93a12130c8f53438acd8bf3c613224a6188e8eb2dc5fb1a12e17e368eb2c4474439a520e31561575ab1fc23a1fa92ad20d53f434a5a4fd475630648c55ec5b8395392b434a6556934ae89951c2c388a9216f4b1b6a37a31a375870528e52ac6286291eb487eac661a9a17b0b4b865edbd1ac1c3464629a52f6de89cac64b82d263472a9a2d26dc3957b495bd02cca68dd34a5a4fd4656330d451a10e52bc30c55b8620e12927255b863585797e0b0a0e2ccb4a3a454e1064a4a2747b3662bd3905852529a57b86694bca9a6cc6ccc6a4a5848b2d2584c0a4a474e382c4b0a4a455b32fcc504e8f60f657812a1e47b1663ad2522a6296e092939794c095e191654f28e122c794ca98161c6049cac624a729faaeb0628a5a418d34a575bd0e12326cce570c11523ce158d831430b19bd1caa69156c4a28664af1ca58c5a51d504129312debf6aeaf624a24a485612c62725ec15e9c95a25c5ec345691b515a4c53923d4d0929a618d4e4a69615ec6ecb0b4a1a615e23cb350d5d6accf06eb4a1ab4e55d0635a54e4694bda8aa682dc69943354152bd943375211890d32f630e5a4aeb123121c211e6295e179264956354d45434c5297b055af61622e4ae9a63680916f4caad2a69452ba6283d8c49452f65b8b486cd692f6ae94531431a514c550caf4941876243126aac2ae945474f7))
(br 103
(k 9 14 0xe15748cac207baba4e4c54941c63fa9a0f71aaae85747f1632ba7ba9a31221aae886a829c86255d0dc9a60d5a8a4ba326254d14d2420c1464574a29210de6992e2d228a6995d3dd2578c8f092b8612220c6991e5740c1474474c517a488f6478244b51a6304e306b70c970b49456545a5412ba32a272a0859aba4c820cd11c6608272a282b483166fdb569295e0e1932358418d323c12535471ad24e4b1b2e6345c8e31212c46e90621cd518d1ba5686ac6b2655d2bc43490aba4948312534c394698ae932e1818d574c120c6991e38c970579062ec3452104b8af20c5da4a7bbb6071b5628ae192e0c1574a28568c110d28a21c575211ec718568c120dab2c6579f6a1835615d2ac5d9ca58ddb0a51452ba534e12c6458fe14566cc186f4d4ababd85a54306aad25ed4d17b1ac3d87f31470943116ae83788b0bd9431bc0de3759d36261bbea2b5658c29a50d6917b32e50c3f8e15740ad132ae9791bc374c3515c32bd07)
(br 87
(br 131
(k 7 11 0x574102575ab12530cbda8a2c61395ec3c4c369470ad23f54d1611c21c2a09c317b2fd5d60c2d2e18b4af6394c38b48c915d3845a4c3514ae8c93f41453152530e1c531470ababd8a29870c9575436ac6b0bd849589394b1a9a24a5e5450c91a20358f2628d11ec8e94d24a34470906ed88b6ac31aae8a2916cb8fe3565eced98718357461c49460d5d5ecab0c915d6445757b70cbb)
(br 161
(k 8 14 0x24a1ab3446ac5da4ab49390d5a820e3362634ad3456306a8c9132868e18f73ba3521cae19c97eccdb1a35216e38c3446a91e2650d0c13125a5252c55d05d8635bd32a7ba4a06b26468820cd11327ba420bb1c6daac621a125774e18774ca9c96ece28d4b86fdb1a3123b26250d1ca18292962aeb0e2f614a4c44e4a28fd6a4cc8c1272ae8688c92d2495c30ae982344324ad09918259bf635b5628257418a4087b6acc383155d30e35843472aba50432432462ad23052570cbb1452ba176192314568d120d0d03d90614d20cc5182929ee1322b42d4ae9a608e96aae84caca6089e8514aea3a568b715d304d138c6f03d86e8e61065a45a87314d1d61ecc51a23f8b49450ad5746085149c93228a2d4ae9392b460bf606e96a385c378c6b6ac0c918237b5658c16e908c170c0b4b6a514aebbe28a81dc36acb18f60991ba305210e18f6305251ccf702724c8d6688c138cfb)
(k 9 15 0xae8b48c6a8a5758314d15b29ab49812421194e4a688c8fd4941771cd2530d450e28f23a4cb8e11923046a9422e46283f9391ac418b33f55d6ac14d2b692ad248413925262a4a0fd32e92986a2b6e07e8be2cc7358c0c6b0eae94128a7e83555d18d5153907e8d5575611392824c4619890a298a3847e9871861623fa9a528929892c25344947e94d2c2e18495192ba65c2c2dd92129a7eb562b61fd630a095d3f418a34d5d4941fa575ab535db0385693f4a28ad86acc55a52514a61bc64781faceab64e40d11bcd8a4a1f62ee56a72a298908c98927a3958d32a2725a472a820c49953066aad25152504188b6acfb53412e6496307e9895a55b09c8de5dc52838d391aa3f49702d5ab38656d2530d450b10c918d65d252c20fd6c465d390c1242b0b562c2b1abaf1813a37812a5a93a1dab612529a318748d11cc0f2568950e6618fe1a27b83d818a7edab5340f63adab5847f0c4a9a242b09ee47815d70c2f1ec459f626228a29ab19b33dcad90607e915575891632d21a1312909155741cd875341aaae897584e36ecb7)))
(k 7 11 0x2c4b098a1522d22f6a6961272514ae98a7b8475890c688cad2a698ac38bd85849c9d627252b5638c22a29a609316249c931182629220929a2d08a6945314a523a7b8928ae9695348eb0e5b858dd30294c5695ab04e57b186a68694c68dd60d5d61d07))))
(k 8 16 0x60cb8aa2306534a4ad21a735a74983226ae9430d6bd6754bc8a88a8a7a5dac612107d8c14d4bdac65f81ac9f2c613558cbf6ec0fe65dbb1ec5a4484bdac21634554d0ae9872f6514d518a2d20d5b4ad497b574ad98292838d5d2c69c86ed5d2b62c256c3044d8b5575ab12529a644c59492c2bd8ae93928a58d3512518b534b08a688eaba60b4a5f829a4e55d2d258422aae8b557490ac2514a693938c17b4756129ac5b5624a2d2a693961c9f2dc34ab492130e0a294a31a06aa42399323a456a1a57ac6a18b18d58c12d261c514bd9870d49416accbaba2bab09692c6579d20b515d304cf30e898bd8625871612c65757b2ec1631fcae8c35eccf1652c61361cc6258b574b0b565fa0e28a5ecb1874c6785d8cf58cd5a0e5f86ad5d06edab575252c6748608af35669c69c534e32dc1aab196150d213bd77)))))
(br 119
(br 155
(k 8 12 0xc994d0304bb3a4cbaba5a42ba5a4e90ae9452eccbb2634e64d27069c69d7b32660aba90aee193534b48fd16941d5b16120e534182395792c49a8bc8e918ab0976322adb2632630c5bb2eab87e9570ab8a49513f4a513d1852ee768a896917704c972d3aba1f6ab9fa60a420e924eae9450644c1574b0af65a436e74c2958b2ec13e60b2eaba4a011eddb2e6199b55c55cb4ab660cb1a0ef7869cc120e15164c8388398665ca895d27a58cb0982534574a896341da75ec326db9070c69455e47e90769d5b0b484d8c89a722cbb62c32269cc35ecad82d2395252ec6455b64c0b778d9303f98624a4f8b76ed9755dff)
(br 147
(k 8 12 0x346c987eab603b46a9822bd5d484525931632caa1aee1d22b658c4857725c56cb29212863a45652529418672813ad09770c960d5d17b565250dea4a5955d0d5614c9af658c0953f492ababba4260b4e12e56c27a3a55b30c718bb9972ec674ae8244a1a4276865d59197186295211694f52533c2d22d2928c11169099e38d8b0588adb1a62ccf12538d9b0ed0cf19162cbda4adb89a8b91c64f43165d979614adb4e0e927ae198b1912422ba3956527a5749a982d08588e9614adb76cbbfe0f632e1cb5dccb98b2eca50bf17b3165d9932b665cc177d57)
(br 187
(k 8 12 0x1fa28a32655cfd46455c55d394942bcc58b709d2d23942bad59632bd070af644bf02bd5d3f418a4ea8a55c574a294d2ae929d20ababa698a505caca2d4d48a53242ba50da33542dc0fb294c93f46aa3a3161f6d38a68609a95747b0b0b6e25ca696e2c62954306199e29429cfb55ced18b0c155ccb86dccc9bd24557326294c1594316aeb5692a422ca56c1fa8c85e4c1495572722f6326a28304bc8fb4643ed2555c24ab2b5a5f8193574fd28a5787693a30455cb2855d692eccba4a748ae9a72860a5304595990389a63fb261651aaa494d6dc1792949d1aa34c11a768718c314a928d530557485df)
(k 9 16 0xd51393ec838ed2ba19227433c4b9a619e37a5293912265cb29829287d95d0cb9822742747299726c5a4b09970d313a33cb1245255640c319ecd8a89da65c2a4b49f68e8a682d4d316130430ce566ccba4a9e813a5d85d98232e2eca5494e90169494c1594da87e8d514aa8b162ca19ecd853b26dd8e98674fb1da3425852529c2cac8985162584cf0494cf594ae8fd1da6a8b933c7187e8ed2ed65304674d2aa2c581aa5896133d9b0648a529a304a705c9825345297608f3b46a99ebdbae1a614e2eca50e998b30c6aa9a13d29c2e4c59c660b4e0e6b72c98c98e6b0a0d52e4618478478fb244c107f0c122c1829290652962ddb2e9086187695d2f2cc8bc8ed18b32e61b7a2f23f419ebc97e0609aa67869d9330a72ab28c86194332e8e86094d20e29416a354d318b18b6dccb9826785097e185664574c119b31629415d5e4b1244cf18b5a418b6a4459622fc5e4c317932e4d9caac8b49d22863a43a59b32e9ea4a3162c2d88bd8b4b1692853460b16316704bc8b912574d931430d0a4ac59792ec1825a49138c1625859b2f20b15e4c29612a223d93037961304564529aa14a09514e23cb12452562ccf75c316d0860a7a14a5c82e4c129a294bb0c5982534e369c17970c64dbb6e42946146092e0de88f2455d0a5494cf2c597485ff0b2a421e21624e89e94e38cb0a4a060ada674a709093d5b5a753413d29dd70bb09d1823949e94ed9a0e1ca172242538e31351ca2e41da9094e38da13044849285e52529c71a9a1a12f274c74b7a394a8a0ec595b03a4839365f8528d31822fc1ca8c8608e52c226d25564324698528c12c4b0a42538528bf2f224aac85a5253a4294608b09a6909761d2adb261623a43f46aa4256c2c43c6e1993494909821253241d24f5c330c162c993d29d0765ddf))))
(br 111
(br 179
(br 110
(k 8 14 0x6948c89d2f61192ba3148b2fc2c2b495d15d6cc574504acac21aa3154d5eca196604cac22d2a6a6e1594e4ae93a122242648b495d272ac9aa5787e83f5ab1cab4a9a36ea2b2a1bd5ecb4a8261c29a578b093906a8c9484fd22ca08bf5758301226291618922c3d95e15e59a2a0af514aba32ad816d18a489165f835569242514bd8a901924e8d63d98a50caf3dc15e22d4d286099046ab23d95e0c55a4ae9166a8ae9452f64084646b1152ba728f71165599e28a07b156bd8a2952908fd1891895ec5149c98a28a324fd45428a55c8b15618768589464a7)
(br 88
(k 9 15 0x30e2cd892824c4a6aba55c1666a833d5d29a72a723423665ed692ae2f65b54d5140688b529c61ad2528ae9821b35a4574fd2f605a48d314a092228a5294e5987e989394c09453125747e91634c2d2b68fd0a51bc479892cd5b034c3fb86ae8395a10d31cacd83f8d3366db83945aada50c69b56b4816630db75b4a18d3514cf4942cc759990d50d53f5690b28d53f492a720c56642ccd304898a18a2bc599fa61a8a8c811ea694a304595310d515d342535830ed14a539661da514eb05b4c494a9284f5690d314aa69aa67a421fa1fad98a69391925656d16d2b62da705452b2408538f70d58f71a62bd69272a6892995565b50f72ae33c3149297b564adb124c41ee56d570da8d4b82b49912b2a68604b498a18a3f4af2f692892b12aea2a30e32a494729ab30eb48d59690d5a9a8a8d655ca287f08b0cda8a61cab986ad845492a721ca4540de23cc50fe92ad22da6cc3144598611630cb6b6e5ed4533d07)
(k 9 16 0xa68495a756c7b8a1989067b1250dc3013aaca4aa6af655c16683894a62534fd5742babd8ab94d3945a8ed10719e9280d661a0e4c4a69fa9c88c8c18629b52ba46895102d597b2bc5eca54941865a855cc51572b48b0ce8fd6542ba57a4a4682d47e86088b30d252852908c98a16a16a304529869282b55d474314699fa47ad209c96a4947ead24c4a685a8528c123ccf11d3dd210c51252f24e8d094d2b64c8929792842fc2755b0a68c18f76dcaf22c04ab866795e6995a15b1b360dc316519160d7b57434e6dc495690e55358320e0549ca22db713933a535c333c12570d9b34ead986a2830d2515b2d44948c929394534fd07ea5215a6943441ab5b4c3664b5312186354c48b91430c3564813947ea4a0f762cd9a3ab4830447434c7eb16b4aae24aac8768fd0bd9876acd5535210d0b561871eed0883a52ab8d50d597b2d292ab21876ad4d4e418a538b31722d45ec7e95e19e29c598d517e2e4e51b720e20e33d8b30624abd9021d6316678ccab60e536e5ed2560cc305ecaf1a6678678fe34ead84788b3dc2b63063ddb769c432b5456e433c1aa928fd5341837657b4e423ae18505c362c1c27e93d23a3787e857a42395255a4684cd8d9b0629a2d23acd0b6635466ccaa8669447483b4e1b15a4759a118b69423ab49fa92b561ca3148e883b4e06187b1d641dab70c68483819275b8e6297e92af6ae823a6086ccbdb7a75860ad253834cd09827b90755d61)))
(br 239
(br 155
(k 8 13 0x574ac8f70c49195443cad6991575930454e128ace8838dd524ae8ce8e92ba1d690ac2bd8a08a5226d5829c4da4a7b83dcaf14e1c232452baaa8b3a6a429c7b983326a48d18d0b3ab284f55113d24a90ac209b3dc26d8332608b16126d835a45a4748ad5455b6dc1b1684839910deb9a57492ac2d9853b6e1a61595a4394a895d20ed9ab2bc837492a4256561161644a715d1252b2ce826c52a4a45579125584f711517e12522c699d22f23144d5253dd5b64d57)
(k 9 17 0x16d1512ca316aeb561a3544ae8ae29262c5a4b2a7a53af602e4bf6b4c18604628b93a4fd2265444a492ad24dab61ca0a572c26c5f2f2a684d95113a2c472a2a11d2fc4da0e08a97e294b116e1ec22a7045cb221a22e4a8a422da5851326c69b2620e27aa689e9914557b0e0af25b45e4395250e56d4aeb662da26c6e84cac2908252394b12c2b6869de10fd22ada9896440d33323056d2c43b492ac23752174c4a4909591595442ca545132b2e0872ab26296d1325fb4e564c9172a88c51fa588dd12126dc11ac4548988a8dd484454a69212b237a5649e8e541dfb62424a4a48396226c6e95a1ca54489814a4d9922cc5c8599a63052172c1ba3055908a8c120eee88b7ed5d62c252e58dd1cb4f41a6c593d7ed870b307b4841ed3d035a42c989e8574da9615649e97ed982b2c585fa0e4d8ce9d6fd8595cd16d76c4852574d7b29c69c2fc4d8c117204d96e32515204734f49b10e56cd89060a3a1829295a1ba1821368ab66ae8be14e24a1a14954d1ba1a15a4bc95111dd73127251526c1256849e8da304d372c1c2294a7060ac25b82da8a9623666e91605f3044788b34c24a474b51253142d25e525534484ac9ba26a16a9294a0b762c5656d2f28a936c98538c98dd22c04789f2b45b4bcb12e19a9304d308e8dd26a5342d51570c5e45b4e097924ae1b2637a125295e51a52424a4a8b16115252c588a98a1ba8eadae5936c3823cc10dd0acb168a83123544c97e2dd156cc1d2565150bf37423c564928b91aa23c5f2959326c11ee08324609896859d0a8b2a494305612ba628f6bd9ee18a41c34234a68513704dd97972c33292919041def66427af7b421ee31303b52e08d0af2e182a28993622c4948993d23da7094951312899191a113576dd31d25e444c7b83f44d5b1624ae9b778dc10699351a5314f74941d2e488ab2211523d1369d9356d57))
(k 9 17 0x13d675c760d63074870492ad211524a508d53f58317e16d382b495144c9b56c2c6664c31a6366242565931611432c59b2f60d362db733cc3862c9a9933041937349294a53434462a2a4d869869b161a6cd97b33c5ec1a28a8ae98a4d866494ada584c5b26d38698c5b26c39ee3261d23dc6151327ad3824a465c379424a4f4698c3232e19db7058756c5642ba494acb76b08ce9352a2c28494d313522a7b9d3644694e68b086ccd2b96705694942ca684c8b86342c986eb4aaeb1624a12562c4a5d364c1e1494aeb16d9af628a4948a84da865ece09995948c95122aac8608a50a8ac28e86e9351368a9eecd830a6757b75c898e085852522aac8794ce9611bab693564cb1b762421513129e951182375217048983b52128a4555973470489b6216522a395590e54f434d214958b6dc13d73563159226304534d362c4648a8574728a88c1455591511a690b16f38bd8c29150f658dbb32608a8dd09e458a564d8b3dc22ab18c13321b54945b5153dc28a28ac299964d131b53122c2312c299964d2174da71690c130a3751d22a2860fd2e4b10b926c6ea4244c22a5344549b14d22a588dd62c304698dd0c526deb3dd8729c2947089b3162e462d130e12865455927a32222cc5836ad99435659b33c644929590a8ab2644898a899ec5816667ab256c74b36db89e82a289936adb0e83aae2ba30a312d198b0484b362c0b31d6588dd484a707b3dd5d15d1851d690ac2bd87e81d27eaa20f7545894540b92c4fd46563030da30a71eec5a9a27a3dcc1a4a12562c545a359427a908b4a4ab08a283827e8de9991828cad215ea8b06ad89e860cb12b28c8ad99d3128aac6db8608169455b362c5ecc5b4e4d8c593e36609b494aeb4a316584c8af615156429414a64a2a7bb36069525564a886ea42c58a8b361361acc886456562dfb6dc80c5647bb360dd2b2574b362c4549eac6d394e0455911eeb193d69d5b55d37)))
(k 9 14 0x64da3182ac96550c604a2ab60c12d25f8b2890ac2c994309c841a4a9382d24e5415845e4435610b498a92aba1695e54d64c24ab28bd92158401ecb564d654956950cf70664c997b515910558fe3051341d7716907f66c1392ba569251fdab06ad391fdb70a29a628a5745b4b516134d2508a9452ba6ad4d1692ba34d253dc2826989c8fe2ba5344348aa727bb76478bd9772ba1d62edab08f34c7283044c8dd5743546ea8a11d21aaeb361314e45346a8b96d456a4ab485346e93235456a8a1aa2646e8868991aab086085a8dd2646f575ab19715d1321a25759b1bd7b2bc24406f32e92b864186ad5d05a8a52641ec419aa90818a142265b91ec6aad2272409452ba25256906d5a4a578664c09694941822d448a4ad597b0d09312e52123cf750c65c6c57b22a5742ba514bb6ac32e5759915d29a515ab22c44c529ca14d5ec22c928b5282b4816622c812d45da8a28216ad88385690c55148b169272514e51fdb701435846eb865a85851d5ed5d1ab15d6c45357b4e466cc5892b6616d2d4d99430b51ca2ba8a9c2e18385a52da2c2574a68fe6cca1b5623a4f4a6af6b48ce95d29a2725347259d14d24a2da385b16e4264408c32c46eb561c23140e22646f204494ad19d29a6c492986db8ae9252f22f2dc8d88c32c429aae9b1375c3514af41d67))))))))))
(br 154
(br 123
(br 195
(k 9 14 0x2bd6533eada4a0d589b316ae95b2dc64c58cae94e39ed795e67c29a494d903554d2c656c91039a4a1aa4189b3645a96e5faee37c18a1af644d35c46ec479a338614ebb8354b521a2ca5c5251652e20be18a4d96a04db824f4d5252ae96ed793e16d16a31652839a9cada5dc5a9226a82dd6d2a2594364449f66a8b71d24d85a8c91f652a1a29a56c3c46a94a2b64a44a4c8aca534914940449b2324b70a52b50d1e20fb5b4b89513551d2fc3e4294594c529a5c44e4624c5454312b6985474d537d57047943182ae95709c99324a478929be14d24a47b1655837d710a6b2637ca18a1ae22dac4aba5442f2ad81bad898d5b5892ee9c8c48a18c53165d88e9a62e2494332b8a3a5faae6a85c43122c55b182356bba720c4aee534d51713a460aba929e22a250c0c515e634d50d923d6d4e4534bb9b30be2b65348f02b5712ee594610871364697608f1652b4748d529a4882b4928d520ca51251d2354a69365f892836464aca5c4ad29d574354f)
(br 155
(k 8 14 0x29a628dd37c4540fa37d933a45e44d8749790df6bd135345e43025798292aba16a1ba14a8a93d37c92aca0b51baa28d094d1baae83055d495610bd98d33e4d86eccfa92488a50b51be0c167c86af233e0bf244529bec49d25856302d45752564caf05746098d15d495932bd790b89612d464cb8aba2f23265e55d4959f02bc4d8a513acfaf235e26c16aaeaf26359330a2c6c4816ad4af2929bead867cd791e37c05597e364c15e42fc13abc8e95345c4c4982bd86445e8c1192cfaf26045e464af6a6a2a2f656c316b897b2bd255741be2f686b125855153c06cae25ed4f16a6a83146494a568b297b1650df5ed890c918237d8105f8bb0609925394a0d51be3158926d71454594bd8b895b26c09e98d3045aacac08c098d5c4a549557)
(k 9 17 0x2c62860c92b5615140bf19e6a8d94955d5dc10d046b0a6a96126c5849114a5f811d58d85354b09be1422a40d91c2c09712b45a91e2fccf55c326a895d2ee0c9aee5f835571316584bb99eaba9e2ba4940b72bcd5ac22fccf809f5e59367c6c8bf574fb0b502446089f15b294831365fa4a0d50988354588bd1cd595b4bb9221aa528b08634c9989734ccada594d56fc23c5dcd52c2d79365f8c296d0648d911559585022d152fd6d354b09be7daae2ba1714955b2f693b360b096a2c23a4fb51415a324bf09f0fb16a5f9c633c6f815a9c9ba0dd2fce90df14e62c5b8ad3254504d8912fc4f8cf0bf19ec584f85f93633d5d02949d16d244bf02b4c5ada4899e7d85b4bdb9a6f9aa16d19e604ca8f12d4091354bf0a533cfb4340cf3556d16a1aa584c114d3c429a6a8df26c11e5f89c9aa29a678df2952555c2dc32e5ab265dc5849c95d56d2716102f24eaf6a685ecd564cb08b0a3a33e2d46099304da9abda4aae8bc9772f63266341a64782fc8f38c6f85689114a04db7eac8fa2f26f9aabda9a8a82c2c99772445b4bbb1a9c817b32ee1ae2594bb8acb166a82b4a711e18b2f6a69b52fce318b139354534f114d26c13ac093914d3c4a54955753d91)))
(br 137
(br 156
(k 8 12 0x5eaf21beac9615fc5440c55e57b332ae83149109b2d437da706f95a3145e59f03845e936bc8c52d52956d871ab1590c519e3266aabacb9610cd8df2f2b295106550d2f267ac21b233c2ccce9beacafe2c219e65c2745ab321a6b0ababba1e0d51862da5dcb0b563585657b2ee5e4b6b2e0bcb26d294e2ee21a197624d55b45dcc686357969c5b42fc4db4e5dcd505aaf25b50d56d87067c6c8af5e4d50d50c39aabcada1a52f46aac28c8354c3ada2dabb819f56cb69c6609bf1c665c67ada33e62457ab66aaf2195172bc8bdabad79610718da2c238da11612bce96454f)
(br 162
(k 7 14 0x35e0bcb3a838bca9aae9a71a75940df15a53b4eb081be5e4af356b28618d532e0b337ccf5646ad610ed15e30c6f865d4d3423646ab5636a65c6cb26635795645e46a8374e90e541ced1beb28768bc9c6b0a6e0d51ab1aabc86a8d58d55e59b5642d4bc82dced354326684cf37d650d51be5356d0b33165e410d644d29da5e5ab5850f5fc5e55b)
(k 9 16 0x4dd071d20cf3555f5241bf6ccb688684f8bf1366a8df5c57f53c2be09f17e26d4f3546ac23ccc89f33cdf5fcc485fcdf18683ab20df9ab6857f0c8986186bf8c8a9eb683226a8e353d5953419d4a4c597704daf20b516e6ab3217933e4885e4af0c52f2c496a94ab6c3808515a578d893a948564af16e15e3944e9666ab2e534b0816a6aac217b3546187f0c53623552927472b2e0ab2c27299e838b75dd0f079d931a50bf75ccda0e37d9f19d0df6245e437d89534cb8534b738daf034d9f6a420edf8e32fd774dc61c9b86642b2609774dc55af20bd98265cbba6ec49d20cf98a3046a4d794231abb8bcaf69b8c98679ab26e38d7b6454d0d2af2b0a9e2f21862fd991ca3041ca2d4d51863059706a8c15e42d52933c67c30c4fb1618a2f47f06059f62c1ca708b570d970e18608b362d590c14a4cf6755f5745e4bd8d8ac20d39713125caf656d8705ca0e534b08b086ad6104eb165850730c356b08b896513a585073b4584df5fd0f014d1fcc32bdaf0c51722cc2e2d78fe0d927a285a729cdf18d1b236e0af1b274b2e6183689114d20e3f9da0dd3645947f0628b92446c8628d316e3fb566fafe9b8624d38bfa6e584df0bd8d95fcc982bcc49615ed910c998934e5c85fd972b686b0e74a9e1c621a1da2bce35ec32e56cc336434ec286dcd783049169d8d56c27c5987f4dc679be0ed38c6e8d198b2fe37ccf17f56d6103855d314087b2e558b7314648b099e76873d7930a0fe33cadafe172584d3af661cdf0468cf2448797b17b26ed885598b26ebf96130d0757d51)))
(br 158
(br 171
(br 192
(k 8 14 0x41ccb8c10684b9494e30b0b160cf434b0ac633e13a5847197ecd9f617f5943c56d09f2fecb8bf8365b9342594b90304df41d2906caca8694e04348d364bf33e5db0e304dc98b336538bb19e374564b086cb4e1ca30ad394266cc5ba22da61d892b25a869d6331232ab0b7215934eb185fcd796a68d61694b90b516330e16e5a9b21da67a1a31668415a9882d4d294e609a616a2a4728d318205ab4a6094e6f8ca8569ca2e41da608bd97f37da50e50b914260b5e67a520c313e2d42e45a982678619b278a1e0d3182ae8454c308d14a5d8529c66fcbf33e32e41cef0ce9d335ebd9be22a434584316684c1595255fd370cf16132a594b919b19b584b2952195584928654c33f478a5205c8df31660aca18b3046f87198b4957b06f4eb2d56156591)
(k 9 17 0x2e4868e11bd1bacaaa21aa3040d545460abe6959f15f34ad1ab23721be7e9b10d92ba172435890c31aa2e41a331653997395311c294b0eb28674c39911916fc41cd799e0c58be26d071661062cccf11e0acac261c68ccab22fd868cac991435bf29d0f75c38c3324a41af35460b2259b7e0be27ce30a5494768c3304cc9872a25dabe16a3b461869cd1b4a644a735e1863b5d30768b56bc53878986dfa1e0c30c309f30a644c12e42cc6449b355bf09b96133a6099129cdf1bf0cc9512e43e8a56bc24e294c10df94e6bd5164411e6bcc10c31daa8abe678d61896fc5d8a708a8fe29c6798624a434eb0e92a2ca85d8a721a2ba584539865446fc5d8a726c690df9cf1be305910df0cf30c6fc5d9363055f5641ca3046659156464486aa25282755d15930a585250b5434b92fd7b19917e38c5448a90d644061a6ecaaa20f143d5958c68437cca8b56342d46fa2a1d23c432a3a5154dcc58cf06b19e6f8bd99123a434ed5455f1891be26e694e50deb5218737cd2b127eaca37667c56c71b360b51ba6959b0d2abe644bb1c61660c130da50ccb42af830cf137ac899ec58788458b311e6785c9c6d78e921ab0afe065d2934ec498b61c565910285a14a55f1591c662c3725ca6204e8df15a304b51853550f2becc9b20508b5564c39aa24a37c624b50b524acc97206ab72c597b0bf98b6e443cb5665613941593042b26096a1a63052563405fb1610a59a0e76861cdf99b262655072d417ecd991495993c46242b65f82ccbf41c2b434c6c94e362625971aa87b3605aa0ed19970d0a52c598757c0c596a305892624486f49d1e2ac898972c8aba3121872d46f8fb0bf136316ae82cccf37c65ccd98b3ed5935457ce34556d))
(br 177
(k 7 11 0xe92925c5156746347e95930e8a9b12d41c68a9290d51fa86be616a30c6f97ebf821ac6ae2a1abe292604605a70b30ca8df5241becaaa28aafe585370b335e604c395f2e2305991e23559d0d91ba305811d92e26657b65c3541a7685812e253b0ea186ca9a5840d51ba5a8b295f30d970d31af6ec7f0df0f10ad1aa3426f8be0d51825c8ee5599e0fd1b22865cb324a42d5610b90d943494b0e21a58460929694a75fd0f)
(k 9 16 0x2feac85a88e9950c12d58d19d0df17ebfae20d518637d7f5655f01bed8a6e1e262c6bd8b30c6fb5661c5c8c3a1a1ab6bcc38b91ad0f019ecab1666c624cdb5687ac2bf83c5870768d51bebf818637c6b6bc2fe62dab61c6bd975c434ed5ac287829a41cc31da37d714dd7b0a532a37c37c355b141c1376c5071b15841aa3046bda70d56745c9611ac5f9be11d1beb0823a608d62fd073b57b00dd1ad8b16687a0e1b27486acad86ad871acb30e11726546c86c8d64e9fa2f60b91ad0f0d934e33269d8d6bc3559d1d26f8bd8b334a4347e8584869861a562c86972879dabfabea8831a3f571494b08af83a45848f2d457d2569c6bcaf96ebd81972be7e99f5c58d30ead8ac99531a56c35474b0e1822f6584585490d956cfd15b3a4c30332af9595eca89aa3a4ed0d097130abd95b31a604605594957f49c15a354c48364fd3121726aae28785c4b91d20c49666a8182ceb5629cdf4a441ca189494e18950dbf0cea0e2b2a1b2e87835460b3e6bc6acdf0d5b5e1d22e41ac71b5e608352579891726a8d59be83837d9d1976bceb4941b237c74b128aa6e0eb1ba34260b4e2dd275ec2da41d870494312de99941d9f4dd7156c20e4958b18b0d0b1a92a522a2644674684305b10304df6ac678e16752941c1aa838c12b2645255ec1076a57b59418b352948654608e162ce906aa521422d5a932a56470b3a2e50706a9721aa3659950c1725a8e89821fa02f6e7b1661da92e4f116d30467b421aa2f46097b2b261c2d4788c12e5074957157d5d)))
(br 116
(br 138
(k 9 14 0x61979514a685e5952b2594a697930c2b4529862c45aab66fa8abf95d0bb0574bfaf2594912f603e88d6a470aba5a9aac386acbd9791bee797b356bfa8a15e356a68bb99f34eceab61be1be1ab37c7db22bf856861af6b881bec9af2adaa232e64dcf19767caf0911a917e57b120c167c6a4af17ebc86ac4893e30c5f8599bebd869ce086f86f9c21896bcaf6ad7905791a38433e578cc96acaae2adaba033ed0aba4357919f1be1be708ae8aea8a392304aeb3e57ae2c9818615eaeb9e5f8488af15d2c59f1bf2b66acdf62433e868df8cb8e3176b28d6af2a482ed955457f58d370e099b5fcbb98b17f65c6a8529c60bb5fc5ed8907d94a30433ec49970c15fcc35c53705146aa0e685710a51be38cc10df0c3316bf97b545910624b896a2ecd561d571792ee1651652e25695d0dcaf2a69aa061aa2b28bf9575c4ada1ac38664de99f5fc326bcaba0d8aca6557f326a88182bfae2aba6e0bdaa22e2aea6e2ca1592ae5d8da17f2ecabb161512ba2feac9222d4af3545ec5edcf17b272cf9570bca72574af38d9153c2ae33abc9650c2a920645ad355392f6bc8614bcb5aa8922e881fac297b544bc95d17b2e21aabc9396ac55dc1043551644bcafe70830d7b19f0cca72544bd8bdb4ed690d5e4272544bdb5ab286ac548c13325459d5c4a50d3b161575c45ecb8aa209133ed3af29b85795d38c6640d916a568a54e4bdaf286b2a0b5354ae8364bdafe55d0d5655f)
(br 131
(k 8 14 0x3c87915ac88ccab6618b937c5d8c15c430c644618b937c60aca18678832e60989342d78bb061b3ecb95ebd8bcab633e16acc85c9821c216a325a90610b56a461b2e0d515a308b92ec33ed5ab657aee326182bc820c59b56bd98b0315ab1fc67d5b5dc37aad9972ee5ed5766c3425942bc5faee5c58b19f17633ebdaf20c967c26c6f99f5e45e56556d870d5b2e356bd8e08c39721862cc33ed48b92edab62c3562e4b505c9ab69c915e55f5742ba2f25755f2d417956cacafe0c115d2b4304b55e4664d5af6af8ae9ab02b49b5e4b2ab6c39be0675575945e55d61c594c39790b55755f3153915d15b1792b25957f0c317137d5764545)
(k 9 16 0xac8bf99f192ad815a488d914aa88ad857992365454dc56d870d915b4e55f0bb1520bb374244af9a69c81365f8c92ec69a8a7680f12a2acb22bf9770458d315ea28bcaa267d7f6455b2c615b5e4b8b0e2c62b6a88ad97b0b8a9a65c528dd5fd454dc58c2f2b087eafea885eda10ca9872f2bf99f56cbba72af9861375fc5e45e53956c326adac2193312ac97958cc380c31b2654cfaf2ad9594e55f0b0aee0b361457cdd65c584b898756d572d45c45c5870579862fc5c4c39762f2ad8a554456c67c1796adad5fc6e97b1795dd5f4e54f02d48d66434c8694d0b31d1304021c852e4ca966698c17245fc508ad9720f1324a5182cc9fab89590304c985ab3e5c8645a157d7902d53756ca682d4c156457cab81ac5f91a60808d664b54dca7ab65cae20cfb52d58c5b5a67cc8b525655f0e355cc98de9912f215f685593040d564437a57a6ed59795357b01e2489aa122cc833e7898ad0833e57987245896f42cc4d85a8d918acc85f83b9763643125e4d5245870b70d5a6e61d932bda90af05aabebc8cc98715ead8235712f260972bbaba10d6941822959d1faab9591790af5ec5e4685713046246258b0d916a2bc60af2bb867d790c15c469c6ab0eadaba93886835aadb0e1ab17ed3b3eaf99102e4cc9a161d572beb28af83045fcaf99f2cc6fb22bdab20d0abebc85d9911c664c60af62be2f23425e4bb0b337669c5b8af56d875dd5d4e525)))
(br 172
(br 175
(k 9 17 0x15143c8a816a3656363409d3b4a7a1ea88a8ab610d6643ed8d2f231a5f8635ab3321be5faf6545153544545446b19e33a22a648d9038c85454598eb2fcb705fd81674b698d1acdf17f11e65cc59da5748a9820aeaf63ed9106fb1abf8608e55b4454346679be1bf544ed1150d9544fb614d555c2f65b8c11a155d610768fb684604608f90d96856306fb4265c6aabaa182dd0d0c55ec304275611ba7c81be2cd7f3b46e86eaf61915ecb197f0a117e5ba1ad08cb8ce9b70b16346cafe67d5b07190d64437c37c6eb6a0c3435915ec36ed38df0d573c434cb9a76656d0fb036ad6b225b4c69be2d4664fb3543647d8ca98d32225c358d92d417b31a628d923cc34357f455390d09ca0bf93ace8ed069b4ec283b486af25fcceb42c0811934eceb42c0aae2f63645a89d09d38ccb83b4d690d5ec35a4357b1b51b7675575fda12b69c8cf98b1a73166457b0911b2394cf18b1a7322bc98118b2f26457b19f65cc1575250ca85ecd09dacc8768684cbb3a3758105c8b317e768df634c11251be5ece522aab831a6f8ce8b33b5990df1a5322768dd60431accada2c20bb2cd7f5ed390bf1663166186286a9ba1ba314c31725d837eceb165c4315816640c519e35470942bc85faf6728c597b1a365c5e42f2cf95762c604bc98b70c62cc8af65d8c09792f61164f86759f32e5ecab33cc15741220bb1823159770cd1aba1ba6186fd7b0d568cdf0e1b2e19934ec2af60ce9863588762ced54507)
(br 155
(k 8 13 0x6fc37c83b3ebca8a0fb1da2bcd50534d55e464c375bf37c6ad0d20ea28326614de96a1826ca4a93afe5745754f0608c6b126f8bc8a298137d6158c21a6c8cdaa20c563486ac618221ac282ec92b9e176a7b1618241c2ba9290d53d9719d58c6746eac2c08de95110d20ec6862cc120e49486b020c137c86ac60bb3147dac2bf841c41dbf19f182de8d9332545bf29c71b3624a0c124ae9b3e37c3546c8c10c127c2ba3045ab3a644bf060b3e5745a8d937dbf64c181304a28d96840c52dd0d5457f0c99de53c21accb7618218283b3e16658ccc96221d975c557)
(br 200
(k 9 13 0x674df09d3b4d551429a0a137cd51baa2a2a5441da6553904ea726f46099950c3548683046a9da664c59da37d7b0d535662c5350d5e55114d29a6348b21abc837507179354ed0cc9b7326df9bea283c4cca860d519e2746e9da868162d0a1ab0a72bfa1e24a0b50d5495972f2c98b70274d53b47d82d4bdb02929795fc31a2d4b716d4e55b49c0d557432665cebaf61babf9c14e50f0d5024579182c586d4d517f62d7b5349ca2a1a15ec1ab3557b06ad7b534c98cf62d5d4954f02d58113928ad0ac20b93049283246faa21aa8a865cb326260b0a28a2c26081baa29bea8afeb282fc789076fc1992e486b7e53827460b7e718c6868c7db1a575cf18d262ccb160779da3ec92ba613934c22a8695d252de9996fd930b313a0fb1e2e99311391e286b761991e2304a799e43b2eb68355bf36a8a8f22d473c9d15d34c78835486a8a2d478b3231a15d65d991be584c15c43be07b2ec678c150c19e53a1adf8698cc94a0d3192bfa1a06a8c162d4f0dd0973545b8c143cbb0a529e718a68df076b6a30cae9660ed34647a1a67bae1be354de98d0c91ba1762ccd50dfa866f93a13937a574c5915684c69823a632ac590d5446b0ed1294944a4718f16fc9d2a2304e996636a57461860aa26658b06a9b53b453925434bf5ed57)
(k 9 18 0x275572fc5fd972b683816a395814943b48683f8df16121a53853b3245837d715443425c8d5395570355850d516ab898b55c92927694fb0bc981143272bdb2e1930ccada6157b6fc376cb8304a2b0a5859316d2c26146645b4b09861a16fcc9b6ae99975ec18d3056d185342bdb16768b196d18531665d7b655570534869973646496e30214d215515e467c6ecd597b5b41666aa9a374df0a133a1422e4f10dd604156608d51ba2e55104a4a73045aa727682ecd5115684316a89152dc58c8a98d2f2dd92a0e541ccc98b2acb08f117223cc10970972ec544ab1666a8a8af20dd41d951bb055b266786a9bb326df86a8b96acdf1ad7f14d0df0b90bb32e6a8f1305570d50d555d510c2b5619931abfada0a15346faf69ca9e059a72cb99f0e79bd17937abd9ab65c3f837d5108118641c16a674b11926fa8a0559822e4ed32a32a37cb14e4a75fc2e24e8c91822cc36e5756d1955c5bb06191e32e5b82e48f1366f8fe3326340d35fcc2a8a199272b6972df8a198b12230462cc30c92345c8b097b316729da1bf5b4b09970b70d937c6e8ae2dac5872a0eca83324a56d6fc16e728c965d5d29d5766c5840d5182b1a86cb858581069b166146096132ebd83b4aeb163526d4b098537ebd8d61615c48755c55c6a8bcb260c12ecd583945c9793046a84e5d76ac614a19796fc6b5ec1aaa1b2ea7b4a8780a6af214e6fa8acdafe0c1354bfa9e1ca14e3bcc104ea2a078b4662ccbaf637ab096d3054f029cbf0b3354e53ec2c22c26099d6052505ed853047296d2fe0c52fc588e51723f82da60a520dd605610274c51bac28ceafea294e2ca5c4b68608538b32da72af61823957f33cdf55d19))))
(br 95
(br 214
(k 9 14 0x769aa53424ac9aba16529a56d7f16e29a574a14e4b1861cc8a9a37c0c39aabca9a58464c1aac4b0e92aba2c2a8861d7917b2f23ecd561d6d16d494b0814abc9aa1f61aabcada3421772b57958519057b0e86a72a78a48b1a721795dc09f16e5c8b68b296d4e4d518ac3ab692871864cbfab65ed915852714f28a0d95754d0c35840af1c6bd8728af1bf1c65e46716ebb8cf99356d5d4940cfaf233e544a798a284a75ec1bf515655fc33ebcab615d2f26c829c6aa92bfac66fa6e22a0915ec0b12d51558cd50bc97b16e3046faa2b082dc2ec719660914a45c80af2d5812da479c62ecc119eaea4a0354ad5e45fc8b53c7d86e9861ba2f2634c38cf98d3555b37c0729becf8e099d0913a2569aabc82d46c8b369d6d61d5b05c96d304598cf575250bc8fb0c88c22d4c697929405ab4eadb0e58d6d35416a3eca538d150e330e33c19e478b75450d4e55f0bfab62ca28a56d7764454467c6fcadaee62c252cfaf6aea6e29a1bb316df85d8bc98b6fd7b574a881724d91e062a522e4509362f233a314bc9d62d5bf05099d0e55e49b67d5d0d55455b61c0628fe2ec678679721a5790bd91a2d45c8244628b5234bb05b4c12445c99e94aba05cb7e0b961cbf8a11871823957956cdf17f2f6678dd4e473c584d8b160489165d95b172c386f8895ed5157d07)
(br 200
(k 9 15 0x60ae2a68df53c16d37c5e57f18d1c1362b686f9a767d5f2eead81c66655b5e434e478fb1be34ebcada5854f4e493867d952f205c9aabcb0e49c41c719375ec192a693908f19e92a9e0e7987704ca8b90b92ec6793941c38cbd9a120e33d2557d5d1610b71aa938ada6e0ed594b0820e30d9f56c6c47dac24e83246a95a1aa8395ebba8a1075ec21abf97b5840df1aa4886a8df634a2afeb284742fec499541d7956c23a22abd86795b244649aa1ba1ba33d0d4e45ed610bf9223ac30d8d15b1d617f3558d61cbda0eafaa22ee684838316569ba18b244d51725d88a90716e3f83eca7925294e30fb26c4795d35411e308a720c22a6a95d62c2c26eb4216d4a47c8d518b1aa6e8625153250702ecaeb16189354a28a292921acdb7eb697f1451074557122dbd12921a1ba2ba62cd9ada574b8b1a594d52ec17129a6a9e24e4ae88a9b32f65990d1726a97621a53b7e0e0b125fc37d193547892956d8702eedf9312342d437ee99a35dccf5b4b88bb89d083b365dd390b89aaa28b89315758d06756d41caeab616a15d62c83a8ab2b3207c9396341bd58539685250b693a14a634d51ba0912da2e49d0a799e4795a8c83126a8b295d4dc9104e96d53c5a8df295153040dd654192ceb0233ab297b4540ed2b4c499e3550d54557)
(k 9 14 0x465452c6a68b1a7256849c8eac2116ad9821612baa79632ee2ba58429e18a5395b575254dc14a568c12b6272304ad927584b1afe1f82f2c3ab658438cad822d19119584aea72a785347f1792ba514b1ab69b8342aea4a0e3604b095d1bf0b50c1294e319e0e30fee58eb1d31da22d5b69d794e55f23c2bac38232bca72ad8575392c21da2742e4c11a54a55b57c0a7514adac6011a3fb7ec4ac656cafa2a17956cbd9890a70cc8b55e55b4955d4dcdf0094af25349b61cb0ab60b95e4bd98157d3902a53756d451991822e434e72af22f24a4c097132a66d7b0c499d34eadb0e0c499d34eadb0e1291ca5e5bf1a3186ada6ebb8bb9812f61991ca2e5812e2c580b9205991ca3f85c8e52ec2d4608e533d7957d5d41c1be8c81828cb42b0989119534af824aa6b1a30eae9850ca95d0e32cc664569f6d084951956d615dc4641c6ada9a1cd11933c71b4208e91ed78b356d615fc34a61d771eb1921a133c71b16af8728ed2ba4356160415acc95f15f18529ee18c997f4dcbb0c50da94558c60b0a1996856129ee98af85298a65432a9bac661c868c145432545614a7b7e1251e414a6a8ad1724e852931172609c60c6a4acc8275bd2c66646659b4dc06fb7a6354f1866c8f14655b5c557)))
(br 207
(k 9 15 0x18b21a66587322bf88392708f19e37c605494e55f1710ed0c93263546f8e54dd4d20ebca8a0bf96a494618c895f0f128ace8c541d770b521a19d4a50709494221a5ab0e6441872fe368af354a2a32bca72ad85e464c336fba0ebb8df0fd0a741c6f8644d790d3b48cb5610753486af2bf8838df56d45029833c61a1e645075dc66c3b46fb425e46bd495fc1664357f2f2ad8bf8bc9912fed0a9e20e5ec6ad810495ad17a674b51ad33a8caf2afa72b081be678534a761d0f1152fe3f4b0837d611faa2a6e57d6306a89bb02648605375343f46a88f0af15a3545ecdf325891910cf32e3e84e4c51aa1aa4e59723c57c1312e494b0e538cf37d0f0598d32b69b8af8609875dcad89b94f64c5318714e33c30467abe56c5ec2f2d0abe56d3737c4dc33c60a9e139304305a157c8f4955d04e52506e8df4e4788c1465a11af1af68486ab60c4b0ea680dd37c60a32d09892bec2ac60c31dac8849591060a4a8c987534ae8929952ba3220b366cb19bb734aeb4210d6444951956d615dc10729ac89875dc27462ccb9914955f1952bab0b021152ba21a41a6e61c61d07086b025746151557c3f48a9450838c5624cc8868c54a4b5094b0e22a514ae90d4dcc97d43243044fa6e5141927ea1a6e823c609860fd34c648609874a5250699fa869e219937c5a9950fd61c1fae498d49419978c34d5f3f478a1a1521aa1422b49d18264a2ac883ecde9aa6c4354f1152665195c557)
(k 9 18 0x14d0bfae2c5a9e332192bd85c47e992a782ad8157c3026a5af0cf2f618233cc953c1816bd79352afa4a17262429d790bb14e65d7b19e2f6584355bf0624cc8b92b46aa865d8568fd65d4f05e5a732e61d4357d0f5740166e6b52434ed6ac1be33cbc8b334c3b4bcb561790c34a5ab41d650d5a526655b5fc57420eb2afe0d5b2641d7956d3705b9992f28695b5dd45010f2eda12ccd89952eeb0819e61d771be5fcbca0ead832e5c99519ebdaba1a75dc3547d9435b42e492aba17b2fed095b5854f1b1302332c388387c8c120e4e8768fb186598949be21a1ab6755b7458d18121a66419e38c86b0218233c2e507635cf15b6ac41c69cd8ab6c3af25ec6ac6ad812f6b081a73ad7943d5d57d390fd0bf97b30d612f2272624b0830464abe92aba0c330e7e85fd6130e18757d6d2f29cab69386840d56fcdf66c4e4aeb12b68ad8b35fc3244a4791452a5710b08dd32e9c86ea325c4caa8a1c2949862f424a949191771f65fd393541425d85d9aa0d620e4d8fb37c2ecad9971c65b99215a3f48a9071661fa022d8b5fc9397627cad3742ec06d1f23f9865684b9152dcc904f9c614a59812235afe5d9aae793a0534bb62cdd1be0fd4a431657cfd43429a574fd3c4c903690726c3c4b30af8f12ccc4b2e0df16ac495d56c1ac4d98b1392ba5c9766ab0e08b41c574ad21a04ea8a568fd19e0c2b46af85c8cf2fe56d71083ab6cd9be6184356120e2141bea295a2ee2cc5284e95a1855fcc08ad14a2e5072b60a56d456897434fd3240cf2be9c8f15b45fcbbac20fb1be61cfd5941f637cfd1e22d5712ba6ab3232e38c584ad98b1652c256c91071b164dccc94abf8cb83e8f114a5d847ab618d494e3234354788e333c302b28c58b35b43255d49c989820ed1821722cca68c13f45694e0598deeb8b914f21cbb0a733c2da17f585a14e4648678f94a5252b61aa28a56a321393b46785989719e9289c8fd29d0d34d57))))))))
(br 118
(br 175
(br 146
(k 9 20 0x12f695612ca488718bb19e1ad1f297ac259c5885296725e58565634172a083f80cf6ad814bcbc8d2ace48ac27282c25b4916c41811a535abc922b0b3e7884bd290c931aa0859cb9584fd16504e962ac8bc9655841725f99102e5a7584bd9911796152f6341761762e4bf0bb4bd6101725ed8b2fed2ac29e8cb98533a18b2c2c08bc84b8b3615a72f6d2ab2728322c0aca4f44f5613f418d0e55e4bf1794bcc8ac22c29e9e2ab8c88cf8f11faa08b8a7a18533a695a70bdaae18233cadb0272ab2938314618618d5505791811812f2ca98d5846045b4b31be17a435796441362e4705a721a4e8e5654d08f10a5172a08c11c6bc8ca98d0305a572d812f6b083057905d8c33564e8c1584346ab9ab5b59107f0bb1160da60b1a0796ac728bb182bdb5a5f83f58133e5ec162d69a11873025dcc6ada594910788d518abc8c68fd5b4c094a35a5b43f4d99a1694b282dd87504b959c06fb3ea08304ab0c117a4e82e4b317a4db4abc86aaca7486d5a116106095b23c838df67c68557604161322608b30c11e5a1072b4283af6aca72059ab2df8bb0b32eec399719e1e237c4e85d89d30ebb837d6113a7c8cf6ac2ae0fe064ac24e8d52ec976141662845592230ccf0c398d2ac55cc6a6e09d26d613e4d3052ae25642b26a98d17b2758b165052aca2f25fd5955cc6a6e35633c564c69652456130521)
(br 142
(k 9 17 0xab838d2f226a49651991a6b08a49612ca1aa18b5b4b51aa3152f524b396503596a4bc0bf11e9799eb0aae19f52563634c11571712ae9e94106097618267ac27886ac4a5a716327e6152f5b4a49652c27e85e4cf96a0b55e5912ca18270c2f22f22e5992747f08d1725d83144d96a354c88c593a1725d85e49d1fdab69c37e33d7955c2dc4fc599be31a5e4bd8cc85f8fe27e5db7e172cb85e4c09b54a45e4a08bf2e5ab41c5e4c6981182a1ace19116acc8c116d2f220e3059755d1357462ccc85cb4e5842fe13a83b1a1be75b2255c2f64280b96a4a49996bd7b354d2a7a0d39612e58d1911911ba2f2dc8bc862b724cb1a2f6122bcb3a6a8718c5191157332bc9aad286a96104889d1a24cbea2a46e8b09912fe62c63475af2d7874cd3af29f8568c50ad214f9654214bd837499152c685eda90fd152305b91925c82b4c138d654bc1f22e58d2ae1576bc838ab97b214adb2a25e1071bec6afe172ab98a1be19e54aca89aa21760d5176a492932e595850c52a27582ecc51a62cc5baee0cf4a4d58cc85e4cf5443045a98719e65d493542cc628c918234cd59973f57f0c28bb2dc6f84a56d02d56d32ed2ae2594c29822a22f2ae9aaab82f2374d55442f66358516a2741823758d067af6c29aaa49654bc2c6604c51950c39aac6a920c15c53d0eb2f2aea860d33e407c91a62b1a2ae5459527a5d82ac3146a9661ba54b1a1995ec1bac68a9544850c12d4cf05b8b35fc1c5634b2b5ebd9953025ddab58521)
(br 134
(k 9 14 0x54434c6ea4213d252728c38679a6909aa1771bad58cf074b5260551031ab38e92a25b9229fac213f1fc4f4e305faa219e6153d2b448467833d2915d2b20b36159719e9096a05a9162cccf394d50a51361ba2745497e046995574ac93d2d4549660acb0a5993f34ce955c58c9f86155930255c33c59a7e728f116105b89d186c2ab219e30d654852f1591812b2b183a5412b26055d0d5ac2342ac867ada1a12cc2cceb19eaea42a18bc951067a82da8302d2ac219e34c5caf2564b509f95b17f27edaab2628488ad052af22e4ac96a6a82b4cf0e956cc68adb3e2b6bf82ddab0e933eadaee67cc6aae6441a358d575dc6444c88f16e759a119f0a9294bf12e2cc5ba5e9f8cf8699d2adaf20c51cad095b1a109d2dc2d4e960437ed0af6acb2a0bf19e9f8485990e332eab89f8e32b6d296e18a34a1a5634c3b4ead91e1362cc33ce51872c617e59d770b3b1a0bf2ce71b0e9f85bab65a9aab681676353f5b41723a5a5342bc833ca0b5e11e2dda15ec2ce3f9971c655c1c6b39212dd7757539)
(br 144
(k 9 15 0xc95442c2325810bd987302d38ccafe52a920a898731461d7f2720a89fa6ac60aa26fafe17b30aa89634bc65c5daae9b82ae67b32644b88bc85a9d231aa4b0a17f524748635a74e4abaee6a94a0fd5fc9c811e67aae634615515841bebf8c2963314688c33ad2f2c205db425986f9f2aba6e14a17e0912ec9714929467aee2f216aa48529d2325853559502ed990748b717cd89cb34d61605650fd2ae2723f430e6f8fd62cab0ab8c3957714304166d39d67e8695774e4c50478c14e43f585157272bb96a9480fe23cc50b318a61cd5aee684fd3c42fed598d037c609f2b2aae16572c34d85605615b41be2ed7f2ae2865583a5713222921a7524ccafe55d853540da96633261ca52ce3a57f2aec28a89ab0b55ed6106d57f2946a9855c5a906987599761c332c2ac61d23f4294d55457f17b1aa1852cc7c8d519eb2aae50cb0b2a0d59be50d872c21f2615575b53d02c464b42598b69821862cc5baee0c54a4eb0b32f21ba5d83759761c678354bb92e2cc5dccf34c1aa615a92da1bf61559305570dd34209d1aa6e9363ad431a516d2d42eeca959354342195684fd3144c84d8b3354f14e55d)
(k 9 16 0x5ca7e11a33c5c8b50c50b560427e27460b16192bc972cf8bb9810c530a16ac69721a76146a4c09776d49159c6043165e4cbb8a614b56049b18130a488cb837c9b1563f8604b51aa12a26cc52ecb93a407590ad3b0a2f61720b95e4c2922d39aa0bb32ed3939315595741362e4b50bca72c8831a3f5ab0c3172615c369c1722fc6ac872d5391ab18a18d69cb94fd670b92fe33c6353f272978ab83146ab4eae9395656d05aada1873547eac609b354172d48c5ada5a8609636155d4f40b18e93f5912c21aa97aca18d4fc2c665cc39ca97ada0d53a4ac8cb9873423ac67a86ae82e42e4ca9aa7495906646ab36c699713f1a35846aa5eb68b08a5091354166b697f016acaaf25fda318d342bdac297aca9c8b08c298112217618b30a5da7e2f265cc29665c81726ab4e18b32ebcaae4e5595742ae4e4ae96a3165fcc28c695d2e4d505c9fa13f315390679f261433d3f2d52f5b52904a5b10b333acc8c28d31822ccfd0bd99e78ac60ccada5fd612b22c2614fd1a132a332ac84a4b53226856d3c5570bb1576141766a8c341c3446f9d637411a8394333d5d01cb37d8b644564e29a51a51becab4ebf9710df8cf1bac2af6a8a7a878bd8e799719e665b118d302060aee3e4b55fc5dc2eec38c12e472abaab812ec295241c244274b92da3225945a8cf6755d5045c4b68c397b67458465c5eda5564584b69e22f63165ed5957557062d0f052b22394c2aaebf8838dd0e3614284e55ed514f513)))))
(br 155
(br 168
(k 8 14 0x7041fc6e98b18a548df73d651831d25e5612e2a284f43c5795141975fd45028a619bed7a9ab88374a91a61ba6f862cd7a9aa0aca5757b29e037e53b2ae5b26bc9710c317e1a73169794e38d7b16565c1fc71861b2ebfa8aaba2629a1712ec15964d796fd5729e1652b4ac817ebc95a5654d072879294489593542e2594619ba74afe868304c2aca5e4b8864d95073430db9192759854bd6514530a12f51477b36122b2ac25c57b1930c130a778645830eb186bc96530a97ac60ef654b283e5955e4514b2ae2336c2aae19551438d630648d55157105989b3e41fc539d6b281d6caac256418a324eb1aab283ad6118528ab88608bb16616629ceb595cb1ac294348a293a594165264bf1710a914a3256537c5d8fd3ac815fd21)
(br 162
(br 119
(k 5 6 0x18a4bc5bb2e2ed5705daae2f65dd4d49419155cacaf28395b)
(br 111
(k 7 12 0x69b3e5e413a34d570e51a6b0af6152274c31562fd4d1d6b39630699a536eb2afe614cc8bc9ca3f43e4d355c19922cc50c50c515a698feb39636fc167694c5066525274b282cc7cac2594e55ec7e96360c2b22a4649493145ec2a4bf274292628c90bd9672fc9d6640912348394d314e517f2ae59c5e4ac8bf9672f69086ccbdaae8996617b19289a9a6996329c59c33234da55e55b)
(k 9 14 0x1d2908a695b1e40ad966bc9833c45a91662822cb31521252c24857b24e4e9a205714e56cb31672f656c5ec29cc5494f907eace15a2a55b534d30b316e1ab1e4485630f1166c19971cc53853b564598a13a2a4274548eb48414e7594d1e4d10cb8a72cc3a4f934c152628d104598a5d93d694bdace16e30d594947e9d60b92ac6182b27298a16169cd319f29c61ac259d7b494f907934a19f2c4b3af62f61d2b895943434c34c5b98a30d135342c244cc5176838fe0749766e8b28898b1b56bd8fd32414e38d7b3441572cc4947f0e529c5d9636fc1592cd9f34a58c7e92760c29a694b2af22423a5612c60b758474927565ab3146f5fc39e7596304d8a51d615a72af262d570928d51651796acb1a0e4d8a51252ae58c585ab3ad7f0b0afe60cb395b22c22cad2f2ab9831712f2bf95b20e574adaf2565ab0bfaae3a43ad25664792c662b4a1072ae20ed58fe38c09d585931790c3584b896341d9f19f0cd961494a702ed67121595790bb1524d98a59c748838eb5e5616ac2947c8dd16671afebd8564a51d207f6fc7185fcbd9ba3acbb2b6ab8cc8c8af20eb5e43263ac9d176b8aae5dc19909d1cacfb4ebcab692a4e5f8324342cb8c32dc6ccc55e41a55e4615613147eac6157654c298b30618532a62c17e615ab316459832c662b4a3f567067d612ca2c2b1b06163684b08da99f565ab1612ca161315ab33258da51fa2cacbafe15a6540bb534759991ba3c8a49cab280fe5d88f16e29dab0e7af24e8c29cab3829c324bb34a3549d08d152314e5584166bc80e93146aaf2ca9650b31d6295a1485635ed2f)))
(k 9 15 0x16131a7e874a1a19d584c28a6a1a10d564b09714a459467c2fc97b4a645610c298d2f26857b2fe5e5a558467d4d069ccbaf2d297f564e50bca9a1a6199684b8af6b09e20b10bb59d613f52555c2b22d4bd98a2f62f67495937c1226289d159304ef067cd2aee55c609de17229c6545cb56bd97e1be59c394598b74a45dca0ac2535ab1c6bd8a68c5aae5eca714d6acdf29e5dcd317b2ce5dcc532e8982fd570bc8e95ec564192bc97153cd316ea6a1aae856525282524aea4e0758f93152517f1850759770a73047d0664c14bcbf94ab2af6a49591651851770eb182bf8a5594fd0d507797f4bd65565630315955e42f2c980b367cd516ecbb0a1935c464d9719533a14a305b90d30fb18660b4abca4aac93d16317e18a5d8df1a60c365cbd830d630c5664a561424430ca501d2694915fdd109e8915ecbcb32d0852893ab2c29821be29c294bf08f14e6985ece918237cc33e56555c5ec5dc910694bf1debb9711632ce5dd955846841664d8eb6540df5eda12ee3a4304bb9856a4913f42fc6f8748df3745c4d09792ca11a49d5918a2ca6142b2939655e4913055757521)))
(br 135
(br 195
(k 9 15 0xc19855450d0bd90d30ab88332ca985544354a1ae20fd654434a70a71a6375b53060868f116a47ab62524346e94e5688389490d29cc1986c0ac69e829d631812f2729390749ba34c62aa22c6176ad8b881669093a74939294d51831832b65986297618a1765e5572c6619e2a68314326539954a5571990394b91aad3a82a89490315834354d055cb969ccc9490d53c414eb195b7043554318105c8d56142e5075458b4f415b3c5290c2a8256c86aa25251305598a10a64855929304055d3964c7598a478df20430a5dd5725e534c314d15729a978534a73065b8df6d5215b42927e93913920eda8a493920e6185fd2162c5e47482ec52a5e0d3204e94e49e8294b70a88d6558ab9512cd2135429ac09410ab9521ba74aa225e3a43a4d31d690a1ab283252917213629a62cd3af64d96d1222e4b897950cb305ecad1fa535af11e0b54f50730c41c41d7b0d518a2e5432ac4e47e84aa0e01dc91116bc98a2da7e9660b69fa5986a8c54fc3f462a9a0c33f42d4c541cab0b19663ac2744887941cb760c1132dc61a0e3742725990760d9708399929a4e4ab13d0bc96ea69430b54e50d1830eb55c2f68993d41c9ca5215a2d47e9392e4a7062a5222624464c9c84e5934349b34c3261a6314df16d55ddf0628df26c6a83a49eb3619326d8129a6991e5981065cb320d52245a9394a42724494d09e9ca274b31d68696ead8a69070a18ee0ee2e5412920dd1666a9654e4b102cc2d410aca87930264a0e94816a598dd654c0a1a4d81dd4d05b9aa3153901dcd318a5a9a54a49104396a3544e4c52e4e90599a63553d2ed5d)
(br 174
(br 200
(k 7 12 0x1aa584c98cab161dec1834cb515b1726aa722b63741aaca965604bcac619e32a868ca9aabda861632b6a29fa0b956c16a5cac635e2c6a1a7a06aab23a5635150706a995342bda72cb8a1a4e34265cc581d25e5455942d41e45a932b8b322e21852b6a29722e2938cb95b6549d09c8d7979515a10cb99351419ea2ae25e4bd93234233d8b34d57)
(br 160
(k 6 9 0x31661416e6147e98b05c8d541d6d60d3f0b697156c0e964d71042a0ec1ac62724889b172c98d519e6157b65c12924441cb91271de0ee5b962c1816e4e97635432656c9b34ce906a93a2c2534d344d77)
(k 9 17 0x1debc8394a18dd30a20edeb2ebd8272e1b2e1a62dd3f56c56c604ce9853161aa4e56d5644a434d7b3321aa375850619ca08f21cd31bac0a7a32e27465cd3485571130468b720e4e8e50bdb8e65d0d24ec18908728d344ccf2b6bb8b0949149265770d327ec0837acab2e60d2919710727ea2ae2748ab85dc7f41d131830b193633d814f42c667a4219558c56c5853d2424a5812f20fe2ecad8cf32e41d770949792c26a8df19ec18949211ca19ec2883b061a7604908aba52bb81a6749574a455ca68b1342a2af250bea3425943a489b020e56844e5655ec41c7489c9611d290aee0b94e465cbb9614a583094b06604172605c51aa292c2af628a485770c1a8a485792840e960583145242bb8c098327a4845dd39654604bc97b18365c19532e74b5256d774a42726a8bb983515652d5e112902dd831be50d452c407b166a2833ebb971654c09454a49b0b51762742cd452a25c9d21d60cb9661ece91be2dc9b484c908f0bc9aa90865cb320e535130bda0e50c5ed574f44e4394a891a2723548398a2727eb067889e8a29213242b4838df5240c52d44e9660be2a249c872ece91774e4dd6bc2b6172664ca9fa948c197b0428955e4cb99d0bb32e6aaae18b1aabc9972c660d4501aa4e8d364cc19975b4bda72ac827e2b65996a37c0ee21c9d2a2354629765c89c99917254453c4a4a8b0a2ae2ee83af2df8bd9772c62a2ebb2e19b5e4c297756c9b0811790814e41665a8bb4a4c50478b72d43065ecbb8ee2ee939766a85ddbf32e56cd3244e90c297b306a68bd90716109d41d770b518a34c2746991a2e42ccbb9caaba5205cb2665d575151306186ea0e50d97072af62f6acaae1725ed614f42dc2eccb9662eea68265572ee1226a99e544c18cb8bc98562c8b485a5)))
(br 182
(br 144
(k 7 14 0x65cdfa5e3bc2dd7731619e65c19e6f8c144c33d2f5fc17f37c5b8fe0b337c6099eab8b094d2ee28a5457f60c544b186dd2f29e5eccd98b32e615950a733d572ee305e109c94a1bd2eeab96a0cf55cbba8a6185b8b098277b221161f2534d303248b2a2628d32dc2fe60c8b18b2c260d514bc18351434d4d06292e205515fc18a33d8b0c918a6657f18b2c2a88b09a6ab83156153cdf0c58bf8c5584ab033cc555d29305a5)
(k 9 15 0x15702c29fb1a5ed41394304f105d8c592e6a8a1a82a8829c678b955c53d9314f60c29ec18608354cc9653043549d64d7b0d50f1182528b55fc6b1b717236a6559309d10d5357b0de86890a2d5b95fc7906f5b532a86b2e9c850c20eb1b2ed38332b0a8a5eca8850d630529aa395516e4514a8b4abf8605971bb366bf9bf5ecbdb42bf9b32b665c78b4a0b96047c8c097b4a4ac9991e2cd8cb82e5a161434247af62f665cb374c66c5846a8f15ec1ad7f50c15930c5cb761b16ec790dcaca6546f5b30dd1a630434ccf66c1662e4bb0ad18653bbe166d390e0c11ca1e230599684685590c2aa2ca85d8a769c6b62d574f42a4bc83e49cb4aa68c59a718b18aa2aa20c1332ac94d0d52ca53469c35541615515ec664b094517b54429a545390d9976172679834fdb906ecc5a7eb0858545272a6859545272a8b4abf8d19830479c70c51c741cb360c2e4728a29956441ca5c93d25231aa2b722524f472b4a53b4e34e21a4a5bf19e0b51aa9eb72bfac617633c3424693d32a252252bd86799521a395936fc684c52b23246191a3169eb4e538252ac9451a1594cf1291829e8d0b2acb83025e4a769c17226cbb19e27e27eef94ec586fc8f08d17221a678e529d7b0acb0a054b1a5e5452b2de851460a52d0b2edc8ca8cf17b19e2b2655976dcc5860b42c8833c4d8b365c32ec583053d28ad083048b2a2394c529d9b55d2f0599ca16a3046a856cb33c53d056ccb96678a522c23c4a08a695b4355106f8c915a354079605a90c35e54d3325443c48698b584594594851aa0c97247ca9a2b4192d5ac2d2afe1854f429ccb8d539462cd98ad5fd5751513))
(br 162
(br 177
(k 9 18 0x65cb096564c65cadaee2c2c18ac92125e33eca8dd869d5750ce08698c93bd9315160c18633d071073a5975e41fa6addd3661d23f59719315965cbbb7a32e39855cef074aaecb96ac282ac3f4a88b72c2614fd0c35445b8e665c634b097969cb306157f5445fcc29fa1facb8b723c23cef60c60c0b32c4698e95fc8f56c4bc69c55b260b73a57704db7ebf87e94320e2f22f25c4e96ed971fc484cf6bc3a4c18c199331ab0832eac8e941cb0830da74bd7950415756487062af2356c285a8d31663741165b98abf85a85498a5285a8cf98a16a274c926c1662d4558a93142ccc92e4e91ab18629c29cd799e2c23a461afe2b2c29834bda50a88a8b06d382f25c4b919ec9aae67c15964c65557614a198d1af19e6541c13bdcd0529deedb2650d710ad2863a40a92c4d119e83af2cb83f4778b760c65c648d31fc65d5b19ebb81baac9771e4355211c13320d522d7930a588699d218616622c529fa2a42944b9de2dc5e45290d29d830e91aa5941bae08d094d22c192a6a1ad3b560a72e46185494314e5599e16e34c4d8698d123d5b5fd91)
(br 187
(k 7 10 0x6aaf256c1867eac2c195715b2c22ca37e56d572c2cc82ae5d95b2ccd364449c1fa2dc55d272ecc901dc911065b9273542d456ca68488a54fcbb3142aed398b2ec3f866d5756c9b0bf9762feb285d8b355cad922699d20cf1862dd791de1bb3165fcd36941794e5990c93a45e4bf8d509b3a45b9a6b2834da558521)
(br 191
(k 9 15 0x6ccad9830c598306eb7e3990d545710628ad14a4281d2629764d93629434c55186356e08d5b82bc8f92726296231a2a2598629be242a48a91ab1a660d392342263ac8518b34e4d812e59b16524b13243141de26c3b97656cb71ad4e4b50c6b063026acc6b16306d39bab2825d830e93065d95b0b91521a732435a459e2588e93f41832b6deb2a69c524649211d2b2aa2b08dd99305b8d56acde8deb323c5590354d12e249c3a50d5646540851d254b7ab8951332ab8684c6bae54434d2756d79052a8649c534748c32a47e8938ef1fa45864864848913264b309133c1922b5a1534d30598c90a944da92b21ba2dc649d2a8aca0ad9af316588e93f4356d39651b71853a5955456164434cac8484588e932eab9995c429a6189b1833ac16a60dab30245856c9b186136eb823dab326899a64fd650d31d525c6184099f1210b9186ac8f233e30cab96239667cc19d2b88344558628d32cc5699e65cd581d2cb8fe15667a2636262d83595cf14318616633c538c354469c60c8b0e95443a53f594dd0468f1183324b11d232a3569784889b4848983226f55b0fe569d2a8ac2cd85686fd1315ad08c6ab60dab7e65ce92262263a5515c43569c8f915244c1a62a434d391832dce905499e31469a421a62dc31456b4289b9e0e95449f8eb3424e4dd594242c58978dd98b484a71e311366cc999e0f96b4b29710ccb4ee283924e4c54bc89b42342594b8af2d585c8bc8ccb2a7486650d0b71a67497944d5b585a5)
(k 8 14 0x30aa6ab212f695650e90645930e918a8386fd9344d970e94fc19964d9727ec1aca172584193354bb41c34c0d36bcb14e5275e55b005ca7a56dcd6e4acb360d799e27a6455b66d950cc8d326474a7ad78cc8d36446442a474a7a484978598e90b356d1365c22621cd31bf6649fb261a63a472b16b2b02376644d79bf1510c9b7ecc82c474b3234dbb19144d97197097186ac8478cf32e9084d8b716674b36b886981e44e97249cbb1d734e6149f8ad0caaa22b29f972394a70699cf564d78a8a5e678dd92119519e97861a2624e2e467b4a3866cc33cd315954444ce56e419eea9716459703bd5934e6bcc89a632a2b2698e56f4584d78ef322cc84bda54fd935e557))))
(br 158
(k 9 13 0x59543292534b0afe56c0e5182a18d5242b29615ec2e462c97186166cb8cdafe066da53946a98b1d2de88534a6442cc2dc9b172dbb2abfac217b286cb86e83c59530acd9b95fd7154419e0c316e3988f60c694d782d4609a529d810c89fa5842e453aa2c1b4e9781cab09852b2bdb3e1e2182d3837456b0232a594d09af5ed430b91e2141664d38664e52a25c9aa83b2e12973c6e96109098173ca89614346fc5858319e2caadb5e3021fa2e474b320e965472ac21d2948528b90fd2a24c8728fd41cd50cf1aa78b721e22e4cc85c90d332a8833d950b9685612521be34ce96957f58c66486890aca1ca3a40b5654b29a566d6104a48b0d126c6bc50986d18ca87896226c6eb2eb1b02023daf654694de8d790d1d2cab76c094d0ccb2e1e2dcab221a56c694cf1a5684ac82e4549fa3c41d2deaa2caac221a34a3f5615957f0d0b0253433c395a15843546a4c09a1585650b51e232a6cd511bf0a71666799766c2e4b08f1695595ed57)
(k 9 14 0x34a4fcbd9d2b08cc87485e4c5ab2728112cc9627e9aa5845dcac9830871832ee5fc60d7924460cbb837dc10b31bedaafe529aa17f5642fe5dc569a63142ee60d990dd2a4913a40b334aa8afe2a268435461982bda5eb0a720dca722d5771be53c3a58b04898229e17734c678c155da50c119e52430a694c12f2acaf60eb5fcc2874922a8ac20cf1760bb304679223323a4a555c06294a608b326464aa230a0c114a77b26ac9aa90aca1ca4e42fe166c2ab22f62f6544a55c42f6544bb0a54e464aca0ab16ec18cf58d210c19ca17734cc19630324629363ac3a4915fd511a51aa306a78cf1ab1aa31467aee0cdb56fbafebda42b082424c8a133c608c90b315a6a8584c0a425c4c53c54d06a89905ba5eb09ca1632641babd96335419eab943306b0a4218a3a429c4d8991e225e62aae0c09a625e6289f95b355a5584342bdab29c834a34d812d42d55906aab2908ac8528b93555955c565432c2a8850c97ac6545410485a5584ad9510cb9b51aabdab29cb1a0d2ac2b1833d570bd96324e34cd5565212821d22b22b5570e9585516140a944c2dc25cd55642b4e95441a6ab82ccbb3542a52f0d33a52159416534d7f2ee60c1915fd4358c5fd571ab13a30c4b96e354c90b8b6a1a6cf9d217f6d434d855657b1613062ca56c50b025ecbc9593942f6569433c434aad86aab29c8bc890819e569525e5130489aaac8264d51a674afe30a5e439467af619b37eac9131d22b57f55d515350d))))))
(br 160
(k 9 18 0x5745f92503326f9fa8e83acb71221d2a69430bd97734ca6a263f40d537cfd2868eaba33e08f67c6f8b769437c2b4d316ebd80f2bd99e548679a64785298b2dc1924e8d098b34cdf53437cfd00a56ac7f2dcbf19e12267ccc85699f36231660dcf3324e8bd96d3942b4489a66fa4aa2830e5b97e0d323c34a6857b50cc199e17e61c61c3682e5993221a6bd987684df33e92a72b385442da949af33eb197e2ba15126d5b05cb063069495b58cdf0a28e55b41aab19391ca778a28ae9396647296333d7706f9fa39418b1725dc7f5b4186324df3f4a1aba0a516a67833d972a47e8b751419130eb697e02d4b0b567eb0661c5f9be197332bb98333d3959d070fd1852dc324679522f21aa30ce79f64e81861922e5b76143624b8ad2a5971facc8d3830ccbb0a60cb71fad5833d612b2342614b29590a6a1a65c152bc856aca1a72a58559c495596ac791853321a724ad0af21762e4c186e885324bb1a76946ab56b096d0a732e1aa4b8c31721f206a92ed3b0ad58b75649d1610cb96eac8ac96114d30c67a1a72af616d51414d5ec2a56d394534b086e94d26c31a54979172b6a8a86ac62c6584322ac9790e55840d2b226757b2daa6ace29a674306dbadab1a1a9c8152b29720a9594b6a8a3c5514bc3a47e85e4bbb1a05a9e2478489aab686b57b177584356bd98d306b6a4a9ca9e0b91221aa7e8ef57459d450d50eb2ced58b09392e56d0c91724e456cb09ca0a295ab38bc8c198d4e45dc1a2325ab172b3a8a5bada3bc33230acf98759cd30d31927ea4a062d6725e488b935429a35430e5e4729773165bace5649134c0dd204a924a35459cc180c962dab59cc1a8a1a631a6889897e7295d2dd6d05b4bca9ac19591d2a8a1a2a216d2a260c5145a9728397e185306ae81e45c96e928a90c9183316ae9713f5674753f0fd06645e467c9d51472af6ac97749527)
(br 200
(br 147
(k 8 16 0x2ae1a6ad82ca565452a2648544ad10a2dcd10ac92e2b628a56ca89c6648d10514bba8a484e31f44d992374bb05642b458a727192e1452b4bb15b26cd30ac8ab9623a5450b124a3a50d30c6f05892e5642b671983354304d10c29513544f458959304ab13924a6182d45b8ad0ac922559c62723a55b34c8f5fc2caa895b2b2242574e90dd1d61d235469c3fba628a574294d5182df8594c138d2155c064c9d5ecb1ab28695d0bf97b2ee6655704eaf6ac95b5153900fe4eb7e304304bb0c10c15dc304a538d5706957b4e4274274649d6a2ab29297e0d52941aaa2aee01f5575945a9c62cac5855d6530a574d53045c4a18fd47417634c608a2b2e0608c93164b8a52ec5f9c6ab82f6c2a8aaca4a7785597b05c4c0a7a545632cad79770615652da5e5510c11653552155c2daab8558b55745b4ae88f17b2f2685572fc5b4b1ab29c86642b4d317118b14a718f130557494cf)
(br 171
(br 134
(k 8 13 0x2f22b63025e4b89662f4d30a8b1611a1ba5d8d3152688c91a62b4a76fc192d2ab614a3ac2a246858952598b71712b26a81a4a8ab61312dc4c4bd244d323c534bb81622b4bb92e4885e4ad14e989a63247f5fc0df9365986a8a915a528eb1babd8788d55b41aa69d592ca204988ad544bf1790b2985262cb96e0dab2e634325851baac94d5ec2eccb98519b6f4a69310fb16e3558b5b52f023c254b91ec4396a2eca88a885a8544ad2eca51632a2151264bb2e47f03cada5c41e22b4654ac96a3d85c9662ed630d522c5942f64c8d55655123414a978a695113929a2caa894a4c8a88993165695234ccf)
(br 146
(k 8 13 0x25c5d89497926d7729a17629a25c83936648a196d1362f61fcbf32e68865c8f15a15a4845dc5f8bb2dcc930c2da949610cb96d61468a8a192354b0a423f4344b686896d102a28fd1450b6992a69614849d6f43546183acb70971be294c317e0f1325712ee2fcb68b7354bb1e4564bc87796d514594b8899484324fd22c099515710b8a8a5b5290de997515592759905d85d97e7882da5faee685391fac382fe2b5451e2a68f919e1451aa3c54d1664d8ac8479662ca634bc8f15347c8484bd15a679226987e8d48bf3c45641fab29a1584684ac8ac8fb2f214e67b860e9594a69596a4e30b1142564d52441f6538678b71766a8468b70a6b02778fd38c344f129413d13a5fca70d333d6119719e4f4f130cc1)
(k 9 16 0x552a5952d5810cf1a2163116678ca9be5a8678bf3556d05f9a22da1522d43cae21a24eb7a0b699e54830ccf5c45b4d158c0ef2da5faee0ad132354bf1d2b88bdab2cca8a0b715d34c2da6097e718b69e232e5c4b685648d0e915adfaf665d7f17b6541fc7199773c9d0b8afe0b7564b96640ac9665395b17b654df15b32ebf9a60469662dc2dd7f34461437c973245f85ed952ca568bd98b30d515141aa788cc8d30d36841952757b32e8395b5152918b19717e6bc654ac9bebd869aca0e316a978df06f91e2fcc599774c30478a62b68bd8595a529a7195b32ebfa7a8985f8608608bb214e3094b2a1295b49e96a61462cbbaca2722841522854d1665b82844799e6f8509d2a298606f9663048d0d31a23f82f48f1a12dc3041ccbb96e5f9c60a8a8a5842cc8d37c6086f8bf4f4a70d565d130ae96a29a2dcd50988609de5b8478d617b2a2ca9650dd1424697629c15234c3592e0d32a48f17629ccf70c5b4c297b2f2615452ba262b6b2a10a515a117b2fe5b4a88d553434c6784c8e929aa28c9ac23556515c2da615510caada948ae96d30a29aa2b42d48b694529a1aab286a9651b43045d8d508f29a3046a99ec582dc5e91e0cf2d4b3264274375456848b24417e9e8bd02a26f9ba5dd610549be5dc5b8995149494e0d52cc788bd17f166374850855ec6a9512fc9d02cd291e25958713a5a8a7064a8a2fe34cf11fdbf0dd26219367c3552f2cd970648dd132a286e96a06eb2a595612525e8d50b528a534534d53c4bb26c5340ef1364c8e9594a693d3542ee6a9a114d2a42a2df82dcd565c1babf9652ece9054b425b5390d517615250ccf265450b6a8a534f129521)))
(br 167
(k 8 18 0xb69aa1fa5ed951a50df6347e8c95943163ecb3ac219ea1aba8e9251a51a15ec758a19673323c56d0bf17b1fab3ac29c82f6b395d534a889c9250e90678c1575430df18261d4d1654958b2ac1822f48f2fe0b523ccf12f24a192304a697750cd397f29c2d4a68b2a4a125244608b550cbf9561672e2544610a8a5e50c9291a5fcbb0ef2f62ca5fd511525f9c60a91fa34d4d2da5c4ae9e20c69a6a6862c74aa2b28bdae20c99362f2489761ba5a8bc9822ce5c5a91392fd5d3540d55c40fb332e197b25c574c099237474976654618fb73d8308f1aa2e2655a916d2fdab27417b5c58d17b1fa494b69a960cc12ca0b896534eb39932f6e185c5ab6a4d30ca98560c5fc3a5a75955158521)
(br 151
(k 9 16 0xbda1a0d5ab2bd8bdadaa68ac86f4c69850da94a35478a9abd943434161605952f25951d58c31ab08274bdac261cb286a8788a18649fada878986c382f46485b8a714a3c85b8c9275b504e92a3c452986bdace1a161414abf9a10bdb9a61d836d41aabd8fd0e36843f477b06ca874acab1a9a9085653d2da59432a30a5ec2457f5854d054b2a2956d0e91c614abfaca908c199517b5b408b25cc38bdaf26a87c8214f969d9558c32436ebfac21825caca8eaa20dc94d5441e2db9a106acd09924ea4ab08192cb82fc52a4a29a86b563c811e4da1a11a838a18e921a1076fdcf0ef6adb719318616630dcf65c9d0cf19212ecbaa2acaf619906ab7a21a3a5bf18510d6ddab274275515ec1a75446a4bc88b21a4b89090d6ddab5946ac0cf20ed5916664ef0db93abd81d2e6a9a5943a4306a69952cad4b6e5ed515857f1cf1760c919edc85b8c373c7f0868dd2a47e92e18610a678d297941c1a22fc853722c4eb66460cc59db1bf70c54860ccdada2a58d0cf0c319e4b8c18a719e6f8cb8c29fa5b5b70c19d62f283b9ecc8618758972dc1d6649fad59160bdab2c29af03acc91863f85b8d894d2a47e92ed5829cc19be0ad2fc32ee198b30c7f08d1fa2a45b8d51a21ba2cc479864bb7a07f2fc324b703ac7f2fcad12e0d61162dc6f8c592ec185c8ad1fcc373c9d59c5b432a5d9aa30c12230d7b2da6786a8d1030ceb1fc26dcf2fc2cc5b8c3152db8f160c2daa6b423065ed956a412ea896d22c1d2f48ca94d2ca4c89cb4252a420993446a85fd511de59cbf18330a704b387057f2cebc91601e5652b46aaf252a3a34e6dc614d094d0dbb42534d7bb660cbc873d6733e5fd955ec35ebd8374bb19e29d7f50d0d58d45)
(k 9 16 0x584b282c67196131690a9a2fe2dc1d23f5632ca528d3514ad850cf1016acaac234a98a868e8614d30b508f16e50d4d4340d537cfd05a8488f2e78df50d1d574928748c901a6ec9a96ad955846d4336684df575432ec538a50a967c618c105297e33e25d7f2740f2488c334c1a61aa7e97b5fca18df61c1be6486a8bf3a55d0e91431fa2fe67c5f90a29595052afec28748bf19e6aac6a6a420fd3546185995b0569862a54d34c09d4948d15207193a2d44583adab1fdcf2dcbf2860a95349282b54d24ae786981fd631a6e7a866783446487e98623c67b6e14d2a45345988f19e698a695b3f59f02fcc93ac69830cc904e9635ecd10c90da69a9a286678fe14d2c2648d50d514d1aa718cf5ec0b715a23d0d2b64891334c354698b13f4975fc2a4494649b15b42a4fd0759fa33cad8a92dacc85f8b082a5cf2fe5857b2da8983ac59b7e60c25256585102de8c5b329293a059b42534a70c90b52cc508b095a678bfab66985fac66fa8a0d29a11a65e5451aa0bb37e34cd2a8a3554d5fc2fe187294b75ec26247ada5f81e40f24686e4d0a8a5491e34dcf03c8d35ed7f0b695d1e469a86678b695d07885b9aa52a9a19e2eedc85489d14a15234c995342f2374a9685454842f63accfab217f5dc344eb19ea2a4a9cace11d58c2b61de5ed632ca2f65b4b095b664bf5142b618332ab697b5740d7ac68eb1a5ed512fc2b69484d8fd286ae9390c1ac6594adaa26fb0e2da0cf50d1d29a0fd1aa584a1a3a5355d24a059b0a7e8a90bd8fe67cbf14329a22c50cb68a958ccf0c317e33c33d630159234c316a2fc6b6fcad93a6fa8a05c96d33c5f8678b69be61a8a17e33ccf82fcd119ea2a4a9cace23a4f4ac94d13d2ca05fb625e4d50911faca83f4b90b35856547551059a4a9c85a83399f2a25f84e9630ad5442dc7f1de33e10a3f97e6885f8e9374564a896515156cdf0cc963152bd95102a4bf284ef33d455fd07)))))
(br 195
(br 167
(k 8 14 0x1670bcace6294325e0abaca749835443c45ec59cb8a86aea9a3026546843159516aae860c5352f31478ada9c8b887e9815943021721d2b88c93f56555c18a3f5832ce9ca4a2ca3a51318d1fa59c2e298aae3062262f2b3aae342a1aba053aae899830f90c11921925caca5ecbca5ea8a3a0a52f61e27586a89d1be4d97e1be69cc31651652e2588b52f21821251aa4b98a1aa1e21f66098a338534d52da5445b59324a4d8a53148f1be55886853539023c9b314fd3c4c360c11e55c5952f30d970fd0c94944e45952516515d50c34d2529ac595618a34429a9c91e18a32499434a705497a32450cbf9822fe2a4a88354c11522d5432ac17c132305432ae538262588a11523392e2ca4c4156bf88d3045e91e6982ae60aa22a4bf38d21)
(br 151
(k 8 14 0x1a7152324850a569ce32725ec314b91a72f66a8dc9312a2dc8f91312a271b1609c966495b9098929434a73142e41162d4f930a16a3f4609994c4a74744e494848494b2e38d8b1514741fa989a92a262b2aab838d211aa17b60d0d5356d0fd062a620b329c71b36b697909ca1a1a52f621ad0b0a09138c618f163521535670869211c6b69853421814f4c697950c1a75b4bc8cc97f35e67595475510b6a720e35fc1e2c18598b738d954854d58c6048e99924a054b726651d5449c83063064b8b526c608cc8e92f231a65549295211766a82623055714d694b713909c979292608a94856d055d81242609fa0245313052102954919260a3aa89c629a30c604e543565)
(br 159
(k 7 12 0x2b62ba16d2ba5350d0b2ab692b06588ae8594a517224a594eb16aad8d992767c2ba53421aaeaa2bc883ab612941c9294d1253ad6d60cbf0494b2a72d28fd1310c537c2ec948bf41d6d1652da2e478a3a59486a622ca9caae0d2b3256b2a4a421c29c8b0d0b665da3aab93913941d5d16d16d4347ea9ab381726855d29a59417f595575450d1a118a122b294d494e9)
(br 111
(k 8 12 0x16a7e96d32ac194307e936ada522e216a2452917e19253af64d8d3ac65b4bda52628ad93630c559d20792d426cd54f4fd286ae817eaea529c85ec29d8b2721792da595832b6d39722ca5585f9aaa881aa90a9a56c5353906aa424742d464a52aeace27a13692898a3a0bf594bc96d166d384f42ccbca424d9aa15d59c5757918d5b42cec6ae294827a9289889e9368997208b166b383945a8c5574b6a2632a90857426cd36553d4a4a70b2a4a69c2ce9293d354604575a52da9495156d57)
(k 9 15 0x176a88bcab659456cb289715b3765b9c60f1544b1a0e0d31162954d0bb14d38d6314d2ca9cace316434b882cc5d8d616d2e2598a71769482ccbb1a627a2b4a7435bf1812f2544336d2a1a4a55b55c56cb88b18474a69393141632d4e91aa7eaba8384e44e4fd2f6a6838ad0a7234c6947e9955355d59c27a6885385e4a76cc57443571086ae2cab2e6282cd5d29a58c615713f46044a49e8d0b2aae8b39855c4bc9a6ab89e94d195053b5634271a9a908ad86a8f114a4354d4e42520eb344484c5434a70b3136242136749a630c2a29e8628d3484a765c0d34f581272544bc96556c494358b69652a21d2928cd9950c130adc8698b768521244899c6ab854597052a921854849eaa2718748a8a7aada4ebf91e25253417731a9885a8eb474c50ca83c8b51765c99d4a57b1792ee634bd8bd85d96ae7adaae8b6a7223a3ad5116d13906b14e38d215345e411e618b94e45ed075756706aaca2f2ae82cc8d17f26c26cb393d2ec27a59dbf29c4f49095d07311e899c6bd84e55d2e2061a42b293d29a5485d8bc92529a4f4c2b7e4d8ed9fb6848e8d56bc14a4c47338c22ca72dc29cf384d88b304789651674345fd291ac1cabc89ca1a2b46094edf82d49caba534b2ab662b4a0a779c44c478f138c22623ce373c4a44a42d51d1072725487588b045a526198ab38305290f156c71a260e323c60a42dfada34e0dd3a50d16514e56d130a713138d215455706a8749655457f16d0e3524a8a7256c4e52549cbf)))))
(br 125
(br 205
(k 9 14 0x605ab2a22a2d28b71def38a295125c35638db367d610a295179d6d0e90bf1a51de978e9584a88a8ab29f87496d0c110d5e4199315395b55909cb0628aac8458c12a290aca93afe060aba18267a420bfb064856549c29d3f5dc2feac94d33e14333d5d0c6a5e5fccf8584c6a5e1854bdb72fe67c8b0bf0a6897b0adc8fe2fe16e9792e17f16e3f80fe634c54bccf22c0fe25d7f0bf4bc9d6ac25c1fd7f0bf8cf1e4c5056a5e5fc6fc67a4a3556d12f3f5990a1062a5edc9caa285849cb4a0245612e24e5a5315254fd6703ac5649c966b6a5e2fe16d214478cf9160855b4b0936136544295456fcbf0a88e55145449093a584c31fc33e5f93d0b09995b52f17f1de12f0fe5c85f8c0a5ea298a13a64a4a0bf25e4fccb95131464a1a538a88c109c8d55b477877a7e0435814f490952565510d5121584c11ec5984949115123c5944856d1852bacb95151439eb68aeb2e5450d1aa4599e16e2fcbb8cf090952a88316b69514bc5f93a05bb0a5b49112f17e67c33c97494c138d57)
(k 9 15 0x48982534b2a4258c0ab575772c602d4bf515650e95457f49c28a54434266413a24454b42d5a8a5456114521a1456ac608548eb12ea8a42b2afe978494a697e0629d6b09512ca0c129c59922b09652a2978e95fc535632b29f85c4c0a8a57408532462b421aaa896d2ca9793d0758d0af26052f1793a49d5143a49e95930425e4f5611725e4ac8d53945fc749594e5250b887589b14abc98a0628c9a72bc98165466472aca9793d434614b890d2c205998a30c2fe9c97733cb56645b4b29852e2a88bb9712ca33c2f25fcbb9227198290aae061a72979510b6a72544bf0c196517ea895d4741566284e4bf1c6272cc8f20c293260c74952a8860c584cf2ac1562d49117e7198290a9e2c21611aa62ccb9ca31669cc155c27448864830cc92744bb4ea28605452c219ec186799f5653909c96a12e18a2dcb503157f19e538bf186d5a8a38c19e2fc5b85489707f0a914a25dcf3acc55145fc5b956458ae8b69c660a42272186978678648cf10a928d55b41834e4b0b9e678a69394fc7b14d0d0a720cf22c4ba4aa2afe0eb07b2e4cf14eab84b94d145272528c34bcc50909395fc67867956a1814d1fceb73cab92f13901fceb31418a3f95a30c4ba8a55d7f2dd0d1632ca1251fa538b70fd30c4bc970cf31616e979251aa3f5990356bc9813152f0bc981315251aa3f48b05e5572b46a8fd58c0a916ebc9923549d5142862dd791fa3055d47567))
(k 9 16 0x69ab638cb8824a69af262c1a63f8e35ed6715749c09caf25c52556c27229a928feb382747293126ca88b69272a2ad8e355c1fcad8116a295d1fd67033247adaadaae8397e17e29a1a6928cfa721b32f6a295d41ca1ace16d2ba628a9054a7a5645f9820910a18dec596630ce515954411e5084949c8d521c1748f2ccd355c56c4f52528617b23c5faae9399e2b21612b6564e51612b245a8a33e25c0d3535131792ee3c84787f2c5ab25c1fa458e51612f2564d367d450514ac94d1624bb561a12f2a294d67d3959ca88699a52a232e38c4d8fe07b2a234cb312e67866430cd359c182b696116d2c2699510b31a686a7a32e34d5906893a16669a424781ca23c7f2a24d8732fd570589392aead8c113d2b2618ac8fe30655c3055917956c8f1452725446a871aae5fa4ebf86ac17241af655d590314bd92ea295759ca88a88a888325c122544c522d6101fd7b58431567075ac259d572fd2f0ac8b156c59c3145a8a89723b99e3060a5315072ac20e5849292a3065896612f20e55ceb15721aa89272fd3f))))))))
(br 172
(br 134
(br 160
(k 8 12 0x12f18935450d8d15f1622fc5b9221364c9aa2da97a7e0c69954bc74ac67885ed930655a15ec1ba34267af6b3a86ae81853550f62429ebda86a88306545932f6748b3a4a02bccf30ad59c219eb1865cb319330a25cc90d0892244dd061b0a2ccb719e0c961432ec99851cacf8c33857b4bd450698ce9853ad992c630acbb1267d670b1b1254583072b060af354b39972beae80b360cd54fc2bc478d553c97b261e235418553d9756c35415e6aa7ec18d1abec6ada06993a0664974bc72b2e59b0a31a614cc8c29a6394678d55b4c699553c30a3c2b698d65d2f64c166698cf1ba3261ec978b7395a15ed39)
(br 155
(k 8 14 0xb139e3261b2d5aa2bf82f25942fd513665383acc9b76cb9895fc6155f55c1b25958114d574295510dd19329aae81922d4b30c9295930e153579514e90c53123642f2a68dd55c2f2c498d189192c282bcc52be30a595570a758cb31ba908c998505e5931bada8bcb3ece8bc8c296e0c329462afecb8b8967065c9d5c4bf9a216773c254b30d1176324a55e4e15152f07595b14a2b6af96a3642fec983148d372759854845941b964cb2966908e50c296a1d6614a68b13942d4d96055715f06cb12a682f2628b755cb39d6ae8192d99ab16264cb330a3ad7f2b6938c98e7864af2bf85face56c2fe7595b65cc517f17f15e599672b669a8a928c295b1b219355cb1864455dc1312325795346eaba0dd5fca685fcb317f534d90c8b266147d85f8b3344614c9a9eabaa232a142c6858caf16316e5a8bb614372bc99718d5fc5756309b0f22d455d9b162c296629e0af136ca9a2574dd484d5)
(br 175
(br 173
(k 6 9 0xbcaa231a605611810bc8c35fd5132a74866cce96a364cfa4a0ef9b732ecdb2a5bb021863442dcb50698d569c5bb1ab6892839a6289d6ad8d0ed9b72cd955fd39)
(k 9 16 0x2420634aeb5690951314b705aaf61a30a56aca8b1a16aca9a216a0bfb5665c509862d58d2ba628ca9972dd390e307f17e2a2574e355c2425ed4f31a6446eaa2bf95d0ae9b22c665d211ca545573541a33956306a8cf66414a628cf58d214bc574c08ae94f186a89d22ba2ba9085a8cb8b319eae8162ab98165d2134c574e54958516330257417b2cc67aba9282feb193231a1633146eb0a18acaa5e19530ac081726798aae84e85baba64a4a9080cf394628dd575c31b532e6746eb0229e29eca86d567322ae9255ec19e0b16fcc68a13144e8679caca85ecb34957f4e5a10354264b5634e50d1af2ae85e55754469ccd98102fda36356d4e53f1ab1ca34c34c4b96a0a52cc294cf0e32bc5fac60dd6155109b09b58c1662344dac65a8234b317e7283eccb8c91fc3469f89d38cb755c58c2c6bf8b763458cabb0a27e6656d09d16e18a2c6c49320b31364696d16e6ab2a09d18558da316e13a3941ba4eb2a34634667ac64c9861922c66043158d22c372ca98d26433c09b73d891aaca8d68d517a2945bb1a5b4b55e413a3957b53d2f0bc8c30c32d58505aac6ca86c83255d2645ec6c8a530c2ba578a50c90c926c5293a32e5e4d596e5ab121b254417e3f85a8bf16671af6bf8ae9950459924e84e96aab9d219753cd1817e2cdab22c36a484598bf6acaf1a6bf80f234c4eaf6da997067c5bb5665cbd1b21a6bdb2216233234d211a31624e85ecbf34608f132679972c5635fd9505a8186588a53146aafecc86ac5a995314528d189f9993ecd56356d4e43361ca588c59361422ce5fc8d0b1142644bd1d23946cb2a615810c516e36464831471b566149d1a63957b0d305a8c5162cbb561ab624b705b4bd9812c42fc9b6ac72b4e0479862bdab19ee7aba05089b2dc599ca33d5749515))
(br 200
(br 146
(k 8 14 0x3246985347595e67c67835464a2a0dfaf667caf535cf5742fe2fc618b75342dc3d99246af61926983457f1b21a27586c99ea1a8a0698d51b267d157453959c136bc99916616a19f26c9d3246184d9993642ce64d43008d2949d6ad4d1660a51362dc7904d89916e2a93a0508f62649d0578f626479234c9013ad58f72654d1666caf6a2a5e19f5ec1920b314ac99a1345451ab3425ed390c29a12cc6accc8953acd95fd2711532e2fe2f2b69270cb9152ba648cb9b24eb7a02d49b5e51530a0688d96d57b534679ee19b04b9aa32467b2ec28365650bb19ecbb26cc8a685357932ebf8cf34d57)
(br 106
(k 8 12 0xcf1f656d8d29a2ae65cbf98d1320bf2445fc9f8a6922579a20a697e488bf82e4cf55c5fd3f364fb54436443d632a216e3844daae122c68b682feca9a6b183dcb196d16316646a5ebd8b68b1858db7316ca91aab96a0b755cbf9513ed150abada5ec49ccbac62ae5ec55c4bd852b61a749d3f58d950c19222f65341e5952bcbd97f2bcad93f2da58c58c5b53f2f6ca96a68858d852da60c18558cb9026cbf58cb39426c8bf8c298358cb396d2d4fb4e42ccbd93928627205799f73c911431bf23c5baf63654d59c2f6625971a7615271c734e0ee0459b26345a97ed3b0618b2dcd3ace9f82cd7b0eaada5ec615974e4a683844da7e3dd1555d5d)
(k 9 15 0x29abda8ab38654bdaae2ba17b6fd4559ccf0caaae5ed0f033c64a8a7d85357b6557f0a5058d9533cb5065d5721eca97a0c307d90a5c84e9632d48d1952f4d9029abdb7e1632f62a89d654a506549b24e528b1064d975ecc185847917e2c57f2354515d1bf34658caeb261272fe58d9556cb53442444d97e2ceae9b22c45c8bd17f28611e50c939572355d32abda8a0c337429a6547f24e26cd1294136bd8bf97b18558d2719350cb52653905a8f133c19e4c4a69152f416530ccaac627430d4d234d909c94a28ac99a113908d286a2a9a68830c678d951413abca2a7085ed3902d4dd1b2ca85983c46cb42d59bf364d59863454d6546491a0d93ec0b15349d07912252af27087d8d150d4526430ab182ae5ec9b28a6c8578454bd19e2e4d9385791570534af385452727d85a96505348316626c8d2f20792bce10d950d45344854bc28aa691514a3ac0d1192a69eeab9270364bda9a50d452720c9604324fb2f293829d8b068a26cb8615952f2454e355d7f17b0bf997325450a71bd65d5717b3021765fc264a891565d575e465c65d5729aaea1e1b229a132cb8bcafe06557b1c2d5a9ab3a8a2f659d3905e59713ade8688d966429a6c8c93dd574bc1575b4b50366b2afe60cb3b022caabb2a0b92fe674c499555c09936464a8a17e3645fca74554d5e41cf59d4d0d91923845c862565655575753f2dc2f697865c4bd7b16349d852d4b286c86c8bda8ab38a2a4e09397b5149c96624e6255b02a94a264dd0bf9a655cc497b454b5654544364708c916a294186bd9511c2a686c8e117f34c5aa7e2fe49ca8ab6a2817e4e9922945a8d917b30d155e43242d434d7b4542ecdd1430648649bae78f62fccface17b6146ea4e2ca3747054d0bf1768aaae2f22fc3246c85f96569d830c9b8eb1873cd305db9e624e159d3f574e9)))
(k 9 16 0x1515fd6517f4bc5fd390558b32d42b6cb8c995b5fcaf35415b306bf85a8d567d2715730622a484c6afeb282fe4c8e945432ebf86ab0a9c8cb868afe6146989732e62c614af2d4d50685995fc9948411512e5a9aa3a4c90455bf5fc37ebf95729d4d5ec0b34e48a91a2944e4c696e05985986b2bd390bdafe4e4aba2a5a9aab6b2a06c8c95ec9b14538426419329a4c9b22c46890a2546489784558b132ab96a5b8454c91b274868855cd32d4649aabc85357b16554414a6885357b265390384bb18134d150b93645ed393a42864fcb5090951374484b92ec56c5d9a62fe29abd863435afea899317b17b32eb6a72579aaa7819e6a8c499703145bb564b8d9b3ea28b6a72312179514e14fd2f197139332c186e9c693afe0cba5ec685b8c28974bccb83757f50dab33e57415e5fca19972dad58bfb3e9c8bf89c8d5624624e14fd67072a5e32e2da14a2daa693613623c732fcf70b716625ca89c603998a23c64afe1b22da7b9990a698a72a5e042897624a89329f85b9511325f94e08f3ac50c2cc5c9c26c8629432d4cf55c28a68855ccf57416d654ada4e14d3445aaae1d6534ad8634c516aaeace2f60cf50d67265391952624fc5c4b38654cf0cf09b6ad4d5ecd10caaf605799e294c55149faf29781b234c61a8abc95d15b2d4312ad8b329aca9d2788bd99316d4e437a66472ada5152f08f0a89662b64795e6a8c486ac67a5e65d7b2b60d91caa688a95135451470a5e2f609d325452a274afebc833c0b51a22cdd94e59729a0d165c6784c8e515e53a5ebd89399756c34c9c893850d45272578939e2c98b6b3215b2dc7486992715b1865b95e3c58113918565c09095e664992346999ebdafe1aa23c5b8bf834c5bb6e5c4bdb2e5a85b8a298d22ac585ed991ca4c94eabb2a0e95e41a7614a1b2e67d7b0605bb37acb862c6496e264a755d5d43d9b)))))
(br 138
(br 162
(k 9 16 0x2ce2ce5fd973145fc0993757155d5106497e3541ee2bc8d06c8971bec1a9a11a6e98a1ba31a0d5235853165e4c5026cf737cc696eab81aa3755729a62a7ed285754d1632ba2c66f9b210a6e8cc8911b21252ae48aba6a8365bf37e324df0bf1926e8d50db9a16ac5fd633652f0c91aa648d51be29a61b7a2fe65d630bf1aa7baae4d8634d51862ce55cd919206a8c93dcdf1ab4bc1c66c8c35fd7b1790fb2f2bf8c965cb70bf8649be17f29a574929aa324af59c5fc3246ca9a9f9a60c31927486f9793555106197112aa68a6907028434c578cf255cf5356706a99e1662ec678a74fd57574634ae85748d1025a89d1625989e89d2ba509aa1932aeae97f3a42ba2683648d6d42ba5088d1924aa9a6f9c2c88ab95b30662c151645cd5fc3546486a8e95445fc9c94d34d9502fe69cc95447044a861b3670a9abc860ccbac613a1c119ec89c2ababa8782ce30cdd0c9162c89be18a2c46a81324694e33cdd55c33c6184a826c53af24e99209733e0af485a113ab398a0c559c30c6496718abc96e1915fcc18fb1b95e4d553417f25c2f2578d367d6719119159c9d4951918b1d2316a68a89ba1badf9251f624a2ba1423846c95d2342bc6f92aa68ae818ac5870afee08bf8b72c6bda9a428ae89295d32a36a574929955ed4d2c437c2c66fafe6eace18567c2d461892ba61ee5458b0df24a30d850c5a9a324b19990c59be7bb3ebd85799914d49418a6eb2ab397f4bd69)
(br 113
(k 9 14 0x2fcc15b4a8aae2ae09162c60a7e0608dd245575445bb4a0dd31a3a4cf9a716eaea9a4e567023469af6a6862c69af65457f1392a2d3a9e1ba6342ceae9d217a374c696d4e430667cbf9220d3ace5fd89364c6a9a9f86c99f31a2f2b38bc99f189179384b558ca7a5e0b699233c5e8fe3ec599aa5f8b516660848982e19b74942d55d16a608a79ee58d7b0fb14ea891a2ba0f63169fb4618b2d4928db98d1f636e6358b5fc5fc2d4914fc852dc364678c596a08f35414ec5a7e33d5d0bb16a10a538cf53ce155d91060963063467d79304914fd4d0bf9820cf5349905b85bb16264913ed570d18b694a60a4a8c811e5fcd52722dd670c59ee0c496abfac6ab81a65ea9a24a2a234c6cca896d2bcd51d2bf817629c5ab167baaea786e8b39632d45fc1bad294d62c375512daa785fd6d4952f5a44f4b698d2c62f658c911676dc2d453d692bc2d4d1858d3d5fce90bb16611a6086783045bb1a5e89d0b72f23161c2bca7eae9323460b7244bf17912e17e5b8e958c25c5f8b716d16ebc95d304b50b70634bd2ba478bf16e6085b45b96a16e6094a7daae1821822bcbd13a17130ab196d02358b5b53f06a85797a2dd8d13a5b57906a8d92c60b33556d13a4686c96eca96a0af0c68bd2bd9f5a54f4bc1d2ca834cccb1a356b6a9e0b50c12956d1ba7da722da30457435a6094a34c17f2f5692ba5790a15d2f6608bd8b69825a4a51692bda34955f)
(br 106
(br 197
(k 9 15 0x17f57d2117f2f2374a7a1e0c499e6f82745d8d3182a6a9e5fc2fe478bf2fe5a85f9be97823d25654df99931a1567b9beb388d1c226d2f0d59366354d2fe136c9a9ec88c68b51be53d0f04d85f8e12cdab0b31892ac4199e0b50fabc92504da0ed1897a9e5dabebd82fed6837d2f63467d4d5c469432257d8d191654df29e3125fcfb59c136d28c48bd2fed685d8cf2fe3dd8d0cf98d6440bf18acf8da8ca9abc8af887afe1951365fd2f2d4306625912be6f8bf9f6b6a7e2f21362f2599163eca7825cbfabe32a4945fc72af24586e86357b464c8a9e5d8728c8a9a4f42046c8c11ca2d56d0cd8c696d6cd5f04197e2848d18a4883145991623ce133c17e2dc5b45a936d282fc5888116ee08b29792f5913dd570b6aae59c29a1a62c5250c1b8667d8959c0a138437cc9af6a681ab37c9b326bda4aa78a793f17e11a6782ece117e1796ccb29367baaec887346497665c19edf9973322bc648b56fccb9ab5b43565a8c95e439ee69ab192bdb121792ecbd86cce133d571713221665a8508c516e2c49106f8af1ac1914f45f15e5d93692abeae86f823cf71ca9299f060d991a6162d58cf22c478bf136df9a337c356a68bd9894f46656d4947dafe1f60c5166679ab37c37e634df1f65b57f0df4bc2bc5ece517f1894f4aeb5692abe0cf32a6f8c497f3ec33ec4aba069b7e3dcdf1f65758d0a68678b36fcdf1892fe7d8c89ab19132aa693d49438667d8929aae9621be2d4d58f7375670df0bf1767284952f0595df26c18a6786296e1625f9166f8c4b3e7baae0f74bcbf9570dfb660f76945799f384af826c698c5754ccafe1b33dd5763464cc287b8af2aee697f0af97f2bc55cf7634dd0c29c1136df8d9aae05898a57caf1570f737c9b4955d0d58d58f75edb531a020cc56d5c10bfb6abdb722f64659519307bb9a65432623cf76d57b0af0bb67d196fd4d53d69)
(br 211
(k 8 13 0x16d37d6727e16d2fccbaae1792da65d5701ad930b560d6d53c295676940528812d4ab9be598ae8bf60d832fe5a9365b45fcb72453f19755c2ce55c8f08f494364e095737db715c3647d95d5b48d1a61ba2ac4785a8ababa2c53f2ba55cdf2cce10b1afe3ec1be494b314f27e7dada2a24fc4e97f5e49b1b415d364c691613f13f3645b58d2a2c189f95156cdf41d9106455d29e5fcbc8b70ae93d2d45b91e748575831792f65fc9902d4b765c570ab1aca11952f20b737ca52ba59a1e05faf6b385e54d31a9f86f8bfa9e8782cd9717909b494bb55d1906acb1afe2babc8634b1af25fde715715d1a62ce5bb86c2b2e07358d4e57f1675ec6b0bfa9e5e4ae8a795d16a3b84e95d2cc3140fa5a8c517ec693d05aa7eb694a15d17eb386e9d209f1ac1163597e24a3b98a4884e4b1afe346bd8aeada2ba35a5749d16e27eb6af24d97602cd6737c5ab122da0e69bec6afe9c95156d5f)
(br 218
(br 180
(k 8 15 0x6f826d914957b185322125614b6a5e4e41baca9bf24a66c1ab37d6d0fb4f5a36255f0b8b221ca6256d0cf1a32ec08f26dbf33e7bb0aab83845798314a2bc4b8528b123c4f99e6acc198a06289b16ed1a9a5b5c137c0e0b22578d35345ec57cc497b3a53d49479c6acdf0cf55cfb5fc1ee37c5797e0b69ad04d9ee34c57bee7046fb0ac980d65788b1a667863521192534bb02bc4f8d629a4d8bb6b42bc7314d23dab5fc2eccc8d306e5935342ed2f3dc136d58d309b14d294f737d7b31406f8c926d8564c18a29416a6f936d5afe7da9e0a537c7d8bf16d3145b4c48e11631cabd8624af315fb0b68b729457caf0df2ba2be58c6996a598a783dc244408d6578a517e6f8364a53ecc563415eae8bd02bcbd2da382624bda9a2aeae98a6790707294a34c14a6f88f384b32c460cbf89797f6ac37d630558c537cf737567)
(k 9 14 0x4d97eb697f32eab98316d03dd57634648dd3156719f05ab265354f09b16e30ab68294c55c42f57955c31a52aced282fe6353f09b53c17a5759355d7913f332b887db8e67cc1a7e19f654bc8fb5fccb85e48b0cf37c2dc65cbf9367daaeb186546f84689d1eedf8df26d254bc166928b50bb16a5f9ee2cca8b7e0b333c7b9beab85f82d49b5e54f5ec0df20e558b5244534a502bd5d2c4c696e0b331a579a60ae8af63458966374e159d910b69852e22fe6985fcd316ebc85ed7f2ae306529be574b31790e0b2e55d5d3a50f02febc84d8c6a9a5fca898abda9e2f21791bea6b0658c31a5f8fb18abfa7e32e14a6782fc5fc9918abc85fc7293692976aba3205b4578bf16a6f8b36357f4e41365f82ccbc9366faf6575ab13905e5df55c3126355741da31251575e44bcabb0acf8928b5179332f385a9571a325e53c9b0abac648b0abd8bd9512ae2f616a136bdb7e31ad99a315d7f2ec08b2ce4692216a5289c98d0b1a5e55c9cb3e4e58d2da2f25b52f20e55d9b016a708a5634df2babd84c8528af0af6348d17b3325b5df0bd9633566f8b18c6b56db95723d7f2cc5745fcbd95d59c55cbf9f66e8244529161c2294b31a613959ca78b1afe574af314cf1710c69992d43154f1f6bf85fd6331a5741f668d6355d8565d5f))
(k 9 15 0x4946fa5ebd8635790c8aba29a62437ca693641c3846289b67d7960d3f1852da65c67cd1832a615a34f4bcaf632eaea4a4e46ac574bd85a5a31ad6ad6d3145ece932e2da574575975e58957c574bc833d791a533ec195d2d23563dc3dc698cf23c6acc697937d7b53464c61416a7d99160d6d08f05f8c5322d598d37d7b4e432a5b4c299332e136c8af60bd98319726dc16455d05b5932bec2818a6fb56bdad2928bd951062b1a5eccfad230a5ed5f4bd4f0af8fb65c2f23149b0c4b0a5b422c5b45b5693224db26136bd97e197624b73dc31423423cc51c25083147d1853123142f5792647d9062f223c5f85b4c297ecd8d9b2617928462b2e4599e08c94a26cae97e2d2624c295d2f2628b493d2f274976ab8c48cfb2229a5b5a50578c116a9795d15f0af9072345b92212f57c625192bcbf14f2f25742dcfb0bda9a8c85b4c49ee57469ad234a6ed4f2da574c4ad229a8c95e62b1a27217e322a79795ec65c32eb694d64437d9b55c5b46454f1f6b48628479cf62417633c5bb2266d5757416d31257ad20df16ea6a323ec4847d8b711953419e2bd4f4bca118531220eb68c513d2da528af96d2325797ec690a1916245ecab86456d5a52518531a31a8c8c6ad26454f0b73ec2bc315891892f6a68c8aaeae962116312558c882d59f0df1c2c89696255d0c8aae12e97a9e18a7d9bab3865c6457b0caabe644b38589f6bf93905fd9530a5982d2bfa9e628c289c8c5376a799559c59cbf8c4a727d91ac68b48df16a3ec1ab346afafe2fe9f8bf98d0bfabe37cb343c6ec4947d9b76e4d6afed59bf5a5e11932fe3263566fd7f5a42d459cdf09b4957b36405996a3ed3957c18d37c5a97f59c7dad2c4ada03ca5aabe6457f58c3a4b38c8a5e16757cdf17f4957b0625c105a95eb39be14a7d81d24d8af312bf967495694f427e53d932ce0df99f5a56732e1a332eb68615c75a467d6757d8957599))))
(br 85
(k 9 15 0x64414a32e67ca119132e598e94bd7b19331227a9799758c31a73d7b092ada2d2aeb26a786f8b702d58d2da9c8bda4a1be38507644d28bd82d52f2ba2dc8382fcaf37d8917b4956959c5ecb6827a5b4b333c0b4b0a59dbf32eae8df9974f4e90b498637d0762430c1d2a797616653cb399e65d2f06d4c8af6c685a99719b32e68c68ccb9f6c6ada9cabe20e16d6e43dc6fcc686faa216a37cf76dcccb221516dd694bc37c1b26359153483a7e1a6624664c4af616d1bac48698d9535690374cf0fec4a321ba6441ba5342d52f6dd6965430633dc333e374df6246fcc699f2f6a68bd8b70cf8dd37c838b7625695740b499f214588dd624df3ec1a6c89a517b057b3239469ad24286786dc69ad2604af2c52559c644b486fd695741a6c887bad217b6445ed1930417e7b8cf1c20a712ab49a619e8c9bea6837cdf9935ec1bebda320af1a60df26cc9af6ae86f9bf2f61b2c9a9ab4a4a04d9ee664a8af609b326d28628dd17a394ccaf6545694bd4f0628df6fccb8c10c32ec2ba478b7023c950e7ace71cb333cdf03748b574574c0867af65a4c306e99e6fa0ec4816e698e55a465d5d2f62f608d2ec2d4cf575cf4940c5186df8fe24a5e4838bf1a753cbb0dd1822a22d29e85a5c35b58904fdf738ec68dd7141be5e58d2dae799e65d2f57d8b)
(k 8 13 0xab84bcbd1a731212f624748c926c6acdd5ecb6b4a1a529a5b53f06f8dd16a1c2cface0df122a692553d5d0665076fc654a68bf1be3254d57419252a4ab38ca9251d52a2c48a68dd67c3049285fce1192a69869781d76acdf53436a30d4d4bcc997f53d7b0428c14fc182468b72a21823a4dd0e9384bb17924ae98304bd91a2dc1d25d9c21ba2f49b3dd576443042aebc84fd790bdaf2a7982a684fd890a7af61fca8a9a55cdf053d4d2da5fd7b17f1beaba4a8c870c31461aaecb8574c9061a5e0c522d071bec4830c64a5e41c30c4d9bee284699527a0af16e2fd892aeae9d21860c31a69eaf66042bc136478b734c72aba928fe3120df624e917b08f0c911a6faba9285f8c34bdab0ae98217f346ab9d20c3654a7a5e09957412e0ba4d992314c341c1923056d2fe0c34f57b08d604314648af575252ed5f)))))
(br 146
(br 174
(br 175
(k 9 15 0x3662bc3164a49b89d1e5ab0628f25d8cf97b1627182bc2aecb9a6488c598a3647299e19206792a1ad8b2f470cc88c592934ebd99768c1925e8484ab89162c0bb1665c8d638d7b2348505eb220cf62c13a489c6468c92c4c11970d39571a75ec8d05b95738ccb8bc99d25da305eb425e49115e718bb19e65cb1304386cb85eb3e5ec65c599360ab8e3354468f233c12ee199f65cb134c2f42845997b26c55ce199f2f65885e59768ce5614352685bf31668c6142345bb165ec2c4615a34a42c468c5897ad09821c32f6e38645573165edbf1571becf9a605f97a2c4851371ec316695c333e5ecbb19e72833e578d34dc5982e45d8e3214674c48b32c4d196e0e295e2ed4f38e3162c4e305789762cc49aaa18e298900d6c5936e29913129b8c58c5af69482cc4bb16624679aa6fb56b4846830c628c962c9b04d97e2ac7f0d51722f6649760b92140469792447917e21c5c9972ec67b46608e78cb97968cbd82dd9717e2cc5d97217a65cbd85c8d52ec9b39507)
(k 9 17 0x1be67d671810ef32ec2aae057a863566f99f1aa062b06a681be46b0611a558bd0c9189234b9685cf59c5b4b886a83bda72f57955da506f8af0dfaf62dc15e468d937d4d1bf33e83818370c5a8d937c67b165582bc759920a6af6469973446c8c28eb2d5450cf20e2ec5b850c5ba9a41caf0af2c4d559c29a2e2079684cbaf6079684c923441c5d8f762c9d09d0cf05f8cf305a30778bf19e60962489c60cf29a2cad18c287db26534b124417e5d8f732e17665d0726cd555c17a4885ec8d1b22ed7b0d959cc49a76acc1a9a64c2d46c870c8d0608f75ec6ca9a64c67b16558234c119e2aea68cb95e71860cc1176316594cbb461825346796218333e4886796a1820e78b170dab5357b2bc0316ebb862fdab5ed4d26cd51d6a7b22185062b42b898234a624a68c49d619f23c192428b31626f9a61a530262cc29be5bace64c62cd1997091065da1234c50eb3165ab0230ab38695933460b313e698c567c304758d99a61aad29be0c997638cc13bd790c8b420d1823c4f972628b117ad09823ad97065da531477b26b8aae9b806f91adf95e19d62cc097b4a4306624af0bd8a1b5657b7e19960cbd894b561ab332468e51a6315bf37c3159f21450c5b82fdab3866fc6cc6998967cdf2c5670c59893145ba6e3261c62ce94b020e366d8519f199199182b28608d32d42d4e519e0b518a4d9ee6f8684685a32444a46a93677b16ab8df86ccc11b31b31a6e1bae6240c92bccc8d31eec9b7ec5837d8b18b4dc5c80b9234c10f70b29723c92e33d8b31418b26c5f2f5a1031469a6e2bdbf077426ce09b2c9839acc8488c56a5e750c34ca191edf8d981b2da8648b1122d4972a1baec58325bf0fb91ae298901acaf176df9890645436fcc49361bf6a4c49626a8a19c6bd8c58d559dab53d69))
(br 156
(k 8 13 0x17f1a519f2feb499159d452be1812feb48b498157c55c3955f2d2d58c106fad2728d1332bf9833152902b6cfb82c08c09c628a1a66259133e33eaface4eb3a3222f65fd851671413221ab1ac74b4abdb5a14f2aebd8deace1a729ed2a820d39426445ab0234241c6acd0b5abdabe29e2f659cc19aa2be59c5fd9d4a56979415f214625692f660c9b354b3b8633e5fc57d6758459c302ab842ace69569030d9d34a67d812f6afa522f8cf8b397f64439ac097f57d972f459cc986f58532e665570abb0ad2859d850e196115ea7b26a0860ccba9e1295ed6701de6ab0acbaaec88a782c5672ae6a80d537d9133ab39574a56916957d6d)
(br 162
(k 9 15 0x67c332c8afe02946ab56b49a1644342614adb561a56acad99722c56cd319f332604e569c644b48694b498a5789b94a7bace119322bf8c99a555cc28d09072b60976acde9911a211a578a5214356c88f719733e60cbfb7ae782ccd328630a3e5192c5672759d0578d55ec394394b15a460433e64d195e41ca354790af2c42f2648b10cfaf26a8c50c1b3e3826b4c51a23ca32bf8ef4dc1ab6446ad6950c29c36a734c5192395a10356628c92bc794e56857f0d11b21b20b73dcd129467c2946c8bf6acd56457b4bc1913449d18a0244d12746cb22bd8e517f19f3267782746ab82c880f2629a619333e37e6a8b170464458afe4ea32bcaae0b499130d7f1ab322316645692bc06cb9e52b225a57f32a0d9645796ad4317f32262c1952bcd517f315ab0345915fc9709d06457f274d109d1225a45fc79314c30648d12bc2fe5e4c50ad9bf2bcd51e59f464185644c903e4b8bca1f65c5cf60cc50b0b5660cd56940f2628d51a11be30a684614c366cd293a0c5b86d099f32a694af09130636435637c6ace095ee18648619a25f8c28d13649d0d91920d93449d0d10d51a2488792bc354688d93dca56441ca6f8214af16e34c72811ad298a478589aad5814a2c468b82628508b1395a15a57b59d4d0684c2816ae69666752732ebf95b0578bf9f256cd359d3709797f2dca18d366cbd8758234b36840b32fe37d7b6142ec30abd93a839aa08394a2fec2af66cb220688c89853552f6dc0528b526c58a5ebdb3e085162bd86857b50c15e37dbf33e69ace1b737e3545ab326cc698e505d14219d234b519d336356cc9aaf281a62f6294af354790c29aa15e34c3c9a25a850c4d8ba354e52c57f5a53d)
(br 144
(k 9 14 0xb39830685674dcc51a20b3a32628b11a24eb3a3260b0b7ab394f1a157da51932be2be5fcc5b426745fcb396113adea321a13e43e4684eb09d1a6cdafe60c13e53c589976855f734bd29a09d34264c2c26089d6f4bd17f5b40df70cd2ada34258434ad59aaa6ace026c52b562754d6d434a5e84e85d89d6ad4d62c1a5312a6b5664d6153c057972275ab0d68c134ac5b425eabebd84dcc51ee59c615653422f21920c1685710f92fe2c46a8a116abca6e4e8d296505ec9d57cb28bdb4ad08bc8c0b4264d9d13734a58433e32ed2a320c12c2c9a6ebc8d099706f2c226d375fcbdb7a5e82958532e6841726286097ad2834cbd17930a62c6859b27519197342afada0e1b164ea9aab86a8698ef62cbf9a109bafed585fdab3122fe5eda10f70c594f2bc8565410ac58bd8af8c362dab306d28589833461ab182bf9833469b853cb3af65fcc19aade8071b66578c16f4698718852c5892bc8c8c11a69bb56bf8c58428b11aad5acece97a17f5ec698c11ee10a10a628d1664c186fd4f2ce30c2f60fb5fca5215a115f2fe0608aa52b4260d8b2e423462cc497a60ce35b417a17a7ba9e386b39830c48bf8bfa9e60cb3b6a17f67459cbf84da9eea9a562dab354624da8d50cf9b553c1a553d8b2fe60cd52bce353569)
(br 147
(k 9 13 0x1369bb2630a3556d01749d1aa5fd6d6642fe2fe67cb3192c883dd9f33265c7787799f644684685ab57da55ec3542be3bc5f9972f5793320af33e1827785fabed2af67280ba5a8c114a1c55c4b51ca9b9912be4c855c7ba6e17f4dcb504d96a30471abe46b3a0728b2982bf9832b69b8ad97b66c3ac5ecb098217f614d96453d0d902ca5abc216a365cd5fc1a65a8c11a518272aae33a1f2614ad9362c55f4dc57c778c295b1f657cb51a32be6c9c62f26943265a85aabe464d2bca2fe57cd29f6b097ac086797f17f2e468c952be0bfa6e2cca185988f08f16e9b8aa19e42b325284a8f72f40b3342bfb323dd6d19117a5ecc1857d852f660cd519f0ceafe67cd18d54f434267d7f3260b715e6ab465ea6e0bf8c297f68cbd89b8d9214a54f406494ad08d55fd6d664c10ddab6346af97b30617f3065ec60caf0d357d3d1832fe2c4d197ada836a468698af6ecd28b34f434cbf8f7059afe68caf2f4b69c633e68c60cbfa7a64c1a36cd7f32619367d5b675372d569)
(br 180
(br 114
(k 9 14 0x8970c1bf37d7f5ec7bada0df53c5ed6753416e5356760c2bc4d81a6b395edb8344af136bda7a0bd864dc75fc8d5b43e53d6640df3e45885fcaf9572145b92f2f58b1671f22f610a7c8b108116e30a588ba17f14e30c7f25e2bcbd62d3d2e412a234508b227a10e698b72e42fc57cab96e2ac4645b93d17a5c8a795f2bda30b905c8bf142b693d29a5785993d6d45b4a69830d49729eb165885996d36a62c2feb68ca9932fe6254d2b6a78bf95b0cf96637d3d57c37d5726cd5057c7bb866ad8b1572be2d5812fe30633e59d853465fc366bf8ef2be0d99ab5fdbd1eed095b674bd067cdf2fe698ef0d5b3a0ceb7e6ace28fe0d52245a976c582e4891bf2d58557d3d0d09bf3565fcc0b8260c342354c1b16605a55353715f33e25e176abb1661455cf72fe1bb16268d8509b0d522468cbf92225e25ec59812fe58b3a5e862d5f30260cbf868cdf34abd85c8c1162162428bd29c57cd598b2be5ecd09beb395730615f2f66fafe4b82e8b11aa4a862cbd97f57c33aaf9832fe9b8c597f55c9b4f529)
(br 90
(k 9 14 0x6f8ef25ec597f0da84d9aaaf96717f0ea9f2afa6ed5864c6959f4dcbfab631269455c55cb3a520bf91e698ef4dc5ec3057f2ce97b6e2fe2fe9b8b394f2fec89a933e68c4bca7b4a5785bb6650cbdb522ae1b36dd7f306c898915768c67cd1b0a35656cd1983695cd0c49a31ab2b64d9aa0578b33445f8b757cad95738c1a6ab8162c4afe12f2fe428b116eafb56326ada6ece97a2be59c59d9901aaeab16af86654318aa78cc9850c29be5fc23452b32dc8408b1355676ac0dd97f6ad8b59d830ab95f16766466481784332bf95f19b4bc9718517a61a52b6867c11a5c9291aadb82ac5c8816645e8cc8b133e5ecc49aa578234ddafe2dc2956d0de6244291a2da6a8b137d8b59c0df59c33ed98b15fcd30c4afe5b8ef4dc624cf8bd99b1892dadd8a18578bb33e4d9664dd7f0bd9a5312db85b4bdb32694694c162c14a3559934a1aad595eb3a5e33668c68c5b5990d33325b5e35fcc28cd850da35fdb716d39269437c678f704bdd3664d1ada695b906c9be1a55b52f6cd8b55c7244dcc5b3a6941b93466ab0a16e5e86fd85305e105d18b33e5fcbd98923426e3549b16e5e9a619d62cbd8c58ce8dbb6a598c59be4dd7f01c65eb3a6d5e9625ab57d3d)
(k 9 14 0x3325c8e329429e57cabb461ab306369366a819950c9f1546142ccb912a4d87782dd371be0bb4dc6d0afa6e2e4856ac5fcbd8598b71e4136599371545fcb38b6aae4dc856642e4f72953d07c8c494a9b8e302fe60da36f42f65fcc4b5634dd526cd553416629c8f1892be428af94f69417e6949b3542ae53cbf93610a2fe4d9a34ddbd02e495794d30a18b768c29aa792f14f25ec5864c8f4dc9b3dcbd0c0a526641ee5796562cbf85884b8ef2356d29a0da1b24294f08566450c10a5eda105510accada5c85ed4f1852f6af9570d0a9a5b42447c94d27a2a8a68a197b4f4b690ac584f4ef2f629e2fe979575b59938c594ad9ab3323dca6827cc8abe9ea6e5281b446ada5341de2cc6d0b8b56a693d2c453cbf9851a23bc6d5b417153dab5344dcafa7a0ef1b429ed5a9a228c199f2be7db466a8718ab18b364c18c28cf89762cc1a5226e33660cc597f1a55ed2904ba5242bca3543bc5b52f06f2bc1b4c32c4354948850579c615e6a87795f4a5a515f2ae2be2dd373eda32f4c1)))
(k 8 13 0x62c1aa678fb32ec889d13706a8df5ec37ebd86aadac2b229e832a5e8dfa7a57d7b0629f6bc81cf6849d09d3e59529a30a18b34e36af26a8cb84eb7a14e2be3bc6b3046987d89b19e2e4f72f56d69466cbd83542745c8c9b2e13a2e4448f76858b5b4684af9975ec1b3244204608a10bf245bd2f42f441cd55b579694e51971911c665d7f16215f684cb91a34a5ed4d1373225ec5849d4f450c8c8970678fb2544bc7d8d62c4529de13a5846989499e6197a36e3ec0cbb0a46aca1a3136cbb4ae68315372be5e59d0bdb0a16e75a7a5a826d9718568458432e3ecb534a9bb7a1915e54d0479a626c2f6585a516a5e8c89372953d36432eaf8bf97932e1192f4619a5162bc85889b57c9d6741de67dc153426d3d4dc05d1a13265e8c14659d27a948b939581)))))))
(br 158
(br 137
(k 8 12 0x18562c788e506f8654b365d9151462c355415a52f5ec1be6997b0214b33444dcdf18212f66c9b97a39551062c855142f66acd93545a8354df072aa26253768d695fc0b3214d109d1ca3058520e2fe374df0e190762cd197f17b1b35fc36ece98968cdf5a418b5edbf0dd1aa19e2cce532e675075755f057cc8b66665bf0b33020f11aab695f654354afabacb87b9991aa614789515b4bfb2a21e614b485a8f737c366cb96957d5d62c32eae8728d3182df85f82a2a6b2a5758b07190a2ba6a8a28e3375c16440d5704614bf8b52cdbf1c6afaf632e0d5332e08b5316262cbb220b69892d57f5a430cc282d4c2ba63f85a4b717e25c0b52ba3d96e609c665d5f68d57)
(k 9 15 0x27433d5d0b8ad22fe5a545070abe60c5eda70e10ccb16b697b55d5d35418d284c119911e254d928a2f6624c59452e42fe62ccf1b333e67b7a60c98ac656c56d452d43164e8a88c35146a9ba14e08f055b3a62caf5fcd50b4b162be15ea8b3a28a2d4375512745a8c12344d9669783c4a290a264394c10cf15e17f1de57ad26aa860ceb32b18624b95a458da50bf9a6304a107598529cbf855da534e57d6317f514b503444caa230d453741663881e4b323405ed691acab15b2d25991a2b6699726a9bedf8c58c489929a3a4d91e20f12bc3c46f57f2a2ad8a28b11830ee5b8c28ad9b2514b937cd50688bb35430c2cc2ccc3584d90d10579aa598bb1611d24e8a18a19a230c79514dd061498b32695570614e9664d396158c60c674b0ac63446eac22e47489930aabb020b1ab66a8ad9d27885b8bf9711d2de86e5636145fd5b514b56540d550d7b0342cba865857b58c5b4c298331630ac48a18b1a5e5e8312cbb0661425ec2af66aaa21b233a7880df6ad8b57cc18ce98967cd515f33e72ad2a0860da7060da71ba1ba3557b41c1aab886a9bd0bd6857b50d970e51aa0d55b46fd7b69c3945a8bd9be354cbb121a12d2c59a732e2d54357c23c538dd1aa0b941c5999e17a374312694e51a6538d510714e67b160d527433c6a9bf3957b02dd9b2cc16e3946a90add97b65d575750f))
(br 162
(br 110
(k 9 17 0xdb87095ebf8c8ae208d136c8af62a213a2bc4daf61b2a19392642ae5fcb497e2e25ed9f35462c4e8c5aa25ecb394341c13a3dc1eec69bd235911672ca56cb196931432662d712c604cafebdb225a5512861635fc3162b64c9662fe61aa2878122c8ace58c64413a2446b2bc539635eca1821459c0d64694e4eaf62f6c0aae1861222754915e14e33ab4ac6bfa322fe3063dc5fcab8f7235911692f64bcb198a3065ecd38eb16910a538af2f62ad8b071102102428992ccd10bd9d26749d54466c13a58d0f5fcbda8618b2c40cf94ece98b18b60d7f4dc2d2c19610c55fd3f2f616317b2c64694e33d57465cd37c0d5a5ec8826461a5e3546f91a1be0d15fc33c4caf6978e95445c41e56706f8b54bd69315130df06f8d53152f4842fea68d514d1aa5986ab163544c8a72bc354b31762c6da8bf96313a61b3a3a439464d7105ab2eb198b1712c6326cdafea18614d51d293a1e2fe5ec395670cf90a1e4d517f1bd2ca244c1ace0e515ebf93f2f6a4833ac19620c52143149129d6337d196542bc30c599be15e8383dc5fb7eab837ccf1934dccb98a48493832e3a56331655ce128687aba06295eb3814e7b8af59c66d7f17f50ca89be7d80e927462cc29975452f5ec31630668467ace6fa3241d41)
(br 114
(k 8 13 0x30c991aacd9691371b9035afeb4a1e306604b485398326d1937c4bcab97f20e1be354839694dc584dc96943c354a197f465951832fe7d8ca94101862cc709beb386a8df0d566c1aaab96170d794659d2741c22345fac2195282b0a1e1b92f22850f0c5142384b28d16fc8d46443c27446a32b09be2f23065e5b928209d11a6e5790b36fd572fe6f8c997f50d1926466c5e4c197f43c0b91323e84c93ab087d97955cbfa326a832a5e4cf1a28793728283b1a1694e45ed075744dc59cbfad22862f2508b1b720c35fd6943d4d)
(br 98
(k 9 13 0xc98cf2b631a33aca91a1a21a290a9a1aa29a35474ace4fd5d0c32f229a574af41c2fe4fcdf32a17b59d5d06f4d5a5e18337cd5abab397f44d690b386ad7f1831ee59c97186ce91a1beae8bf95153419d2c24689caba0578df60dcf06fb0662cf70b76ad4d59c614b881eec2ae2a697955da53ec3263e435459d2f07cb9ab08cf8c31d63e59d2342f26a8bc858cbfb2acea5e4e8cbaba90814e97af22f2c59970bc9ab2d2ce98d064d51356da8c1986a6afe1835fc6f81fc9d15e3362bca735697ace89a6e27e1212647cac219f64cad97f27e6a83446b30a484df24437ca190a2fe6a86f82bc9fa9259cb1b2ab08b08d52862fe116545570af30a5a45a56359c244b49834fcdf6748d0d504b99f2fe6a85b8c297f17f4fcd5675790c197958458c614bc97f55cc18186df9d6b385fca73069fb3a6f93a0df5e467c37d695fc614bfac60791c215e2d2cf9a23ecd517f12e5b8af1a6c697b30633e384850d116e48833ee19c22c60d630c539c2df93a6face0e113ecf830d7f2dc095274e137d37037ec28d16356702c634dbf614df5ec62cc98e10f2e08fb69c678d397f32667dbf0c999f705b95e55753519)
(k 9 16 0x1692d45fcb48242598d143cc89692d5951830b31364b8b495b67cdf1f620e56c0615ab5848d34a5ab2a17f6fc5855b37c23234acface1272ceb0b061a230656cdf5fc56c83837c8c95e2324d92e17f43c43ce10d5b0a4fd1967c1194fc8395b6442b66ac8b694ef5e59d2740e12cc5f8ad98521e6f94230a56c1665e53f2b6674c2a1e5a86146acab97f2b6458ad9a2bc84fd7f37d19067d855e4b182952f5ed4114908393f7345fd9d1712f65fcc5b2a254d130a0d68d944d912b62fe56d0f0b327e56c67a326f8fb2342fe698c19972f287868a321be43ccf97f17f24e6c85fcaf17b2926996333c2bcb194ac98bc97f56c3bcbf8bfa329f8788df0779e26894141c7d634183336255511de8783c8b116733ec28cf8cd9911e4954640b3b568cb0a1c20f20792f6d5b0a2551967c5c48c92e3649902fe57b2a8c82cc4e8bd97f31a5e4af4659f0abaf25ec9b9693bcd106fd8d2f2c58c282fe8cb7e69d8d2f2bd8c2b0621e3062bd1925c43c274b18589c2035b7e56d672bd1967c6c9be3ed4d0cb90729a615573064fc0d355ca68c8a86bc98310729a55d7b055c8d5ec709276142f6ab98327e4dbf610f17b3062865799333c9f82e457b2ed299b19ebc97b41c1bf34ec899b5e4c1a9a3e8c88a69971a53226793f5e453583254644645672ae16753583675cf0cba1e4dcc285ed1321ea68bc98b4fc2f6598af0b71722bd9716733c5da0ec68b38c90c1a1e4b8385372d249c326615572c68796624e336ab99e30655d3f2c55d))))
(br 166
(k 9 19 0x3c5672fe55c29418aa798d3060579beb39570c497b32a62a9eda8bd8a797f624ab98d1c115729ebd9676d45ecb39575759135431215e26c69af65b4d50c69a25741896acd12ba60d69314f14e41660ab1a62bca153c5ed5d354b0a1e1671ee694ab060d5d312b397f1ab4bcf10a79ee15e428529823125ecc197f2ae58c0bd14adaa9e344032a624bd2bdb553dab2152f3c56906d5672febd95d2ae0c516218a67d8d59c2f66552f2ae18d33ec497b59cd10c698305f8b316e294c56d45ed8b59c6546356733e978c5aae6f834aca9b962c316d28bfa86da86fcbdb162f66555d33e624316654c997f0cf0f627c5daf6624c50c534c2fc5897f31664c6d34a214c48bd31464cbb26db56ad4f5a41666f815ed59832854f43cd50ab0c138c0af2ae609c6585a50bd95d29e0af53c6fa866aa1e1be5447b8c10d297b59ca78625ab31a2865ed951ab2a260da562c5fca78b385edab312a783c88537cc505d9ab53c6fa86545b53541672bd951432f660850cbd9a26a9c6b49ba908132274bf02bd8b544c91511852749537c62c48561167099694953042f65a4c12a217f5449093a0bf9d62453f06d58d3721322f5a553d2158430a33e62468ad2608c285e4b897f37db50de98d5fc60cdf30d514dc5e4f131431226e59c688df9ad53caf14f016589794d129468c6f8fb60c55cc4829ec597f1a2b497b2c657b1a6081a35ec9934eab8bd96912e2ae4e9a22d206f8d6dfaae1769f85ecd115737c9d26c1a35a487afe58cbd95ea882ae5289b17aa88cf95122c0af5a5671694fc2a25289b55cd11a521e37a162654df9890bf345ab5a46355753cf10c6b120bdb1657b2a55c2f637e33caf59cab9be32a085654d2b6a67c265890cab16624cf8d69896d5691b51ab1952bd8b09f09d26c1bf356da9a370c37da52bd7b6346558353d2135519)
(br 174
(k 9 18 0x8d37d2120e15f5049d06153914f50cb298271862cafad207b91a62ace58cb287b8c298265d571d241d3717b1ab5a419e2dd9102bdab3866fad2b3827d972d2ab860cc69975b431adaad20b334c65caf30a5a57b43c05b98b2f61c2c49beb38c497b57d130b698b60cbd818b34e708b74fd830cf20e6159721458cc58cba86c68c19972c618565d7b2c50f50459c5a4598bf55c62d5f0e12da2dcbd9632be19733c9f8c5ad2aba1e1574dcc18bdad238a5ec65da757c21e578bd8bd95e4e85e4c1b3a6642dacdb2a19b5e44fd83694910708b76949b869c5db165ed5f215cf19715f19e65cc19de2ae69cb399d234274e16345a4bd8708d397665d5f0bc8b91c2678bb55da30cdb065eccb8cb84e9c20b92eccbb4eaf8bd8af97b2eccbaae4da0e948b39370bc98361549093af617b1937056953c0dd162d5b0a0dd6958331a629891a62dd692beb3a7232666cb395f1b51bf62cc998906d4e2bcec5abe0df15ecaace1b562c37ec58cf57cb3b1ab4a863260166589a6dab16b4866cbd9a3614c98e08628589a6c59895a5651931821932e5a519e346afaf2057cb134c7bb0a30a5e49bb7acbaae909aa062c5f808d3146994ec5ad257d2955c5a507037d6729eb4a728985581be5cb1642818962ccbb0634eafa0e2be65d4350432e05b8b95a4bd94e6f8d562c1223c5a55e52943ce5)
(k 9 14 0x14117f2829ca260df3550f03165fcaf3542ae9b8bf957354629be4286a8a781a2bfaaec682bcd55a5890df18b2c2a792e0df0a755cb4a6e2acc33051903056962c2d52919731641d411691693541bf5fd6950c304c589933aab8d194f17f49d614640ab9371aad1ad289832ab49a54a50f19330a26e0d11821a26ab46abad28c81be2c25fc55d8b6550f4a43126f85585857f2dc2d256d3737cc5055b1655c2aed18fb4a42ed6130455cb39662dcdf0b33ec304d1355196348d0a092943c1660a755c873045b86096318554453d69355192f414f37d191195840305695fc08126ca755cdf465373741671670bfb5660cf15a5392be8982fe55c6f90aca8c10bd182bc85ed8b12f1bec4862d3f2f6b08c28c1a7e25ea8857cbdb16b49aaa0a1e16117e05e4c4a9e529e260aae31a53cbd89f97b0c697ea88c5ad2bf8326bc916326304b48cf3447daae6a86095108d274b490a2e4608c18b9624abb160da5a44e8674714dab16b4afe0a113adfaae6a8488304a755d6137d195b4e5))))))))
(br 100
(br 146
(br 162
(br 179
(br 87
(k 9 14 0x2eedf9ab03c98a3f40f2628b75e490b7a32a534356caac21776ac6785ba2ab8a1a16d2862dd710b7474b50bda5e34c3a42744589709720c791625b85dca71665b46ac86ae27ea8219d21abc97130a57409d684a0b0a04e976d099958414ad08f90575ab68467d95535795ec03c966caac27ea6e09d5e4c58adafe2dc274568275a132a65d21162bd8cf8614bd98b684bcba614d2da908bf6ac16ec2b2e39a320813f45b87e8df29c1027e94214a2045995a2dc6a8d792e294790bb12e0d1684c1a5e17e6543c95a294850c1aba65417f29c791d212e284528d625e5db327eaf614a18a2947d0528853151d07f234286d58508a51fc1621ec7d07b1d46accc97b30a5294e35614a235852ba665833f47317f16e50c1994a41e51d3145bb065c4b55a40f25288d2ba07e8f2c29690528f22fd7f10d14a5a4504528f2bda3a1973566fc8d1b939e528d5ada11a0dcb56664fd28652a1ab8867dbf06fb1610d234e7af65fc5fc978b76ada15342e2614fd15a30a2fd1d0b72f650d0d6545a4dc85a4d094d4bc664df5ec5b8868b4b325741f66542c2458a55a46b2b439e4bc6b2cc1695ed2f2c237c528b129cfd60c1fabf8bd9832dc435435dd91)
(k 9 15 0xbf1cc25cc3176176528de0f62fc322d398b2e2618b894d14a5d8febf85d8bf14e07b2d43e4529763ac7f1790b498a3f5bd31616e2b59125d2f08d12e1b28e8a51951bf4746f4ce91d7142eda11fc2b44b8a52da39e1cf3f5832cc1063f96e2862dcb697607ea3adc94e978314b69762da6c97ecc832eca856a9a62834a5b4ad18aa68314cb95a3f5953ac2541836cd6931425519042b0a7ea3a0bcafe8c8c89a15b43f56929456c16656d7f17e6283147e8cf654b6873d8332e5b5713ac17f2cda10bf19eb0b0616a2dd793ac33e5fcc50c1a5e5fcfd5a44644bcbf9fac2a3a0df32edc88c96d73ca566436478a9a5c4e78970e7991534eb0b88fe29a5c5cf2945a4d28fd39e1fab0a3abf8674bc9972e22e25a5a5314644b8829d1d3425c5853f52f6ac8b02547329c5281e49718a618528951620f6d58bcab60398c317c2e2758eed596e14a538fe03db563f81ac9916e2f6b09850c511a2dc322bdb56a69862f6504285912ec18ab08fd29d2f0b92b61720fe6295b30c614a694e6f85c4eb14a0644eb1fdab30656c1cc7598ad283acbb98abd8234831be2dc5dcc55b41ab2b63f96e179534b085e4b690a2c4c29616855707598a1833ac7ca3a6fa325f93a15b25c5b48699e0cf25c539be06289525c7c8fe37cc334c2745d8a70b50e66282b4508468ad2ba53ad20b3645853f40f93324e8d95e417c6cb0a8c80fd18a97b0656cb311918a5d837c4ca322d25e4b6815ad0afe655612e25dcc52fc05688b1dc2844597ed58fe60c2045695d2daad96e758664d8a32332b695d2f205a5dd614fd1a1306504665a75b4ae8ba12e14eb89950204852844e8a092eb682dd852f28e88eaba3985056d2d41953145baf25b50d2e40ad5c4b49415b43c46c81cd712d2539fa0c236413acc8d91742fc538971cd192953f))
(br 173
(k 7 10 0xbb8de86ca3a2bd7946413a475792ba5a46857f49c15a29a8caf265cbb86159b2d2bf9621bd4647e96909d15e12ab48bf8af6dcae8678ae97ecca4e16931416e5fd6949c4751934e2dd792ba5b469cdf2fc5745b5692c53f60c195434ae94d5e4c28654fd5a4e9)
(br 171
(k 8 12 0x584aeb424a57710d5c413f1f24eb4a14d275195e4232bb8699191e2bc8bf869a6eb896204ea9a69579086af2615711711a166d6d4bc27409d73cccae2654c2b2e5dc2e2ae8275190d30e32759b5b5a14845c4cb8b8a521f213aa68cab4abc9d210d10d695792c21bf2fdcf274434b6af265c19e73d972644fccb9e2b881cf6d57b20cc58ae8caaf6464b6af2a6865d712da948bc95d04c98638c26c2947f1c65f82ee5ba425e4aeb7a4e859856a9a33cd30ca85c5d33167d97f26c1fa5b5712953f68591)
(k 9 16 0x3420d09a95fc2c45bb169fb0664c2e2c88749915dc3564a9710ad12a9f8d35fda52861e91f25c468a5e5dc0852fc5886a8f22b5370d09a25c52f2bc2e2cf8e934d7b18305b8df15a1712d2d0962c1a7e1695fc2f6de8db9412d29fb0697ada16d24e5c59107e96d37c1625d96eb48b88b88cfa9a9baf609d16a2bd831713a46852113f66c15e665714dc0b724e64d79316c18e95a577574644cf8d0858af29b869c629a53364e86cca72bc1865c8af17e2d2de88e96d21accb4205f93630c53a9a191684cda3a29a868435a110d10d23462a9a6dcaf0eb2e23e421a315c92f2a693ad5a5e07e94ec98b70cf3562dcbf14d21a90aee2f65a44347eb3e27e3e4598cf10d2f6c897e15e274d297b1a51de6cd3f1a52f6cca5e17638c8e8cf042a9a2748696234a34a34a77b3e5ed2f5e45c45359117121a29a47486b225f8b894d48447436627477a3ad09711a10c5b427142ecc893a2bd7b5352f6ad7f02554d15ade814d2b48eaf229a474c521ad58c885688d1373526290d67caf0868eb1f25e462b564ea5e35e67cd599949c3bcb68fd1191de3f59f0af64c2b4578950f9274255b749d1d21a534778971fa5b4d99196dc7e96d12e49c8b08ca9a3e44b93a14d4dcaf6ac15e598f973c26eca85a527474868fd6657f1cf2da3bc5ec2fec88ef73d9905b57f2fc1fa29c971f25895e15e2fc1f293afe1b225cef2757760d61))))
(br 174
(br 92
(k 9 15 0x1425e57b24e20eaf93a06f92e4e86a57106993f6245d16912e2cc8d3f4b10c392727c6f94f0b506296ab4a7e07d9d64e97e13f3f4b160c6842757904eb1227ebc92a1691be2ec5789716646b127e84b93a5886c4b496a66417b1ecb50d0a52624589fa578c48fd16e9f857d891a115f16ed8a524eaee27e2bc698cc8684d36c495057897176949651e4312cc867caf4dcd3ab63120fe55d292fc8518533213f15e5a4bd9fa3c5a134a306c48bf5856702d57119f5e429ed599f5dd3709f09b1421423e8bd11a59caf5a42ce4dcaf1ab0b538c3f4b297659d5f2cc2ae2ee60cfd1a915f6c4b54a46c41ec1edb12d43065796515b59cfd6243545e87e8b562ca795b5c40b537c5bb1231653d710b5595694fce9062c19ed498753c5dcb4abed586ad771d661d9718313a29e57cbbb563165ecd306fb1619362c25c4e8df7145bb52c3b42b88c581fac298b2bc19eaf9a612e2bc6f8eb61da102bd8b68461c698af6156959521)
(br 142
(k 7 11 0x5e5870a79363bc4fd276441be3153f24eb485a55f1892c20af93a628ef24ebc86f885094abe60ad2cf84fcdf16141d832fc30e3c5892f25a4306cd98766469d853429490a04c89d31456af23224a85d8cf30e60cbf73c66c5e55f1291e2b4aee18a0c314e6f8af5ec2b45986094e1a1644bb9892bcfd58567)
(br 182
(k 7 12 0xcd8274868f155c4348d13f2ae6ab220c3aaec897e15f326d599714f2be5dda1086b2261cc586850d57dc94857113f0e79875dc5a53f2fc274684c19be30aaf833abbad21a162ccb98557caf59d290b48f122a4fcb496a6a8fd57ca787884fcb71be5a8939691e27eb062be24e3ac70cb0ad2c197e1695dc1d6c396953c0f62dc67a1a0f67899757d2106f9cf30c16e868f11aa5a4af59d89)
(br 62
(k 8 15 0x5dc5e53f60c57d674a43322c4644c11b2bc9215942bec598730615f2d45e4c19e26440fd29caf30490962b88af8ce8851aabb83c4af98755c6f9695c4304428df684a685356906a8c119e4fcb50af9667eae2c881fa57aee5ec1829496529abc80fe15e5aaee448af16e56c5da52176788e34fc55d4d09d305710af12a0af26cd51c63c5693a418264c75830ecbbba2345e8e368449c5a47597753c1664d89d57dab5c453cbba9a90b520b4a422426a8e35943c459d791672c20d51e2c582ce579aa3c5835a5a5038c78b1660d6916932255d793bc10d644645617244dc2bd875e4242364d51c63c5695ed4d0b4aee60c5ec1365aaee7485ec5a4c52bd674a5bd)
(k 9 14 0xc4867462a5218ac4aee11a06b304f129a3557114d1aab484689d0a73f46a8234fd1aa598af89d3ec13a4d8788d52bd436446241bea79372b6b88bd8d513a16e86b225f82ec588b35c4c485a4c492a6185a92705a8408fe56c8917e2cc8d0b52f64e95e05aa1a29a454d513f3c4adae22e2594a6ad21662bec295b4a49b3a41d619f23493b4245416e579875dd89177534316df813a358a76fc67b42057a6e62c67b9e29cc3b2e1122fc5985dd5f18b30e2154f26c5389d6ad714842ce484b7274868ad1e21676443226c921584314569ab5ecbb9672753703d93a788ba1872742d2b384ea429b83d89096e868f11d419136490ac22ce24e59c9d1a60eb2742dd212d257a6e5e85781f65f9b214f60ccba424d9aac485b843478b42bd977016760d91336d5af62f6d2ac22c20af60cc89aa3c56903224e96121ad083156760d7b0c193a77af22d258478859c9d1ab3c46c9694dc1b1274788fe5a421a275833641bea796713a90bf61c12ce5e49d17b2ce8682ce4a9b23c5616858953408d33e49da115f14320ec888397e0d537c3db3ed58354748b167d790838b11d2cf82dcaf30e90aeec4812ec59fa2144e99109d3541aa4e8c109d17b3545eb225f85ddab36a2eeb08a1867a1ae183ec5982bd1526dcf4dc0b314e5789b50c14e469bec5a4222a1aa56dc30af4dc2cc9f857c9b11ad588a8fe2ed8b3a5710e910d2c23129b98b14f485710579aa4dcc3ad21891decf9215dd4d6a469)))))
(br 180
(br 166
(k 7 12 0x1362dcbd22c69829cc196d2f4c11bd1a510a2f5ab4841364bcaf18230e8a8d90a114a2a95eb89832c22863bd8b30432a5b4af14a8a84d9b2358b08644b3ae23042bd2170c3644557109508d18a5287d4858b2ecd509513f1432f614ec5982528d338c0955edab1a60caaf6d58d345462cc18deaf634cc14dc2f6684d58aa2f63bc61c57a8642845856b7a12f17e174a5214d10850d598722c5785ddbd1ec60c2fc4db564294a14a60cd5484f1)
(br 142
(k 7 12 0x3055b08d0e349c5b826c26d99354d90ad95f5e4599573c4bf1991e4c195b1762bcfd05b9822d4bb9aa1850e6af97b18515a29c55c873f45aa5212a12aab9e22be60cc481dd6acc1b322f4fd6556159c1aac582ec5bb1661d9d02f5a533ac587eb0a9485b4ce96a3c5792ca1d362c3a6c5b360408f16942045c976efadac5b422bebc9850ce8c162c2f25a972b2aae1820f1685a530a0af2e56553d2f)
(k 9 18 0x2c217e48422ad58d34dc71b2a0af6d4a525204d8d64297212a0ab897254a538c25e4096a12738cc10ad94f2ceca9e20b73645a8a0989306157365951cc0b52bd4f18255c22c5a90234d3707d14a34ce32525eb7a38a0b55c55b34216ab282be56cf175442b2a1c60adace6a8748aba5e7196a1a2254d095718956cf129445421456caf96a3e8ab94a38c9497ace82ae9496a3c48a98306fabe3424a55729e2b6c197e33222a2c4af1721aa0a52fd990ad14a2fcd13c41aa5782f4af304644b54a5671793121c62e5a103924d99b34a5aabe685293069780852eecc86954f6acb90214c553cf12c2ca9830af14f3c471b1290ada1ab306ca8b105dca76ad21062c2bcbbb5660d9559c6ad212042bc3f8bb2ae0bb29ec38d359450c15e4d8c30b392e294bb05952f2ce4b88914a53a9ed598305dda91bb3263a4bbb2a6244bc749775954f035e9093e59d9514f1764bc14e2ed8b29e90acaab9830b529e1122d5672caadb3204fd8b59c59ca7b5656d95306b09723125b42cc56853cb3b2a7492f6642aeca98348432ae185787f176af8162d4b3a654322d499553dab07499570d5b306b89e218b17256d852821725ec56caf0e9242615bd0ad97a61414e22c4d98537d4f6ac56c5b95705d8ddb56a7a422c256d676659502bdab62c6f45c86654f2fe3052125e5384d8a51725db16ab868cbfa426155f1ab5dcbd9830ccb06adaca9b85b55f18b1723166645eadaab85959d2da2b6c2856d955c4b1062d572beb697130a15aca82c22b5852e25eca1b2a30e57d6d2bc342b698516d30a2c55b2e5674a4fd)))
(k 9 16 0x2dcb28b6814a5dca7306cc9fa1a65b420c5784b9a67ea1a0dab52d58a7316312b296d1c33160af50dab10d1e2c188694eb38e3535210cfac250c0bca5e5282fec898910d5e4a559cb88b38689aa38c6450d5b54d4541d6614b68f9306b081aa3c4274af2dd0d644c4878857a1aca8274df9e235587624c297f1bec59b50275ed2350d1433c5912956705da9e5fcd59875c404ebba625ab1831f59109569561071a3261c13ac582bcc390a788e312f435915b54d4857b15b1832ce30eb691d09b435650bf2ceb0834ac493625eaf8af9675c420eb39915b41665e4b392a2ce5fc59d95434b6ac22da167624b09a22dab8a9a7882cec8a1a38c21ab69b20afada38cb50869366caca8a85c4d2abe0c895e2cc52b56316a79830b156c0a56acd0ace4bca78b3ab6b6a820cc8ccab6c4b0e57c664c182c47492f61cafb12869910bf967187332c1ab694aca2ca6142ee2fed8b2acf8578b90df2fe1c3684b29725382ee615952bc654b29852e5ab59d613f53f04293a2b46856716219917f30d671721662e460a5e7e8b691d21a02e4b8b7243861d713222ece908d099342b8a5ecc9fa1361545c405db0e6a93630d912ceb681829b8ca3548694a8a8ca8698e32f45c806296ac3b3234cb95b42cc609851991823323294a12e2d412ecc8f218525cd32e4fd0c892e026cbb94e644973f46cb320b9614679a686a42b286449509d16d5c4f10274a56f4c88c88e965421ac8ada16d1aa18b2746a962c88354a559d190629196a4b6ae28a8bd818b4649d6d5771a95c4b68c890d1c6b285b4bb13629c294b69e238da14854d16d32a05fb2abc85e96d32ad0b4a2da788b8860b7a17237a654a7176b39fa21a2e40c59724358525c598c13f43328c95f060aee64d915b52158557))))
(br 138
(br 162
(br 151
(k 8 13 0xc197b0d0b22b68c198558c6bc58c7baf6614c5ad20a73f57161458cc1ada62cb397b0bd94e0bf59c5091a14267b220a75445b5630cc9162bd675a41814dcbdaca1b5544bdae25b4166435652f65b438454acec883845789b37435267551534674a6adab49a2df8c886e96d0dd2da434544748af30d655fc046b72c59915b4c297155c5b4604b49c230229ac8857ad26faced885784dafe32eab8e7815a4dacad29b958c59c2c6d08ad09d69d9d0e7997372b88bd84a9c22dc6ac57936b2a1a04e8f769d7b2a2a6a6e1be1512b44a8d56e45b829ce12f614a35e5b8a91dc29a5b9512f6d588e8bd9512b57f1bc1525b45694a0fe2a4bf0508d93848b21458c8696d17b1bcab82edd74fc58ca69572a25b5a726d9116d0ad17b2fe59ddb1362ce0d9b42b3ac637e29c56af667c6f4745ed4d5a579)
(br 126
(k 7 11 0x528af3ec5fd690539714fc0ad1acaf14e6f90e0b896943c579712d2b19570a559c234568a515ec894eca8b29950abb22b8867d372ceb4aba2f65c4bf89f856cb2a6e4db062fe56c5a45edbf15d60cad942026d3f60c6b15727e294a762d9105c4a11ac2bca759cdf2c42d25949f8bf94d2cab395e1a62ca27ec994d2bd5d07f17f56c1f64fc9b9692bc5b89b60cdf19130ce9)
(br 166
(k 9 14 0xd2899315710359512f65b4bf13f2bcd12ba17727c2f69b8c196d3169fb2659c23257b9eb39a726e43c60cb68b691959d3f1ec1713ed6d03ed8b644bca321eebd8655131eea8aae0c8ace8c9690b4ace7d8c095165459c434b896d2f65faf2bf95a0c8af65a55d0b895e17f27e57957544fb0a50b395e4e82749913630c69af61cf5fcd395717f2ae4daa2bc9d20fe3dc186ab8ab8fb1572ee60d3727cb385e415a459f6575670bb2b660d372bdaf0629a2484868d597b0b3b5655cbd8de69d7906193a2bcfb5fc10d5fd952ee1715fcbb8bf9773064a8a75e4aea1e322654254568a71b2bc8255915753f2dc2d264495162484b885b84695e2b45e4b88689712bac893a1915ec5a56d2145c42dad09794641d6294bf0568953dcb707088d60caf645cf1a92d26c4654d895d684b8962b386456319154431667d792f6fd839ac5aa2322bd84aaf25b45b4bcae2dc85c57b191464b155c1672aebc96546434c5f8a73060b134cf75ec5e4b886dd8314ebf8ca9832f26457b2b6a8a6e171694a889b05e4af59d190d2ae20d6136569a2575914fcdf)
(k 9 13 0x18b0ae8af594b8b2e17b2b6575950df5c5371a52a20e16455d1be3ed3f0dd2da1f62bc68aca4740af59d771622925442cebc99109b5449d6742bc7d9ba2ce8eb2a02bd795246e834c578a55e50d59434a645793623745e50d5c45c41362c48b186a4859cb193ace86189b37416a30cb7435953a456c2759d2da0b297160cc314e6e8b88b89a15945944eb3a14e17154583375370b693615160cad97164460ce94fc102255792e22d20ad5a4cdb42b6860cad8a7274594ad6740c52bd8319e29d1d0a70b2a32579bab39bebf8136ca87197ed78952145884359527c38cbf0debf829c4da4209d29d1343c3844da7e13f59ca88f73ed516743ed6d21a57591059d79694a8a3a13a34ab39a53225f8f75e417ec88f7545951673dc4e93f136c88a885faf6644cba6e38c58ae25685c4868caaba5a8ae8528644bf26d95274e95e4b89911652f28c856b4a2e215ad0ada11d2dabc97158c226644ad2da0a7594b89ba475510568c5936c8a7e2a25b4674b68dd1ec6945b43859162c2dac298166c8b3dc0d998a6957917b54595062ae26e85c57b2325893a6f815a4757917f2f613647579545950a50d12ba4849b5942ba468458fb20c4c87b8bb32e574b69793157135557))))
(br 134
(k 9 14 0x1991932feca96d061ca71367eb020b316e29d8716d1970fd13253b0e4d87e8e91aa52aae09943c04e9125b95e32e57c9b62432e2ece91aaab869d5f04b86058764d4f26c09b2be5bb12579faae8b38c49833f4b68b38908b72bda505bada58c2c65c57f30cae8ae96d2e20af2b42ec2b4af3a58153c30629cb715a2f655d2f0bb15d302579d2bca1e13a34c34d6517959c3845dc2bd672f6c4870af232615e67ce91eec0aba1fb6247b8624bdae214a16ec48e15e49d55d371bd0a5392978e9385b50b129e5fcc5b525b455c26c52859cb71d270af61aab6af21fa34a3f5952ba1bd6d4b6ae217f2dc6a85b5832ba2e2654b68b729cfd6a5210c317f0af43cab9c215b6943ecbf88d5b4b717f316568cf97f14f15e9082bd4f3a462cb29632da979fac084c8978bf12a484c510f24259c9795e05f897315571672aebc96715e9f8ad8a743cb708d35697bf65fc1cb4bc6fd635fc17f3847d8a573c58aced0b12c384d97b09b34c26cab84daae694697a4a9654528618a512f26d7b0c31632ba5ed9509b1862bcbd97f604d32b40bf55c9d1a6384578ab80d2c49363855d22c619d213f23405db0eb1a5e6180d6bf87b2bc599f614a14a588594b897b61cb6a5e2fe2c45fd7759ca73f41eeab97b0fb1a2578bd95d30c09d1dc5ed7f1bcbb9c20bdaba30cbb1572ee53857ab64d96ec8a9a0625875940a75c4c509b2a4ad029c7361c5fce104694e2b65a8bb26cb755d31)
(br 155
(br 166
(k 9 13 0x60d9f15a1c2da9bd0cab121bd1a45f9a229c608df294685cf176bf8df14e70af2b38608619a60df384f75943ac2ee2c5893f41fc6c87baf61770af59d896a46907baf633e59cbdb12ca87e97b19f32258856d9f0e6b3e6457b2fc7bb022bc598d317613a3f8fd0bb1be34d7b3a42bc5d8a73dce15740ad30c5b8fe0a52fce30b391a5fcbb0c48fd29c35ec5bf6c48fd1942e25d9aa176b3b125e40fe5f8bb73c4bda132abc8418df97f6857168c05d2fc7f26c9d6f4624bd8a7053af66188c8fd152529821525ec2a4c085389f176bd94a384f755c356758624cab161aace8bc8c313e37cbfae20e13a43ddaf5757b179306ad85fc4f8df44c7b8bf1911ee2a45e94aca829c6f94a384645950da8c3295c169d79068dc11f6c5897af61d244d7f5940bc94aebb3a33a68d9333617644d7f5c5575441c2654d302a55762cc18d7af6a8837d8b3067b82f6d797f544699c615165434453837c8d14e628a88f7254e107e8fe3122bdab17b5447b94a17f34ce36d427c67d4f0b114e6f86a58b2fe5ecc18618df385510bdb2a11a29c5e8a9385ab0a91c27b8921fa544344bd95165422ca885d9ee2bca535569)
(k 9 15 0x30ab49fa06749b2dc528c12f41636549b3027eaae0af07baf657cdf6240df26c5dcb395ec4815e6e8c5092578a713e754d49cd1958960458c1be6996326c604bb98b15f2c66a5892bd953f42dc6f89908d3041aade936ababa9085a4dc94a2d22944e97b2d2cc89d294b49f2484df1f509d17a52af23ed8909793a3745e83dcc19f66045505eaf209d75d5709d3acb494a03ca5e3a49d17a70ae21be55c06f92f58cbfb7a3486f97917a70b120de8e12745eb3a1d660425e4c9c26eae2c2864ce905eda94845e4c097b07f1be2bc469c27484f8af3dd8957425e304bd2ba1d27e8ab8ab97a5743a4fd604166568bd14f15a7e94a25e3f43f417637d7b2fece8d6362574b30dd1fa11a3744aaba749c2b2813aaba2613a2bc7e9d224224244cc185746ea42c49be5b8ad1aa6a8df186908f70ad0dd13a6fa26ab82b4b4b222f61522755744d070bf9692bcfd05fd2104ea42574fd2bc2b4c33a4550316908e962483aba2f40a12bc5a4bd97f26d213f4691571d613ace8bd0c198a1693152115a7e94acaaa232a242ce8ae8f7067d5d1fd5f05898367c7bac61212ca538b4b06bf9be0579ba5a595195045ac62ee5797b6255d0b495a3744e8ae9692bc58cae8ad0b195f2bc9d2d2c082a23f93a52b3a748b2874965374306a88a9054b2a568a505daf6312306caac64eb3a09d2f6ca9890af3a55d41c0c29f6b18bd8dfb02ae8a56242f6c4aca02bc5dac652b3a594e93f549))
(br 113
(k 8 16 0xbf2948982759d2ba0a893aceafe7485754f0538b317e6084e8c15ecb48a90fe5f82657b3a4a514f13227d131c2bf85ec3f96919eb38385912d2a7814ac8b3e3647084f8a770d3f1ec59c59d1327e1875fc9f9c25ba9a053cc39ba5dca92b4264c104f9ee0c22343f8a92fc7482b4f71323a5510bd1529894a0a913a2be29d5127c15a5381522d90e4c97e8985d8ae94d1692febb8bf967214b738557014a14a53adac4861ca7132b8aae2d20c133c2d48d04c91ac396955d650b3a7e1a2ab9630a71522dc2ec538b70b7364e161c16ec3ad2a695f0b715a23a189235572645a433aab94d265790ad13a6882a5651652e25b4152b294e2ed872be5a54f5452f)
(br 106
(br 166
(k 9 14 0x18717b61d7153cb69672fe15d2bd770c8ac617ec39362bd5d0688df2956929e1a22d2d18578b75dc17ec392f17b17b5754f26de960c2dc5f8b114a177624b69512bcf71760b73dc5d859c8794f5ec2d27b8bb5dc5a4a89672da2ec5ecf761d9507b90f5dc37d670f7176abb122f63225e55d2da083a92c388789b25ec8ac61a2312ca897ada2f237ca55a5837ec574b489f9691711693154f0ab8c55a55d12115d61c992ec2c4294bd8b482a9b24d97e2ce5983f4c496d5a4a88a79672ee9095e08b0b391626caf5a4a8b0614f55c578bca5e5fc61cae9325d8d60e621c2fc4b94a1692ba628b72a2579eec58bd8bb2b61161212846895d15d0caa9eb498a57859cb493f2ba578418bb294bf0bd93f2ba6293e2c815e439835c4908a896d1ac13f2d245890835ad2a795e62827c4396d4742ce9086d2da5787d94a5f85a49095e2dcd12142dc4f830e5748b1a2b896932a5b4af16d2ae5a4bd8bb294b104caf62f612161cbdb0656c3d8b49912425759353c04697e4589f2ec322b88d156d5727e4db861662fc4f8b71571fa34c870b317e27c2cd5744c2a2c38abb222ae6885b46559f3654926c37c0773145989b22cbb0bb1365f89f295a7)
(k 8 15 0xb715e2ae7b81366c9692eec485b89b55cbf02949b3f465459cc5977624382ca8ab8aa4d8c89692ae05fb16628d389913ac2b128eaba9085fcce8a7abab887eaca15d43c908af9faca84855d1fa348978f75b41fa67461d5d5c4575650d155cb4b3a574c184e8af3a41ad21654242ae89795d3f4691572fe0b35952f5b49b0b29a20af3443689b062a1e1b49d67406f8af31595484fd04e9a21b40ee97ae2b694a0df176c88205573dc1beb48bc86fad2ce8345835b52f01ad7f57c6546fad290a3aa887b84845aabe2d261d4f0af93a529d22be624b29fa0bd97e08d2d25fb062f68985a5953a58702ba5a88d6559f57d0715b32e27e544b4b0602d49d2959d3a4475215fd49))
(k 8 13 0x748b395f18932e2f2485872beab855cbf2ce83a3a12f1bedeb22bd8fd2424bc6fb7ac398109797f5ec4bcc19874fd6d029cfd33e9f829ca78df6448caf6b381bea786fcd0b12b3b221795ecc092161d5d17b0de8a56247083ed8932ab6b224645e45e5872320e159c312655fb5e414ae09b705b9eef4aeec8b6a1212fc645792ce19168ca702dc732fc539ee2fe5746448c91a5db42aba9a0e965429c5d99553403a50761d95312bd9835744bcc182b557113306838fd654322ab9832fe4bd4d5b4674708a504d8a5322748bfa4244d9505fb12322d28bfb2a8eabe22629e7e94d0bf8b743ca78ca95d33aaf9d214d33aeb95f4bd7154433aa895f0b75745b4aea9a1d25b4fd14f2da306ae95f37d49))))))
(br 134
(br 126
(br 144
(k 7 10 0x5aabe55cc2853cc2b5660d610af14a64c4b84b829d8532652b0e13e1765284b8a71324b97218725c5d94ac28b18971a62ed7755d6505daca17630e2dc9b14e5a861c34d7765c9705ab0e34c1ecaf19757cb301425789f654c50af17615e2ed95354dd5740d6a795d1672fecd84d8bd82bd9559cab94a355910458a78b29674bcaf6ac1365b52f0af53d830132578aa1f56507913215e30d6d3145eca18971893422649d294a761d4d)
(k 9 15 0x2bd3f3ed651832b6274bf8c197f18366c152274c314ec89620dd0b74fcaf59d950322d7858a1eae864d2f3ed6505fc5798615e539621421f46189d3a59560415e2c5911650e9584584b192f2ced898603caee14333e3c9ba578c316e0579bab39574bcfb0dd10f32258abab88538c195e14f29c5b8315452bd710a195e61c9f95721c2c6618604a52caa7832246b020c1b0250a8aae9d20b68a561d650c518361d632ae069d911832fec3986b18c3aaec0839e6e46e95ed5ace5fcfb19158cc39575c52f03c8ba19f6544bcc1aca51475097354306ae8c086a4c4a9e2dd5d314574d515d514af19529e1632bcfb29403ba5e5fd8717f6456302bc97acec890f514c32c54d0b28a18a76550f2be0b31952bd0f2be7486bd9529a2ee5354359c1a15ec3758730664d650bb0c896d6d429cc1b4a5282a5915954d4bc15a879872be1830af0faadb2a5a811229d952d407d654af354b10c306b03c8f65384b1f657aceae82c55b03db2a15b2dc979365a829d6716725eb694a0b759c7482c4b38a72dc29d2f61c2bcccb06b2a7e2ca58409d14aceb560af1a6b2856aba585955dcbd8644c59975dd710b726e0a760cc58b74fcb109f86554d0fb14220daf1774fcbd8f657ace013a2ecdd6acccae25ec284bdadab38171534bdb56685912dab181522bc4db566658331617625c57af6b2a5ea2a820bb504b080af5dd6512f5b5412c25998517f56c08912ec9b3e57c302448b326e57c1932bcb30af56caf96a74834d7707b2c257aceae827ce925e0ae96a74aee2feadaae0b3ac2ca857cc1a5e12eb3ada1911524d8b916725c2ce7d8b3b2a61caf5945dcc185a9d215e55c5b98759d5d4fd29))
(br 106
(k 7 9 0x4d8b909b584a184d97627c5989b55c32a5796d585290d316e2bc2dd671368e85f8c4827e5faba4da9a6c86ad9530a53cc18688c3a9eb2813625c26caf265870b89832cac3a9ea68bb84d96109b2c2c98c48c2aae585772cc286578bb0bb0b091a3e9672f6a195eca9ba07b73ca195eb390f04db221952bc8eb122ce5dda961d4d57521)
(br 116
(k 9 14 0xaf85ed411ba5342be4d8b965450c5b82dcaf1660b72bd5b65415eca9810ad85ba7e4db2e2cc2dc8927e57b2657c234ca8c595f32e56c9b55d292d4b2aba10f26c2beca86549b2865aaba2ae5ec2f6d2a86a69e20ad1572942944e81e47b8af2657b534384bd8d3595790b51ba2862865ec770c19672865ed9126ed5a9a15e2e5655746945345293a15a2742ee3cb4a4c84c85847b1ba5783d82bd430c8b02939ba4eaba30c26c50cb19572cc3225fcc097949c5bab65a82f2ad9712ae938458b334cf165429a615612ca3264fcd30bb12a04fc771723d8b086f4bcbb1832ee584a68a52bc9d38409d176378f213a1365aa7e13a2d47b1665ba82a28ca8a7b5660c53d650694e2ae262457c5b8af654b5038ac091a132878af2be2982a89b2be3db2a5a8698ca96543caf92a598dd57457422c5a850d632ce594a50938cba86ae9bacaa8a2ce34c66c13a234af59cababa0a52bc294bb53c08d2fe5289b2bc5b85293a34d8753521)
(br 91
(k 9 13 0x9fac294830e5fc7dadaaba622be43cab87b8bf31427e3f90f12955ca1855cbf07f4fc87a9a4a8b384fd4123ab09432d55d032a265876949f87516725e3dcc55340c3aca538b696a29c7b8de26c43c64587234132c39793145ab4aab859c7baae50d5d4c4d917721e2ee10f61cb3aba57d430b0aee30a16a5c4aea62cb85d8574d330e4b84745c94e59814ecab1212a314a71c6c3b4a3ec17ed790f18aaea62b2aae2ba684c18c393a17f59cab8bda1e2ba60c186b3b42d292a13a60cbd9672ae2ee59d5d0c311625c4e8af61cc5187030c4d8af62587154bd86197f1f60c515234ca70af3dc71b0ed28ab8b395e2fc87abab2a9a9082cec8aee43c5fc3642fead9160de699662fe2268792e041899595914fd5716716618319b59cabaf20b9162b3a829fa5e2262bc7b85fc878f22ae4bc29c61a1e548d92cc15a26caf1651a16557f25e16725ed7a822b68792e3422ca1772fe9385895ecab220e159cc995b5053f5846acab98326e08d1ec4b8a195a315a52f6b38bda6e5783c88b1372ae26c9d2fc55c5ed3703d8c3274fb5fc0ab8de26cb093a7d82bc4e89759d411672fe5ed794bc0bf9572b4599162bca90ad13629c6284d95e3c84d8a72750f167306195644c18568bb93aa0b4a2f2504bf9835b53f53545)
(br 86
(k 9 13 0x584f10c50c09c226cd958c3648784a8579e209b2545f9b2c98254bd90f2743844d9b23daba13a22c5e4d92ce0bcacebf83dcaf2fe59c7b5ec17773c9f97b07b8bf5dcb3b4e3063ed7f7642ee618bb9f6dcb4aa282f6c4862b4a09b29cd95343c41872bec0aca6ca7e2f2504bf997057a9a5057b1cf32e39e4fd7917930a504bc9c26953f1bc314b159c19126e4d8b15e426c5357b505630d2afe60c364549c20a91b27097b5e40d3b564da9a2cc678e1505615152f0f10af0b5057b12a693157415ea681e4af06997f25c2ee3c95ec899ea2ace16a0af2fe7da8a97833c57ac60af5355d0b398b5c429a57ac215e07b2bd7702bdaf342b397731667b22a29eea18b088e9290c0a3a21cb389b2d55d0979c22ca1654bc9b0c8a9a12f12a7084694e65d2f26d65694aea6234a1ee59d5d09b5351d36457413662a9a29a989e203c5b96544db2e17f2ce2ceae8d134c6445dc4d9a23eca91911f626cd95942ee26cd932eb88ca8644d10bf1ee7dacab082a56717e3dc6c89d0ca8a529acf9670bda9a2cd2f4dc878938d30d3136d28a905489d4bce16457951557)
(k 8 14 0x2e55715d0bb55ccf0594b0aeea295d2bc5754f05d8af14d5ec16a6794d6255d0bd99e3226bc1e45a8bb1b26797f5c54559c1635859502e4cf5ec2be5c89b09b315715742baa78c898759c5ecae96306557b30e52aced0a9a2e22c2c99770bfacea68b895d68545484023462b0e98aca0e11366458753459418a312bfb0ea6ac6d2826d4d3c4594ab9a507913a7081b56acccb22b396350cbd8342bd9a558ca68a6aae29a4e8b51b2628d095729a594a91572c64db9e06794d27ed58af59cabb72bc8bd83749d152b3819ee7af25c4684a6af6b1a8209d1522ce5fcc338409d29a70a1ebc84d98305393a36460cbc97f2ca694a9384a19f62ce5ed4158545185062a6230a5ec1366c8989852a45cb0eabaca1a531418ac3963163475891655ec50c34ac89715ec09d315cf16368c1549b624a553434aa6862aca5ec13a50cfb5c5454852f))))))
(br 142
(br 179
(br 176
(k 8 16 0x332614c08f12f20c195a29cfd50457c2bc356ccabe6a9a13123566247eb2a1bea786aa9a14f2a47eb0ab48b2850d632be5a5950ca9855a4c196553d2102f2cab666256955c37c1691e4af1be7e94304595a0bb2a56346450c04b96e67c851aa10a254549be3c5b35a417e5788b0ad12a5482fdaf199356cd93a17f275a7465791bd30a4647eafe50d9b2ee25e2fda703f90a2fe6148b08c9b36149d6840a96ad7f0fd6056506195233e4282cc67952214ad1aa2d417ed799b33e4e837d833563dda75e46acb49430a946439ec19ab3f4322538f769d953ec73cbd87b96e2fc678ca875b4e5ec6147e97b68430acc9692f6c19bea0a8a3125ec3f4ab97b6bc6ace19be1fa5ed9f0bdb36302ca83047eb0a2f6a2b421453840892bdcf20e0ad2bc539be7eb06c8837d7b033c856646145a8f2709430a70a72bcfd5043566f8c1043b5657837d8362441c6faf61796ec60ccf845b16354df17955db35a55d)
(br 162
(k 9 14 0x1792bc2bcbf3145b85e5a50e164460d6904599e2f2c1b9e19e34a5a583374df0568b713ac082b46f07b97ed3af266c0ad6fc2dc69cad5e5a117f332b2a32ab86c8bca8215d5a407b95b215852dd4169415e29c549bec28ad68418337d850ad3459106c8ad05492a5bb561c215256b3ebca3207b2ae568bf96e15e2dc539bebda9a097644274a70a72b438cb71770973565b8fe1ab132c88655812f266c294ca95d352c88f23366541f6c095d6bc872bc664b186895d2bc3223c8c08bc981322574792bcad33c332578cf17f29cdf50c2f61ba568d56441fc5388b0578a7384a1b226f86aca90458d927e694b70ad08509f94d6ac67b9e459c2c884285699d314042b565495a18ac189fb36d28b18af5ed695e4152618a716e1cf10a548678b314a29cb5664366615692f20b714e709976641522d47f16ed586799173c8b1911b332ec28d0b0216a1856cce116eb482b5ab07c8a56ac6f5e4af01c52bc5bb564283e5a573d793022f2a693a7da5e0c28af306b49f614e644664c28ceb2a575690bb94e2dc29caf504790df25e0568b9215e96142cd8b30217215237c30af495e7d8c28a9655b903ed432bd7721cfd)
(k 9 14 0x1873f52907ea522e5650fd504152d2829d8b1aa7ea9a30e4a4187624f153405b97e6ab4a286788b69993f54158c594a18354344f11c6c8832a60caf3545b81ccb712e7185f9e2c38c38cab4eb1a9a908c3837e9f9312b6c399b4a41876647ba420cb96ac3829d873f490a52b28c399518732a788d52f2a6aae0fd3120b762c485832f2a69aa0d5534979c629a2f2ab8a6a5e7882feceab618518a7e8314549be2d52f2feaf86656d19d68410ab68538b53f59555d295a42527e84e8f162412a718f15342d461c679c6a1850c16a839431fad39722f6614a0825cb31767ea5219e4c42dc70a9a71883850cabb321762be5b8df69cb90bd9660f25dabe838df0d0b1661d574a42dc5ecc3a8671869cb31421be6285d8d794d2bd430832be37c3dcc48954fcb7355fb2143f46086247b92e2744c96a1426a838d4d0458b72d4789322ca6085b9aa4a836579242628a695720e1432d4f11874a450ce31bc176a690715720e1892d47eb321892ae9f93107f1be2fd0769cb90e118750ce305fa0e55d290534b73dc17c4fcb917e29a5797629a3f5833548573c2be2e425cd516ed38c586ac2e44e9760fe5b8bf57da741c17e27e5b8af3545ecb49c63c54d5dd5d)))
(br 151
(br 180
(k 9 14 0x18206854f295a53c4948bc8b2b6666c5ab5615adfafe04a8ad6857930ab18734bc9852b4524c884bb0a7eb06a282c62bd450f1252a899930aa2916bc8948578bf2c65ed4537c61c22c354a28af544a6afe7d82fda51aa2ec2ece353c55caf85159f60c2ca34aafaf25a8a282b46b19e459be2ae60cfb18518b1b338d6553dfb21410a2d5650fd614595991830a792e66d5129a6a8b28332b29824a8d50b292a29cb538c37c5b4b50628bcb4a1ee2e56562c62cc3adaaba520ad354f107795130abc8bcaf60f3af660cc2af2b1a8adc8b28d59833366a8176a8abe5345a98303f497544b962c35415ea78c316ad29e20c599161cb51be0c398a18a355a51875958b19b5b5574a45ec5e4c2ac60548f11b20d642b4216a5baf20ad0e6578b53ed7f5149b0af1760bb5458b02ec53b0e2ca6158b53ce30579f63065ecdf514dd0c1ada5e460c55caf97b2f2ce8c19a15b4c50c5878af2ce98318b32266cccada6a821589306c2830abcb060a96843567db661c566d515fc5e57b51561)
(k 9 13 0x3145686145690a4ea8a2a2b685e43757f306a2aca1512ae302c287d87daa2d5afe60cbda8ab08bf8b09992a2abadacd9630718d553438c5ec689aaa8837cbca8a28a0d151471aa21455e53f5fc14e71a9eb286157b2ca1d62145ecbf9aaa881f6a8afe5ed45584514a18b298529ad181664c5a708b30a515b714534a615b360c2fc7192928ab2b621895443965ecd104289b69d995157958d9114d34a6143c46a9a5078b4a35430638d916d54d30ab183167eaa23160fd2a252b3290827e262a88a88e6539b21822d52138c18214e26d7f484262705811faaba52b28a69630608fd4a45caae0c51991fa315652e433660caf17e2dc5d9aa08d29ce35442ca30a7e97216e718aba5290adac380f22bd856641825a89f9853f490867aae26c6bd3f1825a8bf97b30e6149f9fa485654a416566433cc155d61185060acabd987033cb55e438d654fd4917b2f23c4718356d7af63f4d504d9e238c41c9f98a355a50c117f2144fcb90d938d655455f))
(br 137
(k 7 11 0x41ca69615ec1b2304524adb0e2c23545aafe83837d2912961d072fead80972dd612d4e357c62438d4d05a9aab0a9eb481aab49652c2a785457f2c2afa425142caa88d90bc8df68429ccbacaa286a86f810a6f972908d959418b594b91e2a8b0e1aa2dc569165f8b50b51be4f8b08608df4a4a70ad19f30e5fd291aa2feb0ab6b489495116565cb496157d57)
(br 144
(k 9 13 0x7d28ab289d0bdb5e3bd6115d1a25a95d2d2b08a29695fcd50538fb534c114d19b0af1a662d69574fd1612c6a1aee2c61a332a574d517b2ee5b81952d4d560d6958458469cb098b574fd0b6aa25145ed5d1af2eeb0a869382e55d1610bfac26945847eaca3555106156160cb68654c4a86bdabac886f830a186529fa5caca35417ec98df06254d5ed43575870c2ac25940bb62c4db2609b62c62afe544d5029dab2cabf99309733e5d9fa1655fc08b315ab35432a5b4a8912b09beb4a9e1fa3545f8618b697e65c2ee594b68b927c264458b92fcf70c12ee2ca2a24c8595853f4b91774a4a761c29c5b4a881124d9beb29720b2932bf97730a13a2ccb751419eb28c113ab09f6037d8b655610df354d08316e097f3f5650df16a1be61d650fd1aa2ca315c10539fa37c6ab3ac596105b8bf1be62ada94ad2ab82a25c86acc399530a359aabf86a8f102da595ab2bc598d6bf8604c3b0a2a27582ec59a9216eaeaeed39fa1875a42d2304679b562ccbaba32aa885fd771995a4151214df0cbb0a5a45d9fa5cacaab85a8948d5524aea861816ac18b1aab4aa2ca9850cf0c4b56a88d8af6605655855f)
(k 9 14 0x4e93e53c5fca7982b085e4c593a38c38c4e9821512d25d89f3554d0bdaba163514a8862d515a4ae86ab129f9be2c613e30e4fcb92c213662c778c527460aba2f6a883bcbf8e61612d4b925232a304d55a50703c4a2969182a68d55fc4a44e8d91612ba7884e86646caf28ca8a252608275791792d25d84596956cd555c09d10a6295f2c2ae8948b91aab4a0e2ba2beb49451692c230a60422d7955cbf8fe16953c23239aae514a737c69c4fc578c1057a8a5a4d55fc1aa6c84d834ea294e365791452d26284e8b915d5146b4fcdf06ca7e1aa2e5870a90e60c512a54a522e46aad283b060850993646eaa215b2746ca8a1512d209d255451513046aafe04e94e13a71a7e5ba9a24e53c3047896928a2d2274d55fc0fe3ac9d2dd610a8afe09d1b2bc82e56528a35b0613a354bf9610a51fd5f026c9d364b48b094ea79be0b19aa6c85c98b0ad96e5b5872be5855d2d213a13ab081be4d9b26aaa283b225f85c8d3ac62f65a45a4d553c16a6155d02d4d564c6fad22d218a6a8624bdb5e5baee0af2d42f64f8bf3541062fdaf2dd275840f14c418294aca1773124485a8f14c41aa595c10bf234c15745e437cb90ad3c55161c1452c2539be33c1aa3997e7d82d4811822e42dac59791955b4d294e2e4b512a948f10c509f34c17e4f839942254b73556955c574b49611f60f1574bd96928a2ba3ec538f6568578bf1a66a83545a4bdaba07d5047da8a0fb314af1452fdaf2dc5e42fc4f9aa5142fcf155c62cb28b48f128abc9570c558c07d2b4628d51ec18aa29bec1a7e1e20f1177355b50d09792f6c38bd9656458b2c2ae8718d55a54f534f7)))))
(br 126
(br 144
(br 166
(k 7 12 0x57435667c8b654af59c08926c6286296529dab0c097b6458353c30c538da97a25eb6897ace187685570c50ca95eb394f5849d09f16930e22caf14f13a4d84d81f452af657419159dab2fec386548b191136a797761cbd977655ab3063ead2578d615e18a1691a44e936a79a72ecd509b169314ae97f0a5116c3861cae95e186978644c398932a5782fe4595e5da9ed5819153ca52bc30cc398a0daae258d2f2fe4d8b360cf1)
(br 174
(k 9 15 0xbb4dc57c30ee2ada0df61cb18af2e5290a799f2ce60caf0af2042bc2ec57b1617637c59b4e5c80df1acaf6ac2bd970579631f4408b92ed370b317658c59c9b9872f657a52ca90a32658415f65cc18cbb0e4b9e20af2cc57c579d60bb32e6985389f306c392e9484084f8b13c42844c8eb4dd890a730605ea9e59dab5a4bd94f306544971695842ec4b8b369cb9057b5615e5986849b04f90a284af37422c2bc5d94275a6e055c9f6bcb31d613e5ecc39575a529065cb327c65c5798725cf1654c5062b562046ac5a5814dc60c2da3db56788578bb8a7ad2d5825cc51664082648934e1772ced5ac25c85b82bcb72245984d8a7166cba6e1875dc6ad693c59507898b5dc3c569182b8861c60aae37c55d5f0b71852ee5ed372bd292d43565ecaf0daad24485ddcf16e55cb30b33ac26c758af6042f6a49691f416916925cc8a9e09716a5384b8b32d269aaec5825c2ccd32c60df13e62831442b86c2b4218768c42b22ecb4e5c82f6b4a6e61c62d572ce1696d461cc9b0a2bd810c3b3a16936261d9d382ca8e08af6047d0b499362cb3834da7362c28af2e5295944a4b2857cbb0939872cc6e89b9be3bc2ed4f26c3060fa5dad25dc50c22cdf374af6542bc1ba5a4bb95ed58bb97165c2bc3e976d48584af1830af2a25d92e16a28657850d6930a30a61da757cb32e4d5)
(k 9 15 0x1952e2d5a9e058caf6a437ca54dc6a96117f214af16629c37ca505790ab0829c52ac6157314afac24e8b497f2be58455cb195f2943ec584df214b905a4bb15ea7825c6b14a6f9aaca82d261d4f1be62cd55c55109b8a885fd7b2c652abe585890b095f6052952433abf9771773266857b17761c5ec37cd1ad213629d876f4312b197f1be1be6257b1871be6a94a0b716629c6fa6e2fe5a43ac665851932feb4a5e2c25fc62842961614b4abe5c837cb90c31beaf8314df4dca554430c538448b312e65c30ebf8d50a737c4126c3149b8b49365dcc52c208d26d851cc32b02062ad21875dcb4936948316b49363053705d9366a8fa14e37c1f668d851941665a8df354a50a71f630a1f644ad204fb2e29cb517659865c53b2a12f2fe53b0e4b830e9797f29c27cb19872d4544bb1be52972ab8a88bb8eb60418a614a502bd8529475b023165dc0d66fafeb4809b182c594e30a5d94aaba6e30e07d25c0c38fa3595e2eca5314d5053b0e6444185d8975dc27c5d8af3ac29d690bb0970971062158715419525c6f820c97314a71e4a52e54f5945440851873154f65429e545a70851d629e07929c57cb515f2ec6faae52927665652e478853d830a7b562fea8b2a5c42bec28abaee1575dc8114f112614b9595610c3825c4f9beaf98a16957cca96a2ee3425dd5f52430e628bf96a3426f85a4b51be5c8bb8ca8e29952d56930d574a56d)))
(br 140
(k 7 11 0x282534b09430a737c53557062cd3a822e56d0d55353f14333e2ae9f8ad8a70c360c15e25cb914229d8537d450644c1a7e55d6d0c88b955d650b89aa294332b1acaa0858c4eac24dc362c289f97b5c4d55341672dc2a4585995fcc29432fe585990af2a4a76542c633eb3b620af3ac654b292ecc825c9b09b29ca937c32260cbd860d3f2f65998b0b359ca91a732604f93f16e598fa2b56166541514b1)
(k 9 16 0x59d612be30e16a29d614fc2ceca95f030cdf0c52d4b156d690afa5e56cc186f97f2be1fd7f186504c3861abe15e30e4d9be74815ac8a8297ac659c6a4ce8ad18759c27c3224d89f37c5d8c13a5570bfa5e30a5fc2bc26d5b61ce90e10b715ead8a704b8c25a4caa82c1857ace9faca2822d29f8ca856d995946a4ad941355910b30c30b19866f9412744fc6186faae4bace1834fc61c61cc8983505634bd6d09916d0852c25c92e12e142618bb1411422e4b0850ad25790e09b2b45d8c11951362343295e15a2f62241247d096614468b92bc17b1125789f65457c579725d90a0ca8fa5782e43bb0e4d8ca85db021e499314112578b903b8af6041fc9f8af2e4990b927e0d660cb31764f8a08359492b66158726cb53a55d0d506a8f16555d1830b3355650caafe37c186bf8598a72dc6fb060c5aae15a294a76542dcc59430ad30a62d5757430656d7f37c27e49d830b75dd416454506faba17f56d450ca9810af1f5651772c655cb495b51591061aca0b72bc598b957430c30cb3515834a4614b882caad936bf9831c53220dd30acb8cbab6ca8ada9a2ee62c32e2ecad932c898315eb2aba08113ab08b89b532a136ae9e2057aee1952d257b06ae8644b0b0665c584cbaeeb8a8aa081beb099558c27e4f8644c186b61ca095e17f30e9f981107316ab865d632ae2b65b8ad997176c3bae4daca2ca30ec285a8d0b0acf87d3020bb32ec38bb116c598532e598c38b530aadb2a2f66042d4b2981234176c59610bbb16584cb9661872d55b654af011a578a113e2ed8521427e5dcad98726cb538430a56d9507d132628579871763525993f0c0966ad96a5caba2c655cad85785c96656d5d2fea2a5274857c5a5575b409b61c53a7e04d9665a58755d651850b31babf85384db2658cc5853b066fa8a0b33543069f97b2d20b1294d55941712ccd5534594b496d029d9160d63515414bd0f)))
(br 162
(br 110
(k 9 15 0x1670b113a2ca0af59c152ca92a27e33c579a2a682bd6750d190bfa6e057b2abface55d132b421eb896d2f61712642daa6965215912d20a9594a697126e644b29692bc548579664285c55130db11852c2136b69f60d3aa22bd7b5052f0a192f2823220b150d952ba12f1ad411544bd3f2bc3065ec5796549c4d8b3a825d8545952da5c44645457109b2a2322a1b2a57850caf17e15e87aba3ec30a62cb3a324bd41274d50ad96717724e65ca1a1e17f19513ab0832a378c094a62ace039963314a513ab89f632a5c4bb997306aea4257818b15eca97157591157286879412ece9050d672bcbd8b6957057a32b393a2e25fcb397b090ace5ecaf10f58ca719e2ce5ec14a50d672f6909ee0a75fc2e2574c097b59c9795e19129d6327e2f67baca1712f6ab98b15e0274e926c6195a2fc57afe15e294cf057af67b866cc5a1e16d64c654b8afe5ecd3a4253aa213734e4d864ccfaae4dcb3b0234a4fc5795111969d7f56c5fc5b5672f614d0a7314bdace5fc584b397b4dd210654c533ab085fc9d2c629d6746414ebfa1e1860a6a42b69192c65ed670a8a4216326c274b298627d192f69b8579632a226cbda5e378b397f0f72a2908b08b1afe14eb3a3243da70bf16326d3f60cdf)
(br 98
(k 9 14 0x1aaae96d01d6585a72359d0e92c2ae8758851361a72fe6f8e62bd4d1650caac22fe5dd650df2eeb6b3a1be3a55d0f719e2da50cbf89d6854d66cfb0eb25e3545fcbd9be32a4e827c57966aea6e2fe4bc5c4b28604bcace5959d05c5835fc372a89710a70af1ac6199f2febcaf6a6a6e05ba9a5fd370bf8df535670356bd8bdaa2a6af297ad2898615630c297129d572b605294e5a58308b33cadafe2ae0b290ace8d09652b52f0b69166a8615630b694eab8458a71212264dafe6fb7e1aa2ca7485a5a11aa0f22feb4aca978b28f11aa25e584b18d52759d06aafe0ba594b484fc5d2cace8d52e297ada3065dcc999b34213a2a47cb961776accf9935c455cbbb0aa6af21be55c74855d6544c2c6a18d51be2261667495a1575e4b085dcc2a4260d632759d04abd23e45fcbba422c2c2a9aca82dd4d1be2c260cb105a4bb2dcd796915aca9712ca534b313a2ee5c4a68da748535770d096653467aae58d215750f0b2afe0a9584ab97e2c41832feb28bfb2aa88ab96122c5787d82bceb27e6f90a1622a4ad1670df12155da12c24eb3a2ce2ae59c4857f059cb193a6fb0ad08b19655443062c58524216716260c90ac62b595090ace7dac21be43c9f9670852c467c9f8b39f62b4bf15744d7953519)
(k 8 13 0x1632f25dc2cd8304e9d22c55b0d62c2167504688df15ebda261792c24ea3216937c2d44fcdf5947d9a2bba424fd5b2ce55d8515b544b489fac2ca82c28989b2d25a82d254595344a09793c4ad16715b2aebc856da727eca8b19672ee27eb0a824eb3a09d176ab8b130659c2bc306598d62745da1e1572cc166a0b0a282b495b44d6d049cb31272865d89d16e0ca9776955b2b459ac250caf3a40ee368970d650c14349c5b8fa22cb32c460c949712ca1375c4c186ad615dc578cab0a59a42ae85eca88b3aba1362bcdf64415b614bc82dd77286ae97f2bd0f1952f227ec199114a28222c7d89f86c97e2c411a5fcdf1f64e93606d2fc5895ec280d65f8af274d10df485190ad8b73066f8594b08ad5fcab82b4af59d191711a22d259cad5b42bc34c57b3e09d1a6a08df2b57b44d4d)))
(br 166
(k 9 16 0x1510c396d4bc15e26d873a5210a89b214e3dc2f65fd2f54462cc2aba2d2caace5fc3a469cdf53c5a52f6ac4642dc6fad2c1816ec1a1e4649d485610ae9132f24bd0f015d22caf2344e8b39571712ce5a54f294e9484f10caa269b815ec19360ad1665a47895e2e215e3c4711de52a1e0598c24688b13a3562ec34aa7b064d86d4d3af609b53c2bd5d6942bc26c57af61e95c4b4b4ac18b88bf8e0b16b4aca3e8286314af13660d4f0af35617161cb4b066f8578b33445dcbf8bbb0e26c58cd2b063eb521895a42dc5f8b35ec3165ecc1a9e18a18a468ef2a2458b39632ee2c6c18bfaa2d482ed7f2fcaf02ed692f659430e578bb60d4f0bb55c9b6541a226d650c49952f626d4f09b2f659ca19a761dab17f0d61a253c7b16926c26cb313ec1818753cc5083344af0629a25f9ee2ae09b18ac5ad25d94a908ab83649b06c9360d126d9115e5faa235660cca8579a213660cdf02bc4db0ed598353d21464d51611c60a5062d6d55c5c49bb065f84dc71aae89a324c5510a92c238c6aad2604ae85b4af17615e26c26cbb3a4608bf99505fd6d30459c28659ca753cdf25ed5837d9518ac185d85d8af3a46093ab081ac9d15e37c5a54f06f857aba624c52322c65a5830af1a2575516a429429e5ec53cb3a86578b397b37c574bb6ac2ce5790f2fe53c2bc4d9bec1b2a6a8e3484dd)
(k 9 16 0xb68368b53a45ecb696159c1762bc15e3eb5215e2f65ab2a7482d5bd17b04e95e5ab2a5b58326c0bb59c8d2e42ee0fa2cc1ec59b2a578264b516e5c9d21725882ee1f456d932c2d484e98707b65d953a40ee6997294a1e1762e411aca98916750caf0b2aae58419b60d615dc62cbd95703e8e355d650ca9bd585835a4970578c28bb26da904dabe27c17e4d8af235950990b08c3aaec296a5c86a58715f5945c5970afad2a1894878ae2b08fa598af89f17e14323450c7d2bcb298290812f1c66ca82b4981037d6114a8c931544161614a19710d28c56ac0af3156716760c60d5165430662ae20d09ab615891890c52a2b085790acaa6e6f82ed950379764d8af0d4b5660cc0853cb39776ac18ac495124ec1b2a5c561057ae20af2142bcc5655373a4183584af04e93649c07b6accb95e26da962415f1f4bb07d2cc5f815f1e5ab2c44e83e9764d8166d7a4e315832a259d611673126f8b897b2d2a195eca9aa90941574dd))))))))
(br 82
(br 208
(br 162
(br 160
(k 8 13 0x1a26dd6d0d91a244c0d116292ad297af629a352728cf1ba10a5c8a94352f24e322bbaca0d10d96cc57a4a09d1cabd93902e4814352f20e548a691d24a5a44286cccca4a6c8a68979867296e0d94e405c8ba9f9b233d254642d24bcb71ba15e1ba5a52f18337cc33f5670ef1fa16d4947ea7e65c33c6f85351914d1ab4956d6e47e89c90724a37c7e96230a6eace34e2da3f4cb8b74942dc8c8fd4e42dab3a0ebbab610f30c21ac186f8b71195ed6721ea68435674e45e4b6a0e054af61cb186548b95b50d4bd63)
(br 146
(k 8 12 0x16d26e5e48c89e99f3265fd6949ccb91956c6349b89e86fadab481e49d0b693a214d146567067cc997f49d6904da7e2fd190365915e42fe2bc6faf637637cfd5a42146c89d1c535a5a4c2b7619936579465670614c597f2f61b2bcace8caae8e817b7352f18d2da7b9211e2cd9910b91693445a45e50d078b365a4f7315675c42326782fc4d8b10851ee2c4595a42fe7889d0bd9e2b682ce4fc85644bdad28c9a21b91e21e2cdaf20d15ecb38979671a2788911c11cd5c4795a41e4b4921464c5011e2b5192864aace16925468a5e16e1a2629ee0c555c679ab2fe05da865b59118a2fe33d1959d213654d)
(br 202
(k 8 13 0x374b48364b4a2a434ad0e7a1a50c50c3743c50d4bd6307b9baab9321911b297833e5ed914bd571912d2b39fa2d2464628dd08c9ba4f48513d02a50f524dd2324c86e8b92d22ae374a18f23226c81023cace8c95a2f65dc5dc4659d2b4c6a720c33746941ba8c95e4fc6face18a3745c8d94bc9e9fab28464dd02a50f3748c9322d29c9f203957b55d79037cdd0dd365910789915ed790d59162f63c45695e3726acd2a7e8cace484548e51a2364c88dd5fcbd8bd82bd7b59c73d7f4656503759148435e1fa34e6eb22b38644d91a29fa32b183c8a197b3746c84bcb398a374a90ef286688e55a54d)
(k 9 15 0x23264459c578f70b2981465570d91320f15fc57a32a695a2c62c6375371e22ca1b2b8b220855fc136a68ad17b1c242a2ab4a5e15b43c5fcbb95b4dc1ba548d96450704857f30aab83324e8f73147eace17f525630b893f1eeab83651d15211a4e4549ba3f470acec895b0b692132264cb1aae19155cb295b2c6bfa1e2ce2f6cc81c258afeb18bd9673dc0c34f57f43c9f86457b0a6af6b397f475690b69632e2ab9832b62b658cb28c09213757f0c502e4f71cabd8538c55fd652c656d3704fcbf9b2b8b221b22acf73323957b306149316bdb3e0b1a861ca3f5c12c415c399babf83dcb1af62c633258afe17f5ed134dc5fd3f5a5cd37c12aa686742dab397b534bbad2464d10b695a1672f65b5ab1194fd4d3640b4936a696d44c4e5193946742d2ceada06acbfa6e5a4795ec2f6b49712da59d151571694fc33ee78b159d19534c507103ddcd30a6c8f12145c4c282a5191e2689690bf9675a4c553409f8f75c4d91433c59118a29a0d91e24da5eb48688c51b28c95a8e83852f27225e4e4f14357912f2722ee58c0c55e5431912d23752f08c969314fd59c3025e5a5232aba3a2ce464e10dd097ace55c6e9321b25684bcc51b27eae20a193912f3d2c097970c0c52bc6ca863f4604bca5ed593f59c22c9f8e50d2939234c8b1a25e6eafe2f23dc8a8b6a422ce4851955c50c356db93f3f5775940e52843caf206f98a909b22f20d3b0a635a53225e5674e40f2244c517f4549fad20af3720ad6441b2d5af2e7ace4fd19534fb))))
(br 134
(k 8 12 0x534665414bc36a69433c99534f11d20a9265891d2a693d2be59c979523526252f2a4dd17aa09fab18312548c6abea08c097953425e3a4b6a82062acec496d534f11fa9f8a78604e917b5e454a9a8a80a9235651d2a78374a906894f322234d11bac3ace5b41a7345a317f61d636242ce61cc33a54d4846447882a4cf0548b756cbdb0aa083159f0c398a0c398a374a0b3ec4831429c4bdcf375873f461c0e530c548c561c33d417957b59c1a51e262814e14e4ca5ec2829cfd624dd61c0dd3f5675040992a44d82ed2f3f4dd6456353539)
(br 155
(k 8 16 0x5a5410b48b49f6029c79664df176ab98a90aca062b4a0588c13c4c51fab4a32a68056aae2be6f9cab4a260ab9be6e8fd4853d1811813c4302634d91fab293d05ecad6f54f2fe3bc5b9892be59d8d0f75346349e8bdaca0f75ec77a9a3ca3e9676348c93d2f6cc827a59d5f634b93041eec68c6a820f72fe628c317b08b1742bcb38b3644d10f75c54d3c46bc1b2539be5fcaf8b2ab67ead201e138d7f305694f4c0860ccf9935a55b0664c113a9eaae9381de0ef6ecbf9933123e45c98a2f56953c3dc4e8c1030569314fd05ed991ee304df4f557485250fd01a23655f634bdad21ee3044eaae928385691990d59be312494d11c2b4abe9e85a4c50b1af657cdf0b49d241c60ae23f415a748fd1896656552459cb88bc97b1caab862ad21790a93dd57059cc50df5ec548549367bad2da83a4bfb4a4644656707d8a9624929951195c46442a460a323957955c9d53515)
(br 120
(k 8 15 0xa08c39791791692f25ea72344364b4815e388b153d391692ce1e532a26d692e2a79d29085e92116206d6f40f2a7b4a568c14644e4e50b196d05a4a92c5190c5aae1190f2caace90986504fd53406d314e91122be1431de314dda9ec59996343146195b3f457c4fd6d17b0cf1b229e57ca195ac699d0f72ce36468ada3f5695042fe8c96d3025c42fe53cb12ce0bf3042fc7b96725e628d20bb2ce4bcc51867482c47b8ef2326785d9ee3a48c97b1b4c698ab8823cbf31a12f17e4281fd2f1ee478b31a46d64417e26d3f0bf3dc5d3456903153f1eeb482da9f9871eeb497b232688daae2ab81e4c51572feb68464d1119312c398d0579ab5ecc68d5b0ebface0488af3a4c508b10a2bcd15a52153525141059ca1b0e645630d94854d09782d26c95a2d255c54982a7a9a505a515b12730e5fcb387b8d955c332b689b53d691570c15a54d4951d)
(br 113
(k 8 13 0x8c8a0aca9c9ba12a2826e83ed4d304fd0a494309d534c109f96953434461d3f2d2979b206ca5eb19691f6504fd4742e20bc9223f5656046347ea7e2ca5c44e8465656655727229e2f2b28a1b165ecef1d24654d12f2fe6ec61d433e429e29eab92f376c59792e42865b54f050d3d2da7caae18b50c62dbb2f2b2b32b49822b60ab83cafe61d3f2ccfd59461cb4a82534e914315729a2ae9f96e7b8af95704745fcfd594b694d21455c5994d635694bcd94942bc14d624b69fa29a53c57d7f13d2da29ac5aae1492349114d3f49d092af63f5993042bce112529a4643c8a791a29a1e4b1ad215729a539252dc254bd1826c825e3dc2a4af5342be2dcaf1ee92ad229a4951934515)
(br 92
(k 8 15 0x8ca7218d2d2a0ada1575b405a59918261cc5595574840b3a326289091969d654e4fd0316af96725eb4883ac61426041a237d8b5a557394908484b89867ea7a1811391fa2f69098206fb1ab3a7e1216349e8fd61c55c90a32b281ee4bcd9635410b2b02157604d90c68da18d4f57115f27ab28a087b98d594d95a41875a54327e1875a48caae7e831a608551beb48a7ae230e27a0b494ec39faab82beb4b1a4654f5952162c18d10a60ad2055d953f49ead2b883043caae1824849e8fd1b2c38364979216341366faaec593d2b64fcfd29eb48b68fd46565050cadb1a6c9395059949432250461ca0b4a6c8989fa0635255a54f061cd9182b293d0df0b724e364634979fa92ad2abb1605ec5ba4a60ad227402ce3caae4298d5a525163504d90595872d21712d292aceab9facc83052f0608fd062b4a3caca0608fd2356527ac3839ac59823f56955c4f5434851d)
(k 9 15 0x45431a121314608d95b5694945b44c4fd384143305255c418d5a54f0c391958c4bd695251d058cb39ca9e850cd947492a821492da7e93d13d4745b4292749213f461d1d15f2869e88a8909fa4744853d6947910f13d57c2ee8787493d5ec3f49eabe14e2ec4bd9761d490495874854f2340fd64cdda92494a18634c4a4a4bca19930c54754f5a453ca1a320979fa6c87e90727272a82b28a494f1671652cec391953424aafa4e06657b30e50d5f4f41194948eaca3754f04bd1d27a3a4314fd5954911917b3dc59c8c83f5652ce50d876d54d4840d29ca3f55f50457d4916708a8fd59db507eb4a6056d5353f097a4a4f43f4a18dd1764fcd9182929192424543943446f87e9ca305e10bb2864946fb0e1be5fc37c68a5e50d994f55f090aca06095ade860a3a11a26c778dd9670c1484c56352553c4749e87289b1ba9788a9d250c484364578e11ca3058d0c50c387f4bcc326c6e9faa485ec7eb0e1c1312a79872ce7b88e877a4a9f859c428dd2bc4843641e457af692b0e1155ec1be2a54f1b24d82a521374f71251522147ea7edaa9ab48385871ba1916247cada312af83f43f53f57d4109f92122aafa92232232b388c86248ca2a3f4c6ace34a6056d4fc286c39192da1fa0fd6442bcbfa32bdace9083dcd90fb4641f6395155e40c517e485192ed7f11919559cfd55d4d2758b)))))))
(br 226
(br 180
(br 155
(k 9 14 0x17eb28fd2ae1823565e5670689825fa9a1aa374a081bea68d55ecbf837c688c316abd9baa282dd570c1534a0855cd918257c534e537d3d44c32a03c8b95fcc486f8c262aca7e837d5f0d15fc2feb286086a9bec4aae9ea4209797a6546187c9be464354e52b59d0df3f5510674df1d2bf8fd5242ca5c4ad0df32a7ea8a070afe5ecf90af0d51b26f83ec618df57cabb6a59d8917f25e15f2f6cc95137d714f43447e9190df0d91a22ec9b0af1be5b97b6ac1a21a26fafe176171314689bebdaa22ce18a5d8689be7b8344e115a72a9a8a8628d92823e4484a286153d3645a9aa5341215955705daca6257f18959cad837cc4ab6232a6b0616e29a624af9b215f2cc4645b9766a8a794d31457c7e8b715b29a629bed59161762b66c88a8fd1e22d4594d922c0d949cbda7a06f98ab29fa3cb321fa3566dccfb128a8fd4f457c3a4b51faad83bcbd0908b557c77b1a079314fd53c2f6b39772e2345450f1534af18d0bbb327e8ab95b6f4c08c1b7219f27a2aec6abe27a9389eb32b88306ad97749c8c97b3e45dc1b5c11832ca5c4d5af64654d3040df594cab162caab8788b50c51b22d55b6241710f2628d91931bedc85d936a68a68a6b56a7af619f56d273dd25)
(br 162
(k 8 17 0x2ce0a0b5e5b8df0db8dbb16665654bd7b0b3a9a07cb5ebc8fb4bd8301eec59be654bca2a3c41b26f8c3474345254bd7b2b606fa9a1794746896d4bd834fc53460cdf13f3ec92afe4d8181494c9ab6d785e54d27250c15e6a8a199e1fa1d2578bd99f3dcdf4956714d0b6ab692a7edc86a8204e51526f8e911906faf68eace0d15fc474a09955ec6cd834bc2fe578e91ee938bf8df4fcdd09fa9a4943942d4d5272494bf0d915e2d45f8c31ba748bf832a57b060d12bc5e492afed5892a7e5b97b286b38938928a6a7e5b9433dd77)
(br 120
(k 7 9 0x354a08fd0690e94842b460a32394a08c34bc6298323215e30d213f54d1ab18d53c2421eeabb1aca8306629fa30e55c7eb76628fd4854f635713163a4ef1363f45b47e98d0bcb1a97abea08908579a23146ca86c696d22c3d8c106098a748d91b54d49455c4bd5128228253d4d0b392f57c1eec6aae53525057cc4b1aa783dcccb1aab857cb3912a082febc916505513551d)
(br 113
(k 9 15 0x30e5053d29a0fd535191491fa29e9794d4743646a8d10ab94f61c7905fcd14f47e94929a578688d53dd1502bcd5634bc8790a194f354479ee3a44f47494d12f15f6ac7912f29a55d3f14d3dcd905b9b21e4534af1ee8a80795958727e599fa2e25e40f727ad7acaab94f05baf625e77919534c14942ce7e8534579ba25e9ea2631229e9794d4741ee2dc57a9a57ca7857c2dcd117e27a6ab0e3dd5714d053c5561c5794d2a24282eca715f2bc7bb1a97a2a15b2aedd97929a0f755c67c2fd576eda3023d2756ca783bcbd9823654d1bc50c9798315b6ecbc860cef5358d495c30bf02fc7bb3a1f22fd8d1d25a857cab8aa9e98d29ac393f1573dcd904fd65282599fa9282bcdd16a898a78ab94f29ac38385670e157ca4870870abea795e0bfa5e55cd129ea887097b29a29ea89ee8ab6a27a1f21433125ed3d3640f955c4a93d3658d056d9d234b5165171304fd4943a4928a78bfaa2978af85a9aa7ea2a16a30e59cfd07dabe1de3f45aa9e9792547599)
(br 106
(k 9 16 0x55d134e4a894119d594e5242187504b39830c517131253c544a7b2ac298d484fd0df0d1abea0872a2603cae2624df4853d12106f8d15459d057d954e4c4b1a0c39ab57ca4ae255c1a237d5f0df55d894f5150ab9a21892d45c4c4a2a36490b1a31a0d1242176b8abe8aa7a92859ce51fa0cf17e9c89caca2ae9ea260a798a0a12d4a7967614fd06358937d3d4842a256853d39292c68315212ce7e80af1ca6fabec492f2ae9ea2a1673f453c5ec674d4b0eafa5e27a5e5574742ae5c4a7b761893dcb893d37c9082bcb89213045799e19ed58908c12ed5f1670c48bf4fcb716727aaf92756c2be5c46d1672e25a92153d8d07bada22a9e91d14f0c49ee6f979242d185e42bc60a42af84fd892be49d5b12f12a4854f634590c196a2bebc817b594b89891b4f73066f92126d2570c0c5172a79fa072abe9791323aa086f8d10304d11ac1be3ecc10e1346504e533c5dabe1653dc22c7b9be3ed574f455c37d5f18d27ab286f94f5c45942e297967634b691d2d43dc634b2897a7e6ac0d5936c3a5ebc8df57c040b1ab2b826542ca9e8f76155736430eb88af2ae53d150d584d92ea78454c6abe55d3d48525053c5ab1a8e93d0ce98d59460bc22267284bd1d4fd4962c1432b65a825e59d433125a8c10a18ef36450c5796a3eb1a141312c695a9285258d02fe6f8d16755132a6349295a8a84bd151950daaca5a8df484a09fa0c5aae57ca19a21fa5eca19be494454908b91124947d88795715762cb38af16716756cd5abe6fb122a256cb381362fdc730e59cdf1f6afae230e56c4bca18598bb3f55f2cea0a7a1212ce15133c9e85a95160d7f2ae2ae92b721573dcbb86c8df16a25e55cbb57cc19020ab9be9e9256241b22d4b3b123f54147599)
(k 9 15 0x121314304d132a3941b2394b70e53bd8318707baf661dbd262b283953d143594a7b120c3a624f5650728d14548ca9a7087e86352f3945a92550424a2ed8727e3dd7105fc5a94314124a5db0e3125c4c11254fd5f033eb88e15fcbda5e31a6346f97f3647b96e5ed670634c14947e8e12329fa9a1211ee2d43e58d4946e83056547424a5358704da9a7ba2aa7bda27a3941c29e8a18a093d2ed8713d1be72892a7eaf818a7e9152bc3068ea7ea486348ea2a25e3a4a19930c52bec3acaa790213d0fd5055f29e29e1ba2f4692823854d0504673644945a8fd1c25787e8a6a2a15a314a78b54945f97629a53c4594ec3853c7ea4a9f8568c68a090a97862444a7a60c8a9be2824f48c9fa728c487098d0708bd152bda2aa69eeda80b518a3054f635250ce9d231a33aa8a5e4951515f25e25e50ce52fe4953d057cd94f49282be6ca7a59d411c22ee61c286314bb57d653f460c14e2c8a915f3645ab121673146c9fa029c596247c98209b57cd94bc92a3acc89894103dccdb1aab8978fd0c50c148557594a0a3a037ca753cfd2da02e25392e2ecfd314688b29b2c384758d2ca0fd6354f30411d2eec699514316ab2aae23a6354f3dd250928d58bb1bec386f8c6a4a60850c7f17672abe0e51eed18b28e161c3e4b2a4aaba7a0a0989364628c1055485250a08c143c2ca6c98d4953d0df0c549425e53c62a4a18a53d21594709fa13d17f17e59d8916a1b22d52f1faaf92507e98a1ad2cec48c9989594df53c594448b50dd8b73046c8fd16ac683046cb1a2d52555d1d664b9))))))
(br 178
(br 162
(k 8 13 0x2724f4908f91322a44e4c09ba29a15244d991712a2599212142cc90932534d9644534838a4a5e9b86a83f9ca2ce4e46a91627250caf46434aa89fa384a18a9352186748a196d1835449f9b2c883e4c88e95fd0f0e10ce8e93dc72af654487827e5998b2866c8e9645cd37c0d92b5a50d91c23547916a0d50e9605cf1430e91b2c09ee64c49cd286c8d11322a5814fc4741c2ab8c58a94bd0d66591059d57286568688d953415268879475195e41716f49f8d29916344bc749babf864583057b56bc93f0f9272c686adaf1be4fdb91bab3859c90af25c41f2c098d2f2cc88c9ca4fc16e5b58b18166ccb9eeab8485570b75343dd4317f27e7e86c8b524274aee7d8664cb89794d20e675ab5e42e47c8d91cf25ed599962c07962cce8d953437c37d4d59c3742a4cca1a979275ec65d5b0548d93a415e9c8fd17b1fa6650d20eb38f75dd41)
(br 155
(k 7 11 0x17917960444c609835246646347ea9216a0af3f43c98a1866fb02908a086047e99956d2549c2f2604c8a2a464608172c09714bc372c086c8fd665993023f4c6982b38f749436460a7a0d9454608cca7a43418a37d89302664fd48557086b2e60c23c6298d21abf8749072ae1ca5b86290d3ac464d168c11a2cc5ece9454df0c097f454748c51571fa3a50d53c6144357b50551)
(br 134
(k 7 12 0x3cb4a6045baae988c0a9a664a0804cb0e6ab329e9413f41c23547491a19e3547945414d30da31d21d257d4f089aae53443ce91fac38a18fd5055104286a8fd644991d206a8da4c85e4dc899314689523a46507e972312548e923434a3727e98a07eb322e54f24a5e4d51e521)
(k 9 14 0x5e58753450d270928d125e37c57c6354914e608f75ec4bc2f4a6a9e3f58106c8a7534a785ed4d3dd874844e42724e549234c8b1a4bc7497b5446c95a8a8c69152423652527a0e52ee618978e927a494d90e915f30e59d21314fd025eafaf64fd490c4a424954f2860b3644a79435451d66460423a3953107bb0292aae2da3f4c68b68fd31a92a7205b47e94ec388e9eeab83158724a3f54f4844646f8fd18729e344644c69a516d322dc8f937d1d5441ca0f725ec0a4a3726253d55c0fd0df1fa8eb0ea783f4a724a27a3f4c1179302644f755d2162c1216352527a097aae929392a20fe0f26948c98a909fa15748453ca1aa28eb325c87e86e8b39fa9c84648d2822427eaa2141694364c494963455cbd94945468941674a18e934aa8859cdf2f292ada3f41642d4d12926ea7216714f314fd0bdb1255cc8a7a5e52170c5e42f68a98d5243f4694bca7ea08749492f2908504fd18737da5282b687e98d525496149098d27db910f2be2f6abb525e53911907495a8a9210df282484fd545a70634d5abe29ec3a422929386252155d8b0b532250422a4958d23412ac68e513f10f545152b45ecab8c3a429e88c8aba7a13943d2f06f8bb2646d4a4859967172c296a909facc9aa0f7534199365251fa9383654d3123f4a495f06ca9a1827ea3a1f21996042cd8d2d46042cd8d3326c8fd4953f03651d694a083a48cb0e5054d54415e3656722617b1fa1fa5a99967457c1dd5b2f23ea2a0d93dc748fd2861d26355f4953913916a19e34412a9f8793643446c9392046aa2a14d59c89a32302634cc82e4c118133261cd94bc9e8c888d3dd2555ce3))))
(br 175
(k 9 15 0x2fd890ccb1a24267d895ec3a49fae28a831289af62f20d1182bdb1a06faf62d59913ac585e43458d5ecd54841be1b2bca5e9fa3a02eda331a6aa420bf55c7e855c346c3afeb885ed4f2f2c4b0a86818a2f5211d27e8bc9910e9654645890aba264bccaae2cea2a3221bec085fcaba420d941d130e31aa3152f5e4304d118741c6fb221be3f52105ca0e898788789860d5172bc9be19ea7a5ec68635910d51e23443c46fb12978839571be89b3a8eaa24942f28a8f124a0ab97e4844fd2f5e4c085f865c67b969092f5b50d10d1fa25eb6861d6d05a8af4348a830e5aada9297e485893542da978e9385391711490615870d51b2c69fab8a4e24a1ab332286cbae2c3837cd51150df5fc92ae2bda420e5242c4aae30a1aa474df06459921a8e99530c1aad79a224237ccc8d10e11be344284908df1a26ab1218637c68a3abf870d870868e96d5cd06f8d16240d5435875fdb95c5514f463431a5e52f4348e8c59a72da9287485b567354fd065cd59874f4d521a089a0e8eaf212f1d29e8fd23abdaa224a93872825e5ed951d2bc80d519ec6a7e97816e9fb0eb3ada8685f8e91b25ec2ce365875b5254e541)
(br 179
(k 9 14 0x97989634c51bac3a4250409fb0e6456d6247c861d6d24aa0a722da05b9aa7ea8231210d6247cada1a54347e8c3adaa0a72ad86c8bca3217173c1a230c5bb5218674a1a1836440a93f47498ab89e218d36ac59831326e57b48437417b465793228a831adc98a3f4f109086e56d3227eb0e5e430a645410a79875b5b95ed0d4e4634504d286ca324e87e93931a0fd644d2919454e30c8a725e50d1412e2644bc9e29fa9a22a434cc83f48a98d16a86b0e3221e238c14e628bf435875b421a0fd3c4644c38d54356d62539090b0e9e81828cb0a694c598d18b6446a4c682f6dfa2a63492b22cd86c8bdaf22f24cb2a131634bcb7234a4dcda8c888ab0e69478b86b8a9aab874d9f34a2dc635cf286bb84e58d5ec1cf3d27d9951c2d287b9951194957b60d9108c9a23ec4948c9f20e7a32928465251fabba3ac08a085795747423aa0af615a09c9a286a821a23954d14116a2ee0f2408ad35427ec89b28e96e1f22ee8ea86068b22a6832267a9a869c21253e46a86a8e12b42a42bc4a8ad3454d0bb8853542a45697713a688569b28ea32bc8464f91aa17f6a4dc86e59b5e40fb6fc92b062f6bcb22a6869d8b32e1ab534cbaf6107695775056d0868dd2643a45f95e0df3846bcccb2e1252f2e78dd6cc6358b12f1a50dea5e535bf14d5e492b9e24a9fb06c8870a6e097b5667ccca1a0d596ecb8fd495415c545)
(br 182
(k 9 14 0x18736e65cd513f69c1872bcd51ee86a72282a285fc928fd4fc1fa6a8e305a9893542fc9785495ea0a1a0c39ca3f4d504d9eea09e29ca9e061cd9644c0b163c43648cae20a0b565e5770fd53c5dc9785788f0c53f54f4345ece34e40fd435830bf9871a27897e3dd3f08c9795fc322465834fc2325e4bf125485775154d0c8af21456448c9a237c34e28aa0a5ebd8cb92756c50c7e83f58347486a9e1830a290d4843e513694dca1e4657f13d10e87919394628fd0979b24847ea3a0cb8bb50437c6895b4f50f0d92f65fc7ea3a464d50bc8c11f25ec4bcd91fa8e9c61434747e9e20bf1eea68bf9aa21e9c8fd4358754431233cf7030454a628e8b891d4bc9e865d7129a3e460a422624948e83e581352272c6a5e312908c4a7acd9f621a514c587c989189302515970d55459b0d52621aac4a7a0a8b2ae493d072a1a4f4a2b72898608514f929acda42878a88e53165145c4c4a428c8a885fa724c41e298a3a1b94e47c9714943c4719510d521a9ca261aa38c9894d1791954e4a6a1a4942a26a59b3128ea5e2a20b898a3750d65d211b93521fa394d51513127198b4f58701e50d1fa3c53927a1972f2355390dba5e7e87ea7ac485e4cba8ab8830492a7a7c87e90d19554438d3d06ca4a19e3850d5e54d64557)
(k 9 14 0x17f322070a8a4341c627470a32dab221913649cb1aa68c882e4655911913550d6242262e51d1ca4549b9910bd0bd6459554402d49d6345684dd8d0d92b4b71213bcd5655450c11a213a5e8688c11f6322708f10bdb223c5954bc1e2a88791821a238460b224651306c8f23c4396a897b61c326a897b644f7535790c89871394349ba9a19716e8694d5041a23dc505a5644a485f83a4f9322ca9251eec0a8a29a2eea28a289c9454944dca28635893542aea89451c6a6a2a1513541aa55d5169ca2a3a5f832aa8aae3129c8d5504c894518955d0d23a2825152509baa2a69ee21a10d29aa7a7221a4648e94d55c55d4544c4546c94d10d24e534bb97f514e95e55b0644fd4f44953f060c609814dc868c891962d4d01fa71a9a8a87ea4a9f80579fa62a1ac38a19190bda322326e93a1d286861c8c98a78a9a90a9e5144540a761cc51212ec5aa1a24243c1bd64cbfaf21ba17b73d212263dd974dc061b9e7e8dd1eecb833c70a1abc82757b05c8a92749f97e44c3c46c9eec6b22a288a8fd28a1c6548f112136448478a320bdb267b98708a8f128abd86c9c2c89195e54d55c1832f69b987464242c29fa5146e4bd86e4d51c6c386aa6e1872f66aa829e833adc8ceb866d4d528a27a6644f5b561c6746745e4ad6942b4a693d6e5370d50c99834dd4d1fa8ca2a0c368ca78e90d2a421aa4855717953474a6e2b64dc50d4f5040d55fd152ae614c9818a3cb6a3dc6a5791d230d4d61d0d54571))))))
(br 217
(br 178
(br 162
(k 9 15 0x33d190b39912b543099169322568c8858d7f5a59d4bc33ac893741c0cf22c57a325a5390cf058916634e502cad2464af1392d25a9aa1a2354628214b318a5c8b48bf3e450c1bac89322e2644ad1aa6c8e916733a3026e98d544d49635fc7e9fa5c8a96647493f60ca19572fe6cb224e41d264d573061d24e57f43c60cc897f26e4fd696fcdf0d51d22728c9690354b74541ca2bd673228cb3a064d572ce6ab22b68365912ce55c2d2628d16751d068b224bc74a1abc88c862b3a4344642b44c9190813f4dd1722ae4fcbf93d31a374d910d1ba28655cad0978f2ce8cb9572fe635390b125e7e98a5381493559d234354ce8e94f46e96a0f9232ce81cf64571364a49192b41526e9192642e44c979292464d50ad31a9c9a231a16a9e8dd0e918a2e4ad1fa15a4f4548fd1bac8844c588e91f24e57f43c1622f662cdd4bc9fad26fb2a13f1211aa4e58d12f1d26eafe27e1215fd3758c2bc5f93f0df35e4fdb907e8e96049c9bab39f61aa0fd6450d33a06ea1a9786bda749d7b0644bc96d4bc7ea1a0749aac8a1eb1827e86a5e37c9c90759d41)
(br 134
(k 7 10 0x286a097931215a2dd31013f2cc993554127a7e8678bc9991d262525454cc9891520b72a4d11761761792ed933543324c8d524a67aae029cfd24a628e91893558753d2105caae624bf8dd3a47e87289086e9d2bfaae4c81527b91305496e90aae50cd10f707baae6a862da51a5312375873a4a186e5213f54f0fd50551)
(br 155
(k 8 12 0x2bd2f1be3a5510af868d8b2feabad29ea261fa0e544d5746441c748fd0c5a9e1826f84645a4b32b4d1545150a4afe624304bd5fcc1963312654ab8106b495ea782d245a9e6a82ae624c18815a4c537cfd01a2dfad21a2a4afe6240c11aa688df5a5574f52100c5344af1bebfb560e319d068a7abfb562fe634ce82dd3d25e71982b498157c2d415a688bd18a3e5810c594eb481d259cfd3142f69e829d693f4c69b227a634d166406d13e3597e03f1ccb713d0fd27acc87e98d2e4a73043046c80b10fc6f94e6bd69314f755d25)
(br 113
(k 7 13 0x2ce7e825e354b55a45a49c84caa26ea260a7674c48e91825a846b0e316b4aae2ce2d2ab97f4e41d260cbfa7ea48c38b48b33442fe5696d53d514543029e89f8c4ad20af53c11e6c99904c9b2d2b0e14f625695452f060a5e7ea3a0a0a72c682349cb0e4655701a2579875a49cabe4fc2d44bcd913933219127c979b22fc7927eab9660d91820d1b0261cb8b6ae685a8d9182c5aaedd8a185a42f58b6f41b2305155b5575e525)
(br 106
(br 211
(k 8 12 0x29225ca883bc479562cc4360c0e55454f1662a2484bf1ac2ae5f9ee2424e4bc94961c90a5e17f292645874fc49430e4396a5f90f2ec242544bf1571512dd9706bc9b55cf70b524a2c6a08c885a97e43da31796bc3ba5e1322d4bf21e5fd870644e94fca892153cbb72c5444e4f70df1222d49097e25c454c990f10713f52437c90aa2c189f9412a24849e9ee5b84956d1fa4f423c5f86b2d460cdf2cc48460d873228a9252ce9f85449c979454485254bc4558d1ba4f5872da484264832fc27a4848343cbb2040f62cc37c7315129221b0617f29e60d8712e49cab8d6166694bc8a8939127525831d22ae9e85a88b484bb092915242ab93f3dc9f)
(k 9 14 0x9e9fab48b686452f3f5510bfa42282bd890aae19d50453d2114318755d3d5a450cc395715779c454df17f2ae90aa2e08d2957166689cad598737c5d8b54f56922a29e37c689415448904bcc1a1e44d410b49493f5216341de1ee644d916a19b2d48d0f725e644ad0abb7a2ae5aa7ab485e48c8c398d644644d155d150b4b1a90a4a22a13246474aa225e55ca18a78c6a5e60c2ae5aa7a92ad229e2a24e5573120bb504a49514bc634a896950c8715716d4e4495695e44e44e50f22a11615729eb48c3a7260c9b29e57cc89835a49c9896352537c29e57c9793f524a08374c6b525e5396944949c9890c496955d3d1571be0df62cb39720af53c6f98a7ea42e189c8899574642d261460d414bcb38c49491513125259315706b03e906314bb53c6fad2909fa0a0b0a2be59cd14e4dd0d91571870b737c68a1eb48322ed9ab5fc5a5574853d0c2a7a2e22be55d3d2d455cb39ad4e42d45a557485256d421ea088996735a2ceb6a321393126758d06894f5245a44bd0f544ad17b29e59d6d45406ed8b635691874854f062cb505aad24e58d2345689c8d9232b6aae92855c8995f2d40c5a86b49272cc6f96336455c31255d0f5a4e504c8b4a4aab95f4853d097b0e162a095729e0b318a6f8fb047b0e53c4360c55d8d4bc5796626c62b0e3eca7843d9727e59ca7b062b85782d587282598d62ce15732690a9e13d18b4bcb3966a089e9212d4bb3f599))
(k 9 12 0x838a1850d3d37c839ca3143a42f6a8a0e16734457cb399e9ca2a15e27e5a4634c553d2514f13d50c54507064d6953d2547424259cc5050d0f2be9e93f1253a4d93f42869383f54929e908a189297f286af8182628c6a42929430dd3a54f5a422a1835fd1d1ba6f857d1531a5046e91d41ca182fec39d237cfd5458b0a0a72464ad6b4c68428b498aa79436340c555d87232b6a4a2ae624838e92860b48b561d574953d053d252326c814f5a4e949430ea7837d2555d21314fd0ad286286608d28b515728642bb2624484fd0b4a9e17961c5e56955d25474464989390aba429e818729edc98a90829e908b1315193f453c55c9c97961c27e6ca822723026352157d250c69893647e83f54f18755d210bf94e13218a90a9e2c62ccd103647e936c38d28fd644df5451d69c24a2fe0c14954357c1876ec6fa4a1bb4951d53d690d5afe69c31a928fd18d1fa4758753d2118d1ca1820a73046f9fa908345a31be2d2604ccb0e9e82ed6916a0df169364a7176c386c826cd916ab49ee29e5389f19e2ecc690660a4aab85996d1be0bf86f94f6e44c98a909fa24234425e908fd53c132634608851ccdf4755162cb9))))))
(br 184
(k 9 14 0xa8a4206254f48551292c283547e9e261c61d212ae3f58d0909933a43a4fd6155103149948406254f485872c6629fa98a1a2f65a413758cb4b3a74814e60d634dd071fa0d555c7e8868d55fc5a49b95a274df0ab97f4dcafaf2ce82b45e96d69455c7ead2caaa217970c5a9871323055738c18aaba1a98a2a2ce18d34a4358755c332c48fd0539722ad430c6b32aba9e058d152d26a97ea485c8a7ad241c7e94350441c3166f8c3a0ec195714f06946fb0ea78daaf2ab9ee3265b42865fc50db535486b4a9084355720e89aa28e8322ce8484c10c6b6ad5a8619126ec6aae3560dd86aa86dab0e0f731477837c609ee15e2ec60a42a1b16c6a9eb4a4a1072ce197187655990d91aa3759743c5a467a4e0909692bd8759db550c9bac622a1aa7e86acc3a4206fb0eda9375a57f1151cf30e172c6a4236a26e6ac6fb3ab4a4a0ecb326c8fd006f9aadab0e5a8c68df305255a461c0b531a6ab6a36a92ad290a86af8af837d5f26e8386f94130ec48344909691be6a8c38c39ab06ab6a4556937d8b21a2f69bafe2d237c31ac3a8230e5fd9519703548937d7f0d51b229c41c991bec3b6aa1aa29e821a9b82c4d79c21d25aa7eb186acb481aa3a4fb6ac9f9ba37a4fc9b9ab0e11fac8b9eb384fcdf121306e784848998337c749baa8afe090aa2bf82fed5b3639e2fe73dab644b4acea182d2bfb564fc67cd593f6e436a5b4cfb22e7a4a27e1aa3a489a1e5e40d52c58d04598a34474a1a32e6ea6e1aa32eca8df1b515a3f474a4a22a24ac68708e943473d6d5e59155d45)
(br 160
(k 9 13 0x3f419360d0d04bd0d64de3058b2678a720d51faa783ce9ea1e25ebd93f0bf53da713920e28a2e49e8e54bd8354401be9eb12879375457b18528a23ac99bb3124e492b060fd1be5b450c778fd6352506359330e62d250c2b3262d1d6254f5a45a42f65a56d1854953909299721a5b9191fa05ba7e6e8d525e364cfb0ad58708bf1cf4bc5b47b9bebcb4e21a37cce91d0e53563569fada2f66ac27e5ba4a0d52dc54a5ec289291d5a58351567060d3f69c29c6aa1e0b6a1e59d832f65e545060d990a8972355a743d3d0a193f0b6af2979a202bd8d4bd6d3740af4e56d06356d4bc87b260fd4e53f3550d02d26a92ac186d4d505db0e2f2b3b4e8394318d17e0d959cf76251d58c5b459da706456d58c5e551151675071690c69695b42d25c8a89693553d43c4fd0d4bc21ab6862d3d5a54302bcb15e413f4352f2ceb6a7206ca7e5e58d1912f29c8ce99531a27a32aa1b0e4fc62cec862cd12f637d9d6ad694955f)
(br 142
(k 9 13 0x2865fcc9b0e978988f4a5e4843553d55d6d0df06aaf237d7f17f5241875b5990df30e1ee4f52562d575a44c430e9ead21852f6644674a1af2dca8ab383029288c9b95e54518720e075b3abc831ad7b4e64d875444bc7ea8ab1834e64d87524354345071fa3260d141c7eb4ec39195456d037d8b28abf86a87d9795147887d9790fa59c810e328a7ca5e37292ad2c18ce8c5b1a5e43047e85fd21322b4979132979aa2aea78c51ba97859872d216e4d51213f5b506a9322264bcd11bece8b48629aa3c52f226bc8c590d12f21abc8bca9e4c82e4628fe1722accf37da55441aa838c58355a73f461d434848989f89f9c60a7b1a90951179264d54bd491850e30c396a37cd50d55fc3555706f9822d5255a44bcbfa922fe16619ec59be2fe68aa29eabe18b37c0df55d8732206fb56a7ad2988b6837cd55a53d0187634d52fc90ac6a481eed297236a1d6d285e5cb12f3225fda561d6304bda553c6a89e82e46ab4a6758b37d6954589)
(br 196
(k 8 14 0x6453919d21a33aa8a2a050c6ab0e4dcc2aa28685e4c885699d17a35a3f4ce9aacaaa226e31a4fc2fc5a8af4dcd55251558c4549286fcd11be20ec3a7ab38909190675b538cc69373160d52b42f58b0d12fe3543f4df6755145416626e6a86aa86688bf8daa6e6f81212dcc3b465a8908c5a6e6889b9990f7354df55d3d0c3b7a018716af29aa6f9ee485b51934dd8d4956910d1151ca304374678c12d461c8b1be32a2264bc355950f161cb51631666aa2a3c46542ccd51e2869a21aa6f878991232bca7208793a30e394b32425a8879912d2484d10d537d3d55c2cecc8cc90d0c8b4e435e3086b0e5a4c50e50c887e8e561cb490e5e4d53c53953c10f61d635256d)
(k 9 15 0xc999d18766d5105ed2f33a50d5129eb480fb1bc9fb06a2ace0df1f6b48c39791bea894958c1812d26f9794540bc97f5b4d502bd8d166978e938d154e4a481366352f1ab30e38c345375fca1ad230a5a437d9d5453d57c2b4609390bf1a29e84f4c68e32dabf815ac38df5a43146096d545570a79572be71a728a8316b493d55c071b3ec696d5a430eb4a7aafa4a1852f65b4bcace1d21be92b06a2860ca7aa2494a2850d872fe514c194f5a412560d4559c0e94dd490c69f6a2ac605ed512d26352f1695fca1a7a16927a978634e34e51524aafb5a7c82725595a0e92725a4c50bb1322d2544e9375450568e91bea883a4ceaa2525632ce5b53d0b4818a9baa25689e932978264bf37c4f45a42355128a629d22da1a2719454e515139062d8d3321b2bcaae17a6ac1b262b1aa7ad203148d604bcace464b4a8a928ce84e8ad5148686751521ac8890915061c991a29e87ea2a04c9fa37d851191be6e5155ed5118d04d84d95a1994bd8d0b51ca86a2a9c856aa2bcabe21a232635373222b48caf2a293d0bf9195146745fd8d455490979915146788c88ca2a688fd0d3a7a1912fe9ca2a6f843c8ca8a4f42b49e8fd454995456308c979515670bc91945430644d1552458c1b26faa29e9250c3a9e14f454c2b220d953c61cc8aae7b85a8689be3445a94f191382af90232258a2a31a11e65d5715f53d0d4bc37c578c38b5326aba269cada0c1a727e850d672f65444bc9cb065e54505e54f2929c9930a4a72c686894967430ea7897aa25256d08931a664909fa8a8314c5967286a79570484af50c4bc1b2a19eeab83645d98a2b44844891aa7b1a674454344979836356d4956935595))))))
(br 235
(br 178
(br 155
(k 9 14 0x1191823726caf20df45493a925057b1150d54847e81cd695831c665d7f69c97ac607e9210689aa8ca92bf82bc30d8b2eedd97f49429ec597b2c69784d85baee1cabf89788a9be5fc674caa4abda9ab486f9a71770df69d071cf2d26343826357b17b1c6e795e31a72865c5b8bf1763386448c8fd654bc95e37d635fc344e798d0bb3826357b0bb0bcaf65a4c695ebf8315790578e5152e7a822f66897e1d22a46c9be15e77a9a0cb9a75e443541282e09790e5524d59992d2caaf634e32a6357f58c73c5057b59d2f5141de9099d0d3af68388a80a762cdf7342346e969654a0af658d2f12f0e90bf464dcb4e0599aa2dc6f8d950468b5ea681fa6295e28a4548698618d242654c895e6886a8e953c36ec18e937d7f5446648699124230a5e4c68df68c73d6705f8ef634322a89216159b0344df26c53c778778bf29e24e3bc5bb2ab48a699114d1de60af25d81be7b862a42a78bf0d14bc0c132ab49514bcb729d8b086a4233a21a6749292129ad381f2d38ef51492921655790ce94e18d7348c9b968c6e4ccb2aa881bea8b3ab8af605fb9ed1834a9096e5eca706f16e5d8e35fd57)
(br 134
(k 7 11 0x1430c8b0eab8fd5443f43f4928f2908a89431fa286a095214550445462ae2a28f2145504910a79aa50c7eaa228a504a897225e2a2504979321455054d1fa54b5210a27a7e91507b91355c7eaa225e49461c628c33f5210a2a5e49464c9f8979867ea82cc8d281e4c53221c2a682bc549c269462a5ea285b8c88d5384bda2a0a955c18a355a53229792548579015e2b8c89769082a23b97624257a2a6a81b52147eb0e53d5105d952a29ba30ce9)
(br 162
(k 9 13 0x664a18a96ec3654d2425a427a4bcaf139286438c998332eb18c6a4287855c549ca3062c6bf916167534c98bf8ccaee9c95e8c829c61afe2e2c185457f2ce50d912f62f65fc9fad2c597f3063e474874b4a5b8bfaa22fea1b225ec33abd97f3064fd69734df19934a6ac7193f0cc8e5465db02bcbf8c559d196f4384778bf97727eb48458af4654d12f12f2fe4fcb724e3bcd9644356b39572868ca3abc82dcbd8fd4549393f1972a20e9544cb85c4d93f51524e29a3a52164432ec1865d63316b88589211d2bb8b88a48f91d2a889099366cc885c4a4b523a47c9396957f43c14d242579aa3f434a58c589215fc2c490aee8789c8fd49c09733d431ab1ab2f657a9a3f5674659500f26a8a9694b71fa05ab32c995725e5fc50c97b323c87e952b88bb850c79315671ee4bda5322bca3a0d912f2fe4e4748b8a9a62b4a29a3a5914842aeb39832fe0bf55ca18c8a9a3f577464fb06b53925e5694d13918b2ce5e44e58d08c8af1e46fb3a568bb9671674654d35459c8c9273742c4b38e91911d259c9797625e37cc33f541)
(br 113
(k 8 14 0xa88d90912d2364dd1673f41a529a5bad21ba9c897957545130ab93d31a6c8598b89827e89387b97f50cbd9833bc939432f65fc97a8653c3bc749195358b19d1574f4c6b326084bcbfb7627e5994d14324e46477b166c85b98b15625c5983bc9797f3162bdbb304fd5a430e55d272f6464a18fd15e9ca4a14d5a458c9f8a6ad26c80b7364ccb0e5a52f286a88524b48b19693652f3f51d14d1d23f43455114f2fe2aea881dd2f3f5870bf8bf55d190bcace19eabaf625e53cbfb2e17e03048f55d8b15ebf8c898b1912d2a6862d572fea8a5e24a2622344c47761d3f2dd15)
(br 106
(br 211
(k 7 10 0x634909511191bebd8645632f6bf8b197b242bc81329c94f0a7932a89760a8af6979ee29e2fd5b61c55cad8a7aa24e4bb0544bf55cf72b6c386455b1392a25dafe14d3645a8c391955c90af2e587e9510399be244908b52fc1164789793f21e5a8df2cc2fc43ca89496347e93d60c4fc5f8ef56c5703997e4fcf72dc22a4953f24213961ca0a5e27e4844852f13c2646344da4a2d4bf07116621d0f2ec81)
(k 9 15 0xa8aae5a43bd21534544b49871192925046b3f4286b4a7a149282bd8bc8694c38f76452155c15abf84654d34426cf755cc39be04da9ad298753ca0ad209b4559d37a568908df2827e8b4919282a68dd545c1157171534d916a37c53cd59160d629e5db0e27a53ce55a41fa5d8d929e3446f87ea82a891230e55c674a78778628c19de608d95341ee6ad4324e9ead21692e2bd8ab84da425ed1945525034569292a688792750412f033d2f30660a9a77ad29283bd691b21de3654d0d95445a5494858d14314330e938544a49a51515046146742fd8b61d695ed2f0d299d3a4629792922725e492ab69f86c9412f269461c634d29792dccba7231a908705392f2bd94359c3f445492a7e06acd2a5e7786f52550d8b5a4484a1aa2a78908d918a0e526c0d63bcc11ca4197e1de1a52f26a46ca9a22a5459d3dc7e96e24a29a4f4c11b23942c4628dd25c0c55349e9de4599e30e5e4b3818a26d4d27a4c8b52fc61c48492b16a7976abb8624a4e41de3652555c1432d52529215727292b1a4681363bc8c92a6c825e87a822ae59d193945245ec8794f545152b405a58b6bd7b2cea18286c5ad25ecc3aae9e87794f0fb193504a7b2e193504a19671f653c43c7793f2ce53d8315c2ac628b91360a1a1e9e96725e598d6090a5e4d8a0855d3d43c4f49093928297966314bb3f5990dd0c398b4bcb39833f41667e9515345fc749830ab97b534a4a269c843d632ae2f60b7394504fd43c55d275a53d1391b228655ce51411f67ea321271deab8bb96918a5242b8136ab96953cbb3f4644b88b8b7a3225a43f48cbb67059553521055cbfa7a53424e2f65fd4315e9e96ab485c4c8a9a90939495b5))
(k 9 13 0xbc9b25c58753434a628c3867a92bda4249c5fc3054306ea5e1ba748c184bd871ca539fa50c60a922ee61c7b94f0c69a54bc50cd2a9ef683dd711c2daa9ab482424546e8d79b55a52f12143c8caf62323f41876fd2f4744747ea42bf86948a8e7a42979431d2a7aa211949418b2b47e94f45462c62d4f4749caa24f42720b561d074540a732ec39694bd1d27a07492f61cbbb2e12f1be4857b2ee538838ef27ec19faa482f6b49634bcb38b18c5ad29ea86cc8928bfad207ba4ab4a8611d23213d31a608f74956907e92526c3f4c11ee90aae2ae41c978df0464c5484fd0d28b4b1a6a4c10df214484fd4755109c9412f2634ad13931a928abb0e46429eb49d21432f6b4a5e929510ab8aba9e62a427e8a1824ec59871deb4aae9e85a5250a79cf36a97aa22a2a182a2dc89fb4ac38418539252f25b9271deb491955d1d6644e4a89411394644e490824e6ca824858d4944853d04959931a6c860862c5db0eab8568c13655112f0a7176aba428e8a88cc89797f29ec39914842a255d4f464fd69cb9))))))
(br 184
(br 162
(k 8 11 0x9f86457b1912fe2fe9fb060daaf6c59436ad4d0bca9a037d79535af0bc9416bc3c46e94165d2f5ec38421a748d126ee6a7a485cf0399be26eca9babfaa210f65c21ecb87e85d9d22fd3f0869d29bb2619136a73daf1912f24dc25c5d8be23cd96bd933226d57b1fa1fac98c8b9ecfa5e0748a91b2a08bb9f6c89435356304fc6fa9a5fda50d593f5dc4946f9627e8376d5848595764322ecb1ad595e97b2e0619fa19e70a821b5352a68719835fda505358317f38cb710d38424a619fac8b9e0375ab0dd65d911790bcb22b199e5fc971bea1ace2fe1d237a6cb222fe1d23f46c8bda0ec8b6a1723e46c8664df21a132364549f624e92b2259d8d01ee6f8c366d850e9242bfaa2033c7935456a3a43445445492b1a1af5ec6d4ef53433d0d644162c699133e5fc0e11dec89761362dca764d375e557)
(br 134
(k 7 12 0x58c27ab19576642c69e9723a41a550c7ea827882f2a686a54d694790315a532233db555c5e462af6a6b92665150629321727e86aa7a0579aa74a9a908688d507baae306878fd15728627a7eb324c830a6d5871e2ab8bd957535790568d29aaab83553d50c5fca79fa5c81bac3932504a78c33a551)
(br 155
(k 7 12 0x6aad2183226a88d94641b55457b24e4853d1572422f63dd694942d2a4957074b7a0cfb72695bd304644c69a51527b867cd28689524e85d8a93dc11a3eda530557067cbb29e2a57b5a54d0bd8eb2ae568bd0464c555cbd87b9be2ec60af6224ad1692f59d17b2fe9e868cad0bd9835a4df0bf19d3165fdb95e54d54515)
(br 197
(k 8 13 0x1826aa3a4f48a85fc6743566f8d124adaaf6978d5ace03052523c53af6286bb9eea6ad217f03f4a91b23a5bd6442c5195343f4a1837ad598d64436a634a19eec3a9a90830e1ee38d7b6d54d17b0e6b226f52f1bebda9a6ec12535471a9aa1b56047a9a37cfd24a14d4bcef6356953c20e5a5b501bada9b21ee90a5ea699510f0a69416bc45439ad68789696d54d61d2f5ec37aca91d0dab0e5a48c83456945490a9a0daaf687841c1fa538bb43db561d3d5fc23a9794353d51)
(k 9 17 0x9e85ed4d2864bc25e9f9696151d05eca6943305690ab94f5a4fd4944940c8af6a796773c5ba9a04197e2edcf0bf2dd570e79a559ccba5e8a819f5358330e0c10e93654d5ec314a183a5915ed2153c1fad286cb1a4856717b05ba2a3f55b1910d94657955c167674fd25e50cab85eca196737ca08645ab31aa7a9a27a27a534c698232a63457a2a2f650cb54956918709e98d179534c2b0e4c84651527a688c997b19530ac3a8222a614ab94353d513542aece9a50e08bc97b6742f2634c50d131a468bd9572b67785f936f29aa2ce2f618d306f2b22a7b4aa699514d2ae37650cce8c6a9ab4a4a78810761c3dd9d544d507eac64fcb4850c7eac6a09570c3a5e0c5346d49cd33abf85fcd91aa6747baf20c55fc9794353d51694179654ceaa28a853ca1ad292865ccaa8635e61c1beb485edaf30ea09953542feb4a2aa8a7acc830ea899d4740fd5fca1aa29e925053caba627e8ad0474569b2a185ecfd5453d03156953d252e42921a54bc7baa24851d0bf995074afe5e59d5451524a0b49d2067ac6d2a3a464d9169356162c19fa34a644306a4b0ed28d28fd64452462a323c817f61c796941e474b22464d91871fa5fc3dcb7037cc561cd58629eebdad28a86a4b49412f2978a09d23dd5106c9692ce6f81ee60cc561c2ed692f66354f0b4af650c60c61d912f68ca4a90a9a1871061c23bcaf292b4859c7b90f61c33c65cc3a1ea183457b28697ac62d21971766acb31d21ba5a54361c21ea1a82a8a7a6a85446ca321431874bc2fea8a9a6ca3a49459ca88a6a32494fd03f58d33aab92527a25e3a47eaa20fd1b2c399123208f3dcabaf615e5ba9a29aa4a2a7184bc7e9435445445e51924234a484c505fd9f32260c35462a42a785f9a2505bd05ecab9362a57917b0d12fd1906344d976979211ee6ca3aa68674a1ad21432f6b4921535253c5b5)))))
(br 180
(br 166
(k 9 16 0x32a61d671ee0af454928b39831672ae4958b7b43641c28a9a250492b6a7186559324a1b2f68bb9572fedaa6e2ce2329f90f14124a5d86f8bf11e61c1beabb167b82bc609a2494e335466c34432ab39912c58332662c24ac19ad5fc3dca092514ebba8a0a918aa792f2ee32a6ad4f33e61c8f2fe14f24abf8b76d4e31950f745437ac19954944649e98322a19560d257b429c6f88c95e1af32ad6aa20c51222a45da2a7b857a4adaa6e1bf59ca789797f16e37db519535a9b81bec1bd21ee3047287b9be0d215e8c9a2d6b8228239468868d3719e3dcdf2240c1754951a205b9ee2bd95485253542dcbf8388a916e384394579626888ea820b118a2bca71ca3dcc19be05b9b91623a49505baee2c4d12bc1062ecb12ee7ba4aa28bf81ee9b95e43ca78f626e3dc6ad4f21e64cbf91e24a344a086790a0c519eca962979e2bd8ca94f1ca11e37cf715729e16e05915cbb125364242364f737db50314d91ca358ab890a5e2fcbb3060bb1be2f8bf11e7bb166a8728c506f9c22f23446faa22f65dc3446f9aad58bd8688a9654c19ee8a85fd513568c860cd9495370bb1d23dc9287487d058a7e598bf35453c9298a1255ec354928bf464d13c41be125654645ad4bd7b21e3069f887aee1be27e5ec72af227e92afea293606a9455e4caace1876d425c0f23dcdf176da9aa3c52114f1e25150f1bd0c11ee5897703dc6f8bb35471b56caa4aa18ab80da589aa28a2a478a3abc82fc589aa0c115e6aa4268860cbda3a62d4106aa4235a6557953c058b1abb9832f653cc11831772bc4dc5dc4dcbfb066a8c69833c4c16f41a2788705915153f494ef)
(k 8 13 0x11517f4f4a29771152ae50ca289e92560c5149eb5a7c87e8d28f155c515250bc8df5fc372ada4ac183dc9b19d5e425ec688ab3a615870f72b65152509792518555dc317f18755c7b8abaa2c583dd5766405fb4abfaf2495457a44945ed2f2ae7cb368e864cc6a4a50c1fa4959303f4b724ea298d4e58335aa0853d390428e93749c8ad1fa12f35a2ce5dca18df674ad14316a6e8a09fa6aa8a2f650ca296255d2728659db91575dcd51f23165e493b1a18756d9d14f1c64dcbd0d917a7ea4a3264942b45eaf633a3f42b4c68fd2dc2b47e9255ecd545595))
(br 177
(k 8 13 0x635456b40f70bf9432dd910d5465791faa2a3a28a5e4145464a89aa292544fd1510bcb4ec3a0e8eb0618369c1453264e59160d5102ee9ca1a635450d299769ca1a3abca8221a2424641768c8d2b1abc89c9f2a288394327214548416ec38bfa6e8a919355491190618df3a53d2721572b49c8e945412f2b5451191ba4f4465153447e82b49e8fd454df08c8fd5143f5150da8aa26d3d264d55441cf34e9eaa25e45ed0d505950908789a743c8cafe60c1413651d1412926a84c4a4b0e504f11b53526e498b0ea894118727e5ec87a92d38a0a8ac688c9511871f66a8a8a1a1393ed4561461c61c3dc67aee242465951211197a5833541f655d1904bd873651d38c1c6bf84fc6aa8261d8369c17f544991512827482ec5e9fa30e344a0af69ca1a30617b286364356b3a326886e8978cf364a76542fc344b73ec0b3a329f90f60c232578bf0e9152364b717633d77505456454d)
(k 9 16 0x5ed450dcaf63f43ecc58cf465b507b9e24e58d5340e55eca71c618a5ec77b9a1dedc8c69e21cd1e2978e505f9ee1e297aa23858708a9b5382a88ef644544a28fb0ef2f67186a9768c81eed2a3a067a2a3643c4ef6442fc9c8f103547897ec8a8a8ca9abb82a20d11de56a8a6a90d06a8d11b22fe5b88a8bd1b254af63bd4d6440569362dc779aa435450b70f73145481e4c50689362a51554477a9a9bb2abc8a68abbbe4dc0b71eea0b221954e465c838534ef2dd41614a4a8a1c21bd55c55ca6a8a8c85f9071d217ea686459555d510495454dcab85348eaae69d7f086b2a4741aa9c9255053f2dc070591514a89aaa686a8bfa7e29a17735583514aba3a7780bf67cc1a3a6552527293af2ad815286a7223a38413ad58d792f6946fa8225e141141654322caa5ed595ecb86447cb2a0df4e497a82bda8a086a725ed41063441c184af2b42b43c89d314d565416e384d5039ebb9a74e5191c2674ad06896e3850d50416e9f8df12560ccd8bf86957f20ee79435dd1d5157913123206cb4aa2a8230e37c1cad29871b2a0a72069db96ad395ec48434a7d9874e58d0c682ec5ea72515831456acfd05047d99530ed2b0628ad5a325d8df1d22f46086e5871be53d396d4a9139234708306e791e55cbfa320678bb6ac790bf9664e86e48d1873f4c13657b068a421411f66a8d14e43546f8bd090a326892e1574643445ea7256890a621851e46b4caa5e35637cc3a426c96e17b48543644356634356a28ab9874559173c1828a86a8d11caa28d91150c89411e2688c125c6c9521456e4514f13140f28a8d93857b1390c29ad35461d155ecab815a9f8d91a93aae7b5613a0ad654af5ed454642746f8e550d7953567)))))
(br 160
(k 9 15 0x1375ecad963086a72514b48a28d131642ace09c9ca618bd13928a2d4169214b9232729a214d4f44bce50e92ce7e9253656509290d4bca185899921a9cabe0bf4fcc3977177125226bcabe31a0bf4757958c1c13646ab56a297b272c2839e6a8709a54fc6fa8a1aa435395e5670b19be4fc59cb118d272514bf13921e364a2a261be2ce58d3f3dc1b2a8a7ab6b4e5c41ca618514b1af25ec615792b6a293959c27a3dd6313f59c5147293956d6d12528a5444f4589fab885ecc5b5e2c64e59727a7e8e52a24e47bb0e18730a9caceb283f4b495e2ca58cb50a2b221454fd672ec43d5b0869452bc5f85f9674fcf75dcd509296a13d50ca69ca13727ea6aa224a2da86a726889f96928a2d2928594fd13f2c65154d3a429ab485c45355b61cafaa230e534d398d58d3d13f1672ee4fd253dc4e513365b907e94d23ab187b8e90f7394b383569795b2ce6c8d53f53f13719d29a474c2b560d55ecc386ad8b0bb4dc71abe9e859cd51c64dd5b5a45b459c578b3abe8687b9672d257d2507b9aa1a286a9a9c85c4355694f44f4fd0af8fd5c50d13d1ee5e42263dcd96945a4d5475516242a24e4b4a1e24e19916369cc59b20d390a3a4d55450f4f459cb68b3a5e4649393f14d31a674b698b43d45059507163145316b2a5e0953554d43ce5077859cb68e53553f4641b25594509e9de2b6599aa879fa0244d51a2b68af09fada2bd5b4e42da688c35142ca5b53f5450d0d598d5a426eb48364b92d29fab61911ab2d2c587d95eb385c96956d4549583)
(br 142
(k 9 15 0xbf2fe5a427ac397f2c65a52f1634fc464bc9691692143225a579635670d9545574f49f9210d52f27bb0e05149135468af21ee30e9e9b2c88ab8bcace8cb4e25e4fc1a5142c3a5e071b4a5157f5a55106aa7a27a30e6aad2ab86346aad20f75e45e58d5156718724a1694957956d9b15714d292d29524844bd632ae27a4355b16d2925a8bf27a3dc9090d694a161c2424554d1b50d92c6bc97b545912322b653459cad9aa0df16a6aaae5fcd5a7a1bea8b1627a2fe1b23553d545995a5890b38cbaaed2859cbfa8a2ce5ecbfa9a56d911514640abb26d786352559cd53321515fc6756762c5ecb397f515691b50cb972ab8b48f23f46a8a1232b688a9694f425e484d50c5286cc90d695510d29694bc89a9218d18d6d4f717625e2fc3647eb6a7189e8f7396c590d535875c449cbf96727e2d22aecc98d1fa484b91792ae18a7da8a27e2fcbf861d4d2861ee929b22ce689c62423450d1692a26640855a4d29b26347e9722a22d22e4cc9820b52d2979131693dcd938c4850d62414e3dd5703c8c11eeabb160d5b225a57f51412234587322868c685fc2d43cb0e5a52f2266c89e97f1632fe5a52f304e372c59c9f8f70c6837cf7665572424fcb905fd3d17e9396738c868ab8df5159b5941512c6cb8ae1693044944952f2266c9c60e3304172cc8cb9ab176c589e897a4a719b24284f4d9107544b195b0b492512e0b51f6d2b126084bcb513d302929b2718b21133645a9212b62ec9b57c50c3dd2515b1ee29c534a29695e42d27b9f608ca8a275671693dd253141e4176b49215240bf28aa69ee59cfb0a6ad21ee56d45494d50f70f761c5144fcf7226132354c4a42bc86acb2a7e0c4ad29f9ee929b21820a7304bf22632229d2134577)
(br 166
(k 9 18 0x464c68b384bcb38f736525226b49511670655912d2bd9834bc3953f4546944946cb221b28c93a0b18485b561c24adb9635fd2f06890a322c6ace322494b49194fc8781e45b097274428fd0ec878c692516cab077aee2d258c4bace3d89793617b0625e18d6441369793f5a5252ec21ec38b3aae1511fac8b4ead859d690c695722c6444496934472a2a17b31a8a85ed7118d2ee608d95a52506356959c2d2928d1645213dcd50ab85b58136425e3dc4ab1609fa5e3dd8b36569494c38bb83ed8955c5a4099304bf55c0c49a2b495eb3b5e18162c6c86c9420c5b12abb223062bc6d4d29af356c5ad297874855d7915236474b229fa2a0af59c304bf0af2a289a32718908bc830c911fa7488a8b6a4a6c86f84c9a2384651791211ab494bc9b23847964417635660cc52e23c8d90bbb5668815e3dd776bc26d2f45459cbfa26b48748264b195b2ee5a4c51aacaa1e0bc98569cbfaae1951796acc1b9e6e5670a73062fc68a7e1a56145482bd67254344bf19148577465450bf9574e412131499048ada1d22a4fd0c51aa2a89084bc749fa3ac9d062a723a491152d28ca13f2422da59d393142dabc9512426a8f20b3a7e3a4fd167484ab942c382ae8a9512426a8c30bc8a9514429a2c882722658731461a1e868305af19159c7288a86ad8325e928356d1a3218292afe06a8c53047297e44d7708b0c13166f8495c308a9256d5ab2bd675a439e6357f179322bb8365ab17b5e4b8ace3226ad5b1af2fe1ab1e472aeeb4a8a0bc8df455af11911921ab28d19835c57f0df1836bd5b5441af5e47db2624abd8494bb17f34e53b1603c872aa2bc8e9654226bcb4e1d3176c597b326dc85a46c8e9454869196242746c8c15c5cd11534a4f4604c497132a6349d0bfa264f5511793949955d37)
(br 178
(k 9 16 0x64438c6a8674c4b22e08771f68a8c89992429285246a8719991629ca2a03647959c7bb32929210bf86ab22bc87b92f3ed4506a8e334a5a53924229216a9c85390f099644df1f6a28c89210978b11ee6082059136490ad22d22d26c8b11ee5aa4ac68fa10f194b491909794e2acbc8fb1e444c978df3643447d9aa11960c5152f1ee7282ac2ace537c7189c9912d2464d104bd4534444c3c969524729b2292272464d10f72926f8fb355150791691ee1e4d91571225a4688d9455252b413f312719372d427e6c8c11432ae5a9c62e4f712a2fd690f74e49084e4ab9691f6718a8a6e8a8979ca5e80c49a23126a96ab48bf9575151306f8c15a4cc81ca68ad26a868a8a8789b8d528a1aa4dca2aae9083221bd3645aa6eabb022fe56c9b9572be2e450c286c597f55caf9b214e2b635eab8e257c6f8af9574dcb55a42d4aba4292a7a1213546188a8af95714e909be121544484b913d2a2c58908ad9be6a8978e92324f4e361c1aa4f4a883c92f3224f474a8a878a88364ad51515058a8a545190d5485950b10a2ace8c858cc698a909f627e3323025a53756c232cc83044f4b392f2d2cc9b29b84bcc138d57494fd0a89aa3441452425449131461b4a1a23f43a52103b9323a4910a8945344a91942f2a29212a2242544d51e50d)
(k 9 15 0x15b097aae6c921044c7bada5a55b065d2f5b4286b4a7e4bc879135b47e906aba722c6464b384e83c99123256af227e4bc3148c9625dc60cad9fab4a8a4f43949f84fd1527ab189eab6a481574bd6d4540d2464ad3447e93d13d0bc9694bcaba2a484df54426ead88aa6222a4945b5a721a9c8b4826e5a4b530e6c87b8c134557022c60a6eb4abe9e83453d13d45486aa21b25fc5a843cdf232b68b50df5a55b0d11f66dd574e42fe4dcb3ad232230e6bccd9b70df62d6955d3d0112b4a7a6f828662c448b34f56934551026e5f93f58d1527a17eb6a926ab1202a2c3ada5a5313f41c656d392a28a850d514342d2ad9491435442c66c87e9435a461cc59a75455f4f425e629431d23ed450989fa2a28682d255d6d4e4a8a2a2b657c15f69cd961c7d855d153441a28a9be9eb12708989512420ab8fd6343a47eb0aa8a1a0fb60c182ce9d25a430ec995716d1d20f23a4fd6555105b5571fa4bce321a98a2a2ae59c7d9690909672ae6a8ab93a32256b1a1791f66aada25e50cab95143432225eb4b2a2ce4bcfb3f5450d7aee5fccd8dc9ab16d1fac8ace0608ad2c45f8f7242c686097a1c618aa295b3f5694940c3b6a5154358c1aa39ac39372845fdb906157f68c1aa4bca18fd6d5875a5510bf9276649bab61ab39ea298759c1be59cb90d58fe65c5db1643422acc8cab9e0d94bc92b1a9b82d29798d4543052538d5f4f571)))))))))
(br 91
(br 208
(br 142
(br 160
(k 6 10 0xbd017b2bc7959c5e45e4bd8f22ce5492aa29a212529a3f53f2ba58ca295b41c2f2a296953459d252fc41d1314d145284494bd3dcd9)
(br 140
(k 7 13 0x619251a218a2c2b198a364364970975e5ab69c1a229dab4954530e55d7f0ab94d2c2539be18a5345e453a8a0d9182b494d0538b936468a8a92a7e14d2c2c68614caa9a7e8ca8c114d495690c31a2494634345ab1c6bf868a7e37d4525406098ab0a4e145494a6a7e55c304534d902043c9d662815acaa9a55c0b3116d58b927456a4a6ca8ab397e04ea9a37d450d9056d7f5e54555d13)
(br 180
(k 8 12 0x618908929ee5e862c5c85fc979f6574e35942fe2e43dd292545e82549713f17eae9c6929821452845c8a292a12a5689f8851452cc8a9a62f4e104955d2e4092aee56aba10a2b45f8f72ba5cb3209f9ee9292f29a71832a10a92a5e7e87b8e30b393f2fc2a52f2141ee9793617e3dd772b545364524bf8b38b39211eeab9720f75745fc9f9675344bc7b89f8608df3dd5d2e58b1671fa4bc7b8b395b25e17b1beae8ab9772bac49ee60ac21892ae37cb0ace44c2b63c92f3f412a574a72b660818253860976aba42948bf9612b62b6356bf8ada4ad2a7e0c35fc6cc70a7e4a8df053a7e37cbf59c59cbf9610bda4a58c525792ec1beb397f29d2f15b44c59cbb97b0b38df6bc59d3f25cb08574b897959d4d0408d7a4a29d7b4bcf7514c5)
(k 9 13 0x5c96155c1ee628e11a2a28ababa2fe2bab386647913a3047baae468a295d09d182ab9420274a6a8a3c9c22f4484ab9671ee17e50828abcace14d59c2e5572ee90837aab9655152f14d3dc7931415d59cbb9573dc0f2bf9892ba71982d28ab8ab9714f4ad83147bac6a485c468a4286ace58cad8b19671b271a9a0e362486a5e3dc86ace6152136429c608364c13dd570d91faad85d8609ee1a271a92b28ab8df06c97e25567189182898286534e36bc6fa42ae89e95b05fac6a48b390d16327e71a9a15b1c6494b397e2ae7b8aba26ae94227a1b23046287eac6a487eaba15b5949e8538225573dc3dcadb4eae9720bc972ab859c8994e2ec1be9285e49d55cf75758b0c52ae2e27e921062aae0c559c7ba4aaea522862ca928b392f3f4e31e58715d2421613043048528a5c890a5221a16365459c2cea69072fc7baba428534e345429a5dc1672c697b9e5dd71654aea8a6c84a8a6af207f2b6a28e30e32b6379775149092a688c1060aba3f43f485068b4e1a29fa8a5c830a485a731642871a2a4942cea69712ba1715342ba344692b57924aa29b23c80274795e54522a619c222a5e8c1086aba65417eaea2a1ab59cae94d0ad5e54502fd872ceae94d494d928591))))
(br 166
(br 134
(k 8 13 0x1221a20fe618be30e7587b8e51421b2d283f9862421c2bd8a197b484d499573d5d179282a295ed78ca83f4bda721c690b0e1ab645455fd6706ad655fcb88074af65d95b2bdaf5740b12bdaf1795fd454dc08d61d6519159c2c2bf9676ac54b525e4142c888d3654501b238c68acec391a1a22ce4cb229086c8c54e52f01ca61b6ebd86ad21058a422ecc1aba2caadb0e30207294eb29612b6ca8b2b0e28abcafe878708d2ada34a326695910fd584b6afe05f8b139446870b4ac48364689223ac1b2bc9c2c894159d3f)
(k 9 17 0xc396703dd7b12561ce3a5e306bf870c851c3635675a459c7baba1c359c26c3949122a2ce8cb069f859cc098d2e29289291955c2ae322b3a4aae84fd671675746245ecc8af21765b51955d152742fe3150f1250e505ece52c52517abf82f470a3237a17a6c81cc913952559d690b4a4aae859c59cc5464634b48758d90394f76249159d254fd610b395730e5a5210c10c397f15e60a427e89081b25a45fb5e1d2bfaae2ae5a52f1a52ba2c2b4a7e48a4a0952644fcbd04c8d1121304688911b2385871f65e57f17eb385f87e9d24640d9244bd095385914fc1c2c38d12d2978de1a2304364609220c49a25749525e7090a8a9c60af214162478f215e1e51905749093a4c9693642ca8c856962059ca9654ae91a6c8c88bdad24642ceae812abcafe6193a70a2a16716730d691b27e85742ce46b0a9c8b392f5e416217b6bcbfa261712c52559c5e42bd130bd8736ac5ecf74952f03c9ee2c53f5a460cb48b4b2a5740b14fd831834bd7943c60c908b095b654bc9570e115e1836dcd58d3ac6ca8bf8c315e928ab9cf5e5670b4b061b22b5674fd193142ce0c34bc6ac7b8bb59d7b13f17b59c5ec732c56916d1af5ecad86cacea080e65898a18a97a1e72a8a02557938458874949235cd17f6945e5671c90e3226d78d58af0a0b566face56d5d1a9015d6ac578f262af63bc59ce516730670af2069450b56928e52fc594b88d588d1cab3a5e6c86acc9afe3861a22a46cb56b3a32a2825ea2a4a0af314698c144c29c71839515232c9849472ac224aa2b56bf805db0638d2f70c2325147095ad595e18370c125ab37d675a41452d2304c51fa8c8e509d1ca186574bb17f27a2fe4bdbd097b025a4e529c71a2a17e34c5e4c11693943223a497af22ce2c5192752555d37))
(br 160
(k 9 14 0x254d318674897967364fd01d29f9fa30a9c94534c04c8a921561514d143418731aaf9b20ad0c593ac68409673f45e9b29f84bcd105c9d23dcbd31a0bd364589fab485e82fcb49222b657cb92ce17a274b38f7584d94e41721692443c95a6880f2b49422ee25e62d610c2adab393a17e2ce9795a6ca8a92841cb4b565ed5f2c63f8a70ccb0e64d5b15d21a16143cc313924a41cbf0bba1e43561574b3584ad9693f424eb0a4a618d1255830a2ac23f42fd390c315f17e4fd61025cc32c5394348382fc5eb4a3645ed953f4b68b917ab482e4b117e2f53902ecaf6bc3f456869cd9176d5a7e14e2da2758337d454956704e9632d261887ac2312584df20e2f60b69beb39871ab31a61cbdabeb4a4a9e8bd89f859d6927eb08344af17e35e2fcb3a7eada4a7b859814e5681ec599729ead217b43456a8a6885856d0b4abe3162ccc19675852536435e435610eb166b381f45996d5ec32a408b159d6927258cc34bce5)
(br 148
(k 9 16 0x608aeb0a16725e2ce5fc6fa26b4858d2117f0ad93aaba262e22dab19694bd0f0ad13a8ca8a1634bc0a717ab48618f2599314f455d1939428a3a8b495f30e16959c694e9574c5061a8a1661a76943c9693155d0428df2e42cc609ca9e830e5384d9be6285a4e50c3aae3789b30d2f0ad8bb1950f262aba74a1e0c551418aa28a292ab3a320b90d2aba5a4c1254428bd0caad252430a5b4afb4a32a2ce5dd6d5a55d315213f42b657d39068ac25b53f0729fa4e4b0860c9e9fa3a4a10729a604ea269c98a3448d5750d04693a2f427a3dd613942ce6456d0c10c392ac096d4f4fd0ad98a2f423456cfd077b021f4bd1ee60862d2f2fe4f4a70812ed573060b38ad5fdbd56c7b9cab4825eaf9913f42ce728f70f730418a3058b0bb59cc8abe16d15e6f448aceadad20c6abe0d9b2a5688d17ab49ca3f5614fc34a675570c897eaf82f46097e1ca7bad217e5a4c18f7322b0a720c516d31a5c8d10d10618d1204e50e4b06166d58bb31569322b382f2628b959c17f3145caceb48d156d4513d2ee166604e8ace1ab176b3860a7aaf8ab8bbb0e35a4f55f17730e57c8d7340b91824297731ab38bf0c50bf27a3a47b9bec384a85ea7a3a5372843942f65f8e931427a2fc7b98217e2547b8b93942fcc51d430ec185c96d4f47b8e517b2b67491a272304b68910d31ee304a12f5a51770695792da9f97e356664609b30b92f64a85ed6118a5dc7959c35eb3837d8b30eab95f4f40c137ce53dd6957525)
(br 112
(k 7 12 0xeb05689d5e52f43c2751951416125ea2a1e0df2f24e85e4ad59c95514b6a324f4e50b2860cc351404ab0a3955d2da5ca62879fa18156c7287295f57412f5e45e591144574a192f28545059cfd5753143459c1762f471ad29e8214e306c4e517ab4a6eab8509672ae3a41e46cb220b117ab484e9d29eaba18327a3dd630d115730db1055c9d67486af20d79675a4fd2ae3655d51515)
(br 178
(k 9 18 0x2448a8c109c95d28a6284f54526e2e4e51612721c6909913f4790525452727293d13928a2e41865ca427e89ba2a1521fa5c8e943431a13f2ae699fa5c9151824e5250fd09098a0b359c90a4a699fa5c8e522a1520855745749f9fa5ca1a32aa2bc212128a5c94905ca4a454575454e42448a9d2e68514fd22ac891a0d59fa928e50bd9a239422656c7b95a5747e98aa28524495572ee2ba515ab1fc24ac597f2ee538bb2b69b834c909fa71ad203ca8a304c51454541f43146997256c356b3a8a7ea3209293d57436474a4224244d150a71374849e89eabad28a215217e6c921090a7a495891253a424a5ca724683dc6093d4948a84f52109115e122da84293d2e52538c0b93f434c60aae908d58af1a6305254dd690bf2260d90fa2e4698c14dcb68609c690a325e812536460aba21a9087b93f5143645c9453f44547288a8a293f4357927a0e56349e8458f722a4fc72a1a3224f4749faca88a8fd27a2e44842b51538c4850d61c2263dc9098a27a314749fa3943a472a1aaeb4a2881d62446c9164fc7b85fd0f395451214f443c34c0aa719822f5213f41f46c93107ea921d2ae9c62ae2c6654aea929b9454541d62cc34a645950e53ed615148a9311454850d05c8d12143326a47d0c52e4c10608e934c688aa1c6242cc8978bf242af87b8bfa42e68c6b2248a4a468515151ca4e49283154524a28a28a8a95ace8494515cd34a6284947491a8a8e55743953d0a70fe0c1485372b607d3046c9c61b2645453f47903eaae0718b955d213f44547e861cc09fa90a4a3940f258cc50d695a634e51673f54546499)
(k 8 14 0x5b4b4831411aab969455211caae96111322a161172ae9a639468a7a17f5a41392e5670b496d3647297eaf827e7b96d27ab497b58413a3dcb48c89692bcb082547495e9b8d217e0d94fcf7242b6834471b0615b2ceb08d296938cbf0bd9674dd212445843f44891a1ee2fca107358b2c2d28749664dd692e55d49405990d10f514b934c609fa0b3a7e434ad93f1cc8695b2ccb934cfd03c95a688c149418655d3721a2ba6094509b88f21a569a28a82ba9291901e4b9495612427e8a495d4541be574fd11a1d62bcaea6e2ba4945fcfd5a5451451fa17290a1a628c287490d3145749ea2a2423f413f3dcc88bf1d2ae93a305252f571)))))))
(br 226
(br 123
(br 151
(k 8 14 0x10d364a2ada29ab493610d535871612ca09d11a6ca8a5448a822a5049b08a91d26c474a6a4a654a0a8a4a46f17ddf0688d926c7094123c0a693647beec386e51d1721251be8eac207916a8e86a86a94537c5aa2a4db5eb4af616962c62810d64ddf15c29a6c8d506c969654b294d4945e4b4a2ac584fca6a4a4345e4b4a2a62936125304989722ca5e453462432a6c8c54c56d0c116a4556561c32a948d28b294d179655df0608b91b2b2995312d7b1631618962daf66c3546c99314e252625af61d6947557)
(br 159
(k 7 11 0x306d79770a6b06316bb894aae4d96706c8c162d7717751466d5b494634254a28c55dd4d016a5e59562c62d9b2ee6aaae8e8928434d116529a2656532a5350d3642d48a9451be2ee60c55d8b494d526c534ab9893842d2a68a6ace56d1d6441423545a89d21a3848eaee59d41)
(k 9 15 0xa28d298b5943ed611a50c594d3649097b16ac38535ab5055d5dc16d2eecd9362f226c2ca2d4d91ca13262a6218b13123abc97126d1518b5dd8709b29a16a9884c8a291562d77645570a2aee2e5670793645a9291aa4d8364948c1594bca3a0a920c4d97213228a3058b24ac8816a6aaba4549294d0609953125358b0d5252c3a3ab485346a90622c18922c68b163984c93109892962c29a6c9322f86c8c59aa4493612513241816ac39b22249b4745a434492b0e3ecb92fd1d32a494bd86caba5ece35a44954108a95d5ecabb4614320c3540b61ccd94349b092b162d28e88338d871f61a25149c97b2ba15d4346aa82534c4a2a0b55851d145494316ae97b6a4a0ad217b574b495b286c395e2821325c94d08928a454989362ba504b48b48fb55c92a3a1410d91a2a69362e57b12522a0c5316ae9493545a5411692c28eb125faee23a023d2509b142909aab48458bd28223a4e4c50c3af65dcad8908be6a92e05aaba928b0a3a6095e938305250869064747d9721410fe14361ca096aae9390628d15346944949c94329ac3aba9085351523a3549484f4bd24a2ba5051d5856914127a21a2b57105691625cd5514af59daf17134e5ec2ca5c8c591d1ca94b0e2f208ea62b686285b4b547589094a624556529ac386a94d13222a534c9b16c886a92909b29ac984f4729156244556529ac5ad2ef81aa49569262534d311626c5e426d6945429a4e81ed5d1892e28a9aa2e4c51152645e422a53444936c3961026c4f9aac58cdac21aa94ad28eb5e1690b4983312e18285695ecaf06c96129c62a3a3d81c31ecaf3545cab614130662cc8987534514312aeb0e0e151591455cf0399a20ae9423d88b35422a6a94d3144549905f9560c53ec7b475af59cdf)))
(br 173
(br 137
(k 8 12 0x3158734e2ba514a6aceef86acc3a725343543558929a6f8bc95d2ee2d2654b298172cbbb0e5f8574a698a6faaed78c882b5451452c28e93d5a42f28e8c530ea88869151aa1514349910d0d922ab293d61c514584c3a3a8c827a475cb624b2ad2abafe21a21a474d90b0a3a37cdb85e50761c3848e9875fd6957c0b51162bd8d13a32e30e6658d2c25dd5d354189634b09aa2f53d29a0b2a7a6c8b50314e10c5265791712c2689415442dac39830c52822bd9709d132bba720d79a54e58706bd6532ac397755c594b8868936634bbb2eaea1a10d344634c18408ad5fcd55150f)
(br 116
(k 8 13 0xe124a37c9c89baba454ae94d3645750f0af9271f4b55e41376bd5d5c41aacc8afa6eb48a685a9454344fc9c84dd255a457d7168c5902352517f2ce698df12929a274c52bc0b513a8a8bfa1a698c53844dcbf92730e4a486986378494a6861a1a9c8d598721e3bd5d1911915040f620cd516687a8abb85042d4ad0bba1eae9aa15d3553d29a09d28a7086a9452bc61a1ab085a98705749fa525a4fd169494a698a15f45415a5d89d51415d1f52521a15a625150ef2baa296a6a85c94d14151428a4f4aea2a1ad57d2535427e2ca3c8b526461d5f434d902d52928a9290f37c9b)
(br 158
(k 7 14 0x1be6356761c41cc48b2b0e5850f0929722be59c59cb93545fc7e8df2dac3a1e18961cd5ace09b61c4946fafe1be395a357d290d7afe60d6126eb482fe719a72c22fe86abe0d55842e50d43c9baa22d21c27e8c399915f332b4a4a3125c4869830b4a4a18d495af21abfac293849cb3b060599a2939db21e0df6c492ad2bfa8a30a0b2a5269daf0312689065c89b13287b0e336624584b293224a61d1d5fd57)
(k 9 18 0x2f26c8c52fe30c5788a8598ea15d5148a93a2d42baa690d314e11870bcaae5a57f17957c2cc5146a86ca3abc89d4fc2da594fd29a29a8a95d37c0fd575870c3a72af83145691608b3f4b34fc22cdf7ec8504a46aada535251812d25151d06ca7e5149ca1adc82ba7195e2be2fea2b6ebb824a6c8c11ca41822d6928a2740c557d8709d49c282b085a44e88d18a459aa9f9b209f9aa394a111e252474c52d49295d2ca5b4b498a2d47293711557c989be30e12516a30eb694535435e5749896a94a7e1aa2ba9493737d831450b528a34427e8394d3651d06c9312d4688df4559126c2f4a094d23a17f2ce55c8ea8a22a9b916132474b314d23a55c4fcab95f4a49b98a18a4544942651522cdf3ac2749291518a394394548670ec39411a6c83196a3c823a6c95719c9d26c57c8a91d1a214d252928b0a3a454c50c516d2ceaf9ca459865f8495652525341ca759691a43554506193a28a5a4b096a3051d2621425149897222a1aa8eb220d793235e57a8a5a41beb4b265fcbb9870c4969494494af1451fa434625255fd270575255e437c3029293161d651450a29aa1fa94a4ab4a7e28a4341a237c7b16122ce106aa8a4c5651455341ca5157f1693f4b0a5287b0635e37c5e54d03045aa528e9150bd0b54a46a8b90729aac6a4ab48312c38629be18960c505ab041a4a38ca68df61caf6bd5d0c0a4a16ac49a50d505a995475295a44747290d1faa08c489496a69431294ad230aa0aba9f829a1a2355252bc6fb5e0d2b22db9ab1911911cac6a32bf85e4474971c22b5190d52ca505a54fd4559c95))))
(br 113
(br 92
(k 7 11 0x9094109092e5a54509f15e4855d3541f6ab82bd67514ae95f3f42beae83a4af17ed7aba55cafaee13d55c0f2b298957455caeabec28304af17e0d54f43f46092a3a45fafe18297812e6c8b29822fd3d0d94bd5f5a5250594b0afe5ed511892c2ae8af95d242c28575674c44bc514b08c159c1827d83653d4955f5a42ba514af1452fc5a51315d16750d215dd1d)
(k 9 15 0x13f13f18274857d694f4145434ad24a13f262454992d422ab397a27a48426492a9a1fa948928584a6b022ba534948fa4a97a608569150794345e94d0b494d14d23d2514d454953441212557709292a59c90ad21672eeae93d2da1f49298208695d1e56709d21a59d2f0ae9612d4a29d29f8978574850aeacebb8f20b528abb9d28a9aa5786087ea7e1613042ba4b9aa5781faae9822fe50cd9143574b098757c578ae9872fe9f9aa3c85a57f0b4b0e28a57ace2a22c24956922aafa7a2d21a2304594265611615a57f49c584a682555d3046a83c89d1821a2304af5fd674845342d4608d92c213f29ac3ada16a312608d95a57f036569534182b4a7e1a227e274d95156705a8c3982365690a48c49825a8d90af3453f57d2f14508122a15d274892d429c1e4b511a1122cca11771415349d3642ba5a9250b529cc12fd1d05a94d2eeab85142f557454a68b29452d41812bc60969534a88b491555cd15fc28abf8688c15340994544ba8a5a4c388a85a5895742e2688c1534af59c15d2d2949452d468861c830e64caaed78a294d08aa8a53460ace61c27a6086094d34422aca9452d25aaae9785a8aeaee1854f48e98230215d16a6ab2a4751506081f45aaaeae9aa4542f26aa3ab4abe8981b25153f2628683f4b0969574a287ea7e8e84e5790fd575150ae9690f62cc15ea28a915d2d27e8b54fc2baa68bf96955d1559c95055c95534a296926215f61cae84eaae8aa7a28a5a427e4c4b53645150d18715f2d2514b50b51892a4d14552f0a09fa282a285a8b395f0af27e57d77575153a455c2a261d6904f58713aaba2aaf82d416aaf9b2b4861cd913a2d5574bc534544549a22d57f44ce1))
(br 83
(br 151
(k 8 12 0x22a4742a23f8c12822a250460a1eb2af617b1654354d11d0e52e55161c26e41dab055ad2151314a4a6ef38a695161c584a88d58b49ca544609875945154d43c2c2628d9252514e51fa5348a8b0a1a7085159b1696ad1d4fd7f0cd9ab47431a66d4d314534a289498a29a5151d37c3162cd4d61c1a250462a1a28a8ea7eb3826244c5c97a6c8454a696926c598b93441ca3844d9a24186c8e51826244f42cc8a931594e10869b2344364bd2d22ca5e4b49c2a689e995060a621fa30492ad2b2a52c584d8b94e4989692c22d25cb122625845c9695c4454869c216924a9b84d8e14354d0c11ca24ab4a5262859d9b0b906ca9a34a6356516a6c8c54c50d06556d2ca98a52c38eb86243045caca655df1a5336655d762c62c3052961d6947557)
(k 9 17 0x44c9293d242242b0894894a425055d08e9290b4a3a4558b1613126457b4f41fa26d2929a30e8ea420132625515ecc5a6e514c3a2a129172b484a48b16926d874751355c5b49e94529a0e60fd1ca4f473264574b294d31408e5148b05c9455e49e8e61ed1d21460c9e86293d23ab4831472af660d4d58567060c7091d5356903adab26460c644b4aee322695616dd452ae2ca17a305372c24754d5a4186d58df51460d512ae5f8a29692a21bec1957030c7091d5356903ac996acdb8df514abace4a8455451375444dc2525358b18292870a0e2ce37d1d5a42d261cca8b285b4b497e8eb36f399755d3d0c3a9a5145c8c3a3a0bd3ac28ab29be9b89485e92926ca68b4997475574857f13d11d24211d2ca909416dd77066d6929a3053d12929a4752155cef0b68bd29a5c53d0c29695444f441cb4b06ae94d17128227a20e4e58328244d5d13d242b2b2ebd84355128a2a2514535694f43143145a8bd26c5ca42bf821a5ca522f4a685e90d18a4d8b28759694a4a6a7a07317219536469a62868b284eb2a8a96913122a304b4a7a5351355d0f0c504e9ca29a515150b0b5629a584bc9a539462a1a7082f2ca96555ca694547414d28a559295a44a4a290d5943142c2534d118b34c2bab094d314e11453ad672542745e8bf8574c159cc518d2d223a4344e9b218abf8729450c549486b0617921a68898846a1a6cb224d860cb398a1541834a4a691d14d434c51cceb2fd3f))
(br 93
(k 9 16 0x1b2394a103855f39413a4555f21e6a82f9611de61c879b256811d204469b211530ce1284274204469ca1120eeb09aa23a6c95a97850a421413644e8bd1c20de20e454b48495695855f0d543cad0e13bc13a708d526c18a4d8455690a27086a89b16523a6296a09b3554109b04dad21365098a08126e759b29283145a8e511d2824eac21692844da8a4dc5150d30d2f0508474a1132274c530c1324c4c526d21174141394a108a93110d284d91aa4d826cd50990b2932c183e96113c459b25688e90d0b53646084fcaf9c27284197f0af30e2ee2bd5d57c1f457a7e628d58fe61d4d25255c6a85e49b8d55a423abbabaaf86c8d51d69f8af2b5670468b53646a89891d3152108a88e96a394c308693621a534434e1284569b208b13a0be55cb526cd51392d209b4759512930e6188694d0c59615a44fd5f4757914d2c22522ac6a85c4909aa4a49b18358569494c54bc790b3969534a08c192f2ce948b089f9494a44956515d2d2a68758c30832bc2bd3f59c4c49491d484534868bd8bc96962c86a3a1861365a8585810fd5a5254a52f3144a4b294d0af59c5e89498269812125c8320e1066095e282183395250514972ba928515834fc790fd2249b354950a0a7e304282408990b089d2f49498a0ad22c4a88387b274d52bc0ef22c9915d2425152930c274448449fa53415a6aa8a28a29a7e89d43430c5a85dca116a2ce57d69575153840ad51429a8792f27e869b22742ca4fcafa52534b096931457c5750712f2be8a8594ae9b25a45a5454fcd526ce9)
(br 63
(br 213
(k 9 14 0x9b97e16913d312504b8ac211d31620c79107395656bc282b2b2e9781bb6bc9faba10d34c6c8bf186a69d21af5748e94d4842725750d23a89aee09eb5e30c748978e95e47da8a2420e55e5451215b42eea2ad2a686248e9455a4314a2ae225e18689acaa882ca8eaa21c247545121169179544495a54bc2f2688e921a8985e4869d61cc6197ea6ac2bf88683948ead2274495074f45a475a4211d5a48393f08691d6b437d3d3acbf11d15141c9f88e89e91d2144a49bb1a0bd16a928e10e116a8eac2b4a5eaf8868728fd4a4a68869255844949b84f4851256352929a29a2822f4a6a4a475615a45a4bb89eac25945a54d4844345953f05cada2da6150d1faa094d4e42b4748839a234c1d641dcf2fc2825a4c30a690762c8e9b229a41cd14bc5a4364a69292e2928a68eb0792b4709d65349916947483af21a22d2619f6bf81c23c89517e6882fceb0a1384d94fd450a09953166954d2ee1653148e8bf2ee34a66cbb9690d1504af6bc4744e5af28211d2825c92941c05ab02949c76356911d1257cd7757c2bc2d2928fd29a8e85089d09d21a4a8e93853f57567)
(k 9 12 0x11520eb288a8c55a42c2524e513d1ca5848eaa29792714910d2d24dd4d05f93f604b497b5857710d0e14545a5a3544bda7a23a5a52118b5a48a9ca23a2f49baa24fd2f08a9075ecb488a96121aa8a2610721a4555127e5fabec596529a5849f95f0fb12f27ab0b5e19335eb48c5a2a5345452f23c0e54c4bb9150e5534c32fc384394628e1226a683144c986385154dd570535a72d2e181255853d5a45952122a2c2322614d298d6bcc5a9abd862c5f35e13a3952f04e8e530cbf55c584654bc8caabe5050d4fd670c555cd94bc9e9ca5749297209d4bc9098a2e88b1ca5689d1a613d38413a50a3a6c89e1153842ae59d3134c594c525422aab8b29710d918a455574bc2ca909134c5572921864bd515fc1c35452f0a88e570d070bd186a893d2ba7091d4555f68c5fcb397230c89abe1ca5452f0e11722be284d91652ce574af98a7586457f2ce2ae2ae504d92a297a622a227423a3c9423a41675749cabe628a895d0a2a3a899a2838b20eb13c4f4899a61672264c8b531420cd108312f3141068a9a2d18544574a892a629f642861843d5d6ec2f4af91d484b383a55d32a5fc1d2aea1a475135dd97))
(br 193
(k 9 15 0xbc9bd574a68ef8688c365c37a8398568d97574b094d43c0e553477d6537c57a6e49c06ca9a29ab0b2216637ce0ad2ef8728caaa2fb86a94d61c22aa894965d2f1850e533231664d4d5a4322c68db9935342bd150d89256dcc9ad2a2851486aca58466569068d4d16545483a1ee792710d2f26545b4b28b2972384434af3ec29a6c9bec9aa2bf815e6a843579385150d52f6384384bfb6eb485a46889770c36468b6e61c2d2c69a55fc179364688e5514bd8398eb61dcf53426253587575670344d503a4995950d544b38b6892ad259c0babc8df59545049470ad25585b4b39b23450d0d11c2a2a9a0de9813a45f8948d55b417e4298d59d875753f0b08a2ae261d2f0e90c35a5370b0aba0952bcd12f40e52d287aba5252904e8af14d2ba6f98a07937c578869526884a8b6887927574b093a12a5a4434a12a4c33840e13541cab0937535690708e530c4341c2b494d11a729a20d11be4956922a6aa8a1893269b89b90d0b893a2a4e130c21a6a8e13ec4f4868b096d21a8794d14d48411aa69715141aa3953d28a5b45849ba9ab49a2a8afe09d2da6a8344d559462c5a5610b49876bc77886a1e6a8878ef10d2bce15743f415e688fb3554905f9ca2425749c89c9691a4c505f8e924262ae22c24dc6890d2f4394578d108a939274c53854d5dc37c578eb26213a3949c98627261ce1075b0e2bc6faba1ca2d23957f06a93a3958b0e51a215d1ecd52bd4559c2f)
(k 9 13 0x4c5570e92ca05b4b89652e52155dbb226bf96703446a85ca824ba0e1b234515098ada30e628d11cab6b12322de985262bc8c29315b59506a89e1aa3444a4c51e57155c23aca96d0fb1a2b89415442822a24858525c5150722a09b2d4929413642a472855d9145425cbd98741cd101cc971d626d872a20b355ca8a6e62aca97820e3ad7157430ca08344c39414bc8993d594484c99135757b06a8898e934a8a9855c4136749210a2af2344c3a5e44d655fc262b69651d626c2e44da4204db2a5c4b29451ca5a88694527a68a5e04c88b13686a6208b136868d513a8aa26aba1e27a1f69786c8ae9390fd4bcc57643944bcc523a265571fa132909721212ba578b92141aa97936089b1aa895d12f226ab96609087930cfd25e75b0a27a30e4a4c6ace44c3f49e81a29793d61d1d5444bc74a728385a89530e09e66455cae93961c55cc38a8a5e2ba55d1368c2d1130af2ba6a8a895d384574b295147485187116274354af1514bc9b4555f))))))))
(br 244
(br 142
(br 123
(k 9 15 0xb09451871a5574a2a9abb85349b08b61c22cd955c5a4644a0ac662c5a57b06aa823565e5695dc25c644b497b574a0ace1aa3846945a4fb3142d2c38a08991f65a5a52fc0fa6a8c11871950d95a55d0e315d07d5a4d5504b49453546098b3ec9f0c5ad2282264244fb694bf5dd4d17b15b28a5745e44f8d917eb4aee2f63643546cad218a2fc5c8d95156749430423cb50d2b16928a1364709690893545c8c104d9b23045c93206ca622f8c12d5870b50c4951224fb15d1365a4d92fd576bc2d2a28614b4abac481aad7aba5043125ecd561561062ac251422c6ac7b35428ac88a2a82d3a9a1821aa305a51721b20953048a8f222a304b561c4a4304b90c48f6161224ad13e02258b2f2ca98977c1b22d4896bc9b3556955cdf06656749459d4d1630a28d9182b3a9a0ae9453546c99559d25644ab8356b397753417917e6a86ed793645e4c55dc24428a305a53123d9991456cd674944943045ea5214227c27c8308b2fc316ef85e4df6bc9b355575a53f0d79be0df6bcdb8a29b2c887182f4609c63146aaa2c38a699306cac6182b0b5e65c0d54555105c4d511ed78a753587037c928beef89291e61c062891704449366f84b94d495af5a57b0d53361aa364354892623168a841982c38608d901126949b62d9508306c9be3ec3648926daf0609f622c8f3556955d2f)
(br 151
(k 9 16 0x22ab6971354136c39b2ab836494aae5246aa421153443ed8b0fb355510d2aa258c9f8b0ad22a22bcb193f18b5a4732862f62f6db93f1512c64fd5f13f59d9116703445aac2d78b28a69215857f0a29b22fce3ac62c61b29f8688d9515676442ce5fcc592a25cc50c517e2b4d9514bf9672f662c5a98a18a2d4e1172b0ad2151584594a8a0e1675953f0928b5584315295a55f6ac594595911210ab5455f65c7f0ab252584304b08d5a52628364434c52644a48698606aa86b193f09b55ca496ac38a29612c616a6a8c105146f2b45086a90d26cd96444a4a28a29b230458432ad5a8a195204af9872c29498a17b31655c9b2ce04daf692987314d55a4bb15728a2ae5fda50568b918a9890722a1fa2e53f0989153643648a95124262b4a21a15a21462a7e2a28384a9823168a8f213f1951155b5510ca9b2abb16434a103650d252ab89fa925ab0e2fe65c534a29be29a316a8b0e0d5a9ab38a8afe9fb2230e28a584514b0b56bf8a683d93f1bea2ace31a58432a94b0e1be3658b55d6929c10a5c55114d28a3120991b23045b48961d4d166a882caa88b561d3f06a96a2ca1f62d5893042f25a8a6a4a6cad2bf86246c870d8715eb4a9a31a189454608d961cb4a7e0b32b45345e5693654559c594265150624fb30e6085a9b2b48674bc96761c24ac68b49872158b0c3ada2743657968d3f57c182454c2b4613f30a3057f1c736e365a3644655690c2982454b29690c1179454b4aa231a364da9695358758ce3)
(br 137
(k 6 10 0x35e2d25157f0d11825a4e3534ad846456d79514c3afe14d6ac29a5987b29cdf59c1fc1451aad7af2ad8a70c11652fead99761c56c2e4a75a55704eaa230aab855c2750762c5dcc2969584544abb2e3f8b0ab638d5f)
(br 144
(k 7 11 0x3646ab221aab482a260a86594c12d2b09c62edaf0585772d271afe938644c3a9a07f5343145d92e534c4aba608a69a27195ed781fcfb30e322695455dc3654d38cb4afe0eb29ad58514852c2539beb383f84c4a697761c4a4b0ad2538bb55c3ac17e6c8b2961344628b0ad218a364eb22a3f8315672ed5f)
(br 158
(k 7 13 0xd78ad85395b61c56d695fc18253997181129654a69892cabf94e2fead8bb61c1829482ecd55856955c038d255a57b2c656c584ab97ed780c12d2b0b2261d5b12530a2b6c3892ad271afe938c38b498918116129ab49150d1514af6bc29a6c95b1572d2c3afe2d22d2d58a2969356539beb38a88d59872ae585691630304d5b16929992c2b48b0aa255df30928df2c2b4ace1512c620ed58fe56c584e32fd5f)
(k 9 15 0x5a47e94520c344508fe1695746884b9aa7183f892987282419760628a69a2a28fe2d22325a54556c534305690579a2a29c6bf8618c10c52d2ae91557c172275ab09d182539be08f1066288a9a2083314bb169182574b09c629aad8c38c89192d2b09771a7191494d95147f0644d29852d24b8b3514e30c39696955b5fc2524959d1910c120e182bbb4e2f2a1aba454b0abe15d0b0972b4b560b29562e45a52921431460ac2539be14529a1856acfd36405089d365ab1fc71b9e0c50f6304a70a76ac51461cc51823455b0b518a304bb1c637829a5d8b4a8a69c5a5255e4b8ab629cc51c615b17638c970bb1c6ae9aa08b28a20ca715d38c30aa097156cb28b68bb0ae29c71af26c90a0bb14ea682d2af8419b269468b562ec53a4a14e0aeb4e6c8c138cfd5dd3f1e41512c25a55f14d5dc2d25857f02d4c55a57713f1d641d5f6ac7f0584a2ad2bf9770b49635fc2d2a6aee9f94e01cc895dc9f96a24a1695dd4d36414d5fd3f14929a585772be609c606ca4a718b515d2d2948b4977514364608bfad217f22c574b561cd51272ee182afac2ad861d57045aae4945a54d4fc5a42d245a7e302454ab8c5ad23fba61be4fc5a43155d0464eb31545083b4e28a9288c969534d91fdab0d29291723553f17f0c6a32625af34eabab6061c9d2d26c8c105756930461ca096936491534b09c6b38514514c59695353f0535674fc1632d4d112529a6c8fee9837d670a296521abf8a697f59d3f05a9a227e29a5157f1252d2af85fc39a0e494a6ace6c8fed5829aa29b217f1125a8938bca7e59c8b3555b0fb08a8e65a82546a9221aab48b48732d4c105fc9f94e5044ca9a2ca5744fcae96957d25364e3644bf))))))
(br 160
(br 146
(k 8 14 0x18557cc18afaf6177048ace6f89ea6ebd8a68b09eebb95b06a8d12bd676bc3163dcc18b0b6ebd8a6ace97b7a25e5dc68d5f5b42b65dcd517a2ee1a32f69eabe72972b481ad57d8d2ce6c862d6d2ee2be60cbb94d634e50354c5b06a68dbab657c16a578bb94d1a55b491172b3ad29f8c69971831835dc665675842ced78625a70af1696dd834fccbab60c497e5edad18932eb3abe9c8b48b485fa4e4bc60c979a75357b0c197e1a560d691d2077b1666583322b0aee0ad1b29f97756c1a630ce9056dad2b4a69a230a5a4568b93641765682b46cb061b2d3820cbf27ebb9222e4d559d45)
(k 9 16 0x20e708b09075a40fa409b21a65a4a88575651072d25a9b25ea7a07958497967083ace34e60d612b6408598306b0a32408ad9b219159460d6113f56c7d6345dd5b1ee544b3b4e20427e588f72ce3063bc6ca5e3e859d8520e49c7d93ab682ee879761a73069f96710f5dd5b2b434a5789d2449516a1832bc5face17632e5a9d227e2cc2cc2e4166bbac24ab0613f0b941c59b062ee274bb0e0aee5845cab674a1e16720ed78df0c48b330e5dd5b43d13574514b38bf16916961c1075dc9d04e8c2579d21071222bc59b0697a1e0b39775ec312b39772455d057ace34ebba7204eb4ab38ad515135340b6ad25a8d941c939510b69692bc1975755b29a5a47d1832b65ca1e9e9aa2be41c166b0857456965584b127241ca685dd450c286bcb35dd6143c8392ac185842e42e4d541c65cc382e58729d4329a87a7a10715f2f665c7f107166c18cb94e87a5e3dce50af8ea2b65dc5d82bd5d12f58c574b6a7ec19aa0b33541422ccd5058c59a52514a69862d2224599aa4ab061452ca698d93a417a7285e8c3594a69451aa97829a619ca364142578b33553d43c1426a81aac1a8a4a8b68c196d2cea29628c9fa0b29d21862fd6102bd8330c688bf535771ab1a22fc5cace29a978bb82bcc307e8915dc17257ace6ab5e0579873555b0699d2bba1e074aee7e94357d5d02f2c3ab68795f5442ba0d52bd676bc1d244d770d561d0f25e1caafa720b39622e42cea28b53a47b9a60a8b561ab534a9172a28c494d31a729a21d21222d4ae9ee0af57583057b061727b8e956c1a52da9c922142624fd59cd54fd0d))
(br 166
(br 106
(k 9 16 0x3dc3a50f0795141e41e4508a28879213a49c8c2292352bbb4a644b09d2ca890ad23eaba03cb065087b8692da60817b584bb92a2f25a4ad1e5450bb8f24640d26085dc7d1e5694852501ed832b6509be0ad08522a3487b8fab481773dd692b44a91951429259cc4b0e2ce8c81f5955a5213442ae13f3a55d090afe17b2aec5a5e9297630e4947d9872744b8d94bc3a53f1452d24dcc384e8df4bc2f0749694fcae851490afe2d29fa4a5db0615d3f4a28c39572fc55d3d0bf9b2514e956c55c978728d90ab8f2225150288796549ea42c382ee1f57b0e90f2224c5aae8a86acbd8f23a54508b17b2ae929b21b22544e879485910c50c1a8abd83659555cbb825e3c95a22515242b49ee4d8a88fd1b213a1d25a41f4f7574688c18ad8f209d26cf737d150950bb9d2ae8df43c255193840c155d8928a2ee2ae698644b4ace5790f16730645aba05688512ab48b3a42514af3441695fca295d2cec18ab94556c5e4b49ee6fa260bb22c6f85ecb6921524177455a75e5871490e79572f6d3af29b8ad8df0ca8df1f6c187d9c61d2adb0e057ab6ae97b2ae9b94217b2b65dd1528a2b62f2524f725e3a4386c69a74842da9c95124286b0e1be87b722b6242c686a521087ab659d391f44543128989543c5252137c928435392927db4a0bf1a23ec7ba2a3f424aae9510bd15a2747ba2a51415d2b4bb2a22ba4e8f2bc826cb08e104d97656c8b5747d85ed2113f574c4a4a74816d454a298d5e48b1be13f62525365910494d1afe1b29790f0d1a4a9f84b8bd1121f4624979360950f2b393721e3d85ec184848793f57448415ac1a5e625252ec2bc9f8226b395e4bc9f9a23ec2fc9092f494e31672ee167654c398b068a5e4d84faee8a8c386887d6552127e0d294362cbdb2a09b4bcc680bec5ada9fb061674fc578bf5dc2ee62daf1674fd89494f75a491)
(br 112
(k 8 14 0xbbaf218a978e9514898a895d15b61c574544ae8e9614a115115161c59cab9f62ee5c55d6941b2c282cec18b397f69cbbaf212f5e4d9515914341452545a513315190bb1c63dd7b2b6d795718b61c5a4c883c9b2b38c5837d8b1cabc8bcab658c5e4c390f5ec142aeaced38bd96705a5674bc9e9b22f658cc313730e62cb385098b1d2365912d2aeb5a26e21ac38bd9572ce13d30c9d1792c659cbd18b215910c39af38c18ad79674dd691134658906face2c61915e4c3ace9782f287919314244d11671c66ca7e2d235ead9674dd8303dd695742ba3446192a28a748ae9ee578c3a7e1d244d0f5dd15)
(k 9 16 0x2ba2ba55d250e91523288989b9393146994211324ad495b0578915744948aaf22a4d31793441a5434850d297e8a82dad295d10a2da5749d26c2fc55cf7245253659118b26e12f3640af1a52f1228a93d13f1ee454454af38c65492a6eda8346c18d1ada6541ab245211cac4a4ab0ad216115ab3862cd90c5125364912fc24462462ac2908aba268c86c8c50c12ecc195b07e86a5792e259551435870fd1250d79776041bd794557b01a237af2595150d9435514dc0bbb2a628e55146550d06a551435870604e522a3f5570ada2a3f5510d91caa2a6e0e3454728c50b2aa28684547eaae1fa3954517f10d1caab95b54537195b901672ec4b9211213acc50bfb0a312ca8e53650d1c6c382ee749132f659c72aba2e262469aae17945486aa29b9420489c6608869862f42ce4bcbba8a2a28698a1fa0fd122364e345425e3ac9098a27a15d2ee5fb5e5c4bf8b2a5e6ca1ac3856cbf98a165364b88ad8953150d43c59c21ac497155c2e274967226ae8b295b0d918a60d715145fcae95b545376944c4d48d91213f4a285442b44887961da52a209161c85594ae8ae979514d90a8a8a68a1a0d493a484ae982514688a28c0aca5ec32abd9a555cae9b292b221212747e8484fd24a4881fc538b3989255153441c69091317e5e854490ac232a9b8b391327e0bf244d10c32545dd21514c546499)))
(br 148
(br 175
(k 8 12 0x4bc30c64491594ae86296541ce90c3a7e575670c530a13f2d2628e31beb2a5e16a31aae83f8bb595213f4172384c292a16634c60aca15d2d2b28aeb0a5e8608bd0c15b42d2688fa20e7096a2d2614ad8b33953d0386d3aba2ba9c95765c18a758aea7ed589c9850d14fce303f5672c23a53f56d0d0c29d218531a609974f4182c08d596ab38316634b94f431a5a8fd0ba182394bd4bc2ec674c68bb6ac6095b59d690ce99731ad68c097b31a182cbace9c87199712f322b497755c3225f82d58b322748bc85d8e3356c5a5e2d21816ac9115b2e5674fd25)
(br 178
(k 9 17 0xbb8bd4843f4868e5055c6f93f1f55d35443420e6a855d213f45750d6946502ee9090727e6aaba3263acbb9073f455c35462aba8689f92f3947902ba629fa4f5070524fd27a30cc1484b561c30e6285749115a614d518211e1dc26cbb19756c394b68cba6229cd7ac62b66f9214f435eb19fac396a1ca18253814e599fa6f829c599ca618a287e8989574f5631572b66f8a2af2484b56e42f43f4748c13143a4908951826a84bc7e895091242304e93140e52455d1be6a8a20c112a538c515d1fa2f4989d25ab4a8787e83050758cad87595b55c5dc31665c1825dce927ad7a4a5a8bb86aa0e32e62d576955d4dc1be18637d5b0d31be32adb834c61aeec5aae7e8bba420908fa4f45683e83e92e2b4b509715a3c9aa3f545644097a866aa4a1131832fe9793f1a2628344b549455ce52b425e60cc8a4a5e841d3f0839aac38839255dc187326bc95b3166a8e555d5d13725e28a5eca1afe19d1824958b1a5366bf98755d3d0d514560c5fc838b926e3022e5574f45fc1822e58b326aba5e1b755d213f56916302e4609627e8e555c12e6a8c5056c975fcab95a1672c4fd51519)
(br 202
(k 8 14 0x2c25a4ab90a0ad4942b6928f2b3892a7a4842649510d27a494599310b316a879d2394d304ea4a254494869d215b28a5745750f60cab8b0a5e729860a295a9287289c96a8693d3441832ce5b55b0950cb95b1445a9d259c5a45dcbd9634dcc3a42ae9fa0c1ad24e55b4942421a55dd39574b0a1a2e257443cae85fce9226adb4a59c59c7ea3235e43c3f4cea7e0c18bb3f5674bd69514c502f2ab9614e425d2143407baae56d693945a5394949e82d25aaae2d24f44b96709737d5b3f456cb485a91909b2747e93d25c5a4ef1912d22b659d192b54515b13f21e2ae3dc9f9bec38fb15b4dc27e224a4858da741d871074dcb505f8ef15e43d7711321ead82923e9d244c5fa0e4fda51af0ceb5e908c185daee8793f0bf41d69574d5)
(k 9 16 0x18a3a4bc8879694bc3f53f0928fd4fc1fa4b835468a4a3f53f6443f43f4b6a4ab4ace0fd46483a922c6b0831a9286bd8d332b3ad22d216d0b55e4d54fc3146349f96917e6aa0ec383a429c8569441c7599361cb4858a7e87aba2fe2da604ae96930eb393706fad2614bc86955d61c1aa2c55d65d0f02c4d55745b45a4d2aba7e86b47ea32a28b69a543416d68cd2ad292a7ead83064847b96d5a5b516915e1d27793f15b43da51f61076bc9f872a1e5a9aaae85fd6313f584b38ab95b2ceb69690e92d259c2bc2d2608af3bd2127e0c516a74a1eae9fa05696d5e421e9c907574c51dd19156c30687aba3ecfd0578913223dc2865696d2d2694b55e416a60d0f5747d9aaa285b55716d58409b95e5b4d52d4186e78e08c19fac39377342fc5088909f8f762c578fa3147db4aaea1a05b4d79ee2fd6955c55cb4ac209d19d1fab499159cada8a17e1af3dc695831832fd6904e8af18274857ace9baba92aee16143c18b574b696a928ab95d43434a609fa2ba2d2a282325a5832c4749213f48698a0e93f49e8b485faba9297a2ba1772b64e8c11f430e5dd5d24a090a6e644c3a7a5a47d13d2feb68bb9912fe59c57569514af09e8b12263dd5d242083a7a3a489aba0572cd211211fab48fa0c9b0eaeada15715ac89695149b15d07d8f2a286fa4227a2c427e59d832b66f8fb3f4b935571))))
(br 178
(br 106
(br 72
(k 8 12 0xb10ae9d213f17ae6a725a8890909a237c484b56e4242ae8449be2425ab4a0bbb829c89fa92272315392a26f97905683eada8a8fd525b909089c860a423eaba0c14e43dd1537da501f4a48e945539149484b561c157575c124a29237cbcb721212ae22cc4aba11560cad9bed286255d28a484225492d5370d11be1be2aeae822d790b6af2688f22f25aa8a2ba635250c105750d3a4c4a2a90b221833229291524209f8a1a5e60c58b7a9289294921e4bca8a2a1792eee093f514ad0a8a2a191242d18a1aee9297a2424dc2f237d834fc41d87083316ab834abc98b60c3069295738d7757569)
(k 9 19 0xd938c56d8305aab62ec9f5fc166255830c196658d3d0bb4850f1ee4fc5249c84b90727e4942b44e4588568c51e49709098a2b47491611558c9b88aa42478aaca89c9491674656d1692724641435a4749392d52524205dc9761d212325a43a5155242d24e4851696347485a4f71213a4484955dc242609152c55d1f427ab48568e927a4842b49e9a2ca807925c4aaee56af20f226eb48b513f22c6456703c8f72423a47d12abbaba12a6fa8a5787e8b513d25e9b892b221b21be2d48927e1b2485250f73223a49795a2f4aea2a4344e52516a0d15dc8a8b52d2908aaca8c893d0d91be2d42d47e9624f5830a8b229789283ecad3220f25aa2a7bada09f95e27cbb0c89d22fe9eab620e1debb86faba2fe574778df56c1fa58a7ec1841c9f9152d22b82252522a5da5e1215a425e3646f92e4fc510792d22ae524ae8a2322408a49912d258a2a7b8fa19148412f5a4c88fa5b425e55c7d9ee568a48d927e574b545456c365831768ca8a4d843c5aa7222a5a4ad9775243646f8b555c16a2ae59cdf1396a4550b513920e578df15b43c7d5740ad56c5a9075fc56d6715b16aaba8a8985a55d1be16944d451694e42cc3f4ae9820df55cbfad2908171305212723c82422aa7a1211f58d0c11b24855d5a5251450971827d8ad9be12163525464b9))
(br 94
(k 8 13 0xd912292aba50c45551069a4a4c48c97212157c6347e9516443f4a88c11ca8cac2048982908182aba429e816acaaae2ae9788c80d96455d55c4b0f75a49112f27257a2a2be16a3dc909190485572bed185f9215dd6924427e34d692e4ad97f2eeb49392f65743057924257a4a71812262a423940d9182aba4234626d514542d290a7a169182ad97b1671670c12d5cf2eeae85a4d91613042e4d355d254dc242545872f21774846504f48a92555c1ee29c1b3654d7b0e4daae909513641574c4ad8ca93d26c494eb364656450d)
(k 9 14 0x1ee62a8a4940c33046892a8a85993f2f220e3ac3acb5204688978f73942d43658d494344729254dc719221c6988a49671b2345450e318b1f6688e56742fc978f71cac6a2a56856da517727ed79372ce1212d4628304d496a9b8b9494304d48d91892d5151caae84d8839ca1b21b218261b0218226ead907154a29312d53d13905dd932fe628618b5454a885aa4a748c294517241d3d0b318630436460a2a4952f019715c3f9a51767598a9b82e4c138d213f428a2a2d498a2f2484a89b21512423f4c51452a21314857f1454f4d91213441d656d4512128a544d90851ca2a28a9a23cb721211fa6289898714331426c4c4912b43947d1312ae514a88c39515fc30e98a7a3285e5452a261c79365a502f2a285fca8aae50d312142ba988bca8a49c4c44c49b28a9e95a6c83645387f514c682cda915b2f2a290a688b96450d0ae84a8af8af574778fa9282d4e92d22d2909193f40e54dcc137c27a57456a6e2e4a28fd059a8a4c48a9ca434c30911156444f4b50494e314e5a98209292138c9104dce32d4619d224a322464b48891f41e48c90d214b93f42cce534c1072725b47d4547282e4792d239455c26c61a8a8a95a1ca17f395694f42f2a285152121472a1a68848459d193f42d2ae96105a4b3575374942ba3f47915d2d441c5995b4dc1ca1e47b95a3f5690ad1fa8ca8a1451e50d314b1)))
(br 184
(k 9 13 0x27a7e90d18a16a3dc30c629d28a83f46284ea1a749131ee16a0ae95f2d5894553d1d4574b49854f4b518a1692d47ea8a15d27a9b9450e9435150c12425141ab3f4b95a5250e32c23f42ba5a98543441c6e58327a3a4b543c2ce7e8b55a54515d28a2ba9b8ad95f2ba86a2a3021a97345caba5145747e8b3a8a2e5694947504b9310852be2be55c9fa4a599a6322274284fd10d28a14530d152d4e906453745422a9e96a434d105695d514524a295d454584ae921169514fd1612be56caea1a62b2a588909190b0aba2d2215850aea1e484b54f4364605311614842863a5a55450d050aae46455c8397e25e574f74541820e3215950fd2e5692c218a57c304e905cb5e7b84e97eaea4a5e817e86921544a483dc578fd58cb48568909691c24287e87eb2a17e4bd6d26d514544340bb1f483060b4a5dcb498a183127305af32e454bb95e90aba09b0b515abc84fce90d7aee64521574bb1691a23ec5a9c60abb224e813697a2a569ee1915b47d9691fa5741f697b1a4fd83514454ad94918726e8388798713737c7d8af43cb1860a6e292c396afa8a485fd0f56c18961c9baba83b9a1be2b665cbfa1e3ec455876e451441d5d09b9276bcbfab6c88579371432b65fc7d2ce2e444c2ced792f454e11831b15fcb3a8ab4a7a2ba1826285a5151690ae976a29211e427eae9572b65a4b502fd7727eae85aab655c9d26c574b095b23228ab495e15a4f46084b969484b9494d5)
(br 112
(k 8 13 0x2ba4349e84f5615fc2d2da8c34555128a21e27a898f75757b08aaba0b338c6f93f1eea2ace2ce6bcc38ef074b0e514b099743c5e4748f715d28ab3a7e0b3b62a293d5fd5b09e9694f4b0b2221a5850f56c4342d261872ada8a8b196d2d25853d5444f5491192fe43cd393f0569a23bc21a7595b22a61b62167464fb5142d20e94fd074549382e474a62354a29610d54e50f575830ae8749673f48aa720d29faaea621faa488c96916243456cb69632d259cc302d4d29d287aba0af59c749f63dd455dc0b51a271874aa25751521a12a2d472819d5ed375a5154f55f0899aa3f42b67ea6206f9b22625aa269e860c2ae428a944d5116115f5753d4348c838c2262c4b49aaad8b48d555d3903a5a7274ab86ab225a45eaa20e96ad5d1371be26e30eb3aba30ead868d2f0d537cc3aae04aaceae96d0d1a6e38d6957d3d45589)
(br 196
(k 9 15 0x4640b3983694af2beaea427e82b4b4a722ae5a462aba0c56944bd69169614aeaa28a8ab82e413155cbf2d5794e4b08615792c2a8a1a27e34a13760cb3ad2ad8b486ad694fc7e97b242b08b38695375dc2fc3142e4c192a3dc7495ed78bb9de0b35a53f16732eafaba92822a478952bcb484c55716124a5784c972698929150ad96761c928c2967575a50e515d4946515d0afb163569ba4ab4856c9b2d23ac57cb48aa5a9b216a26e2bc5cad268a7a17f2ec4f55b08c8b689d16a8a92517f4f55b2fc9e9215a486949086aa2b086f92110727ecaaba24e61c6f8ae87e9692c474a7ead86f8ae9494fc49cbf8ae95b4fcbf27ab6b0605aaae8a88a85a91527daf08937c5a53f3dc57422a90a92121574a89d248458a7259cb489e8b2464484e965412a9085a53d21a6887e93d1214347b916242928d20a496a1be7e9623dd6d2bc21a2da5a4868b556d392922b61875b41beb6ad2aba7a35e32e60d0f12126e43cb51691ab1572cead8ba2b4df57513089aba2d21be60a4215a2f25a55b2ba1632f2c89695441d2b18ca8fb27e5aa928a830659c5e96d5a55b1a50748bf5dcbd9674dc60cb3b220df60c56d67242b4aba92922113574b690d0729375a42ba87856d0f2ceb49be9e91909709b9a527eae9390b3ab60df60d5d5a4910df365252e4d5)
(k 9 15 0xab9632ba21e1794bcaeaae58d152ce2a28388a8b3861497584b4a8a04ba2a979072c230a41d7f54459d5d0b69795442fea2ac65741fa2754559d3f17903c91925d612d21fa5b48a8af09b9be4daa22c6454b497752465c15ed790f5dc37d675742f60c2f25a55713f5845444bc2c4b3a7eb4b6e12f5a45a55727e25c5a919515612ba5458b04489727e5c88a92124a48906524544b195d2ce14529257577092a4e59d691254fc971510ad59caea2a579c602ee90aba55ca2b5e2256904956916959c584242ae92528a57aeed792f25c17962d570bc95d55dcf0b4ace5745a4bc848906abb5e1912c6a882c48316908115ac8936aba5e8a8a885dd610d2af2abad29f9ee22a0792b5451451574549117f1694fc9b16930641c2ce2c5692bc458d29694fc1215a47d43d5d1691452ba0815149c95a2249108393e12158cab9494bc9b2d45a418a3c91913f07923257acea281794fc97ad24889f92f26d57494bb05b5692ae575671de3225446342ce56a8a3f5195fc0df4656117730e0b3916d297e4181fa8ca8a434544aea2a1675a525314232b09510464ad514a89395e459cae92730eb495e1774648a93d525af0dca8a5740b52f44e9912ba4d8644b3a2a494912fc24ab49911451fa8c9622da644f74fc2fe5dcbca8a21a09722c59962c18ae85a9771a5575452a27485fcb6ac29e82d28a857aba9c93d17f5151343d5b)))))))))
(br 235
(br 123
(k 9 16 0xd2aba1cc575610bda9a5858b5dc5c4bb82ca9888691505b4c55162cb889894d2eebcb0e0a6b0eb29710a6af6bbb22ab85a55b2f62f6258730c61aa278b48d511d3045f10d23a0a4969344aeaf62823eda553428ab095b2ba17b20c49cbd8beb4a4a16920c344ed8be9caee2d25345349b0e614d5143ed5d73c1694754d2c2b18524c5a9a5857b17104497126c45b4a3465748a93126c3988b5e40a68be869a2494830a68ad20c29a6c93622c99644304b09510b89aa4a4a691d6956955c2c2495712822c28e88e9829397ed786292929a1155958b022c39b16b497b0b2b16c3a3a1915e422a5357930e115252c59875a59508a93622c45424a4556972cc9af214e19326c5f61cbdacaef8b29792e20b292529abcb16c88b082248b136c5862c112c59222d49b03d98a39a3ab4b5e6f8c18c98ab95d2d2474494c56957709c94d60c8e8830cdaae5842ae8e9be4db5e1252d2c18b499316964432666d7949c64c55d792ba585a55dc3220e62ec4d932524b4b0658c15726d7964daf17c2ca5c4aeb0634abb96305348d434568594b8aae58cbb9aa048a2a2d4577341a55dcc1a1a4c91d64413622d5718309b106bba4ab497e9f81253554d27ab48c382a2c294d61d650645df53449425d416bd610b2a4a1415149485145348e9366545f37ddf0a693614d26d8b25222a534a761c08937ca09360e68d926cdf16529a62d790b9494a08be16529abc92528247b5eb4af6068b2261d4d0bc9b2151644c297961c514b0ad28e861d7b19932ab48daa9a5151558c66c0535b962d652f2a88304435310e34556511530a5357129d8704c48aaf2ca84348ab4a61429a304a761d650c997b3464549b1c2b8b22058837d8b30e4d9aa8a862d950ca92962cb8b4a61d2506092506ab4aca94d62c62c53b0e1aa5859b4756955d2f)
(br 113
(k 9 17 0x28a048aa2a68515615dcb1a6e29a5156702446093241845498b1639aae29a18b16c494830e6ab88e8b30b0a3a60a4e18356ca088e8b52825a56124a68892961354970b896556cc10ad87da8a9c825c569a250420cfb534b0ace2a23f4a28929120a6aca59d452a256cb1a2a14d5dcc14dcaf6bc09c9292d22dab6c384a4a689924461c304b512128a634b09a28e92e17b53461c29a4892e4c861d65187385b70c114d3651d1bc05b5345c87361cbf1392d208a93963458cc3a425a4d11f6a6837873035519344971f6a295e05149496ac594d1cc56c8a854469b2aa69291690d11b234c5704b62c4caca44cb88454264731a6b294d2e27091eab81cc264672fc514b488901f5791a239a2a2ca534c12bd375fc1fa908ca890aca9294d1250970af494b117e2c21fa274a6aae24a5348ead290aee2ae1fa908b49572f292a6e7784956917123a614db87e82ca98b225e4c2a3a30a5e51561d630c89695941215344555159422a2e268aa2057a2ada91d24aa6ad2c38594ca9fa2ca15ea6a2a1156445a4daaca5351d58d7f0c8a3a1456547d9416dc2ecc68265152cd870cd90657ace0c3ad26154d04558b5a4c28262455a52a2c5af2ca8c28d28a88c15a58b08f08311e08a932dd86094d0732146cd8d62ca717c0c6a2a4958b244b3346c3aca08f0d91cc990c117641ae2aba5e22a5141953650d23ac8830a2a24c5653650d167091594b88a894d385150a6ace0d9594b3a5e8eb0e1614a4a285e54545417f4bd45474262b291d2e2074a2ab2a92c385fd6725eb496a17159c5fc5356761c5356914d12f12a8a8a681bd7f2ce97a3a29a2c50d644d11450c8a8a7e85f87eb06584ad83854518714d354fd59d0d19d0bf5351d5042fc2fd5b2e2016c776ec2ae5a5bb2fd911653a5770584a695e2cc5fb22060b4ab0a5e2e2644595693a57f02bc748b15356903e8b35a4bc9711a526418caf56d834953f)
(br 83
(k 9 14 0xa692512124a534a0aba58c614a6ac2bd8929fa574a697b30e90862c62d7b30eb297144c16962cbd85a52961d654f42d21d6bdb2a22c4d8b92f2c597b30eb2bbeab8b494d11d1d6514708ae8b296955c31472a9a398ae9571ec8505a4c5574a68a68e628a1835148b3acb10bcaba51424a6558305ca4ac58c50c1475695856718311e0bf41d8705a5a34849e85e9b2274a693623a458d18b0b369e97e23d570d1a7a2e264d2103f45a51d262b2845b0e8e8fd262b894d4855714532a29ac996360cdf5fc4948e921029a2c4a2ad2c18a688e94d584b2a42bbb6e060aee1ed2505859b5fcbda7a0fd5949491d29a90aae778b294109c92143567534a495111d29a2825c9295a419522a5357b115385512c6b88a888e9496645c8b18c14a41b290a1ab2b0e2d2166b28b2ac6169534a288a93219b31661d4d3142c2a69454756737c2d25ec31ab3a9acd8b498b1692f68e8b49314a595169086b26bc8305790a68c15e46cd2532ab4b1611568cd9af63264c4598bc8694e09a3365314341fa6cd690e54c52961d650514365154dc2ca8694522ac8b2611529a9b99168c37a664b4b1a5459b179176c3ae2aba5e04a486aca0fd2e45b2cca88e51076f55d5ec5144f4c1a0e141185514b127a7eac6cb8a691511529ab485c53d29a286272534b314d41d7b5744849e84e55d4a4a6897a1ab286449e9fa50c9794d58d870544b0ae20b090d15de70e518261ca8b2eb2861d0d28aa6a5e22a2c286a4217b30e58d651452c29494d4f4594b88b0963534171314eb515835fc1d60c51ca13966ca89892928a17a9091304f2c5710b327a1d64545e4dc9510991e5871ca6c8589a698a1a12f1cab482cce54c47589886958b346644bfad29ea52515650c5030e54499594b89793645fcc54354d55d0f)
(br 43
(br 173
(k 8 14 0x55c2d22fd870a2b2a534694ca95e058db15149cb225a5b730eb385a4a8ae219130e3952917930e869615941a237669a1a25254587655575fc31434c1dc4198a3448508eb4adc84754509d16a9484189b34424a2d49b1066a97e125314274d51251fa43426c579295fc928fd25c778bc969574d560c644a08708929aad28504974656725446428a434d11450fd2ba9490d2e26285a58d1fa434ae9aac185752522a2d2504fd0fd0fd28a4ba32b384348a9a63442d45fc8392e3bcae9aac89621fa2722d4a28629fa2e2aea4a0489aab29714542f25458728230666cb3aba869d29f88993d04491523ce90892e417f30e4787722c2525d8b09164a8515951155e4a695d30e7489c94d0c39164ea266287785892e1d25a85c59730ea08b19712720b1272534448ee1124790761c33634c8f55d5d3545fcb0815d1f48f22c4189b08f1368696218a2fe86825c4dafebca262fe5853d3450f)
(br 193
(k 8 12 0x545650ca9aa4a55d2c60bcaba534b1a0e1394e4bca0e64d5d10758d9743c1fa534b09be2bcb1a6e49c6948c82454d0c520eaeb0eb381074dd651fa22a9eac6137595691651a324ab487d8c8ac2b1a9a0c8a525c4b492e2e25a45c4bc86889b2bcb1aca8a85c5bd1256dc5e46456773cb1a9aa28b09070a2b26b887286f8fb3545e887a1a1d27eaca2c65a4c99b7535515fc2fe5356312529ab486f92520eb289294d28a4340faa69412ccbcac6779dea68599fa435652ba6a82d5652c646428a68d4d2bab498a5885e5630bca9a4956906f5792d2a68bca52322b8aba0b9364494b49453142ba2ba4092215d2448a95e0ef26cb50b910d26cd9355653a418d5950d0688e65583555d17a2a28697210d2cc13a5c4c51cceb16914d21a494911632745745a4aea4a434d912521a5a9365f82f2644d2aca5045a5295743f4b491915d0c56950d53433a8c8fd0bf2c54559d3f)
(k 9 12 0xa917a3e84fc879226a827eae9252445792a74859c74a7e43c0bca8a8e8fa17f59c5e52f384d908eaae58cb398650869cc3a7e2bc574b39714fd8715704e94d1dd7f43c1024aad2748878a695726e77a420949712d22c28eb2a5a89b8b396529ab488387761d790a6b0e58427e61d952e2b4a4a9798a0b197f4fcd5077aae58ca2a0e4c4a68a6a2a4957f3a424abf90f4f41aa4549894d5fd21129125282748b8b0e544abaf2504594929415a48112925c2ae9485a4b2afebc85fcbdad2928a696521a4a5873143164dd692e258c17c86b0e2c25a4b88c9acabf83788394d2d2c3af66ca5e4d8c39151a25052f11543d7b10718721e8a97b0314688e94550f4357f0af20e1071d62f254515654514515151434f57143d63035475ae21d66f48a9075ec0fd1d2c9822ce941d711076556343d5d05444850730aa891561c615415ed2f03a593022cb53a507286b19872c654472a0e2928a8eb5ed0f030e90a524dd491150fb1867e91d074a1e86aa20b51864d83e90d3447d85e50f41d455fd65057870cbd8d16446154125d4559d97)))
(br 93
(k 9 16 0x41820c45956b380e95858b17d27064c9294d0e941c4490627a484449362384a8a105957b14d5dc831861bce91362fa6e01e4a162c5f08a94d3a49e92126c9b8c5861a8a61cad813645af20d55458704a8b149461ad2838618449361d22544d8be9b95ebf8434d90a69b21222bcd52b417132ad29b35a48c98a1aa3046948c98a20e51428a9290d2bc5348c98ac192a1a61060a2a32bc90d26cd52c41322c470a8a8682a2459aa385155e42f243565157534b8aba2e25952508a90d59416aaea525c4a6b0e048971354a2a4ab483652521aa09d29f81455ed6149430eb3af25a4a086c8488953541872649294117c30e729860318be1dc504832445049295e6a95a21a28a35665d3708d434d9045af250461caba4a6a9361575a44a5870409295a525315651152d24c494810d2c22acad1022f8bf8a89572d2c5936b29b20ee20c57841c5845f2442feb095e568bd8bfad261ca8b164dd652c258cab9366a8a88558929aa584474909634a5691652529b98aca88a855c5a4a8b164d88a83b84488117cb52b4d50214a10ab2b45f0a286aad25458b26cd918b17b494169534ab95170c5a58b61c1bc3ba6e62ae29786a860c973144bc28a435790a61bca685745e4815144e8bfa52748b292929a9098a08b15d2a256d97434a69b24d8505772b61872f65dcd541c28a504c3aca0e92f24843f574adb2e418594b494d19730eae98a10d09ca52628489aac38bd9832b6cbb8618a4bcab1dd0f08e8e530c0e92f49b1c22ca384ab0e1121475450b294d49490a6e6c8a68a687094d514e924228a4842bc978e12ac060aca475794bc90a52b48182b2a4253537314ef)
(k 9 15 0xb29952a25dcb889291d32669ca2a4e28a574b18c18e949c2a222ab4858b1a4881d2bca2aa28fd0b127a4d8534d10928fd20ddb32630c5f4dcaf0b4b4a5444a5873261bb6441a6dd987654c9aae36e61c5fb4ebf8578971772fe55d1923a7789490d1451291aa515c10b29713146ab4a429b904749d51457426c46491315290574b51b219c3145988c9b2459366a816c831365c97e1de2824a55d26221a2824a4aea4a1692ba949413f5830c89694a4a08a095d262d28a0a32b392a1712822d2c1886907644fd048ad2504b89fa5752522a0d56450d7042fcb8a4e0d56344a4a09713f5192c45147e8b2971171575251652e28a810669aba3650d3a53f0418b934c2fe869a21062cc2bc8b3541de458b360c14d2ca29a5948b106629415145744e82d4c53f5290b310686822d071661b224483354e9069457997574d50774545fd450c9b2e55c5957f4351312710765cab8ca9875fd3d43c1255c4e930613608f60d3d08b0f62ee5c4833a53722608caaeb084756128a232645575e4c197e1b730e3782d2c398a5e4c995e32a2fcc88b289286548b44cc533634a08b5e4caa268e91eabafe0579aa4d90701bc9120c28a314b0a323548b1070d52c25986a925314989365f83146aa2a16528a949712d4594b89295745c5250d524a435413a53f18732e04e483a524356561c6541bc4d9a2bf864c8397f3a57977c344136c38a29295fd1304eae260cc386f07b1365a84d86a90d16626d87504e90d51652525c44d96a0af172c38578b93546c96150455cd14f48f43c07))))))
(br 123
(k 9 15 0x5e4474bc8e6c388b55d1501364285b0e622d8755d3116112528a09623a3d98a0be6a89297eb488e82f86a9654f42f6aea4a474af30425238c58db916223a4f4aeac2b48c482c525515150bd8909696a55d3042c25c8c5161474bf59c2d46092522a0b28b5474594c54342e4c10bc96535471a2ac3823a6a8e32d42f28e915574594b891d495691651365c45949e91d1cc2f24daba2ba31262d3d23a608b88608c559409926cd94753104f4d52ca6086a85ed890bd2bab2b168ab220d53169e8244d5454315250c10c14944da3ab497eabb5e0b482d8735958b61c30462d150731293224d88b326b4bbe22a0d54549b0989362f84f45951524ac5b221aa5844f48a92562c2c26343548926d1d5a5af02bab4b166982f660d4531255d69262189475611ec28a8ab9e22a0929aab483555d304625152bc1ecc50ab07d98a3da3ad7ace6f803d93611d5148e8f66f8beb48102a2ad28abbe22a24a5056923c22aa8b0e151594a08625870ce8d52c28eaf2494a0ad2d7af60689aa35ea2a2a1be29c3558728a8e94158c0cbb82b2835e4d9aa2c5954544948e82e51d16d2ca2ca4c8c5435310708d55b4bc85e58b18b3545e4c4a1ab2a2ac389498932a314195355151651729281126fb165e4b0a3ad788e81366aa2a18229c6f88b4758b77d6955d2f10d2ba474c482a2dba1ac1963086aa25c41beb29af5743128e94558cb08735651952cab697155c6543645955728a5c870a2a129514b2961312928ae9454756764418d62cb3aae0354589296358b2e2d78aeb0631257432a504b13124891d59d255a53f)
(br 113
(br 159
(k 8 12 0xfd15d494584af96302cd7f49428abfa1add88685a55d495832c4524b088686aa2aab86c8364912cd252fc50460d5d00e6bfb0e57da31ad1872be55d652e2aea2a187574122b2aae0f630a604bf57d253a4346b2868aca655612a2bf9630cab16ab9410caaae5fca48244bf35ec8aae474a4acac3861c17ac4afe60d255a410d10d1ccbf1852da3bb0e01ccbf61d6508a92555d6d68d5f4bc16d504fd0d289d6443129cb0e1a52c2275ab14565541434312594b88ae9c242a2a18533a5fcc38a092a7e92f47567)
(k 9 15 0x94849caf17e908c382ca57aba909fa0689aa2ba5c4b52ca578ae97144d3d1512ba2ba545a50bf2be59c61d2f5951d15f02fc91172b297155c17957cbf306aea4a097921474d505149926e59d7f1872ceaf9a616149cb38c39255fc61c494b097e59d5f364282474d90fb2be2425a9aa4b87795f12f2be5753d0c3afe4bca89672be1af2bd5d3f42be2beb2aba928bf87dabe59c57d5d474c161415e2f430470a269e82bc68860daf2ceaea4215f1ec6998715e2be4f4c144cd50951620ae9672ca6095e2ba2c45e8b39aa5ca42504fd2824a4b28b10ce2422cd87058abe6982ba57cd51f446855d2f4a4c124430e4bc574793545e8d30978bf4a4c12e45fc978af8d795f574c12bd250a297924a5857f17f17eb383557f0fb16a5e56113d4955f1872a258c59c7b1662be364c498297a3ab480908c12d2b297a2d53d18717e86aae30a19555cb18b1a3a5a80a761d634743650d5952f4c455cb38ab9671cc0386c4a4258cfd5749c95e06a82658b594912fd5715718324a624af4ddaf0c8aca2f28e97106a91d645cf0e10d5544355494dc38489889b1a0bf0c14856507b44c7090aabafe0ab9225f83da262ce2448e8e10caaa257513214191244bf0c3aae89b1aaf85943459558c5e457ace57c2ca5e4c10b29825385a4569895e4599a2a883444092216924589091046969244bd0d916a634304c691a4caca16927a689870635875a565385574bd15))
(br 93
(k 9 14 0x1aaaea1a878c3ac6191584b496317930eb2afe0d31aa2f8a28305912d2ae94120c55c644ca9695157f04b90722a3848318724a574354852c22f8c396103555d3043eebc8929954856915d454832bd5f1951872c694925474b8862a52504574569aad585395d34ab28b288e8b4a52594c51412ba6a92a09d494868a28de282b09d212528a3b883045969244579aa58a7eb383847787089face3c8538ef1369085949910d2f4e93642cebf93f0b6a7ec38595512da5750f1611c224294ad262817c4d95e5fc07d21a4d9622ba4949504949116a3b85f28a2d25149b3a53f0245512ba41c7743cd560c145594ab8948a2acab485845a5294755f11d026d812d28ea521652f2aba1ac38b08514992c2b28274b4b1651486a3a0b3a8a4fcabad22da4e4b4b0e94b2a2ca13f58494abe0d28e25e5290bc9a532a94902b4a4a62826d250b2a3a195475691612d2a0a8a2ae32230e2349b09111527e3c94eb2961434d90572ce165454839361dc0be568c3847486b0e2f9365a817c9104856520caf0b2a2a4fc3164a4caabe594abad24da4a051486922418772b44fc225250fd2a25150726d413552f)
(br 83
(k 9 13 0x60c89af63125c4c39bb09e9135a4322898eb5ecc9bbeab8a28458d360c928fdb12ae83988b0f6ab90a0b62ccb10ae93d5048e89e8a0a4a47569585670b29072e2514bf14559c514c383156532a5c55765c41c2d2a29bec1afe09ead22625faae7782bab89632d2a1826d655fc454868c39572fe9085c9632fe55d3d6ec2827e87e9070fd272ae95161ca281d662aca17a5c470aa2bfb062ca2e4d91a6ca93d4c4609690caa1a8a94555d1343c0f670a32644574e123a21a4754108b1572824e4737ec850b2aae49455ca2a3adc832a644d6a529295d12928286ac2092aba524495a760c4948e96512560d7f086aca5c494aae2c2b397e16521abf9872ae2ba28ad58ab95d28a9484948eb22505650ca8caa4a575292cab0ace1fa5749290d60c9517f02e4fd24a454d310d34460b220ca916949412ca2cae987e89295d5845c90d6ad6704e4c518732292862a1aae9490b3a4a2d27ea8ac19629f822c60aae2ae58cb496126c4f4868e524a5c861d692ce58cb089e86faa29ba2a524b090d624e109face1675156313f2feb083f56d27a0bc9a21692cc9f931315e7655574a42fe59c6f93f644ab8ab85a8c54c48aaaeb685b58b544a4b0e24a654316caaa22aeb08655574a45fd455a51d05b55113d58d8732e092b169f93d0c1a7ea296330eb3a82151166394609fb62cc987298b1070831162f2f3aae5252913122a2f2f3a1ac382f2a298b3ee4ddab30ebf84f4c3afe18232a39422c729b2305150c10d918ac39914c55765c18755d310c3aae8a88e9874fd675952f)
(br 63
(k 9 15 0x15113705949ea6e4755114112528275ac297b5e16962c478316b291d244bf55c43c9f8455372ae5f8625611154dca0a5eb182d29b841d7b5847b083956161494908c8a822c28e9165f8b4985169045a0ec5a3a4344bc545574551357c2ae4fcca8aba4a505651151be65455d2504957b5a5414f473c3acb4af655d7959c41ca09570a2ac6262abafe0aeb1237228a2f4cab22b885a8e528aa0ac618a4545c48355d0f1412c6058abae1abe55d6717f2be1455fcafa0e106aba261572a2d1941043c8f2b48b1651812a2af96713155cc515128a62c514a88a29572a2c8a2a68a5ecb84755f27e1b23942f24957f12957c8b0e68386f8bfa4a2c621a5e42f2b09252e2628df5fc8b17f1be1beaf8e675858428abc92134a169515375957f0bcafe71d6311d0b28bcaa28e92541c9f8c593d1410b94a5250b09293146ca3ab4abe97822c2f245a8abfa2615d09936462aca909411452ba928364214c5514314aeac28e8978594b8a8abfb7a18a364ae941614eb0475956dc1955851d24a2c24a5b757c0c53ec7b1d608eb2aae9beef8514c5a3a4a4b8afeb48b19390c59a20f6076459b217936468afe3227d4bf515070d91a223aae8b49a549413a6c8d15053f59dab)
(k 9 14 0x594c495eb19870162e0b22a293d2623bd575fc654b885c54130a1a76557f58c2e26259130e55d5d43c2a261c61c8686a89d4555743c18755d150c541d5f44c1151d6e1aba2f2604aea72b380d14a46a91d6f4c6b2a61d7955c54416a22a688e56242f26a85aa623ad9555ca0ada23a4f41faa8b0a11d27aa8a0e1796545451d4555f05459130ebf830e62bb227283890b0a1a28aabe191604c3ace19161cbc83658716a9884dc2cd87364728645951ca68a2a18a75aaeb2a5e2ca30a5056108f161394a8ad225e3846aa0e435512bac392701ca4f5612ccdf4dc1de41d0f04a50721ec3b9e28a5044a5874bd6315d20e2d258c2d22d26c8eb6dc0c55a47b1d65787d94125d4530e97ace13758c18b1226aaca385691952e2322c68d9734729672c6195354b892ec286f8b287ea52d89712f249569073cc6b4a645652d20df594caac68aa8a22a4347e8434fb1152ca5c4d12f434a87991165394e116911512e2ccdf0c8a2a41c68cbc96d5a4d110d3ecd55457f059cd505fb4e72ada0bf2cc7485a57f17eb286f86a9652d2ca87ea822d292962a28b29695242feb890d11528a3f45fd0d59462ca28a097eb6aa2074886b12e698b6443bc3b8bf50439a314770e906a9291693156d494bf61c3f49c96916934a92aceaea7e21e0af6bd271252821615a5f734624a505af30e9786f82824947b2bc5a48a9bed7a6e1663ac709690af0e11aa7d8df169395650b28e15a4394e79f6a486244b9aa384326624879aa6f82cd652e20e54f486b120bd2da4f44d9aa4b9a2a8afe0af22a9b8bf1de062a6e43cd510f514df05ea2a1aa3853d1155241955fc97a2a5a54534415e3a46fa1eae841ce51fa21e41cd5505630394bd27ab4963073caf6bc0d51ecaf18a6faba0d518a3d82d268b6e1652443d98a598eb515670bd83))))))))))
(br 208
(br 55
(br 162
(br 98
(br 140
(k 8 13 0x2fe5359509fa9a474df059ab60b31e5614941be708bc8bf9a2614bd9ad53426ea6b06594b10a695a17f4fc27423d1d29a15e56ab629ab0a4a2f656cb19830b195b60d3f37c53437c56a3aab97e29a2f208d5fcbd8cf37d6548437c27456a9a0b48ad5ed4d4dc0729bebf98b5945348eaf2aba2619e2b460cfd1320e12b42a45789d1570f256a3a1af27ed59bd39e67d4d5e416640a3a3842bd4d2865682b42bd4d5e5391852fe604fd19d0af59430c57a9a1661fc67a3a0d92d2a68b1384df6fc47447458ac215e2b5430c32ca16920469479474fd0548b137c4c8ad5359517913a37c5e47b1f22c4a685997913a13a7c8b129a618478ad09d0af2149502bc7320413a364578e62ec7b04b91e1ecc31e51d49567)
(br 135
(k 6 9 0x1be0a6af2bf8ad9be1be5c45c57932abfa9ac19622c62ba9c8bf98337d210a72f22ca56c5e5691790b4a9a594df15ad2afe8982cabfad23066f85c5633065fd950ad34e0ad29ab49a55fcc19575e52f)
(br 155
(k 7 12 0x17b37cad2c2494494b09ee1be1e4b49490df0eb4bc7e86c97941c995942fe2bc6c8d16ac37cbf8cfa4a7286f9eebdad205783c9ca3dd7b5e40d5a5e578e51af3dd7b5a4b105ed613643563947b8f2bc932a68050a9abca2a978ae969169534df20e708bc96906349933a5a5952f29796105fd691612b6c691a08d186b38c0ab65849d494f9)
(k 9 14 0x2bc25e4fcb3af24e4b15342ce5b5252f22ae60cb385f8ad5dd5d4a4534928e10bca4a5347ea3a0f959cb294d254132bf9575348e95a16729abf8265672feaba4a14d166b393f37cbf0f91be2ca55ca69329082f24eba637e13f29c3e49c95e30a5e4c36ad670c09652f25c4b0b56bf81b2a69791c2b3b06978132b38d95347084946f92f5e51d3dc2fe13f29c59b7e33c79139167494ab8df2fc2fc579ab0578c359ccf4842fc53855ca72f2b397f04b82bc4ba3a53aced5a5e1c312f6dd6724ec188e8c28d92f2a6850d4d264f766cfb0df2261bb4947b94316141d770c197f37c7e8534468b15fc13edd91d1620bf694b6a9ac186f9ee929074fc0f73e42fc7ba3a92939286938ae8ae92a15e5745ecc32fc29a5786f939385150655072f2ce97f1952f25fd4d44c0b090233c2bcc35e4aea0e0f76742a54d2c26f85ecc32ba15e37c6192a7ea3a37637c1e54d1621950f2598df23415d2cc8d1ed290ce91a7c87b87912a2865ec3c962a695e17f37637d2908f3e42fc3c8bd962a69863665ec102578911b25f8a69b30d5afebd8bb1e423c6f8d93dd1d495670bc858a4aa681cd5e46fa3ab082c58b1cd1665e4b0beea68a68535253942ecf76bc344ca85b4ce9ca3448d162a6a4adbaf611d60d6307f1a20df6cca694334a5ed951833ec0ad29d3f17634ad586cd3f35625253458b7ac198105994d1be578a68b31f272af6928d99e10971c111d2b4a695ed58ca98358c15ad296d4fd7959c15a5794d14d2ca1ab37e29c811bf30661a3abc82147eb567d85e5291f21836f4d5a3a1ab2341ca705bd2c54d4957f4bd69))))
(br 104
(k 9 15 0x2746b2bd674645fccca1a1ca19d2c25349b2da2ae59cc8aae59c6b30656d192744fc454464a69ca08c9324e9bab38a697f2b69b95e05851d60cad93a13a132234cf1411c2c19ca13a1195348d11323250c99374b303065ecbfa9a8c93a0b3a9ab495721e504e51910cf306bf88c89d535152c4df0c19ba1695ec7b870b065786e84daf65f86449d0e509b10213a46af6385832cc17e4e8a909d4548691e0e522a15e2fc504b34357b08d1ba644e12642743e4af17e0b495e70a2a09915257a1a42a5e0b4adaa68e128217e2bc2356d12f384a19ba1521792746e9c28a81795349d1ba255914750708c92a39411a4648f0811f22347b2742f68684790d1612b659d410b6a52c882aebdada59cada324e97e141264b491910a07cada1e5413220c08ea1321d54d59cada324e89391911959ca192a5781b48c9ca0aea527291a11a252c88ad96750456c2bc8eace8c93a598a081bea69cab482ce2feb6a9a4ea32119274f92c52501b246b9a374bd847579059af6949e2cd81ba36486aca5357b1c29b84d8cf0691322c470841ca1a3a3c850d1d3c57916d1252f2b38b691656d296445e460c979de2f2b682f2a692559c37d370dd4bd7b5043844554d17b0e143c8aa5e14d64462cdfaf63bc70a0e50c2f66447ba522f6a084684d962a6a4ab480795349d2c41ca34c4ea4a099534a195e023d4d2ae618f215222c6f89d21c1e4af47413a23c95385671652b605797f27478acea6856d7f55d13464ad)
(br 97
(k 9 14 0x1fa2fe162a695a05391ea68a095b2ba5349d12f434232a684bd4d20e0bface49cbf25e9293a8e85fcb88614aea3a504a104594229c60d41255670b4a3a13aa0a5e7e9b20599be41c9d0284b15fc9e85a48ca9a4e48d12f0bf9634bc5a4aeb06a692a8a8bca1a022c97966b495225e4f4b38978df11e26d69284152b397b2ae58d2f2842a4b123458cbb99104a4b359cb19572ee7d93a1632c2879911831634bc938578df1b2b3ad24a9fa0af152b48c1a1e2ce2ae9e82bc488bb152b4a5e8e85e4a9434ad3840794bc8111927413d275830b48a6a6ec18cf2342d2c197f2ae59d6d0b115a0b12349d464df0a70a719e2748d0b491ab68b39c283830a9c9694bca085d8ad04ea5e9c94938449c5ecc1a5e59c4353916512a09559d85464b13f4dd09525e2823842d28993d17e0bda5250470b06599522da38411a92af6589be2821572cecd9192824e82e87d13614e60cb311928259c952a42da5dd411675a4b13f42d2678b321a2d24e497897aca1255a49c962a08464cf166434e108c97b59cb18bf9392c6232ab99e0d6274b34a4162bc878ad24e54d2b4e5)
(k 9 14 0x15e3944545693d38444cb39b22fe0ab8bfa7e4d8b32b52517f2d2464fd08aaba37ce10ab9772ce3f8bf95729ce52c42ae59cbf9fa5e4a0969232588aba7a3dcad0b4aba708b393d2ae728568a691d11d5a42b57904d932929414bc909b22862b459cfd0b115aae897a826e97615726c5a4a08a95b408d2846b3068c88391910729aae89790750460c7b82a5672fe55d6d1612ca58c56c72aae15eb3a326f9ba0f908e95749c9d11d2152520e1ba24a375410df25e0bfab659cae93a92a3a408ad10715a1ba13a8e8ad37c1372d2bda9aae84654d15a7d91a09b5fc5746f91a5041414949d1ba939326c97e1432649c822a469252fc5988e95a15a4950d3641192547b95a0589426f823c5784588f102599be4aa2a1525e50d38459cbb9572fe16727a574af1eea18bf8812b4838579be6e88c9412ae2fe504a688caae56815a53569232bf95749422c0e159c9f95e508ad0a90ae55cb337c5fcb297b1de38507394cf))))
(br 134
(br 161
(k 5 7 0x1d2ca9a62426792a0749a67e8a95942cc5e87899e2ba484d1494b69612ca5495d1632ba2ba909324e4c5)
(k 9 15 0x2ba3a4928ae88a963069b3e3dd5d6443f54159c2bacf8f72c69b8cf95b49c0d9575830a7aba43d7b2c622a39462a7217749c9b96727e7e86e8e11652f42bcc33a426eb182fc618cf5741526984897e1521a62a470b2267a9ab3822abd8618d11891b2628d35754d05958748461d5d494314b39614e54f23dcf07493949c8796313927eb394f10f27e1674fdb30af29e13e3153f73c58cb696149d831390e94fcb183153915d3f5cf09fa4a4e5275dc62c1634fdaf26e272272e793f53d830a0a7235e4dcfd0aeb9e6dc584a7a7e92aee338b38ae9273a4b18505673f453c59cb198a9c91edd85ec8aaf22c62c66047f0bf30ebd89ea1ec4858c9f9ee34a5f9b228230a454b2aba17b242b289f92159c17b2351505889134c955754d04aabab09d2059cc51caaea522f61a65ed675341672f6d499561434ce5505390c1b3234d5d5dc4f453ac661cad8314b314e34d3f2ce1634dcad92714159c8f3f45dc17b30e4799157449d610bd92e56d6767c4dc376aeaee59cbf16730e18361cb38b3b22ae8d29675845055b4fc3142cea09a65b54f495a70fd1914947489293f2c64e55b092aca5849ca9e30e30eb29912da1c25e567059ce361c1a2495675ed2106559130e7e8c8861b0e87ac634a6045f8b18d91fa718b1b069f80e31a6cdb0e3ed670615eb61c61ccab22b1a72a6afe05fda5315291c22721660bb3f49c9ba0c4952729a2b1a821672f25c5871652da728f7031470ca7306b3b0e05db22b38748992bc2ecf70d12ce60cb8b0ebda4230661c695674fc0c360c1867eb86c397b4e43f41fac388ab22504a919108a8e559c1861fa484dd6fd7f61c1a52a4e5505890615873226e829c5d986264c54e4654624ca85d8e35fd87029c6891ac38c317b1facab226cac6a680bdae2c3a9a30e18a46aca5b5210c394159d3953d2f))
(br 120
(k 9 14 0x2f4fd0568fd4742f42cc5f83dcad34c67a3a42b2a0bd0e92ce2ce90a52ae89882bab3a728989c8bf46417b2d2a797f4e45482bc7d16929e549d29089785a45ecc4aba9ca2611e1672bc599d29086347d4648d0908fa0fd10a90979244b685ed5d0ad1fa21454a3225e3f521654b1534c5131141252ae8262568c155ca0a7a05495a5e4c318a1892d25ecbca7289a9a7282ae4d9a630c132464749a64e81664d9a65683a55d046b0211a2b5955a4b698a0b695ab48568569321a633cb15843f45e53f2da0d11a656ad2ada8213d0ad2556927213f41c59c9f8bb9676ed690c30bf1662bcb39a21773a4b398a9b84fda705f9673150761d5d0ad07b8912b4d319e17f5b4274b316d122569a204e8598f261ace2ba7492f315574a45c42e2244d31a2ab8b8ad21225e434d691b2ae82444bc4f8af1a5690af1812cce923208b10ab49190d312eb495d2ae6181b456ad248b9a0ab8dae084dd815c490afe2e25749095e5898a2f23146c8d11791b23a46ac46b02ae8bf8c517e304624d11b2132624748d95753f0d118a3a46ca424e8244af167574bf9612da0992457905789b0c32b4b10691622448d5a4e55342ae2ba5f8578f64e850c50d5d15d284112469664a89f0b695d4a45b4a6a324e9820c315d2fc9d36434cbc8d907b9a62fc6c8c35a416655cd11b234d3f1670d33dc5f8d9574ad47525)
(br 148
(k 9 14 0x16929c5f97b166898b385a5676245f8b38bf1eeab9be2ae1952b5694e4608608aeb0a0b358c2b42cd6917a2d25ed0f55ce54f40bd34c850ae98521e61861d8532a6992a1852d2c18618c14f4b39ca2c22c6485490655574bc0df13e655575a5215b42d2878655a52f6748b4ace16d694b38408c15a521574c53f40df182ae92107e8e15749090ac281867e85055d2f45ec8c96130585254574b1859cfd4640b3a0ec4889853a4211ab3aaeaeb0e05fcc330e305071faad883837d675855d25e33a694734bc95d179694585b32a4909a51facab7a38444c61cdfa424faaeb498a8e82f6568bd3942f53916d17e3147e8688c51391ca2dab497e3f57f1691823f41be698c5245674fc2da7e80c31e56731434cc15a434a6287eace3a53956c232b096d30217f232b09ca0c517ab09fa1915e5390699a52f42ce629fa34417a9e99f0951fa4a8bd0e69e92f30c7b8ce98d0ad5b4910678f76cc69a3a608272618f72b432a6184bcef18a4894e27a3dc9b3956955c31ab397707b8bf5dda51bd23a1a618a475a51e41792fcb398a5083f57713d23a6957b037cfd2f6f0ace46b0e18a3025dcd28f234e3dcb397b23417e629429b89f9872f620e0c55e4b6a7e0de981315572f6cf97e26e0c162cc398155d3d046982394f70bd17b2347e85e9a61ca2ec608af2ee2f64a88e9c51e4c559d6957525)
(br 155
(k 9 15 0x15d5ec17abd8a9157037d9f2feb48709575757b3953d18a8983f46095759418ac68fd0c1058952304c51fab4a9a8c8624e91be2ae2f53d0c50ab8b4957574c517f3562bcdf594fd4842fe5e99f34a6ac7b97b2f54d14f2323bcbd830246af63bd4d30412f634c52f65042fe60cbd8ef1254d3940af2f55b1827e83146c82d2628fd304b1594314c58e6af659c6245a57b2c43a4ad9672f646a9a0a7b565ecaf0d29b23f4b3856af6e78c485395b1ee478315672f626cbb8f6cf97aae8464bd18b2fe67c5ead21692c459cbd97aaea4205eb3e6bd7b03156507b2f5775746bccfab65fd270c117a0bf9b25685d8c11d6244c50629825884888c9693047b97ab282cc6c84e8a130d2702b44e98672a320ad8a72fceb0e515a274c3314f91692e21b212f364e51eebd8618c13bc07d634c10bf36519535574940c55a4bda4a1fa1ee3f41828c8fd5952500e91fcc317a2ece15a53d55c494182bd8fd1ba1363f4b15941696252517b41c7e97a0689be2ec57ad23a4e15743e42c6c48bda0e2f6748fd5954903859159c73c608709ee122385670d11822f2728569eeb2826c5f9ee18962c2ed4923437c182d58bb73c304f76455d5ec1c25ecc19ca6ac04d98abda5e0588bf26d7b37cf75a40569862f65f93a2f63844d9ca3f818a4c8a11367287089212f2ce3a4c51c24e9761a52f67285e49d1b2305bd29c0b4b122b49b34427c5a49108d1cb382b49366285a4bc98a2f4e13dd5753515)
(br 113
(k 9 15 0x264b48e9484182119534ae90ac283848ca9a4a859c609691b28caca6e8304305672bc15d2f4d30245872bab2982909fa0fd2f44bcd90464c15349781b24854d1fa4e8ae8fd584856142d21192bc539432c25e9820912d26087b846a5e5a4d92b45742fe60a424bcfd5941432443caba232584464a1961594c10c14bc2ce574b09827e92a8e817f2cd653042d267d5b286036982364b315d2ec7d2f41b2b095d2742744fcbd95d1613329392f2f64a87b92f10e5689794f29d6930415d27cb48a72f45f92f3651d02c2574a693a2b4bf3646886442725a4b12b56504693aa68b0856ad28e98224e14f3dcd30b11ee4849f0a187b3dcbf8b4a425d82febca7e3dc4e856c9d23cbf2f4910bf1872d22ca5a41fa58ac29f94d0e953d7f0595af49c31ac8afe0bd5a4182bdaee2ba0c12f56961d4f50c50c50c7e9829795e9283a53f023c57ace7e8bba4aae92f0bf93934c4e4749c2a78a78385912329f85a4c39a65b470812e3dd7b644b482cd9117e465cf59c8f0bf16d53c2442f4e14fda716d0899a63854f057a320bd1c2c394e1825a4fb19f2f65a5791a2b3afe0c15b46885d8af3852f53515)
(br 176
(br 78
(k 7 11 0x1eeab87ba7e4e5251391b2ab93929a3c8f76946e83155d27a8785749515d1fa8e9390f918b2ce68b12ae8fd2721f2574d94959108e90a11d5745dcbd9fa4a8316488b343ce506959f5ec2ee728d94fc3f46997b4e5255045b418ab386c8fd4fd4d14d09395727234b7a182364c1ada928ab8fd47519)
(k 9 15 0x18a2f55725e1ba4f4728ab93d25e929322c618aab97741c3145e91d092ad23946ca3260855d9f27a59cfd0c517a4e46c8315632ee59cfd12f2f662cbb85face72859cfd0fd4e455c979f63f45e8c118aa68978fd1828e883858aae4bd255a469c24ab493f2c69789797741ce529dd302c4911b29293d0a94745fcbb861ace7e858817e26cb1495691675048c9ca0c11fa8c93d0c8aba1072a47e8c15a51d08c89131417a1828eafe41c3652f5a42f47e97f4e42ce3d9075752529dab17b06546f9fa3951921e1fa1862c44c8bd3954158c2c63f54d23a23a628588bd0b35048c9ca1413641629796709b504e517b1de60a4ab482fd254e41b29281fa384629beb399f24eb48bb9271caa08282729a23150f5758305a4c14747284e426c939b25e837c9b24e72817a3d8a69beb498a929ee0d91826285b4489823644e42ce6958d2da535693140913dd39048ad24e4c1059d692ae489271692ce55cae97e1a605356962d4f26c939ee6c97a9281ee5394f25e37cc50d11673145eaba0b3aae8c9912ba17b2aeae85b55729aa7834cbd8f72b434c6294e17b60c699272b659a4ab49828e8588e10609621af2fec185fd2556cb349c3a4464928c12c453aae282654608598a71828e8608d306c8bd182c19660bd67ca7495673f48f14105e4ad20ea082ae9caca8c9ca2ca05990a5d96717aa08b2a327e834c709fa1f6574a09ca9e85e43dc97b2a6285a5955740b4b2a574c559cfd4745a409517eb498a3451d0489622fc7b82b4f917a62a7201e4b315e2f4950792325898a7e87c86942453f2ae19cbf0ab9367b97a3f4d90694a755c8c81f58d2da4f56917a18b2f2bd83f5952dabb8654fd2f624567504e549481))
(k 8 13 0xe92bcbfb0e465211914554d13f5b430e0374e9644495195ed210d2b12364a08634c51be8ca7ea6ace0e161c1ee645891912427cada0c88e53648cb9a5fc4846248c92a5fd670e532246579535570b68e155c47983048b120c13146fa3ad290f1251ba0dd484e91155e4a4af66954d1672f25ec9e9493840ad364bcaae0d97354d06c9ee929434758719503445ea9a62460af208d1c2a69d28a82da22a48b125e8608d90fa28634c4692230ed4a9a1b23051d4959106f9072868e8e55055d))))))))
(br 142
(br 146
(k 8 14 0x55c793f4c30ab859d2961c58437a59d692540bb2aeb4ac21792cec38ab8c19671cc4fad29497e48aba02fc7b8f2bcaae2f20e18f2bcb4ab39610bb9ee4bc578f7584bd97725415eb38b38568d25f81cde5694bdace9790a15e23d932fe60cbf25e0deafed29b359c5e4d29ee3cad22c23065fcc69772c22f2ab97e0af13a37c85037cbfad20732cc75b324297e0b313a2bd611995e47959d195145848c86656109f27eaead20f290a58569053859ab6429611e5671690c5ad261d572ca979fa628465450ae93a0b34a48c95a789a218a2e40f6628629fabb8574b92145dc478a2861c8f15d37d833224d8ab8c8aba08cace434ab95d5e54503ca8a2f569214bf033261c4d972ab855945315694bc10a5f81575e49d2fc574bd2d24d81bec59455a4c53dcd9)
(k 9 16 0x3146e8f159c61cd28509a52742c28c8dd514145315793128a8f109518a195214d29652a4789155a557034ae7862b1a5855d232428c8b1a374c19690dd32218a29c27583464b4ac2a285146c9a23154359c18b6242a5615a410a5ca424554f1152d22542525f8f73141792d2a2ac616952458d452ca5f873d7959d7f4fc17e8c9a52d209d3145c810abca32375451192d23fb7e08ab82628d90b49153158723218d2c21615a4a2a32374c559c2e46ea4208c8e675867c3198a169584dd22c4d97e5384a84d97e1ba584b498a7baae6f8344950635a54848a84d92928a14f2a5615a4c50d28dd514594a4b0e28a585910b90c5a8a4a4b098ab49be09498a3c5690b327e2d26e961514344b48dd454ad058d6930e6e8b9030e539526e8d928a5f834abca8a121595872c20bc9954a5572c22f262cb397b38227e1bee0b3a585455a4c52152f0594d108d0f26281792cee2a521792ce5fb126293a0b697e428629726caba1611613446c8dd64462a8a15d62c5e4c4b228a8584c50bc99534a186ad961314a91b24541ba3657b09796730ce1097af22fe538df1365dc5e4b38bca7e5dd9d2c262a8ab4a0e16130c1e42c6cf8ef2fe37c9fad228a56cb0a32628322504b48bd584c31b20851be634b0ad215d29c14e37d9516915eae90a58479315670b492a2f40f2525a50de96513eab862d8d30ea4ad262a420df2e4514524b2b0e0df30e948e699517f26d455a4c51691692caab8c8969514c34bcfd))
(br 178
(k 9 18 0x2ba2b4991b20caa26568fb28641d792f65dcd2aba3c8908bf9774e46c91a33a4bc2fe8995ab486f89c8b38908d92b6bf88d37d8d04587915eb39132b51902b4c6a7205cad2c69574841892e42425c8797341873563dcb937ac5ad258aba62a4a4f430c6793114518a4c52f055d692b41beb4a8a4c49ca260f22f6b49310bfad29c867a7a19ea0a0e17959c2ae049152c6867ac2b3a8a6f80a0aee69d451c22e56715744cad4e51939424a169494e92ec29c2e56709e9413a50f2426983e9251211d25488c8e11d2568b392f119154729252e412e232494df2e472962618a284847969417261ccaa425151912128a0c5a5e92862cb91954dd2128ab486653928a0df13e3ea428c962629fa0ae9a6394688fa3843a47e8b4a9e1d224a588fd1b23855d62c3446c82cd5729e574689c27182a49295a3f42b4698d91a22c47d0729362a43a48d1fa488e14dc0fa0e0ad2464b12b4d10d1385454541b23a4085514d92420a2a5e3f4c51723941faa28e9365a526451022a5152f384a90fd28a484b91d23648d1451fa0679522e52f395414340912fcdf07bb16748fd0e14f48c8b187ead20d39867eaba20e3a4264fd1523e85749b1523f4b19272454115d2ae0c3952ab8df1d28aa6212f13d3947baf61eebb8898eb176bf8b39070a91b2465571632ce3dd4302a5952d25057b4bc2263f43f5ab22c6456316925e72afee0846437c97a82bd9910bf21ebb8d59493221ca6ad195fda707ba861ca58c7b9be1521326c9494bd8d514dd0dd27a5a48c8aea8616144c464b4a2a9c8909393a44e48aa0e1723dc26e7bb7a2d22d248aba2c20e9364579c69c85a54f0f755c6f415eb4972aea422322325a47d16924515494504928a091908d282464b159c172929d21951725a4af15f55d213f4bd)
(br 94
(k 8 14 0x1614a4a09faae93d043cfd5749e8095365413f44853d21595090887822cf12d294823d691953c521574fd1312c24e50d3145044e47e90757441d3d3944f47e81522bd694f5070a79c69ca2a1bd2844e56105f8f76f45cad217218a1ee5cad212227a1eebbb5246aba093ac21b248472ad22d21ca50abade80bf12ad28a22355d18b37659d832ce5dc58aba56c1ee6297f1deb0ad24881fa395690f7585a527a1365dcb08489391ee4684b942585bb3824dc395c50e927ad289bb9ab4aba5cb1209b4e433e5ec6ca72af8d28fd1b15ec5e41facfb2a2ce5eda54e5611611c63947e83a47284d9433dda5365695041fab483165c8ab9ee61d69062c314f730eb4b52aea42b884fd5d1fa55c142ae9570fd161395692c415e6444eaba1615a45a55d2ae6c827e7dac255ce52fc2ae72a7a0af5a462c71aba55d215b525)
(br 160
(k 8 13 0x3c434c6c9fa05856330cd91a6374fd5745743a46e9613f50d0574d33f48565412a4bcd90b0a3241cdd06eaf61793456d2723f50d51403ada70f65698634d0d02fc375675854521e6f82c49e9a63642be5ecb1a7a1dec1aee56cb3b761951eda715f37cc33f458cb08625612da86a5e16d34467a0e728678c69b21b134a6356d067b4a635613947e84d8cf97b1b2af82c4bd8b93946cac29c869d6d0d918d2da4f4e51fab0a4e1e204d972654655bd2b457c4da7a0d1186c585dd8b5856d39426c3642c44d8ad394c33f56903f44e98615a3f53707284e9b2e285c8d96b52f5ec1865b4e510d3446caee30617ebc8c1ada65c7eab613a316728728b917b344af05dcb09b225e37ce530cfd02ccd93f42b5790688f23656d4656751525)
(br 148
(k 9 15 0x464b8897ad212f286b4b5a5688c832a4fc6f95a5e5675a59d0df15766cb4837e5e5675a59d5b43c4d28ab9674e42eeb48aba2619d5a56741d5d05dc4da8a70830cb909e96712a5cb2a2cea29a60caaae5a52f15f1e22ae5dd694845a45850f04897b0f2d2830d7710f26cf13a42da655691e2b3869cbbb4a0af1724289b2eeb4832ad4aee26cf14855d0ae96725437ccaa5ea298a7e81867e9212544e490860cbb967234242d29faae98a86855c070b8aab95a3f5694f42249f8bf19e1bd5a478b8a6542f657cab95a9c81365c88d0d31365695f18ab483156943cd29be0c343c2e53d2ce7eaba3720abace8cb3a17943d5d17f1832ce7e92f5a545394136091584a295a7285c84d826d693f48c8ae94515d28aad8a28a291a2f6caad2569ca6181612aeb3a3257ce517267827eb69e2008eb3b1a5685ca7a72ad21be214394b6ad20ad5b4f15745a44642bd7b0856442cea19ee5688c88d275453442d2ad81e4b4972ae80af27e7eb2ab4846aba2d25e44ea8a08f2cc538ae84b8df3f4b91452ba55c25c8f0ae91656cdf30c5a4172bd8e2b7aae82f659ad2275450bbaba585392bc7959c5a455d390795749c9572d2de8b4b2a3482b5690c1ac25dda51e47896911aae92215f2ceae9575b42445784fc9115d15d15a5b5692bc8509f97756cab936a297e16133a18755cfd2dab482f6356caad2b3a8a97861c694788b391a9f83523c9832cebd8ad96755cb3574e931525)
(k 9 14 0x7e890aba1ba10f374c890d5843c4ad06eaba2ae5fcc19be7ea8a27a514ae83a4dd0fd5a48cbba2323a5ad1192923147491a8a8bc8ae81fa234f1315696a409fb065eca1abab4a8a2d215d2d26f86795e9081e5ad1867e9729289e9190598df1ba7ea8a062d21574fd04bd0f3f456a8a434c50628e91fa5156907ead23a4dd2328a8909791e23a48c84558d06758b28a56cc53f56949595098aba434628ab85c9a55745a483a7a4649c9ca19d2642d287843cc33f431a3751959c9527a2c61b26c4bcac20dd584b48a486ead2688c196937c4357943d2f1eea28b89692da09bad2618d116955d3d04dd694f434c284c318a748274ab26e838df5745e47b93d0978f737c2d297af2b18675692322d26f8b4b6209d7157959c41c186b49faaea8a8a9c205a4d16547d91ace98d2da1611329797f2ee5ecb3ac25a50716913630cdf3741ba9785e5952da838b496d2f20dd59c5e455d9d0dd584bf464df39545097861a0ea29210c321e4bc839ca9e82ce4656d5149c82324e8793141e4d927215f372b68b6b4a1453145d8cf23428acca3272ac20978792bd675143e832a6c86d1f58d0af12f36490ada0f25698a05fa6e0c559d450cf18ac691a14f2aeca8a78b90bf464c318a9b961634ad05c86fa8ab385f8b918a19e15e514c52352f5b457c2b4c34f4e55a52508c95f65425e59d995b4ab81a2979575b53d2722d2312749395245e40c559d2525eb685b462a5e4e45b5255a545454f9)))))))
(br 178
(br 156
(k 8 13 0x1190aeb0e5a513083ace0c543d2f0df21e5a4e90d312f1d65a4c5484fd0578eb2b45b4b559c7b9a21692f45a9b21ee2325a47b97a2ce1222e5212d4cf0c1ada3f4ae8ec98d1291b48d1672425a8b0a325a4c54941f4708698cf1a2097abe5a9c216a464b497a71a2a2da1190ab967464b1344ad11a05fcd15a429cbf8b133c5c9be41c33c33ceb20e569ca1a67e8c198d1791a55fcc1a1e21e16215e37d673ac2ce568c1921634cf464089b3a694ad1fabfad262a8a25e3062ed0f0ab9832fe878ab855dbd59d1912157ccf05759312157d791bd0495575e4c198757460c909fada8bd9830ad5fd455a4382a28fb1d209b1c25e9455e4a48a2ace0af43caf8578468b561cafa5eb6a2a3061154bd6d2c225ebf8c48c1b32695674fcd5)
(br 117
(k 9 15 0x3f45752507ea4246450490a4ad3859cbf85da4e1163957959c2fcbcb22ab95a0bcaae1a25e57f6442f2c8ace838bc8d11791793446eb2205798a2fd1d3ec60c2f25aaf610a5e4c5474588dd5fd692829785a8ad0ad474484878bf9574644bd6931429c5a45c57f60cdd37c5fc0df464b125e629faa282d29296a07096a2a5692425e84c9ca3f44940b497e6f8fd4fc83b061b913f2aed29693f47286747ead2a2a5e25e2927ea4262a522ba0e5624a29510a8b220e56253d55cad09098a2f4fd03659157490a4a8681fa4952112128a4952f31422a979253441675e4c48b3af62a26f4515ab5fc6b09e8ad4bc928fe5f857c97897afecb855ca29516f44849e8a2afe1beb3b563596632255c2c66fb7e2a21faa289e99755d7f29d370bf8bfaf693817e9b92f5ec2ec3edab5fc141665832fe0fe1992cd2f17e37da759d4506faf632248497afe0df6acbd8bb57d510494868fd6457f18959d3f19125e59c5fca7086b22464cf55d61)
(br 104
(k 9 15 0x70a5e9e82869e972062b7a569229288e8d52825a4a18b38b499137d251ba0b3a3aab9430cf1914fc2bd3d3062fc5997231448ad29296aae82326f9ba172354a1a1a1ba1661ba1ba5f9be8e8598dd43491544232169464c50598a726cdd37c314d3056ad22326a90d2bc35418a5a52f20e2ba20e5fdc127e6a95e34c7908395a4645691a10ab48991132ce2fd192c2628bca1a0c896722c7b9be6e85b45693f31a579aa48833d571ba5a46a8678f91ba4fcb49be18a2525250f1794752f16d1412b45851d1ba8396aa289e8f708c9ba2261725fa3a6f8a290d1454752f11d41c15618a5992209f94e5a4b517a254b90b32d22c24353f26d253645048c85784bcab8f65681ecaf35431a2aeae8ad4a4a8829c56a262fd192826fad206aad25853d0791b2a28af8979431beb4a520b39bebf9572868c99e1aa37c28a86a5e9f85fcbd9792cea2a0e7285a4af0af5242d257aa21362d4598544b491929c5995aab866415e568dd4dd5119123232217e2c5192d2bfa8a6f84d8e12d21ba1e42f5695452f15f0b31692bd511511693854541c15a2f49b232322624ccada2d26249149515)
(br 182
(k 8 13 0x13d06aa824f4e50a09493744a5073f40d56653d1914942d49891939430e6452f13d322838dd3f55714111d644166a091d292979990a0a1a728495911292925052f1990d9494a09a559cfd4fc3222d4a92f216a464bc8911b24d8af3326aa4a0634bdafe3ecbf2266a8fd525150bf90760cab8355570d52ae83b2206a4b9644d2a3a3328a9414bc4bca09070dd37d135444bc3645cb221bd322b3a320d54bcc18b3a321aa0b5354aba2ac8af20629fa50d6725e7d841d671673069f86e8d94bd41514314c393122a0c54748a9be17a18a7ca4a0c398a2f5933f521)
(br 65
(k 9 15 0xc8aba64c2426aa9e0fb68d6313d25e13123a5686787b8cf22c19e568de29d5d0cf097976cc8f7495571571ee191242ab9aa15e18a7b857a4292835462a427e86aa425789738ac691d1ba7b9ab32622a3146e91d0bb495574bd4f62c27e53d5708a85793f70d9134a3755d59c35ec989b8cf0e90e927aa190743d9715d2d250c90a9e17e494374b4a862c65a507242af822a568fd6fc1c3332c8b3664c3227b99965d5d1b1332a7890a4aab8495570ab9cf6454559d710d388f074a1e24223d4f64cb39fa0f922a5a55f08a92135426c6286711e6ca9e928cb8354b30364992fcbb14eb18d8ace8380b362d691514c49f98a17e2ec7e90d3745a47e9152a252414f5a4af166909aa9781ba644a90dd265890fd3641226c8dd1c274862cb398a32e31a3949914e59cd34a4264928e91ca2d253c9f9673f4086a6256a9e4fcd317e20e3a4d92e413d31a374ae966cb88a9ee0f74349e967232122929766a84f94f13f11e4bca717e17a2e47e8dd0dd4f4990d9494e355d8706952f24a628485a519351455ca28a94550d1ca19e4544d96928622a74817e33d572beb4a4aae83a46a9255744bc33c83aae20eb3a8a1ee28ab3907394136244d5454ad04652545411633cb18d355d21092b223a55d083a3a3a417e6ca4a1c234d151cab497abc8d28dd12f2aec58839af52455d6711d067aae8a8e511919ea2af21ba33cb389e8dd41c1ba9e9673f4374b486eb0e9794e2d21ba5a4fd1211ba45557326ae87e9931690bb3752f5042ccae91516931417e33841d6713e2fc538f23dcd94957b)
(br 195
(k 9 16 0x1be4f58905396734c524c53f43645a8df29e928728c51c28385fce905faa283843cb394e65c5fcbb3f43146fa4ac588c8aea4a24a7e8bc8b3a7e2ae494f915141d1d27a20e2ba92837c929f20bf37d31036591545074746448c9213f49eb4e20e04daae6f82ed694bc545074744bd3d1d2014e5998a90ad24f4839fa0f920e628504b320e6ca4ac597211d2fc23a27a13129ce52b5571d22ae043ca755d8b5a49f9673f4d3027ede9faa4872825e538bb5a51d1673f557167053aae59cdf1d22d24fcb39fa27e5a525574c54a40b344c7baa20b394e3145fa627291515727e3748a9d21a53146e9151b2131315214bc0c499126d1527e6ca4a2a255c34c62a7e1a68a8a09ba7ea1a0874544342b5153a414e0a49224c4a92fc5a4a49766e84546e96613f10a5d94e6ca5e0bb1729793d1571674545fd3f34c4bc438b1374fd11d16923217a7e9222d25ca4a7184548c8b54944fcaea821fa5754915d2920a49663a4af0b117a4da2a908b49250b32d23a5211932ba3947e90750409b53d212828cb7a0c54948a9210365251d25253f20e0e92347e8a897908b0faa49368aba24881667e90e0929c63a456a2a41c434264bd27e5995e13f0f24fcb3364728728fd20e2328a9764c89f88a93f364fb11924a4846c9be4d82cc5a8bb1624385d9161345a8458b25984c97e0df1324f4fd0fd27a5a91e5784f45e88c98a458364b32fe7d89f87ea0e2ba8a9212643dcdf26c5514116a1364645fd494544f4fd08996627c5d84bc9e9130d6598b49192f49b36416a2c5150d92d2464a4966908fa0c5a92645151154941368aa4248b2a04ca1aab95d15f27a16a2ed8b071a424b89e9412ba66455c4f57f62cb35a42ce92a7e41cb91512922d241d3d384d5)
(k 9 14 0x69ca1aba11953d5715729e25e37c5049282fcdf575ab0899ca3dc92aae1c5644d586f92164c17a6eb4aa7b16b48af8d898b1a3584df0749571be6e969326ae84bcc9b1625ecea820af1eeb48f922a92af6356346d28ab86f87baaeceaf6090b3665d5719758cb3b121ee73c2d2a7883abed5b16087b2e35e9fac632e44cb0883b22ab98b64d7103da4226eb196927e252355912be4dc454cf6c4544838b1a6e1fa3749091355dbf37c18aab88e95119e6f86f82ed153a497b4a0df474868fd0df5a4475574854f06e89b9a5585ab127356b4837c5e85c9fa90aa23ae6456306952f4353f3ec0c89bed582cd432bd692ae4fd255fc29e29e589fa27e5a5250a09d229e4fcfd166ae97674a7e31443cdd3f492b4e13f29e7492514f585931ec2d27e859a4a4782bc939f64fc25c9fa9e4957f0a2857aa27d92507e8dd6454f0b313f2d26c8dd5052f07e951505071630b4afe0bf244708b94dd511373225fd452ba0ae9c23f5914fc1fa18a8e8dd5443a55d53cdf60c5e4b8989033d7946557137282ae8c48c8b0617f6455710717f644a0ac6d883dd573164fc45472c9fb221c633d195fc1fa4bd6306a945252c8a7ec1b1a18359c53c9baba49c5fc2926a8475cf645834fc37a4fd7f55c5e438d7f0b8a8a19ea495d60d6369455c928ae97a083b22abae203855d28ac8a7e2ba434b0a9ec1855c5e54564455d195fd9309b8a28e326ed7ac662c06b18d6fd8b64d4f1371c615d23ac9af21bd14f34c3949e9251baef94e38c22c359eec5aae28a34cab8e515728ab18b193f13f5158314938d7f5a5bb)))))))
(br 184
(br 146
(k 8 14 0x9d0235292d44c8655150afaba55d212f4cf09fb4a2ce485610c18f23ac748c98eb4844fccc92169433c759e2ae9150f126ea281456d4d4aba06d2bc42b1a6741fa2e4a29be31a3f4af654b10d5a42454bd0ce96a167514a797e16a7ba3ab498a27e2da4f88393f09eaceb495e1ab31a60caf1761be0d5abe57ad25985c8ae9451ab62d4f2be5fd692bccf484574a28f70f229e11a5a5572ec5a4ae96d28a57a2a20e15d60cb319e16927e1a557ca2a0e4d97619e41c9f84699523a2ce5fd455a4af3c4454584b48b16ac2e4f71691626353f11d059a8624246972c382e53f22ab696a1bf55c19109b5b4b097e2c474aba5153f1452ba464332ae9368a93a6a83c8948791725a8ae8ae972b482ce2659964435ebd96750457569514514b48578eb2d29e81ec6795e7b84789d09b3541366a8ae93a4c97e788ae945454d1)
(br 138
(k 8 11 0x195262574bd28a4742ac575370b12aea29be18b2eca28df1450afad2ae94f34c514c515d09d11a698c5384e913d0a29626e859d5d2be53ce938453cb134c484a28868b4a8a5898a1622be55d212f4fd0688e1544a48a493d17a9b8628d10e938437c5a5952c54541cce91d2dabd83dda558cc688391d2feb486f8bb2d255c55cf706f97f136ca82f2c3b4a5a51d4855103457f20ea886c50705a8d15ec5ed512d2bfabe9e8ce8e123a1691b27e95764437cab9690ab936384e93755d016acbac64fd9306c8b6af20d16ad6959c5e5515fc322bc86455d3a557514d5)
(k 9 14 0x3169086fa8206e9d241cbd4f427a464d31ba7e82f47e9a606faa24858b2c26e86e8df20e3f4d947450c34c6e8548909a62f56d3f419e374990d33f458d070fd15a41d954f42522e46e8d950c262699fa8683654312137c7e90708397e2625a46ea423dda503dd572b41ee6c9be41c7eb2a8e96a0e94842c43ac6e9314842c45ec5aa5217255c5a52716153d21574fd15102e498a423dc9950c2525884c929484fd4341431fa41d87734584dd2321694a4df20e584bf098b0e57c67453cfd5a46ea422d25a5572be53c6e9be41d130df2c27bb2a2ce4c4242a1a1a2d22d290a52d2a3a628172588afa2621e17257c2e4831bd1a4cf61cc594f306674c6ad2037c695a4749366ea42ae8ae9432a25fc49cb3b7a21e6e8879372ce5fc2d4b90c38c3abe59d432fed48e15a43f4a88b195161c50cb541d3d043d5d484a882c6a1aba2fe55d510b932a29e41869484cf0bb16a6ea1a0df2ae59d691571ee59d3f15105d8b52fcd91fa838c392116a6e8544dd0d941c524a8a7e13d6645fcc8b16b4bca1513226c8fd0bf9572fc7ba7e5746e9216d42d2428b397f2ae149364a8a0e5f8b49573dc332b48dd485a5474d51972ce0fd1d220e9f93758d9306e8eb20e9b85058373ccf9796f460cbcb5e32283ace4fd611910354cf1bec896959c9398b50c1aa1a29e921226a886f48393f73cb483147099ecf8b486e9b535a3f5916ad671a526e1ab19e7d9956449fac2bf8ae85f8f73441622d59717e37c538cb9ba41c75a6e0b933c6e8bc9971ba7491343c5e41ba58b2a2524681b2dfa260e133c83af22ba31a33c588dd64d973559155d45)))
(br 196
(br 182
(k 8 15 0x13d5741694948a86284a58737cbf575831695fc37ec88e78df61c37e1416fcdf70c644c3b9ede8df824a375bf37dc35a437e23ac19be9face10d34ea08a08b11492fcd510f121292c39691672d227e59c8796935497897967395416d418361d9312f5a41913543550d2d241cb1086a82978d39692fd3f6541beae92f455630494f94e4ae8435830928df60c37c37d836c44358d2fcb3a7e30e64c1615fcc39bed59675a54f0898b3a325e82c4899694e42d25aa7a6a84e4b4a264f443433c8722686a7225e44c5fa5216959d1d2425a85a4c3a5e1a661ccba262264845f8d1ad2e48cbace6288c8c39694f4e57144740b53150d23a978634cc9971c6c396944c37461c679692d52127ada80df4c513097b96cb87e90d4a44853d61c1132425389099e9899343c4a4909796441913f5295a59502d4ae8df234e123a0df16a8995d17e4f4d545557)
(k 9 16 0x19e5e8c69aa1a513161d8d1911e2caa1a19d4543c51d5440c52f464cd55440d5644385370ad33a12f2fcce9914bc7ea6e5e87b99d3221325f9aacaaa21d21f634a31a9bb2a6aa928a82fc3dd8705fcd52fda55246541aada99561ca0841cab97e4bda55451d58c1b28e93959c63461d310ab92f2f42f58b1370d15fc355576755112f2860d51ca68afe090b0e5a89b9a2aba7a062cd19bf6552931a4f5571912ae37cbf8a08fb1bec5aa20d562c6f99330e18a355a51910dd695ab31aa7a3a1b530ede91d02f57f6f48eb4a1aa4741ee37c35521665871b564d8d495691a50d23843f42ce4fd6350458cc6a42ca8724c69990e1694b517f2ceca8b39f60b95a5414f43f464cdea4e59c31ab4a9e035a728fd695ab0bf25ec6afe59d3f49417b1fa53d91544ab82d46ab2290853c6f8b56341f637d8d1213542aec696ae28d58ab96354459c97b0629ec6b2a495694756107e8e124e4fd6310f11d55c2ae86848487b4a6a99e28637ceb24a1be55d155e455c53c3855733c1aa37d8d2a224470869c708913a46f9576f4394544c1936306488e164cdd15716149c33ed5a6e75861c3859155c3f4654489aa35e37ce14dd155ec494a08df19134a8e89c8b11be2f260d6112127a384dd070b4a3c44e492b2267b7a37e1bec1857b2e0d56944959109924a354f133c4f4709bad78505bf08e94137d834fc1d2c388e8e12d41be8e8e11d23546fc354fd1a6385cf162c88dd455670728b537c32a385673f40d51d2cf9c29e8644df19153cc593f30ed580bf37d2559c24a4754f30ed5872859cc3a4a5c8e14f41bb23c384df59c47557455bf07356111d61d4f09bb4635eb099d55d8d0df824a578629cae198737d6724e0de9a56bd8b2ce31635417e3158b474df4fd835a55d))
(br 202
(br 182
(k 9 15 0xc1856a624e4e50316ab8c5a5ea89492b415a364e34e5151872d2316af85caae18d3066289f957274634c19cab0a4a0a8a5e29e4bcab99e3759313d41c21a05aa1ac6a5e9c9510fd17e59d192929f829e589134e4a48d5872b1a60d255a40c52ec58a72544a48a486c91a5f8ae88c96960c5fc4959117f60cbf27a2d22d2a885a54f1a237d394bc9b02c44ea9e2cc5aa722bea495d44c19353caf9672bab49491691fa8c85a8fd11a6640b511a5a52f162da9160ddb0e64cbc9a553d0d4e4af454d50484b50705574bcb3855d691d69098a7e8262629fa8683f433cf155d254a429e7e9573146aad21575a53f1694c46e841d511074553d0d28718dd0dd355870d91ba3559154438c6aa2a1613742f45a8b936454460d61252628cc85796160c718bc92516a5d9aab4a5e2d21312e4b08c99694a4c51b212933a584c537c0df2d4d309897229e59c979575a49498a7ea4215737c5448a9694bc364b4a0e2ae574d544c3745fc9f8458b555cd51692a2454252628a89b242816a94ad24546e95a13f1baa8868a2a22a4fcd916a6aa5e29e5fcae8afac218b61cb099b37eab9be0ab90a35455cb396ab48a4a2a2ae5fcd38b1b22a8a0e0a79b2b4a4a5fa3a1071ba9e825e4d9b2374fd0b4a0e3f51d0df25e41c9c86e9fa5a85f90710d4bce50dd167226b48364878fd58c2cec1ad2838979670978bf364b49492724644e50d60d3f35459cc19a50d9306c68c1ad25ec5a53949541)
(br 188
(k 9 15 0xc6ad2af82f5a51914e4394664395bd2b41cade97ab4aae0d51f2ab86aac60d11aa31507092bc22d4a09f22ae3ac494f96349d1072ce55c24a314ceaceb48634b389b2cc59c8c99e0b1136dea0e6a84dc97ac623241d67504ad514494097957315452a2ce93a3a425ea89492b43322fea4abe58cab8a489b062967514a8b3a4e857caba723225ec8785ed9d57cb4957544bd0b495f244ab807495e6292255c8b10c5a4ab84e4a894522d2f1572c67b936569aa8a80b54555f4e404da2a33cd54e55726251458cb095f5050d0c520e354a18695430f73148cb9e0d3b22ce875a8635483ace18373d2f514a494158ca78b18b5242664d2883a8211341c3647c98d1d612135471a2a97aa2af82ed2f2263c557062ace1e21ee37cd505a98a94aae0d520c3146c8d517a3c5e50c59aa4a58d4bc1ee6f55728a92ad20eb2ae355510b3a822ce8ca8a18d35433e9295f29e55c55ca792f634c50abb1a29e59dbd1a62d42d4d52f5695851d)
(k 9 16 0x12f0d535ebf81a74748a9215fcd558c15e678e335e12f27237cf917a0df26cd5083a3a3f434ec58e0b3a8abcebd8ce89b94168c33a644a0a5ede84bd4519d4dd830d2a8a27a8a86893d09c95e1764da2a6a86d4e33068eafeb1aa259c13f6453902cc9fa52131434cca86c3ace27255cde83dca8a6ec98a4a2abdaba086ac6c891918d2a2908c68c683ed8d3554521a2a2514c6a7a6782a23f5dd4f44e455dbd6d42fc9093713957c8cb1a7181aaa8a7a1ba24a314f95142baec8b195d139545bd6441936ec9c8f951454459d454751914527229e7e8ef24ea0b06b08c989b81f2628d56747e8dd4bc4bd675141662fc4f85d8bd26c2a25e9226aa2a20e29e644b38a28a73752f4743722c4aface0bd1fa47423a4d9bed5a9e928898598b550c6f957326daa4232650d4125237a3f41ee484d529ec692949438c2aec894933259c2aec88e69490df08f1be7b8bb3144e4fb53cb3b6a6aa2a0a74bcab8df055da96342b549664b38b3a528eb0e1ba50cc69571be50418aab8909fa94837cd5acea2859ca78e53547c83dc41b4a4842ceb09436f4bd072abece8fd0d91f20cf1b2176729aa3e52f0679aa90b1a18d39418ab395731a568fd4a52515d31a17a494c6863458a4aa795e55c2349298d06f8972c453caf314910af89299353c6b15720e4bc61d252ec2baab89792553cf726c24ac69f28a855d291576341ee59c3146a8dd15a97b4a0d54bd210c9a9e31aabb7606b35453caf9672ba6286e8ae8ad3146a97e0d32546292528a5c9be3486ec2ecb32b4157315212ce7e84854f27e59c3dd2f07bb1aab9aa418354978fd634df80be979724d89f1562d46b0c51a6538a895724a7b9be25e0bf12e979aa2ae7ea42c3a3ac584bd5111d2baa48a286bccfa3ab08c9907272a4ac63163163225251d4bc9c9254fc5840b09916dcbd9be928374fd18a97a8a5756760d69)))
(br 175
(k 9 17 0xbcaba6353921a2f25b4598e32ce3a4a895d454544ae82d4c698744d690634b508f345694553d068a7a2d25e427271ada8a825ec693d18d2e5692c218d27a59d692723656d4943944bc31a71a728a8172bd96d584bca4ad69f217b5741aa3945a8a1b0e14361cb95a45842d2e29a54bd7b4f443413d2ec89ad241c25ec6a7e6a85a58b30e634e55b44e41a761c4bd8d5b53f0df13d61c16d59dab1a94f58b0df06aa869e86c8d54bd8d5a52550459c25e1a530e66569484c55b42f41f4344b91c219e385a52d53d15d0ae98a33c5f9d60fd5b53f4342ae3f55d1694f4e505ed612f2d48b0872af20c55e49796727ab49720b3b0e9c98d2ba0e3176c386456727ad5ad212f5a4ae9870b125ec6a7eb6a4a9482c25aad216a3c4584fd6741b71796b5612ae1fa419875a49fb1a17f1dd1616b4b51fab4ada1fa0b09d6a89790df054ac297ad2c681fa949615a435661d694856d0bc99755ca1aba1611d6b4825ec3ad22d2a496163431a9f921061d2f1bec68abaf2242d5ad2b685b4bc99755ca1aba5a8cc9872fc578c59662c2316bf92f6ac2bc599c62f22f231aa7a5e5dad21790cca8237c5ab56b48c397954507037d692fcb3a7e6ab8a0dd1f241d7b1210d55457f0dd16112f58c9095d12f4fcb513f3556d0ae9612d4838f95e5b50214d91ba3c86ea42176978574df2fc20e55cbf0df1693f5210b4a525452f3142d2ae8dd149149191545072ae5f85a5514bc2ae356bfad2909aad2837c704ae98d61c16a574d50a10b317ec68979366c85789b1612fcdf6ad691693e4059a5ec5ad21694bc25ec697eb6a7e928a495d0b4868b32839560b4aa2979c60c39ad31a5aad257425e4857913d1876b56954413d38ccbafe2d25fd07524d54551d)
(br 205
(k 9 14 0x16d2ba0d79872f2979375444dcc3ababd97f0b6b625746e8d59795856705fd2f12514524a9793d18b12f2422fd45715575b422aa89250c5a4a1ca9e88a92538d5728a0b51baa29251250e54f4172929c6abb8a30e514bfb5ab4862cccada18b0d5b6227a6adc55fd690dcadabca8ab3837c2fe5e4c69f6628dd5149e8d597e37cbf859a5ebd97931659c9f8c6aae92ac27c80d5b4a9fafeb089baba05a52523c0b94956937d5d0ddbba68b866f8d5afe2ba4957b5a4644cc86fd7b36e6ad695b41ca775695e42bad68494ce8bc8fd6c569774b104956962cbcb72a2ace19d5ec6941ca3dd252babdac20e51a29e817a314a70c51a22f49b0c89a52f462922de85f97292ad20df3f433c978bf4347144bcb3a1a2fcc50d49995754502448b13a664d118a18a244cf4956d55d2916d17930e14ea8849569584aeaf63260c3a5e3f46faa2b482f2a2b56b0afe05a9251aa9e84c48a94e97ada5841be5745a97e34c2c29798b1254f4a7035ee29a52b46a9250d79a62fc61c9b37d8b3dd6955c06fa52538f75a433e2fe67c5fb56ec8f70a71ee12f3146a9f614e3dc5f9ab4942bc2fc62b563dc6aaf2b4a8a0df6ec5a4ccaae50d5d1ba1695fcae8c8a4a0ce98a3446aa8a0d55a55d5e56159d1d)
(k 9 16 0x4bd8d2ce0e935ea28d593d59c6ac634ce9a54f5271254bd615ec1be8c8d51a611d51437a4e52523a1ca4348e8d55157b584a7951145037ceb59c1b2b3a0e8eac6bc87e89ca4a574a28929452fc0fd1aa87b0e9e9130a8af653c58ca79512f41ba4fcbb2a265cd54bc32ebc98b2624fd675b42627289c961292ae83f55143420ea895d4f42da9c85a56d544aea2a25e18a2d45dad21be6782bd2f16d37caea2a2c25758d27ea2862cb0aa24e40bf464b49be4e41d27d9793142a25a4df375450d14f41632daa885a4d15152f18d2d22d2a2a722a22f25a54537d1504bd6913d4dc6f97f0d118a2d28cacea285ed6153d253e44bc5f9070a29ba28a5a5252ba6f8929693f483961254514e913d1ba394a2849d61495ad10704eac29297e107394b936427a979610b09cada86b52f5148389e8ef29e59d25344574394ae8fd6d44f483b4a09c9b2b0a4a5e85a53d16909b0ee6746fa7eb6820eb1a7a087ac6c99072d2139292c69694fd6d6d41ca4356d10f2da59d5d6946343654f2ce928ae8b69a53323f4aead259c6e8599632ce5753f514d55041452ba7297e09caba4f4e512f272a28b095d494d10665690715694953f19327287aba2baa48575632ce5a42ceb4b5aa298a948322978464c5495450695072fe1b16652f6443f4c3a920bfa8a6952f0a0b4a83af2b18bf89797f6344fccc81aac5afe2f237d2f54464d4169492827e6f8fd5fc2fc6e967026d9137dad4bc66525515690b4a0e06f9aa8382d26f8d11f66aa5ea88354b4a5e169355075241fa8a92503552f5447e92564c4947ea7ea7ada27e53c665673265a44fc4fcb38b3927715694955d0a895d3549286e8b951449c1beaeace28ad685e52f1ab1bebf9677156912517e24ab394f4643546e82fd191fab394f5056147583))))))))))))))))
(vacT 157))))
(vacT 115))))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(brp 181
(vacF 181)
(brp 163
(vacF 163)
(brp 157
(vacF 157)
(brp 151
(vacF 151)
(brp 160
(brp 175
(up (br 131
(br 142
(br 168
(k 8 12 0x1a73124f46885e4d90c9255950648d1295b51794d426a254c9195364c68c69a2928ca85e4e11ba9a8d10688dd6347e94a16961c33cd11fa1a233ced0698cf4d4e162cab059ca562432ad89352f25c4c49690956c5d313e92b165d42544e885175050aea17ebcb1a59c7f0929a248816e565750d14949d04d95b0fe4e852dad2e2694cc8f2529b2d397215926462c0d64d9764484b89527a5c8ba95917662c16e3859d6656905e49314a4c8c89c13166a4cc9124e85d86458d2d25f8b4a962f25745e58d2d2ac8675993660c5b565db86b39221672dc5d852d630b492a1836acb4a9639860d912ce62c872cc5a4bf3f42b45084994a2e42142e58d08562c5f0a689760c5b85c9261661a62dc499721165c46f97ed98e6059b16a593d0b90e65fac60b352c575832f2126332c197e13a1692fd871ac9b364d5)
(br 174
(k 9 12 0x6789a9c21752ce444c196a6883e85b9661ab5d4c1ace2ea59d430c8b5e296a18cc8d90bab86ac9671852da5dcb3a96cb8175644a1704a18708b7186b3b56d39721991925aaea438c39970c3936c1a2660cd58b511eda9a72fc35660cbf1992c6898c8aead7865cb51b234630ed599752c65d5950c52cb997730633e24cc1b56b39aa1871893b4e2a2605996ab69ab2e6614c197e16a30ad7aea30a1995dcc3b5660d674a44d46485b9951765a4d50e106996e4d4bd0d32e46888886fb2e55893306ac8b38b3b225d9aa48842826c458b72ce888d3b8a12660d59354d90ed306cc8d92b234e5c98311317eca90a31218660ce107097244464b2a4a8ac8368b7122308558c892660d113542b2c685c8b36ad352743925c4ccb7e6a42845a49124c44464b062d255a962da5a42dcb696365cc1a263562227149ab9e2222ddb52fdb113516e72c618f18ab59c2e4478cf1566a54b69c222ca8d4b4a2ce6acb496d715892d58b)
(br 180
(k 8 13 0x4958b2b463c648b72b22b20df60cc38d64d91304f9422e45b8e638ae2b4ae09710c38e6c2ba61874f4a59593064f8e098517a70b161762ccb389e9132dc70b326a85e85e832a6159f584dd21418533a949922e452c30c9face167306b0b2a7092a548325252ea2ac2ea64ac21755c41c2cc92a17e284c917a6a9fa0ab674204888c91f452c63d3d25c5b8c79831562dc674bab66b38b39791ab3069e9832ce25dd530e2dcd50b730e60cab6645b4c49251920d62ec2fc8993d332366b892613f704ccb066a8d79871ba55b162f22dcc187159f1af1bae1aea18f375871a61262dc10e449923326a8c399559cd68b7224928ca9752f481172d5ac21ab2c69e99f3065d4714d6865cccb66baace38a4fc5e45b87d2cebab5e09e96763d890972ceba9423d22dc6b4ba99959cbf4a4b5)
(k 9 14 0xd397e33c6485e8b9142c68eb0bbb12192b086cc8b2ee59cc1b321021362a4430c91a24e8d32e4b518524a0bd5b4b3985694cc814a4e9591a6d28889b32b2ba85649d16d312615a562c5d4c285dd7530ab3b325c85d4b31c209711e568bd1722ccd303165fb663258712e1831acdf26cd53640d32d58d0c4ada0c92fd6106f9660e621cbf355ab3f41422dda705eb1a35e5e5a71791b52f2c6ba6948508d98b71791ec648448625d52e464b6a28622c5bb326a85b89e86892ad98599790d51869e83a972284679da13637c25daf16e12e6d5d963d292d4634ca869cc4af260da51a50b711317e5645bb4a1425e4ac8b75d5a702ea8610a294b7664b90b70733225645b97e1b55245d1710b919e62c33da744c564c78c916e5fb4a08116ee08bd0b7366b88b88b88bd755a75d46445f82fd872dc6cc5bae25d59d3165e48b306cc9aa6c8694bf306654cc81791425f8955d5ab4a41762fc5bb562ea1925fb2a6a9fab18d38284b3972325291990b19cb6657905e4508e66ab0610e60c1425d8bc96724cc19729496a0e2ada614614bf2b2c682fd8d17516e59d992e4614ba8b39852ea3c826d11050b1a5d4b92fcd5364664a582fcb38ab62c3324a86497e6ab2a1662dc12cc197e19294860cb316e0935c4bf355ab3f53f))))
(br 137
(k 9 14 0xd52d46c9260b967cca93d2dacb8508d933c4f43b4b50b52dd830b90b90fe5b4b51974d4089664172e9a525a878824cb7354d94f5b30688688cf2e42cd6d3b46e81726a8948a9172c7a7a1aa33c499361fc679725b4ed2d40b562c6a85a8b6a22316c7b6206ab1eb896d69c16e6a8b90879aac7aea9e9b205a9da4f4930b68b93b43553d2cc699e2b18679970bd0cf3b4b906a8689724985e56d1772dad399e0fa27a5c96d06999e6ab2e5a816a2e5110b68e12d45b4c59aa498354b309333ca54f4d90b90b916a648a696d3542d41664d9aa34d3d3c54b093058cba96ab29ba31608b2c45682dcb91b331e7082cc5bb3aac9b26a8b1862cb19c25b4d4b1e2da3845b99d0c39262dd610b75d5b32d53d5a44dc65cb932a09d384648b919ec5826ac59752741b2244c315227c558bf4dcdd18b19926ad484d58b2742fc6e8d11929b8f10a909d18d13e645b35d419e245a74d46c5652e4ed544312708c5a221b139e6258b30e60cd09592f416a0e116a618bf62c9d18b0936845d5594dcdd026d8330c30c5f9ba2ea594598b73442e45a99e768bb97504e97a5d5591d22e53519f2ee1662ad8b2e60b713a58d8b1cb61c61c67cc3b1619943da36fc930e126a21e61cb713621e55843067d8b30e58c8796630e1a33a4ce8b343cb724d970364e116acc96302445ab1667c8f074491444ac9566999e05b4b5172285cf2c66f813a8896acf9871870e790f24c4d9872d407d2b23c89d24cd92dc33258d9d385833555d)
(br 112
(k 7 10 0x24cc1ac60ab1832dc3066c972acaba52c56b1a2f42ce4985bb4e624b95655d29a2ba584b924c528b71b331e2c2ac90eb69ca1aa30cb0824c5b9a6354619567e8bb8c5951272ac81ca6a95662c2ba2b4d51773165b4b933d4b4d418724c5b96a16aae8c78b705a926ae9aa16d354748a127a5a8d69651692dae29862d2574d524c4f4b495d0b4aee5a47f126c596334c5dc5b4575ad2d4b29865b827d652ce5a4c93f529)
(br 117
(k 7 11 0xaeb2a2d4dd0dd4f49a84786445ab065f85f96e2ece5026d3d2d40b69526f8b52fced2e42ea6e8c69753945947297552c395695841362dc1665c97a6c85c8788f15d5ab1752ba5c96532414a5d4c18d630cd13b41611e2ba95d0ad544c94d424c0ba5853d2dc689ca8782c45d4bf1425a4c9016ad5ada2ea2d4b92fced0b94f529)
(k 9 16 0x4ea6a16936431659c59cc5b4e16d34cb9a86488ba9a71366caba6a8c68625694f42f2c693d2bad384e96d1694f465c49983574731a5296664a895d644e506aaba30a624c18306bbaba4d59917730633237db35d41aa624c192254410e6a9ca3c45d4cb9834e5a543c3064e8f11354e42ba6a9892ea26ce567c13a3956d2a20bc96130ae99ca2757518b2daaeb1a768c18bb9893940d53b4e506ca7a3b43b5795445dcc1a72d285dcbd2da3826d4cbb3e1b369d0f5d4364b6862ce50e19b5395894f5694942d430648b4218b52c4a82d5a73a51118d1776d4c1ab21a6175174d9069926294364b4b1e0ccaea594d9444b50222ea96d5d4ae96a33231eda8b6b622dad384998f199444b6aea6c9aa9e814b1d22fcb569436a5a9aaae8136c196a3c53d19118d19e37ca90754e47886bc931360a1354970f96d4b696a0932d478a1eba8488b5594ed1832da06a8e62d5b134e9e865cd59832dc6f8499a733269aea72ac60b53b415a3245f96a2f4fd0b50fd59c9a833c8709eb2ed987885a89d3b47e90e4f5a71672c2c8b56166674bc97760d7543c356c782e467a1e769351ba2ea0b32f2e298f11ed5876b0e5f81251b4b95e424ad59665886adb305ddab32ed99c35d4594d99da3567e8dd59d3907e96a16a1b32c2cf8cb98316ae1aea0ad1b32f53902e929162408bd17e584b56ad251bab48ba8c5b1e5945285a42dd7514a675b30f163cb502ea5497217569cc59895b4b512213d69416a5c8f15d50f2ca7682cc479e22da684ba8749262dc2d4ed1652ea166b6992949fa3756305d55d0d3aeaa88c1a7276862c488d92eaa882f4cb8a521eba860ccb8d95d59f4e42ea6cad2928dd564c3)))))
(br 161
(br 142
(k 9 12 0x39a6759965da536a31a78aee18f0b565c31c5a9ba534322cb8c8a523222d4754b96d5772545a9aa32ecc8c7a52625b51994d46ad8f1d43227658f2843f4e321d750c79974a4cc81c6cc9ba3ac38c75a525a8ba8dd1d653466438d7530e19eb8be66c8c78ed29a3acf14f45cc1b558d975d410ed59d60af30e192bab56a6aba3323c43c431c654695b35dc6eb32575670c4b560d1b4a6cb3263559063c892b2cc8399b20e62bca904e864972d78da90e0952dc50b462ce5b8d9274648fb382d9aee3465dcc38a9032476ace2dcb55846ad293ac364648578eb63d4d5d53302bcbaa6634e63cc599e26cb51660cf63c2ea638cf37ed186d437d99199264284a90cb98e38cd95d4dd72c61c56b2267459b32071ab2ccb2e0b334ccc86a92527458c354b31632e45d634674b684c925634f103ecc70d32d45eb1a5c4fd0c6b6e02b4c77041aada98d2e5336cc1991da715b572ce982ccc71a218e7d8355d52e5b365d755dc2745e8c898d2946a8f116d0bd644c798d3f4ae8c3991191312649a31c763d755354b)
(br 112
(k 7 11 0x2e54b16d30e7ca6a3f4ae85b4ae9ca18b30e5282eca56cc649fab48c799514a16e728d55345958d32a3259127a2e25b4bba9612633cac824cad52ce513d059cc394a7e992b698732a2964f5650a92ce4f5b51cad99595a42d2d99670d9ad23acb7056aca648c58599caacaba8689a8a6ace56519)
(br 117
(k 8 11 0x4f55d1ca6ac5d876aea648d10d92ec2b4cf5844f4679e208f16e768d58bb19e9a82ce3d95a2dd3d2e44f4ac9632965ccb1aba5943245aa6a3b4b90644b127a59d3307298b33d4b58430e59cc4987574b4b561987e86ad673747b31d111751593742ec58c574b1324fd1ca8c80e52c43c9112b2ae9391592ce61d691acaf1666882bc2d44f4b395957459d391acd116516a27a59d692c663b5616a1627289e9595a463cb38cc8c7b56395594e407b5ccb4a7a5656333d0d)
(k 9 15 0x4358d065ce54356305d4c731acba724cc0678b362cd50b33755d27a197346c482f5892eeda86ac9e96ac5a4a0749c335635643b2e16a1426d5631cad1b121b337e6ab1a6accabbe0d56641aacc9a31b56758d18932a37c675b36adc715d125344324b765d8b01aada99758cdbb1abba1ab486449c919354928dd03555d244294f11ab2ee32eb9a7286b420645676ac6ad871caa681b2558bb3a4baac62da634ba838d751ca7c836472956126664ba98ebb8cc92533d4b0bbaf21ba30e634ca8cf1cabbada0679e218e654d58cf38d2521ebaa720e55b4356b3a9a1aa2f46d4cc8daaea62cfd43c29a5b58731a18d6d478aea928648bd1ab59c31665d6305ab1acc8e552c39559435690e50c69993f4199295195d474ac63420f1494394d2a1abba9631a4345d5af09290d0d29aa888e56ccd1aee1ab5b4ba9ba9c859d4d2ca0e361cd58c58c498d6ad59068dbf356c699752c1fa2a461cb5654b29d2868728d594b2b219274a1a049b4665cd9aea19278cd9ace7ea1e0a5434192789b55d432ee186cd876ad670c5b4a34a5e9892da3466accbb1a3254b0c498b434312d59972f559495692bd4f0cba6a3941ab59d0d16d18d17abaa4ab4849476aea1255d4bc96d6ac634c3aee21a18d5d5255a5390f92221975d46c4f90bab1a30eb6aee0a51cac68bd5a5250c696536ac59970cc98d24c5a5975dd0d52c57419eae8ed52c9e85d4ed1aa15d2eac899e0c6b2e61ccc86ab169ead22ea7ca1e0395755dd8d46431abb8cf0625696b4ae9d22ee31665d6952c33c35ec59875a53d435630f12ea3865cc3b4df2c69c8929b227a3545d49c9da4644e525139434b30a5a4a0499aa62458cf16349ca1abb862d5d18b4f406b3726549715e498cf3558b02c6d49aa1aadab1abb858cd51e2654354b50df39589434356c58b686d4d19a53945aa7ac49754956902acd3394f9564b9))))
(br 111
(br 142
(br 180
(k 8 15 0x2dc30e359361671c25989b18d1c4b315a26c5bb5e374b51673f4564d7867d8959d5d18932a16a3244a983494c282cec1a7e61d5d0b50ceaceca8648a516a928929a52e43125c83596a2dc5f84bb6660cd56ac2d49f9870618f22e42d4ae8cf355ab7158b0638d559c30a428325852541b242860cd9694a5059dc5356ce93d2d4674c295d12a4cd7b35662c9eb8a14f634cb9ab63c674694c292233a6c8ce9972d55935589033a4d94a2d4d912a16a16a559ba30a30a2d5890b52f6ce9aa88854853c9722c2f6999972dc65c10a648d91aa1525cb56b3aeacc86a859dab2d454817e5a9aa928674d29aa17e59c224ac9ba2dc32e60c9b324b511317e4f4c19ab2a5890ad0d5244648d2952a6a1a05a9aac784ccd52dc2ea428b50b5494c94a416e6a8c90dd19216e324950ea5486acd9ace05b992448baa4a3c86bcb3b064cc5b826c890954945bb56578d32d561)
(br 168
(k 8 14 0x354c5b120cbb2253cc75d4152354b35e4c597b27a2e6b39832e42446ca4a18b3066c9ab362306c6852af6c48bdaea0bd9aac49750c68c6b6a316ca98362431d7525cdd6bc2b454836464a223166ac5e4b998b72cd7827459ca931c30659ca9435a5624a517b306ba9d62ce5e430633ca532a2ce5ccbc972cc86ccc19661953129998359cd51731d686859c5f8d617e59d8319ec5a7e1676ac59c4f4bcaf658da73062ce69cc18644d163cd519118f624187274c75e50d12534a04b92aca9250bf09b60cc707314a6a9921b2375111a51676ad8f62d4d)
(k 9 16 0xc199706ea66b38374c71727d832ed38b9254b3065d8559c9f8598fb32e0c319231c5cb0a4fd674cdc51af0bd94f6bca698e2e5ab0ad0851853ecc905988f3ac2cc5c8cf61460c679674fced4a43324c8b09291ab2e6e59d62521d6b38d592958c928b76bc4ccc18c18cf4a53f2d44cc758598c598366459d3f0c1999614eb62418eb386a9661a275899a7eba817e5d4215676ac999833242ea64a22a68ba8889a219e5d41924d8b72ce889d616d32262cd7870acec49754fcb5033cd556415a60d850cf354ed29a4d42d419ec28b3a7e6aa2248aba32e60c6256301365659730ebab0a5354b2ba0c35d42b55d1852ce167614a6aeaa585997958c1352b23d89759c5bb6699826ca526a5654b5d4c3b0a4fcb969c306a69852c616a2945b9850a594aa68a5a4ac68614614ad2142dc58c9fb125aabac589a8a519d31659c26c5baba05b8e6baa66c284d98f5340bf2cd6313659d3f35430a2f6d396630a574a593f2f6b38c296327e2fd791631d6266c291e0c72945a84fd853559d0c296623cbc89f9160d59974ccb32dc1b303990a16e5cb4e5ed3319ec285c8d5abad793f59d75065cc195952c0eb275674cd850dd30ae58d58c2a66d7860cbf4fd89664d914b05d4c92bab394b2b42d45491104e8a95d49a8a5324bf062d4b18f3846a96632410a6489514a31e6a97ea683246b02bc851831676ac952966a966055a22c18948d56acbf4fcfd)))
(br 137
(k 9 16 0xcb96331acc9631928794a0b715e33c5f94a428ca92ac48648428eab0831e42ac634d4d4340d516ec4a7a31a6543256d16d2b226c5ec6307514a5b8d30cab2e192b69b558d8918d2b2cea1a5a85a5591aa172d8833cb49aa1693559d2444d4354d89ba1727593a069b0a768bd9870d333c6e9aa06ab0665cac86a96e33caf062d975a4d31cb32eb196ac484346ab2a1da444915355d05ba2258430a33d990c388b6256904d9661632cd8919eae9aa1722945b85c9852d4665614d42d29b8aeb12133664b4ac26e9b214d30a0ca992a68c32ba29a575894dcdd14d0b2b322cad3854b125c861589052b1a6c4d28648a96a54d4dced0d49da3165ecb494a0679d65ecb48618cf43c635c52940fe43c19e87969694a5033ce15ecb4b0a42b1214a6a433cb91d214a274489ba88a1aa882e4a52222dc266b093702e4cf3ac2c299864a1ec296a9a8459691d259c30c4ccb314259c1d24e8b5152ca9594dcdd067a5230665c67ab216a2a4a5030c97166c28eb0eb099b0a618478a1166679520cf0618fe8781fcc359d850cf2ce7596a5c9da19743c1972ccb74cc19e59c5bb5e3060b32945c96d16e9985296d33d852d25a84ccc185b899a6a575852ccb48574b933cd935575)
(br 117
(k 9 16 0x4e4654679ab5d462cac9751652b21629ab561752a46c863abaca9ba063b2a4085d56d0ba8ea0a12c42a4cc95d2fc85654c93f45742e4ba84f96716e6ca7a36a306545950598b5364b4ac21322ce5285d4ac8d659cb504c96659cc584db065f98e6e84d49d05fb5617e21c2846b60cc709d0548a52ea4d49d2fc5086545294210a1ac4197e639927e8295a54e44e8e5aea5745a85a8a9664c59720b913abaac20790b3aca488b51525c99e1752da615a71732f261ca796372cb38615590a92ba59cc2adad998b09b04d96a2c45c8d616a11e62cb394a59b06639da888889610a5172ba8bc93d15a053cad6ad755853509b2ce2ce03f9729c9511ac21c5988f60cc30a1172172b399e76a1e0b94f4a583dace2ce3582e53d0a556427a5655d2a235b5656c0a11cc8f0ed16e5649b1592cc13e7685aab235b060974f43125c91e2d254416a2e56726a565ab0409ba2e47695960c6b30c2a2b282b28890e5a8534c495213d306c4aa208f2ce43a72529a216a2b4768a50a52a24e4791694f4214284b5564cf0dd1a2284568810ac8c66cc990b1bc662cb98c5b966cc7f026ca534408f2a5511a54e4ed11130a1faca969374654b48439692a42725848890e2649b16e5ab060264b52a22746326c7e829aa88fd18d13637539294374768b95947f0fd2722722dcb50ed1022dc26c2194ad289c8fd04386b0c6265112b22045b96aca8a68fd2d25856560dab2fd0d)
(br 112
(k 7 12 0x5a4a685b5890a5534e51614d4284478ad12a12a354892b60d52854d3f41672dc64ad20b74fda71591fa5a56105a5852ce688b316733ca563c27ec596e2ba64815b634c197233c6dcc7614855445ecae9690a10b493f634b921c4fcae8daad24a9caacb120599ca6185a4d119e31ca50c187f62cb70a5ad23f4c95350d033d394d4ae8ae9352da15d6255939519)
(br 167
(k 9 14 0xc59ba4d42ce6e9fa1ca3f4a684e4b09f2534ed43c2d2a897b2ea0d595a60d675845a5371851851f2a597b0fd5a58b494306c494b14d3f430a565895441422b474ab65340d59dab696a4d4dd4e45b4394b08acb1240854959325694342b65d4679ca3241ba9ca6a5642da3e4e50bdab633d510b3ac233c6aa721fa52cba96d2ce568fd204acad29281b4d505f9caa68b50e50915445b53916d1aa2d4acad26e86e8b5089324fd4440ac9bab0a9633c7e8bd8915446345b45ed591d260d5b29a0f22b23698d16a67a7231232433e65d4b1c35655b1950d5564cf19518d78ca6859d9516717e9298d58432e71d59625ab5a50d2bc0913946c969354a682d4749362ca5b4638b51c4dd0544ba8e255863936768324af17e0f6639fa16d2847485d4b50ed2d22b5511692da9c8e210e2b65f8b11b216a364a11d262c9b04796731cc59fa9281aa664a12ce11ec58e965c1fa47b0656d0f18329633253456d4b3f417e7e98519e4942b23a58d17e21ec2b12a882a2395590c33a45fb12b4832a27cc69895a5970448638bf2a44da9ac1826cc71a209b2d463ab230c5a4e956c564cf4e50d2942b62c287ada0cf30aba863aa22ea879da2724442b412e3e575272cba1e9a8ba8adaa24e41b24e4a8b5643c8f07494a296285350408c59af6ac8791e56b1a06ca964e5a71590baa960a526c69a72d39837044e4b498359d6d0ba93604db0a4b8cf54460c679751d259d393b5251850ad98319ea8a4a5a42b22fc729671672a5691690acab65a58d1cf615516240c32a45e460d6d26c69867d6d306ac8295793a55b0b39aa296408c687493652834cd514a395595a539434b9)
(br 172
(k 9 13 0x4e9ca544dd05d58532e9a8162162c2969624b3394189394b093968439452863aea585853b50f0c59612d47282c452ad29e82c5391ca76818ebaa961da394bd95b5443e4674b08c756d392752504889a8a5274dd19203256919ecb9a658cb50528ad932c49392c272a1a2ba2ea728b493909532a2fc5a9566e8b38ce9675a4c29aaae8355514f51118b0e519d4e4bd9512740b54dc2d4d55a53d4942c258d8d0c2b12ae84898954426c60d6d2ce18d1b448b4233263471cb3af667c6198356d390910d5a4a2dcb50c69aa294b68d12cecb850ac62dcb50d50951362fc8114a72b120a135417e408c69953126a96a16a6345b94a9cad28695e0b4aba3129e9aa30ab398b32e9e96d0d3adaba82cd3d584e50c299919eae865c67983615750e55845d4ada7276859cc2a7e136368d3810aa889b614d90aeb0a5aa7a1855d45d55101aad3922c2aba76a2216d30a185574b6aea584e546409d2eaa582d58b5a460cb4a72b68bd97330617b59cc59a56143167286a8589cac4ad29e86242f6c5833d0f18ed3b0aa8818660c9b56d393b5251850428b56155d13f13f332ae8ca9671426d43065b82fca51fce55a42d2614b4b0a574878adb1a6a90a32e6149f865db51976b4d5ad272aa2c4821589183061b4e62d7b6142d472ad2928cb9831ca33cb383566a8a51cab6ad205f9b360d6d2ce9f865c9b0af17b2e64d8f6136c1827421ce565cc356d39434b9)
(k 9 14 0x9a94d1ba9c859cdd57423c0ed2845a8d61892cd970c29c15d42cd5d2d247a7a1661da6756134e1cac585a8e51352e48f0b49851cac489c972cba962ea5744e4ae8b51b35d5292d21fac58c5a961da614a696931d6743c0f2395ab30a33c36462ce50c91ab1a63958b18b584b55a45d41026c9723940d6b423e5ab3642e4e52d2c58356e3b16b0a960ed2e41f2768b1172949614e5251390dd5a42d4548c9172394b48ae9691cac1862d692ce0eee588f0fd2d263b56056ced6ad391fa394b4b2ea582cc52b560fee58e5b065fa1a26a2ea2fce50b6aba5a471ccb872b42197395695d50f13d0b6aba1af33d3d3541522d4b327e1062cccf3b511067aba31a3062dab497e32a74b120b6ad25f94b4e50d0394bab06598ba81a73946caea3f5a1063575395692cd970295973225b5753942cc6c9fa3b5a10949daa691e1693a46482fc64997375a703955d2dad082d56d5a58916d26a32ad0863d955a467a7232a5b45a431226c991527287e9d25287e9921652a49c95d05f952729daa6a1a26a2e47c94d0b33751930d63)))))))
(br 211
(br 61
(br 146
(k 8 12 0x3e58d312d5a9630a1720e559dab6841c965db352d751770b69ca30a65cd95b57552c62456ce52ea17534ac4aee9c817aba97b21a27a2746390d6cd855446742f58516d33a65d770d597a674cbb421c365d855d54b1a10bd21a13a5cb5621a2f4e54e4356c48868bd5e44345eaf617a19231c65cbd27585544c356459c31a5285dcc6ada618cf52c0bb67db304386192e31d771f2d5859cc71ab19e6183249716718d5dcc719e5ca96ba86b4b385e8618c694a4e8cf52d852b6a8a9e2ee0c9624c6ada19716633cd91ab32e26a67aeeba8618ac94b0c6b56438b383c58f4f45e55930ca7ab604f4c35ecb9b8ea6aa21b20e3176d9aea16633d4b4fd1d05dcceb569c82f5b75442eed59853565e4d09e22f4c70b905ab465ece31a12eed59920e51e22d5a31a12eed599eba87c8e51891f2ba85c82e5a31b25cd855453d0c703e8bd31ce317b31a5d44dd771f2d58638d50c72755107e9923653f3a527)
(k 9 19 0xc94740c95dd1d1864f4b502f57544c6646bd272ea9e9b24345b4b390d27a72852ceb14b1b2544e129e44c394638f10d5a3a3acd92943aca79130f1295a111d0d297532a8eaa223a6c8619e22c62c6869cac785451d08eaba23aa8ace0f154513059cc71e21e2364e3475753244747288e818664a3aba92a2c61b20c72a46caa28ea7a0c9545132dd4d08993d664c694b0ada260c94cc3254b474f127e13d43c434e10b69664f52739416a394ae96329e159395192e40872cc5c9852ee87a4e17233cb685b5854f413367493aee33c5c89a8b68b7172c2a7a2b26e96a3c51305ca4e44ca7963035ecc912564b53741e56d1922745b9922849a95916e2782853510e6796a3c42cc5b4c894216eb38ca8cf674d95dc49c4d8a584f4730a12f22ee5988f2e53336422cf16142cc5c9670b52ce718255b34cc67a7e8eaea14b2ce8e9131136842a27085446c9922dd1d226c7a9a6a89385b8c2a4e38449cb1a7a14aa69aa0d937416a1722dc5e8dd365754d51309d0c494f172638c35442ba649e2869d216d3940e567ca50d51ba1ba394a50eb4d57521c53c5dcb397b57429e6a85dcd516d6ad592f61666745dd6d52d3543c356a783556d2f6a58bd8c329e748bb8bb8b51772b66385a9aa10e6797219e2dceb0bb96a394c35650d4e42ea52cc71762722ca5d54b04f49331ca5859aee1752e6d0886b1ea68869bab18ba95d0ba9924393d0a6b563946ac72a1aa5ada61831d0d14214b16a869ba75838dab1ca2c60c73a5ab1caa693f061ac60c7186b195d27e5ddab061ac6ca81d65baba4fd6727a0e55dcbd96d52d0d38402ed193546e8c36541ba8c9892f2528374e31a34ccd590e3a5750c34f52702dc2dca55dca69aa30c14264861b1e1995dd3521c2eed59b532e0355c5654d5aee56d3314d1d6a882cdab4fd6715b1671421772da4f9672cdab0bb93a30c65cc73ed4b474fd))
(br 71
(br 97
(k 9 13 0x9e91d49cad89e91d4cc3943c43124c949394a505b50f3949311314a2c6b69da21a5744e8d9163394b75341e2869d217521c588baab23941b4c69950bf1d2d285b4b3ab65a82f63ada516a5f8b10b51d6439ca86a722f65d4322baac62c65d56d0baac62ea394d5adac48ed05b5392a2868a5a3aad84e54f0baaf6654c599179c9318b6ad6309d1622949310d316d5ac61ca9c94b5b412a2958f4754d05893d2946acb51c25d416d56c2fc9e9676ad0d394eb3f42da564cbb0a1722959719ec295b0d90a50e53e5b31faba8e504e9b2498634d91fa52b42b68cb95b47434cd58e5197356baab2a5833da319f1f2d582c27cb56bd830a25c2d47899ed1ba65ec09d3f5a16ad7549c1ca5d43952724c5d4a599e0e55ec52c67dab5b431ed5a9ead85657518d2eab69f29c8294678b3975275852b60274a524c67b0a938679752f665c4f4a596756d1d0caaf619d274729a55e43946c8bd0ad97a14a2cc2f4c73b49d6155954525)
(br 85
(k 8 13 0xbf58ca79131632ba5d4bda4e0a7a965741b288ac65c8b1a4e44c4e4c69992ba5d42bad49bf16e43d630d913d116494cf0d931234ce313d2ba99a4e1b289966d08938b909b12223a5c9b21721c6938929366a84d9aaa598b21e07096a6a8938ba5c8e136493070b161a65d52738c49c8991d0b9355332cc11d1ca88826d752a2929b2133364cc9511ca14f364788b50d91ca87aea6a94a24e544ae8898a897549d11034c72a96a79272ea9299ec28878394cf1a62dcb18a891963ce1069aa23c51316326634c34c544a5714163294d94451d5345d47285d472972a78e106c90f266ba8698d95451303945e93d2dd610ba96d3b5111873165ed2549cf9)
(br 73
(k 8 16 0x2ea88ac653c89858d752261a34953d49c1634e4c70a5152938ad2260fe272494c71b25c8ba8e50f21364e89ca1a638e51b23545b86c8d543d6313910f1b210a6389d35410e6a8c73f43645d4c70ac9b24ea4a9386ca2659b4216a2a22d4c71b21361ca354b949c4d41365a8d9354a8a2638429e24a9397244c7099e08743c38c87a263a43943b472aea18e3946caa288893818e33d4f36478aea18e36551494a56142daa585a8c721c222cc8e524acf8e112521a21a0892e418e2fd871ca52ada9c831dab0bf61d5153c0b74f4d92a289ab60c731a3f46c90f4e41ca5fac6072ac6544aea1a18e2dd0f3842a5135344440b544d3529a394b70b90b394b2e5391132c61752a2548b521cad33c08521cad16a0a8a725850d0e52ba1caa593d2ea15d4f4752ce889666882f62f2b19672a29c85a9fa86813a4e50d344544545a91752ba4e56d16727a5c9593b51131ceb)
(k 9 16 0x93913093831c6ca4aa894a2cc5d4ae9f60b370c166baa96cb8444c716e24e2dc974cd8516113339416a698bf4d41722d45b8b30d338d27494f905f963226528f90bf18e10e58c8891333c33c4eaa22a49c89cb3e3f43f97e5290622210e44c938a669826a7091d21c899272cc05a94ac384e4b533ce319f0c3aa28e8c397549cbf0a509a99e53452c6c9392954f1851115351d17549cc701728890e67d1d31649c16a8894d44cd31ac3948e98b14b53c04e8e5634ba97e7c8b349cfb72c2ba888fd05e58d2ea62d271672ba2c670d7544432219ebaa2275b5e23a44c44c75a9623a1fa7594f226a8ab604e97556444cd91c2748ae8ba85658b1d6a898e1ca5745d51d36511072a9605298ea7aa292b0a1a258c5f8728f11b26786c8394ba9d61b2529a21b2394cf44415131c679d644ced5341d24943848e9132f416252d3911d24e3ad11344b308ea221ca408bd10d0758fe56d11127494d12fc56c8e96324e1a149c2ea58c874747096634629ed58d4a667588c89a90d4e4058ac676a720a94f55111d3651114b17553c9c8c69ab49d250ba96338c6aceb2b62b6599fa5298e06aceb5b50d24e15d2962a2d59d62261ca3f89e97531c830ba963474899272cd1115129633e8e862cb349d2533dcb1971c617e31c2ce638d611d26a63a6675814a3ad750a89da8885447894a9298e0eb16a3942dc45a3a8885d4a894a929b2c2b6625844cbd15b05c92e56cd52263ac3ac7486cd3315130eada2658cd92dc13a7c94d05aa1a444ad9d617244ca69aa11144ca68f913529a2227291d3acd92fc49c898494ac91d53c222a8a26ad94d12518b49c2f5133e4d30b19a6058d9117b564b3a1a9c82b259d392a28698b2c60b55d4a595d2a258cb9444eb09a8eb0eb4454b052c9753c75aa20a91728894d58d1d1111635d40ad3b46ca22a8a262ea5644449cac624a32288b165ed2733c63))))
(br 51
(br 97
(k 8 13 0x21e4cc5f9ca364b191d544788e51750b694f43ce524c0e543d6d3b42fc7297514b2ea7894a0a89751fcad97e2a236472a7a44cb75342ea6e8564a543439407f2fce5434b705b452aea8785f8759ca8695a9c85950d1ba2946c9d22da3ac6e86eb2a4745346e8ca1d624ce11b243c5e8ed2cc5f85f84ca1a6eaca1662fc8781dc59a964f42da3f97e869ca09d2fc2cd0f03b8b352d1d07f1632a2c885b4bba722a54b27a3a50d294fd0b31b32f653d850585c732ed597b5dc21ed28b6b1a5ec1755dd4f2da7885b55b3f54b10f1fa1761f233da3356c697b49c5dc2b6ac9775ec1a55ed59072ab65dd6d52c1911f229459b6632e675595dc33aac94f685754e4614ad82cc67b0a938294a5a9a0b918e9e94b2f2ada3a09d17ebd9790e517a1ca31c1665c8bf2f49d6155954525)
(br 85
(k 9 15 0x678914958d0f11255441c46785d94b2fd3931c3a4ac9b214d31d0f04b8f95446cc52a7233c1a692826d252224890f52c0d943ce927219e34c3b4a91b288ac632eb19b2584d50bbb2e9c8699d28786aa22042aa2748b997b4e50d14b1a14e4364678bda1ea8a4aac9721d226a5349b19e1ac296a684fca6aa2748a58a5aee27e2ee3758d2f661d8b18f2964f5633f50d232708928136889253945cd390bb3f42223f58b2e658cbf6440fa2fc439ba1b31631fd8d1fa43dd318d21e5eccf0529aa1951f4dd4cd7500dd1aa59b0aae89f9853b511151495590bd9750529b2c28f917533d254f52712516e3f42222dcd92ba29a5cd516441b2c296124a545590cf29a222494d906ea223161b2bda9aa8a7a2a22a43129294d3c44cccb9faa58a78fb1421ba3e8b19722c6438888ed0fa1525299e0a10fd2cd4b2c6cb84fc6b07e8a971c8724e0c71aa5b8d95dd335d51d00a93b4cf1ba888e95441332cca69aa788c285dc930b7166998bf19e1775d44ccb319e6aa6a1632cc749ba1334451d36513)
(br 73
(k 8 13 0x6a82b26a9b22743ec749fa5d8564c3a7258c4347e8a152c1ba50aea6387484e8d921eba833cc721ea58364d50b693d09d5d5113b431c698cf1aa86ac62c22ba4f4d5048a223a4ed0d92961da275390638cf3b49eaa292878831d51444928575772f69ca1aac97209e95a52d4d0ed1ca19e2dd0d4e42c69e84f4cf16e2ec3446e98e2384e4baab218ea5a9e8882cc5d8b1374fd3ac25c2e47899e24a24aac8fd05ed854953d36413a395110ba93d634bda4a68843ca50ea26c4384e8b91fa21cb313c87aee1665ec99891166c69332f63649f21ec282c5912b216643a7e17213d2945c966679aa9383f4ac863a961aa74a1e14b2a25754d0a6aa2748184c71a67ea1a7085d4a68d9354354d106a9b25b80b95d5112a4374d933d13)
(br 217
(k 8 14 0x24e4586b0b926c614bb8b32260875d4749592262cdc302947f07f374c70fd23a5b8b358c26c598374bb9362ccc752d9709f0d31baa786989f8eb2dc18b2745c9d63189b04e9d64fc8b4444fd252fc7f06889f2cc63849cb694f3f409d5d46a8a54447ea3a05c9b293951494bf0e90d33f41668899d7541fa444eb1d23169faa227e9289635b5629e3ac2e44942e48ea7e6a85458b374bf0bf0eb0d549c5caea56431c7e84e8a50a50fa6aa4e0c72fceb1728885293f17e2e41726ca225843acfd47453ca893f0d918527e6aa4e928665d8399131d632e3bc354778d621cbb0eb2b209f1423545bab252d1d31d33)
(br 229
(k 9 17 0x4197e1d6598265751aa5d8698eb10f1d65986a9761d60bb2ea92a4e17e89b424086392509c8fd1aceb0488a89391fa4c9252fc8310f23a44d512ea58c87a9a21e749390c3867aa25d52749435662c878d656cb19fa598a89751512ea3f52714d0fb3f43f46ca4a8e9765285e45091321eba8e9059aee1d6869274e420c3acbf1a62cc879270bf474fd0bb17217e1666787e8d92ed270baaa252d1d4953507318e1b22a27e9760baa72b682ece905d8b333cd50c699e86ac65c87e9632963525b45ca7a0dd31c5caea3162eed597e758ae81ba5d8d31ac2ec679663a4274c397ec882cc6b26634c354cf0a513a2e46a8fd2ed7549c1fac38bba962c65453d0364b317e6a8c494d2f24ccb198e3325e46c972baa3a0cf0b934d510b336513444272528bf09c8970b916231c2446c97e8886acc73f46b3ac1b28886e85449c9632b45449c963444a531c9b04baee226a6831c5ca22494cf34c14b475db2b61d22b86654b30e56c879270488a51255b5271c20ee2fd1d6ac6b1130fd4744f90f4cc24e2e52505c8c747489927444cf2cc4b04345ca227588e87724e44c15a898bd24e4f9a626c6346c826e4d90e9394f1d60b958c9394f13621c2853d474bb07f099222284eb22613618b142889d644d6d09287f634444569d622658cd92e42a46c87f1d61d6365110d53f51d2fc63)
(k 9 16 0x5b8bb1ba2446785d9631634f4534bbaea8e858cd316e0f92eed598b2c65d972086a226789f16e7585d91d01ca759622e4cf06a8e92e48e9764189e11d1d667a960d51ba0509aa6ca3a4d82a2ca91d27a5643ed756aca58a599510d5657b31615a21a9c8fd19eb19d60eb1f23f95b06d35410a2b4bb1066784757511d56458d3d364b92fc0b929a3a55156c3ad330a921a10d544ba95a354cf44c1aa05caea52c898eb28486a220eb2c48b33c49c354b91d61d627847475a225643a47e8eb20c872ec4d8574baa2226cbd84446a8fd21d1d2260e91631fd8d0bba4e26d7b0e92226c97215926a9c82b4b91ca2843950d0d598b3649d4447e9d65f809ebb89727e9389b1d61ca3644d8509d65f8b197544cb713505e4eb2fca797729686852899a2614226c6988b2a2c7a9a04f21e5989a8ed29a614d317e7481c4879a210e43c3f94d30a698568768768952ccb9113434cf058d0d0cf474b31d61fc2a243ca526cc707f1272ea5ecb30cc8e56fc528e52ea57450aee2cdab2b64d8b090d22cbf44414a5f89703b4871c25998e166384d33f444c1d6458d31fc2f6bb8eb2269982c22e4b31366c8c756cb712de3))))))
(br 91
(br 137
(k 6 9 0x9f04bb0ac68a52da14a30ced23abb8eb2d45842eac29aa2f616a49859b32b0a6658c12e2cd3321ebaa6a0731162cc558bb9aa99a3a6c86c90d05e4bdb2aada3a64832aada3a6ca221c61c61dc889224cc7590f53551)
(br 95
(k 7 12 0xf93946cab2151494868694c390d4e56d0fd58cc30618a55dc9f8618ab1b27c81ca6187e8d10ab394912cc15a4f413cfd16a1ccd92249302787f2744944fcb93645a9c6938548d905a89d1cc16aae9631fd771ab0b51b271a7e2a2ad838c429b25981566a9fa52a3a1512ba272534d905d51d1952da57463214ba9fa6487291d365ab1fc5445b44e53527a5348e9b207f544c356ceb)
(br 179
(k 7 11 0x30cd91d62ee56cfd47412e8e8851d627a5995b56456d1d1d663aa21d6564b6a720bb5dc356bb88e9663acc70354b918612a2151d2cc975745746144e4ed1caaeaee56c2725757713956cc35642ba869c202e4528f2bbaea2ee0f24baba2b6a8a3a0c34e4ae9d63f83946aa663642ee869c23160a6aba3f5ab0ba8fd4cc6cb66bba3a3ad3f)
(k 9 17 0xd583a4e111d18d2da4948695d23ad5ab2bb814a3b98e22c0bc972d585ca663b8fe43cc31d60e52ea0a11d2448ba8a11d252aee27a3a4f91d63f83b859a6e4fa4e087966ae94d03f595324eb0b90fd2941aa38d5d2c6caa4e14d21a574e515d0734fc939633f4e102cc9f9af6545c84fcbb9fa52a4e12e186a684b8a15dc5993f4741aa938939632e40d55746bc9f9fa9394d07e992394eb654b15d423acc85dc3b4728b56155d0c28b35741d6c5aa28ea2209727486a4a086ababba7233a1ca30a5dc599aaae8c293f4745dc9f9daba83542cd25544b198d0bb9aaae859859b0a166bb87691d4fd752543ac9f8ba99917524a4e90d3940912e475a22ae8d086757524a33a8695d5dcb19734e4b15642a223a88814a2e4d549d756140d958c2a46caa28ea9a10f30c30c30eb0a4e6c9f23ad3d06c87f21e5c84b87f13a1772d4c356435414d62d511773f50d3841dc498ed26a4f42d49c84fd513652503baee4fc619fa939d2f989c82cce51633f4e10ae9851ab4fc9349c324729d60ee2ba32a294fd24a3161dce52ccc30394b958c4fc294619421860b93946a92659a4e1ca7581562cd771868e89f83e47728438c31c932cd27255750a10bb97b2cc5753f1f42840ed1aad5aee5ecb31392f6869722c2708eb027e3b9a6099aee58c772cc458963ac1ca435350ae98e768d55dcb19720ee3b49fa4e10a75926f181b25293f2842c65ec9323a2ba2ea8e8e54ccb30a13bc16ab18b1a4e718ae97b2ee58c18e3ba4e4a9561da47486886a720499665dd750b32b6a8a4a61ab20e52ea558c31271864b81a2a8a3aa681c6939b230cf915156c758459631272c61ccab1d61272c65c8729d6384930d924a1b2b0831c4b8ea10d22c770f21ccfd30cb34f42e416624c9d03b96a61ab20c59fa869c207e8ea1fa3c9261267189f8708b324c528c31dd273a44f))))
(br 97
(k 7 11 0x2b25a8f15d439429e72b1e324acaa214d3946e83954b29437458d0d63c2f46e82c4a5b3e3acb39cad085d4a88e54941ca2945aae65dd0d5653910d0dd63c58cbb8a597543ced26e1dccaaa210d26ea89521da435390750878fe529e210f434e553416d3954b0cf166166788b55d4474a7aa233e0cfadaadb1e5dcd0a729295a16a16a1632d53943418e9c8b5494e9)
(br 73
(k 8 14 0x152878b50e12264fcd505a93321c1ca8c872a4e25c4f024a3b57730aba96a2a44349294d3c4c9043cc2a4e384e509f9360e95dcc296d17730aac93d49c7096a6a96626e22216a929920319192e47089e0aeb0a4fd2733e4f8a7a1e6a97624e544b18544ae87295d0bba1a569d6d583ad5162d670b924e1aa166ad9634e42ba938eb0b52e51124aac86a8ac97215a758d097749c564a78285c729e93b4605a9425c8eb1c632e87ac6ba8050a6abb9851272c6b68d1354b5088952a8a2667858d0d0ba90a16aa78684d1aea5452749459c3b4b50b55742da5645caea3c9da374c385d4b29da375634e4152768a79baa8a221773b42d42a4ed10d2ccb91ba0a9434e13a42ce5d5512722ee2ea5458549c4e4e1354c7)
(k 9 15 0x17524a44cb1b1a5c80fea597244c9109f96a2a4758a88569d616a16a4e4b195a354b925ccf092aee19e5454f0768d54456314f2ce3246e9d629a1335657727e3ac33c9f8eb59d1d2ec2964cd7727e2a24fca592205aa9eba848aa24fcb913344c9f13f1d64d8474b90928e92223bc3f97221d8d05c8ef1ac91024a4a96a2a51d1d605a8ad1528e90e1672b46a8b52e444ceb25ccf1630aeaee29a44563474759272ec4d82965a95147452c544a5ab65dc9f9720cf5d49fa4e26a2c667ca596743433c47489aa21d6788759133b412e67b1ea68678a50f10c598ea8a3a49d252b41928785993f0b903f9725692e6988e9270b916a0eb2c644d0d2b49711d24e3ac8b33c59ced26a1da5a8dd05a9a658cbaaba059aea769351ba9caee1d62725d4a5534c298e8888782b69c93607f25c6e95b20c5998e10610d5dca6a720875dcb534ce912de30938eb25c2e435469a4e44c9f0bb1272cc758375272263ada120423a4645caea3a419e3ad0d24e9c88e8598bb05a90e67a4e92a6a0fa24433c869d612e8981766a9221791d6ba96a2a51d09e97923a5a83acb5574355390ad21a35475aa25ca221aa0eb25ccf0ef13e1fc3c98e2722a23b9630c70c71222d4938ee278eb2cc58c9394f1390e544449d252c449d3d09392e1fce92eca505d4a531c3c431d5147433d2707599e16216a5d454a3a16a5c84fa266985a853d4b4e4a893d09c9da0dd53ca50a89928e88e972ba98e88812e6493e1d6678384b107752c899a616316367d391e223a3ac93a7a29ea581c6e2a3a24e1e24e57734292aea6395a04ba9e49c7098e2cc49c898e134ce912c226c68b51632727588982e58d1228e92734c1522d51d0b544c9382d48729644c939a64f84f87712213749ca79722224f4eb14f2c64f4488eb474bb04893f27c9b18dcb)))))))
(br 91
(br 241
(br 156
(k 8 12 0x18eb69862ee59c59ced16d3946ad3515b2d292863cd502bd835a42bd5b0ccababb9723ad0d56418d49cb1aee18e758bb98d5dc50b469fa4e2d2b18eb5d44d4728b4a4a27e1ab63432ed5ababb8adaf686ab218624aacace1253944945650d344434c701dd6d49c4d9aac196204ea4a5740d32bcb5435590c189f9775e43e591494aea4e58ce90e513a58c274868b090d5b4b19861b2434eb1592ea1c611249b4658c644759792d25857b0ed1fa06c8ed1dce34958349cbf)
(br 146
(k 8 11 0x17e5a8fd1ca435690c1ac22da52b565d45e812e6a8bd2bcb5059b166d4b690d395690869861da434b90869725984357b2ea5282146a85c97b3953d19d435690af186085186cea1aadaa2ac83a62d5b35d4b384f4ba9b22fc2845f97518933ab38d28ba94226c5f9676ad8f4f4b55a45e4b393d0c5b3a10d675672ea4f5691674fd5147413d2758d02e4caac2c69ca0e32d5751831836340c94dcb09913f41834dce92d5755dc2f262cb0b1a5d42ea7e9121b35d4b54fc27ec18bf1755ec62c9e82fcbd3647e91227a56427ac59a334c5f98318d4fc584719775d4b55a527)
(br 176
(k 8 10 0x56585060dc72cc74aee27a4741ca7cb1a35e3946acb54d4729f232a664c1aeebaa4e26a6148eb46ceaee4f48e86491d5dcc19127eb321cac689e8ed1d63b45eab25b46cd1d614cc99d694619dad9867567332d58688d90ad3ec3b47e9d2d1aeebaa663163b45d4fd0729c23ad0d4fc5b41aab68eb18b16a89a7a18632a35432a4a95212a4f4e5384694695c30af17e5aa268686493d17e5d45e86ac6ad9559c2fc64aea7e8c331262d6718918689830d6718f4f5af17e34cb547569)
(k 9 18 0x6440af6150f5645a5270b4ace112644bd844aee4e82cedaaee58c9e89b17e6c85082047917eb48b3a7e5aa3a266133364b306cb8259c0f69996374cc88d302c64989e34c7d14a5aaee16a0b3b325aa3ab4a2616a1c22e42d51335462d3d0324325595a4b506158b544a94340af3555924e4f416abb85a9da4d5135d4e90e916305a5772c6709273a449cb1a7af9858d771d64fc93b060698855a4e10a891216a9f863d692f24fc95475670eb1670eb6451d2fc166bb836ac89375dc3553f49c758bb8645771912d26392a2ee5fa3aba8c89832ce1d62946197e16949c708b48b11d2c1a1e045830cc75a58b191306bb9c227a60c5f9d6868c88b4ace2ce5d458caeb225fa3ac49fa0cc9632951d1fa5740d55749aa4e18e364eb18d2c65a4a8a3a448c18639d61512d2b3a3abd89e8bca3a2b259d690ed26a074aee5a4aca4e44cd5574574b49fa5a8a895d1791595a51d069ad2545131d6868615832ce15144c768c193d2da7e816d5758349c58cb4a266a91211d03245cb16ca9851ca75aba1f2b6b222ba3f49e8575132ce4881131d259cd55dc75aba5a47d0bba264f51d2d5b10c5862d9549d832b25b4b39133226a8c29131d676aba0c8b2ac182ee3acb1912c1ada59cfd0c2aa23645a9131d69e8644192a895d59c9518d15d62cb49992fc58cc885dd5d2d25aa268e844c759991cabb98504dcaf5641a65aa2639475ad20af56475a7e1aa13a395591d644d51435890eb08eb665b585099b4632eb1aee1d61852ce6ad990ed1fa9baee185475695ec1da2ee8e83647eaee23a49d3f2d26ab6a0d92d28e8fd38c3f49ea6e448bb8eb2d223a44c564c766461449d3f07d1420891f41f51d14adaaee6a833abb96949c4f5134dcb55d511))))
(br 231
(br 137
(k 7 11 0x3f9831d6b185dcd114d325330ed0b69da475771d62b25b41d2ac9da4f5852d459c274e91631b36d4c589b3549d4444b85dc718d534c88838cd31c2074b2a6a4c5b426a93aa6aba0f9584c2834abc8e9316b08172bb8ae91e56a229a8664c5aee33257585474444c49750c58e67198311d175312aea661854ccc194a6a9b210d6141352b4d944430613a3b49362c1da5489d38c3450d53551)
(br 95
(k 8 10 0x9c96124a3e4e51773644e56324a57486aee2727c85297729ad2a725756d0fd1ca2956330c5d430ce529a4d462c9a82c29995a9e961585952ea5b4fd325110d2a72869d60eb26c09e6c87e8ed16a1b250a7e49855873061aee5281cd8316118c619d699824a9f9b22a43e49116a040b062ac9d294e349c0fd3249d09315630cd91b34fc30c548d562c618e3364635672eaae86452958c6ac499b34cd7722c5589b1263989b2d45484d8a116a6ca7e448558c32941634d4585753f4a88d93ad1d)
(br 179
(k 7 11 0x1392660fd2da728394ad18e3251113909331d0d3ac394189306d29fa034d9d3f577093306625ab2f660cc4aeea6aba31253551434e101aa57aba17b6153d4442ba1d6a8b1258419933aaeaee3ad394342f636e6945d98325d514955902154d5442eabb8eb0fd4fca895d0d51b20d94ccad2142ee4fd752c25c8f22ee1775d53f17730a6242154d57418e316428c3535512551d)
(k 9 15 0x58ce92ac2a225d270e927a7c8d1a7e0fd2ba749755ddb3043492ab23a4bab663663ad8714d27e3ada315d27e56461475a7a2ba25c3854d3a58b24c1791d2bbb661d6d1a6614d14d2c63ac8f43c2ea0d9634f949caca4a16d30c11ec287ca4a938e10c31c22226c9d62ba3b42d45dcd51853555d0c298e76aea888ccac213f3545b4ed17732a3ad0d4e4544baa4aac8f215d0d508f5d4aea4e4b83b89b0a125c58c895dc18b58c4e4baada5dcc35340e124e6a8ee9f81ca3f4869864789b3acb10b907290d177355112c20d55452556423cd781f2b29cab081126aaba1122ea574d108f31ced4447e825c9f9ca27ea88fd49527062d511caa6862cca9635349f9fa7092a1722ba31c4948695e2945749c8f91864fcb51253655903baba3f45444fcfd434e1025c9f8e13555d27a3f4177364e31fa08f3647eb1692a4e74b060771271c2448971d64984b8eb30c1c64ccb984ccf96ad270a693f2ee4e8bb94d3f45aa3a24e3ac5dcb08b92da4489749c7592614a5347598658aea35662c7c93f0eb68c5ddab5d4869391752f6929720c74449c8ba86caa29294234618d5ddab2f61d66196211d5d42d46390d177355110f92ee9292aac87e8ae9251392a286ab258c1f45c8574b54d4769251fa30d273a45347597b1ab2c62c649da331e5ec7b0c59d658cb6927185475fb0a897b4941faa8a1a61a7a30a394344ed0bb8eb4e4b0a1a2f65452503f4935dc394eb12738c5742c661a9a1fa434729d647849c7091230c3941ccb18c32ee9c94a3b9620aea9a5dd0d0d51fa445630ae90d444b09255643945a8448b53b47e85a8619223f52549c950e10c28eb44492ab20b562d6318d2ea0d9634f949d3d60c4f))))
(br 261
(br 166
(k 7 11 0xba894ac62c4c193d62c30d0d13d0c32c4a113d26c13f2758b2523568697e7583550f2ce0c193612a3a5775a42ce60d8b049ace60d775744f431d671d2a8a1a7086386a90a344614d5991169356ba9ab1ab62c5790a31d6725426c21ad59d61a35dcc59632ac06ab2259d8b364930d930cbf034ab1b166c84945a5a51aac590d5453d47410d14ab49521a334c1c22f5952224eaba1a60c36549d09d38c352769954dc5a50d54513)
(br 156
(k 7 11 0xb397733aba96d3b45b4e526a26e9285a8d517715d4fcb49723ad0d564274b182950d30c30ceb0574a14dd272fc564b192721a2e4938c3284b384fcbb89b5650d25c3b46182bc851da355590c8a6e5b5272245dcb690d0792e4ed1ca49486b061720732fd772d26194a26a09358cba98e3945f9d658816a275251951692d50d56427e5dc7c8ba97a9ba4e58ce9)
(br 146
(k 8 11 0x21ab482ea5c817a6a90d2bcb513d1a5624ba9cab48b384eaf65d42bc2146a8e54f46750d5a419d60caf0d918e5ecc356d515642ce578c306a9425a8d917eac81aa365ab62d3d0ce9a55dd675a4356bb89496725421a4d8499ab5dcbf4fd1d18315168c2c45a5591d2e18ba86c87e8d95dca51f218d2ea5087e8d93a53f0c197b05296a2b2294d968d3d1fa0facead29b87295116923c0b55a5832c438ac695106c8b534d690c69b25a4f94f41fab489f8a5544e962d27)
(k 9 15 0x142c299d43d5924e2ba1ab172b38fb0d593a94aee1b359d3f0b382844d96763d3d17e5a81e5b31365dcb18bf365694742f62d51d0a12ce0719976dd1d5a4890b50e33066c94a8986a93d1510325595a4b515132a5dca94340b93b45dd3544d753a41d62c65459527ec896924e15d6542ee58ce124e748939634f5f30e10b13ac93b0618e1772d2ae9513841aa325692a22549fa3ab387584fccc9516451d2fc252bb89ba4e3ac31c199645772d24a89f9692ce5fa3aba8b1862c5a49faee869c20bf434eb18b1754dd2717531e58c2ee4fc892b63ac528c32fd1d624fd0b29773540ed59c9e98e2fc2c45b4bf26a09d3653d62ceb0c6b1608f5747e8479372c4b68ae8759fa3b4bf60c2d49a8ed3a5270c2a7e30a9ea3a06495a9a862cc29b28e8ed1690d92d2449aa89859c4aa3a44c614b49c630a23c44c5c87593d3223e8cb91ed7858d732ba7d83b5130cb9ab214614c7475676643b42b276977294635690ed1fa9fa6eba88686390d3ac1f4574ba9da035583574ba97e7e8ba8ae8a53a53549c364544c28c59852ee489aa2d5590c71dab38f20b49fa6a8bb9a2324b392a0d52d4434a907516a16a16a449aa6c97e8e8768ad2d22d46485a9a20a52b65a95d3541aa9e8528c5b2a5b5350d514a8e9b289b3a23a49cbb8e909d564b18bb8c723a3ad6713d23a2a286a261da3f413d68c44d7b6542d4728ed5645a4c297b2ce8eb321512d28e8eb15144d0d24c3a48693d13d47413a324951d6b389f8c59d649c5d42751d24cbf13d0633b432eb18bd98b18d1d0cc8d35a4a8a1a89bf6070c62c9d49c89aba6a88996d3163ad3d09b94223c759fa24e44c528eb1852c6639da1692a2898eb4358312721a474c78d2975113544a508996d4347e82c6898953551d1cab489391d4fcab62511))))
(br 137
(k 8 12 0x9a8d91a613a364b69675dc2d46645aa3ab482d5692ba3641f214a172b3aee7689ba6aba9d230e664332bd8cca669a98d0eb0ceb46332d99835dc3b46cb42ba862cb50578bf2d50d0648c317e5aa3ab4ac20a49aa5a8294d11a60bf58415e4995b674b54342d219d5ecb33555d0b4a3a43476aa22ba044aee13a2e44d966ae9aa1692942f6225692b66a8bb95b2d25aa3a266bd9652b4184a50b3274294b52da9a9b21da1615dc5856947413aae8998574932d4698c39b2bb8ccad26aaea88827a948429774cc0d119257a1ab49521a61a6342244879333549d5746543b43b4a913a7186a4ed32a9b8ce8b9b5262d0d5454d)
(br 95
(k 8 12 0x1f24cc13f59c89364294b08f9395590bda4a43461c43569266b68a6ac6618394a685a8c944486b060c960c2c23f4728b518db3186999d61ca338eb16a3162d9360b316c618eb23c3641b22d8c31563b93a6c8d1244b30ad27a3067e87313f26e58cb5224930b91862942ac619f24fc758fe0ab2446187313518659813a599aa30ca52d213d584eb4cc30668d251aa1b2224549722d43061dc5593a529c69386a84289b1861ccd90c32a5872ea58c59d3f09b2c6b48cc87e8b562cd908315630c7f0274b18e65a85a9b2718558ba81cd772ada3055aee1cdb3186999122ea5a47e8ab186528998d93ad1d)
(br 179
(k 8 11 0xbb8b49621ca3b49e8b10589fa6490d3ac3942d25dc3acb4977624fd0b10d2a7ebba9a18b5a475ac2869c20578ed1d6ae86155d2a29ea222ba544574b4951624b086cc578eb575394340c33162b6579a627a4345e9cab481922f4af21551495590c58eb1aa2bc851695843326c8d516a33a534fd1b34fda52f6664baaee2d22e56109fb160812b40ee4e9726482cc7305c906579aa428f21695840af20c970f62cc25c599924289f8aeb325d5772551d)
(br 193
(k 8 12 0x364584b69ca5743543ec12e1ccd511e938c32c4fd0ed05988f49ce513d1fa3a4d91921222ba6c89e80e925d5d2d49c95eac8ae8ed0890769225a56525411e5a826c8f25c528b32c40b56545caba74a4e6aa220bbaea2eab4830d5b0af27a39569545591af31625c6d49b98b2941dc4789e8598fd2c4e31cc32abd823ce327ab099d2da59b0e1b25a5510c699d2da3b8674e31369ba7e2c8c68e52f65d4584770755f35d4c6b5ebba4e92813a728729862c20bd344649120734e4a52bd590395893f43f4bd8bb8855a4a8a9a1cab09c23ad0d)
(k 9 17 0x1860b4b165dcb9a4a5852706a8c32c25e429438cb9186d197349c30c5aa3a3ad75047a3a2a24ccc31d6059b0ed997307b35ed1a4e9e82dac698f4e46ccb99c35d431ad998f31670d615640d51ec528c368cd78d7ac60528af1126a8c33f43242ee3e9aa4e86196a8e849c932c62c2619621ca24a648b09b22f668cd5172284e513a2d4528ae9c60fb0ee23da331e998bbb2e09d1ca6a8d3254ab023a434ab5dc75b4662c931252ea266b0986ac83f57709d434b183646a8f624c61a4e0d1a4e2bcd50af1865a8619b2ac9d211d61c4ccc31d634693a7a2785c8b517736e71c595af26e938558c311207b68ce186ab664f8b48a12ee5aa3a0b958c4cc52a4e038cfd585271d6ca9621372c2d28ae91d21acc867511272c69730eb05a4c2977355115749a8354688d9444b0a3a1a5614ba969494664b495d1774e50d68c614bb96903645aa3a4359d0d9b0a5a5754445a4d2975494186b9a72cb8559b3038dc35a5252c2c5ab20d55dc2d2bba1a58c26a2d55d1fa30e5a4a8a4a1c64dd7549c3b4869250b08e332e35461aea2e69c8869255a4b515d26a6cab274824ed79975cc58c2ea718bb49c86b4611d16958c26eb4a4e3ada332e4998b0b193324eb9858d591c22c61b2b4a3ad185356324ec59560baad2c685d527614758b185a51d5d5970e362c49c1b25d585474b18eb61db30d79632ec58d971b34ccc34f5f3))))))))
(br 71
(br 241
(br 146
(k 9 16 0xd99831ab1ab4f46ad671971676ac6acf387298567c93175295b305d16a29471434a9e9832ced5b163065d5610bf4358f5a42d2c58d594a2b69a86ad6930ad998352c0f92b661856d6d3946157552c21abc97b17b18e3165ec86a1e0a531c122869aa5782f45ed3d1da3945c93a61b0aa88174d3072b129e83958b2eab6872a1a0c72f45c8d50ceb12868b69a536a674ba9c51a27558937e1b51a2c4a7a4344356d6acb513d21a7295e16a0f92d472ada1511a62d472b161a631d372f42d472a1a61ad2ac85d5b53160bab1a529e21a631e294f1534ad86c8bd16a1aa16a69bc20cab1e564705b377c17a2e5b34a5755a42544383446395e30d5b06458b5ecb3a9a21a15e1aa31c6cb662f6c5bbe0f1255c55a55147465cc182b45a85b4b52bde11592ce729750c59b567c33e62c8765c31c67cac9752bd370cab1e0936554d59dab5a434c2b6d298d0c7b1ab49ca5d46346157b2da1ca31a69ad2f38b4acea584b819e618c78c1b2e5c92e2f65d4a561418d3446a95e32a4dcc72e2ad85e91d19559c7498d18d18b6954b05eb4a11d1fa78b1e4dd755a55153c2f27285c8c71892f278aea0d198e2448754462c17a2d4d3784c1831a6d4bcb66788b55d4634d189eb1660d515a42fc30d8d1a618f222b0861af672817935ed5ac25aaea1a65d5693e527)
(br 136
(k 8 13 0x2d55d0ba952a89da0ad2ea434eb15d49ce500b495e5aab2c294d3a458c5d54f17549c544bd8b196a0ea545753ac2ea544a55341592d475aea29e3ad51614ed31c44cb18eb2ba308b911632a1855d4b92d53529a2da2fce50b494a7e813a5f9c62e45a8b19692a26158b16917514a2e5911692d599474d916314f20c24eae85b4a517549cfd0e516a19f62416ac4ab2579134343645a95d475690af0af16953dab33223a53d5156d992ea5755d21a5d4af063aa25a54f2261753651d08693d2bc4354f226475d50af23a44c3654f20c1912957514f2ba72adac29aa0a79632941ab2fcacb2a5aa1a1271692c6c496aae875963163067b325aa3a6c81634f5af1f25a4b50d794d2a4ed0b51b258c6bceb29a8eaea32a0b15a4acada0b3ad286b121d65a5751751832ba2bac59752c275a9a729a20e516a4755d2261a344d510b50d12268682ccd51522d51d1fa395690ed3e41b28e8e5534d3)
(k 9 14 0x8694f2265b4c58ae878aea3643c4b39512151d1692a2394a50baa261a51cab4951434085655512d20f1295a50e29e264434467a52baa3ac78b194f14a2eab685b4d315133d133b415e3945b486a96c283954b56c3565a8e511d21a34c729ab089a7a475c524c1132d50d06996a8eb1eb483645aa3a44c2742bd0f0a553c6dc6796744c19e2e4d91e28eb0a172366b686c8a516a899590b6868d6d6cca589b25cb3b1eef849a520893c426cd91672f25ab8a8ead2ba8474d91ca0e51b4af1a60993943c46ca3a44c8c94a22676a9a6a8c28e10ad9692c2ac8b4a4e9e94d02b2c298e5c9273b41632eaae94d3549aa2602f6ac8bda9ea8b0a58c1e21aa5aab20af564b1906b4b122a25a54d434e9060d5153c2a2caa3a0306c4a1a7298614a296d98bd98b2a25e5353065d42fced31ceb16d1d616d38475b3a16333ec696d2ce29e5b5610eb6758f14f0ba98e1666194a0832da528699a35d5b343c52cba8a89752942eaa585f8baa96499671672ea52b661b20bf664d51a62cebab1e8ead21ca23aba85d4a898e1b2394868c5b466194a0d5a9e14275ad254460cc8858adab18b1a320b317e4a8a917a8eb1e14f30ced534fd)))
(br 166
(k 9 15 0x99474bf1a2226698b198b1251392a286b563562da62c6b1952da62da360c999863949d14262c5883953953c1e2868e53ac3f45750d316708a8a261a22a217e788d92b51d0869a224a19158cb6a1a6185450d3848985f8d30a88f1344af09d1fa2b4c34758f0e50e54e42c63f5a932a13a2b4728b15b4c309ca1a3f4eb0a944da124c1d662ccf053cbf4e4c59a2364272a791d3166384e4694f11b23f46b06c93774c67b4662cc30fd2ea36a1a34e478a1a62d6304e4e51e2869d610d58c0bf6250d4e54f226d082a268a1a1511fa869c2095344678c58f11fa2a4bf4748984947e8e53c45445b4b1a723f50d30d8f2940c72942fc2a4b38bf31d1d36410d316679d67280a567ccaaf2645392ea065539434c6961394ba9d62ba14a6ca3a68a220ba98e2fd6302cec197e63a720a52ea9c886929352b189c8fd5b4c59861392c41522b45297e67849858cc594a2eab6b066389c90f142619d60915747895144ced)
(k 9 14 0x12747489aea0c1aa21ab31c7299116abaa4e9285743b55144c1b2a8a3a33e2a25745748b60c5e468d915d52744449c70a722ba4e4ba84351158c5d40e5435594e4c30ae9aa8985746c8e50c73b511072983634395754952768418e448b92321892d46ca2624e3651d03550f5d4e906c86c96a6a821a4f4895444dcbc9513b4474d931d111ad30636418e788879b2ba852cc8b523a46c8bf18ed998b0d938c30d8349c1866c868cc593a63ab2a8a4a04e98644d510d952c1da17230cd94948883b48ea2263849cb910f1723a4b54445295e11d1ecc73558312718e34ce325c49c24ec886c8b52e57508e82d56744d5d19f0e516ac19751510b5575a349d111a52ea544346564c5991544baa4e9299ec285f85b4ad394594ed0588634ca94a618728c629435b562b2c197e6885649316d34a655832ce6385657b2c20bf655792da59ccf43426a183126869ca618528ed0294ad544939751ac3f89331cfd0c685ab2a868c59ca4743b48e8c590d39419531ac1a1a9c97e26a474729b209c8b5664ed26a5841955e4b69674e50d33c1672d4654c6a72688b1899b662a22ea5456716249858d3902a4a5694ba985545833b4c7444eb1750564c33b45ea720d91725685696d3949e82ea2d52733c699da888ac8564d298b30cd9159394306ac861cc19c6a7a721c627a2fd8d05fb1a728b6a7205c96d2d5615d527494f9)))
(br 136
(k 8 13 0x2265d49d1526489f81ac892c63a4dd0574dd44c3069fa3a6880d68689f9aa5a83553f364b92ac1d24e4ac8fd31a574292aeab235aee13d5d4aeb0a5a82d4b3aba26e355510b52a23f4893244f413a6e94d5745482ee86ab2195434794e4729a25781f4b904f4b52e5611272c6474e300fa285754749532407d33a9395923a4a93d17526e749ba09501f49549c6b6741724aaf20af5640b98fa4eaba9394f3a4d52ec2c65a8d902d4d52bc16a5453d21a759271ac4741ca869d615943413928559354af0ad21a15a434fb10d2d4b91e458c2d4ae95147422c5d4728fa2d52725417227ab08689aa5a8344b196aae86a859cb91aa17255b3258cd90b921aa8a2667833a6a93a13a5445c95d4343548e8529591d62e4172a88528eb4cd1d59c7915117233a938b39791912ce6155d1fa2ce5e4a6aa28e92a2b22ea2cea8a3a2a22d42d4d117275a7a15d0c4aa25354f2b2578b93a4c7)
(k 9 16 0x1c2558bb10f09baa23c4728be2ea3c47290d1fcc30aea1a39459cbb1b20e53c44752915d2f65450d26e618728a8830c953950d0a8a267199e498718c711d1c66c8869ca1ca7894a2a2364ae85d478a262ce3c8ae9512551d15d434c90e5068a1a37467a961950f23950d5653911327a31a5eca59e24fc0ab1769f9c226c579273942ba358dd0dd53c464b902d46b67443ca11f69380b54d4ab5dc578564b53742e424cac8ac9791795b5352d4cf44c15626c7313513544c4a8b51b2898955dc6e84aa7e3e84e9f60cf13a578bc8d793f136e19290ba5a86789b364a1475750af0578951368e91363c1ca3642bd1d226c794a05d92a63d1d22664a9a14f0aeaee435591ac5349a95d0bba9e2ee65559434794e4d51272b217549cb512702ed3f564e11274f4a69aa0b52ba9b85645a8b9574a69aa0a90c33645aaea9aa260ac9132d5891861aa31c31d4d186a885dca698e324f10c69592bc18ebb9720dd1729a8a530d39434e907497632429a4a98e1771773246e9d25783583a4a562418f58c955340ca9d2325911890e9634cc99553cb6a1a6e9862c60a559c4a94b6ac72864a7e0d5284294e953418f5349a9862c61d259cdd29a6384fce929664a1a708186568dd17a869d60bb8dd5d4951d293819230d671e40fb2cebb98e30c95474fd)))))))))
(vacT 175))
(vacT 160))))))
(vacT 115))))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(brp 181
(vacF 181)
(brp 163
(vacF 163)
(brp 157
(vacF 157)
(brp 151
(vacF 151)
(brp 160
(brp 175
(vacF 175)
(brp 211
(vacF 211)
(brp 193
(brp 131
(up (br 142
(k 9 15 0x1bd0949425e5870c7afaa897718757464c67d9903f4a12fc70a521fa3845f8cf1deb08be95119936408f26cdf44c11e5a9a50585b323cbeb2a0b51fa545cf35e4d91e3125f4a1354bf0af1362ec2fcbe86cd292fa3f57d3845492647b5e675951971953f5b5255870b4966b083f4b34a4751611fa674baafa2fa508ccaa22c25f40df2cd6129c5f4b0b221312fd2915c19d2d470ac25f45b433a5a87eba6b094e1aa5447eb222d217a7ea524781c2d896a5d47e8e783f4956541fac88bb3555162d8f58c3f436adf8cf62c2d2548e166419d544aeb320fd674baafa5858752c6643326f9c21be34a63ce7b561be1aa5f895332ca9fa32a15e664d50bf2fa5a815a624b512a649c2ae815e508b53246c82d44a95e12a6f85794216a5f9aa05fb32614850fd2542c2b18b1b4a5a9520c31632cc559be1aa5f416a6a9260854a45c992579c2b48708d11951bd494b90df1b21fa2159506c99e1562e4df4958b05799e2e431664c855a42fc5d8b90b3384d906f8b695e598cc97e7e9aaa8ace1a23842ce644bcaa23bc24c649c25c82d4dd1a23843643649b0b51b27786c8ba9a2548c79c25c82e56d0d92a414a654929920a737aba8a5199136929b2a886c82d56d2c659cc93f463ce12758b0ae9a20e11deae85b4b512ab482cc5b4bc99d346ba90e1692ba59c8524a5f9fa64a5212218b52c5f96a3166c8c8852db331e5aada0b4942578c89996cc27459c5092209d26cd962d5102855d2442fc5596a1720b24d9b27786c98f3841664a8bf058d290791b2da98b2cc6d42ba5fb164984a83797e325950d415d2a2c5843ac62e2545b32cc6109517a2d45e45f8ab15e17e2ac5ab16508254b69662ad675a4fd3553f)
(br 112
(k 8 16 0x1631634a45e8c3b12585692ba5a95105b9b22c6364a8a7a04d9952da4ea7e1d23642541cce92750f09527a061274e92bc2c2c39675f40bb96343cb733e26c5993a18b43d772ce4fcb717a26c599b21221424e95eacaba6a85a42bc58cb3a1e63d95059cdf33ebe8b716743cc796a21e63d6530c584d90be96132a4e858d652ba0af16aaeb2a0872b4598a159d2932412a2c4b72ba4f42dc9b0b70b2ac65a4b9b1e574b32fa6a9fa3745b4584c59a22f4624575610870b90d625493354af16d2ba2c4354952dc1bc4999e0d15b4a68ae8b695d5645eace1593553f0acb125854b2ace5)
(br 152
(k 5 7 0x58ca585a9ca3bccf0ae96a648fd0b705296e26d8b58ca5a7a05aac6c79590a517630cfd3c4d9)
(br 137
(k 7 13 0xed61ccfaba535630aeb0ead8ae8c3ad20b51b20d923dc133ac7ac6b6810f24c7335e2bc87ac6c38166c397e12224c5a89d43d7703d8930b54cdcf2c2b3aba0c390f27468aba76833aae8cbac65a82dac79af58c9b9b29e96e2c6316b68b6833cc685f8df3ac67c6f9cf12e5aac6ba9da067b2e2c23c463d8b5b5634f4a90534af59c4f8bf0574b295eb39562ca58d3719d30a594ba8bab0e0b95941be33d852cac58f159c58d373b551)
(br 117
(k 8 14 0x2ea574c90929726c80f1316a5a4a39415eae9babb892a7e0b3a7a4fcd90b097e7296e0c28a53b472a9a4f4a96240772d4528b193f4e462d6363ca597727eba9da17d18b584d13946e8a58b1b1e161252cf86e97ebb852c94852ca699278a4a9f93619205f9672ca72b166c96eb689e8ad0b6a7e61cb3862d3f30e59c63c64881136ca95a7880b963d6d3c4c583458b1bd2e5672743441745f8d12e4be9ca01e52573cc4ace58c2b658d8f5f424a26cc93c41753245fa7e0b94947296559d8b3b427e59d8b3755102fcb3aa252c544a593a0cab32b4ac20b34fc2c61665944da7eca85b8a132a5b5692c42c6152ca95d1255a56d2fd293240b54a4bf0a593a1692c409b5a56d2fc50a52649be374fd)
(k 9 17 0x18f0b72f21facf90f5dc61c2d55d1250d89da0b973d251bac5aa2b385a8de9671a561d390b3b7a61d692a2ad816143cd92dc5a82bc5f96a2446c9de26c0b3ada548ef2d412677843c5f96e3bcd908905991242aa26aa7a16a2a23c4c49390ef2d5a505aaba6a82a4778da43c2a47796aba8488b5594ed04395e05d0e624cd51b25b821cd117a549ca043d972a443cb71de5a80cf5d4529523bd9f2ca15d25437d652441874a4df1752da548ef16e5a89e95d02e551255a52ea5950f3b42d25782444096a39eb39be0dc9772c2b390e09d364568a914a9e8508b32745396511e2447516a294b10d92550f3f426cba96516a6e986b182c65a4a89b21672443bc4d9b2ae9aa1364e478859491544ed0d91752c25dcab1770c797732eb18ba27e3996e728ba94b072ad25d4b70b6ad2274274d916e26d5149410f544b48cb9670cba1e4fcc6b3a1635dc9f9672dc1772c6ce9227789b574d51791424f42e46896e0baada3687d13d13d644b29aa778244d526ce516d0991752742acbb19e122284d5544dd14b0728b9274296cb96743d5127216d2ce4e49e8bd39569494af05958f54421ebb9672723c42665d448b1e2ce5d50f544ed17a16e31e1720688b943c9d1b2c5b9ea886caea5a52530d59)))))))
(vacT 131))
(vacT 193))))
(vacT 160))))))
(vacT 115))))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(brp 181
(vacF 181)
(brp 163
(vacF 163)
(brp 157
(vacF 157)
(brp 151
(vacF 151)
(brp 160
(brp 175
(vacF 175)
(brp 211
(vacF 211)
(brp 193
(brp 131
(vacF 131)
(brp 111
(up (br 135
(k 9 15 0x2ccb9514708c390e16e13e10a5bb2e3be2720d54e5992a2cb83553d1a11aa868ed61cb30ed0b71666a9168982cc5f0a8966c39d62b21fac58ac8b082ccc33f4baa8aef8709750b49c2a295971c28a528729c2022d8b2843b47e90d1ca598c491eb68ba925514624434769422cd5930d9752c10d1622cd4d0b35842c24586362ca70618b92cc5380e5274a291618ca762c0952a4142618b910c5f0e10e527a434b929cab71c7499d14e14e30d0d1ec398c49160fd5d4354768cf6743b47e8e521ac49662ea22218ebaa7a166588ae90d2e42ea7693d21a898b29c2e087085c9754f42e4549da4347e9122ba1753165b9da4f4868e15659706a90d1ca3f4b30b315630c5c8be1fa6245c91e1ca5387286a8e52dc8c8a68b33f5a161d630c310d44c5c8a29324cc1854346a8e562415a618eb1662e52562c18b54475c21ccf172545453b444c619690cf1862e46158b54430c0a133cc31bd4543408696d62d6330c53545394a90c30c32742e4d506795a159214b097272a321aa14e648b4859a9a1893946c8284a512ab483944c966a6ac60588a9132599caa29867e8638534a515d564ab0c918e30cfd1690b9574618cea8a14d5447e8618cf172a29321160638c36545c93aa28a6aa2db8b48c499e3ad8b4345646884599e0cf1bc478ac972619ca70ace016d2725594a708972e4d50b385491e434a51251ca539a22a2092a8a4e8d916a3f46b14504ea8a3f4baac221aa5828aa6a1a4594e6482e45aab611e434ba94a534152529566387696d29a3f41925646143410e2f8c70ed2ac3b45291e11e3b42ea729f25346b2b45b4528ed21a494b930d4f)
(br 155
(k 9 15 0x2444d8c710ab4a9a35659c5353f5442ea3f5650a89da19132e6bd651514f4c344417e9c8e517d31a624b2952272625510e5312be965312634635692a45955130c7e831d9331270a1ab18728dd1fa2a20a93b56529a1622fc27e3745297e13f2c4c92bcfd44458c5945f4b298d312b19fa13f5946959330a30ac4aa20bca9a634c2ab65f539434584594b8a7e17b56c3f4a55452553c544b487489f97e2f2325932d27e82dd690b71dad282b4b71da30d5119f5ed4d0618b73a458cb48fd16e5fa7238e1791f6b08bc90d56d9f29e2d26946bccc9755ec59d3f2dc435692bc5c8429923b4324a51b31b35ecb706a8d11b23245292a3ae6fc1dabc90d6dcbf26d5102c46f0b71da36464936294bf3f5250648ad16e4d8c305b93630c6e8ee1220d097d2cc9b3741ba2dc9b3542fc4a9faca86882b44eac2494c318b09d3162849b2fce513f1672c24e82dcb093a728d52e5195141da4f4b706c94a30c2e4619da15b6253d5445d4514b489c8d96acba96e0d96acc98ed545251c236a34416ab4a723262d2635892dc64ce119318d28a4097316931ac48c35450d0ba9ca125092afa72a8a4e81b733e4daeaa29ba8cab21615a42ce5f4c696117b5d4b304e96e5282dc5d4b55a53d0bd91951459cd085989b29459cb74e54d35453430a528708529453454d544614b38b3a9a9c86bd4d0a6b6e67d73151152384c4ac60b74e421463a9a64c534c48a88e10af2dc896bd675a50d14d06357b5345ca8a17530c5986bcc309b3254d544ed068ad23645a4b1a721420d6284732c62ea3649cb56bd8b19652ea0a126d7b0a6ad258d892a4145122578bf22c59c534a29756dcbd9862ce598578992ea2f6a693631a624324264a516422dab2a5510ca9755442eaa8939594674b3813664959215955151937513)
(br 159
(br 134
(k 8 14 0x2ca56cb3a8a0af1d6635591591594e4ae862c62db756417e5a9d64756926c3ac7298d05f9d6475692a5890c48af6ccc59451d62ba5645b8a29921ddbf0a6b16c7bee23ac38a28d516e28a4e4bf1921691cac4ab2db9360a51cab485fa8a1b3192395696241d66cdb70a51ca57a7254ada29e474c585b41732e4d56c51d16d15a1652da5fb62a79220856143551d5a40ed62d4d3261522e4cf04da9a64cac9a2a285f867b162ca514dd0af16626c294b2952689d6a882943a4284529caa2832a4ca221512cec594a7597e1652da52815a375692bc4da8a649fa1d256418d39452ab20634852e5590b49ca3f495354564cf192c4833d8f16e189254136529fa06b22c5389b514c9534e1)
(k 9 15 0x595510a797258ced1fa1b75645454d0769d6ae8b396329e7e85a94f1fa558ba972c581725b8c5859d5d2bd515640a15d4fd53cd50ad09b2ce15159c5b54b2758b0fd4a4354c58c5aa23f54f16705a46c9d65f8b11bf2d262c7dcc5b1e6dc9b5b41023246a8e92bc5a4748c913a5284e8489da2145697215e3acb718b37e63c5d5d709d15a62db726d510728e91b25f859d9505fb32b49927ea8a9285f8ad16e1923b86e8574c93f43f456885355950599a20d6574bf39462ca28514b72b26a9c216d21424ac593a19d3742ea6e82c4574bf324fd65467a8a758312c58ac94f514312c58d55b4e506a85b8c92756d0b6aa259cad494b94642ac538354871321bc5147e8d90ed2ac564eb214bf08893a2d4444274b52d26a8a29291aa254c91a24d85f8a2a9e2d2515630534db916538c484da4a5a8a88a90ae9511b2c48a89712da929365c8654a2aa25fb162c8152384b91646e85c8ad12a5787719e0c61ec2e45599e2a2574a28dd3442542948b1ba6494e073514364085654fd4a42b46c8811b7326a88649fa3b5451aa45831862d111b25145ca322a2364a29521da7e9565face1b359c15116a3f470aced995607e97eb696916a59d290a89593ac0c997ed9a4a056a9e64a9ab38b3959675450b38a70ca93a4597e10e5396722c2ce5448b2fc688cf2b45a8b90ba9591da2ce8897e2e45a8e12ac24a5c8688b916a5f85c99214d63c5a4c9175565b726d8b1ac2d25b4fd1c256459c12a59cd53f4548c79672b2444768c693a264d51113445a8e6238e162c4a45c94506a8952e5191c208136a574952962fcfd58c2964e94515114a59c5a5452525f9d61aa34458c694baaa2514a906c9452fc274569a23551906f12e3125a4952961671326a97e7e8e16cc15616a294b93642e4a29a21af1e4444b497e35e6dc953549b2cd1d))
(br 179
(br 142
(k 8 12 0x2c603acbf3245690a2555d042b323dc4e86e8910759922cc5c93ab082544eb1e6144a8c71f64e86195a64a9aa285a5450664cf2d2a2ac21695757d05aaba36433cb482bcad14ea6a8a649c219958c6246554d1853125ed615a412a7097b0c929e2e41924a9c23b4bdac2a29520355c165486b261520d16f45a5a53aa6a86f58b6558928a0648a5354364b4b2ac5830c67563326c784a8d1179352674a932545534324618b90648a551414aa299e15ab48de1b2dc85a42fc4aa8a62cc9215255443ac25231cc914ab4818e62ca524a6c8665512ba58cd52cc5a4a70584639d6648c316929c8716929a31c0f22645a4aeb6658c5a5731630e6449666a92a15d354c984a8c91b22d5690a28a53242542bcc931e294d55342a42a24e82143993aa28c7324eb2fcfd)
(br 146
(k 8 11 0x2fad08fd53c684578eb09d34a684274af5ed5906642e5ab4f42d472885435590b92c2758fd5a45641a275875ab219ea78b48eb4f43ad0d5647e8868fd53d992bc29e3adab05c8a53642941e430c648d64e9d63f5cf62d510e91ca3641b2b485a4ad9627298613a1f65a4af3243ac1cc618eb68445b7a73c4e99962c2545895e06cb422bdb33dcb706c8d1274274c30be93a5ca3210e1cc12e10d254cf1d6e7b1637a6bcdf9b337264c12ec28648e95345c8eb15919267b9e0b36cc6484e94a2dc3a4fd6dcaf54545)
(br 140
(k 7 11 0x1c258d3905b96313a708b9514a881226789d099145204c71aa59862c9518b2555d1515949113a1952725349113aa29860caaba429650c916229a655732b2a29d66e8598cf0c49612445b53330c2bac49612e43422ddad2ba3742742dce117237539514e50bf1613322a2b285f973514c90b1b2a17e2b46eaca0c2a282744c9ba56ce530cfd)
(k 9 16 0xc78598c7295391392c231264d595742d2b6862c2753311659aba195122624b4aba0f622c57a722e62b545534b70a68a551459418e528c91022a25ec6f08b5cd452a4dd03ba9a2e4b0829c618cf534b09520f222c4e8d55740c962d4d312a89da0b963cac8a294a0eb5358b0c36dc2042d2374489aa3aca2965564624a52bc0c318e9c83db2618e214578c35a430d5b56407317caf1696cc6198b5140a72948b04294a274275a10a104294234569172578f68985447714e62c459d65b829a58cc3163624b0861a9a3d861916898c494d3ad69044c75b0ac48638688c318e898c59d6a6aa22d22da1ab5b54d2941a23a45c8c7295a514f0a53758514f395390b68ad18631d4d33a372375392c236a2b417e9c8e198b534c31bc36ea8ae6a295216131631cd292a312528569732145ec30cb098916e5ccacad2728b485bac256456c649592742dc679593955d05a475b1e31c36e8998b14e5ba9a18b1d65b8c28e55658954431c3245bac2061ad2c78c708714e18e4e9922dc1924e9d2a6a8a7085349c84591252821c375952b65a4c916e15623c538b717e52a8a18b2842b4224b714e648508a531ce10a50264c914a5f829595169514a153431cb6ab608712a2444c97e13235969374c30ad14a0a52fcdd3acfd4340af1163acb196d5a50d0a52ca7684ccb49867282b6cc875aba9e82bc458a72da565690a51aa9c8eb4341225c8488b530c7582e4d516ab18ac9634e4ed0599867296e1ca1aa3755d1da05bb0aac8eb4f427a3b4b68dd1d6c29690e50d893a6ea9ac58618ab1720c35a46786e8b93ad8b0dd1ca4c8b28b91aa1ca3746aad21aa2e4911d657a1aa8862d4d2b65a429a654a117d3162d437966b182bc5f8c764c1b5295395354f0a518e0294894344e97e1122844c98e6e86386394213a31cbf324eb3f511))))
(k 9 14 0xd098b06786497d3eca95d47e85d46e95b39411e284e516d474a915b17d18b5d4eb3f5110a906e8eb584fd4345b4474b69b208f3164b8f93947ea4a16d3b48e8528478618c72da889da11e18e7da3a54829a5f4b6b824d84586e95b1895349b14d19e70a1a2da8c9ca09b2326e864ca529a332bc98b474d9064a9a374324eb0fb175284538618c721c5896d26c53b8218e354894442fc354638c9316a6a3a2e25b4d299919963430c648bf0448e929464a9a3986185287b10e6385297e325ab05284d9d65f94e869fab1858cb897947456c509714940fd595110ba9ba8e833c768fd594b8a4ac58b685c91234a2da2b5850d495e6e4e6acac98c68b88acaf6c2b1217e2447e82e4af56c678689d692a1a1aa3940a53f46e9321ba5791d64c65c4746e98d232395af5d57d5442ca332435952da394fd151152614da96d0dd4648eaea0d4995434fd1c25ec1f264a32a687c8b90548dd15a7d8e9352614ca93a2d4cc8a9434c90fd1525ec62d19205611751d25342ead78e926c3a5510b094d5ed1d1c25b42da3856143463c375751aa3162843ec6e98b1f2b09028cb1a2323a4cc89b17d1fa2bc4d9515ec19e3a5511fab88324fd18b1928cac21b90e5464b919e09b2e467a1ab6a4aa28284bca8a1babe87e9020a92941dc678142c688126cd5515132b23b45f405b5b523dc135eba9da5345f4fd4442ead78d085c8cf2fa3556d2b2508e9494584ac8ad8c481b89f312b695b29458ca714226c5f8b95b41723556d2b6e08374a516a44a2214a354728354dd2b64dab25785f56318f2fab68bd9632fa564cf99731e2c8a7356b693617e7e80e5615595ecbe8c497d58c9916d0b6959164102b695929c570c799733eb696316a5595ef18294564c71ca2b65c8bf5ec0e56557930a634be9612a5a143539))))))
(vacT 111)))
(vacT 193))))
(vacT 160))))))
(vacT 115))))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(brp 181
(vacF 181)
(brp 163
(vacF 163)
(brp 157
(vacF 157)
(brp 151
(vacF 151)
(brp 160
(brp 175
(vacF 175)
(brp 211
(vacF 211)
(brp 193
(vacF 193)
(brp 217
(brp 131
(up (br 179
(br 93
(k 7 11 0x2dcd55145645646aaa227230d454946e81aa3c8956f41aaa886aa8a2e591474af0fd14515654824cb49aa2e46c90a3751d5449497e1da034d95174c88b5515251ba06a8d954485055aa26ea3a9f83ad511692a23b434ca8a4aac87e816a5c9a63f4d55150f)
(br 153
(k 7 11 0x5c9a22f42ad591c2688bd2bc5b8c597e0b744c37a789392ea1722dc5fb1edc9715456d3b40c32b45fada7e82e45f8c316e312a8ab24c4758e14f40af2b4384b92522ac398e12bc2553f2dcd502525b8d62b4be9c26a8dd2bc384a88b70e10e12b46ead21da2b4708b52e4729566886f82e43b8ad37ca916e1ab31e378b7384ad0ba97137c12a708b143ca13f46e9862fd45)
(br 213
(k 9 14 0x6998f11d2fa0619fab1a526f8116618be12528a2c4c323d0f11d0e15143848e9451ec27a4756328a6195e1692bc31e0af51571544710df0c90509aa3251d129132a295e0c93ac529310b89aa2945e899474bf19f1be619fa2622bc514c334c1be514b315128a618254649fa4f45842c2b49455f45a4c94745295e708d6145172418b1867d632a28e82957134aa283c56d1453f4a889605858b4749122c51422d631951cf5c44caa27597e145145274789a223c1292c27e9511e2648728bd1ba474d120c15a2f48e9a23748b2bc1ca588b91131c22e48f16e0fd1ca70815a5b8816fd452bcd30a296117c17d2c27e8b91ba474c90b49395f494ada384a88d60385452d51d13a3c9a2578df1ec7f14518f47414563d510fe2a4172b69a64388e96e514bf14527a4798b0b1a7a1aa544b0a3a688d52c234cdca8ade8b09455941652dc5f4d35149f86153f145316c89655449905f8fe1ba5482bd9f31e43cd321d950a295a5a415e3c46cb9e5f82bca914534d9f0af09e95e2d2c391ec785151d4fc1452d4769721452d46a8ed23d0f5c427a33e5a45fa3ab185485b8ed5b46a85689d1aa69a8a948674beb3e362674ad1b24f40ad2fa64d4534ce51ba16928a1723c8585452a24a95e4fd1d38493)
(br 203
(k 9 12 0x30db916d10a2c5630c3163384548b30c325c564a28c334d9f05c8d30b12ea544d12ac2d4a28ed1fa2c4c343c0e1344618a58c32b269b3e2c661c38464a52b19590be9c22b261a8acf98f2bc3944948e96a2b2558cf8b51fa52d7d30c5c88e9523f470821c58a4a69a8a11d0c93f56311d05c4813a4fd5152937c5b430c69a7a0b1345450ac94534d250a29a63241745e8ad2ee08f58cb130cfd43c43068830d1d1aa394e113d24a69b3e0b50e15a41c2dba8adf98f11d1ca24a514d30d523a4e4729c2cf95e0579722ccd51920b53729e92528a5dcb917c58cac9452bcd31451da61a1e4988e9751ca2961ccd32c604f5691fa94ac61633448b0f111d52c515952725a4729a245b3e2d22b252d390fd23a1a26e94b5442c45697729619567467ca58dd4e4d1515bf2bc34416328a588bd2ee259a60b9514a882c5452a26895614544c1627091334c394af22d0f1251ba0b552d1d0ab1620ab39492972698c937c7f)
(k 9 13 0x16131623a16e17528a5958b2a2319d65f85b94511e6988e8a29a623a5146e97e0e7a8abb8a88729692eabb9a287834ccfa8a3842a23f4bf474df2ac13d10c28a698c311d1ca70b3e47847563030eca9713651d544cf97e11d1d6c385152962d3f151186354708709561772ea355451454941862e5630b9186aca7a69a1e49813d2bcd31c2b498727e1fab496511e2bc5f97a5c470a9612932a5c43746cb32394bf0df27e1cf33e2595e6982cd9d0ca969674d117d34ce151428aca8e52d21c234c32a578e1354b307e91d2bcc915908e8c6ca88e9455c4bf54414533e688a2951354af1512fc9f82bd1d2dab482fd1d2266c8e79d6a8873c9faa215e69a8aca81aaa8945474e10d91cf33ea296927e17e30e5788e9454fd515c493067545544b499509d2d23940d3665450cca8ab488ea9657aee27a0d31c2594cea8acc86486983446e956e1869b6e6fad22ca6246f59d0ca9d651470b6232a6c5915458b13909eb323ba5c57d52c0ca969674e1344294b697e0af4942f2588b5674d35159f1fdbf)))))
(br 177
(k 9 17 0x438ca9622fc159296708bb3545c937594e50664b91e258463dab5d4b28be8ba9e2355710a70e55f4bd0d5863d432da0bf37ca92725caea949da0c35d41a53a45388f38432258986be8d50b52da1c230d651653541aae09310bcb2a4c57d67c4c4bf19517636a5a82f4e1176b29d207d1662fc509922ee6185e8b51be98aea949fa0354b1635710664b91aab899505a9a6355295d414e6f8252579761757dd0f1be3847b1752da2f94ecf8bf0a70b91693852923c0b91c2538bb67c186878a71be0df4a597176438bf15d8f06a8b8b325f4708bd176a18ca85a9655f470b625841a63846a870aca7e8585b52cab4a52c3854472afa65d374f42daba8e9063c9f96219163ce934c5f9fa1623a4c8812a7e8d1644bc96d5d4d50644fd2c4ba8cb8bc8a12e2c885a4b13a42ee5d5912f25b4e534c6882dc4b8af1665b5970bc96d2e45dccb96e1975e47488f2bc599266aa1ea28b49610ca9b25a45d42d56967d8f13f28a3854b040976252988b3126126252284a715c4784f46c4b08e62e2654b0b221fa949262625e4b094ec380e6da9aa2e2356b9a8a2ea36a598ba94294a7e09b1fc538bc8761616ac1426aa5239aee5f82d49e9aa584a2832eba8b52fa5c9610bf5142a2498bb32e2d23326ca7a6aae21aa16a9e9453841aac782a4c928a1766a97e948f23566543556917d19517ec7aa231e65c1fab097a0648d174ca905d9aa7e8344af0bf63c34c68a7e5aa52ba8bb98d05a9324a470ae619526470929645452551d)
(k 9 15 0x27a1952bcb49d64756101beb8a7a8eaa222605eb3ecb8c6acaac819d5647eb3e929655a467cac9715145a5430cf87e9452bc3947e9452fd610d11ba21e2bc7297a1753b4a2b7216d39435545385594cd7727e2d254419d565251591c20dfb3a9aa26a88494768dd564749134e41c533acb876aa2ac8362a89ab6fc65d8f33e89a8a9b8698d511d5241ab2c58b1720a91fa2dcb10fd16662cbf3ac70ac228a5b45151d04ca3ac887591d5d474aa29fae60544b91aacca3a494d89b95b4b99610ba9da2a28eab23843f48eae211d1c2d58b68e10e1545596dc3946a82e2499aa6d51d0b697a92b7ec58494a285c9aa55830a5a4729655d559022dab44c72ada5e8515692ca2ca5b41ca688d55a4ab07eada4d4a296526ce165c6d406f9b25c8c597e8eae21d63166fc1da5c8d537d135941da8986f99f475610999bf6d4b298b09c8b51fa4cdcb5f41e2c48728fd5f4bd1610ef33e4e472afa708d88474d52c26c8354bf3f478ae2b6b0e0d55142ac758bd4943325f59f4741caee9711453161ca1e2514729565c5bf2fc3c42ac7286acb493e70afa5159f1451c27787082e468af262c871662d22e45a42ea6747d4cccb8b3344ab43d6d18b1e21390af5a43bce5344699561a2354698cf90f65db9068a8a70ab216d1ca5147e97e3bc1562ccd11b20e124cd543d655dd4b))))
(vacT 131))
(vacT 217)))))
(vacT 160))))))
(vacT 115))))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(brp 181
(vacF 181)
(brp 163
(vacF 163)
(brp 157
(vacF 157)
(brp 151
(vacF 151)
(brp 160
(brp 175
(vacF 175)
(brp 211
(vacF 211)
(brp 193
(vacF 193)
(brp 217
(brp 131
(vacF 131)
(brp 161
(up (br 135
(k 9 16 0xb92ad691f20624ab3946aad2708ba9790e55a5310b29c20bc8e1564b894e7593163c17221a64a620594d11eca73ac2ea4f4d113521a3f4c91aa438ba9653723843a57104c4d516a5caea6e4ab0b15c4574e16642d23a57132a86831c768d513d1aa5eaea07e8bd4c4b110d1fa4c47c9d2b8b6acb8ba965063926d18ba84f5712eada89e975665970b363d2758c1faba86541955a597434e905c599364654b49a22d26aa7ab189e82fab196d4f4f917d24a24e2c662cb93525b53d2eab4aa2015e2ecd55a4729669396d1c21621a23653d176758395750438e131ce902645eae26ca7a98abac381d2b1afa15eb6829c5d8498bb21dab0e8b96cb83d84e58d0b69e22747eb8e61c8738d750b91751715f4ed1ca7c817a9a85e9faba85e8434a732436abe832e558bd5d53521a63ac6988354bd2da05295a2557d2961991caca83258b36ab885397aba9fa17d0b92daba8beab2c987e97162c296558bb021db5162bab262fa1b9704b89d55d58729525193055b1a65cc5a9661c2bc5c8a50d50df2945792e74a1ab4a9e1661976f465472b12b486a8654d5192868688c7195325251ca1891955d5930be96d49429c625b932a5c50d05797565438c5dae27ead252a9e1b52fa768d0aba2fa6541aac397d1cc63c8916a9e82f4b89955a50d0cbaea2e22f417a86952b48f953c15d64cb31ab0da92565c65d95625691f2ac9722da5941ab15ebe9fa3125f45f4c48bb3541fa52b2a8685b4ae9722f4e55a47c9c217a3845958f1761cf29cc3ba61a217a162418434ba97d3447b29c21458976d59d60a513231e654bd3642ea6c8d58e11630d5ad26657d0d95d4a531cfd05a4791ab32e24d6331c574c9434364e54c567)
(br 147
(k 8 16 0xba87b9ba1763dd690dd0fd1751ee6e93d584b886eaa224ab4b0e1663a49e8f70ba97d38c7b9ba5a5630ba91d58c475610b882f464a4a528b95d4354728dd3dd655dc24ab48b4aba0f7594394b492523aacaee2b21ba7b93d58dbf2bc5d4748324bd32a8e93d0fd1ba3545e8ab72cb89955d49eaca27a0eb5d49eae6a883ad5105d4c6a3a65db95dd590375650cb95e23cfd27a43ac6c78928b29610b1b1a199295655d47483b46351d6e4708928e52f5595dc3b472a62778c88ac8f7316b282bcc38579ee565694948e80a92ace3316688578bb17a6e86491d2d42ed6902eca53246e9fa32e1ba4c58b036a5e8d6e383967bc872ac5eb2e08f1ece364cc75d54f)
(br 167
(k 9 15 0xba8f131a31a5b48e9b230e2bc6f88f1c62ea59cc73f41eec68d905b5952fab38e93f41fa5f47299765431c31cfd2942642eca9475753745e4be85c5a50c75d409931c648bd5d49547486a623e417a5585a8729222ea2b492972c68494b91e26c86c8c39fa6494e125634394d50c38ba9992e51d1ca6c9560fd0a526c3b9260b9494f731d7717d05c57117aba98d2e4d919232e1fa4998e8e8638c92b25c50d4c42ac5e84d59931a6c8b898d3f43565a8d95d4dd52c5f4ba90d2ce5645f42f4f11ab5d56d0b6a1a39488892975125159434ab3965c831aac96d6e4a51c2bb8688bd3e45b4ba8634e58bd5f410ed5ada5d4af1c26ea721a231e654564e163417a634baa4a2b28e9b21672ea648bd3f417a1faca98959c434f71b91c365470ab2638b6821d750ca90e3dc18eba8f7295654640e5294708e92e25657d05658f30e64caf5b436acc9591d2b2a1a1672551d374364769f2a88ca8594ab3942faca9fa0d53326ad8b05a9aa1ca1563845e95edd8c91bec98c3861c192c3b56579a165418961d975f5670684d29a9376c5aca15e6845c58b0579c20e115657b76cbafa0dd95ebb8e3ac606a90e578df65d8d52c1892d4af34254415e58cb5634635a50c5b0e58c2a461cfd0c5b5606325c5698965cb52bd950c59fa18e54aca748654a518907514a578b51926f8c6861cb5654b29d217125cac818c972ec1222d48729461c30e4389b0c3b76564b38c6ca8204ac96a5e8ca98d5c4af354f743432431c5dae2187354648df18c2eac998b1923166f93605aa1a64859d0d3443246892608f3446f956156064972654e90bd1aa7b82f45a9a232a6a8c95659310d2fa3566a8c719517a64ace3d95e29618e5e8b698d1563445e8ac98b2966390e1873dd710bb16a0588c68d6388ef15a578a73446cb7617a17121c5e98e0b38c73f5952bcc905a8a72acb88da9933164d8fd37ca549569)
(k 9 13 0xc695eb280b4b5e31cb958caf4349282d49ca4a05caea4aa3a7787091d11d2da5d5311d60a706b434eb11d13158c474eb3646a92e26658c10d2f45ba4a2c45eaca394caa1a6894e2eceb26206c8fd58d31094ac652d771d60fd58c375512ec3446c96e8e8fe1335642551d11d24a584b307e8fd4759758c362cba961fa99aee16a3c46b474b29251655d472a4a2b551272d583957d4ccd13ac27a595110b6aa24e50d04886a90d25551474dd0ca8ba95d27a999d610d2eacb8869ee1723f4e358c3ad751fa4cca895d1e41facb8bb063975375512ba0dd544aea664aa3ad78475af11d21aca844499aee0e532a868bea4ab48d790d24a358e12441ac5890d2faca9d66883f4999395dc65421aca97756458cca9c2b49aa159574888b48649fa1322ec5e9d6195192b484e4a893275ab2868ca895474dd6fcaf1611ba58cac8b48c70dcad21b95a4af56405395620ca55a4e105598e988b29950b529c638b73ad0d15116932a8697d18e0ab32ab485b486ad22bc75aa2aca4a02b4d913331d311511b26e9062a25747089937e1b231d9714e5981b26548114a6883856132420c544ae9756ac5998e75858caeb2e1332e252b260a55c4ca95918e988664548d95d431c6c995544dd2ad1d37d67)))))
(vacT 161)))
(vacT 217)))))
(vacT 160))))))
(vacT 115))))),
(brp 145
(vacF 145)
(brp 133
(vacF 133)
(brp 121
(vacF 121)
(brp 115
(brp 181
(vacF 181)
(brp 163
(vacF 163)
(brp 157
(vacF 157)
(brp 151
(vacF 151)
(brp 160
(brp 175
(vacF 175)
(brp 211
(vacF 211)
(brp 193
(vacF 193)
(brp 217
(brp 131
(vacF 131)
(brp 161
(vacF 161)
(brp 111
(up (br 135
(k 9 17 0x98a52baada539c7189326c381362e4caaea4a8172c99665a4252729450ba8b330c639fa9896233a098ae2cc8598a126294aea9e83f5290b8b26172baa8a14a869d2cb81fa4a42b4c71e4589861ca1b928a479a65c8264fd106394e122605f04949c8b22f9726186185d4bd98b6e45f2ac09c8b22c44949c97517cb930dab04c4ab34c13d58ca89452acb90b18b4aa2514b930c34c8505698634cb165c7f04c4708ab2d42044c81e4439ca559721661ca2fa7ea62589a61451c2728294b48ad51475a4a0f66e45449290a2d50d3443f4ae94524a10e2e4529626494e0c2986b68e10c30e15a43f470a62ae835476aba3129eab21931f24e8e50ed0ed5447eaeaa2a66b384a58907c96930c2627ea52ba85b58907ea52ba838431936252384c302945a936284c30b4a4a1695447296d624ba972558be2cd8b09b0bc8b896971d3317c598072ad2548e12e42e4a28e55a4b29632ac1cab4965384c317c58c4a45158b2eab48594b49637342ac94aea219362c60fd4a57513259b2e24a0e515a43569344544ba9451634c4b499253b1e04a5a1262619fa11e7085a4d107098965c434928ba9250e165c5f2e4c31fc0a910e2525c4709722b45f0b923cc30c328a394294b48e10b51ca988ba8e55145f2ad330b483d9d6688709692626494eb3a9614b16259c9887e8e529624a355870e52eac9afa1352b47eb3213114a588c9a261fa2b4529d2a28529390ab18609b2ac70972b48991391cad0a1a1061724c43a45647494b2e45f04e4e12e48f2ac2ea4b87091e29624a4a858cbaa965643b4b123ca1226618aecb81727c8ba8ba9fa989a624a0790a96249cad2869a21711c24585d492a8a3182849d1255143f50d1ecc929d4f)
(br 155
(k 9 15 0x15115d2a2758644e08e090d61432ad5b3a1893ddaf574b28c28c2b5ea8a261d2594c89131ee24ab08899331613ddaf16167d451890374b127aca9d61c23ac434624ab1c2b48559950e79562d2caa1a67c70a7232aaeab22ba5847b9591bf32e2b29c8f74343dcb085599f565255145145749c9d62e2574a285090d4e4dd19f054597434e12e2b4a26b982bac4993434494ae81fa42aba5948695113f0a509d15a294af316a8a4aca9d62661694347697230c4f45450d6e4574574d323209d495516540dfaa2c4a1a4f4e156430c3745c8a71eedc86a86e8b30990578d6649d67eb2a2c2354e10b9b7e4e47b993434b88868af1861d31eed0b7210d2e4588c58e799f1a6df8fe0bf1625c8d105c8a527458992538f765434c326868f754571495450598dd1daae81d65b8e1574384b8aa28688682666aac2ca9715151359c5145c4a297d32a4d4b915d2fa5a4e10c899f2ce635790ca97e3a47586393d1693a4e1674fd05a4539c2b382e4655ab2949a9d63f820ceb1352e4a72fc2d23747f0c6b6acb9d20d532a5c9eec48654e905a4d12bc354b93dd3919731219f2ce654dd11e1ca5944f59565cc30ed21a5ca2209a95d1fa598dd65c1453125c4beace6e8b38951ba2fce51fa538b0858545374f74656317b0c2b26384c5ad2016a55ad286b26052b12868b89694957b3dc5a4564b4a22151565251891f2584c287b9135a57b1592c6c982ac70ad25ecb885e4f92d23745a4c9a1ab1b3e538d5831a3a50d1594942fa869c2b4b265c4326654c4af25c56365d4f)
(br 159
(k 9 16 0xa28709d2070956b984458d06255d5a4b69ca25292b16a585c98b2e24a47081722d58b52c6e86990e384ab0ab191464708ac91134c544a28568dd3f4c92bd670b3a3a0ca97146470ace1361362d51d11d2ca70a963161c2b6967564d10b497162cc785a51d21aa784958b2c216a3f50d5cc62c2d4b2ae61b23f54f27c23a5644755d1c25a9510a796209d21a4a4ad14f1c250ace7e95e648435610aca1a4948e95d62424a3b4729720c686aa211d09d495671ca8c8264b28c92da868b39652da948192caace53d613f4bf6ac6b0e18b496d16d2cac8886961565e763cc985b50d2e262c5c4b2b2218d62d7561c2a28e8ae8a29255842a28e97ec88988eb151475755cc1ba3f4a2843aea2fd730d310d21c3f4a285ca3a1568697ec7ac6175474929611b924a2d2949710929511c2e38c49256fcab62c3169292918b1694a51d015a69b0a385694358f0e110e53c7581ca5ca6214f5950d18c53c70862d732e25d51d2ad8752c61c44492839a3a3858b0ed2c223aa28f62322322c2514869facaa3a394869451da10d2fcfd6e41fac3aca38416a5a51d0709fac5a52fd8262514d30d33f470873cb712528a5caa223a2962c52518d8b10d31631252d29156c3b7e23a1c22e45ab1623215e7e8e15843443167eb2a3850d6ad6729c514b98dd0c6ae603545c94a50adaa7a4a0a8a9e58d930312b4a9e585852dac783125cac651573434156b98caace16eb88b185a56363c1564346aad221aa8ae61b25a45aacec48634b501024d9b2559951aab985158d1aa4a58f5d51d3dc3f40578eb2dcc496acaaba0eb1ca2e470aba0644830e6578758b92fc2e4568dd2ac70b16a2a320b70591ba384ab0688b916a384ab0ab374af64c0a51e45f89714e418c48e103997e3848502a5752fcdd2ad8b47533)
(br 179
(br 148
(k 7 12 0xc90a92ba2eaa29da898648d528a8e84755d1655146fc2ea64d4563d850b915a928c3514b185146a9da8984e8ed1aa3f51d684b30728b958c2246a9c20b70ad1fa59a8a9282dd5d16d30a624614ca8b55850d44c0b528a619c204490a494ad16a648578b71fa6aa3ab4817d2da4e8b717d1da5c8c3515253e416a43458cfd1cac483251d5d531)
(br 112
(k 7 10 0x7b166ae8c28f93949e8fd04aad216e32463b2614e1ab654890c2b563dcb305396a514eb58427a544eb26215a1976149513d32e5a81ee5b9122ccd55a5894745a43f9972ba32ad586494eb48574b718e65d933f44c4758688b721463b2eb48b4aba0c723adf8feda98518ecb84294eb48c28a73ad5162429c354890ad16e29ceb5850d)
(br 220
(k 9 16 0xb693d21a5a85b54f3f43944c4fd52c15e6a869985435390ad0244812b45098e048ad2579aa15a4f48e90d1da5caa227a4741691d6c5aa252d250ed1fa1715d51d075aa29298e13d58c3f46e9d644c8eac208eac264d69272362326e78b691d63d51434514655691f2a8b16312a58ba9b152c9cb4208eac2b4b2ad58758dd6555128a28ad08332ba9a54749295a374b690d655695ec262ccaca514b8b22654c89995c4435a10d0a7ab0ac6cab5631230a665a114521acaaf61a63f4758d0a8a32a37a758f95458b73c1252eadeaa24e443423ab4ac2d58ba85ca3a5156363c2a2cc86854523abd88eac6d7ba63f8a88fd0529fa24a2e53d0d916a674c2a3acc8618b92260a53f456a4a475450639520e930cfd1a61df5a45b4aca721faa8912868ce8b69854e4c9830dab3321562e4d352c332daac6092ad264cb92261ba64d1d54413930c698b94348e85c8a51f292a8a3fb2e15a1594953d0b54747687e86e8fd3ac7691313d1da5c91d5841ba4743f4990dd1dae997e1da69a8a0e55a44c86eaa21722d4631a61bd4e41d6929595a4d143452c8696328a1fa4f4928544bf434a50b495127a3b4b6863ccbada3b545494544a28d3434b9010a545992e23c96e1fa544bf1a28e9565385a4899aa1aa6e93d02c65b9560b32dd45294514dd05c8952dcd547414a1d42acb51cab495128a4e50d3dc1392a2b69da2627e8b68caac2564a8a7a0a937476818e4c8ab37417e6e9fa8ca8a1b22e424418c9712a6a8488a916a2544c4b705d4a9584a2b422d2295891692c2ac9563326146e8b91aa2a2ac86a8b963c3f464d51624990d50bab5664cbf0fd326544790d59aa5158f14567d7147533)
(br 202
(br 153
(k 7 11 0x62d6d3746aaba0a92d46aa7a027561324eb2627e8175515511526ea260564ab2c2ae83642ac851622a575514dd1610254af514759ba7ea320c73645c8d55d46fd892dc7e833ac5ad20d9152ba9baa88674758156428b520454971375755140b7152569d63747e9695851d)
(k 9 17 0xfd62492818e375755757d010e6e8f94648eaea14a92a8a03b8af1126e9fa34d0d16d1ba16a1bd2b4eb5848e89e85c4c71725851d0d306e9867ea1ab1834d0d23a0d3434bd8b48dd754debbe1ba47434c7e90d4c5cf5741136f47598f39ec59995441252b4eb23a0b94f40b9685691d66250d0428b95d4c4a3ab189289896506eb3ed09faa283126ea3a0a5142638ad4944948e86eb1eb498535ea8ba60eb4740c73ac8eac6394d5a624742c4eb17226269aba54511037475b16a8b121690c598e75aa205b9d63e49d0a51d6a88b11a6a2a4adf8b495d0b7514574c58a2a4a44cb115128a2ea988928475634356931c2ea474898b1b12638434c5b12619bacb8fe1fa0eb162374fd5141896dc759cf62d510729a623a43415e448284c916292a9e7e82d58b21a0b33545a4e5169434d30d91ca8c8434649d621a9891d3f55d17111d3542ca5749ea22474615256644749e8e50d518e30cdd11d3265a57514f0b3474fd06395a2bc31ceb16692b16a8b562da0989a61d6474fd2328885a90d6255d0c4831ceb0eb4752566415a8e88e96615e33a8e9ba3e42bc6e9d6c5aa233e15a1d67e873ceb544698b1495456fc6b12523a51424aa29624342eaa28c482a8b53f50d374574b48fd27a23a5a41327591323aaeb56b085c84f4a290a21a514dd2c26888694511d1fab085a4a2a1a474dd3247b11d0c9434929451fa1fa5884747ead23e56110d064a1a16a8895e1b22d51d3746315d21a51428a5b8a29fa528294b49454948697206149e8e6544851ba0b32146eb16514d90489ba68a3a5594e02648512aa2891374514b696949408ca8a578d53751314505b95eb0a1a0b3274214a29613242d25b9aa2d2342a2835589544dd474f7))
(k 8 14 0x28a5b4988b184a8e54c4a7a2228a8c8a785b8d507693a2e4f9166a2a4a1b23f4a286c8fd28a2ea494a28fee986ea661fa4646b0fd1524a85b9ee8e8394c31724c42ea29669a6253d110394c3172a295d4641f2a78d09971f2a2a4abe85d54f19321aa293159465c2e45444e8d925434cb51692f615d65cb1b2672a220e50dd2d50d4e41f2a2993193544172474855a52505ca8a365615642ea7e81515d4b0a8a6e8a882dc5caea585453b5130b0a8a185624a2aa22d228a19d6d4a296530cdd052932759313f50d09eb32152b486aaa214f6acc71ba3dd970c7085514b70d94642d264d8b28aa8aea0a53646a82b4c71ac1d6548d91aa5f9fa1fa614a2ac28e87e8a791d06493a09d474c598e75aa21f2614615512d264c162528f965d4549571)))))
(k 9 16 0x568d51da3941594e4a897231c64a1a4742a25c89cac27c85d5714c40a8b165c96d2b43122d58731e8686a9fa24a4746a88e85a8e54349b0ad0b5474192564b51ca869a61aa62c2fd9904497e869faca892ae20e518956464961434e15a42c4a595923a162d79310b6a7218e3f5512d2be88e9750b8a4a56452d1d23c5a49295928405c9b22d54b4753166421c589131d22e23a5255142d2c98bc9851b16ace2a9618631c2bc4c97125ce909c8be13926cc732689a1a0a29693448b08f2261422d22d4b9324564899a23d83846c9192e43265a58d05a46caa2c999f564589a25580e917c5d4295631dc871ec2547686e9312a4830565512ea6e931159232508e90a53ec564832acc704a8b51ec4348b0a1172119284474b1a624a8474929696c49ca1a5c8889252ea50a962a24e5591251fa514594b896309c92eb4a1a748be172284544a2969375130b48b4a962d2ac814ab4a1a5f4e91643a4709511513e498b22479862bb2e11d24a5c8d11620f94946e94509717e3751d62c2d43f5690e51da514f95e42b21c2324895a4324474264af2fcdd4342ea3f5630aca1ab49454c447486886ad223a988929f222621cbc8a121a4c414a2a50d2625f8a29611ba649061c229414abc9311452d2868529315c4709924586617902d56944c4e45aab2869a228a374474768fd5e4988ac8b4a96869923d8a58175475311f25a88691d2e4d305458b4946e91d0b516952d0d3442941516157b4349899309297b545e706e91d2d25d5511b2395872fcab29c0ab2fce505a54535419226ca1375131690b55c42945146a942b68654af1725c42e23a49b2949d49434c14a6a8dd2fc61411e0ab244ab0ea5e4d93545a93634c548e15a4989723122a2515952d2384c947414ab4837545081192b4ac20408a526c69ad2928ca86542bc8e96a4d8325952a5690c2af65a5516245b42a56916d025cd514a4d826cd52ad692e539434f7))))))
(vacT 111))))
(vacT 217)))))
(vacT 160))))))
(vacT 115)))))⟩

theorem cube0 : ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, true)] (rootT 1) := cubeAll.1
theorem cube1 : ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, false), (92, true)] (rootT 1) := cubeAll.2.1
theorem cube2 : ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, false), (92, false), (82, true)] (rootT 1) := cubeAll.2.2.1
theorem cube3 : ClosedP 1 [(145, false), (133, true), (155, false), (115, true), (179, true), (112, false), (142, true), (67, false), (92, false), (82, false), (62, true)] (rootT 1) := cubeAll.2.2.2.1
theorem cube4 : ClosedP 1 [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, true)] (rootT 1) := cubeAll.2.2.2.2.1
theorem cube5 : ClosedP 1 [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, true)] (rootT 1) := cubeAll.2.2.2.2.2.1
theorem cube6 : ClosedP 1 [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, true), (131, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.1
theorem cube7 : ClosedP 1 [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, true), (131, false), (111, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.2.1
theorem cube8 : ClosedP 1 [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, false), (217, true), (131, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.2.2.1
theorem cube9 : ClosedP 1 [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, false), (217, true), (131, false), (161, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.2.2.2.1
theorem cube10 : ClosedP 1 [(145, false), (133, false), (121, false), (115, true), (181, false), (163, false), (157, false), (151, false), (160, true), (175, false), (211, false), (193, false), (217, true), (131, false), (161, false), (111, true)] (rootT 1) := cubeAll.2.2.2.2.2.2.2.2.2.2

end OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact useT (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube3 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube4 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube5 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube6 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube7 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube8 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube9 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useT (by decide) cube10 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
