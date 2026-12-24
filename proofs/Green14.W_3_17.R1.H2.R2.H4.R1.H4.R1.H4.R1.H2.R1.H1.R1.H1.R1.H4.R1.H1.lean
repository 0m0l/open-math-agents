import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H4.R1.H2.R1.H1.R1.H1.R1.H4.R1.H1`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1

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
theorem closedS : ClosedP 4 [(129, true), (131, true), (162, false), (142, false), (126, false), (122, true)] (rootF 4) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(brp 162
(vacF 162)
(brp 142
(vacF 142)
(brp 126
(vacF 126)
(brp 122
(up (br 120
(br 106
(br 153
(br 154
(k 8 14 0x16b53434a5e862c2f587674e6b3209d54cbd94d614c4ab629a56d73157604bd55c5f8ab28651c1aecd8ab54cf735a2a6c18cc8598c231aa9ab21bd10a2e8bd13a58ada1ee1623dc6048b53460c8d1811576349d0b7b1aac82355917e2c44eadaa484e82f65eb322d64ed7f67c35a6742a6d699d362c593a2de17f62d6b6352118d13ab682849d0cca765fb0613a13b664a509f18e1864ecbf5ac2fcb689b1425e8cf845ada4ecab19f2dabd9ee09f2f6c6813a77b1e15613a22cc35bd5356555)
(br 166
(k 8 12 0x1851bf6041d430cc313e5d8b6956ac8b683c98a3bcbd97e2f650d2f61c4bcc18bdab23125f8792842f44f8bd84d8c09dec38c0ada3c99a09732c5f84f96b136638b695611e18e4f84f97e1365e86596218f26c46956669ee06697e19a65ada22e5d8c52869f85a55516f22626c44c4dad2c4867dd52b21135a47b8da15a2f2c089b3344285e84d99a382cf8b10856b4214d16f56d12f28e1622fd6b16b2da5bc5b5812d2634c30669862dac59592ccef0d750c8b)
(br 182
(k 9 14 0x30e4fc5ac91b561895257f2b62e666cd5a8e1361eecdaa62aa19aa989355427c6f19b564d58b5ae60ef564524cd48c9d18912352427c91aae0ef2355961c55c61d6718f2d62f55528632aac8aa8918919debf99b54cf76342d6a48c38f70592c413aaa95b6ac6b42245889d704cd12c122288892742242cccd21452a92ca858838863d55244a3b565e85ad490cd1ee5e5471c91ad5e45aca398f704345a117aaaafe19a55c2f55916b2b2a48a4a8209d5649f85e9ee6891ad285f98f16f0c79deb58d098f5fd5519f4fca185555b2863565554159c382aa8aaafea3856835cf761416f5058517eb385f85fb060ab2444d99a1862fd670bf2c46397a1ee555ad0438932fc214a518e2acd154dbd08d22615a5f8bd92333417ead85558f1671862b55328e45b7a0912f4b11550adb1e17ea9866a8e2a658916d586b8bb13b2fc65a7e17a1852445557f2ac26c5591a18e51ca99ad0ab9225e94330a56828e4789b15a5e9852c4f75a422c2fe4e8c7b3e6a42aac79165dc5556b17f4ecbf06590a1964689d0790c7b264eaf633e91ab229255433e30d556f431c6184e93ebd8c79968989d92316b524a1814a77ad6aa98f0ab32a50cb4ab233662c6b96918f555533dc5fc4b8378852fc30cc7846a7645d8708727618d5556b2ee2aac7b8606f5ac4ed5522e54cbb8aab1ed78214ab18d2b458ad216631e4b8628cb0792cc9d0792ec524ab0ef2c52359d99)
(k 8 13 0x5982948b30cef286276b39de5cc3bdad06b4bf3bc853120ab2157b0852b212663c4fb322de312b38de628b78b7aa631ebf832d6f5645657b26c5ec1261bca1166276ac96b59c4d86656b22cbd97e32cef286c693a1de116159314379892741794ecbf16613a659de1992757b73c2fec795313b5a45bd592f64d824cef1c95ac25d5928613abdb1a13e3dcc72f42a630c9b0c7936c484e84e88b1362d61bc910275211bca12fc27c274a109d26cbd16b19551c4f85f88b4ecb33bccd))))
(br 171
(k 9 17 0x4ecc515f382a6863a7a18a4f57b0c6a7a4684eccf13e32c639de17a274a698d1814f53516513f0b8ab69ab3a0bb1b54d14d554428276aab3a4e847d356342ec6784f8ce98d33d5926e4ec2eccf2b6ce8ad04d86791e3697ab286785f93eaa82cc4d4bb27c67a9ac38ea87554d2f4ca99d14d0bd2865346d5944ed8d5e41654ec419760aca76af93e0872746984d49d2fc3bcb109d2be214b30554c3b1a9d976b5a7a4c8264a4b125e4534bd0cf694ca8754b3a9aba89194d5941b40da12a4c9762ce5991a664664b8aea0da5d4bd09113aaa862c5ead2a6b3a2920e25e9650c599d2f4baad213b21c4f86f6653d50451c1329183dcaab1a27448d6d4ec274872ec2749717e2da1eca50a696d48c678872ccd10b5a9215b5249b0bb2f656cb4a862422c5350afa8209b3356d15b5341364fa920be1429f89d4d4bf0b12ce2866685d8730bb2cd870bd8bb50c62aea07b23c5f8b31432ed6333d1708d0cf09e91a30e9a91e26a439320af8ee4694a03cab2c39751353149f02355923c0da478be1924d48716d29a2f49e82da9d8da4693e4d82924da9a2f44848d0a3abe378a386f4f421c2fc9b27ac68c38c3976484112cca7a0f25fa6a4b85285d850a6a4f8a493d26a57c2b4528a14dc9b13707926c8991e13645c9731c25c5d859c67867a7a5d8bf264634ac93509710e5e8c68bd5344694213723c2354928e569a60de03691a3c85986d29227651cef2249f0a390e276778b494d234a10a113b0f2ac8a4836859a92448a148c52426e5d9492242925d91a64936668a09670ceab29b85dc1b58d2943794755413eba891959635490cd04b9a214aac84797f48ca3a7614a51d530871ee226c98bf19356451cca99a246b3a92b6817e698ef2be378379a351c31a5e9995653d0c983098d284306bf98d4ec51c664c696b4ed3d5544f5491a929231ae29a51376755905988f5644ecbf5b535274c3)
(br 159
(k 9 17 0x1a51a21a2c88d2b2a1a2c386659134abc8b38bd5056d0b5adac293d1672d65bd4d15b0bd0bd244244ad13b17a15ab18dab28ada6a2e65ac59cb79792eac5857d4960459d635342ca2d6c09229eb620bcb36a38a3a821752daa08a08fa0bf274d157c5cca68bf0bf57d17066af29d8335991a245d995b45b468b222da13a68af22b6ca83356532ac08afb0a0bd6f4344d2ada6154104e8cd28e459172caa485b5832e658cb39430c290aaf850dbd5ac3345fd6d6054d022d495ad3d06f54d5ac265651bd5b45b45fa2e9a92213b22e22cbf09a97e0932fcc527c5689b05ea8e698b68c514d13e282b684ca6aaf89aa7617e8b97636b3e0ef4f4a1856c5949e8b8aea58d432dc16ea18a1af215ab6aa60d34f45d5790b15b54702c56d5e53b22c13b2dc4ecf70852fc9717525412a5b95e6886755b0aface162c5a9a6142a6c5aea15a344c285f9672f43445eaea1472f4b15b54104d99a2cc254af08b09b09756d5f2fc2e26686692a2da1fc34e6756d56ca697e5b8b695b16b50cbb45d69)
(br 177
(br 158
(k 8 14 0x1230cf276a185d93b57c5657b0a133c4983d95e0f65982bcc72f457cbb50c244a19210af5ec990b31762bcb48598479432ec57b1a46819ea1b1a302a38bf34c5b890819e4896e286578bf65c50d8d1232de50c3466796f51cd318d5b48b5ac32e51cd32da5ec25d5f0d08b728e4d9a109d2dca3b6213ab5abe0a399e508c597e6985e89d5b42cc4d8970b74bc25cbf5ec5b0508bf2745ec5ed692ca4689193615333c1bca391e26c5f9a609b93ad897528e31ab5abe9085e8b585b9365098e6182dc2aa5b8aaa8648b321972be2bea1b3237ac58bd5a431c2c5bd5c4b681c4950b6962255695d541)
(br 166
(k 7 14 0x6286694762430a5b8cd57c34c2464d9671b42dccd0c4ace5b5bd2eacf866a4651cde97530c51d6b0a3aea68861a2e18697af62920cb5552f12f59cad98e2be1865b42bcd1068b1eb9a8eb482dd5f059d7b48c44c334c357c2be48a2ea48d36346040cf3344597a2dc605495ac2f42ed7b08f15f6acad85099e638a486797ac6a2e3125a5411750c76242dcb3ad21ee59d8d34543)
(k 9 16 0x5e447a921869d88ba865042a60b33442ccac986a48af96b22ea1b1a4689d83152109baa625e2fd411b4ad6f431c3169ba8231aac862d4156c56d3b0c08da0b7245bd15963445c3798e19f336dead609b1a27b9595a5432f41225b9430afa861360d7244b752457d8f45c4ec22d435ac08f26d3709b112a49866685646d06d6c430caf89b96e50d210c3276bd864c3dd3b57c3dc6b8c7166a185d8c30590c322ea48a99372d69096e0bf45c4ec3d9864d8344f750c4dcd32758d0a1867ab21225b92f69417e4c89d4ec5044bc9d0cf50c5947ba761222f2909692ddcd0595432dc50da10b74ecc78cc979362a08a193b5adbd0cf1ee4ec1eea1abe1864d84ec8b2dc26d530b72869788b8c32f662537634bd030c4841649122c4493a5b81a645a86508276ac9864bc30cb71891bc4dc6498f0b75251726ccd55430c668578cd5a41af274b71a631c6697b524734b497a2f62f634c8b97948c22e5e5236258d25e2be18917aaa96e2aa628a48c50c3555b10bf96930da30acb16314a4b2a09d3145b9a29b8af9690cd17a678c696922c6342f4b498e0c72f420d7b17b634cf45c1f467816e4a97a57d690c69ae4e9a2a187347354307131cbd505750b4a2e33e61861af62d2688cdad60b113632abf8cf45c689796343457b48d491a528e246c68c71c15a55f0d10d15ec2bd6956c33caf8bf28e5a463aa60b754c5951755459c33c5f9a22fe3456918d2be5a45acbf30d3b18d063b1e1472e661cb133c47c2c45299ecf8b2abe8b86788f8488b133d9b0cf5a4afaf21ee1ee5b8af0a533cb39a2a185e826d9f17e36833cb49ee2fc58b4a19e10a68891a9218f3dc68ad248850d9f30644ca996731c5a5755056d)))
(br 141
(k 9 14 0x5d46242dd1716d605671171792ce91b0e12330d7b2de15529a34d5b2f6b58c298d0c35bc15930d8d5ec5e4ac8bc98531acf8acb0ea682258d22ec08c0adaaf8312ba8cd4845357b17b5b435ec395f1875fcb781225b858ada45af21b32dc2dd6d45c2ac5b4bf08d2dcd1635530bd98a2f65b8bc9a615e16b5dd6f2f42bd690d333409f30c68af62f6c08c091717b3445bcc0986cf8619791a221458ad2b6867d6d0cd5ec5b45910a2c57b2bc2b6bdb1e0c31d55e58157c66cbc8e699b5b437abdaaa362afade226644d186888b5b45b4c497b10a0fed1ace2c56953413a6b84e986186af813a6198abd845d692d62d268868af62ee6196e1a229a1a2b69ae1a2658fe112284d35d5470ab3361aea982a6c698717aa684858d17aaa9321ae2ec30eb685eaea0f75d42bd7b0f75a54d2dc57cbb956688c7a2ea185e84b8bf30c63cbf89f0b71865fada0c328e12e17e559a2b69430688ad5b4a1b1ab4868827c9b30c344850bf136b48b59b12d2344c3aee2f657c5ec1564e8b72fcd10acabe5fd7909b2be2dd870ef2beb5b1aaaa760b33bc1dec094316b6345ad6f0698bf5ad7b26417530e5f8ef0aab2e48877ad232ec6848adab594322c09b5fc9f12e2f62f6b3859c9d142baa422f65fd8d0a98b596e5fb0e16b09d2dd5312148c5ed475bc2de6984daf65b56930d3d)
(br 180
(k 9 15 0xb29530af0af63461c7ba9a0bd7345bd5516f5348b0d197b2f4cc95f1bd2beb8aeab58678c39772d65784b8bd9652545b48d0f7534b71771772bc4595668816b67cc72bc5b435c5daea5955f0c596e5ac16e2acaf16b22d9f33d170578d35dc2dc428619a61125ad773348b96b2f266866b5a0d15dc15ebbad65e4bd5d410a186bb8b8aea66b2a0855d5850368cd0ad2f4c30ad17abc822da3344344baaee1792f4b15b40469a61a656986368186d18da4596b057aee1a6d188b8af2c4b597a1660855d4af1752acd15354705b85f8b726d7515322c26c5f95b2bc17aaa95f29a5d8a68a6a9a654f730e51d7b05b8a15ec61cbd5545645f8aa99aad83888914d2b6334a10ad8e25ec5dca12f57508d1532f4334ad1972a656d750cd17b2f5550bb0bd22c2f57b5358b30c2f4a68bb848a9a286c695e68a6e1a20ad0b7554142aa9366685e92e61861d5b15b5fc17a4daaa458a183e88b0c7ad65eaaa09b16eaab0ec687b863c93058acebc868a8e2f2bf8215552b2c39160ac916468ad19a11a4b986b6a762f61eeaf8a1b6a15e778c3a76346a38a38a3a8628633ea39a60b151c5c5432767791613e234908af84d84d88f1c52309b4ecbd1a351c564b797b2d61232b25accd09b25c63abe2462eaaf97b56c34cb597b2eaa3826d5f12e9d94261a7a2ca26e15a2c55b0f708d67d432eace8326b28bab3ea195b15f0b59eea186947d5d59d07ba860e2bab7a2be5d5852f41c44eca19231533dc59d47244324694bd10a2c5c1036922224469a25d43725685e962c2ada15a2ce37ac5858858acea182c54316748d6d2ea5e8a198931617aba9a2a68429751830910d9b36a1abecc96d19d3326f4bab1630e5b4cc8a3aea33a9d98b2f413b57c25cdaa8636aa3962235714f541)
(k 9 14 0x68a8e35a1869b93a1892f2ad86256725ec696b524274d982758d0c35ed490d32b55317718d0d159cb591a1865accd17562d75314698b761c31581292a98ce86297a335591812ea0d362c54cc516ec39490c33355b59414705eab27b9bd22d7909d17a688d2850b3a634dead6a18af8578c34dc2d645a8626e4c8a1942a19532b61995ad9d26e18650c1e4508664d11c5ad5d468aa6618a1b3a7b8a3b2216e65ade15650dbf3264c99d22e26e61af62d654caf832c714bc66cc58bb2f69bb1a4e86981a6c3aa66188babe1a25b8c3af61175ec6b13622c11667b3e25d8708b942345750cf0cf0a131c6b2e6b5a860bfb7a47d7516f0d15d57751cbd1430b745cb58488fa2146446f4e0b0e4e811633d8750cb594728445c284c35eccd5542b6a39372a62862be33c61aaa0bd554554c318d302116c5acaa9b0e2be5ec5c54328e0bd2eeaaab6132b2a2e2860d4b1aa1860543675590cfa3e54c61ccc98d19f5ed435542e2dea8eb5a6a2aa57ca99230604af8d362d2315f1dea18ad845aca50caa8baabecf8b8858aea37ac0a8eb58524aaad62d6a9b2a05f97554cb782858356d37068d753160b76c57b4dc5d5872d6af8302b2ab659c2eab3ad62f6605531535bc13a2857532262cb2abe9186c57b2e22b659c5e8a16040e24e8a15d54730d3d)))))))
(br 103
(br 156
(br 104
(k 8 15 0x54d75090ab65cc55c5d89159c59cab97363416e7b8c6ab2a191a1a933a56428cc556cbc8b995f2b2a18ac85535a33e61dbd1b133e458af16ab398b15e28c57c4197612abda8615925451ab60815e54711f14756ca55d40a53dc5957550c50d532b2c68b388fab62f6a984aa8ec28ad96317531e56416e5daeea184c89116aaf95318b4bc1ee488a517728c458b50519eec6a76aa97a2f65dcb2845b0e51c33651d4359c5dca3ab2122294244ab57c63ca3ac608363c66c28d7761caf94756c63ca38a555c0b55945d051902244a097a1412dca50558b22425a91a14650485046ace11aabb1a9186dcc3ace2fc31ac38855642dc1749102458d28cbd061946469ee58d3b5b419b1b162c8b055b1666d8715eb397b042aceb18b18b70bdb0e58c2acaf59d2f16d2f6ab83148b54c5ccb18b69161672bd7b51c16d10a4594651cba8af56d4d)
(k 9 17 0xa1858c654c38ad9162e8a195b2352115b2865184597eb68102a19475b57517b0b2b0eaf8102a996e30eafa5e2b6b6858c5b5756554715f2a6a1a7a069a9ab39631232f6af95715f26a2aab2a7617ead8b493d51c20c3d8d68ba28e1748b177534a12ea25e458af0b528c34cc30b729c8103f89796e408458ba52822ca108b58c6d0508a33bca18fa2c659425e50d551a6458c4a9a0b19168f845a7648ca3ada2aa3e9220b9ace336aaa862ee7789d8af116c68ad9552dc142aa8bf2ce698aab0a2ee4bd4d2657911f2a658cb389e9674bca185b8b3ada4d458d1f25e16d63ca9a86458458aa88b4841b4d2ab2116ba845a7a34a1165a92a16a5fab611a1065b89e95b57c59d8d08f5b456d3516706d31aaca3e08b62420d77126a197605bb1a2f2adaca12623c2ec9913528c50c8b0b72d5550c69162d56d4ed8713b2ca35a1894ed551656756729a2cec2823d432761463dd235b44a85b4a316a1774ec911165f8b98aaac6196afa5e14316a38822c69294316a192a19640aea08b08b5b57551d412f425eaa8a38b2ace55429a578a68f24bc56ca30b2b1617a28d5b25e4589a8bd4ed8730c2b20da102235210f228d2330d6d0cc916045ab650d2123424611aa1a424096a0ab9632342355b28eb6897a9aca81f4242409165e84ecbd2442f40b550cbba4240ada29a29a5285956d174795e4c5))
(br 171
(br 105
(k 6 9 0x6d23c10647d6323c2f48726421d351235049e9324a9760912f4234a68a097b2f44c42f5475ac990bb62cb309a85ac8f51ca130c23464846851d7b314c58d608551c2146b334a7)
(k 9 17 0x322564132d2aca214a089d87906248d08d264bb154654265596945aafa08d1629a94316b1869db1a2861172d6aca6a2ce28d3b13b5546956513132259ca1b1a276276b29225e8c48a19895f4b299a22e594bd93513528659c5aca199ac48c4a76b682c45182657d5053b16a9e84c82ec4d4b12fa46b3a2fa6289a943276b684ecd891a9e8778b391a214234b11813154d050c30d3b23d9d08d2145254d3343bc598c308b89aa46314a1946ad85e95f27a0d1524c32e656cb598b4d462d5f234a18ef2ec2ec4f89e96d28c28c0fa5e97633433451986146146334c32c48d06698662a7633820d7d1675045f462430d6510a66a7619aaa820cc72fa9a89d84d4912cc4f8a75b45ec162334b316a9d8c34f42f4be967046b3a08350d7d2caac8a199a2ce50c235355b41c44d45945a8b123c9928620d3d2ec4d448dd55345561c4f45b414ab6a8e3f8a385ecb8a8e6694d1466285dd6b3bc2ec17668ba616228c52aca0af9763d96a0b10518f6bb95371cc5af6a1aea16d2cc57c6199a2da5a8b585dabe2d69aa460b11664899617628c1ec51c9f0a128cc30835dd7b316099052a823459b0c657cbb064b36336be95f2f63d98b50c2f45b4b105b48d26a4782fa9e93250859c99324594d11672da589762142fa5088f12a27ccd17d17d0cd1715f48350c106a18428be932afa7a03d92211258b1231238ada5a82d53d0b52fa2c461cc497aa18c4817a3fb12234d1186b6806b2f58726458a6a51a767b8ac8c6a92276b28a3a7a0a56242cc176c49862d4b114eb682d46f0c7af64ec18c68cd999b31e2b9764182ec0de4a98ecd8bdae6176508f61875eccd83445a8cd66c7b1b116504a8b12d57d264c4a7647a860b31ec284bb01ec1869da7a5a91e1432645087700cd3d2644f46245d2d48f14a5d8e21b15f42c4264b31769e86d4b15b4a691aaf8a3858ada50c6243126686696d2d48f4ec3354d31563))
(br 144
(k 9 17 0xc52d6a98bd5b45bc132674c497a5b4674b161d5b03685b4b1891b1ab38c696646b125d45b485189058c8b48c46ada5882dc2f62dcbaace58d235b41235b56723458d5f2d425e33e2b6b1866d672fe162b595f0b3962b1ada918588955f589155214cd52414211630ece8baaa97531a07b8d12f6ba89956418d62d7516b17566d6307b05aaea5e4c6b36cf8598a133a17958cc3932bb83d8bbb36bdaaa15f0a167c16a5096b625755a4bd02ecd1624ce8990f722e1ee4581891548b754554b1b7a22eba8ba30e30e5796b5ec0ba528c49462bc55499344bd0d8aaa25e1ec5883d902ba88d0daad211a6d4a48e2c48b19325a82c45d0ad8b55a5893357d0b59872d430eb18f757d6b3dcb5ac66386388d61c5a57716315b61cb59625a85ad872d20a361c2c48915ecd8458bb95e58cb545c2beb1855858ab6c3af2c48458b519b2d25890a122204116bc9622341021848b11a2c4bd674336cf8628528911b459c5296a19b2445297a2ee6348d6242342345e922ce846829553336e290a6885e82243dcc394a2f4b122c5ec2f45891662831c6248b294558bd3442c428c710a310a2c423c518559164084594a2e96abaadaa181435d48b0992bc19b67d750d117d5ac2fab5af6bb96f55459c1c42d4a16245ad752f22ea58c57ab60e2aaad22e25f5352f405dcb55a589362be91a1492d65e5890af214cd51c2a657c9908d29c154c315318729c33ec393214622c1424cab6618b5ac60bb30c48abe5e85b45390a668389632da2be2beb28b38d754c35d5b2dc2fa4c8b690a4696a10a5ac604215636c42e25885eb0216e2c6af96a4c8284c31952c57551c2cecd8baabe0c0962cd82ac8d2d42d55361c19f66ca997a1562c64795f2c42c6589751b105528eba88d66c605532d56b50d3d)
(br 180
(br 157
(k 8 12 0x6286197a1921865e8d12da7b84698722c30e458be85191a5b4489a22eb3a16a3142d49112a17d1744694211a11214646ada6885a8d112a12a2fa6882d56d0de16ac69222480ba5aafa5097ac48478a316b3146346254125408b27a618c488b61cbd284504b69922fa2aa0bb9eec4ada1556258d28c234ab3441895545f97a5f4362be98737a5eb1217ad698d59c3322c8a386f2f53d0d6967624714bd5b4b51c457c22d4304596708b56d9d0a112a28612a5a8bac4afa33a9e8c4858c8f0ba5eada588b188b30e3442c658a7a30e1a261dc55b485)
(br 163
(k 8 17 0x6c4f72b216a56468c5dc32c55b461965eb127b85e962b685b45d33419a1632348b0952d42345e8d234419ab5822c5d2d4ad942c484a95916a38afa2b22c41796b48b33485058cb52545082faa08c305aafa16ac0ad63897a16a42831ea090a58a7a16a15e5dcd10b3b2a32ad68890b5ae2428655ad254cd0d15b49e8b584a8a11ecb72861fc438c31625b4b51a60d214e2865a8e21f450cb58d3284314b12da45850c7d12a2c4af0aaad6bb97aba822c6286695632419a62942368b111717b30c14345c2c57966c30cb1b4645822cb1b46b5850d6b5dcbd07b9222ac2f4af3454d)
(k 9 14 0xc395b0ad97a0b56fd5f5ac262c394e0bd08d2c54d0a316a0bb57c5a97b2847130d3d046b3a0e25eaa60f72345886597518b624bd045c8d1922465e8b159d4d058b3e3169e85eada17a16d2f567162c4ab616262456c2f46249514d11a58a465b85e9a6b18b6abea081f4b12ca54c24461c48976bb8488bd22ca305daee578488bb99b28c8d0b396e17a5656515e2ee675752542dab384aab2559a21921762ee2ccd1234324ab05dd7d3249514d14d214b112a24c71192b38b719b5f4192cd84aaeeba976312ad85f4b18de24c5b9165ea822da33611656d872e611659cab3342f43348917d17b2f4a10b1af62eeb292aba84a84a96e588b98ab065d752bcb19875ed5905d5735ecc584a8d12ac32455b36cfa2e0e28a9aaa4f4bd31a3889e90a10ab682ec458cda7a262518e2be8af862cf733609366cadace2c56d2aa0b115b2845d08f2be3885891abeb1216259456d5f1566cc19a5b45e9762acc5aee08b1265e93d0bd5b45cdad1b50a15dc9899f5f59b17754d752d459423c2f57d2b2534b10a1083166142458d191e5e8950852cacc9713342eeb28b2b3a2ee6355517b534f71630bd5bc2c4428b55c42c45aaf69e81ee5a8b28cf96a5d8c71165e857d635c4366af87b8daacacf87baeecc8bbaa62b258c6641ecbd5dc0af2544797a7159f5ed755ad43)))
(br 189
(k 8 13 0xb50c799aa1866a922fe67d3b18d19aaa867cc7a8619aaaafa2865543469e8b22549e9065e96e16eaa88d14734ded2645542bca18b527617eaa8cdad62bcbd12231a3686657d17d68c286beb1a31aaa96a9e932ec80b72d53d0b523429c65555335d92da4282dd550bd19a5f45cccf8468bd3dc63ccd5954305b8cd5954902bc711652dcb5091187186c68598dabe8b72aa5f5a116eaf8c3a865a9320bd2dca708d334634244990b50af264b72c53d6c42d45b42f5310a392f2d53d2dc11ea398a14e4f4d30d35242ee41866c18e47ad6294832f25ccb5057ae612a18e509068b85cc95345435d418e6882345097634c4884695e5e85f9753145f461cbea86588a192f05dc5b5ac48cbb2642fd1709129cb70d312f24668847b4624630c97b0e45d6705787b14e8b840b2a14e31ea195322e51d6b08f08f234c33354d)
(br 198
(k 8 11 0x52410a4685a85f4b51c4994f4214234b52153d15913d5545ad53264ba96e30e5ad4d0af9674ec19a46a920d12dd4d62416eb38b106686691ac4a924f56d05396b48c6485d53d0c32a64c94d2f4d3095034cbb2645085d94a36861cbb07b0830d6c398e1ee78d5f09934d6b066a2e1ee4c8d1866b322556b0a50b99165b96213b176332b59ee6892202491a2da58b1217a08b0d6be8b5aca469324ec8316b1ec5552f11659c16b3dd6525466c2d63d93212a46a7a3885ccbb2d657d752d543)
(br 207
(k 8 14 0x1415f450caa8a1afa4c85aa7a2b647c336a1891a8e504b15b42aaec90a1232dc644b11a1322628bb9a6342a1858866a921b58916b2b64bcc753450caa8afbda19a5f4c2863aaa16750c246a4962b6b120af96a58a7a0a0bb2aa90acc81432f57d2aa149594aa99ac496d0b14f432c0cb5dd2f264be858a7aec83355530a5b4856940992dc594af91a50cb5063b325dcbc87bb125c42469e89eaaa1ee2545ac8f50c22c58a763156530a5e816ea4aca11a9e99a28618a458c48c72dc2c45399a684645651896541b58553412a4f47129a08b0e64c85954327a132c491a2864f47118a57cb55f5b113d0508a502a92a3d97617620c8f13d24c5ac1af5acb515e3d99932423cb114216a498665af5ac529766384187122d431170a090657d6b0b114914e2924a99a504be83329195f59497a7a0b5abe3d8cb07b24c32ca194720c4597a5a96e34c5b45ac24cb550c5e94d31575)
(k 9 15 0x12666c2f56b2cea192f624ad93d0ca8adb12dea9a0bd0b12ec2eccd62419aaa8aa89795f5f42345c54330214322c5d96e9e9325b450c668cb59c665432be51d7d292654c2832cb119a16e2c446a925040c52c45f8f76f4e4a76376336b38af9eea1ada2be31d55624b5052976a6bce19a5043dc6b5a519aa181b4132d6b4a334bd10aaa8699431433342ce5e8d108b1b42ec9199ac48c2abea68b286d16216b2f58116b3353d15509918b61c38a7a33427a389475f40e25e9ad0408a3932468c7aca9e95504aa7a2957508f0578e24685783d85895e2ec3991a4c8264378e22c48b5f5430a4aea0cd12aa19470b112a3dd415f4aa89793b13b4c44ed5b28e12a7b8af1223d88f11620d432f4504b28428b28b24686d450d311c4bd0a0a7617622d4308b4bc990651025885c56b24657d474f4b70be8b150cc52d428257d2f04a96e24c12a3d8bd29a3120f6488953356b05a98f1ed3d0be8c519ab58bd162176528d6a188f83587b50d5b31db1))))))))
(br 97
(br 107
(k 9 16 0xabada4ea4208d5b44e94d1327b93d0b689b2ee9985349a9594cd6b11b02d53948d6d1774cc484274a34d428d4d27aad81c4b51213144f4b726aa385ac2c53d163525230b71a6314b585da36b3809b48d6d09b21c9a8d32ed5706288d2c49a96b51c8f67c2dc534a38ba96a17551cadaae31c4e9622ae314790aa98a136274b68cb2c5330ad93322c16ab69ee0713147b93a07d28d7516d1e45b53d27d7f0639464d5172eead846c2753328c45c8b66c15b45c6288ba6a51ae60ee5b8b697326a4384d59b10ea38439a611a4d469899ad651c8f08b2d632c22c1c41f446996548d3071275470b6916ad8588b70b6aea5a810e4696a28e4e8a4962535891a68d8deb784388108b152628b527213625c4988f29454c2b6a48a9a728d8a4aae2c62aac6862aae2729a89c8a30f72b6abada9d854854cac89aaaa38860d6d2b254cbba726285dd3926d3327431234cb695b46c25c3147905098a45a66a689d8548409532765b96a9e97e14d5b41ee55d8915731aa68b689d2fa90a922b60a52b2b68ba94d59cc5090ada5aa721392d42c5752d69e82a55717527458c5896a5a40de548ab89098a2ea5a92e16a4e8ab93e658cf89ea422eab4ab6a38a38624b6a9251d212ea5bc51d6945c0971b454ac62741361ac5b4b117eb196a07b9595b48d036adad698d1591eebe93d5a43dc322588bf04fb467bada4f5574ed5f)
(br 117
(k 9 14 0x18a12f146a68da33a2643154d2344bc7d11207a2762c628d4d1b4bf0791163065fcac93a0b122c26a4393ab785faee2c62c6578aaa421624e85784c93aac8a69394f547132458b794615522ca915e17e4e81165497eb1835eb1a8e4b85556357d2f32c162658a994d2a432d5f14d3142a43143ea9a2242c42fa3e98a2d43143bcb12740864f83792e22c4397a65a8e2be5ec3e8894dd7518e13a2aac694d09d5d42642657d08f13222d4d17a26ea39594ccab8bea925d49d0a6aee4bca33bc12f25c8107122c5d445a9a26e5345dd551f42eeaa93a2664eca3afa6281bd1f555292be83eb1a1b44bc438978648a54dc7d5d40bf2942fc995542fd75274a91210a6a6e518b2a5e4684cc811520e25289993a2725348d08751d6d3442ae5a53b062ab22dd371530bd2fa9d9370b1a764dd6509d1632dd491492aaa3855d3b28eb6b1216e2d2af85389f2de13e5ba8e14e51d530448a113aa3847abeab823c4596e97aea0ce1e44ccb694722c2f440aea11ab18b7534cd)
(br 105
(br 163
(k 8 12 0x468c513a2dc5d4b49562246f15b2f65ac2725ec7b68ca11692ea58cab8284b713cad0538ad1561132b48b04494eab8de5ed6f08db722e6bb8dfab65558315b5a45d57717515a4f56715b2d2b99634846145a4bb93d484b79355ac67c3344f4baa42e78ad83c8cd1ed772de4d57b2bc1c44c8ad16d2f259d391215d4b785784395229c568548ad2242341ac3397a2b4a10669422b48b5a433435aae7788d8628bd0cd28456ad2d5a72cd8b4b0627ac082cb2606f2f5752c6908d18d1ad215ab78bab3eb581acbd19a34611a2f4668ad3bc19a36ade21af63a6644b599b06b5ec284568ca8b6a9a8db46ab84f4bd4d48f)
(k 9 16 0x55ace2da5e55f0af8bd5649eaf618b57c26c8f08f2820992ea4da7acf8524af99a5645bd530bd1329eb1ab1859c548cd13a2c623c11e35abe5dc102be88d59cad5245b41772b4b69de2f461c275772bd5b4e409923c5d4a157d3d48417aa69411415bc5bc3bd6754caf82dab3856abe9cab605d55f16f21ca12f4284a94f56948c56c25d7b0de14929d6b02648126c4b8872d65f826cb6ade59c3795b48c48c0bd292af90248d7b031c6b13a89ad604d90e918a495957c68d6b26a5d91eab826d531532d6ab8a99550871c123c5faaeb785f8ab85691ecf8a98c196b2f6abade13a26c2ac4e99a2a42da6348f2b55f5242422fcb4ab654c15a2744855562c2f4564bf56c3145e8ad5b55f4e426450859d8356c2deadad601b4b5ade5e91e0409361bc4397a2d65497eab8b784d97aa9a7a8d85b9230cf8d1a464d48f55c2dcaf2e614d1deb4aee15760c565691cb5dd6f17509b58c58d6f2ee13644c47b2615723c23c7718ad197357c2f4a693515f4f4484484bf2ae14219aafad2ce84d8af2ee2fc3bd5313957d550c0a42306cf97718117eaf84589313657d692de25c484af3155b15319a2be2de47a4629ad384d8c917e1923daee2be5245d5530d1abe9e8af8c95545dd4d20457cbba6a24215a478cf99a15a3355f2de2fcb75ec306b1819c9a8872ec35abe2c615a26d212ea5a5bf54cbd89a89097b54d5b15b09d2f62a462936af84daee5f8c18b4abe2f617e9a8b2ab22dc5352323d6f0508d605eab248454ccd12119aaf8ce4d85a46715b4849309b2fc4582de4dad2439de1832b65dd69155484af62d37))
(br 104
(br 166
(k 8 14 0x3dc8d9462725789991604dd6f2ce5191a22c57ad22d22d2448b6916548bb9390bb2f67b8af88f17e28d1b0bb18517e54ac62661decf862ade58c8b0893dcc88bf2365482f91a58c5b48b08908b12e28e5591a15654aceb48da1124ccab862ac605196e44ad211b1eeab9630a35a4598459564699a2f65e458d890bb9de2ce5a445ada06f48c6397762462563064aee31d7b6b45b446d670a95a4b18b496d22d910234a32dc26eb49332f6778999915b4322b49632a43d08d05ba6eb4963335bd0b70b72ae2a42aa519575dc2dc55d6731ca5097157204668a53141de54810eaa9792a55f047af628cc51f42f65a45198a0fa0fa518813bcbd5d42644dc89023d7b5bc8d06f15e2fca90f70f72ec2351b11b2dc2ae7b95258d5f04e5672f69196f2ee5acaf899aa60cd2ec5bc8b4dc4dd573bd8d)
(k 9 15 0x1592b6cf96f1635ec11e9b95f48456d691631deab828c6295f2b69c8b392f15b504a98a0aae46856c8d4ed9d1372be0a9ace9c9570b312359d4908f4dc8d634624cd077ace1690552656756459c6256951c55c99ab62d22ae17ead9dea086249d0b38fa548634a0854b32b38b3aae1464791aa4afa1321de99957264af97b0caab224cbeb3a16362462451afa6741ded68ceab29caee0e21de9c8de4e81c44c81ec4794aaf85293b17d14a999de4e84c8528991b14dcef0aca761ee9babe2b2295391f58d0bf17623c2f66c4c49771c41bc0f64eaee2ee40a726284bcc697728c56424cac97b4e45645fd3b13354c9bb1a146ab93a2bcef2f4092448c513a66aaa15e116628164ef0ef2ae2ce5195f204164512744485dcc529413a56c9993b3bcab94705646f28ca3afe05925c5589d09d51d5f23410ec489c9022f4448921522664e81bc9d08f634a50c71021ee484295531464eb12055d5f4eca3933274bd08f1210f423c6d13a4682ae5645fca528e4e88131462c51c8f09d2feb391a0971564684e94a31d5f4e4715b43bcaf86b4ef27406492f1f4a95241f5475f455cbe98a1de282634712722722a40ef5258d1463893a5282fc77aa61deac8acab617628c56c4b8bb1212ae4e98a5ec56c8b4dca08b489d05925c45a8e05b1572043bc7b10e4e88f16925d5f2f45042be9c941274a3ada1594dca388933575))
(k 8 12 0x2ce91897ad656c204b29232da569372aa51c9e82254d2255b2843dc8d17122c5d54d15aa382257554c29a3245d5475ec5d4aa85ecbd53445b163121621365eaeaad8ad4dc15a284f73329dad204eaa651d6d08915a312b381e422d672b44685693abea920a11255516b2de16d26c7748f0ad22c51b0e2da29c4f89b3dd4d4cc2b45089993608f2ec4cc9b2b6c39990ad2fa4dc9d0f70f72b54709b0b15644084797109f13aa4a8e28e5eaea0ad19c2da588ad1427b89d4ed57)))))
(br 139
(k 9 17 0xa196d2b61525ad4d0a325ebd85184889533456d4d2dc5ac1ed6315e5289994906715ea1857a9a5582f5372662b69f854ca097a4fd6d13f13a2ad5f16315e4fc369522b633e56d3f05349311f6255b58c5596e13f54d1b2fc0ba534b71562344c8bd2ec0c1b1a5a92a5645a4a30a303893628c68820d751362ec488a311652850d213145d5b44fc5184f8a3aa69085b53f08113e1751ec5d11aa484fd6d292a983daaa2c6a096a4e84595b10e0ba98a8d946a68a18a196917429254cb2a422da5956f2aa15e28645ad2c485cc9116f61cc6969534136a6826cb295531aa48afa862bea3848a9ac4ac62d211a5a54d4fc2045186241ed65146409532d41fc9d08107b54c28c691695945a49f225753341694fc54d3328631c909691756d0b69334fd35046ad2a0b3a2d21236f4c6a92b1ac6af8b1b0e5a426d3318f56c48c174b50de8ba4e84cd2323458c99ad6a48b48cfa36a384689d5056d1494d58916924656cb76cc9196b33549066a92ac95f0625632ce5ad492b6b685bc9f9732d2b68b7b1216aafaa614a16d2d49d0b5334b4a8e16a1364ea821492d2668a093a37a11e14a3d89b2d4519695b428cb4acaa1aea2b2594990b1ace5d45bc5256333419ab18a18b28a0b7ab6a7e5bc66c919732bebab3e30e2de67d4928c284c71430a1922b1b1a2b61233349b0a1187334bb31a99850ca90a95b569534b108313e23454c588d61755b431d4d56c5ac53456d752a45792611a5f4a694346c534ba8ba95329a50d1b28c1464697505d2eab685647531a5d44ccad95f5f45ba9a13f5b4524b69435d4175112235495b54d3349b324d7)
(br 100
(br 104
(k 9 16 0x1692ad435d49d88d1f42864caca1d667c48c9daae5a4aa97567436214624d691c4322369322ae5a59d0368eb4fc4ec50d636c46c4b51b15ec6f56f02d53b6c4d2aae13b1437147133ab4aca04c8714ec99aaa33a1571c4b1aca2ca23451953265436342ee59497a8655c5fd3f17f51ca082ac6596aa982482ec9515624c710ab2a63e859c7d16707f50c955dd690a992f50ca35d4bd15f07114aafaeab2852ad25d495146bb93325e0a51675a57551c14638a7605d543255695042f64cc5787f1545198d26428215e899591c40aaa09320b4b5aa38a1a8228eafaea0f612a558264f724c0f6548af21d77063aea2c665a5e3e84c81ec3fad22d4b706985baea4a90e2ea558a517528c5d1a52ca266a08a3897a86265b10ba1435a4af92f1d54ed9d2357d1591336b4ce8548b31461632fc9f94a4289f89993f1c4bd0518b32142dc891562e82bea082d4bd4fd5313f2d617aaf97750c1745288551d75042a7e0855a5410a34ec8d5b427e645bf1632aeb384bd7b2de5b859c89885234d689fa5e2aebbbaa2de10e3223db3e62cb189faca27e58d2f055b7e59d771b42242cc44c5f952226504af0af28c850b30b725c538429464685385dc43b5a6445f9520bb24d671461a62245dd1b2ac6d5a45a417cb3a460895a4999561ee59cb191b54c14646846ad2286286b490a2862a6898bf58cb763446c5a4b1a462a69b8bea6630617ea9a7e27e58d2f6f424c528a910e286558a302145dd7d2bc5383e952a3821d472be55821c852dc7b06296eb2821493156a085182de8d90a5b8ab16729421459c930ef21c3e952a987582a4b75ed2f5d54d)
(br 107
(k 7 13 0x2bc9a8a198e17527c439522aa2ae2faac89ab1a187155652341524f8c6ad65e46d05dd6730228c6d1356f448c8db1aa69321431675f405d4fcf75b4710408a9947254b713f15f2924f88310e9f88154c19a4f89714aa3ada12a16e21d6d50c0e2a493f08750c7d5d4276be9325a89d8b7a86276b1837a695652359d2ea33a292ba9695b45a49f9435354102d64f84f9594ecb3ada2340f24fafa3889a9321ee2a648d872de13e5f93f53533)
(k 9 18 0x54c5ed4725e2d29f8ad05f49514729cb31762d248caf0a682f5551b56b27c7d03d95a15a4d82b49f136be861c4d90aaa84d8c385db164f8a75353307f057ac65357b0a694358c262b1aa6c68b5a7e2d621d571572fa143594ad1574fc5ec16636b022eeb78b3a7e2aec6a9abc8534535531b430eac8931572a64388f87f2dca38ab8a6aa6226a3ad64683dd3129a4dc4fd492ae51cad09b93f29a2b5650a69122624aaa629a4699a538538b69472a63f8a998e2da17d67457ca9ada0daa691a0716943692a29a42851c3792aba82be2a9135d4ad5a412ab2848c9b2ceba8b391a246a68b395a10ebeaaea09a631a0bd594b705549f17e9daae13b554a1afa2aea68979432a6b782f56529a9f8aa8c191319ab49350af2c6c68be91319aa683bd490cd4fc97953286ba84fd9d234c68af5645f82f53f594aa97d29a15e2fd632656b18d0a195558c58d650fa4fc286b28da286c69325b46683e90a19a26450cb6a7ea6af2050c99595630978b758c668af5542f457d532fa12a6684f84fa8eabaea2c62145782f5472be55c1ad5e55f50ca9aeab48255b10cd09519a5b85e56957d754fc2ee54c335470cd525752761620cb16643aea9fada5a8ad857ca191ab28ce84fb0eab94d0bd5b41f41c4bd0ef14d57d575d429a588bf2ea4bd6f09d8b72fc5342d24297eb692f05ba9a0fa54cbd5d53f0a697557cbe82868997516218b57d4d26c44cb317e5b85b85baeab6ac6a08668aa95b5f4334c9ada0ac97aaa8a19b11412aa564995f44696d6642ac1deb584aa764f84f8ef54c5ac534b59552a655854a765f8ac94d16b1565bd554bd8705fa9a1366684f8214bf4ec26ccd5b53f4cceb)))
(k 8 14 0x4f5752762d229d4d5ac535331410cb57c9d84ed7b0cb57c2b69c93b26e5baca0bb2c6af97b53423c2725b8e20479769c8b32342354d05195f4e458d4d32d6d0b29410ab15ea6ace12e2bd5b0a71562a64e8bb933282518a09472bd6d3bcd11672d656ca98b189ead6b78ab97d08d5349e8ab95b29a15f2c64789b4f565090af20fe4d88754c564ad8a6ac626aab9772a6b593215e6c49e94d24423c7112a2b56909b2c633e122b4a7a255870a39635b53916915a28e58cadb62b787b8beace535571570116cb8e2694955a57550459cb68b296d16d2ceb4a822ae122b498d53428e58d6d1411691572356d2a608d5b58d18d2a6b2ace2422555b4e423d37344d3))))))
(br 156
(br 160
(br 182
(br 90
(k 9 18 0x4cc1962dc7cb065cc5cdb751c32668cbd1b93e42d2cd8a1b56366c9b5aaf860cc5ac2c283ad832be9f8aa93b1ab11f1be63cc8b0ead82dc79ab69f8bba865180d70cf1f269ac6c7a465dc47c5dd2302f4d748cbc91f63c5bab61ae34d5f0c19e69f879d8f2d21a22c66fb5608d19e2f58f0679f22f4ed16e34587060ced1266fa7e9d97e0698bb15667b1e4ec34d470b71874eca39c227633ea39868986cc8d1633ac1e658c8d1562945e8b1876b167c82f4ed2dccb17514758cc31631d66385e8b716331ce109d9da1dac58b730a336a399e97828c8f25e0d695e4fc38a462c9564fc9795f1fced15f25e5e83e47990e5b9961e62dcbf12f2be6186898e28e1ad19f204791435d448ca195b2bc3e427630cf91e479c8115ec383e47917e0cb15a3c8bf205630448fe2dc3897a7699e17a0a317e7991a33e57cc30792c6679ae12628630e58d3b33c32c21ccf51c57c63d4328e5582c6356c2a8e4698627628e4ec7b12630c5583d89308d30c5d4ab1874ec8108121c204d6b16769be0bb91a4082b48148ca38919b527e51cf905d11a204f306785fa3e51c8130a11e7c98619321cb484097e5e9a608f28e1236b4cf1ad186598294cf1465c8c71b4126d689d0638da1dc5c8a317422c5789d2942e48d02ac711744888d5a4d11c916612e5a448d9f186d69750af2b4f9061b362d218f246b4b5aadb0a08f51c0e20e2a396923cc318e35cbd38567)
(br 94
(k 9 14 0x6b86da461b6559ee22c48c6795e12f1ee29ac612319ec99a615e27e12336cf715e4b8578f72ac56c9f9472c66995b30616ec38f725c1165185f9ee918c386d9ee55862c971b633c4ecbb18f19e2fd2358c47cb73dd4715636c56ad224650cb19472e4679a612b7a27e3dc3dd691724b86d97e28e558678c1ad269812e2fc69936316b089a17217eb48a31d5ad0941342fccf1a60db27e5188f97233c35c8d1a61eb22d2835cf71b61ee28c28c28c9b36c3dc6d9ae1a27592e16959c2b48f8af93f28e4d9b644cd30db2ce15a5a4d333c55091b0e1a65c869b5628cba848cc30ab36c16736d3f2465f82cea384ba7ed589189197e5c88d15b28ccb1913826bb3e0b3a5e658709562ec1c2b398628e6b86b97e998c98b9a5e59c9986da8625eb195b31c9d0ab17628c30c2466193a12330ca3097156579c22465f85588f172638eb18f04eabe2ce8f86fd7530ea185ca5e51cab05191e1fc5386395a0de1fc8918f06157c97856ca34fc23c8b26c970c709d0b931c7f09d18e389692fcdb12333c6d)
(k 9 15 0x619be36c67c5199e31dbd0c70a3214bf1691671e433cb4ac67c81862ec519f231c3e4cf1e57509130a2dc67856d8531c2c64d8559662bc6d02505599e368d32b419619634cad18ec290a7086188f15a2cc196a38b3ab6c28156af9632b6638639a618e618a33e42ce2ac5f9023e43e4c73b49d0971e45f8af27e2ea4fd5f1a5246b19da0d319e3c91a18f36c4690a08d31218ed486db22b38a39672cc1bd59c6dab6c5b0a19f59c2342e8639633ad5f32c58cc73b431cc31a633c792044eb823162d231d672ea1632b612247863ace1b6a1b7a5d41e4758c71a618e6790a4089d6b416730c2b6b38cf51c528bf37c638275230a5246678a318e708af83fa462be31e51d2326c56c3f8c7ac61694ed5f2fc28c294bf0df2ad671871b35d54336c6d2e40b71da31c9717e5286d9a619650cad83d8bf12f2ac638fe15651c4bced16748c798c317e9985849d92f0af50cab2b648ca327436c166294e11e630c6d92e1b6274678529725f85dcb393a13aaf857c9d1b6a184ea8e1d60e12bc590de2ee50ca314331ca50af224ab1b427e518a3a5e2fc7085985f97627e519da05928ccf09784cd9f2b65f93f28c51c598769722fc7f2741e6598a519e28e22cc30bb8b348ca31231f233cbb12f14655822d9f2c663cbf1b48d0b71c228e15e979da598f70b728c538769762e48d0b718e5283b4b736c50cb984eca32264bd870b3a8651c9795e55851846a5e51c9d0b705b9465785587b91a6787b8b38ed2bcef48c0855a446ace44c2e4b49b669848cf311a123234cf14a34a214b709d36cbf244d1)))
(br 166
(k 9 16 0x18eaf9793125d455ca98c5ad20a336cb49532dc67862d571b35dc59cc4ac623e33a5e5b35a4d30cf9637555f0b196913f30e5d4b1abe6d8ef1b4bd056c3dd6930e2bc48d632dc3dc8d6246cc639572c65a4d31793220bb36cd30e20bb913316b49a658cb70d32342dc468ed19e7790a0a557c77aea17e31c5d8b30bf0bf2f43cc973bc1162bcef2ac31633eb39773bcb18d69895a48d1b4d10b99675a4b28aa9632f5730f759c5782e8b395b2f5bd12a2ced6b1217a167625a92d20bd7559d15460c554b9b2a6a418b15a698af5a4c19876748505284b8c715e428428fa68825c69b7a35648c69baa6b45a4cf9565e8ad0899a66b4a15e42bc6ac8506890a7b93f05e485244638adb62c3b0a14a2547909714615e688c58bd15659828cad062cab48caf33c04991a519a22bc126518b19792d26d8af284624c292a2b4c30ab30e2ce36c579422ce56d6331c6d0a508f831d8f59db5173624312345b562c050acecf8ad6b431c5e9a262d79063acec28da1c93e44a850b0a14a2bcd11792b4855d4e1)
(br 170
(k 9 16 0x2ed671b4b99163dc698698f72dc2a87984896e1466790a1962bc689c22840e159c63caf92f18f67c63d955ccbb852aea6882dc48ccb17311356cc705d344ba9c2c282fcd30d359c6882ce468b711317e69902344c306256748c48ca316119f5d4bc98963c56c2eac484edc167d67614e105589157c709b6d693a189644226b98c4aeee681a67bb9a1ee6b8cf9cd33c332615cd36c685dd154d6850c664e11de34c5d069b2e0cf5dcef64428c63d5319e2a669af21773bc70854d6734c2a64d9b62a65e4c88cfaeec28aade8cc98502a9b63bc709466b457cbb9636ac57cb198f177614135ad33da508d2be54c2ea59c55d6348caf95334c55caf8a33446645d5851992eaccb1e5dcc49791752ee2b65dd9f615cd0508a3174488616740916ad5f1ab58c468c4848b0a31d6715f54c63ccf946d69c217309159dab02f24d942cf946122b1867c6b4916ad5f0a323eab85198e18ea99b64e858c33ca982ea6794225d8f50c322ce8c18cfaf261c54c9b6b467d7557cdb0cf1772ea918c73bc6d0ba8bf35c35d5f19e2b657cb38c78cf2beb19a615f12330dab06189246889aa628ce12d4bd033cd28b198e18eba8f2274a508904ed991c460c6b53b2ce5d4df07cac60f958dad2ce65abe2a66b5430448cf4bc2e6659f25b82ce5cccf1673065d459664e12d436c0fe4e82752f32dab0b51842d5531430ef32ca319f0db58c5198e1676b413a558d292e48855aea1465a9c205ba5e28cb50812fccf2f462ccf84bc9166415e1b58930e19938462d89275670ce93a664b18b196e09d58d5f0b72bd8309125e2fc51817e4e897122af8489de3685b94abc8cf96330e2bd77051aee57c5dc47ca32743164e83adab57c9709d2fd75344ed)
(k 9 15 0x15b2be2be679a609316e2885b8e2708bca8615433c6d85a9c236819eb3867a86e086d8da385bd07086f8618cf34c708f219e489720a50b9384619231b42a8b73446f4ad0c396934cc296a468ec8ecb32332c2836d1f27e58cb3869b2e4b8cb1b623c638569a62ace118b12356cef1673161d75e58f50dbd15b1cd254d68bba86584246d68125ad36c6b4ef5e45dc48c6b6013d22fd7933a1cd255a91bd5859f69414a708694911562b4a19b61de186708c731e2be62c57d6315f59ca19b648dad051a46678af8eb18e3bc5d1b431eaf8b1a460919aecf8812dca18389c25a97a2a62c265465553384af867caf9c252816130cd70df57cb502a6ca96a62dc334c57cc49b628e50c50d6314354c30d5f34462c4fd6128619f266b0ace0ab50d5f1971432ce5e59f58ce16b4614674e10409a628659caf96315362ccf14318e28c13636b126d85e4b398b54c0dab48b558c58d5f385ad0b39632e67086f8c750caf9f256851cef1732c61532d2558a38c5b7250857ca3b4abca8611f1535e49b1532c6a1967624db0c31ab3164b8518136b48a325ca136c57836cb194213636c930a1294c73842be58c779426786ad9f0db13318f246518b938469ac20d69b60d69426d972cfabe26631d5305b95f2866d8b08c7179284e115334d6327412419e5b9022c662cd30b08927085859f2c650c615671612c654d8b1c44496a5e8c1855a8633a1b6b38274638bd2ac758cd8ab2ed4357c1c24e8708ef16e16e4a82757304ea86519562ce2dcaf89d2fcd10e11a527438428c9d2ac5f97a1f22be28670b5a5aac218954cb4867467cd9b5a7095305cac27798959c54c5aa86c585596916757c37635665ace312c583ad9d50d530bd0ab12a2142fc9d345615dc0a559c25d791673165a97309716a25561384af8d58bf1d61c25a96e0c58c76d49550d633b575))))
(br 155
(br 111
(k 9 18 0x314c58afab614618e9e82755317260d5914d0d128d772ac5d5470790ea2b2314a127c2ac28dad32a408d6b163697b4f4c28316ba8daa694230a0a1554c293a468468d69852742429e89e942a397227a30a4e94a1262742be9e8aa90217511ad0a9a24ca11722940b4b4650a7aa395228e2ea5095a2ca35a4f55531613a0a556c295754f4b498503d9024f452aaa14ac69425a85dc518a50c3b063696567456ca3aea0da0dac28af9692ea51ca95342ee14aba97b6745ecba850ab2c293a629860b513a619210499472844e8a54f430c5597e7c85595304698a2ad590a51721560c595526ca92ea3c8b916a9e9862aa1992a422cc554c2ac2ad9957c152c18b50ccaa62c62bc4eb06aa84e857b06bb854a9a30620445aea6197e768aa8274ed09d2c63a95212e2aa5394a0a904e952aa9366184e8b197f4f45a42049d2ea07bad235ac09751b413a3d9952a53d30ca1061aea594ad0549362ae4e9a61752ae29c33eaa8afb1606f554ba88f58d832a4bf0a913a688644b495a27432247861ad209d28ed68c0952508b4b129e827589142c28a1aca5c83c857d7f19960cbd84baea7683c86d2eab28229952846f4604509851b40da508795d54d08b1752849d314db)
(br 112
(br 170
(k 8 13 0x17b2c62742d427466d7713d58c36d7b31ca709d31413654cbb94e5595b31c5ec579a605598e5a8d32dc2945e8b085bac64e8bda9a6db0ebb89b14655cbd85589b2d42bc4e8b53142746b53d29a17b6b44bcb527aca9421362f64e813a9eb2a5085ed951830c7275ad1f45a4baa9a1ad2848d2a42f65ddad0adb42ba8bb8c75644bcdb2f4c3017a77aea5ecbf98615b30caf1830a98bd5d4c1ab263a6633227409726cc3156548ba96308725e6196a1522d4af15925e16a21cc32f42a45e96e2ea628294558df93a2c64898e03493a4b97a11e18e4d9526d9da0a925c244ab0a316a34c4bcaf087146618db2742ac6191a2d2214c49852eaa682755b0491225582746f2c26d8b52f4d1)
(k 9 15 0x2bc6d30c688b484b986051ab2618911a64697a0ad18b30c5bb5a5a81864ccad09d2664fdaf02dc408c7274b51a2a18519532b24e98634c68833ead9865ab16d68558a10cd95331ca718a34c0a16b49d30d9d16917b0c312e2a56914ed18e68564c3152b48a761c0975a4c315931d3303d92a21c638c32d430a07b2b656533674c30c32b6c38c296a5097a15e0c72b6ce8ad9860f2628acb164b82f6a3ad20bd67d5f0790bf8f26396956431c2a56954cab15f2b62b6618c52d4ed5d417a274a70b497a508b197b2a62ac2c65d5532be56cb50b51832c6b49da6386d86b31628457854d3f0ab2f656cc5b1e16562d5f2d4d305ed612b65d4a91720fa5ec9d18106f30e2bd691a332aba9421955ecad96a2f65d45d45857b2742e42f64693a2ac346bd9422bc6d0285a332ebd8ab2d48f1571572c6bf9752be17f284478b55a427caf92f5ec57b1661a7a0c391a2f62665ed751a332a2f65d58728ca130c688468af18532a2b257942628628b997b15e5d4a131c5ec16ebd8f717b5d4c718717b5cc5ed9d0ab5fcc33560bd29c1a35d4a130c30cc51a26d81f2c38bdaea618af16e0db3e4c50af3458b5a45ec57cc30c361c214d134d4d))
(br 109
(k 9 15 0x17451cc4862575274b90c52b423cb28a108b1610bf26d550bb2dc1b4a12f4568698a10c49632c2548c58b70a958d7b05b8b1b12aa9365e94e17a2e6322bda9a16e4e8deb0a67d852d24d98b02ab3e2cac5af6a68b1836aca136a697a17a5ed750b72aa2849d29c2aa5e8cf8b4b66a68b19752748b3158709785ed2f4f4a10a90ac93a5b97e27a6984bc9b09b2fc56cb18b18a961ca11870a92fd7b15309d56cc19a65e834d65050aea2fc4b897961554bd1bd0bd5d42fe624bdb0e5d46d5345ec484518caaf6ba961274c518b18a1832c62f65a58b4f45a4b2b1a15a23d7517533a62869a9ad1abe618bf9632f605d6b57516918d16e58d870c508b1b412e36aaa5a42c2635552456504098a2f6314af93a11e25caaa865a5752f42dc16e429a611e548b4828cf916ec89753145a434d7b2ea57d55534d116329a08f63c9fad21595d5a50ba8baad216360cc7aaad296e0b4b16a98c3aae0bf5a55b1755cc2fe548bf96e2aaba85fd555a56362453427ea6ad2634322df95919f1991e4c508f6a416e62ac6ba867cd5aea58c12e55d8b0b758d7f5555f05eaeaa18316c784b93e16eaf83c8e09d516e5498d13a5faaa16e2d262c7953450c25c554a92dd755eced)
(k 9 16 0xc501acbf2344fcaa8205752c615363d810a988d2fd8b4f411a9eb1a7996a2a611e9197703d96e2ac2ca4098748ca396a5e8c58234314548b562cbf3ccbd84fd8b2dca70c50a12d22d26284eaaa306ab85e862aee54cbd15a908a984e916c695762c2dc4d8c592631654c8b2d42ca2f4568c516ac5abe12326d7b2fc57c54cab8c096957c55caf96ac5868d5f28ebd91e27a3142ea5c93a2a4314ad15f2ee2b6c384eb1627abd97a7782425a55b17b274a69473145a95e6181f58b0d32867982eca191a5b8f906511a0bbb9ad2877b5a634d48da5e8634f91833cc2f5ad2d43cc0816b4f32740a19562892a286156b4855b1643855b2218a5a4bf3b45a43bc20428c9d2d2629862d4bd5d4274314b48c596a5eb0a33e3bc18d3bc978bf5dc2fd6302eb5aba93a31a28cc192f18d2fc8d0bf3e42be55818b2acef0bba46132ac88134dad14a4e8bd9930c595656c6b57b2745fc8b17b2dc8d30c54c1a6c58afb1a2b657cc333e1a62ec1fc9d5ddbf0459862ec55b0e5e8bb82bd7721c21d83063d7721d750418eb2a42a4ab1761525785491618b15b5d4634cfaeedf97b274bf3b55517b067d6923daf0ba96e2a45d5910ed17a2dc2aca92beb48559891521eeaf97b234214d362c10ab4824c25cb7214368b4922c884281b4c3644b4aea3221f24291a62854d6916962c6255b077b0e17e69aee17a18ac48624ed2a469aea2ea2ee69abe15628c34cb75ed55534d1))))
(br 170
(br 90
(br 118
(k 9 15 0x578978af98b2a637ebd85192f4ec8f01e59959cc504ba5e21c519366186196e0f233e58d3d31c2665789188daee2ee3cc59c664790456b523234195725736648d2ee2c6b3a5eb684bc9717521c2ce4387c87cace2eabb8b38bf54d2315331658d2f1fc0592ac790f921c5f91aaf8c985e9162c62f52f06197e2c8a98791462fc57c873e49b0af1560f2518ba8a996758d2f31411210e488654b695f2a6cc8d585fb06b183fb162c8b18b19532242457309162c2bc459327ca5e5b9960bf3120f28daa615b59c59d532ae17eb18ab96766c46d7730c10e30cbbace50c9e8bf57c1020f211a409265f88703698a5184e8b38f221c1363147902cb32388a92fcc34ecdf16317550c11ea197656c4f57b17b05b59928d9110e2a608b2047c9ad10ea1aea2b604b204b69160a311640a765fb362a608b58c6646b461d9920457d9f4ec116ccae6cda5e3122da2dc32a5bae69795716354c4bc294558f2af9962d2276cc97318922c18a619ad12f625631990bdb32cf8cc8c4ada458c5977061a46cfaeadf8978b69911ad3cc28c5fb1a9db0e25e48caf59ccf)
(br 158
(k 6 10 0x91b12c5ace58c48c6655f5fcab8b3a5e2f62f6b19530d350c58d2f2ae12335c35ab19c2bfb2a30633c18950ccf34c50c654e0aa615662c67a5e70b0e052aae1ab61d5330cc795f14333cdf)
(br 182
(k 9 13 0x306ad94306ba42bb85fa7635a35a90abe30eb3870a5e2860c30c33228fab6c18b39431834ccf30c885b8df6b5874ec38259cc30bf17919b61d212ce67abe2ce18b59ce12e697b8a0af08147cf315730c37d3b11361cbfa76276ab8bb8d6844b32cda8667833c37cf94844ed6757c0cf3cc638cb3443e4679269784ec8f9e62ce2ce9d99e2ae61855d875dc31c70822d9b33c658eb4bc2eacc84eace276bcabe528bb91f0a1a42af93b2ce4bcb76cc34c659951a227635c6995f25e7082ace12be4ecbd0979c21f26996e50cd14ec6894608d2cd2f09d9a25f823c5f9a2628a198e0d113a979960c718a979c22ce242234dd9ad50cd33cc3329093b15b33666d99312a1967047b82625131133229db0e2761672acad8c4a76cd8cb37c484898cb276ca8ad9570c8a76cd83c92135a5d543196bc99ec786b84e85a47cb5a2f4d30bd09b2b6665bf0d693a1e53b09b2dcd72fc5fc1a233cf363c55cbc99b30619b55d9534c34d5f0d15dd210618bd5e4678bc9c2ba829470b1215e16535a35a4eb322bcc6b7e17e4cc664cf624d159d23)
(k 9 19 0x15363cbb95f175091b3eaf891aee54c9d97e19912367d5f16558c34d8f0cb94317957d8b54d211461871867085d4e15dc678ad95734d1302acc73852f02892f07128ce10d70a33848d02497e2243886b91a08717e6989d9beaf85189da262464ec28cc359c31d2f3840e26193e16737c234619a655902286286688c786258f56cb39432a669828c81063902978978d108128d67384f3022634ca11126190231c6585dcc396728c57c870389025f9ae5b833ebca464e85fa7661d5f0af86f30ca928633e5b8af85dd876ac57cbbab605fa4661ac62be17ec391a15f30c91ace16330d6917954cd30a99a62dcc70bca464cc699960991221a650af2045a3e69869a860fa5bb0e67817b63caf85fac65dc5a4af34d23286102224b7344758a984798628657c2d29193359c57d5321c5fc579460ab31d2f384bd6b421c2c8af9f21ae3e4a906792f0d15d48b187154e1052887384ca93a0d12944e8da30a664688689f22262eeb39a62f66cc59da113b2dc342b3abec892f1532ce12359ca99c250c50caf0d12748d8af88d977226b39a6d691a2be3167086b95f1a2ba8cf1a62be48c5b8136bba466997e0c31a670a260af384658cf28c3852f2f58d))))
(br 105
(k 9 16 0x15b53455c55ca1b1e5e863cbd54c16e18422ccf2f467a26d28d29b654c50cbbb1a5e9221f2234851531e64e82dc5f97a3cc4f4db2a433c2a6c88a998f2ee908b19b644c24244c9133cbd5e4990cf0cf14d13a6daae1232ae678f32345dcc3aa6538a683c91a2da534a99b66f8bd8a99322ce2f654c792ae468484812ce2f65a40f64eaae46aee13aaf855cb491a20454ada53459c61d1f13a2f631c13a578bf59d770bc8bc93a23635611e8d93ac3a4224612e4eaf60ab27a5ec9d31d5f17709d57c1544ea3eb18afaa605526c57c48cbb890abee093d27427a4e942ab82fd5f0c5abe0f757c5faee15e2f2afab62beb1a4615f48d570afb562345dd692c68f8af98754ca92f4c309d09d37c13a6f94211355c274ab97748ca994e2ae5e847cbd05b15f31c9d09e97a13a53aae17a55c5491a0af48c274aba3e1792755f284c33842dcaf84e85649d2fcc315317a2a64e96736c13a17e469e62ac184548498af98d5649d29a61855d9536c1bf275592f51f18f18b2d2b395f1695dc5dccaaf617e2ee4eaae0c3163484bb93a2141c24e922d6870830cc5ace0f957c5faee17730c5baa64684c8bb91aabb1a2f63165ec5ecc5b1a5a56718f17eb185f81f2df97e46aae13a0f96348d2aeafada2ae316c680f4db2442c6a988d2154d04b91a3065dc5dd7b18f2be2be224c31670bf5dc8d4842ee7baa64e96904848d275570d5abe55c2ce57c8d62c635531ad2f254d630579de46d77244bd48c5dc21d8f18f27413a79ab213a13ac79b615f36c57cc7aa65dcbd50cd1)
(br 95
(br 104
(k 9 16 0xc79992b20a333c619161e6428619ee46c1e654829454a421ee4887a1873cc8518f2465dcf90b29b61ee61c8d052aea58cf308f04b9523a8c39232342348130c15e236c394a246469f236867828c6d1e62467c8b723431c810428ce3dc8d94a08548c234919f20fe6d85196e488bab6833c3f9332945485ec7ba460f715261ace1222a53b15312333c8b0a93cc7c87b96e2be8d91ac6859c5b836cca9523a87a16e564c691a5d4b19322944888b0b3952594db0cf2c69785191a2662cec38d8ac679854851af625c5784c9166186d897b1e7c8da2c633c54cdb2154d0c505791e20c2bc870bf86119c5794a0af2c6d68ea0ea4595218a408778b18a50ea5488b15e4c862c2a45dac61572c6bf916368c68c2469da16e07cb4aaf81e98a3bc5b86443d23457c48cef16ec69225d4634bb85a4af0a528cc50f757c2ce46ca30c32bc489de2ce3dc458eb2346d2f405f063d6d2e65dc5f3cc8d0bd54c2345dc22c2f91a918c5aa6768db6fc56c30622d5b6fc65c3bd87116a996315315b5ed7708d116ab823d7b57c2b62dabd8bfa6657cabb7e3a9862e6564b695f15322c57cdb2c69784cd530cc96348c21c57c8d2c6c4855aee31658d533b428c5b4c487798967cb19772342ad533cc54cdb06598b3b432d6318b36d2f19d11a11ab68bf8ccaa62c6c196d2ee548cf98d57c2b61996258b48ccd95f2a61875652f15b5dcef15f12356cc1857aee0ab48cc1a66bd986b385dcf30990bd8da31e519e65648d18754c58d2f028c5491a7994a2ac0a96246356d15c3163fa5e6d86647f1460a367cab98d5dcbd8bd8ef54c6445ecbf8fe0b2cc84c84b8ef1b465d9f6345191a7684b85b0bfb3e61d33017a30ace1debfb3e2febd8da07bace7795f04b91abdb1a0c51de57d991995fc5dd7b1672355708d28cc34ec9d)
(k 9 19 0x51ab64cd8315657c30cb3aa60ce3563c89d16d1de1bc164c35fc35a4698d09d1e419c4e94acc8b6ac69d8cf97b11f33eaf8ccaae1235b4c5ace16d5cd2f0c6b16a98af98f2ce4bc5ed5358c4bc20430ccfac625d7f17f61c6342c8124c325e4e84d6653b36c23e6d98e0a34bc15b5e461d3b264d704d9ad2a627cd74cc21c979de2ce2b605dc6756c872a42be2a4a11f24d8b39610872a53b0a90b0a7626c9d25c4d49d9166b8ef30c2a4769d61da6385084098e167276768b71165e42dc3493226a5ec102bdabe6186249b0c35e4539424e8274992440ce4b8c39672a65fc54cbfaf24589e8c6aa62a6b18978fe25e30c9d26462458cc31894ec978bf98754ca71231632ce618b18b1abe5b45fd734bc66430d7f4ec312b18c6a76a99da549b60ed56c9d8911166797a1572ce54cf30508b68d21023893a13a5b4a68f20e22049704d90225ca930c07130c7993a1863c94d11a4c82742ae1bc9d4ecc331e2dc8b024c52a763c8a90a913513a13a528f21832346d04911a408ad81e4a511a9d8b384ea764095f13b5dd6d0a99832be369755342660a311acca763c8578a9204ed30cdf057cbb91a3a88b276276528f22844c9864bc558f317a2dceb14d13a2ae1794ed7f03493aca861d4d54ca708513a4c83694d0b18da5d55303c94a26565057274df0508815345fc5fd4d2a42946546556d2041e4248592649d30c2fe9784597913a5384bc9d26423c4981c4a91422648b0671324b9865e840818e7c94a2fe6192f2a65d45fc811e40f261c9dad213b5a5633325d467cb192f2ce0da9dafe0f25d5532a4ed36c06d2da6197908d116768f22843b49910a13229c9133cc5))
(br 85
(br 112
(k 9 17 0xdf13d07d2845e98e14242850aea3386381f4c72445e9ee0b399e488c50f72f48b0689221229995e0ca2f415cc3061a26c692f1f459ced0c319430c8d12f1b65e8ce0bf8c706f5a4519862dc7d0a1050b1a3e88f2f4469ee11a17a999432bc59c59d2f2be50d3d05799642819461af22866f848c5e98617f28ccb4cc14aa69a20fa30c5e9daba95218e0a330c8d0fa1864cd4d0579027682bc7698a4cc6f8b31232f228c6f99629a4f4998999da6394a09794e639330a33149e8c31351f4a113308d1be2663e99611a15cc31da548f21de2663b461c21c5fcaf8d2c6a6a26a4f57b0a71594ec5b4bf92f2ce999020d20f64cc97983204a330c5b8539b618654c32a538204a7284b3a5e50c4bcbd84daa69998e11354c60c1865795308737d6715363d332be0fa2dc619674bccb021c978b61026389d92f28cc317b18e2fe9d8618635535e52f29c30c978af097ab2638979969983bc54cdb1463883889224410e61902194ed2f44ec235672a628615e37d332765182e81958d14423eb395f124870b391f15cdb0c70871672bcbbb1e0a322c9999919959d5927636d2f3449d)
(k 9 15 0x54c50c9a9422fe4bc4bd5329c2cc6d82a44889d54c54c9b2f41b6a19332ce1365e98e7681b611243933122122519da5e99633c1865188514322c28c28c65828c6399eb38564af953665751e4549da3ac50cb994d0cfaea57c4f95315f31654c5d5431a54ec7907918b2a454d3b102369da0c390aa693231e5fca992f29cdb0538b6a5ec389796d5e49d3140a33b44596d0a32f43224848b2343d0db25e26645b4a2864bcaf08d05b94617a7785e8d6b3867a4217a16e57ca536d8d1432be31d5328650d77276ac9de0fe3bcf303cc5f1ac5191a2be3bc87017ca310e7797a2be0af48c439de6181ecc5173186778bd4bc25e0feb38ae25ea99b64e8b395311f30c23409d5dd432a679a4214a2ce5d43bd531f4469da06715e7687511a1da4e90e0fa27430c8d4bc10e4e8b39533b4db2a431c234a98639864e8bba361532be2faea286578618548df0bd3bd671232865789987ca86ba90e17f46c5cd33153077b7a91877a36b386791b4ec2eabb93b17533d4328c54ca195f1232a6678bd4842ce8d857cbfa362a64ea762362beba98750cdb1770ac98636c9d0b39532e6628ef22c1e64e8db17f29454aea2bd2f1b4d1))
(k 9 18 0x1976f4c68f316e9084848111211a0da508792ec55c1427b8bc90e5e84b8c54849d16723e27ca30a309f09d8a15e55f2f4a930c2cecf84695e1862425eafe9984e829c9707b2a6548911532841fc4b95708f63c2c64ed7f29caf98a0a3594a998d0bd534995e42bea68af93a0975fc8f825c9d0a12ec56c50952af97a619b61632f454c2ae5198a5096d32a1460da5e9866781bca309721c12e4393a2fe59cc18912ea6284e89a95f25c25c4898a14e1363d95f1532be41826c9730c1b45fcafaea0de29c2ceb491e2be3f9531e4c52a42be3c8a70c50c52be3c91e2c657c832ecdb06d15e1225e99e768cf8bd31e4ecb195718f54c4ec58d532ae5dca704e8ba84b99f1eca99b65e85295e33c2ea66479314ed16309e952658af16e10a04b9b65393a62b2a03bc87274528ba9672a4cb05489d32caf07c95e5641ec5fc6f0cb1753bd8f28cc54cc2bc5085e89d97b0bd2f6af8b64cc5fc5e96728c47c4d4f72ceab8518b38a995b2ce519de55c8f95f15b2bc2b6af8a314e2dc59caf5ec812742feb391f2be1b6cf8b395f21c266bf899ace55caf9ee1673bca30f72bc59cb197b2be9e8538970a35e499aea549867080f6548c329442857c629b63cc7c8da0a33847c8c69863e86b43bd651f24886d8ef1b4bd19915f36c63c8d9467686d85fcdb2be18d57cf715f484c313b0e11867b8df9335642f5210b38de2ce55c8f36c7b2742b64ccc309d2a42a48b1b12ec3bcdf831e77a6608f1de4e842877b1623c65b2edfb321de8d84589d11b634bbb622b66658f18f5b446d4d312b3953199236bd8c7aae11b3bd77644a30d71962ed830e117a1de9983bc6193a5dca310a2ed590274c314e778b7055c8b28ccf4841264e8a316e0779522753b11f25c13ab395722cc308b2cc5b4af9767b91a11a152cf87b97b0f73842eca963c7786d8a90db2ecac8678b33dd5f15f0a33dd7708f11b5dcaf20cd1)))))
(br 145
(br 158
(k 9 15 0xb736c33cd30a30ac9612ca469ae36c3e4594c691a698a12f41a6a98e106dac60d358ccf61c36c508e104299ebda8e5382ce5f9b617e2da6b85d8468a12a45b4ba93a13a03d952b492e09726c549426dabe3bcbd08f142316af82da595212356708d5a415e2a82a9420ca31662d67534ad96316751d690bf284a91872ce1675b5212f64e97a6981e57b03287916d2ce4684baf64e8478a395b274af1b40da5cad213a13a2355b2f611a2f55328c5fc18d57c9d1b42757b0d35a41b4af05eace5194218b31a61c5a453afe28c6f33e0955a45988d3bc59c3695e549c2618b28b2b12312af8358678b72ec2dc4f8cf0b70b757cc30cc96d30c4db12adb0e0c358c312cc8c3ada2dac7ab6ca833c56d5f61c33d8954c63ca38c398f28e0fe11ec383165bb0e59d650f6af8afaa65e8c58caac632a2ce1ac5d59562d5306558b61cb3ab6678e7868c4f59ca384c8558c5ab626c50abe19e16133cbab16a9b0e28e61caf30cd30c7a8e30e63cd72ce30e35c35d8957c3462bd471475fc18b634ba97a2ceb68c382dd8b5b5ad57cc31612fe30c57d8754c2c656c58462d752fea9b2a15618d5855309556d8733ce12d42be5e85986655f15eb396a0b908d14654859c8f0b35fc2cea395e5a9867085e97e2b62ec2da57cbd97e2ce5c9526d8244b90afada584234afac6332ad8ba98154c5b457d872ea0c357d9959cb515f2a65a4bd33ced)
(br 182
(br 171
(k 9 18 0x1f20e12745c8916545e8b2b761b63845e8e49867b85dcbf15b63d9f0f72f6664698345972f666434423edfb827093aac86b8d30bd345210478629e659c5f32e58cbf19f3e4d117723e57cc318732a6784cc27499ab25e859c9d15219e518e499f2ce5d8b3ab6276ac9a26b85189d89d9867b8428345a53324eab27082a44e97e7691a0d74cc2e4ce8e104e98acc986146678234c30c31655e4db1212f22947c857d791f26d98a1722a433c2e454986c3861a6633ebc9c2d2836d9f2ce768f218f58c1b6c7b0e1c231e6d9ee3362eedd9a60d33cc34c569863b434ce10afa42724cf8bf2b25e85d87c95a0f2534768ad2a4152569a61522b4bd36da318d1870a36fd590c31da2fe68b12346d981ae478d30d32fda30bd6358f59d690df97a11211a204c50bf2a4c30c50bf0793145e85f95a618618b1b12bc82fcad654db0c533c16336ca719b2f26784089d152102336469672e4c30a908f8bf2a49b12e2744597a698cb83e4664cb9e6468cb9865f95f15f17eb1835c62946679a20c508526a5d85e99525cdb15f23e59cc311f31e51845854ac611a4e84e96336cbf0bf2ce66463ccc96728ccb0664689464689a9991e4cf3b5911991a213e30cd706bc876245946986997edf8708d366c4ecb195b1af5946259b33c34428ce10cf11e6b8479a6c7ace19e31263caf85d95b33c66d7734c2b61ecbd13e13e67857cbd30cd7484b5)
(br 163
(k 8 13 0x5784e8b517219b2d48f30c5a45a95e1f2ba9630f95a4ed32c34657c479866b8604b52d21c25ed7934c16a7699e0b570cbc99630c6b8b535c688cb68c67b3e15e998658d71a22f26985e59f2bc2bd335a42d24cd6759c817547c8e11692f4cb0d6b2a4ccd719b33c2d4d35d487056cb18792a59f1952d25381ecbd0ab17f17b2e47917a15a27c23c5598a2f42f4975a4a93b42ac58c912d25ecd10d18f209f25d6908f5ec57cd330cdb0c302fe70af66193a4cc04691ecf93a68832d331862666895eac8d199f05b8a90cf2cc57ad216e36c67b3e6886b82e46d1a209b5e4d18b31ae54ad2618708d74ccf7)
(br 166
(k 8 13 0xa311668946c7851891645893b41e4c30ed58d9f2fe0cf36c9f1c2778ad33c6b8b71a251868ac6c38d6ad217e2f22dc6458f56d7b1890c89220d368d693440d12ec548da35a346b4aea61abe18a32c56cd7046b0e688c19755fd330c519b3225e80ad47d692a41e454854ad262828c8d32268c548c8af25e9860f7234d18df8deb46b496308d0d1b7ab4b0e11a33a6b5695ec12eb486b569234851bf30e3066fd692f658d913446445e9690853441a23362fc619b6b48b48c3644a93b567)
(br 173
(k 9 16 0x4699e0bd47c5a4c3ace0bd2fc678b70bf2bc59d8762c384678bd0bd21c32c5696ebc9a62d238427c90b0e0bf30ed58ba9875a4bd18759ceab562eecc9ad31e5a4b3870946bc82dd212f2678708cf97e33d9535c384312d38b285ab12cf8b48d319ec7af21b616ac7b2a05693e6d8e11de1a618a5a99ec391615a1aed18d59691991755a43146bb3ed1abe1cf16925ccfabed385a4d765c67d771910bb0bb2b45ec6245d55f5a45ec8d2a4484bd8c89724eb46b381e4bf2ea3841aeafaf233c38457c6bb46b385f97915e6996a09d17a2a41362dd212d4d71592f45785b96a2e4136569de16a2b4cf484d304da3e135314cf28c1e4234274469673bca338428c4f84e8bd25cdb61c5ec548bb8bf056aea8f96aca9860b55dc5dc5a98616a2ee27c5dcb530d9f16733e5e8ac98f18f59c6b85dd670c32eeac98f2bce14cc32c1de0f92bd8f0bb93ecf99630ca303c88d16a314a333c2d42d42d4a333c16a2bccf31433c2f5691b928c5a996b383c8cf88b2d42f24e84d88d2d43e56732c3325a98a5f84d89717218a1528f96728c4e83c897244db3b4172bd99932a5f93a2945b8c199f2a423467cbf28c1f25f95e4025a490af20b71f25f96a08d332f08778af6e42d4cf19d0a33bc678dc97e31257ad2b384b8549de2b2578a30d3b1e5dcbf0c39462d4cf05ecbf28c6785dd9137e322c391a33e34e57ad215e33c34d872d567069b220ef28c3bc518cf2f40b397727533664bf17646834d912bc61c57ad2ce8798518b55dc678c35e46b0bf1222945488512132a0bd1f230cbf28c650af15221569059c59c8b2fc4b93a1860c359cbf19e5191a08d3cc5b8af19e5a98a1654845184e88d91a2bc15ebb8bbb3e1f22358f664b18488c791ab497e0b3b0e518b515e678d5867b3e5a55f35cd1)
(k 7 11 0xcfb2210ab493a634c89696fcc3ace2fe0a31b44e8e159c2ce214a333c8d04b89d23432c31a4eb16bbabe688634372bd9872757f0c592125c1ae3459f27438411a4e9a21a25db1a07b9a24bad21a22424e84e9a32f4d357c63434d6917a5198a3449d2d22d2468c6b22c3835cbfb3e5ecc68634971a6b4b46b39860196bbb7e67caf384326bb9ae0d730c1de0ef5a48d2ee6897a1692bc3bc8d1b9274e159d33)))))
(br 166
(k 9 17 0x2fe3021eeb48548d361d8b1950d16146159158c33630d635cc35c578cf9b634d4717f061b0e34da355c1aecf8c397b564675830f25d41b63859f1891462f2ab8bcaf661855cc36541c213e6d98967c3bcc4946312ab861af6c386282bd75385332842ea0ba9b6614a92f4c31893b430ec49a234db90614b198a2f45e57b7b44d5bd1630da68857cbd8af16e688678d309f2a66d98508d344b198a4285e9852661a6bdaeac8ab62ca624c698504697ac881ac518a3234678d71870a3384ef0bb57cbd14a0a315e5e95a3683845d8479b636836946628d30abb1268cbf97b30e1a6ba867dc1634c286986d8bf2f42f5a3644a930c30a6286cc8b2f4146508c50abad25483856908b284bd30d79048ad264437adc8489631896f457ad21a614a54b221e80f75959f234146cf88d95237ac5ad20c51dede877877b16c397b64430c7095e1896445a5871b1615631b411a11adaad26a4bc985079851af646b2254c850c595270467cc58c59520ef62caf91a316bdb222f264462c54b82b4b1a6886358b3120629bd67cc6b820c328c244c53441866d952c88e08c698630e6f4a91c1624ba8628c30c32a433d872ea17a57b16b48b486d97b6442fe6d8bf625633b567)
(br 178
(k 8 11 0xd330d5b5a4ad06534418754c30d5b2b4b50bb56cf31ae06d30c6898a2b254c3455b2ce6982a95a18659d8d15b04a9a6c696a3ccd11a62d45651f2e6242b08b0b1a0b930c1b4d118735a5aace6791a1a60bb06292e6d986368488c38aa2449934c244d72340d71a52245cab661ad234a1a52443091a18a3bc28c7b88b2346d1a50b768c2451f5a4d10245a51a257d5b1bd39a1762bcd71a632af218b59c30ab385fa3e5e55b0c38d69a6ad8ad9ad57c30eadaa631ab39ae16715b316e588134cd12d4bd)
(k 9 15 0x17330c5cd8767557564654c381772f5bd69413a6b8d306997a2e5a5674234234bd17230e7686d99b19e17abfb7ac8aae0c39c24e8ed17a1721da6286f5872665eb22a9ac219d5dcbd9331772f6768c8b2a0af314708679da24236cbd61c06d9c2d68242ccaee0c32759f674a11995dc9d85e84e9aecfb3a33ee68cc9876b59109f09f33e7698766caf99533e34cc30c31dabbb4abc834c6d93a34a76b121ad06d73435a4eb4abcb0a19930c34cce85ecce9867093a26609d6746746bb4ac397aacab61693b435c4cced1332d4152d68ed655610ed32ab985a4db04e8bd6b5615e432c30c2f5ad5e434cb505589d17a18a5a99633c25cdb3b5670bd0d74ccbc8c8b2a0b4b0e61865a66b382a45dc99acec8859ca95a4ed0ed0ed5e419ec5b0e19e17934c70b5ab096aa986b4999c21865eab2266199314c31a61861a6102af8af34cc30b732cb51b6d6832d330284a333e1de2bcbcaf6d69861ae2be438a30b712e21c5198618628c6b95e5a9c20b532a36cc318a32c36c67862c8f92a5a850a425a5ad30cd3306568afb46bb95335c1ad35d5f5e45f8cf15f19e2bcbc9a65a8af8368ca5ec694c38cfabeb485f9691974845e57b0cf28ca117b0d31aec396a1b615f36c6d1770a157d2115f2d4b4b46618578cf85fafe54cd71de9997a09f5ec2fd890315833322f59f2d2af85a95f0a316a6285a97a6581e4b484a8872ce5a98612e6d85796932ce10c52ce2ec664a30c52bc665ad0b52f4cf3b55b5d417f32a5483bd8b59d75062cc347cb3ab255d8d)))))
(br 105
(br 175
(k 9 16 0x11a31ab28b3a9ac38b295a2f2564b2848a9a5e8aca7a28638447c5e5ad2ce5e98b33c5595b33ca3ace2dc2d268ca3ace43851d6717ac889f8f908751d830cf2fd6d0c18c3aceb2b1a0a19f2c39790813462b668dcd1635e4bd179286384ad31a10e17750ccf17a31e7c9475b57502ca49b1656c3d9c22ac62cb716d51d3d2d42ea0bf2456d085534b717551c55856d8309513a535750a696e29ac5ace0b715616aa3ace1725a5755b431a4e8ab564e116d05b891152a6b221225e83e56d2741225e8a95a4db3442b45989e9420b495a2eaa698a27a27456843ace26a509726d85dd432ac17759cb50b533a6342e56d274a68598a116a9e8a68a38f75b42daa3a7a13aac91a2b4e106d97e1a255851d6d2ea634b53e4df02ecc1b16b68bb8bd15a05b93ae2ada0c52344eab216eb2ab631618eada9a1a360cc89892ea09d16a2f5756b4ce9350b1952a682ceb4b7e16abc8ad9a51692d5a32aeb6a8e1792745848d15a3161722f48918a2e45b91a30e55cad484274ad8bd31d6d0a915ab485b9472d41592342f4ab93a2b56d63417a2ae3cb4a63456cb559428451cb507b2a41726ad2131a2b66393a07728ed68bd2b575068d572ea34662d69055b165cd8d2a54d47cc3)
(k 9 16 0x28e5e461d5317556458ca9b0a32a23e6197756c645475e4644bcaa62a630d590c30adaf25097a2b65685695915b0a71a23849d654344bd11f17b09d6554730d750c1913186c3833661aaeac91a11f5642745eaeac2b3a0c32f646854cb52864fcbd5940c32b45eaf213f2d56505aaa6286c78a9a7eb095763428e5dd5714758c51d3f1831e633c485431834fcab9472d40c727436cbbaae2ae568b547cb187797b51cc30bda8e58c51cc7a8636cab8c19654fc51cc315b0f34fca19472b2469a2b68634a997a55c14219e4298a4c836c67aae1c29f86d97b2eaa395329c36c2f6dc9221f22342dc7cb2254c85153634d10ca88d0f2ab847ca915a2a88faea0af51d7b0c8a3ec6986a68a1861ab60e12a41532d4a399e2dc54c36d5b38451cad986d6833c47cc356ca1aca568214b915b2ae51cad0349b6548489a20548d13854713f28e7982b25c9be2b4cf23418336d5b0a951c1ee155470b91a2ac91a618bb856d3f2aec78234f30f92261f223567385471432ae2f2a399e113234c308f85fa7e50c8d08751c47c9f947174b72d56d01742ce7c91a4286d89131444811e47cb721495344254a115a1e615a70855d1f11f51cc30689e630ca391a0ea6d952a68ab84fce118f51c6796a08d38451ccf0b936cdf157095172a3860cbda8e55c8d30d3d05dca99225b8ab0a696d244db09151c5d427ec18a1aee5b85d49eadaa385b54723e50cab1532f26796a16a2b6336a185b5794fcdb05a9794fd5309e96a19b5b5790d12f2b1a8e45818356c931b60db5b56715b56436cc1aae2b2bba3e2ce5d41bd5b17b33c2d51f0adace77a8e54cc32f569))
(br 175
(br 90
(k 9 16 0x28651cd714314718ead9c208f9431a72cea998e16e6b9c22b62b635c204df2742754730c2f2a199e30e5e456ca989798e15335d791612f2619c23446797ad686f82554331c35a5d84a956678c08a196711f6a4bca86584b3b02d6b8a27e2ee8f8618bb59d9915b60c254a98c319e2fcbd14705ea8eb395327e2a6979967689f80ed46cc71772ac439c20ed2eccf50d8d17715b31c37ea18a197662ca399e19e658678a535c11e8d9a309356c9d9862362ce9f88f9470ad56ce159cc31793ac51c1a35d55b384d71a21ae59c768372b39a351cc337c32c56ca1830c810ed3e5670a1acecc8f26790e1861ad3b4664d69671ae2ce678f29d91b0468cb3b53f2fc33c528b7063ccf1262954337d21021cc18b73b4cb1c297ada31e2b633ce10d716733c2d212216e30c716b49508d90eb392f384bd1670cf50c3853f6342f26047931a0d719e3cb3261c46cbf15748432c5fa7e4bd6d5943166f86b8508bdace5d4df30c2da558df16e0f656c15326cb761cd717b2c630e342baab66385958b2c65b459c5d4bd51cc33842c650cc5865a7eb498916309f4fc59d2f059c5ba5e658c31be33d8b0c70ab33d435b41667094319917a678cb0c359d753b53d)
(k 9 15 0x27613a2a42da4e8b69529d9866b80f2a69612a425e9e93a2c24e95747c499751424f45856d274bd0ad99d2742a56d16d1e4c51633ac2daad89325cc336c67835ca913a13a15a2ae4e98a1525e85e92e13a2f4c694d264db19ebc80c51e42e5910c55a56d07f6349e8d213a6349e8c554c314172b68a908108f2e44d4a94ec6d08d8da2e45491a0f25684ec6d13b5b4ab93a618f937c1b4c685a4912f4186c69571ee58c8d92f06d8b73e53f5b447c36c61a363dc14a6d8b71529f854cdb11a42a9a13a16e3e5a51675344fcbb9636443e49fada10ab4aea68842842ac61e45d4bb9632da60c306b68f2638a68791812c6ba96d11a548169644a90c506b5ab2a569067b32ab8f258d6d4ec1571be9dada2a6ba93a1a21a255c56d752744b82e5592da6384696d15b5d45d5692a42b459cb90b6a9a2b66056914d62cab95233c790cf58d1f0ad07f1be5c83e4a986956d2d25d4792f22ea1e56736c469522a62dab498a0b393a3c96911a214cb17508d5b4d14fced))
(k 8 13 0x15919b15a0bd6b58356c35a2f58954c2b45e86288d0911865e83cc5e91a2dcd116aadaca0b1a3e1b646d676244cd7b5346244cc3128f98356c65d3f5d4ed13f17a2b65a861aae9e866c624db4ec0796fccda763dd8f18f5dc0ed17a998b75dcb3a9a16e0f963d3b58c4ec31e5686db063cc63d3b3e53f0c50a96242b49f1f20d72d4689e62f42d49d99e08f9526d861cdb0db59d3b30c3e4568c50b9b1e3c87ca7e6d9ad1d44282d4df21c46a765485497a10a689da1f223ec48bcb0630e9d96ead83c826cdb1b437c7686d19e0f723633c6d3448d0d11da428236344c319e4698a0b91b4bd5656d)))))))
(br 144
(br 155
(br 106
(br 158
(k 8 14 0x479a610a2a64e97e1a6274ab15e11a2742755518313514ac097b19130628e4d58127427452aea3c84e8af9750d32be55cbf2843bc57cba9423e8b79571752cac18b2869abec585955f58c1e45d8cd19127434c5dad2bd91ed1856d233360a12f46fcd354c54d5716f1de13a3349f12e2b657b06c39862aa0d3554c3051cc32648d0ab8baac661942ca8b795b13ab79532ea28416ea9aca5a426d5b05eab6c5b1216f31aaaa6a13a0ad9425796f13a618bb066aca5a4b08c795556cbf5ec0c72aacfaea13a5d5ab57d171832be197356126c3aa61a62de5d4af942c19361425542ea4daa657cab0b897508f585910b92be2856919f19a19a67cca98d30d555ec26c578d398128451d5556c26c5ed530f731aaf8af8a995f36cd362cdf)
(k 9 17 0x564509496e4266acb9a64432e50d693222a60b71f5592858d16307b07b54cad82bc7b51c51d830a9986698de98955d692b4644508285170bb3440fa68857c971a6508c2b489d2f431c69811a5bb5ea4869ab2034c5daae2bd2311763c55c30cd30ab8d33b2d2b0e1a6c6ab22dc8d67437c4684698633ab486385f9a60c560433a63445b16b49bea98ab9750b7635912925685c811a69b0e4c9170af344bd08d16e37c6986f9721be5899ab28c88bd8a4ac657cad95a2b25082d26355923565614584c6836c13246b3ab095361c1b637aa98ceab6635875941a62746fb0eac82bcc389d584b295b45c2b231a4e95b2a655ca1157191584ac8f21872f46f55735a17155cac87bade34a5846f56561d9d1872b255c5093a19d5658d234c34d414737c6195e26434cbf0af22e11e619761760de579222dc214a10c39bf6445bcb18619935ed850c9ac65bcbdb2a0f634c2ad930d3565750992b2998c313255c55d6f6fc27c998ab64c147585332459d0ceade5d48b17b2dc306998ce86f644a12741864c8639221f25784896e07b9225f8d30ef2bc2ec689861a25b91a22e26434cbf14317e34c8b0d330c2ec57dbf116688b72740d6468b7046b165ecc3133274a16342fc638284c6ac631a5797513a8b8284c68c2274c313318d2664e822cbf1a625c22caf61c990c308b2fc584971562dc2dcaf344bd0c30c33bc142778b722c30d6304f86f26c7795e08f1426f9a60af4cc6f848c670c2564c32342fc5091719130c9d33555))
(br 109
(br 104
(k 7 11 0x2fe19ab7866af62f42658d1a6de98a554c497a31234ccd59418a668b19832fe0bd67d7b5556116125ec28624bd066ac2aa8a1b1ab482ac4bac21a357c5ed572c6132ac91e2be2ae69b163622dc2f4d32c21761864e8cd2a5550588a51524b83d8ac9612c49793a0c4ac6478df34d435f414a368618a516216214a4bb1a12e2dcbd1f417a458458a555450c699891552a57d27575)
(k 9 17 0xa9050ab21429e9721f40ce558a10b79565b8d333434c5849d16319aaa858d551f4ba98a17b2745085084eafa5c8ad05ed552fc152be8be93a22c4bc49aaa4785956f2dc1a69e84baaa5097a04baca5e9551352c24e98a2b260c5d4b2ae65ec564ba8628cd2aeb2b1632edf8d355c55db33125ed692c60caacace8ce98ab093d05eac216e1f4628628a31a65685589b1a666aca11e2e250a7a2f6baaa62f60ab1a65b91ea483e83e97a0fa6686292eaa94ec384e89797a17a0d8a7a2aeca9625549d23c2b25849d3142b457c28c9d5f45c828c5d91e25cc51e427a5d55f2ae08b55c4e8afaea27ab191e4bc15c379a716e0b7564a98b7aaa2f86693e2b254d2f61c5d49e8ba98a1f466b2a5082c53d0a72b425c5497a2a608f316beaae29c23cbd1750ba8e29e9422b26285e9950bd5ed55274bf03065daae564aa8b49a351c564a495528eb1876da31b162c6c4e598b58c1325d8e9b46362a3af6af91e13a23c1ac54caf942554594932f45686555309d5542b5652be6297e6998614e20c2dc6f0cd80cd59559315732f618ac5ade18b19c3c89d57c2dc53a5e558c384d4c4b16b797b0ab57c5f4790af8f2b191e19a57c5f5632b616f274c3828cbd5d4be8cd56456cafa7a17a11e618b7a5e19ab1831cbd0551f575554a10c38b095558c2b2c38c393258c5517f22c2842a864491abe548a18c213644aea5e826c8f0b09752f55f0c52be5ed2f2745a4a39652b6524ad1650a918b2b5750a12742eaafa7a5892e0458ad93a9e8ad2c431c4589b09d5545b8459525e8275552b66297e8b85085f8b91a615b0aa51cb93125d42e55f284284c59529e8142638fa2fc154b95f452431634c795945084289b15234ca1ad256833ed6aea1bf54d653140ad26c628a922c5f4aa8a9956314284a961c3120eab09522e4136c18c5aa6594ab050956538a49692b4d3334df))
(br 111
(k 8 16 0x17eba98d16516f2ca5a4c69164685f95b3169e8b299a1422f60aab291a1360aa5085487b9990f4c68564a118723c552357d1f44c9615ec4496967411e468aa2bec581162a932508bd9520fa51c50aea9e8ad8be97555cad03c86d23c55cad01ecd323c8d0af8da234a12e4142aa84c935155584791a50dab28b295a5d4c5055452af656cc58a383894a50a7a13662c62c46b1218b2aa5dc8d1872ee4d8aaa8ebd86655b0ad2f67babe15a20462c8d34d7d2d42aa5f459444ab251c55cbeb122484588115b2bc56cd3584594ad334c301a6a3af6162ad858b2a0932c58b4f4332af97728e152154b95f4594ad0b0a86554698ad2ca5a826cc311a186a38a195f28e4f8a185f555204ab334f9)
(k 9 15 0x2ed7d0a117d1573322fac3857aca4689208f18a40ac210213a57d572fc569860565651232fa51d891872cab098646861942588c38bb16556c2c246aaa5b8be8ab17d04696e5f45f5590a9b0eb28a4b12248548c50b729c478bf584c33ac19a11e5b8b2850c9956462c16ac4a86b48d58a195b1d6c39635857d3cc2345ecaf858549046a92479576bc5658b5f42fc1de46a925658d30c594bd0a38a395f7057d316c2813a17d2ee4e91a635b109d1b163429d772641542c646b1a274234cd584c31630bbb2e264b095217616f6c58b0cd1775f55b3bc3346385b96a1773bc4b976a19e62f55502ec558fa1de2865893a13a294a90ab2dcf30aa97d0a525c7d01c57d2949d30c2fcbd5d4d10478b09652d4bbb4615ec38b09652aa2f662ca70be96a4c8264bf15311e5b8aa95ec39f20ef11ec38cd0a99432c6479552b631ec584c849b16204aa8aa95b234bf2d417d1762ad430ab554ef05d55b554bf0bb1532ac8f344f3035af62f65d98b04795715715ec19772e65d82ecbea92c196e69c1ec5d8aa8d6bb85546b32a2ea07168c4dad247a8ebd8ab8baab2c58c394756d9f17709b56416561d9d16319d61dcf2eaa98a9aae2a655419abb8d6bd8bb85dd7534e5658b15333e69c48ca9b7e30ebbb3a2ee54cbdaaa2a656454d692ee62ab65f82ed572ee2e6ac9470345775ec668bdb06aa85d5590c560461d5508d2aa2e57756c08d264baab215e5657718355d8b3bc0cfb0651d7b05aa7ac58c58b55545546698ad88d895556c0b24d8c50be8ba9a960d7b23c28ebd95613d2844d425cb75ec628ac93d62cbb1691595d55b68d5f30cd3))))
(br 145
(br 158
(br 106
(k 9 14 0x16515b644af8ad94215b2bc31aaa827d9716e4d4c4ab6cf857b2a31265c1a6c3a6ac584c975316af84c88db2e1a62fc5baf631a322e5abeb1ad60b79225b85548d322bd859d7528454c4e84899a2bc54c9d2dc0cd2849b5a5890a9936bd935604af8bd8142ba93a35c35cbb57ca4857c9d0aaaf657a8ecf85588d13618154cafb122f654c5555f3124e8aa92e3125ecaf62d1709d0c09a62bc58c5d5530bf15ead81443eb3eaf93a5085096b04c8b20f6348c68e2bdaaa12e15f1c4d35a416f6342ce5faf6aa8550d32e4274a12341a657c39ac4981274a10972e43d0a99423bc346a3953604b0965025ca1176baabe0bf05993a4baf62d65084584e942b79755542e434c5d55f2856905857b2de6642ecb596f635552ca5a48d1840f6699892be3225a48d3345ac2cad181ec8d5857b09d28e4d8b7a6a0bdb324e8bb57c57c2bedc93aba858d55316322595870555a42644e8a160461c3163793a0aa5c8a15d4d31e4c3)
(br 109
(k 7 11 0x2b62b654d8b08f136b197a17a508c58b195f284b91aeaf98b18b5fc2cac5b0e1871892755f2aabd858b166255f2aa2856f0bdb3a624594284b10b16242f49762c6246badaada2e06bcbfac6a98cbb16c396f28e538322224aa8a954c5094e14e5c85bca70a12e5476541535bcad9632842da32e4e8971a6ad8caac65f8b796315534c58c970be93a16111e5e92e334264548b934d8b04798962ca157cc3)
(k 9 18 0x1722d666859c44854ac26682be51d89334b130c54ca38548678b70d48b09d16116159ca917b30e408a130c08f25451caf8afb16187234afaceb09861743625c4b18b1ac24698102a91abe8c89424c823d5329cb918b33e58cc38b198b15318d58c58d5f06f26c578afb3ec38c3b024c8b49812c60cf5d431aaab623464c85fac22ea56cb09555ad670a10a115eadb0e11e26423cb384cafa09d5ed556c459d6b01ed6b284aaaea12e5b423cb3b0eb0abe6197a292584b595f1752c2156af8c396717461caf9322ea1bd6316756d6518732a30ed88164359476c4c98b1ac24c8ca96930ec491a32a58459c372b3ad6ba8358bab16c3aa62a62fd6b33c5785f8deba85ed5523461c17e40a92c4819ebeb464cace0772642f6d896b2ea1bcbf0992bd5b19530e0bf59dcf1876bd6117b1632f6479612ea1bc654af51c132b1862da35ec1564789b142c38bd9875845ecb58b6ab6baabe6186c4ba8d9b12b386256756c65446a8e798d19872c66042cad18af8adb0e37837aa626d7503791e26c57c23c4daf62b6c0837ac64c8a3857c8930c548afacabab623462ce58d6b30e2d261d5f584bd2d4d304d86995f5f45097a13e2dc61c604c4ab60a956d7516151c6956d0a159c5d55f066a8e176af96d5a4b102dd5b15b2a64db2e4d42ecc5abe2be54d6d2f5170284af8da698a315f2ec2fcaf8af97a58c2f5872741bc284bd13e549862ce5a46545d0d316e0b759cb68548c496ea384daa609b67d5f45c2c6312a996e5b44d8a9655750625810e7ab6b6a2e2eaca861ac657d6118f32e2fe59c2a469ab654cb1b0257c991532c6132548adabe18669827c528c30c36255b2dd872d4d7)))
(br 154
(k 9 14 0x5ec19111aceac2c384eade32661c635595fc33ac8b0231617ab0aca0d561d7303226a8c3275ad06d8cb1ae4e8d3674c6af232235c63cd35b41773548d07cb366186aaeec885cafa2faca93a11a1776f5912fa36261cd32f445cb936c644c50d32f411ebe85e9a63223223c98a618629961a65ac314c333c30c27499afa6bada1ae5f435d6d5fc2ec19130d6d2fa6d84e9aab98de85dcc534c5fcd70c30d31aebb867c5e8ad34d6567435cceada0bf34c6785e9aebeab6ab8618409a60f654c264ab9866d819e5ecd36748d0488856756d1730bea66ab8bf861abe2daab95336c2ec5799e0cf30c5ac23cb5932ab9a65e8ab84c84cabe55cd30a99572f41865e9955bcdb2a4584c98bd9776c45ecb7a2e2de33eccaf20af5bc2bcaca661761a6bbaae2b2508664c336231e5fc5656f0285995acb9b3e9997b19f05faee61aae4eb3a0612bc2444c8cf96f2b29991a2d62bc30c7d2845ccc79832f65fca997719357c62c57cbf98b284579770df8b766469b3eb593ac68196358bf12e4e8d30b7b160da0be4e96b67c8b0658832744b8d364c55c64c2759f31a9986f599316b59770cfb9abc92237a1336349d284bd35555)
(br 153
(k 8 15 0x2ed6d5542fca9051d611675b4cd08d1a2085234af09d0a933457996aa8408b7ac211a02c91a4e9323165bd613440478a33457d59d490509553354730cef012ed9aea5e8548274ba8c527ccb14917f33eaa8cd9490bd5557526d970be8cd52589061a925dc30c5884f9962ed572b617a17ad797f09b30d535b4d70c50b098a4e8c584d8bb2f431ec5846ab24e85799a31618b1225797a1ad5e41bcd6b325645bcac8bf96f6ccbdb3a4e860cb593a39e214ac91acf98aaa810a57860d8b136c798b19f30c664b995ece9592742b25099aaa866a927782bc59cb79970d6ade64cef2742bccd05cc9d6b42459d5ed5565431e5fc5fd752de0853bc2ed7b17b3dc65417ecb95916f584bd98a0bf2643325f86295e3c891159284ef0bf8f25ec509364eb3aaa8ad6141732bc664c32b262c16b244bf16611a19963c22d6b2fc564c19664e81ec9d19a1162448d09d284af3bc5fcc78ef26d55634d5)
(br 164
(k 9 14 0x146028c9d30d7d35c0b1b12bab726942da2aecfaf211e25c5f986be9b61622fead84f952cb8adb12302afafa09d2c4618b19670b730d1b04e95f2a6528798ba4dada1672fc5f88127455c5f59f23459ca38bf2b456ca395e0ad102be88d2daaf9866985796d06193aaf8d332c122658b6abe2dc5942b4b3ada26433e4cafa1955f42c6c3856aae59d6d234d333cb501f4274afb62aa8bf81de61af6b39530d357c8d634234bb8bbb122c22ceca8db2ee4e862467ace2ee6255f61c6546248d33e312bf8bfabe33d575f40b13124e8e25843125b9611de2e8c39571661872c663567624aa91a2aa42ada68834d630ba8ef30c790d12341942cc6c5670af1544891a2741b13448b91a2be0bb234d121422e469221a63bc2fc779a21a2af8af9224eaaac6864cba826455235652b4d507342cd6337a468b196ac482e8ad1655842c6c48e69af2cec391ab68468c3acad28b188d1612d46245aadaca8244d2aca0c3594b08d52358d0b116a0d211e5dc8d3441af61cb396b19b655bd5846245a8c491a2e82d4a916256afa117354355b1554cd)
(k 9 14 0xcb85ecafaf2ad8bf8cf32e69561067d7b34abc865d172741025a845cd70b55e4a91790c9abedc93a655616b45e4284d30c8ac24e9956743726b59f22e5681ded1b021ae334264ce97530c68ab25e427427434e4e9a64c8cd18167467419d34c549862d4ad0d162432ace99a5d56959c152cb82f4a927cbf8b72d4d70b56246685b9a211a67845d8157c33c33da30cf65457861abe6986049d181334ef5857d19b0ba93a6a86a9961aa668cf032cb55d466c9b35c36c67cb797a5ed5905eaea33e6d84d9aa0d33146bcab9aa15e69aee4e85ed7517b26c5bd772f434c5ecb55f40d55ed77335b130c33ab48be846db15dd6f19334a15e36277aeebd8156b7b3a5f4156cead20832dc4b8d891e33c17a6997d2bd7b67cd11b106baea15e6a8d326c5d5592ee1695dc5fcbb8cbaf64e85e8bdb621aa5fc77c5a49b2f57567dad0cfaaebeaf20af214be869830cd31b6077b62ce8779a26aaf61de306362ce9aa36d6f2740995ed7d1ae33cb5026cdb19e3ccbbb3a1de4286d8b50db345610ef1a66186197b354cd65555)))))
(br 105
(br 161
(br 104
(k 7 10 0xbb16a11a6686696eaa85b85499ab482342dc99554b4b1a13a2c632acd8bd2a6aa85485597ab49b612611e5a81d4a913a6d8bb9870f363caf9562be25cbd1672be5dcc796eb684789d16e16a0f64e8951744c90e4b96e2ac4c8478732a405d66d612da5c8478c7b125a91a0ea0d25489936c2641ec9d2f57d)
(k 9 18 0x15528ecd91e30268d6967c1361362b58b36c5b8be85aca3ad22d25bb3e2ae51d5523c2a6ba97d3365cd8f0f315677af206246a97a2b48f36ca98931562dc77b0e055aaa19abeb3e33e7b83345c8bd23cb1b0e0bd1895f4a119f2ad7933c5ac5e55f27a1632341ec7c8db27433c5797716319ebc833d613e44697abe8578b30c78af19ebd97a0cd8a133cd59532f5791630bd2d6bd98aaa815f5e4ad2845848d0a14f42349eb4a0f91540ce1843599e0c26d97a1b65486d8f327456afa17a0cfb365e99e2ac578bb96e0cf2cc5ecbd0a12bcd55558726418f66d551694f43422dc2dc8d47cb58b595e0815558f5b42ce2c6c786559b47c578f60ab98b5a4ad36208766d6108131e2bd892343463f88d08d35a5e4af5dd7d050851c892f56900ae5e942c48509772b42ec2cc55c7b584990abb0e172b48c3ac246afa04684688166d615f5950b58d1b36a38204f75d467c992c2cd8389612d6468b389931e55d895f43365848d61c56c312baad63626258b57ca9a7a2ee15a6555315b0ad05d24cbb0498916256b156af98705dc815846fcab9772b455d895f430eaf9890be95ab48b597d5848d5b433e235ad0ca9020c78f6b5b3e2f26554766c31e61d8b18f5b55307b16628577554cf036a734a15a4bd0afb1e33cb58679262c25bada0c398f3cc2ae5ad6151c8f09916113255850975043952b08992dd5f04a8c3840b2a46ac20ab5856d14267afa08d5f423cbd04797aba846881047b365089117433c47932aa9f25a857cb91752a65dcaf86345099aaa95606a95e1692b4264469661aa57ad6358508b322c102c585a88d2cc316669422245c89a97d2b42d4284cd5dc3345c95e5599e03596a3545099e2b626a6a95a19e5592619e2d626c930b92845484c88d11659826ccd1722d4ab3e4174bd85f56d2b42b462c51d691329e8a995f5b42b57d2e45a4c536cdf))
(br 163
(br 170
(k 8 14 0x19d644b8ad66aa7a6b46699d0bd5c46157d6c43357917d326335590d104e9a2618d88c32d4174cd06199a1864e891355950618d517a2dcc9b5a1aa66859c3549d17a1a25b8cd6c59d0bd16a3357d5dc1b60c5204c32a64e867c33d775ac688284cf0892bc2846791e619532f415330c9d3543360cf986cd97d204b51520bd986cf97a9eaea06284eaf66186199a2d430cf319e2e619a599aaca85eccd9863e41be599aa2d6678c797ad985c4c7ab65f4cd8cab062b6bc96b67c0c323430d951aace8bd17b2b6678598bd98616626cbd5f57755c1770c55ac3ccd132ace91a2d41745ac8d2c20d72e6b0b2a1426a846823491585e533465c35abaaf211e5dd6b2f569)
(k 9 16 0x274b0b5a0d68f2b08ad17a19567557326b98bc95b5ec1a2dc8a11610c357cb53223222845e4b52f41420b56b59f5e45dc5a9a2b4859c47c5ecd6b3e6cd792ee5ad691ad57cad5d42f6cf8bd86a9be2f45a8cfad6ba8baac61612ea334334c337c2846685c8911426f9aa11219d244312e0975284d51632a4284ba8d50d52ccb95ac0c368d9f0585a330d632f419f2d65eb1208f2cec491a5d4b55a53d037c8d16b2756114e11a5acbc9bd08d1f236c9d1bd184990df5d40ba2ce4c99e19e19e4cb123124e9771b10b1ace5a58919b1673ccabac24684388d1675a4f92d41572d48d2ee15b1425a99e3366d95a2c22b4254624a115e1025699e1895a433d7b2ac58c538b52dc5ac3124696a7982045496a2d2bc8df16129cf933433e58ca91692ac4e85ecac9636b42742c2cf91ac484e8b391abb9e668856cbbaae312b18b185848f0b399e45b3e5dc58caf5ac5e4b083093217956c3123364ca7a5e4bb847ac2b599e5a84e899344bd0bd93255c15459c5a51f2a429c9d234ba811ad2ac21de181584ab91e47c9d16713aba97209e21c2841ed1f25c35c1c51f1bc11c59c55d6127a4e89eaf64785099e11a5797a0ceab6b48de89d5e4a495a2b21a252450b121a208fad25492a12a4089b13a2c646ac22b4cd1672d62f62d6c0b1204c86a47b622c618959cbd91e13a508e208f1364c8ab84eb02c4a9204797a38ad212a5e4d599b2bec091e35c8f88d96b67c234c0b2658c23ccdaaeb085e8b3a7aba859d692b4b530d7d))
(k 8 12 0x57c4795530c6a811e4098b57c378afaf662c5f98631660cdf0a70d537d8f36c68c618c75ad3d0be85fb0e6198f09916b16b2fc37986ab866860cb5afa618beab608f15a6691e5556d2657d2d45844799a31a56986af8aa859c48b1aaf9aaa4a361aa1863546fa922daaf98f54c8f85ec29c5cd951be2ee57d8154c37c1865e8469aa14267b0e54d5b1531e60af97a16536d7d0be97279b0e4c8568d537c13613aadaaa5b42646a8bd5cc5ccad02a91a3620aa4c97a2757d30d5747d35)))
(br 170
(br 95
(k 9 15 0x6b8b595b45c6d808d5ac529866f8cc96b0a563cad846d6b54cd508b936354db5ec1aa0d56559754cb71de0bd98661c4b99f44c30c61c5ec9d2ae8bb1658d5f0295755b4be854cdb0c34bc4693a09157c57c488564b3abe2a6bd91ac682458d2dcd509d0ba97b71442ada5a82dcd50d216b1be6a91a2045499aa48b685b4db55c2e662d570db5acbd022db12f44e86790a13a2f613a2ca6d8cf61cbd08d0db2f5572655b17b17a61d531770675992349e84e88b2f55b0458bd987274c354c13a8b98b55cd54d42e64f9530810992741e4b596d23454c54c4583889b274d70a95acbd97a16b37cb5161161274cd16d2b2126a985849d18d2da548cd5acd130c16d5ac668df30cab048a6a26a0de3bc3bd6b0b5afe54d3519518d5657b6fc1bc9795931e32a62ace4e84882d6654ef1bc664c6a6a2f654c97ab24e94217a332275995644d56f2d2ce85eaf62d62b2bd8ac892c68778c35ad3532a26aa98a996b63c498b5ab24585acf712f2bc37a3797b2b224c9d2846cccb9615aca9877b1e5659d2f61164bcbd98f635672340c32842449f3bccd354050a6a13c4d5573545493a18d2bc55cb393a28424cd109d5f4b691a2d42842ae3793a1de11a4e9025b4cd3cd33)
(br 90
(k 8 17 0x529330a550c1f41f4a55f466810e45a864e850d61055c1c5b158d435f4584a193a5b48d15f0a9b0ebe8bad098f5d4bb96918f585430812fa998afa8e2be6545256d1732a6b19650a1b3e5b49f2dc2a4174b705ea862ea2dd6d1c4a507b0adaee62c61cbbb3e13622d8f27c27ca908114a18f50d755b461c4d88b1965b9e60f6116be82fa5dd8750cb195f2f450d3d1632dc9915f08b063c7b2faad8b68abb962c20aa1c57d67c8b177116a3b360995dcbb50c1775b54319aa4832acda862c2c395f4f4cf04fa6657c27cafa7a23e2b6afa8e28e6284e93d09d27aa396e30e1534cd755b4c335c204468ab08d28e11aa1826c4681e4a557c710a958426c64cb3ac24c9869e8bd85dd7b51c1f41f44080c2528fa389611325483e89926c4cca38d89470d8b0ebd8e22ae4cc12ca3abe4c91a618558a3b36a1afa0cd956a18ba986b684286694758419ea1aea186335333e4df)
(k 9 16 0x50c978a194713e4bc9d36c1435b4a315e678214a105d13a25e8b85087d21450c2848522c244a394e6d86d8c32862864585b94e4cd6107505d2341d440ac2214524458a4a36488a137ccd08d14308b51c51c61cbaa868b96514730e16f50c9a9475ad53143316979b65e82f68d86695e061b7e1e6bbaf657c30cef2742f466ad217a17a4eaeaa38af84eaea61d2f14718a57c2756d316a981cc4b88d2e6c38bbaf646c51c3ad871955bc30e33dbd62c8b15e16d2fa54aea10e05d664468890ef5ec3d9e64e84bca99b65dc57875af65ea862da11a16f1fc2748d5b423c97a867984497a999a216b63413ab984e98730d531872a616e3625fd5f63466a920bdb4a488314995e48b86c577345ad08b18635a68aea1a22f42f4915bc9d04c8578df2d23c86f9224683445acef3146c468af6362b793ace850830c9d15ebd99aa38c395f15f62cca8c6a3616967c67d6f19f17aba82457b655474f433433e654916343354718a09d5d4ef4bc51c1223e89761c5ccbb824c63a7a0a16658d18d244244cd61de917916f67427468ae6142244ccb1a1223322458d61c33e6558d4f461c19e5091666ba60653323345ac9161c61d7705ad9961d8d18d5d5bd0910df18d2bc8d0c5b1a9e86647d2f245c6893a1171be578913357b031c9b2443344e94210e6897aa18668578cd50c5ec5097a18e15ebd93a02bd9f5ac654a5057b0e63d591691b1674aca8ebd91a045b1a4c862ccb2441964893a18e508458a12f535059c7b0a131c284bd274c54ccd5)))
(k 9 16 0x17ab696b19d2eaac85696d24c0d72dc332236c7b1618728454b023025bb1218f6245d4c4b16b6a2e1bf56c46d8f036d176243128b86d9bec7b1618b2366db36ab85b8db5ecb786d86daae3bc5bad618915b5b4bda2eb38b5ac69e823427466afa31a2b45b4be856af26d8cd1aa8da9213a1b6b6a3e34a234be8b1aca1495f55745c5f430ccd0db1a25b49d4bc0bd5e4c3a6a17f4d58d2da5d5530d50ba8db274c309b11e21c498ba9b66f8584cc96d2d2588429aa2c24e867cd55d41424e9b61aa274ba9ae8ba7a16b5b40b3b3e8d8b58b5b0e3dd575f45f5850ad2c25ad6d30c67861d6b126294264d08a52f662d7d14a5ac7baae22eba98633d3d1490a496130d6d1675d55302ac2ac812d62c4cf0cf23452833c4098f2b4b58b598f58435a67aea7cada16b31c5d4c395b33c4d8ad92619a0f26795615658afa1562c416267ad69ea861ee23607159f59cc1b56618285673027bafa61430cb398115abaa8e061ade61c186c0a9258c72d7545c0c3274cb27a27ab195b30a05a5612f5ad1615f432cada7abaa8e0baa7ab6aa630e1362ec4f8a55b417a4f89e9362ed7515b1765b84d8bb1ab1ed7d07f1892ec5d4b693d1eccf50cd72d55f)))))
(br 102
(br 180
(br 105
(br 163
(br 104
(k 8 11 0x2c2674b18b58af554b710eaa9165489514e6184283a9520ea29d5536c2444a97a1ab2f65b84a8a936c254bd0b5952152bd98617a57a9a0871d43cc8f1b43f91a1b64886f8af17a584ceada0d21223a8bd0cf9776c48d53448cbd9b1152234952ac29a7c853854865469254b736c23c5797a10e254ab0478d22f42f48930d7508b0624b72a42a44a94e6d81ac3d83590e548549166185dc751860fe30c692ac0fe15e0d6558924a97a0ad92a5b82497a5a823c6185a96e548a70df2ac3e47f2357d)
(k 9 15 0x26cbd2a610e15a6d8a1156166284cf66c11e6d9533365484d85b9527c85e86d952ad858ca697d2a6678568d999f33d711891713542a4f92a61ae5e91e3bc3029e9754fd6b0cf0a936c2aabdae219e3366d8cb0cb3e42a47caf6bc8bd836c5bb467c8aaaa62625d4aa9735c49fad65382bcb5b1215212ad6ac21741fc579562c25e8468cd85eaf656c2b6b091ad684684896b1425e846ae2c48d697117a16b2f57b5dc5d4b68bd54ccf0bd0b592ad2ac22a45dcad5f42a5950b09522f56d16d1525e45dd6b19527ea9aea1952d6b096d234c916719e58c08f2a5892d6be84d8cb2b65ad612f22f2aa84a8b717aba9f25a807b5b49b2e45984d85692217b5b4ac9725583c95e1432ac63cbaaf66781ec9b19ead8a91670890b328457a7a2b42f644aaa2d62d6d19771772b668d7b33c354ab5c42842ad7116727a5f429cb881ec6d08a4d97d6b4b91312e25683a8b68751124389b2a4db0af16a1772cc9107b2ea2ea4381d432ebc9b64dada1635b48d2fa5c8a93e4df142b391e2dd1f2a660cb184384795a284df2e634637d6f1a357c15e23d1316f16d23ca98d696f3bc6b51f1751166f9361560f6458ad5cc2546a8de4d88707b22c6f84d88b2b45385a85e91247b46cd860c16a479e61bea993611a1be47c9b12a23cab0aa9616c46b5950b6b2adb8254ab5cc6d5710df0952ad675d41562da568a11b423c5696a19e3bd7322dab0578a71ac1ac8909568c16d5d46b0b69560b51e47b68c8f0554b6b3e478798469beb7868ccea7aaf85085091a11e6c41ed792f4ef26c1dedfae6bd89e9130478894f43e579089535a30f3554555531755ccbdad616a08b08d224ef23e18a6f9521165b4ad04a95a57821d9f15e30215a5d5953bc5f55f1a337c8f9420ce1deab99f19f57c0aa90e249522841bcad37c9b56cc3))
(br 155
(k 9 18 0x5387c8a1afa57c57cc32a6b08284c33542ac5b8c32b41d49f8a99561f22a4b717711a54cc909195f2a6648be8c915b2dcf30af15323cab0870f65e96a1aac197b55461d772be54c594ceab20895559516556c2f42eeaab5aba8ad98b2b25857d30c29c5686d986186be8ac9566f85b830db1091112c4aaa11e2864aafa2a663c23caf9b612abeaea6889216a16a705890ad22c55c56cb50f322d7d0b915a2ac1ed7d37c376ab8c4aa62b4be8beab661836d89061b0648cd516e63d3d6042fc1bea991616a7986ed5748c64879823cd157c5e8d51865dc0df36d8b2eea98aba4618629cc95d436ca195f5f41566f97d06f95f30d7532a345590db0df186af86fab22be5ba7ada855863db336c16f60cbb95f1571c15bc2ed5f62da30db5cc62d5319f2ee2eed195f1872dd7b048c8f2243248d12a1235ec6d8b72a5b130c5ec2a4db1532f61b65ec5b9526186d8c33e5950c318b48c36d8f0b718632ac7aa64582ecc317a1732ecb70bd08f24661af60870f362c6195923c5647f15e558314a7055a8662c9513f2a4db0bdb16314549435f4d10a908b2b436cab0569b66195937d4d)
(k 9 18 0x1652de116c38c495930e186ab8c7ad618748d6305e8b72d41672544786a88f0d197b67d752842849b48cc357c14217a5a82dc950bf2ea584a91421aa4d98691ab69e85597947c48c59c4682552317a4486fcb798748c1ad5f2a415f68cb7a4650986a686a8c58a6b06196a9814e7ca7a5e4989732c62b56b0d116a2d6b98ad56cb705384aab616ab596e648214b91422a45684a96e1f22daa99650b6aa658cc59732caca898ad60a96543257912a5ad6129c2e40d63a96129c0a91aab68ea5693137c2dc548bd0951b329d4d048835aa653ada14eb29a26d86d854ca91635ccb70b091a1675d4b09925a85b8b52b6c385a8b6aa62cab184594d66c36cd10b556d7914d0b54f56b3cd3f05c8a914d284354ad36c594ab17d156678d396e1562dc62c62c9b36d530f733258c2dd9f0d1aca2a6a6ade17133cef1610de21c798b74fd6b08f16b2c2152be82bcb7ad6c491a11a2442a6e082eb325c56b04788711650afa6784496e055c7b5f49516b2fa468870b7ad65f4af95612a2a4b73e42dc0492847b2a607b5d4174a111e2456b33c5597a16e2ca798b295613f33e594abaeabb92a0cf92a5ad7557c5784a95a0cf254ab07f1e64d8f615f13633d7509b2b55301adad5844295b234c92d42b621c4688b33c7c8116488a91bc5d4234ba99e22d6b0b92f6ac956057cf926d9f1656241aa378b88ea5683a9520d50d254dbd2f6122b29566d9be15218b3cc0fe1bcf35f4ac96b2ac2acbd01ac910afaca4a9566d854d1f2be59c578458be97657c1ec2fa58da72545955f36c594af9561e6bb8bead6cf8b29672c6b98b29890f32343121e6bd92abe8af99f58c316799532ee5ad73534b734543)))
(br 155
(br 166
(k 9 18 0x152558f90ed13f0ab22cd13cc61c54ceb153116c58af30c35631ec395608b6b4a127e6d8c3953061d532e6458d19555d47bbd62e615ec198f1771775d5a32a6dd85f8488b791e768df08f344a92ac508919732a63f86891a1a34cce098f0ed54c9b0b99a27047c8df0913b41da509b662b56095754254d11171b163cba8d7aa64585b95e3dd8b62448c798b708b30c382798c32ec22c798af16e1832e67997619268ca9986dd8c59533acef0758db4fc51c6d848d9f3b41c563c5b8d897e76b1617e54cc797545c68b561866c4f757c0b113e6f9362dc75822cb73cc3ccbb8b70f32ee8b97628e28e57d6f36c09f61cb79e62be5dd7516f13e2ea6fb1630e35a51d6f22c62caf2ad430c70ed2fc45cdb05fb1e998225470ab2fcdf0c911a1921ab17abb9da5589f04d9aa26627cef48c5fc77a8e0bf3bc629861da30cb705e9de1de2ee469860c351cdf17717a3e4548b73b42acd16f4af1e319f36c67d232a615636d8f1d3316d98a991734e3a614e2bd9d2aac7b2a32a32ac7b061be2a64f9831af1de5f42845f9da61817a5fb1e37c324af2ac306778af2dd7761c5dc624bb8618aaaee54baa35e69cc78af2ee2eec885799167cbd0db1865dcd10a96542fe5559f2eed6aea0ef27c468448ef17e4d8bf8ef0579aac78ab4cc324918ab61c538ca827cc930cdb14737c30cd13dd7b)
(br 170
(k 9 14 0xcbac22c2a1876861ac237cbfaf61922343c891142778a18a118b3bcd50c9624c6b26665b1199564d9b0ed687b8af6545e98630e32e508558f2152b18508c4952ba86182ed7748ca395e7686184798e18e578bd85eb125f8479b68b82a4ab2b2142224548f730c6b5470a136cdf051c5ecc32a5610c33bc5e8c78bbb4a0ed63c6f8c3314234778911521865e97ece82fc7791a13648826c8d2bc5c4a1355e90910ed0696b412276875624a90b522442975344491770c917a3b5752c215e17abaa8e30e5d458c988b7a8e30c8b0c32bcb70d52c25e98727cab31ced0ab3ac13e558bd36c1862ea559da1f2a39be4d864867dad58436c76aea2eaa385d59d1ad584c32a43b4354af1a25baf628e2eeb785dced27c5dcaf09f08b2ea558509aa1566d9bea18688559da3e45b8559b6628468d517a30c3541aa578c33b4a10bd2ea18650992778fa30e18715ed9b121b35fc30d6f2f665c6cd8951c5ec898bdb66c18c48ef2f62a46251363c30e54cc78a398f2bc7b952ca8186adb5a34450cbd5645ec3bcc48f363c354ba877b3a6255362d33)
(br 158
(k 8 11 0x1aaaf86a9570ed191191284c69aa0f258db157dc10c7aae17d2d4704ed285890cb8b8b1268d472be2eabd8458619ee11a6259930e9d865d470c32eaafac6d7867d232ae22e64d5f1751ee51c356afb66186c0af61da2e2664c31896055b0ccab632ec3ab2356664664bf97d3b47b8bd94e2be5eccc98661d3b67430cab8768c32dc1526f8db1b53b42bcb7624355590eb0429363b5991ee559be08d2ac45c769366a8559b61b158cb706d9be3b45ab121aa58cc357d8b)
(br 178
(k 7 13 0x1e61171be4d8b736c648234c39862be6496a16e61aea0c55d48b8ba9866d82fc7b82c59956c8d3bc5f45e83dcb13bc45cdb6242ac23c5f54318ac49a208d2c46d8ab37c490c917a37c29c648a18df2acdb1de143624588ab18a234d117411e57c6f87c9996249b0618ab1226d98a2dc1566fa861867795a05f96ea9826d7b0c915e7785796e6194315937cd5)
(br 186
(k 9 18 0xaf8ab947034952beb12163624bd0c528662d7718d18b35ee6aa609b1af23d610ab05e9dab0a8628e98b5a1426a8c58988a1ac662d8918905e9b95ed475dc5c468c5e999316bb8d15642be68c565832e66d8acaee06faeea19d62863158b6fc0c96bd7b0ef312312769420ed624c39bf62c5dc37ec5ae26254307694250cceabe0a11525c4ed1a262aa61d66aced8ed9770ceaeea9af61472b2ceb2e624565310b519f03dbb6bb85097a769870a99da13e2acdb37d4316318a68b5ada82865ec9f0a16245583d9572a4ed0a93243bc54aa6054b12a99863126a8a38c4aa634a50d5918f15ebb97a0a92acd1032a7795e2ee2acdf51cad85dd7b54c32e77ab21e65dd436b533044ae228451c3f877af628e65cd5959674b1abe1aa3245e8c35ecd293615f3246896e3725ec35ea3ac20db4fd5f0c356ca90c33143466d9171172ac36d4750dad0af9972e6cf9471476541b62ad4318aac81ed4317119f57c91b3aad8cbb16df8558bd8559be1d633abd986a395f055b16315595dc4fc354df04f98b6bca193f0a10c5942559be4d8649430bbb5a768bd97a5489f98f2dc2acc50c90b8b3abd9de1ab5dd5f54c7d030cdb1be6241575f4c322e2c8d2b2acc83e9430fe24630cef16a5e850c51dbf67cb18bdaee2ee6743246da8618637d63262d698b0559b65e86f86f96a324324db654a90ca8fa35a35517058cdb45dcd36218655d8706b4db65cc497b29c26c548654db284675470a15f4df0a39861866f96ab884787d04598f28e7997d2d423c83344b1)
(k 7 12 0xd195731ecc9ab07798f2bc5659956c3bcbd98f61c234c79ee07996236662d8f55c2fe458c79ee5ecb1a8e0df2c461d812c662d5b62419236ca108b2f42845ab12234332228bd2c437cf908b3445d19719755cc4855c8b37c5ec30d573bc37d5f0559bea184a8db0f91626fab65686bdab2b62c66c46c4c528618f6c55b1474cdad11327657cbf9776ac51d631eed68bb94767cc1b465ed61))))))
(br 145
(br 157
(k 9 18 0x1bd56d8917b2ce02a5b130d676243bccc97b5fc714bdb1e38a2cec4b0e1da30e3c8a11c53b46d57f664d50f7584714c39996255f4f4d68c49312c21b11ae9e96356da50c4ab630eaf97f15f1de1de6248b0d8abe0f27686198956d9905ec7909b284c314e7b826cd8abe625874f59d1896540c49862d53d15a1aab18d1ac2afb1a0114a16643dc6d8ad9671b6d88b52a42845a92a18f36ab39a2c4851c30d5f2ae7b99930e2be9e8778b5abe1c76258756d9d0a92b6568d9868d7f6246258f2f61ee2ce468793bc30c344b59eeafac2be87b8b085e9aa618b50a12f62dc54ad617e3bcd11892f61892dc6242feb091a2146a9de4585b8488a73bc1aa449360ef5ecc49527bb6208d136d68f90d8af6cc84cc76b3a2d6b098a31e548f219e186bf84db1e1b159cc7b12b1aaa15a1a35fdab1ab63c59c2f4624a95f46b45495a7b86a846afacc82359d1aa17d55c5f55b62456b0e0bfb5a6a82b4d50d515a779861b6538b50c330e2aa51cab0dfb32538a93b4790bf95f61c63d9558d6d)
(br 163
(k 9 16 0xc78778d522d9b06a9166ec66d8f5b42a42a5892da344cb1610b6892c48ef56c3541ec5383da663441ecc33bc26c26cd50f679861ab6bd867c284c319776cdb0cb2da67c678d50ca93611e284c336c5bcbf9decd81b73bca92da6199f2e21aa5eab613335c29a769336ecad8549712b62f4ef01eca915a1625e88d3bc42af60da0bd8f27cada2f4d52bdbd0cbb2a1dec085ccef76c6b45ccc8aaa4f5b308f8b321c5bc33986b68362aab122b663d6d0cb346bfb3e1895846542246c4a96242846898a0d1654bb9de0d52f57b5542a4778b74f4624b095b13d5ed7d1725e8890b13e4312585ad2a4152559a2306ea8585ad5f45fd8f15ab695e1561b63e4c519f57c1da30c953bc1f28b8579da4cd6d133155302a68534db1aeb68aab622b4a91e5ab06799f31ec499715b29abd8b0b4a08fb22a68c4ac2ca863d7b4f432a6b867ace2cecf86b8c347d6d16d57d6306d8b730c6ec2dabf8b095532a186b6b5a1aac7b364d8648d502244d8f62f5b12da61861977136ca83553d0c35b5a35ec02b4c36ccef66c6d9162d45ec6d9a27b84f88f16e1770dbab626d95324ef0891426a8b68b6afe18609b0f62f57b2bc659de04c49b2bc659dec7a6616333ed896d04a9aaca91615e30cca84d8c32c66d94e0c9654b50b703d95e15e659ae0cb65cbf8ab96356cbd9360ab0fe23ca908f33e3362fe67d7b1fc9b16e6da2e0a96b4b8865cab196186bd8b3b12bb8b085797f2cebbb6619e57d630aaaf62f66195f0f318654830ca959c56cb398acf81a55548f9670db6b479112548d697a2156d3b575)
(k 9 14 0x2f630e2cab59de21456865c58d8f0bf5dced30ec483dcc3b3a2cac48ad6342deb685dc569570d73dcb7ada5f8ba856cb3aea619de2f60f72fd671ad1b12346ab12b395e2feab84f87b86a9165fb2e15e3556f1ab1e63dc11a248852bc5b4c58c49366ab1e15b1bf5ec3dc57b16b38355bd5bc1e4458bd03d99210a4685e9aa5785e8d53dd8f3bd550c59de6246257316f3162deb997f5ec18635d7f0d1afe7795317317362d8f1751a35fcc7aae15e15ed68d6b0eb7adaa6a662da29abd8a6b121525d42bcbaa9a7683bcbd152c38b5044b122e2548548ef16e346bda9a618c4ac22da2dc2c4ef56430c53467d8f3b56306aaf6b586a8d73160e0b3e5d4bf18b0cb136cf9ae1565d4db45c3c9562f6678cb17626c2ccb3ada1c50d56d46759f66433d87312c59da1762ccb5ac61da1753b5892d40c3af64da9a5d45ecef2c236c2f4cc82857b2242ac5087057b0f762c9b1e4d530d5f1592da5ec16a2bc2d5992d62ea6642a4af3b58b302c4821446989152768429161da6a867b0e3125ab3e1365841424f8b097e2bca916e13e26c26caf9426a98633e1aa5d4769871162bd6719d1f430c26ca9554ef56d3d)))
(br 95
(br 157
(k 8 17 0x30c1642282eafa508be9892a41aa7692a2b427a5090a1be488b68b297b5f456cbe9676245544d8c4952d88ad61c2da768a719e11e61861abeb186a8b08ad2fa628584be91a27c6a9650ad30cef163067aaa378aaad60a9554b70b75941523445b8bd56d7d62431e55d6108d2c62e8489aa214354ad5b48b1770ad2b6be885177030cf95b4ccaae0c35b5590ad09f3bc5b4c356d9d0ab95236a4cc64adab08d59de5b4bd82eb323e45ecd5aeece8852c20c934a37952aa8598ab08b27c164c315a0bd8b246877942aa9aa13627c27cef1c10afb3a35599234548768afad67c81363bc95354c34f411aaa9590c957c30cc55947902e9de08b12a2346f0a1564c317a27a284b583bd6b5542e56d077845936aa84d88d2662b56d63cd50b284f883554ef2be5b4c90a71aa116618469a25b9ee0468873b479ada27c1331ad6d3245b8ad02b56d1162dcef3553f)
(k 9 15 0x6a8f2c5a2e22eb584f85095ec48c5abe312b68768bd2a4564c345c7784596eada7a47c0ed22eceaaa2b408d3b45e8915542d4a9625530bd1da30c59c30eadb125ec3442f464952b6aea2f61925d56d0e29ad192ba9523c827d6d06a8c95b4ab3dc16b30c5843cd6b2342345848b0f2768b08a3324a90b591a0ef54cc91560ea2c2468c930c11a578791ad5d4ed06b479234d51b4152769a216b2a41da584a911a26c8b0c32d67b85495e5eaaa1221865497d0c88af2a4ed08d0a99da5586b47911a6198a19516f564c4aaa17ab09735ec3165ecf32d62c2a99de0da18613e0f2c89da15e799521172f4911590a93b4d10bd1522b4c95b54d4cc0a927c6a85cc4d93e648ad5b462829cc93bc5d45d4a916a18f2d464864952b687789513e314548a991a76833ab68b686f5348d344f30439de0f33bc8d152b580f23581ac429da5a93eaf832c27cad8c91ac56abe0ed2343b49f17a2a65ccc917313e26cd50d52b56d45c3bc3bc3559760c3155305f5ac29d63153153306758b19960d765d5b2d6b98b2a621aa56cad2dd3f))
(br 100
(br 159
(k 8 15 0x13636c2a4ed2a62761366d94ece8a986b835d474ccca8ed14ed6ac22b436c27cbb1366a9da5e4d693309b14ea396b1b62dc66d5f0c596b35c26d9b1761472be6b47d266152cd9d614e6d93e0b215b6541ed9b0a70fa1e5ad2a40ca54ae25882dc7b2d636c2dc4f97615b664d693616e15aa19675c4d518b0d75b45389b0b9a865b8539de57d535d42b42bcef0f350c57c13e12a2ecb72ea2f56b1b6a1857ca90ca99f1ec5ea86bc8fa0cd9aea196d0b136d170b316e28c5484a93e7685e4db1362ec7794ea685d4b509513e2ea5aa863bc5d55f0ef29d65)
(br 161
(k 9 20 0xd085d87b0a92dc578af93630e55a9a2b426c559aa07b2a45856d6553b2f662ccf88d19754c27ca9b0e33acd845d990af5c4d50c3ab2d68d6aee0b5b563827b8abb0ece8c38254f75dc2344aace33e5ddad58445d9904f9b61ecad5f46b42bcc3ae26640db2a44a9ee2bcccafaca85ad612aa35e2f45857d61c1b6568851aaccb1a30e6b40db2a43b4ca9b1255871943d8a987b1536bdab0ef02a6758fa4f88909f1de46b0e5e817aa9ad67ba9a18709b2a4ed1474cc7b9995b5c304694d194054ac23291a2c57d0cf55c35a46ada2a647c234cf0bb3bc2a42d4bdb5a57bc223e33c77862d4d14d6b42ce67c7b5f47916d1aa35a26c8d17b0ab59c7b2bdab16735a2d4cf8bb8b147d630ab23e2da5ab32798cf99b14715e3327787795abe8cdac61521e166caf2c66656d0ad0ad57c2c45688d5f4cf8579de13e3bd5561d5b0cd879b5a3d84d9ae0b596a1775ec2f6a3b5a5c4ed1ec114d6962678bd828ecdaf64cc5dd6b1ec589de1ee45c5a83dd9b5dc3dc26cb58eb2d47b57c33c146284cf3b43ac678d72d47b8254b73bd530a1044abe4d88bb322be4a9aa0d751cbb8ca88b84d9dabb9472a65ac54cb58d6a8e758db6bc0f631c55aee1daa395715361c2d4b59ae6781ec5daee55cc39531872ee2a4b89995acef1470bbb362eed69da0eb9bf5dd7b5ac6b44d8b59aa35d1767c336bb8356da97919b6942acbd67c1ec6d952d6953177664b888b85e9daac86385e96a3b56d57c9f5d4254cc8bd16a1ee2e26b4b504f9d62ad5f5d565)
(k 9 15 0x2aacb8aaaf60af13e2f677ac215a1e613e6197715a548bd5b42f4b6815e5ead6142799de1e615e1e6778f627ca95542ee31eb693e18677831ebaaf65543bcba8a95b4790c314e2ac15a7799727d870c58833bc559eea9a661612a42b4b092a16a133584a95b42ad55095152a6877860ccdada4d87987987b3bc6a83db363561ad735ec2dcb695617b2da3d89b16135c778aa9aa30d5b2bc2c21a35849b1aab686aaf61ad32ab6a9a1ad5b55f58c30c5ed7d0bbaf6aa841ada08730cdb1567b856c5c4c31715acef15315b6b42f55f1555c49b061ae22542cc5c4af17330c5cca73bc1361dabb9de5e8adabebd8448af90a2542d43fb5a2ee35a34abb8fa2ee449532f4b71e11332f56d05dc7b1331ec9b2d65984a96e7784f8af03393677876abe6182cc10eb99867784387b2bcf307781e49f2ac3f8f62dceb05693e1fcdb0b735ca95d5470aaac604ccd527c3faaabd8adaca054a8ebe86c426c7955428430d7d59d9918f177142aa9ee594ef06197731ebe8c38619715955b57c04f9862d4790d511442b322b42b47b86bac254808d1159d1aa21599152c38538ad58c584bd5b53b)))
(br 170
(k 9 18 0x13b02c95ea385c5472764cc9b05cd99312cb85cd975c463a861331fc4eca38ce0ce0de638ed50c33e8f9163dcbd03b59719c47ca695e05f1648b18e6287c8a18a18d523e4593b6642847584594319cbd08b08b50c5bb0e19935451c9d9332f4f724411e458b58358c32c246826d4708b1bc7537c5b86f8bd06908f2f48b1871d408f6246945cdb0418f627c62d33286bb9530724ccc186397aba847b0e4ec2f651c670c32bc4f8fa24429a314af1d44583ccb095e469da54861d43187234624b991f2a619f47cb7a8618a1cc2f59151c8b1430ed06d0caa6952ba81d4a92bcd10769426641da61b821594ec999471da468f903b48d4ec1226aa8eb684d8cf9472e64682e836b822e6cc942a1836c76a864ec999470b59f24298a0fa14738a109730bd9360fa31439534ed0d20c78f64d8cb2c23a837d61234a91e41471a2c48a3952798688a958431251cdf11a7c83c837c892c2469861871ae548a393b344b706f0b69362eea18a951c51c5496e09b2eea38eb0bf8af124448de14732cb396ec49612f42864f94701bd4727c489f2189284cf0368f2344ab07f0eb26cbd0d12dc5d05488922c2a58704893d286b0ac606f2c228411e2e8b211a549160de1548904691257866d4358d8905085097135acda86067b36a19121be35a448cf9ad284735771975b547061ada62d335d42ee3e45dc3364d9f2a38a395235a9993d5d4793b4b5)
(k 8 14 0x624568be8b68ad1e42ecf770c5b42dc6b4b3afac3ab62b6b282e8b58eb2f42f4be87cad64f8b882eccf5f4b10df2ac21c336cf96d27c2a43c9560bb23cbd3b42c4768eb2dd7518f1c53120875857d6ac2d65ed7d3dc0c359cb398f6c56139a6443da5e9cd5e59f0e2ace2f470c56cc1bb6286d5b5ab68d68d6a8616235a61af2b1aeaa386b47c8ed17d30ccc856b0e3c96306b8ba2341362357d30c5e8b73dc2b5654ec2c61963e456cb75b575027c54ac25d56d3b456d654fc2e22c22148d33c16ec385b5753168b8eb2f417aba96130c5ac4fc850b088527d9b17530c155893b53d)))))))
(br 186
(br 155
(br 153
(k 8 13 0x5099153433e62dad2a6aa8aa891912a482926b4ed1493545eaaa1865dd6103b4c71bebb8bf316a9af608116227cf317b0df51c919862f464af62fc624ab17b30c285950ceac2bb86f98962c5ecb0b4a768262be898b5a624c5aaa2fa5dc675471475556115556d972a434415e3d88f2042fc51cbb9530f655854cac956689e61024f81eca9159284584a98c5aaa564ab1ad1422aa5493e768a68d12c2564b13140df2ac5eaee0aa9366f8bb1568b84fcbb0bb23c5bcc7050976564c78ab27cf350c17e4d85e90e07b09f07b285590a9325532922a63257b30c26c27cd509530c438ac83b54d2b2d183daa607b565ad2841765fb1e1361365f8bb324f306498f26cbda8e08b1361366493e096588bd17b1ad56cc78f608f1945e87b0a6942ca9861422f4a317b09f2a64d85e98622cbf48cef)
(k 9 18 0x2f617ec5aa61722843c9767693e2a657c204df0ca95231418a26c9f1621591e48114d32a549be17a2a4664c53b4a106549f2a4c936c27c6883bc2849f3125d84f8c72a4136778c518b2a4bf3b4f30db0c4976768654ed2fc67cd348c30654c8f13a34654c205712842049f09f30662c60cc59da13e19760cdf36c1ecc9171312655232a65485fc54daf27c23cbf5ec2ec4e8a957c5f460c5a98a0db1dacd850b06c48cdaf607960cad97b2fc5ec5f99232e6252304faf6a989184eb065eca9abe4d82549f02493628c811162fa3b4ca9423063463ad5f32460d533bc56cb998b189195695832a6316bd82ed832f654d5f34cc30a91b616e648649aa2fe6285f93d2be6986b4b8b4a2aac486655557c5ecaf98914e30d7b0810de4db5e189554b7183312c5b6218e3cc1ecb71b6a185a85ab9a62816e5f97f25ebd82c2bdb5a6282fdad65c4bd430c8af618631d9935aafbb6768a38409b608f34cc30b73b4d109b09b2d4634ab94217b51cbe9a6136588d50c30810f61bc5893629c639b66f8564a1aee0b79daa1a5e17e1765b82dd3d30d5f0df0ac9becd8a193d57c2852f36da30a9b162f637caca6219f0db37cbfaf62f66283545eb56c48c18d8b56af86ad77312cbaaa0589be4d8b715b31c6d8478af2ed4345c1865a86a836cd320458b4a0a9b9e698699361532dcb562c34c6187598b2dc62cb12a430c2ae618b5204768408b096a5b8ec962628c5992030c7b1025486a9a69e9420d325e5b8d51b62842bc8b992a1b2ab183b55f05a9921d676aa60a93242a45a85d93e76818f50cbb14356cb51da5b9e617e1aac5850cb52be5d8769be8b87588b9462a462853853aae698655591a60df1da50aaed286f8ac8ed2848babe32a45cc936d3f))
(br 145
(br 153
(k 9 13 0xd616d2bcf31462aa54cab16610e1bc3d9860bf18b54ca99026b45554932d6d02acbf2a5891531e62ed7b1fc524186aa9610bf54d7b1492aac484088511235a3c84494d2a4555495b49b015e4796a408bf09b0c32aa534ab1e46b4a10bf2a4c51ad0a92daa48f906595226ca98b68b6936bf9622da27c2a41122ea924d99217f2a623d6d1365e8534a9962629ae1815243c8bd15b06bafea48a4aaa2e40f25f85fc7917e5557b3122da658b697f35d5326cd506483cace5bd9118b325535b431630e4d854996a9ac22daad8c38a9a8eac86455b0c8aa663d8b2fe5cc754192c597ab6a9a102102a984f8c32842b2248618a318f66c3b553312408c97543245e82bd8f27c32d5317f14654cc32a55516d17f2deaa85fd5556c2f451ace2feb0851ab215216126c5557b196bf8aab56a385b4b39922b650854aaa2b62fc186b693662c538f215265aa6d684d88313e2fc07b11e54cb11e4c30791122aa549da162166449aa11232a5fca99362fe56cb595327c2b654c9b2a4c9524ef)
(k 9 14 0xaa8cf95556c2dcbd8d31deb3864823d9f34cb552467cb53b4a917a5a9a637256d6d1deb397f15b069ab626cc316a22e3b5555ec56c56cb55bc312aa8cfab6524bdad616716ab68b6b1a5ed534f435c1528b89b0b39ae5ab3e09b30c69af62f632c26c5a84796d5ec2da4798a619da0b72d42d4d30d72a59551c62434d7b1551ae1b60ed27cc315b2f65f861b2a16a6b95209f30c27cdb17f3546b85a91e0b527c23cc31aa5f9361952fcd30ad06929c45c768fe67a9205494e6d86299e35c33cd30a99aa654628678ad8a1654d311f1a654ca930c14919eca9a65a82e4509b61520a95b5532f6314c30b532c314bd99e76a8eab854ccf1aa32a1b4bd8b530c1b45ec26d5f1fc2fc1b4c32a430cb53b45b4bd9970f957d6b0bda9a152625172d6988312b69577546a57b33e0f215734c34c4daf6618c909b1da09b30d3d2d5b106d836cb133d3117b33e2f5672b618632433d575b45b4b545c16e14e6999e1da29c7f13d2dacf8b09732da2a557054ada1a623cc30c333c152b0854ada5b96acaa8e0f22045b84a8a73242a46c47f1771776bd7b2bc32a2fcd31da5a83f8b50b75ec362b39a616b34d5733c734d28c6ada32abdafe0699862a44db62186ca85489b17e8b8578a93b43b44d8a90d88a9654d32d59f52563))
(br 170
(br 153
(k 9 18 0x2042154926c26cb509f2ec578a994629cc90be98326cb59f216611e35a1bc9b1125a9da0ed2d4c306c54926cd507f04493e6482484bc8107b224c926cbd0619361431ded6861324a1023c7930cc5023c9f28e54cdf18e18b27cf903d8439be27ced0ed5f4c309f0a330c810a70619ad1ec9794227c0ee5fc7b26c5195332411e325ab0cb5fc5186b8c954c28ca12f4a904598627c4d8284ed192186548bd1aa2ce979de22e1923cc8b93e3541dec38c513661830cf32d6b38b9a5ed586489793e13e798a48bd35422c40986bf8659170979022a44d88b30c2a49f1925186189b09d10a1523c84e8a1564ef0810812f430c6a8f232417a204c31913b464952b681e4c331459cc798b625532fc1493b45a8f217a3245eca10a4afe5ec79159312192b6830d6d0de2daac8f2a993616613a6886489d26c508bd50c0fa688769422da116689021da7c98a33e62c618810d58c48721a81aada31a3b837d8b54ced07b1be1bea99f21533b4c90509d65e8a32a4ab)
(k 9 16 0x3bc9f0bd9664d84d98609b2f4a70bd8ee17126c4fafe54a8e1995f4224d552417a4d8a916d189306b898f0c8adabda8e17a988b697d0c4afa4da925a84d89f027cd73240c766c9f3b44f4f30810c590266435c7927ccf2d43324f8c91da5c4a108ba7a28c1ae5a99e5e8599aaa18c586188144c2d6619172a4988898a9524bf05ac57cb5a7a61a2650c5e49ea8e053ad6a394333cd3069ad61a66d9170c31b62fa648d5524bb8b58b598616b17e61a7a3125ecb6a2e5dd5b2be2da16f1aaa49876ccac97754c192af84f831dab32e2ecab45c5bc5658754c0c754ced1462ad7715334c1be7c8bb9923365dced2d5430a71561862aca904d9a65e8564ab0d32f4a10d306a9a615e1564d97acf854cab2feac8698c31bebbaf603d952cf99218629c29cd30d32a5570c31ad1a6d985585491f204439a626cc30c33243e4d68ed2dc23c6186995e5e837ddb17a16e6b93ecf87687c8449da6f8b70c909b30cd35dc6b4618449913b56d2d54746c33235e66d4917a54c9b05e8c91da4d8524ed17a5396a0c32d450d2f0b50b7192a19531bc1025a8bd84f47b2d4ed1b623e61b3616a5fd730bd192af8648db20ca9097a7a31425e648db1aa3326b45e99ea19422922a6618cf1532dc6c54d0cb1d62d52f0afa5e9e97e15f15f2d65b82d4a133cbba861aa8f95334d63))
(br 175
(k 9 17 0x16d16307b26cdb18633cdf2d63459f34c1a6c7aae1925657b17b2ac6b455ced1575e419ebc98f22e35a3e4ed0bc9ad2a46b4892f56d2f633e2da6face5c4b551ca9826cc30bb45c16213676b320c33b4a92d437c16e5f8b33b43b4a107696a51cc358c5585eca11be2d4b5947061a8e1aa6f95358cd34f43b41626f87693e2ec5b96a2ee1da2d49b31c1da4a8bb1360de2dc8d8cf0f631ab583d9765a826d656c4324eb58c1815c49f22e2a418ea9826c6fb365a8db0b53ac2544f4b52ec67b9a33207b2d4b927a33da505a9d636d7d55c6a4bc88b8ed2aeac8678ed4f4a10ed16d18d37cb52ac0cdac6678f621c2044785a90e33cdf0a92dc37cab0b55ac16a558870952dc152b19b6689a6a182c66db221172fd9f11709d34c7f07697e508635170bf13e7699217e22e0db34d6b64436c76b4a22e64876942ab854c3249f3b4eb061cc9584768d68648698eeb28ed0ed2e42dc658ed4f59f0b758c2a65e84f875aa6648a98a997a588548df3e42b62ecc96b416e7585497e2cc658bb3b56d2d53f)
(k 9 16 0xed22e28e9f8a3a664bc3b5531612c60db25eb08b097f32ab6a7e16d4fd5707b2f615a35c4386a2664fc979465b54915b2ae19562d6d0db4bd4d14d54ca90eb06b9832f6a494d56c28c60ceb183162ad875ad61d65d8518584b53ac768f63543acb5aca9f89fa5e2daa996e28e2363ad531e6b199e3d89f0c74bc5bc678b7156a985189f5b466c6a8a393e4bca9a920f63cc9789f2a4ed11b15636d172d613e354558d71473ad33054cb59ae5aacaa185ec53a8e0c351c53aa625e21c51c9f14d29259d6b17b0538f6a498699829d4946c0f6cf9572663ad3f3bc068b1ea184597b1a21426186797b0d6b4ad8830d7b654b551d630c317b51c50c5ed471471b65396b33d570ca9433223255729a1de5bd4954c51c050c5498b6549514e7c96a5b8b58a13542ca54c9514e6485b8648a990e539b69f85582d4b7192a38bd94736c2d416aad89b51cc30c782d4f35dc18f1a35dc9507b284b533c6d8678df2deb5a861d909896a5eda527ad886d8c319e5dd9517b5ad4758c332618f90df50c2d659cc352450c870b58619b69e97a32430cf306488114261c6fa866785e8c497733c5acc316163c66cdf8c32d66c57b51d575f4d3)))))
(br 198
(br 159
(k 8 11 0x32cf31b609111a594d115329c594b52dc354a985d9e616e29cdb5ac21454cad1aa58c15a53aca2caa48ca8b29530db4bd6d5844bc54cb586da2ea189794e1d65b8d3534c90d51526d9653442dc2dc26cd545cbf0f90b5a2e6a8d323413ab68a93b4161594f917a2c27696a29a50835c26cdb45c29a7581ac9f2da5f84f9767685488515a5a9653255f0851aa1a6354a186fb3ab285959d1aaac834d6511a1da2dcb5192b08648799de3163bcb7045cc91a6b9864ade285430ed22e6055f53537)
(br 153
(k 9 14 0x17d03bc8b2f618645caf5356f2ae54c5bca1ab22ae584c785ad431ee1de3dc3bcaf16b50d4d3245256d5cc59c584584c19da548ad054a92ab8324d507696ac48c49494ec60d610235bb274186779ee6443dcd754d6d0b09ae2c2778d55643dc578bd8b0ade4d85bcb996b2bc6b952057a6e5856f2fe1eea9845ae61165856b3bd4d48c14e2d4c30b096a4f8a117a1521de5ec4fa9a214c90b08d89de918234a90bd123624a130c2f4ab0235232a4f303d9526b4152b08bdb0e2485e8d119523ccab0e112b695211a48b127682f448d492340ef48c1bcbf2f41bd492445641bc59312509aa4e85f8c31560de5e82ac2f4bf1a2b085599f2dac49da0de122a49aa32e07f5b477afe2d6cf8769612a4c7a4617a2d42c25a9232a4584c9155ab0c317a122558a927cef30c558b99673b467cbd0769522456d091ae6a6b1212f35a32ea9952245610ef2141492fc5e9220ef2444da462ac509aa4581372347b1be324c3063d231927797f2f42d617e26c55a464882d6bf97a508559926a9ee0bd5acac84384699232e5ec235ad32a54ac20778920892a4f31f24685ec508923441375ec8d06d2aca92da7685497ac485cc648a12d6778b58f3156a1863c7b0918c33bc8d13ebda9a123324284f321429229246992184d52bd55)
(br 141
(k 9 13 0x1a26d84f4c355c1a6a9816e2f2b79a63bd531b6a48bb9171a61925aa86b9837d650b50b15f430eb2992a481672fc8d52450cb55b42ca648be96a5b53b06184a8ab344d314218e0b330c45d8152454ced3254d57c3bc5ec30cb79a63bd4d17b057af6b383258157c2dc648b50c90bf3544891ab18698c494d1aa4697d55d4917d0ef2bea48779632beb68354d299116ab6aae9d85096316316abd83bd7b4ec1622854d5bc58ca6ad6122122c882fcb58a72446191a11a588699422d5534f5230cc94214d224509a611a34db102dcab0df3b48d2445a84182dcab244b596e1be558d12341bebd95f1de508c48852d42f46a923046922af8bd97732e61d5334c32a355490ef08934cafa9a648ae6ccdf4ec77b0e312778c96c4a6aee13b3bd670ab246bf84fa861b15dd1f0558db08d30c27cb74eca6abee183548d1de1225b4a19562843b4b522c2c2324a689d892468850459aa13b354a6986324a10f9013ab1a928b9aa1a245cbd05e96e2766a8f95ac912fd55)
(br 177
(br 155
(k 7 12 0xa48b28b291a2c5311422faa182a4ed32a1863b430c8d6c41a2798dd9da1766d89212373c6db2e186234c18bd32ecdaaa1b62a65b8db25ea18a19a6286bd8bd9526257d0bfb2a336bd8d68bd9521524d9860b75ed531ad625555842c41922dd950b7235552142fc4682fc61aca5b823cc334ca18c90b71172fc2dc5f84897a3249b15eaa857c69a7a509aa0b11b62dc34cc90b550d650b7524ad)
(k 9 15 0x13b1dab6842a924f456850cd508ba9216e1ec4da86a68a19492b413650d4d2a4c907693b5b5891895249e96a5342d4c3234186a693d2843543b4468d50a93254925e4f41be9e949534bf0768a72aea695f0ed0978851aa7691708922ea6965325435cc0923e498b326c4ed0492f4890592dc30c4923435cbd05ba86769521f2234769221523b41522dd3b25e152a191a245610cf21414d2cc63caf23450c5e8cfa92117534a92622922a4c326c534a73243b450cc91aa5085e88b84593a2d45396e05b9aa4893613613622cd52841a46790a1da30c2dc910509aa5e85ba921aa7c8618ed14e648c496129a6891a16e30c04696e61a76c484687697a11a61a9a17b534c92a4bf5540c33468f95f5349e8bb8d111617b63cbb863c7b66c6f8be9166781bcdf04eafa554d136c2dc648d518f08d5f42aac4abe67ad604d88f152468648cf1ecb508f08d2dcd13cd432a6698b39651892ca02ec9b245171866a91a15e5844289b14e14e56992192192548b38c934c2f6648d8b5eaf8c38c398645c6486891757c8d53411ac49651da5a82fe8b8c3354a686888d0cf11a48b12186764a69896542e6bb96718965c5edaf17b0916257f1ad57db10a691a1a245c4696e32422cc32a5550a12fe136c78469a629a29a368509aa618798c317a2c4b505eaa63e4588bd9aa67c5346a986b5a7a11a5ac2ce619892f6a68a994d1b68b8b28d997b535870910a98c35345548d5eced4c45840f3234618cf555890a70fe0fe30dcf11e34ed7823d551555858f0d533d7b0c317f17e68833eaaafeb58a49670d533d872dc2c2bf86557f30e59d890769aac78ad5b41aa30c65d895541866aa7a5b55f4ed23))
(k 9 14 0x2aa30c2357d030d3b292468618d1152b6a4609db222be4f8de1ae9186249daaa524ed13d1226a97e0a1ac2be86198908d5b49893717d525230bd08d30c30cd55545b433cef2860db63c76a6e2920c3584c494d2a46456d48c8b6f44f415229d551da9d82fcd5554bea7650cc917d15a65436cd11553b537030d5535452461912244d55b4324354b5aaa428b3b129186a8a13225f42fc4688517a0d748c5e8919373b5890489492fcd55549d1373225cc15a9bafa0b997a654b5b123b4624625230854ec2156b18646848c91143284d55548b6640d55645098627a6d8508a92344598606a91a6197a33cbf02a4bf30c284cf1b6aa84684689dabe6796a0b533c654db04f986284d548c55417e4f8a908d13b27cef30c5a8c796d18f3bca7324f704f89b1529d830cb11f22f4678b09da5a8be94d28422e4d8b506f1da2243543551706f33c769224685e8ed11a1f20de618f308d3b4bf1b654865cc48469aa9d94d28650aaa2be27c214554d52357d5b49f2aa0ce468f750c3cc9d8ad2a45953106d95a152b084f9aaa494d3243b49d85485d93b60c60d7b30c3bd8f09f17e19b3165d9de798312bea8609f324a936d3717d2f616a13e64ada08f5b415ab693e54827ca95341aea4abe2fa292b69610a48b35b4d50bd9493554d0b3a766b91a91b0e2aa29a6485ed4d0a6af6c396b48c33c19e14e2d48f15a919860a9554db12335444cc95242d6be837cdb2d6afa7a3162ca316cd9b61b6af8bdaee30ea98324b53cd430d51bb1de3765648f30c1e6acb160b52ec21cc598664853857cc930d7b09d14e3060d2b78c1abe2de57d8b034abebd98637cdb4dcd3)))))
(br 192
(br 155
(k 8 12 0x3257b3622f650c3253f2b42dca18d996a48cadb120b169434d910db04d8f2619aa2d43166a8cc898ae256992ab8de93f35ab0816aa1ac21867587c864a865c5b10d1ac2c49590d30db13e538c48ad0c55845859530c2be7c8699b66faae2b20f937c6282f5bd3bd614cd7d0bdac61aa3cc36cbe986ab8be9636c41b65ed5717156d9d09517a2c42c42d4bd2a5614f434c6f834cc90b99de08730cd3644be95f55c67d1709b0df32a7baf60f75f4648c79a31e66988ba7eb78508f30bb1d6649612de2ad4318937c758be8d50c33257b26c4fc6f9521862ac5098a07930c26c5089f15a64830ca10a12bc448ad354324799232c40832bd232fa324a397a54cef4cd4d)
(br 145
(k 8 13 0xafa9a6542c4186b3af6bea922b6346b682b6cea9abd8a68ed2445ed9519d32abea8e17a3bc69845d7b2dc5bc539b617b34cc3061952152186bda9a152b08ef3b41e435d912f616f26ca13553d05856d362a3863c655535853d076b12584ca9b1524624afa9a136bfa9a29aa396b29229ab696532a1865acca8cd9656c4644d54f57b58c322a68bd95230e3465ad4d34c1a330c624ed5b4ac8b6ac26545ecb68d3535470b51895f4b08d50d532433eb6b4a6546542a57d19f5b45f55f0c934d4d525571ab1890ef2c5492b21e62fe5bd530a4b12355670d555c60ca9ac22dead8b08a4b566745fcd59ae2feb3a8eb685ed5b2c22925846b9520f20892f430ca93b461c28d9f2fe6bada0b10d53dc7905cd7b51c2c56f0588d51e57f2bc1e461b0e1ee16b2cc7b13616d27c53b0e648c38af284ef53533)
(k 9 19 0x2c655c978a90ef4cd6111b1572b54911726616b4fc27e549495846a8ab95a43827d6b2924bc356b5a8e50c51c15a54ad69989faa6418a995728e2b452451d33354895b446c2545499558c2bd3304a91758c5e8b5a7e1564fc355af2de4bd3350c55c5acab8eb4fc6189789f8f6999de0da2c45e83223090e0a9a7eb586ba6641952077b5a36831c9f2f435ca1a9244adaa6847cb5a8e16aa183556b4fc55d5314930c0d193f645575ac2de5587c96e23e2aea99922ae54ccf29c2f6a3986a68618559be2ee1f26f86f87b12a23cc351c37c7f1890950c92a56127a5a82a5890df1ec1bcf917a3cc5dcb29922f617a5353d14d15aa498616b51c4f4a492a12aa199eabafa698c49571614fc2ac5685596a2dc9f9a606d50cc90d8aca5845ed491651435841f2b08a9162152c4a92abafa1b61666a8ab2a630c18e8d97d2fc648648bf19f51cc8aae31255c67cb1a925a8b18c38c4ac65a819e6fb9a16abc96b34c55a860d509b2fd9f1be1aa5842fc9f3b4698b085ad61324768b0b8a5aa7eb689f8b6876a7e0c32557d1e42c661c9b05e8bb1668b82ccbd3b4891173b4ab876a364f9da3546787b2cc3b5870d55ac3b43f96e4a88b9622b41b68b85b89f3b4a90a4a362f62924a8a958cc332463cd693f1172fd910a1ac661c18ea1a361769f9421ab324325532ac11f32437d7d322d886f957322c3836cad1222ac1e4649861be50af22ae6e4255615acd35355f)))
(br 159
(k 6 9 0x1da34c5a8b881bec8ae2cea6e6d957146166768a70913e59d085324324489aa5f8b516b062cad5ad5319d57c57cd534d6d0538ad0a715acf9a615a2345e97e2d41672dcb515729cc915f35565)
(br 171
(k 9 16 0xef3249b8619a62c41028996733ec4a9213e624aca864ec2fa629890c556caf85682b4b557c64a861911b6186648c3afa568e0b120b161c468c90d30892342b4c90be95ac3986cea6eb280b159cb5624234694469a61220f2245a5162919aa11333ec4afa15a2be2be6d8c486d95abe9a6a185243b46193e6a8a18a49125699208908b1da2fe2359d694c4a461860c32b55f644162ce9895f40f359d892d472c618354c357c569929dada34cbe8db0b51742d44e8893b4caa4645c91b9e26ced1673cc8d0cd96a36c79a8622e50b1267430c768468ba9883365aa863cc524db14932434cf921415b3b46d862ced1b6cd857ced73c6ccb1afac4861c769b630c2f662cc373c3b4f36743cc2ec539b61e6468c92153704484f966648bd08d046936274b68f213630c32426d232cc324b693e44822e4e84693e5f922a48c79426a868844881142e69b10378619a2ce85e891986c483e423c5f986ce9dae783bcc91b63e4850c310a2462149f0469862f4a135410236cc31921923b45d10a0bb32430cbf17a6a93619e0b56c45ad9d234234f92ca2d62d49f18606891a5488914220419eb396ac483b4bf354f34ed550ed2b21aab28768d297ec48a11650811da1022367696ac488515f1da22e489aaaa8284c301bcd530c678f3554d3062da51652f6aa8a1624ac87c959215370f90bf0b112a5a8d3152285895f53d)
(k 9 17 0xaa96d52456d3d149077ab62ac5f8ceaa69e9462aa156afa862ca15f5f5492da3125f53d085554b516d0354c34f437c27cdb50c1da44c284c335445d9d17f262c48e18b797ed9aa65ac30c1be5586197e2b85588f0469aa30cbf6fc2fcb705f8ae1aae193e9daaa29219f36d432aa1de2fc4f9894ed7d0d52a62a60c332ab3aaa5641aa2fd550855656f4f434ca48bf13d1aa61ab61b62b25549f06a8b7554ac9de2fd3b48c524be85e42fc4db5610adfa76276d985fb1613eac8895555f5ec0d350c48cd50b399f48c34d436241aa64a5e2f248d5315f4ed6d2b202d58948d492865f49bb2a13719f48c2bea195337a2be48ccfada5a816ab69122da919bd234057ccf1e6e096aa1afac48204b50a732454c3254334cad05f848861af69183e992a4943355650bd830cbf57c508d33553d0ca92f20450caf97b2e64bc3442d48109b325ad2341ad2d45389b2d49b9da4481365a9125e82ce5b96a1161956b4769127c87682dc7686f224b52f4a90124b50cf2a66997a3b4910b717a30c76869a4620c0ca96e2f4892a416e4491e5a90217d39a5e84c48130c66c989da508136bd8c72045a85f8768d72ce5a826cb526e5e8ca9a6488699120b52f436c9b9da508508508d3244cf1742ca48d170f36c45fcb39b918f26c1fccf82bc97912249e65a847c6996e23e678989da4886f8689e626247c9b9dabd87989d9863369b9d646b120f30babf9870bd1e632c23450afa5a811a7996a376ea8619d618e10279b3ee68fa83cc8d09b9a67cb2a11a276122a19f211637c816b4851ad3241025ccd691ad8bb21220912355f13b0b727644b120d31172fc9115e2462fc9b19207f2f4a167c1891fc5ba762762766193632a17e9d9221daa49435ec07d524c931cd555563)))))))
(br 180
(br 84
(br 166
(br 155
(k 9 15 0x306618f70c35d423c11e5598a2ea2ed55116176a19a20da48c60cb79a21865dcbb0c929c459a618a18e648bf0df0c73b4648c517f31e3b4688df384ab04a9a222cd30b9943344bb6ac31c6f870850a462fa554254a1324c304a9de5bcaf99251cc31be698754c91755f4d11750639be9e91317e76829c699873847685557507b2bcd12dd7b18316217b48cd3061a463b4c507798654cc905d4ab0c934c7bb7e0ab5d4699831eebe8578d32dc3cc588c322cd10648af1be0de60cc317a5586489334c2f654cc30c334c28cc926c2bc6996e70b161da12651c6445f9da6883d95717f51c5d5530ba9de61861abe648618769a20f62be61992bd89997a758b997b11730c6ada30d7b12674a1b0e17b2a6618c537c30e6bd530f75ec6bd8917b5bc3dc9fb0631e0d32159d5cc37c9f96f50cbab2a18954c30c6f9a62f6306d99891a6d5863cc1af6baa2614724669cb99831a32f6d995f30c6acc18de9952eabdb1228617e4fc45830cc52865546d1d4175654c309f186c385ea2e0c3384df2842c45e96ed68c18b99a661ca18698539ab1a650af67cb3e3aa16f34cd98eaabe34ebd98618657c9f03ab7a346698f70bdb5660d756242c44fcd59da18f35eeab2a2f66458713f2dd5308b05390a628c398634cf962cdb)
(br 145
(k 8 15 0xcf9622de1625e9b61b6afa2e2da1a6c5857d8b05eb167082f58b346698d18b15b5670d18b159d7b30c57c34c2be619c236d87162b1868cd315f3856b0b39862c65f9da1ab33611f36c9eb4661859d9b0cdace5cd8f58c58d5f1635ec1ae618c89a3584bf87bae65e4aa9676cc2f67b847cd31a235c6db4611b35c0ca5e8b196230cdb45c63c1866db462cec89830e119635c6d8b38db34c22c569eecdaf218a32436cbd9752ce618d13b56d061af20972c56326cbd45c4f84d89f23e619b61c21b6619961632ce66d170fa22ed197935c2ea619da34c47c2dc8511e2bcd167c2ce4a83aad997b31eb3b7a2ce34c6d90a0c359c66cd6af2bab2aa38312c796f30ec58c5b660c315e708d76541362c4c30af17e2f62c4f73442fe61aea3562bccb17f2ae61cd75b533)
(k 9 15 0xaf8b5a2e1622d65e8b69861865eced4cc61cb1858a366d82c51706f3cc18a5b47516d2f459c58d6d2c4db0399f254ced16d1da4fa7e0f91ae1de2b5534fcb70b396d11736c6582341e47d32c2cede97530ce10db315470ed09f11747cb79b637d430872ee0875d5473442fe63d752261be7ba660b69be3b5331a236cbf2be5591b1eebc8c7ae65540ab194c359c44c5dccd9a338438465aced983dd791a33aab097519f59cb1abe0ab59cba96b1ee77827cdb02bc7b34460cc32eeb38a75ec45c32c8995e226b184d8eb085344b116336c0da689ee1777546dcbdb7e336b38e68d132ad6aeab6836c951ee16ed985babe1b629c54ced0b70e16fcd15b41e651c21c5896d36c62d5f345674fc2ead98898ea1ee136708ad0eb0758f2658eab682c56d1ee1d57b1950e144ca11611eebea662ce54c54c63aea28e99827d7507b3dd6b04aace79846cb3a2e5acd716f0b167c2f6bb9ad2a6ba9d609f9535acba8fa6d8be85783db1a36d9f0db15ed6857a260751b41ed8d1b67b88d87f18d4fc5dc439de0f657ace043b36b387bb7e1ee5ecb107796e59d530e135e5b5775d4d150cc915705bc799161166d9775e43e4c395f2eeb58192439c20af06d3856724c1a44696e0ef59cf31b668a860f30bd1be344db1ec1a2798c92345acd696e0ad36c708538931366486b98b2c62b4b716b2f5530bd3e53f037a3661866c53af20da59c12a5595e1aed18578db1672551f06b2e6bd847d832c65ecd1abe2ce2ceb99de618b082f53d1b62de57d1368c619752f65dd6b04498621cb38ad11a21426c36cc3126629be0b71924a859c1ec7530c7983a85588759cbd9921921d4db1b40875dcc921412a36913234d151cd3)))
(br 158
(br 118
(k 7 10 0x2d46253716726e1665a9550c70a7584351a31472ceeaaea6181366192e1f2558b798631c4792e2ad5516711e316c48c31b458c75554bf0c587cac6ba8d1855d8b5d589136509b608db7eb1b4e9b9475d45549bac261845ca196a17558d3731c2c222cdb6247506d21c2f63a98610e5a82ad610d6ac29d8c31612b6c491a5f9be246045a762ac8d13e5f85f8b531c85)
(k 9 16 0x1a67c86d1230df2fc30cd31d561034837d473e4db2141be618498919862dcd3051cd33e48523411a6185ac5595f2766f8b700f4468ea6f98615b16e8b9ae5f83a88d9311866f4658712f6236c48ea1e823c2d214bf0fa2acdb0ad97e03d1d44687d18b0fab09ae03c9ae2be46a2e6582ceb09ae5bc35cbf15e3bcc348cb102dc35cbf1964696208d0d691ab09ae09dabe2cea38932c4df0bf1be699865a82fd5f05d55b28e316afa468b88b8c316148d6b04f8b75842c29196214723d891865a857c468bf2d417e5d4b0a4655c2c21671c5b117b5d52357c2ce77a8e0ef68c5fad6619a61a62d4c709184b98616a8b9ae658eb18b26e2365f88b04397e538b0846cbf26ec48538bdaaa18b2da8ba460c5a2e5f937625751a43d84782a84daea35d172d6588b7832c4d8ea1c44397e17eaf98627662cce85ad3118658d7511b08a1545acc593b22c4dca716f0de2fcc3624a136cbd059d5f0a38f937cd31b43e8b587c86bb368b8509a314759cc32f41843e86e4652f57d0a10bd23451cd30f95d4490508da17a17a34c650ea2480f40f5a51d434cbd0dad88368d331a17a17a69aea19630d231141bc32c69b46236588dcb7a2d6c691ac48638d30b16fc618d1858ace4c47f58b336be836851c350aa10626c4d0b1194bd05e8cabe8248248df34c8d624b535a3bcb59ab316d8abe2bcb798629c62c57d6768c5bcc796d15b2bec5a2e2ce35d8709196204d09f1f57d30c28c6f91a08b35cbd0b3926638c49ad1865b96a0b398b48d5f13b5ac57d430bd16aa395615504b96ebd9862f656cc716333a5541f4539866da6e31216e336af8f611a53836cf93126f8b395f2f661cd19860458f6cd8c789f9167c8c35acd3584e1))
(br 170
(k 9 17 0x6faa663cb38665437642666494327648c50c9d96e1372866493b36c7c836d43055aee4c5752c24ece16b434c2c67993b2fc7b8ab34435c778eb30c4dcd31be26265b121430c34cd891894ece119214644c4ccbf1891c22c6688c94eca1ac24681465585ac498b3a8e618d7191344659c20da6946458d0f747c31e50d1326e4ec4ed67584429921ae0c31929d9a25f91ace868816aa3aea7c87506ba664ecba992234344147324d16b434c6888b9473248d6741d4d686f96a0f33aa0b2e4861b5a5a85b97e3448d6256d03f95345c51d6b2864cc618ef0d73ac28e618b534c13b30c8b89da462d632491a662dcd719616e4dcd32fc30c9985f9330b79ae618d321d671330cda8e6984cd6b12648c698b68d309b3bd4730c638c9196316634bb8998bdaa62a6a184da8e28ebbaea28651c5b533624624c6a762664ec6b89d94e28651c9d91eb09c27b82c2919862dc384c918b262658618b0a66779462a614358433ebaa8e31ab58a393b6248b13b1752d6a394e2a61834dd891894ed8719f1bd23616d66c66d9f19f136c4aeaa3823cc58bf6253745c30645d3704388b2fd3b08f94225d4730cdb2f41a446cb18da26e2a8234d16345a85f83458916336cd285eb1a17e5ab5a0db6242664dcc72c6bd92316ae485dc5ec918b19776b5891b458da511317e5ab622483d96d0cf9b65e84f8ef32431cb50df0c90c93446f90e1868986184d97a2acdb51c30c684b8831c8917a635ad67ca98cf836b1a16336cbd6246fc2f58962c10e3eaee9b8708bd38a33adc85fce10c337d130b55b5335d44cca1866cd690e1f22dd775d41be34487276b3826c539868982f57b18b4cc9d97e32a16322cc38b1aea5ed372860a9ac646db34ecdb584ed)
(br 182
(br 163
(k 8 14 0x3dc2345e9ae32c1c48d821c7b9be384ad2c258c1bc46962618618f91621ae5e8ed5d421c2bd1306890a588db0d13dc44c4ecf70c336cad06d0b390e36cbd16e65410a2cebb90e76aea2dc598d7195226758ce91332c8d1ee2f47685baea0da6dac26482dcd7087384569862f4628c91960711e4d759c2f46585848d2f23125a8b3aea6b8d12c40569a330cbaace5e4e10b315a6485d4bd35cf708f8ad30c68861b2a08b1863c822cad21579076d796b4caaea1172b45396104b87b1628b8a75d46197a2ce13e30c4b95a6242b4c52c2214ed36d2301571bd131ee5ab122263dd9d19d21423429c619b619226c30cdb3dc8995a3225d411468ce159c17959c7c8d2d686d85c8568f26186d94e1e636cd11d430cd685a97519d3456732416ac48619ee44cb091a36861826d755e42fa4d8cb1165ec5e4779867b8db2f4d3)
(k 9 14 0xdf0bd35c2ce778779a235d23059d992fc37d753b46ac7b827d9318f17eb3aea2b4c90b39de0f73bd8f06f96a192dfabe0c89ae338d599937c8d8619ee312b18618db1ee324ad2fc44c28c589130ef1ae7b9921866d81eeafb461996fd6719137659c36cbb1ee191624d763d230be98617a918b19b613e3cc5e8c32b411a458568f258ced06b9867b84287bac22b4c92fd57036dab16a16ac3abe2be2be162c3b3a2be4f8ad1de6484283b4851335847916731e1da77916186c386f8d10d72d5890ed07910a22cdb2b42b437c6bb12b197eada761f22c43846892611a5b86b97a2ce768384875dc21d535d4518689612c42a675a261764ec598d73dc3dcad1b664837d9b0ab2ea2ce3dc930f91a26dabe1b67987b82b4df36c37d6754c24c24cc92ce44cbaaee69a861f21ae5b8ed0ad1532dc7b95f1530ad3dd3b15f2a6c18215ad1ee3060cb5cd532bedfaea0ad23567068aa66d8689612c4c903e42d4bd5d4870a9b167b81d4df1a214e37cad32a2f4db34c5845e4bd0648ed45c324769e61613b53b1b6d686b8db1da4f86986f0ad36c15a5d4af9b660c36d3b3b4f90f90df3b45e82b57917a3b4ca9b633a2b42c2c78ad3069d9732ea3bcc90ad2e615a768ef2dd532fd3f))
(br 190
(br 163
(k 9 15 0x16726e688d72c48d1ee11a344d31da0f76742844dd891da2ce2cec491aea86d8314db17ac48d3694490768b1615bd07b8c28439a6b3931234b5056cc915b58da50d58adac66d97a59c17a6d83eacede86f8bd0ab9ae2f4c91a65a8e211b57c37acb9630c51a232c6b8b18b5b2e50c46d5f3259f17a58848caf0d719637d1b2c61dedeace0bfa36655a537a34ab185e8314df58d370bd2ac0d6b4a63d1b2c62364f8fa649b619635c3e831ed28fa6486b83e85e96e7096a7b87b8b508719511b2d6cf92a468619b669ac20bd03bcc9255833846f89188f94346c32422d376ac4dc6f8c914357d6336c15423459cc31e45a84c4b396a4a9a613736c648cb1be03096e5a8c309b22cd33dcad06d8f911f30d9f13138427c26c1e53130cc9061ace37d630649a6385771cd0b0986cf9310b39ae26e2ce47d2311f4c4db1968b86996b5dc5dc6ba665e865cb38d2ca88f99b1a21863489b99b0c34c4bd0c33362ceb099226e37e9185ad313365ecb39925886486f8d10e12f57b2cebb8324b1b4e1be2466d82ceaf9862ee998ef043b3e68992ed830cc91632c4bb9ae2c247c988509863ac45cd70d74ccbd6b47d0df0a1b3e5dc35a618b0aee50c953246bc5fcb0b3e34eca9b60c91ec6d8cf9772f5673b575)
(k 8 15 0x62afe175315972c26bce099d31615b63c4cd8b62467459cad07797e63d8b19d0e1366b3afe17e674c584cd675fd890c35e45dcb39895842466d8628ef2fc11a5f9be63c48c5f8d10bf2d58956c58435acc8b3b0ead8f757d3b046a6e17b58427cb08fa648bd0c71923141de27c6b9921927696b31c6f8bb9562dc6b9c23e87095a1ae0eb21c6b9925eaea03992a7788711a27657c3bd7711a7089d9ae0e108737d5f1ae5aace0b516e1366f8baad6af83d85ed615ac35c62c469a25ad5f0b71ae9d9927b83145c9be34415f1f47b13e648ab9da1174dc5897a6d8af857d611be06f3ccb559c3dcbb87bad65e8b59b60ba96a7b8af96b2dc59cf30df36cad34d43))
(k 9 15 0x1530b0953324afa7e0c95dc3445a8ab54c59c2d4b72c40ef2acc93841bf714c95ac1ee27cc92a6192d69b6a182be9f864a86c68f9065c5fa7e14232e64a6e50cdb0c319269b2a0b530c6589f89f8a398627ea98618d2ca9a628618627d951435dc2147347d54cc93840d31f2a393f36c3bc9f95f15f36c6cc5e57b54cc90b550c0d31a4db37c2d413eaf8afa860fa4cc1f54354cc9385ad2b46fc624af9862d613e0c921c6b8b12d55f0c90b73851715f2d66da862ae99835abdb0e0ef3846ba660d722e5ad771a6a196354c2f2cd8cda2e3661a6a1ad62ce6fd5f16109357c35c57cdb45c5e436d1758dad05a9a67c850c77b160b7366c59a6a9a7e06196a324bb9ae3bc324eb0cf96a5dcd30cb8329a6458cb8478b089b26ed68f6625170c95ac47cc336c30c30d631675dc9996b3dc35c61810e5a88f08332cd71de11611e4b9b6918709564dcb151cbd1671be0709de126afaee0ab16e77aa61d64f992055acea995b0bf55d330b08bd10e2f51f2cecf84b89f30cca9b62d46f8d10871e614216e286578f654ceb0871b944c54d6130c27c12a64dad585770bd8f6b3992a38cb86d8b73e43cc7599206db2e5f93e1925a85f94354c13ecf84f992afa7e0db1be2fd6309767c2c257d9f18358c32423cdb1bea3b5a07d33a16e1f5616b59501b451dad284db27c314314ceb5a5ecab98631e50d8b19519f0c36ec5cceb55c39ae98b894732ace8caa86ad98b6fc143344758df51c51d7b31657d770b719530cbb9130bd9ab5dcab15f3ac3bd8b0459a25f8508bf37c58c5ed95316156a195f36d534dced))))))
(br 158
(br 176
(k 8 15 0x638b90619726f848c235472865c99e2ce246709a635c30c33d230c763c384234c337c38459c579b32da469a61c233c234c335c79059ccf1ae34c186c6baa31e505a523435c33c62cc334c3aa5c830dd51e4e10d72c57d050d631c2da9da28616e4889d861b5e2c6a1857d3b59c5ecb199e708eb09f94111b282708ba33e1e4b191a6986189da826bb5a4a845c4a87b1643287d1d611ea39232d616d1254134c07b254cf2dc5f8b598e32c758a38a0a462b646cc5a2e1a62dd6b0b7282b38a0a766b9221416d4610919a63882aa4d8e235c35c391ad0b313635c7b0d71bc1ec61d891ac34c1ec6b0b726c538e22344915511e0d6b38b398b254c301ec2935cb1384bd)
(br 186
(k 8 16 0x3889898b2c67095f06788914716331657ca150431650b12246b28458d18a3ace4787b0cf15e28e47912619a62c426c5b8b127e1232c461ace31250c67d5f1673125b9426b827c62d890652c4a08c328430c30cb10923e831c9f2ca504618c22c65ec9f0a157cc316b29c2f6619564fc30cad9472bc2ac4d96e15f28e618b7156b3857ca3b1215651d41095156b28af96730cd31c4e12f431266ccf28236ab28b28a13cc16e48c45caf8c316e48ca135c48c4dc91986316b2844a826997a0ad9632dc57cbd2fa6b82be61afa6f962cc85045528e19e09b1e4c76645e83c857c7f2f4cb0b730c30c638bd384ed02be588e2162b29be15b5945e85ea861232f45896357cd708918b62433c734deb12509da026c71224c4851ca150423c1632855f14759c7130cbd34d71)
(br 216
(k 8 14 0x19e16476b3209235c51cd32f419e79432c699e62485b94704935c7597a11a2dc639da448b904786b124e1053851c6f254254a392a378a388f26cc309198619ea39562bc47a8e2ce62d2318b1bc9f9e62dcd30be82ca8e2c634c6f30cdf057ccd9472540de438b395e918379861472b65552326cd30d331cbd123067a4647855835b0eb3b42378bdad62cea398630e31cab5f56b2b64ecc58de67833c23c6f234d316e4a821c9b1560de51c8f11731c12a698af9365b821c4f93609e479865e9c23886f8cf059cc30c3164df05ecaf9866f8cf5c44a8bd1c416e2c89517a35a17aa395e6b803523cbd16331c71384b1079079172468451a50cf99e2445c91ad68234df2c485)
(k 9 16 0x1be17269850cf315b2864eccf0df2c5ad1432be768658cf18f3dc2762e85b55f276488618e21ae459c22865ecb393704951caf2362d62be2be2f65099ea18afa6e16d59c33c33c61b3ed1a8e1a351c8db1e698f76dc91b16c99b330e1ae9d981034c6397a50889162da835d3b36aec86d4bd7246d58d037cb38e2468b28ba3b5bd5c461ca1870a7659c356504d71863ac30c679be2aa658bd81c467b465e8bd9e669a8e12335c142709161ae8d86585e8d7604d31470d19a6246c3b020c71b5bd0b90bf2f56d276b3825caf30e34d430769bf30ecfaaaad85b5ab0b72ce32c196cfb562cebd9a614235c678df4ed5f6b417467812a678ed1741ae124650cf1a62e97a5088d0da14316d51c2c55f35c6f82e9a62c869819ea39a65e8589be3882bebe9650c5abe0f626c459865e861aaa388588a1124124b28da7082dcaf8c31e612aaf94730c498b734c758cb16737c1ee248798a38b26999e4682daa39572be698a397b33c57ca1824a8e6b97a2aa57ced225c10d312333c37c3ccd716430c59c30d3b1bc33c930592dc34cf322422e16e5085b9126b82facda864dcd32f42dc37c2b6919a6678af95b16e15734ccf2845d061d232be5f4d7057ab64eccf18f37cb1062c91142ad9372ae57ced66589))))
(br 182
(br 186
(k 9 14 0x1a63ad5f3165cd1f19f31eb185e891b1e31e2f58b1af2f2af8458c993636ac58cd8cd9362c5ab47c1b762c8b1951be34c688449da1a25e9561462b4cb59d531532ee15aaf86f8369c233c1c2af9530793e5c524c2ce388892f42246896703897acc82e8bb97a59dad0a9b8a7cb4216754c3663447846d6b41c47b97aaf86886d1b51125e83695a6557732419e19eaf9f2224ed50c35aa0861dad2ce60c27c5cdad312c7aaa0e163c2c4bf0499c22c4df0bf3b42fcc797aa9a661836b47c830665cc59b32dc45d8f1e6b1a820439c2c78b10b124c34cf918319619629d733162f45699217e768c591b0429c2b98cb15a5baa61c20d1714b70cb3b416e4497a126b38b38b72c434c659f2afa7e06f8f2678c906b96233c2c41b4c33120ab5cd413842e459cc90df2c5ad0b399211e2ce6291f1e4ed61419604926c5b9ae16e679122ce698e11866191e3dce104d9ae588c90b132c758cf16734c712f410e08f21ca71562e84387b9125e857c8f08b2f4449621e633c64821c892f41162e962d69a219e0cf18a768c309b1966f8b394134c793e547)
(br 176
(k 8 14 0x37c38e57d9108b0d33e435cb72bed685b8b111b0b71dab997e2e6c58f754d3f1130af97731ec897e31ec18c795f6b417a57c649ae7b8af835dad1da5f8f74fd3b0a993b60c7bb8a63caf8dcb0616f60dbd33ec58614791ee59860d3b15336e63d8b7241622464897a2340af1c47b97a235c933e6b89d8b1b5e266b795f05e9ae9fb5a2b616256d8315b2a616ec197e1ab57ca99ee8fa821a23e45e91b2b61c20d1a765e81c4bd6b435a998da6b87097d2ccf709d9ae0d76147c8d10d72f4b160c35c368344c51ae47c7c962c891351c1d557dad06d17a678d699212634461c24cd9b465e8be8be8c923451cbd0b72fad68f92c59f1b72a60df2de1eeaf9a21a67cb460d33e5b544d43)
(k 9 15 0x4fc708a08f36b4638a99472c422ca0afa6884ec3dd5350422c505871a6ad86788b08f1eed58d351c45c5b8a09c22a664a7ec283dc69a8e2be28e7b95350c3dca3a760e14eca398608b51cb10d68be38458a7e5e805d35ca312e6481924b89b1eca39c22be50c385472ac1926b8e127c6b4c309f1a61ee59c619c25e8da19e1e66580921c4c938451cd30bea862869d99e7b871443a8e54c54c38464a86cca2614134c3897e1a632454c27d3f0c950c1677158551c1676b451b8aa09c2368b38a993b14150c791532c607959d4727e65821c4d89f0a3996468c317e3c9be11a087244df2e4244e13e4ad06bb5a2c468d8759ce49ad45c37c6b59f12363d630d705fb1eb1858d2359c698f754c2c658abe1630d71ad58d8f50417e6b8c38c3ace67ab62ce6d5672c417a5fb92366c882c4d73dd570b19ee1633e4bf37c2fc899ad2ce35e62c68cdface7babe9d833d991f211a7081c2bb8ba6887097aaa8d98d322606d384f70244f944c3845e9ee1a61a2898a305d1c27b926d08384f916711a68851826ce13dcbd2dc2f4d99621a217a5887b85cace2c48d5f40af9f24888944ced50c35c3cc244ed18616f30ce117d35c8b11724663c1e6468389c22f5552bc554918aa98631ea99ee9982bdbd0cf0d70492f49195e2ce2aeaf8c799f48d632c42ee658b39be1626ba3609109157ccb18a30c688eb44c16267861861b0a6f8659a21a21c4136598589ae59d853843444cca084ed5f68cd71962766797a7b86187097d19f22d9b19b3465ccab1961c15043e467b468987b9a30872ac659771b956c68d1b1e6b39a6a3b121be147805130ed2fc3682829f87093f13f24cb109334c3848b34433c34cc913b27e51c175413846d0de91b1a6a384f8af9629f82beb38ba2b644d47162a08c986891634c3b51b54d8571485)))
(br 190
(br 163
(k 9 15 0xbd1a25ed432fe17ac28e20bd1634ecb5b4a0a0ac6d6a8657d6105798535c3146b94326246b122c250d1b030d8526e1a6989c51c46c55b06c5852fe3569b8615b156c7116357cb11631312b6698c92b423e6991b06bb3eaf867d5f2c56160c18abb8bb9cd0cf1a6bd97150c0b1b8ed295f63c66c6bd5f1c72eed2899b2ed6ac232e34abbafe1b75855b038469b2e5e9714c5750a12ad6330cba91b05091e184bd3845d48d99218130cdaaf6236d1b3e24656d630b91c2ca84988b17523c3f94269848ccf05e91e2bcd334450c2f4e115b34c48c8d2be6b86f456cd319f6b5616ad4305799b356b0b2e33632cad93b62417a708d70cf97a69a3633e46c9dabe33633667c66d436d4ca9315d4870b097530c7c84a867ac24682ad753b433eaf9be0df234cb05848d254d71852c211a568f934c7906184797a282679c22761868d9ae32c6f962b385595f0f21861865d4b092a19e22c8d963614e10a195f5845684aaea648b387932c33e6b54331e4dc2ee43ace56c6c4ad961614569a605bb125848d16333cd11630af344c29d689857c162c491a07b11a27d43324d717511a11a689c219e186708289925682765ad431ab276af9ae2c2254469a25e83458917530a50c468a1967284bd17717759c6195a5e41856134cf7)
(k 9 16 0x4ec1d62be6253b3169b9335fcbc82ee9d98963d611613122c466cc49c2b38cb98b0d898757c35ad2ac22ce568c39132cec4a76ad858d6126e2c2ad997019e91aceb186885897a6b44ed6758459cc5ab6c482f2cf98f18f2c62f56148c2f5370b397a65cbc98b55c18644c8d56c16348d6726e56cad34c4ec4ed6313b4c455c11f19e45aaeb3b165e4c286258b0b3b16ab89198b58c58dab18f34a33e6cd633129d8d1ad6b08d296732ead9c2a089882c45eb462beb3b3e0d71172760d32764799e236aface0588d133c5d3dcbd0f70cf1e62b63dd5f2c422e5dc7995f704daace1b52ce2e97211333c33c6b8d12beb38d31c48d6242540926d48d0ca588649130c959c18e4a9c2192346cf8aface18944cb393133c8d1ad0cf2c4bd1c5b10af88db5ad189d96b2be11a57dad34437cf90d72f43cd7b1b50648ab33ce168c68cd167cd68d31ad37c6b55f44c092648e109517a0bd57dad1f433d7b3dc33c23c678d72ec4ec33caf9766885d8af9a617634c4599e5e85782f59b34c9d86fa3643aceb082c60ab59c793e4cf1a65c40c3abeb38ad96758ccf18e1722ce708b7167324799a64a8698e103d96b34cc93dcad0568f92e2da9310d10758d727cc91ad156336cc8d133c7caee11f09f0f6638ad3846f866cc915667a2e1ae1ee15e698eb1aebb834cbdaee67867c2ec4599e19ebb9ae09892a21ccf14269b365e86b4951c27985e85dcbd0bd67da31f25c4ccad618e56c558d71d61ae3859916b33c2c6d6977344b885583dac63ac346cf9b55ac3e4b2b661aeb385acd72c43dc698eb5dcbd0185b5384b88df1b533c1e4f92b55f0679f213e0612ae639c21b50bb57da315f59cd699e4a8da8bd284ed5d543))
(br 170
(k 8 13 0xb29921a2708699a5099b920d71a23853b6b434d37624625431ad26e50d612342a61ae33d435d42fc7b8cb34c0fa1c4dc9775d4e167cbb8a317525c4dc4b97e3165ac9d9c2249ee32c3dc31670aea99b1239217750c2a6a1b42ba89b870a2e2863dd6b26619e3853b6258d06197e2867b87b9c259c16e388d31a11a11f4b39c21f4e10e131c6b8a39a6508a186994321c895d43246b866d4334c28e4ecf714759c519c2b08b38a38e15d5b16f435c759772dc2cebb9a64ec1b15ecd32767ba8e0c33dce10c319234417ec39a69b87ba662ee54c5184999b2a651cf7276a1b5a5e82445f8a199e226658519120bd124489c2c48c58e10c5142385470df1531e4bba6e07933c638c90d699e7c97117aa185e912ba8164c9089b0a2f491584ed)
(br 186
(br 118
(k 8 14 0x5e427e4a8bd50c214c515f055abea386d4bc9f21b539a4a8a12f46d57103697236a4a8890e4c91422f23cb5a0569722843c97656c55abea18898a11712cea198a67851caf85f86198a9b86289b94757c7f284186628bc9372ceaf8f219e315430c30cf1fc8937c4cc2145b89b51c57d3f0bd16e26c8932c634625cd15b0d7abea1833ca150458418e5c8b985133c508ba1e4956b42f2a093f03ca8256c9b93f2559918914714744cc5a82142315370c94fd850a12f4e1)
(k 9 18 0x324d3614504e12866545d0649a6b886985c9f2b2857cc30cfabe58d4127e50c50ca087b88a1664a9922862f2bd95b33c33c26e44d412861269f9c212a5b94714130c2cea393f26e15f33651d9f2c63467357750cbc992698708ab049a86678678ab51c3e4c337dad0cf15f15e708eb2a60e10d32362bc711d6a1ac2266585471434dc35caf85bab635e9b845cab366179156af9922cecd8da8da992bb8638af9a649a861976d4ad9611b13ac142fcaf230a37eda97934d4767c26c9b838b6222e9f8a394101c47b96ed186ba2ea1834c70a824fd676d45042825ba86ec85b8c90b1384366a982dd7750c6c5471c5610a394114750ca15e5630b5a86136a98d294351cc485ad432a62b69fabe28e54c54cb594750cc48a393704a8aa1c54357ceb1472b6316a993f2862621925ac58cb5abe54d4327e2d6a3b6a32cd308b8df8d35ac324d98b19b324cb597757c5acaf956a187c98916258c614c32eea384fd8b366316bbaa670b9a2b608b23ea093723c7108b08f59cd714126e5089b98e70817e9f95335cb70d750c2dccb0a133c1ae709a204396e649d614321c21c22c9b1c44c455c5e54715347db528428448d3727e5f821d8908f1c448ca994710e5dca159cd36f4bd05e9532ee0cf35abb96505599ea999217a1ab59c59d9b714d08b29a30ab2f4b08e28bd5e5b357c54c7155f2cab5a8632e624a98688d31bea1a6e32e0d745c3245eaa63cd431833365ac7c87cac6af879862d4354c5842cab595350cb39922d666c6b96357ce14fd8d))
(k 8 12 0xa18639620b59eea18b593b4fce105b93b162a193113718b16ec6b3ea1869a6218335d3b714bd1c42f47b85ea761be34c34cbd4dc0d32dcb597aa1b120f70712c4bd05ea6e2624dd532b617a9db12de832416ea1abe0b74fd5b2a62869b9410bd4ec716b44fc4fd5b15b0c31922dd3704a99298aa62b611a5f91350433c1924a96ea181ee98aa655c9d83dc33cb7705431e56f44c59115b16e2b6a08ad97b4dc3dd43276d69c22762865048d1862d6708f937cad)))))))
(br 186
(br 84
(br 155
(k 9 16 0x2d4d336cb11c21e438555155284568a3949325ad0529be16212e529b634c36c524a995a294c91436558d0df11750c45c6faaa1c2688b10654db1c2a18bd86db62aa8588509b66f8fa18634c6d8df2b57d06f85f8a130cdb1a612f35e62d951532dc5297d3853d0e10d595536c6b57f2a68b8d30af91736c699865e8bd8c1897afe1776c5ad070a5e25e3db5606dabed08d6af6a9857c979b61b773553625550df56c3154717725e356aaa860f216e5f8c90c950d490df0df1a3284c312f15531c1992852f5ecdb06385faf66db369e9da183312654c331e18666d5f13e1da37cca8eb54c30e6d8708f30db4f5950204df36d4d1533241f45682b4db19248d951a1192192246c8b2aa69860db68c9186d94e30e5a97a19f2c668da10d196366d912e213d68d8913d654ed2842de37aad99117165c7b9b62861893b468b16c7831e31e4fb2e17228d8936d230c8b121867baa64589198f30e0c9344588e105f9a22f6709862f66f84d8f327c91860d9f1912f65f85fb0e5bcbf85ecbf65465450d9f3164f8a19992925ecdf36d9b5f433632aad9b632e2ec65d5b0a12aa4c4db0db2aac4b0618e36c5f8caab61a23f89f3cc66cb88db346af84d8db33e262385951a6918c08a1b2aa9b7eab87795332e18628e2aa529e60af1f45f5550bdafaa69921472c4534a5192bb822d4d15b2aebe8a6aa6c59a20bf0ab1912f65faaa17ebb8558bb8f654cc9344ed0bf1420ad6842fc60ca13b4a694730c45c146aa95b29a55cc35f42ae5357d28e589be09b2b62c25582857754cc71722ee2aa5598b3442ee14226d5331cbd0b08be83ea9a2745eaaa18b3bc4faa64d851d5518b54cab0a6afa2aaa494706fb16a9af631614d28d5556cc3385330336abb1e33656c64b7e19555ca1157142c194d36c36c3bc6d9922fc699e616236cb1abe0a136c314df27c34c6884f8a31d66d96e32a34c55cdb0c93acc596354d3f)
(br 145
(k 9 14 0x30ca32f62a61ae2f6a9afe2feb68ad32adc8bdafa1ae384b517b29a64acea485887096a16a6181954916ac4861876b12aa82d45e9a62f6654c49c216230cd756c3b45a8698d719628d952f6a9a7a05b89f67cdb18a0af5ecc31960af30cd30cf8fe6b8568b689e96e2da5e9ae3246585e4b38bd5bcd31da5aa8e0d59b65ed172d618618634c6db3e0c25f8385775fc2fe6d9daa483f9ab35c12ed59b68b88b88b96d35cb50bd35a18636cb95e425429cdb18f5ed950ca8b917a30cdb19276a8e0cb1a635c6dada0f75fd4954c5ec1a67087c9b6538bd857db11b4c30a99ae2a66996a030d55142bd9b676a7ab18698568d330c2e45b49b33e33e54cbd15358c47cb89866d85e4db32c54cd70aa8554a7384c319213e384cb1a609f30c5b4b535c34c8f0be9b62da2b4c917d3b46997ea48a68c90a716b47c32aa696b5bcc30871965e85fcbd31a0c3384ca850af6142c4a9a6d82fc4f9862f4d70ca8c95342d46495a2f4d34c55705695e142a695304395a1ad534a32ce28c5b54d1bc56afe5557d1943da9a0f2b6ac25243d953274284ad3bc29a3d8358a12b4af30c5b4b905ed4d0875543bd5315a6182f86f1565197a07f5fca98a99de1561bc2749759c1fc1e4aa8de2b4a314d2bccb16735a5840b15f597524a9816a408e11531535acc914909b30ca55b46d0bf1625b45fce127430c314b12da2da648579c2a68554611555fcab8b6a9a1bf2feb6aa65e9ae15e0f212a28c6f16721c21c3bc37946b785687b2bcc33b533)
(br 170
(k 9 16 0x2fc3251315f4f444c6d8a994d2fd1702fe6da2e19218b325ab6c54d0af9da9e82d670a7a5aa5e29a5f4768be8be9922dcb68309da5a83dce11ae5e8db16b1922f46d9a625e9ea8605aa8e618648df21c5f8618f30f90c33847696a1ee44cbb88993e648618ed15f18d27cc921c7707694d1492fd170cd9be36d4328c2f62e2648db51c1b6709475257f02f662c2fd13624db2f47c86d96b0db45ca398618927427c195891865a9c231231c45c6197e76a7aab821c4f4bf2f44f57d17e5b4a690213d2da5a94a06f10e4f4b52f4c305e85e97e6189e84397a1025f8a1843a8e7c96a69814a5b443a8e2f66253d1913e4b537c22e2be5acbd1be558186bd8cb4f4a69532fcdb0c30a536cd10d71430d717aa3836c9f0f65dd4d6acbf850d4d28c535533245b427a6184395627a639be344649da8d8204c30d118652822ca5026cd7316be9c20a51a118b38435ca5262be8fa0d61ec52ada6196a3e40c544c314a310e6f8c7097953294322438b59be54c5198627cbf3b437c1862047d5f4a683c82b8a997e314df3b4384d728415330c51854d6d2fced0a997e17e0fe37d5362c2d47690e18622ca33440fa6f89d32c16b4c4b698e1532fa3e8a311314654d4d32c768d684487911314654cc58fa7681becf8a31f460d8b0ca2757d065534c3384ab051854c9b2ac284c712f32ce108708f27cd704585b55345c54d6b35c7697e5e86b5b12a61af2aed8a9a25e54cbd0a512f6b427c3852f2f5930c89b95343ac3dcd72f435c2a6708871ee35c7d0eb2141d6745791b5ad2844bc5e95359c1ae4f8d885eb32684c8b360eed685cccb4bc66c97afe28c1b11f4c30eb4bd8b1ad07d0a32f5b14c57d054d9159ca69a1027da12f4c8b26b685784db161e4156688a11ab62c870bd2fc27c5faa62fe898d0ada28ced32533)
(k 9 17 0x16d534ad9570a692a2c45b49f1614bd3f099afa50c22e99a9a1171496fd5707d5f49f1da2daa6a6616227ccda86ca83acb695727c654439dea382b4524b08fa3b49f03eb7e588568645675359b4fc2143d8525611bf55c9f5fc5249f9630b1b565b54d4bc350db0db21c5083d8ab9962d66b83e9b64f8ab8ab8b6af6a38a497b2c25b53330c5ac36d612da2daa68b681b4c592ea68a158d2f18456c2da99a9a2fa22ea6aae0b6ab6c18b3a9a2da58a7e22ea1859cb68db534535494bca30c68b72cea48a18c7af62f6aba9a14a684a6ada2f231ab085b8eb0d135d6d1429faa615328e5e8655575b498854d610c685e96aa9ada16e0a121d571532b5954fc65451d9b05ab2ac48c316f54d490f913f28e1e429ca138428eab97a3244fc538c88c93455314730d4d16b0b52d6a18b5a920b54f45ec9eac6a386191f0d150c58cbba8ea682fc6da7a50c2925c4c30e13cc30cf91b6186648bd51d575f4d3064ada2ae2ce35a1927697d5859f0ed1a60ed58557604b18b386187c9be16737ced17a58cb51d655c1be5a8ed17a558c95b5470be9a225e12f58dab0d731a3b99235a1be34cabafa14a1c227c7c8b16ad6d2d40569c25aada2f437ced2e5430c905b5ad17a2947696a2842daab992a1aa62d61b689817b2851330cd30d35b46fc6259f1532865ad6d2d43841c29796a25e618a98284ed4bcbf58d3d0ed29a55c758b087696a2e42fd3d0b51f2698b08773259f0f917e50c5aac62a615b2d66b8cb2d41f25aaae1927585a8cb25c54c2d4b71ad3242f45b9f26986bd530b53e411e7c9722b65ad672fd6d4fd5f))))
(br 159
(k 8 15 0x1432a61d654cbd18a0f628c1ec3ccb31f4e10f32b432432a5b9f21f25e84e9e6316a99a618a25e5b89f0cb54ced0e107f54c5b854c75946628a98eb50c60ca985bad6c583e4274caaa6439a6b685e8759b158456cc68708b09432d6c68ee2e41ed172d62b65b9ae3ac594d31969eb3e1d627a659da13d1d6a1ac61c23e43027c9721969785e92f4f4192648e12959916b614688f935a2f4b111b0d318332c9b06bb26ad84d89316e75aa634625eb5893366b3adaaf85b8e11612a63ac2042dcf934c6495f0d716e2b4e16b40d32dc59ce11845197a1c2102d6810e648f934c192408a535c708c209b324698f90d7384790708d3184bd5b42be2ce5b98b32c324e13b54105ea8657c628648f318a2dcd10a996e62c3b4689be70821cf318b2dc62d5334d37)
(br 153
(k 9 16 0x2a62e94114a1621627985da462ce649ae1566f85f8b38a4a8214159d470f324635aa3aaa31615628d5554ccb3b42e62e6b086ba46a395b16d54c35c25e499a235a1aecc9863e43ac6b9921423321566590209330ac88a31e4ed554c50c5851c71112aa9da2fa5b45849b84f8bd98651c1e553112aa9da03ba6e619622aa7c9be09264854cb11492aa618c91552f42f49180ba2f44948cb1192b69ae4d863827c978578aaa5e0ba4fafa6486497a75826c27d472d6648655411415f4f335c5042b4f90c53b4df50c28e2ac3b431d7d5ad492ae2d6ad87686257d05d5b4625ad1890c27686b8ed54de10a98a98c20a130ca3784bd0bd1da5ed311864db3ebe866ca33cc5f4ab8bfb3e18621d6f60c28c79b1e08737c31e4f9ee1be5bcc35ac2da6384d98618eb5a5e0d7186b68768d0adad686197aa9b322a635abe854d9105d6b56d1ad3b47c825e638d71861daa9ada0d767c342a9ada3e5ad19f040b3e618f90c74c57d664795545f431d551e60ed5ecc317b51c2aa17b554c35f5490769363cd5717d2eead8568ed54c54c28435a379366197a9b81624d9531e63dc55866cada926b4b3986bf859c25459cad95a618589aea48274f31ae17d20428ced17a61aaa57861830ca3554a9ade9186b461ac20f22de33ed68ed6641be4d8ca84589f1becc986ab85f54935ab096d66c28c5dca384e8d15543b5611c95b5ab0c32f4ab0167725616b4cc98635c3cd5762c156b789f0c32ee5b4df06f986c5862c9b35d53059c612f47254915566435ebb8cbb325ccc599119955437cccacebe8c5aa61ae34459cbd5b56b504e1)
(br 141
(k 9 16 0x1360a530c6497d35c54ce1047b3e5f4bf827daf0c3635675b46657d3844fb3e2a65f4b6afe6b8b68b72fc15e7099232d230b72ae17e91815aca96d48d6716f32aa99a60b72a66b832abeaee6981ae4f99219535d531a6b983b4c51621be7b8b71761652da35a2a64a93658ce10b137cc703d93a2fa10eb69c232421cbd16d2265b9a6afa863622f45accaa922f217ab68be8c2ada70844cd334427459d6d16265830d6705cb5a5b476ac22da589beaf8d89490e29866556d1b12f45e459d6d2fa12aca8bd34c5e4cb0ca82dd9f5249d19f2f2654c7858afeb68d897a6b84a8b699676a460812dc37c69afa18a0498f22244d9f26986f99608130cd71a2b685bcd71ee06121cc319232c6897a15f136658b718a13616d1c41c444a261e4cb30ced555470c92c62fa6b8d30d315aab8b9a862faaaa621431532dcd70a50479a610e3897a0b390269afa199554df30c16e659da3362ae51cb398f2f466d493842c42a6d786c57112a52459d9967cb717a0fe0fe5e8c396eb6817a17a5f85e95e6196559ca99a61866584d9da17a56c5bc5eaa632a33e2feca96d35c654d3524e148d3d)
(br 171
(k 9 15 0x19e9e86186199633c4f54113d2f4710be9965c4bda8e0c337c68a6e0a4867b12aa8a48d70d731251ccf48caf93d1fd6d16d14757c7985e8b68a3abe5f4c315f324d70590afafa6486497a2fc292aa94730c5f4c73b41473b51710e27c2820a1665373b42f657d3d26e5c57d15f51c554bea92619be4d85b4b10be9862c464a6e1994dced26262815357ceb3241ec5d8cc8c7b3e58cc59775541da62c9e8bd22c5da8257ccf0f91da0d6679be19527c6498f173336a38bd15508b61c554625875f41765e814a45b369e98b504cf09ea82a9867abe6ba8628648c4dc5f5436641ae5e8f763c2f457d6d54c18e2f92a08f13e61859afa37c13ebe9ae31d49027d4135c17351d4114754c504aa96d2625252330d4328e162a496d16d2aa2e891b1a1475253d15528212aa48a0b327699e4585097d1171e630c2fa3b4cf22e3cc54cc35048b0bd4dd8b067a8617a9e9732464dc0509865ea7aaf80bd5551731c798df0c915f5f49194730c5f54926d7b15317d2aa18691a92067a9219e2b5995f46f4cc93a0cf0c599eb9b32768bd50418657c20cc72f53d5ac5ec19e919555242fad899950c5f5371554f55b3843cc14129291953274b68ad27a3d84089b949634b6823c814f44f42059551c11e4089526e51c9e835c5f902254524f92757d30c2841c44092a1b44f437973174c696d13128251c5f43da925699e0895b49e832ab693a4f41a25249d5f4e105d95b274f9040a7a27aa398d2da6790e2da2b4292be92a648204b586f16b23ca3a7a17e918918c317e21cb58cb16b3164a8b594128451ca0936a98a19411470f69e857ca0a8648c5ad47254cf2f4d3)
(br 160
(k 9 17 0x2be5bcd79530bd4bc16e294648c326c1924d97a0e126d3d1435b5ab12f13659ced09b06493633c6997a136b684d9dacd81e4ed26e35cbb0f332c3b40953b4cf18635ce10cf32e18f59d4734c0fe2bced17a34433cd31aea183d8932fa0de57cc314318f32e9185e9490c34f54735c64849854d472f47985e9922be619a628e5f451d6d37c1be619da3849316e30c588654e11869e8c48e15f4324a3ada12609334c2843898e708979865e85b8df17e32437cc33b5ab26c31e698b3ada35c3cd4313d0bb99b50cbd33c35cb6abe0c4b36a19da5d85c4b6869a7aa389e91357c136b695f0712dd2f09b1a66242fcb796e91996ea87c86b94a2b42b5950b6b725e86b8bd2929e8ea8a4b4e34e7c84a8cb1c25e9713b462cb99a109d35dad0eca860df6b47095a0385d55557d030afa294cabb24e83086999e5e89b8d997d50ddd0af9961c29b8cf2467689792319b1e6a1a7acc8678e59ae4dc6cd4318f35a59c6ed2325e658b38d71672f2709890bb0ed11667a862865e55f0bb1e651c618dda46698a196d2f25249b66c2e43e4cf17a66433663d4325e48dad62de167c204448c928626c2c46b89b0b750c2faa1992e485249b1e41e55f05bc64a5e5b89e9531554dd5f0b750d993ac2c435c588d330c7087098b1027c819ea19ae16e2e26b5470bf48cd309185b88f6f5ab384bd01ed4333c24c4a84a8e2698d5947246708316619021ae3acb717a2c418412ad58e21e4e10df34a0c2709f21f25c93a3161ae17667a8619e3565e9c23eafa28659c205bd06fa863257d1c25682dcaf9962be6f9431bd35a184e109b1c25c85b94724608f1ec66c479162ed4314357ccf3b40e26795f1362be112204d70d72f47696e18b33caf86d18b30c1b451c892f4d316731e16e754459672f4e14f5b1)
(k 9 17 0xad8bb116176bb99e2ee79afa32a1262dc634b98bd33d7d63c33c7b96f5ad430b715a1eeb68988f95f430d3d023c9527a619792d65ea8e54c4c42e4254cf18f19ecd8be96245c5ed2f5cc0b597a6792a35a2cac78176c79471ed9b16d2c434467a5eb9a8654cc91ec5b8f71a635c24cdf0b15b45d8698df1ae3b45d87699ecd85b8f95ac75830db10d0a5e0e14bdb1754cc897ae29e8d69890b72c47c93d18530d4719939aa9abe030caf67cbf89e9c230c9d2da2ee67c72d7f26cd705bafe6582bce13b432abb86556767c16eb38f92fcd31890b6b122c56733d492be1ae16733d4913d1ae32a524cf38459c2decaa7a69aa64c41862dacf84f55b2da4d8bd35c1924d8b717a33c2f62f6479366180e22b4c366c8b11f19f30c67ab67083c8bc962162af99635a12a3369eb2a18654c7baf232a56d7d1792f4d351d23030c7093a35a48d6d0bf246312a99daa492f0b398639a5ad53032d993b46c4e14bd3d19b0bd5dcc48f90a11260fa1eecd8f617966cf907b1eec499e1a21ab0d58f6b598e33ce10c93ad2f070a5e9ea86aa854c81035af656cc317a34665424c4d895332768d197a32a6999217d07f3065b8ca9a63d81ecaf07686b60ca38d197a4798618627a50823cc35f45388b95e32a6984f45e95331c23cc32dc9b0c31a6136a9b160af13d30d9f56ce10e10c516109516279a865557d0a19e6c68a19532f4d10bf0c53b44d82fc3c8893b43b4a124c57c26c26cf730ca194a13d284be84f4a11ec4f4c338428ebe85093a4f4b137d37)))))))
(k 9 18 0x59d2311325e3dda50df0b1b5a25e5489797a6495f0c797a2267c9a6a18b38d318f51c7d4950a19a67c9331af18763c6fa6eabac215a1be1bea1835cb095b19616e54cd31d69f8a1aae5e8708df2a655cad57c0992fc618df9923e4254b72b4286d69c21a64fc34d571613acbd4dc0df66537070a6e5e81eed887b87b99ec4833d132b4d692f50cadac6beaca1ae2ee1c2b997b0d71732f6709ee312c3b5e1d635c6fa862863dc385235ac1da5482b4af3856716756c5acc38f715a32c61ceb30d5f15f32457c584c935c18758457cad30c584c704eac26b9c207b2b417e91861a8e5dc2ce618f32b49934c28c34d130e13dc48d6762430eaf88b1a61a67b99eab826ecc9bd71434cbb8a38cf2c426c2655f1c26f47b8d330d570f915716b57c23cd330c9795a0f755c69b12b7a922461f23849fabe5f45f4898c30bf54cb29a611355c67d5f13354c5cc1a6918d755c48d6719f57d490d30f7226afa861d63dc26dad16b59c3dc32d2f5cc1ae5e8c92c459cbf0b11c2325871a69f89f81269faca27c61865a5eaf81da9fabe48d5315751c24634d5713f57d49030ce148d332b5c502c5430cf51c6b4f73064bd5f0d697e3dcb3a462be28e34c1c20ba6b8cb1a6a4a46cf87bb9259c30e58a86ab8a48589530ba6b8598d7385336245cc44d5711334caf8ab8978d35ccafa860f755c5ccafa8619f55cd75246b460cd6a4654c1ee9192f5f5331531476b43ac708df12f3b55f15334d3f5856d19530e16530c5f55b6c438462455c54932619be061932d88708c794714755c51cf31571672b65acb7a8e61932be8be8cf0a4a8e4dcc3624d313719551c76869b0e16e30c35abe8c334d6327eb081865b85d04db2e4c9ae1656c433d6106bd6161cb796b0c699e5bc51cbd6c4c334c30c28e5bcaf31eb08a9afe0c335a2556133ce148d3d))))))))
(vacT 122)))))
(vacT 131)))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1_H1 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro c hl hr h0 e129 e131 e162 e142 e126 e122 hne hav
  exact useF (by decide) closedS (by simp [e129, e131, e162, e142, e126, e122]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
