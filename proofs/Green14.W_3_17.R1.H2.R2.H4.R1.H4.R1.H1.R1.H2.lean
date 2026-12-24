import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H1.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H1_R1_H2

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
theorem closedF6 : ClosedP 6 [(129, true), (131, true), (132, true)] (rootF 6) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(pb 4
(pb 5
(up (k 0 0 0x0))
(up (br 122
(br 118
(br 109
(br 154
(k 8 49 0x19b01041a831554fa9e934264cc38890ce16c428550660342fe389861f4a90c21442481d172355573826b417e12c65aaa2e4428470ea33d5f3026a45e9712f269cc28ab04713e28c3d8490da56d53017c4788910a20c3582d2a4a10ca1742784b05e014519f13826a4ce86130233c658770a21241481d1aaa6808606c2784505a1041d8390560940e81702202c02aaa61a766d41b43486709e1141a9d50a61041782d05618ca981756c4599917a654248cb3b2bc9d33926ccd79930a22fc5388f10e1fc2d83caae6040294d3826b4c68ab1321360f20f4c506a0c40284ec1b81510e10c189525fa011060bc3b84f0961245d865392704ce8cb0ba1441481d03233d5536a9c89505cca355d31)
(br 157
(k 6 37 0x630c3314549b710e20c2186f0b617602c038621d4318290be0bc2984d08a10c07805354e689110e1bc2d87734e68cd095b02e2f4309693522ac2e84b57cc38b928233c4a885)
(br 152
(k 6 29 0x19aa688332e614c18872d2504cc995326644bc87313e5c4798cb17e2942a89912e244458770e21a40451b42a83d0460640a80154cc5)
(br 98
(k 8 48 0xf29c95245c2186f02ae3c9ab076334a951cc781b31261cc19612b63cc2e84b05e05c028bf1565a4678bd13e1bc2782d052b69a133262c1575b4b38412c256c5e8a513e1c42784905e0b414a8e285531322445d42a8390620940a8415fcab8754e4d69972e23cc2d80b1222844786b06e064b799519a804ce96d0fa5a46785d0a213c2584905e0a5553921dc3284c81917a5d8ad8a713e55c4585b0960bc8f8cf176214208ab0922f43a85d0322e44c87709e1941a81500a5b4169461420be4b9d30a20b4b49e535233c3b86509e12414afa6146a8cb)
(k 9 50 0x186064048790e619c3181726d750921a42d83b06a0cc069635a4b391b0821c5029d1392704528970ee14c268312826dc4c8a91962fc5d86f12201fcb912e0ac06a8e5fcb98cf17e0445d80567c5580914e1cc258172c25ec388d530a47cad99309d19a0ec0c88519627c3b9670ea1c42f84f09611c1f82d04e07c0daa630c17a669672b646c658c30622fc4b8770e61942981101a0256930e1bc51842aaeb68618bf952354c34227dcf39e53c2754d299d31e60cbe97322e3cc4187d0ba16c278490620bc3fb3e6dcb086309605eca8cb36662cc296319e1bc5f8910ee2ec5189955411f02a17c3f87d0aa1ec318972a42782f00a12e0fc1c82f05206cbd3962146a89151c6786a8850fa18c2e851076af9b334262cc39852a632c5f8990ee1bc248a3534cc98d0754d291f0f20b4c99611061d43785508a28c2fd5f41246c4487b0b654d553ce3cc558851552ec5c952144e49bd34661c658910ca0bca0860c068ab106214fc89109a1140b8110020f23a952634b081d0a2504329a933ab68cf09e0d606c0680b2a62ac4385d09e12c178190560145f80ea8255c678bb0ea194ff9ed3a6744db9b1132254bd0518f214617c5589911e20c3f8630b60e418aaa60c7989110a0642fc5583114e25c1081901e5d9f100a724d499d32a33c658770ba1442784b05e0a4a0a9a12539)))))
(br 103
(k 9 58 0x17d11e1f43986d0d22842f434819022062a6a22cb08bd14a2840880c48d0f21942784b03204c08a766d4bab2245c18a1787f00e1b40c87914acf9cb23e1a55744287d0c9ff3826b4579a716a2ac2489caa626a98a2d3f2614a6871102504645690fa51a1b3465acb18d507e0341c45085d00a2443e8690ca1846a84307a07456826418821032054b513b272519b522e5bc6a83d28e69cd18bd172214c52ea824c698129a5040651e5410ad234bd8d50af51c38917022314ca98d2e23cd6d2d608c16cab83511e15c168a330a24c2e8250224e4870a11321f43880114a1b4348530ca18c3083d02e0da23c4287d0d219c1384708200c318610b212c6481321c5e80557d67059d3910647c2282714227c3185d0861a555015a9c9025184507a024b88c317f01a024229792d4b58d55b4f69d338a614c08ab02213b12604c2682b554398434e43c85106e1241496d062054b5366684c697d2e25acb08850ce11c2080b15a1942289caae824d199d322614c09790c25bc50969156534648bd0d218c6aabe6dc1421cc0c8092d49c9b736a69cd184f3122b45e9752de214b68d515627c3183d3148b817c198051420940488f1022643885309e05c2581308e06c0694601a61a1b3ca71ce09af35a69cd29a33126144196f2d62ac49887046074af8590a21141e8d517210c1f8114d4bf09f1aa21c2782d2c64ec798bf17628c2b8530762f6684c59870de20cad83f17222c4488710a1141e81f1aa1e4558b69ad10e1f43085507a0cc068aa8490565b5711aaa391a0890de03c2a8690a213c2683d06a0cc0d81702a29d6d54c088125472ae2cc0b853052664c596b2b627c2a84d0961f44286909e10c1682500a0860d4039426fcd09871466281758909276ce69bd3726a4d39a131a61cc08c914e2f45d8b311221c4284d05a0941181f03204531147534cd)
(br 101
(k 9 45 0x43ace5a84b83102603c4f97d0fa10e3545988508609cca8c92d258c068770c62e42e8648b90420644b8850ee1a42784304ea09812c21f5671fcb89171061761f49b3a26dcb580c585314f09cb38e4c4a993514e0141662744888906a1243486505a04c0696705e266629e136e64cc68990fa0cc08afe1321a4bd3ee76cea9d12e221c15c128710160145c44c95531a2245982f88760c9893e0ec3fa193fe69d353f67d4a085b0aa98a0dc1a81b02a1a44889911221c4089b67c4184d55b2e606d039eb38e6d4d996135a69cc98990525c49891b2ce2d4598a706e2940a8890c20444d859c7f504af28c5e96114e1ac1f82f05a63c0c8ab0d2684c298330220cb796922e2142e84901a324208d515a0aea68635b498a0f3a26dcd398d2e25ac4f8331321774ccd693117229c3184b0c917226c0a8690a20cc6a86f17a0f44085909a1140880555d350ab9751061842383f0760c4088bb04e05d392aa5c4a68d52de5acb49171922ac2684557c082034bb8aaaceb69a90d686cf68a72ae4c5079e53a2664b58a513e0cc14811504bf054c7f17e2ec438830162ccbe81115e11c189555b4c680d2be83ce89b7336664b896b2c646c5387d0c60cc168c51aa19ccd)
(br 156
(k 0 0 0x0)
(br 102
(br 121
(k 9 55 0x68448490760cc1782d0560a40f819022a69ad30e114f49ab0d6824ee9bd2ea1ec429d53461a4dd8a32ce16c5da666dcd39772e6154b88b916619c1e5692acb7a0f3ea724e29c337221c0980d16678cef9dd3460ecdb9a934e65cc094d1aa2543e84315223cb38890ce18c3085b0ae1542784d0660bc0781586c5551ad0061842483d072165693725f4bb84712a2ad129b73220ccb99cb3925bcaf3be6a41aaf61ac3485d05aa38a3ac604da665c462835026005d508d05a024418032a4e89612fe5dc3e96f2d658c5c8670b61540a81100aad9990c50ce0cc1684b0a613c124e284d624f59c337a2543482f0522ecee9a908a6dcda9a734661cb99471aa154648b91122143e8750c29b8c49610ba1442383b00a6ccd49a33425fcb484f1921e4089973020fc099772de58c6a8b912a7342487f05e0b4bd8b31121f43d84b0ea16c2a82728eab85843283d00a1743c8730de19c3184b0720c41581b0164681021e4ab8b5062aa8c901a2a4418450720a57b18a69cd18b92fcfa9e938a6e4db88909a0b41382503205c0981109b354439cd32661c4a8850b610d3b)
(br 62
(k 0 0 0x0)
(br 93
(k 6 43 0x1aca11360c4168830c60e46a8b22cc2080900228c4e89f0b60a4438550a20fc0f817022aa83b26646c538450420644294d36a61c3c96d0d22f45c9ad)
(br 163
(k 7 49 0xb496132a29c3084d23c3483301a10a2744a874fe9f13da7a4f39e53c6784e39a327622c3986505e0443a8353ea724dc93110e094a69b72ee5cc4e8950820b42bc1641a88701a1840f8ce548508921361ac1e9fb11267cb986509e12c0580139a56c8f8c513e22c3c82245389d0ea1a43283d0620a40a89247cb0ada07a5c41956111647c4dafa2548d1ad29a4ec348650c21542884d0021141e83b06a0b412817026044d5)
(br 155
(k 9 49 0x234aa9310c22f42a84d03e05c5a85313a22c408730d21041982f016004234d184d0223544a88b04a0c212c2383f05607c05a9a1a42991e74c168130ba83f06607c0c80d23cc53be1441d81b02a08d57c871525cc5a57b0d222c3f86f0be07c01957422794e79cd34a20cbe84d082aa8812ee5c5049eb37a6d4b988708a0a41920cc1681501a185555d419b1741a82502e045551aa3242684905a1142083905204c06ac62f430c0b9520ab30605c0180113627c438690be10c1980b5555f3ba6a4d18b912a2140ce0fd55106194228c517a2e46a89510a0a56134e3626a4d39732c24c43785f0a260c6a8850920bc168278d52ae21c4286705aafa9a2c2674bd98d02662cbb82f01a20c648bd02e2ac198a108a0e4139694066e4c18d53d6774de9a7346254428291729d8be94d1aa04c54ab65f854806c2497e214478951121a4a685b06620d7b3a60bc168130f617e2ac3a87b0b61542782902a6285fa7669c5fc2d81b00e00553172538208013067bcf59dd3a6714de9b534e2f45a82d0262a4538950c21341481f022024554b78d517a25422831056024c335261cb98b910e214af)
(k 9 42 0xaf84b07e0bc049770f605c3a8730c616c2482904e09400ac201941281902e014bf5ecc30221d42087b02e0fc098af15620c25829036998870b60b4afa0913e55cb08da09d2c20a49d9671065ac2a8890a2998790727d43a86109a0b4098112040685f8478870221e42d85903a5b41c88d00997e1a9eb32620d332be46c4495201a2ac2881d02e04c618d52da884b488309e0a460c6d05181b02e0140197e354508891061ec3a86f0aa0a53b23616c539660812fc4382d0262a48d82914e10c458830221ec2d85518acc85dd570a930d71055d9d1360e44f87b0ca16c1e82902600d7b09b03e0640a80106ac49ef01a5c4b191b11221c3a85509a0b531554d39a330e0492c22f4098830461ec2a85109605402a662bcee9bd34268cc385b2de1143395f2362e55b3526048f89510a19d2da60c248ab0a25ccd798d2d65a41681116907e0bc1681f01a0141caaa5f9db34e5843d84b262a684a9672b6324168a90b61442483d06e02c1d8350620ac148171460740d815007405801555894c553))))))
(k 8 58 0x17c9b0820b40688d13e1bc328570c1a9a1fc3886f0ce15c1396d3b6714d69a5332644c497718a2342e83106fc8d2bca689f01226c1e86d0bb294dc9792ea17422aaa2e403b0620ac1481d02e04c048034cd6d504bf23e1d408f2bcbf36a6a4d39a334266cca9873025e4b18ad10a1f43b8951221742d83b06a4ecaf94d28247c0bace65cab81ac59a7660cad8bb12625c2e8732666dc8b8af1565bcb989f0de7643065585d0a20ac028be5b42188b555069eb37a68cd08ad10a0a4bc8952fce69a732a584a089132661c3e87b0b615f0de16ca08295556730251c8f8770ea4e9532362242bc528690ca1842b82d00af5546d0e61849d0863c89f3022b4228332fce69b535269cd098d30e0c41781729a2eccc9952c20744a9d90b60148f859cc5136ba9531662245c94131261855))))))
(br 109
(br 156
(br 98
(k 9 42 0x37aba83d8cb17229c0c8850e6114d485309e0e40d8cf01a0da046c88cb17e2ec618730d613c1881b02a2747916e1dcc48ab2ca6956d42a7fcfc9d13926d4d893b14a27c4c8710b2344388450820bc16ada1d42a86d39a7e4f499502a244156b686d2750a9ff3ca764eb9d33a26dca98a50bf1761bc4b8850e615c2e84b05e0a4108190f21dc3884f01aba85903a694d893b092264b29b519459c538a502a2744c8910b61140294204582502e04407946274188850e21ac3281907a369952ea3cc688cb0aa594558cf08a0dc1681501a0022e8d316eaa83123697555434591352694cc8cf1a60faadac884b0920740d80d2ca4ec678cb16e2ec558a326a3443a97a744da9b1132f683185d0ae13c0c8490822940e8ab8152da3295915f15629c528910b61140e80528438813a0e47b08acd8f25544c9b532a27ddd02e93a05f81500a23c9d30c2f85506e0cc178f26bcba8d319e2ac1896502e27c228390022f4d482f55b2aa2143b8310022643c9426d59d)
(k 9 45 0x7a214ac8831ae21c0f815534d59a528e14410b723286d3b26c4c996541a7b4f09c92c26b4ce9852f255c9d8cf16e16451831092048819274ababe834db85f08a0dc198010a5535009d5072044de99d2ca1dc188171ee33c5d8a308312e30c2782d0560145f87717629c4385108e084b73920bf0720b41482103e06c0c815534d304085109e0ac3580b0960e41381930c2b8490860c41481702236aaa6a4268b6b2205380109a05407adab1935052074e584e8870aa14c0e83705a09c0d81101e02c5f9866c49d84f1910aa13c0780b108ada408258552fe0bc528232be35c4e82b0360145f8950d655c9aa2d3921d4278491a4d8851a9a32221c0985f09a0cc1682914e09c0588306d47c358491ae0147b276328d116e1916345182b1ae32cab89d122a99ad1321641593c2af9812c6b3a2d3e672ce288309e3c264cc887531e264c29732b63dc678b714a20c3781b1228f8a318d0b608c022a685506205c008690860a40e8992b655c6785d0b206c5bace29448af64ec4e8d493b10e18cab8bf152294448830ea0c43294d4d4539420a32fe46c6598b3064ec9a8d714a1bc279b10d61241c82300a004688ca6346782b0362fc5b899122d28ab1ab05608c028ab2a635c658551323445f8a508ab2817cb743a86d0a9ff3fa7c4f29d93a6744db9a10de6646b85b09233c538670c61140b80536270c5595312a0344c8489a6284ab93b14aa097a27c3c8bd85eb3a6c4b182eb5a14620c678cb15629c4c84504624436b0a71ce09b532a624798d117627c428790ee1d4398570a210457c1742f84b17627467ab659c53833c40b3e46ced8bb14eb19b52fe04d88b0ee1942c83f05e0dc1a82d1b44286107a0cc0980d30a16c22841046a08d3062004549911963c8c8aaeb684e86544387700a19c00ab6bc9c136a6b4658453266045b8ab14e2644a8174d4b9))
(br 154
(k 9 37 0x1162841d80d37e1f4d29973321a42297d0d529a2fc678c90722f4508870a2af9cf0c20daac9873025946546782f0523dc7980f16e2ac448870b612c168c92aa1a4bf9655b432c5e8b114218454b1a254988b914e1366cc2582306b03605409986624af8b912a56c26c438b912a19c0d95b2b230c4495f09211416b8614e0f41d83305a064068fe7bce086987f0465ec5b87713a254358670b614c0d94d03e6558d30ea99711d71723542781d19277c3a89f0ee15c2582303e2744a89110a1ec3c85108a5341895f46a84529a33c538a31122141c86d17d1e44399523c28c27c548450620b57d314f88674438770c214c2884507e0b4088055f4d70ad84f05a0a57d1aa225cd43e7e4c6862992b686744285505e0b40cab60fa549a314e564c681d13a144c095f1aa2557f17d284314354278064c525d029f13d26346b88b0ce0d4168251fc318730de0241e80f0ae1c41782b1221b40693b04101a6a97e33a508cb0ea4e97108a0e403e4ecaf98322e09c5089b0da0349d2a41740e8111f4438830aa0cc5b4c929a79444aaa16d324479d93061f4f289912a284f70bd05181f03a0540880d5cd4d3421912f5712aa314c489d4c557)
(br 157
(k 9 47 0x7655ceb9d139260cd498b1aa19c1c8bf1762944e87912a244448812821b418ccd57cfb9e93a273ce59b735265ce39830a2344528991221dc2680d1690da1341d82d0560840f80b1922943b8711321a41c98a2fc1f89d3de754ac9c931e1e44094156cd78a93262ac53836216c13825106ab87d2825957d584091585576345f5850be8030f22543886d0aa0e40f8a32fe7e4f89c73826fcd098331e5e45083355ca385f1762ac54891112bd864c538a50ee05c3e8a105e20c3185d0b6154258232b60246441b831022c49410c25957d061afaca85d8836341758540a7e4fb9f13ae65caf8d5192254488890da0e5630bb0c19471921443b8c312a13d572d20e45d8b9584e69ab1228d8284b399a254a08391920b4d88a5132244448770d217c5187131a724d599932a62cc291b17e2ec198a913a9888506293a5944488510217c2783331a3546483906e05c13ccd01babe4198308a07c0b73543b84705e0743788319a0c40b8a10223258d2ca0ccad8c50ba1541c8d78f71e60c4678c9132214418130760e41982f022cf85f08a0dc59c3585d06e60c2a8fa5046345080f1021d4148a713619c2683f0f217c2e84506e3157d0a706e0a41381b2be80cd588533e60cb391b19e1cc19af67dd6310e05185110a27c4d8690aa10c138490da134c50830da549311ee284438810ea4e8af8850c613c258cf0666683908502e648450c50a20f41a8331aa3e94155c2f606c048c50820d41782d00e2dccd5a555)
(br 152
(k 9 61 0x710f236245c658c31561842b99d13e1e4398650a21341882d504b29b95f4ab9f73e2744e48c91522544483902dea39f33a26bcd18bb0ce17cd312a674b288703080d2855742e714b98b115629c528830fa0c4bd45a62cc09a531e45c6b9892fe3cc4f8790e615c2884900a0bd5a4b88951020c40f9633ee74c169c535e684d59810365bce896710e16c6798900a08f30c3d81134ccd0e206a5bcd298116e2ac5289f136254a91961dd751460d6ad233ca08a513225c488770e21a42984551d5531a6148d82aa34c4385309a20c3596f14e0d4cd31a614c097f2ae51c1f8311522941c8951221dc3886908e11408b1201197a1842484107e09c0aaca4c9a73425e4a0aa66541bc7b83b1062acd8820dc15bc459cd32a614bc9411962fc5289912221c3b87109a28c2de58c8b8ab1061541a82317e6497d3063cc4f8b13122241f5554367d4f99ed3a647c6b88b10e1bc6581bc4183b06207c0dac62a61841d81f5bc192bd8b11962244386b0c21141d81f55ccd39a548cf05e01412e28c0ab126545f8870be1641f8ab13e1841c854ca12f4b73de7142a65f4298515bc0ca12c0d80f1021b4358531861141c8170560242f97a0a41081300e004508a92f2b39cb33a0aea385e98930618cb28f71e625c2b87312a144268490820e40f94105aab99514e1dc3883c85f12a1ccd39471521346187b0a211c1b82b8a147cbd8f312e649a6a68ba87b02e6ecc9ac663cc197906215cbf91f0a61442482703630c1f83915629c4f89b0ea1040a82f65e9421e43a85f07e0f41c831022b495351d079f53d2784e89c93726cccc98b30a46c658b714a28c3b87113a2643784315314aaa8c91225942a44c8971221dc38851086ab99517e2ecc5)
(br 198
(k 0 0 0x0)
(br 163
(br 166
(k 9 41 0x550da0156910a1e43280f02dc4380d11e22c338550820fc0c8f65e84d88710a11c158070e61ac3383b06a46c2a841066034048168250320044d80d0ce1cc1d83302e05403986649d739627ce88f31562fe588508590aa0fc1c815624a93525642d2b69552c27dce79c935e6a41b5633ba56cab99b0be9022f44a97b32a5542b81b05f07a559891fcdb91b1a20b4156b68c4aaa5ece88952ce584a90890f60b42a82b15216c40839062014aaa053ba73cd496722e33c438c309e0440196e6687755c4f973142554798631223442f9b10fa06c6a89505259cb082f16e2ac528993a231e8d9f1352794db84b09207f02a54b12674ac8850ee1742884f2d24b8aa86b07e0ec058050ee0e41982f04e030ca15a4bd3ba16c309d139a264428790ee1c43385107229c2f43b8730ba1141c82500219cd109a0fc8f1927fce195b0bd1fc798ab0d101a0245483f1222143984b0860a40f81d03605c0a8ae75ce58aa84107a1e46483305a0a4d536e0a71361c44086b09e074c339e2145483d3966bce495b1aa2ac4c8670c613425a3e33cd3)
(br 182
(k 9 43 0x17417c5480b0e20ac0c80560445b3e063162bd8aa96709b68d9f2c20c223c4284507e5640d9672a620c33bde0791b4c3096b78d70b904e08c0d80d01602408301e0359f33459c6988b0c20343895213c588770e68da153ee73ce49bf2e6584a99411e633c538670c612c0baea56c4b845c5489d07e22c20835026034428610b611c2183d0760e41982f0d60b40780b19718625c2782f0560143b8570860b43583d0760cc07aea59cad97d2366ed9f42a5cc539f730258439ac686c8f82ac1181b05a3240a91b19e194318430660bc0f81712204cd32e4108da884dd9a534203cbe9732ce56c6b8b71621841e8390121c108607c0b81501e2dcd30be59c8d9731ae2c4be8cf0a6324538830720b4bd32a1560f41582516214c2185f05a68917041a3e0bc098a7056014648c30722ac3d84104606c0b8370d61542281f03a03c058031731920d43182f04a02a1e4b98f319e1ec318610aa0f59d1b4be8c51ae1122c95532a6241980d01258c68967335690b097a0a22040293a04281710e4d9a62744f87b0720e65484785b25cbf9161a6d48458f232430c029a32e254c348450720ac428610e26a4649611aa13a5e8ea0da13c3303d8c30261ac0e80f016c88b8822b2e18c2b81b2ea4197b3ce674e5a2d2de204049550c79a65ed7d2fe45c1c85c87b01a214008b103e64835ca919e2242884b0720bc1480b1e434cd533557)
(k 9 46 0x8f8698ab13e2144d84f1aa194298250422f2698c91621840f97a2ac4f8851061e42d8550a20cc0480567cab98f2363cc479713120aab395316758c18ad225ce59af3525bca081fc628c30a2254308050ba024ab99a5048b8315840aa0c41782703604403805006cf8b4ac2504e69cb3767b8a508109a0cc0880113e2542987d01222c358250ca0641a88503654c1c8050d2548770e21c12b66f4209b509e6ac299a53260d4bc96f23629c418790ee0cd2e5610e2b49573765fc558ab9671ae2dc8d97f2f26442a96f1620ac558a500a2843c87722e34438b5219d5a43c8810ee1d43889d132135591570ba134b883f1ae20c0e8b70f614c3f9c135e64cb9967132504548a50ee1c44ea3e08fad2bfa2d44687507a0b41272ce39af3067543b85334a63c798a92be2be18426af227c41b3e19a1142083d05223c0d823d675a45384d5ed7d0b883514e27c208255a5029f53d2744d19c136a6bcd49791562a4268970a60143a8991670be5a4da993062624bc96f2b254c2989907268c02ac22943b94165448811e0b40d8a15bc2a84d12e22c1a9570ea4ea1b41a7ccf89e53a635cba95b1a6244438810ce17c1b833062044689712d2504678831920e40b86ec2a84707e02d7b08b1062042b83f06e02cca81b0ca6f4c797d13a1fc6784f136cf96123e3cc6b80d889012285692b6089654798d719e2142582f55c6a99a11555)))
(k 9 46 0x771721852b619c5c8890b213c2683f05a04cd283d3ee7cc7b8953aa71cc88692c25e9a620c3282d25f42683953434ace30caa8d32e6714e398f2e25956d13e1862d220c328630961144a83902eb798314a1cc4f8971021fc3e9362ac538a684a98f00a34c34863d4d12a20c348650c214c2482d2f5692e2554e88cb37e6bcc88a513a1f5530b12a6324558a713e254428650c20e59906b5692aa35c3b8cb0ca2744084d07ab69673b6764eb9d33a2644e59b936e6c4d29a333e674cc9730fa124b28a514225c4c97d22e255930970d61342587900e2e43384505a264b28d70d20fc0f95b0ca274558a713e20c3e95314ac381341720e41181702a015695b5673325f4b287d32e73ce59c934a674c188314aba9dd04196e554648c30f2194308450720b420514a1f4166d4d49652b6554678c918617c228392e2b684d84b81b0325b8670960b4f70911aa6643786900e2fa5b4d59651862543781300e56cb097a0e4d3167136244d299330632c3c8c914e194049551731aa004648cf196554048bd036b68c31752da20c259172aa6bcb981714a36baa54c59c62cb380d1ae0f4168a163ccc9712b65f50d9f32e620c8b8c90fa1942187f03605c0a85b8d333d0a9651961cd6958c67cb181b02e054038c312e2444497a2e411f26c298350620bc0d81301a5eac21bce39c50e2104ad82314e554f899531215c4285109b092554798c910a1e43b8730e218c3085b0ae144208350660bc16823026034d534ced9af2e645c6b8cb072294418a313e194278b113a1f557)))))))
(br 107
(br 156
(br 94
(k 8 26 0x55c16a132ad90e03c578a91426ec478afb1616e2bd1b2c64cd67197644e39354227346288300e06b57cb081b03203c2bc1281901ab39532fe5ccb18b3142794a687d04693a1b4098cf1961141c83104a0640880900a0045dab60d621c0c85d0860ec0294706a095332aeac84a811243b5aea973166356b696515e16a2a4479410d614c658c307e26c4ab3e1b4338631610122ec598af12e09c0c80d634038a38450ba1341d81901e03404ab24cc62aea1264cc264d11422543780509612418843032044c32820bc698b512603c2e81356c478a69570ba5dcb98c51a22d4a09350c62bc998830be0b40980d7046781a45480f56c4e88f0a60c41181f6acbf04895915e2a44384b08e0b41081f0360640b97662cf7)
(k 9 44 0xc30a317e0dc4d86f0ca0f41782903e0556d30c3e86309a1141681b05d91b0c60e4188010c30f616c2994660c48ada1146987d09a0f4d128e2bc4a91a714c2979086044062618290de57cab87f0c61542283d06e0b40d81902e044692ea54c4180aaad91a2ec388590860940b8130221a44886309a2bc4d88f1061fc3e8792a4658318a908614c1782503e46c4789b12e1fc3e87b0aa12c2281902e04c0884127cd083455b1061f44b87b0ee1a43385b06e1542987f0a2114138250460740b8ba13a4c8518af0a208c4386302e0443e8830fe174a996e08f2344c89703a2443b85b0f21542284304a05c0994209108d344c28693ca714d39612a619c2a88910e20c3b83d0f21bc11ab62ecc69ad342114ba9631ee57ca38b30962840c89911e14c2899e604a088d87f0f21dc268430321740fe3687b0ee1642783f0062b6ad98b09664cc39732ca1241083928e2ec4488735a1145496123e2ccc32344883d04a2dce298530216728c5d35e60c698cb1361c9234b09df386704da9b335e6b4548653266045b8b311e14c2180f15b62c659e6b69d32a62644a87d0451662a42a8013ca714dc9b536669cd1987106054c29812f25cc8f85912a5d4b68f11962843284307a0940c95702e04c08b1a684b5))
(br 153
(br 154
(k 7 44 0xba4eafa844f2aaa2cd029d338a6acd28910c20d46a86735a6a4d19a130e3c46588710205c088bd0fa1d42a8b11121640aead84b5347b9a712a17a10c4dab26d4d99812ee0ee0bc1682502e174ad8430ab9624d9e72fe2ecdc9a10b61460e44785d0a224cf719660cc88c29792ee15c5d893196ac9ad09104a075550ab9db37a6ccd197722e2fdbf0256a4d55b45fd53)
(k 9 57 0x5dbaad195330a664534c29772d63dc478532ce51c5d8b313217c5a80532e2849889d112132325552a40f35aca91426b4ce9912d25045d8b309a07c4c8930fe1c555162164d598736a6a4d39a33423c44ab122442bd4d0ba3550ea1141e824f79e93be5dc648bd1121f43c86128e4684d83344b87f0ce10d55136c48bd12a225c105d403936bf8d513221c418630522fd09a114066f41680345a7a4e59b734e64c788bd2fa224c18770d61041a833026034d598b15e5dc5d8d12ce1cdb304d84b09207d552b6674c096917605c6a8590525f4788b12827ecef9b330e5dc4a8bd122d2a0b2b20bc564578d51922fc5d8a312219d22e1940a9a5234988cb132134548750d21542182503204c1590360548d30cec9c332a54c5a81d1221f42d82513e1dc799311961fc378550d2134a38a91324e97502e04459c8b81533464aaa68c7898a0245bf282b389317664cb989f08e26c4488332e1dc3aaaa6d4d59a9346684c08532c2534bc95328e3c42d8550860ab84354cf39ad3561d4c58393120bc618911ee1cc2d97d1e62fc5989333a4f91741673ce39b334a614c19731a219c1a967176504554af34661cc0905835196a69476bc04fab6c396b1a2a68c50fe1841d95511e1750da14d552d66a4d19a11ee65c5e8750b261cc29812f23c4218cb162b385aca6891554659e93c677c668690a26cc4d85338e714da9a90f21d4d19a1326604788b10b261cb995917aab9771ad51d9f1751922243098330245c578472ee584788291622f43986d0c604080126c1397539a64cbb8c50d217c098030a60cc5195506a0940699a59c7baa66941642d42982704a5e8a93125840da8e6acc39730cb0e61e43a86907619c3185106a0ac0f98705205c7bad634426cbb5fd6d))
(br 154
(k 8 42 0x21c3987504e33c4d83cd7d192564a98d5122224289cb32e16620c388630a206c0c81702a03c068b619f11a1ec2d98d1aa28c2f46a9ee4d85366c67ada15f0c611c6b0b60ac0980b5cce785f45488100ab68d30fa104cb3ca74c4a8e18bd04e08cbf84e91a774029d338a5c4b283904a04c6483105a0bc1481901628c289a91a626c6b0ce10c0897f3fe7cced9cb34665c4a8a12fc2584e96d1a62244387d0b21242a8231cc0c21542c9466798f56c1d4b98910fe1a43085d0863145e9e13aa73cd084f13a32d31)
(br 152
(k 8 46 0x16e0e40d8cf06a05c8b8373366bc239ab31e60cc09731ee3c44185f02e33c4b8890f2164128c32ed4d4162042981307932c369472f23143996b58cf78af32a14d176614bf9772d2664488c513a1a430ac6aa8a30c499a644bc9772e251ca08690e21e43a8471ee312b48890c234d533a268cce8358290f61a65947b8911e62c45189f13a20c3a8712a614c2580b29a16a28c488830fe1d4368630ba1642a83f0720c40b8110163358938e6dcbb9732ce17c208350660bc1680d00acd84f18932c678c555c1c46987908e0944e8890c22dc54887106124162c49852a632c2d89f1061dcbc9551e21e42f8c911218c2ca9a2bd1b)
(br 198
(k 0 0 0x0)
(br 166
(k 8 51 0x18611e27c0d8153522bcec8473a625420b3e86d0aa033fe75c4c9bf1062ae09f26c2c4136b197d0be0d4bd5a56d082cd84196e6ace88f319e32a60cbe80d2c2564aa91705a3546885115e1bc3184b0e6ad9731541a8211420c4598870ce6dcd78772b6134229a932a144068953061044c9651e632c578710c60e40a8b3b7a62caa8f117e1cc169ad01eace3dc5f8012d65944d9551e220c398710960b4a9aea6c50a9d138a47c23c20839032ab89f504518618d30c61741382119e14c438011521b42f85b07206c0a81b48115233c1c83102a6b4cd2c23dc2542684b00e3dc4f86b0ce1942283505e5b4a98f304e034578d32c2554678cb0be0b4149ad0b60e410815002a08578710b23dc798b30ba24c4385308e0e4679a259451b126143e95f)
(br 163
(br 141
(k 8 38 0xa98810c21143346487f0ee16c1a82310e27c228c50e22743a8532b26244c8395845ea0b40a7cc3b8333e275cc884d2f20e418813022b49af3263c4c19530e63540f81b12a334648890fa16c0b97f2b2b386ab2a24417513a18c688c50ea5645786f12e6ac8f3820e4488b18d10d2014668610ea1942d847072044a981aac25fc0b8920ce892be95306207c0b96314c34c0ded69530b6164269363445d2f45a58932a17c2f4b088904a674c09772b600ca99170c23441c8a90e612c198d313e16c2381b02e618114b130234c488890c67a43085b08e0fc1c81b1c4564239690ae06cb70b10be16c2c84707e0e40d815eb385f0ba16c2b85509a1142183b0720d41682b03e05c088da3c8cd3556d0b51021a4128170ba10c0c8a92fa244318b719f0961bc3486307a0ec0a835334ab9cf13a26555)
(k 9 50 0xbf9aa5840197d33a65cca99111e284c49531061f463cbfa1d08a5850ba0332a2d4409e53b6764e99b133e64cc19411421f428aae14212c1f8310360057939226402d68d6d31e504209d31a62843e83f0362e83f2b23241e87b2fa855019f93ca764e99b91860d45a841362624bf97322e3cc3e8770961cc1981f1e2144388570220435b425861344508795a420434863082015951522655b3ae744092cd85d05e1c42985109a12c149ad45a885079f33de794f09d905a734bc97719e2443b8730be1041a81300615e689732c223c1520bc0999aab9dd35e57ca089908aaa89505781f01eb39530ea917106565ad2b654c9b1e623c2782a42583702a01c02aa620c3885b33e56c35a2d3de77cbc95f1e63c4678770820d417aae5dcb9aea07bb1e30c548a11321fc3e8630c216c0f80f23cad87715908203c4e807142244168830f20f4548610ba16c1f8950fe0bd5a4ca83d072254508550866244186515226430859002704c09772e6324379571e23444885f0820d41982f05a05c06b3672ca987737664c6787347cafac62e263c794208a12fa86d029d93a66a4b097508a3d99702712cf69e93ba744e597713a1e45489912ad58b7))
(k 8 33 0x11417a144b50ea1cc338631aa17c1c86105795b2fa5e847c7f1e633c398bf1862cc5784b326c28ba8791aa2bc2a9e90c2784d197d2ee0f41c89a85478ad25542f43085b08e0f40d80d0be4e96b0c48d558cd69771461a4069912e246ada2faab9d136e5944a8410991920bc5085f12e24c378890c21141487f0ce1d4348af0c6254238430820940c81702604465cb49f73e67c4299c13ae6b4d385b0222fa244178890c617c2d83105206c5081158c0eab4ada6e4a984497d1922bc2daea32cbd38a04a96a469e66987d176204b28d31922cc3986f0be0d41781b026b18cb0b621ca98a30166fcf79d13465dc3a87b23e674aa8af13e714b7))))))))
(br 106
(br 154
(br 153
(k 8 33 0x13b0fa32c098b90f61bc318232ee54cab82bc5689f0ae1141a829166a68930161bc2e831078aaeac8b95b435a5bc3980b2da32c5986f3ca18c0997b0796fcac97e1f4a999309212213c0d819132144398650a65f8f31962944784b22c078c90221f4c9a093d227c4995e13a234d89891e62cc0e8910a20ac9d81713e0ecb595b22e2944981107a04f0024593b2b27ece49bb19264c61a293d620c8b8890b61259f4121f4bb0f60a55502fe044bf6fc9d829554c08930f65dc5e8f11722b42a98760c5645f88f0fa69cd29626ac4a81925fad62b20840b81155cdb9b335a6acd39a3342154788952ee54c5889912e1f4f7)
(k 9 66 0x4a9591e62ec578850e215c2985108a0b797ecf849016564a991713e25c4a8890f61c43383b072a686f55b19f0b917a2243b85b0aa1442482d04e07c0e89d2ca1ec3284f64516a1b3260e4188111620c302a17ccc96f0c60a40e9892cac8a1f4027fcf69db36a5fcaf84902e7b8598cb0362c44f8830e613c1682502e04dcd4421c40c86999245c34c61a1d22e324398710720b4bf8b33c55735a14cbc8b71562ae184288391ee62c5caa660d6d2766940290de19c31813016c59c708a1ee2c45686304e06c8b0920a40e81762c35a2142a844f98953c2134c28850c25642f84503e1f4798c915683cf69e339271c4184104204c06a9a57d069df2ee1dc382478ad14a2740f81b0ba2143886b0ce194318510921141481d02e5da1307f6acab8a6ab63156f3ba6ecda89f0b75eca993b34e45c5ca6e01e2bc3985109211c009530264cf6fc3e8770a2004bf84908e10c07af60245b83d059022489af05216e03c058c907a5dc6787d03605c009533dcd58b595b6c42bcbb95b0a60c40b80f1921fc108f308233c1496b18a5ccb280116e0916fc2b6a6916114d998535e694c199932e5dcb28311e63142e97e6ad9f22e2cc0820570e60640980d6fc65a0b3ce18c269e13be60c798b309e0ac1097b0630f30c61041e8196340780930626d3b42e5b49d1925f81112e34cf79eb3ca64c4487d0ee16c2482904eab84d8458bb11e1942b8830ce18c1680d0ba14c2884d08606c5584708a1040482103e05c088052fc798b310a1cc3084f066005a6bc4784f10a1cc1e85d0a2ce97e4e95f1e6034b596519e32c64839062c888b1121f43b8710ca16c1b817022014698450860cc14827032ab97b3268b4d59732a634a5b42283d2a60e402ab245c790f6aa893))
(br 153
(br 182
(k 9 42 0x234328610b2224ad82503604c6d1722f411611a2b4910e60b41081917256cbc8c916226cbb8131770123597e51c0895e3446d1861341681919203c3d8750ca12c249a522e0a4bc94732a64c3f81731261cc29752c21140a80515a2f45c8b113e044c51470de0842581d03205c0886b1364b82b80b24894112e1844285109a0b40daaa31a144d13d6654bc8292fd069a13aa614bb8bd15a584565470aa334589812a668cc393a0ad0222f49f12e624b98572821241681b02a788568170220045e8cd0261a26cc1a80303e114ba87930a6045c8b115a504668292ee5f97607f2f4ee9b505a27cd59a92c23241d84f9ab352654b091719230c41aa6564ab9a517218504a2747f2c245c6186511220c2186b0b6025410ad162224418650820940a8bb022389832d61e2628332aa1e22ec2b8331925d4308b30862bc4b87b6646899609d15e1fc1989f09a11c218350560942289b02eaa8b11722444786f2c255c458890f61d43485b022154258e085706a154188115341bd5928e334f302d83501e1b43281f02a034bd8750aa12c248ad0ae20cbb83117223ca091a76cca98f3021145887b02e0dc08f0d6094118630a60bc0b9165f95e60c098468b92ee584ac94130a604bc9751922c44b81312623c448830f61bc2d95604430c9b34654cf7)
(k 9 47 0x1663c4588932b632c5285d0aa664c295304a87e2ac4c8690ce10c2f85509a1241a82b05206c0a83348f1662944484d07619a2cc1d8a50361342481d02a4ed550b61541489f30c2b9a333220c2e8ad03d80b5642b41481d15b03a06c0b81517a0f4c313a62426845334d28a50ba6649b1222c40b5a7645c268af32a4697926e14c2181119a05c22aaa19a4ec3883906e0ed610bb03a2440d81515eb38ad2b62aaac8b12fc0318990a61342382d234bf0ae12c1f831534ac9970f65e40193b28e69cd29531e21547f057a9a6342d84b2b24eca98bd15a15478b0a0292fc4d80312a754e29b534a61cc29810a6044c1979132154ac96134e68cc99672a6344588830fa1ec789ee6a57b1722fe1f41922957b07a0940eaaa1bc096bd95315e32c4b8b112622c3e86f56cd4961302ba9ef2ee0bc09812e1fc52b3a24c378690c61742984d06e0940281e91a0b4288490420642181500e1e45903985102602c1193a244d141a5e43484d0c488f0860b42884904ace8850fe0f41c8370660c46d03d5a4bf0fa32c3061ec2d8530263cc12805674bc9610fa32c4f86909a104caab2764baaaa794ea9b535269cd19872ee54c788c902e044228bd1621d43285506a2e4c5))
(br 155
(k 9 58 0x2d23245d8850f21dc388570a208c448150c517e2ec118890e218c2b8536b4c58075a335a88cf69d139266cc19812c255c648770e20f4108555641a65ea825557542a7d4f49e73c6784e39c13666c49d8a513a2644888d0ea0d45bc0d9c33a2734129b932e16c5286f05e57d9d1121dc3281902eaa959346504c49872c656c8b81117224c5686909a104ea9f53025cc289611222143a87108a0a4068488890ee1d42b85109a1242283905605c089692ea25c4987115a58cd1b5a6a40542c97a1c12344484d0820944e9a73025cc2281117a2b58d1e21f42a8da0bf0ee074d98292744b81534a644348650c209cc783300662c2e821096564b78430720dc188c915622c378c52d256ca988528e45c7984715e2dc3a84502e044d10ce8930f603c2986f1865048b9af15e2143a8472f62dc4f93a744d49893023242a83915ac2867cc317e83cf68850c61841982d03e2ec3e88330e504b984b06682109e18c2d84d08a05c079362bcff9951a21f43b86105a61c61cf78173365d94716e5fd6f0c31921f4328bd0f6565753d276cdb830dd50aa99d05a0440388515ab498708a62cb985505209c5e9d1396104d799b31a04c3487f39e724c49531620c4cd09a2dcba95b132bd9dd0c30de18c2782f2a6ab8f3004c7b8850c61442582d02e03c1495908f6b58b306b7a0b3ae24cea9a72a68850aa1341e834f99ed3d277ced9c936a584a387b0ee17c0f8a387b0ee1340f8170120af0660b41581f02e0246b5bcb09ed3966d4149a30a6d581b2b66ec0a2b499509a614a982d0f61dc318334c583103eb496135e6342d85730e134c28770e21041e8d6264c195b5ec17a1842884107a0bc1582162c3b88b0f617c0e81b5d4ee86757b55c15613c1782703e0046d09a0245b89311254d5534d4d)
(br 157
(k 9 57 0xa518a2c44487955ce59bb3726acd28ab12610c35e034448830d21842e81d0492fd9911626c3481d0421742d82503203c3c83d164fc9eb10a1f43b93a6dcbc9651921941b8330620a41381702207a07cc483505e0a40987d02266a2b3d264ca38430b384d0620a40f81902604402af6314c4ad26e4229610ea1441b5ad41206d04a17c0a99b31e25c429830365f97f2f25dcb294719e1246488b1121ec3b8690ca16c218370660c41482702e0bb2356942e844ee9b90ea62c29845072044d1026c1282102630c1e8ab30627c2182916e264448850b60ac3d87509a4e8035eced9cd3de6ecb489306625c164bb0221f43b86308a8d94155431455c68835022b4861172144f49b930e6a4bb96128e504388450f2ad82744c89511e2143b8750aa244288450720dc1983102e0457b6141362243b80b10618c268490861041682b04e0840d85989911219c0d84902a5d83b88b04a1d40e85108609c0d81908d09210c1582904e0840d8da1018632fc4b88904a1ec2d81f2b20a40d87757cbf83180b0124d846966884dd88b16e10d8d0af9a21a43385d1122dc5987f09a1122c89905206c3b8750c210cacb9a4e84502e0441ee0a40a80b006c686d06622c428750c2174598791f4db819e3cc1e83906a0a405809664590f20cc0e817026044cd554fb9b535261cad9472823c45c8b112a1545eac6754d38ad)
(br 198
(k 0 0 0x0)
(br 163
(br 104
(k 6 28 0x1c46b32663cc49832fe5dcb09171922e4088b70d205c4b8570a20042480512a1741c89104e8950223245c85504a2c57b12e24c3984b0de114138013dc7991b)
(br 166
(k 8 44 0x1acad132244428830e2194308590a61442087d07a0dc1882f05a04c0688f0af1222241081d02e0042bc2883d05a07c0e91646cf79610ca2644287d0e6b398304795aba9cb30247c5a4c09610563c44284d08a10414ab2b49b10fa10c1898135e6a4b99612362bc3d81101e02c3483515615c2880908a0dc1681d0263244698923e668da8b5109e53b2684ad8b716201408d0ca1341582103204c08ada3c50ea053fe7bcf29e33b25cc0d9ee75ce99b73626048d87d07a0344c87bace6a4d18832b647c8b80caf883104206409912668679625e99516901eaf663c458a502225c4982d08a104c48312ea1c40e8651222143e84d0531662944c87d0ca1341999275cb08b107e3cd6716712219c30843082bf8bdae6734e59572b615e23c428830fa1c43085709e11c2282d47c95)
(k 9 61 0x16169478b5a774628d694110a1640ab3a1540298906d7543b81bc3484503a2c44d8931061cc2183305a2547b8f11121f43083d04205402ad2154e69cb392714d79a9306604b795713e47c558412b4388096b39632c254cab94123e27c2c82113a20c288450860b40a89108b092114188270161d4b38210ca7b8159832e6564a99170be33c0e89f11a1a41899a65cbb8c908204c06808f335690d60b5ad0335ad5a41598f2f25dcb991f19e1c4308412aeda9750ca1642aaf633e2440680b2f6e58714c19172ae244328595ec3085d0aa1041ab7601b5ec3085f0b215c288530860dc1782902602c018698cf0ee1d42c8135a4e59af3063c4bb87323e11aab94115e624b08657543343980f3463cc4e89712613c3886509a1048f80d6acf795f1bb0493dcaf9171e62e448851116092234cd3ba104ba9af23e5585789d05a6042a8390323c4389a938e16c1f81f16908a0fc1c83105a07c0c80d6b40a8cd0ba5d4e699707605caf9ab31221439865086074359630de55c488830c28d95b1b406730c6996102e04c558453343088315e834e082d13a5e4a08c515a25c088f10a624c488358cd0761fc298450620b4088011a61945789d28233c3a81b1792e4b09590260d31942e81113a5047884b23caf9ee08333cb12f56d0d29890ba014a08610b214c1e83104a4ab2a2944c81364488d0c301caf0de0342b8510760d41682b02a0244e9ef3ae60d0fa1b4027ecf98273a60f4489732c2134a983f03e3340c8891e60444287d02e1cc2eace57c528990c207440a034eb9bb0ba0744b9832e61c430859012b495339e294fe9d1396584af8111321f41eab2624bc86684d0261fc1d84911220c3e8610820f41a83305e0b40e81701a7b9dd08a18aba95b28255c8f8651b555)))
(k 9 43 0x69b3e12422825032624498b114a1e43885b0b215c2a83905a312e0a1508647ce59c735e55c558832e67344f8652b65acaa8cb0b3b62c287d53459cad8cf0622bc658930326947887d2a614ce099532245c598ab13e20cba8b1312554798770e61c42b8c914a2141c8790cade8369751721742197305a154148b114a27c4189b01a0b3b62a685d0760d41080d6145588d0fa5685acd49953222bc5d8772ee264499833825541face734e398523e56cec9af2e645c5889f10614c0486142082d052a6b126acd28ab14a1f59d38a27424c3786301660cb083b22e2243b8670be07c2a95311a654ea9b535e1ec598bb0b623c2784b18502aab6095693222244e9c936a3cc5988d0ca12ce0817c1b82103e06403ad2a9a1535e5dd67055821032054098b1136a9b2661c112175675d4ee96b2ca55417e67d10a1b40e6bcc99872e65ac0d8832a6234328111e230c3d85b00a154108b308f3dcbd42a7f4ca9652c2554798c910a1cc2883958d6d)))))))
(br 105
(br 121
(k 9 50 0x12a12e2bccc9550d62842ec4884b00e5f4228291965686f0ad12a0dc0f8870b2144188192da584b52ee5ad6738e714d282044887f06a21c3984b0c61b4308a709a104148012340841a8cb04a2dc5384703605c048071652d56d40e254088358a712e10c1781b01e0344a86302e569d12ae75ca69312fd411521766698f2f2564348d118a2ac096bd86105600cc18af0d156cab8a701841c875036bd91a1342581908e09c558953de88d009f53da74ce89c135e55c5386f13225c3b8710a6564bc9611262444386b0d20ac0b94126c45a8e056c068d1234128b71521940cafa1a41497e006c8d192aaade7a4da82b16e22c2798926258cee9b735269cc39811722b4268a90a2114a399a25446b162ec218a70362143886505617c268111a202f8330620a4cd5bd5541a7b4d085b30a504c3a0b3d67a4ef9dd2c276cea9c53766d4c095926225c4987b0c656c1ba9a75c3b85f98f15221c3b8610b60bc0488b28e1cc3584f08e56cb785334aba85f80b55c48a6e2f669cd29930a2634c59873025ac988cb12e0ac438810c23245d8b715623c3a8670b6154278492b2614bc8af29a24c458890f61dd3501fca0ada86cfd9d93a6714da8a702e096ab9b70225f9b330209c5b8751160aa3c9470b616aba98704a2ac4a93715513624c2488b0fe1dc34815634f29d73425645085fa9a32d39)
(br 103
(br 156
(k 8 57 0x15a17c109a93426544999330e14c1681f032264b280f1e22bc3b8150b61542182301a014c52b279cf29c514e58cd69ab34a604ba96128e5045d8b7112114438810a20224388570aa14c2284307a08c1081f01e0248110e6b40691ab3a2543282d039fb3ca75ce69c53025845083f07200cba9d93a6744e39b73626844c96a54c558f70ce18411e2648d36e54c5b8a70862ac7b9b118a284b931a08f06e0c40985f21d039c534218c1c80d356284042508af5d45b8ad03201c2b60ac0d8d621c1181902e01c0184381902e00c508c322c1c8312fcf382e8a10267b85ca6a5e8b294707e5043784d16e0245784504204c018872da79ca99350320912855b15a3dcee9b532a624c095515629c428790ee1cc388570820b54d)
(br 154
(k 6 30 0x18d1661bd593c65c4be9af092694d198930e604268451722dc258ad14e23c2885faae22414e1442381f03203cbf15e2242a8b95b4989ab0bf059ada5540b86317e1942b8191322043f86f0a20ed573dced893)
(k 9 44 0x214d684b06e0bc0f87121d06a0315a24c3b8470860ec1080d0161ccb895f0267bcc08b702a00ce38298870e60cc2d8470066181d8d68b5098c915e19c2780f00f419d670960dc0b8d6618aa81f14ec49a733665c01af607924c6488507e0c40f8030c50de0fc1c833062458af56c2781f02a04c0699f40e7cce897138e714d19bd37e6ec4399d30a47c1db1e30c5b80714e1fc398670c606c0785385f07606c039555bcab9f70860b301207c03ad286d059d737e6143185095516e2243183d03ec580f15e6ec132534339867855b30e7745f4308850061540d8470420540985b32661c348312c2534aa87101e75c788890ee01c1e80d1922ed63022439b2e1bc8b3822143b8210261ac2181501e035570cd82f056214148150e21a4098c903e2b4448270360640680567c3c8070a2b5ace05097e5e87930e5541c8c938ec88ab01045e847076be9cf3263243f82904204c07ace8ad13a053ee75ce59c70e66fcdc9851122143195529a734e287107f0d212c388670c614c2784307a0940fada2acf718902a15e3dd6d38a664d2947156baa8228e3120ed7b44679ced9d934e2f42687f32e6145c89912621c1882b00e534b599b30e2dc2396711615c018b4ab66fcc59af332594afaa663433a2143883351c568730ce17c278470860840a81301e034018ab06e0d65c44499b38e65cc08c906a29c4c8850c2154038035ece89c537e6eccc98717e5ac5ec3283b03229c628710a2ab9b93162442b8290abb2eb298d30a17aa98b58ab10a06a634be9c1022594ab8c51762bc2984d02a30ccd17e614ba86909611d550334648af0e21342081f10a22430855052594813b666cca97914e2fd7b31a864f09d33a2714d399d30247c5d82b1221a41b82f01a00411a595672a6064088f11922245786502e1041785b0aa764c38132f251ca08c306221c8f89309a0dcbd0bd97a5048f82d046704e69c53021c55753531)))
(br 100
(br 154
(k 6 37 0x32c11400bee2f8b715a1cc2685b02e3a6e19f33ce794d99a734a0fcd199b3163144c8438fe56cd796531e0b70a65ac6285109e0e42283f02e01c5f60c65ade2bced9bb36a2e459893)
(k 9 45 0x6284510218c2e82d0760a40f81500e2be044068ab3b666830cb395f0565541a8b708204c008ab10e668971261dc3385308a10c1b83105a1ab32e034b895b07a59ccd02625c49b3a734789571a21c432ada26456cc09792c63c4408710ca7645589907a024ab97b5641fcf73ae25433406b5ecaf306b39df39a56cd19632ae3dc2d8950ba1541d83502e0442b8bd8630860bc038051ee1fc54abe7ac56cb382b16e2a43383305a55d1f5341fc5c8ab05a5dc598a914e11c1995b1a109e35ab482851b1561dc1c8a700621c2182503ebb8230b530ce78a92de2dcaf396ba815a29c5083f0720ac0f89510a1156934a51caa8991020f4d99972e22ac14a3e12a1960a40386d59c2ecf728e2ad6f0c4408112aa08c8f8b71721cc018c304a0640686d0f61142183d16956ca3a1f42a814fd9dd3b2734e59c738a6acd28ab05229c5089b07e0acaf5042b21342082f01a56c5489506e0ad1f16e0cc1698b2f65d4b591b19621c3988d9671965ac0695b18a5645b8a95bccc9652be3455331a19a0c305204d4d2821b4bd9711e22accea3e5ac438cb236744a99c53462a6534a08ad0820bc1682b02e0344baae07902e04404a8e5e4b591b15214404e2cc038670ba15c28835002b388739a72cd599d3025aca38a71360fc158290423dc669c530e5d4bc8ab5342f4a69772d651c1580d16ea9ade315311470ce14c2686b0963dc229a10972ae2dc16e1041d83903204c08aaa3f8ce8c51762d42b85109ab48d18312ae178bd95b10e144158950fcd48990eaaf8d104b07648d5543b8ad0ce0bc3685107aafa173ae714d39e913224ca99690ea11c4f16f2a60f40c94115a2643a84d09611c2283b06e0344980b00e25d8f3766d4c382035a43299a25c498b70ee1c43184708aaa95e7842de4685bc5b9311520c429c058030ae0d4088072debdb5a66a232a66d4d39a113224cac8d130a5042683f9ee5d4ee95753537))
(br 66
(k 0 0 0x0)
(br 94
(br 156
(k 9 29 0x1e230c1982f04eaf95b376614a0ace6f42eaaf89111a1d42d83f062d79b734a66c5984703616a6343a83f0c214c278172bcab9351160aa5040c8b515a24c3285905a0541672854d2ee2bc568ab26ec6a1139a2e43a9a51672c611c1881934a684ce9812ee2ac9b8f11722b43a85d6b4a38a081902a0e454c4485302e5042683f02a5a89734aba9352540c7b2e1ac3485d0b614c278315b56706757b5d49500ac89c718a01cb71565846889308630c3789b0160245d84c8a10468f99326e0ac5784f11618d674c296134a71cc895b26aeb9f13ca32c628130b6af632c5b89912613c15815116e095356411b2858d26e3145c85d0726040c8131360ba48823c2e8c62e4598a902e26c4886702602403af630c595410cc803504bd97916e2a43283926e5a82840a80d012015772b226cf59c531e344178b30c8adae396326e2d5572fc2fc4d87b10e1541682103e0640b854c2680d26e08c0eb162e4a38d110e18c2f83305a0645dabe2820b4458370360651f3c258c6182b0b311e10ca39531a2284198b910e18c1782d0260355718b16cf7)
(br 141
(k 8 27 0x169584bd8072ae264088f115a224408650fe18c0c81303dac27bce595718626cc1aea2ce1a42283b33e65cbd8ad032be99118a2f67ecc89d939671ce29b334a55c5589b07e04d5939a0a611c3f9770ba0ad5b0b094d1126683a84d01e3c4a68931021541e98121cf69cb2ae19467cb489132e24c3184b07605d9b1a32b60b42982902a3c45c80315225c2d84b0760740d81730c628ad5b435224c4884d052b3a620b71322444687506205c0580551c5694d1a23155304097b16e25c4982f1220a422ace5f999)
(br 171
(k 8 55 0x72c178ad14225c0980b0f61bc4c89501a4c4ad9d1376634b596719675c2f8332ca2ce7a4dd96b15a5a47b80b534cc98704104a054068090aa0b4568131222243684908a064a691f45a895059cd37e0dc319c730e75c3d9bb2ee58c358532b670405a822827041c9792c62b4bb96d2b6564688f728ecf84306e7bc1c9d33a2734e59c938a194e08112a66eccc89137e67cc998d2e2264b28950c61041a82d0be59ca68f11a22842983305e167504b6ade61d9b2ee04c0697b2f202cb595b12ec78c50299630b210c1081559c4ba2d44a87d099fb39e03c8fa1141e834fa9df39a72cdd9770ce05c0980d01629a02c01a6232ce395b38a70cd79811520f41c98d2f6194bc96d2b2344668c52fcaf81fc5f86305a06cf715225c128130222042355b1722844a9872be54c659590bf4c5350beb2e534158190c30c60bc1380b5ed37)
(br 183
(k 8 54 0x234b49a30a613c0886133e064988394dcc79b73067bc6881315e2dc40b16834f99ed10e614b09b134e5e4ba96b1661bc2384305f01eb396323e32c2e81704782b0520740c80f00a1b5671222042e9792ea5acb49612b23dc688af1361d42483f026cda9a594bb9973265b45c8b52a629a2ad0da1341e7dce5993306604039631722d42e8590a62bc2181701e26cf79c734a0b4c88132ee08e66cb38b55b5169710ce18c278ac8951221940493107f2fa10c1f98f09a04c08a9a69c5a85d02e66d7b2a605307603dab13654d7518aa3830c31831032a69672c65848f8d11720ac658c516a174168172ee1bca9ab616308a0c40e81902240a60cb19611860644486109a61d4d092b680d3ca2d42c9a53a2264c29992e25ac9885b81d0265b4c295b1962b4b58bf5f4234b182d2fa5dc338132d65a42f83d15e2ac4481759403570cb52c6534788b315a19c3184f01d6c5751530820c40294d25541)
(k 9 62 0x508070a654d9b12260cbc86309e0d40980b2b68b4dd99930a034bb85f0b657c628bf06662c5b96b2ca32c5d86707bb1e5ac7883532e04cc58690460045b86f36286d0a9b73065dcb295b19630c568670c61842582904e0740a8070c7ada5f4ba96516d0be03c658b712a11417891012594b51665f81b50429a5f8c345a84d08a0d39a664259ab32e0644489b07e64cb881301a32c5a85902e25458d753b271cd298509700ab09773f62ac5b50d9d716e12cdf9cd36e5c45085b05a19cb386309e05c06a8e12a344d89a708a674d186709e62cb88091e22b4488bf1762841c8332ce17c2fc50a9a664c297947c016b6abe5ac5d41ac5682d02624c4883f0760c40c80b5b41fc3a84516a1542781912a2242d80d142a09853325ad5b04b2ea2dc098ab0d613cb8ab231447c4d8b6a8e32c6285b07257d5315309606c5783305a58ca397517515a02c7881b15e2e43685509a2443a84f06215362d4d2c20b46286117e14c0fb567b45d82e8d12a6ad8504058095d478b0a9b9655a42a65647885909e1341681f5a4ba9a516a2bc548996341632a64dc2682f1662ac279ee1840e81723e854e782904ea0b0e14d5a430cc18630ba12c1f83d00a11ecd97742a72454a8e75ca99850b55d4e59992d659465b021635d44684d07e0d40680900a2b4208311221d42182d02e04c619db362b49c336e6a4d1983152204bb84b07a06c0891f2b62bccb89551ce595937662cc39850663144c96117e2ec2f82ea08c2182759d6915626c2383f07204c2453717e854ff9cf396724c28991020f40895b1525854d35e664c696b2cabd84a88906201414c004a69650ca2a4188132f65f8b30362fa0a41081347ce399302711e24c379c134e5c49b94113224411a8e604bcac62caa98c54c4e8935)))))
(br 90
(k 8 32 0x17d392358bb01a2dc5786f0960bc039391262242d855092114148210060872a4791376b42b44385105e2645c9d707a7b895156469b92f25d43285706b0ad8af2b45b8a904205c0991b2fcc9953012254d18291121b401a270622ac2d8870ca15c2a8530872722ac0e8a91121943881f04616c5b88b0a21642984b07a0c41281700616e04c3696f2ae08c0f81d0ae5ac548870ca14c2283102e00cbf5b415a1542983d0620941181902e04c088035f4f7204234dc85b0522dcd59a73466844599b0625b48f91b07e59c6286f09e0cc02cad8ab0122a446a0d3ae7241a8c51160a4088ad51c288bb38a604b596509a0bccd)
(br 54
(k 9 49 0x3283300a11e2484b0660c41582917ece8b90e61942d8570aa11c1782d03e04cc539a6e4bc9752e2184268250222da0c41682b04a02c02811204e28890d20544c8a105f2a4c093112a06414702a26d6d2e45486f0324c4278490422840d8af1562644a8930d60f49a95a1c405e629e201591aa38a915e1a4628bf12a2242f85b0221241f83904a064029a26350b84784f2b62bc2b8bf0f26acb186f23e46c2a8990d10760243c851062b39812a65d4b59652824d45089b262a685ecc6a9a1341f8793ae71ce2895062644c097733a5d4b48f118a1ec2c82ac1680f016284a98950561841c9750322b42b96309a0cc1281302200cb4a011161bc2399b16911666cc99812c654c4a86f08e0b40c8036aceb853ac24c48f36e5dc0d95b0b48d6578076cd91e074af81347d4705589b05e0640880b12a1cc2583330e07c568810b20b40995308e58c5484d02a5d58b15e51c2f87b0a606c07819c1b83305e0a40d8130022bd552de3441887b352bd9ed0b621c0b4548950760043485b0ae154a98430620540987b302ad9f34dccd)
(k 9 44 0x8a33a62668d113215c2aade4d404b0660bc1682903e0740d81702a03c0680357d470492b618112a2843c85b124ad9a92a62a416e24a625acb2959334b08b95bc5f9db37661c01f1253728eb1af647c29c438291021e43a84704e06412a11c188215ec6889222c2b8b94e43340d80f0b203c9021543a81b0ce0bc5b8692b44a89b8ab1ee2dc5495b18a2fc5d99a724deaf62e41303c41a8012b44784f18a344328590ae14c2883101454d36a11cd496d072694cd98d2ca3dc5d8690ca16c2983505e044068923441f895372684c895918a004cd3922a57b26a128af97b44a7b4e49c537a6e4c29752d64c45089b1320ac3786708e094088a910e15c0c8170261e4124cd3025e49a8b90dc12a08c2384307a0e416825002a391e2bd049fd3ee76ceb9cb392714de9bb3726bcd099932e62cc39850be0fc7b8bf03bade9b96b2ca2e454af6cf94112e0ab0566881bc448aca6e0e48d334eb9c53025acb28b90f211c0c81312a504dc98504a0445f4ad2f215c1e405a1e43784f0860a44799a2b44d8710025948d12e15d4d2ea05c29a4a8a708605c5684b13624c3b82703e01c7880509a2dc4b8670ae0d4118010620a410815037344eb84582102e01c0280116c2c82dc5099a2b44da8e4c4c296b2ca504695a42da9c96101656caa93526246c388690ca05c6298d0364dcaf8971312365f94712a664ac8870ae046a725eca914e51cac91b18a1240c8173442624784d0ea67cc39812fa5dcb880d2b21441f8192d60a40d9372b63142584107608f05a07c0c80d19cbf00206e47c788c510e1441381f02e02c01801136538a38a701a2541c82d03259c0d85f02656c5084b06a0a45f83f2625696533557))))))))
(br 77
(k 0 0 0x0)
(br 86
(k 0 0 0x0)
(br 101
(k 7 45 0xb10d21742584905e0a44e45b9a733664cc797f2d658c688c307a0c4048a72d21f43284107e0bc0697a678710ae1442be1941f83131a2accf2d263c0497d2d646c148971861d428a9a764db8c538a654c49810ba4c431a54c5386504207c0593118a2dc1e83101a5e9b1312604be8af1121443e84507e9a9830f64cc4e8a93c4668b9)
(br 120
(br 103
(br 152
(k 6 28 0xab14e264488730d214410eb78771762bccc96e1e41ee4685d99a5e45388b0d2b18c533a28c25a9a314b994723e10c508850fa1bc2583903205c098112ea5a4a08870f21442482904a08d570ce16528d35)
(br 143
(k 8 37 0x314389161845b8930ee1cc2383b04a0840a8130062acd99791a22944c8870ce13d5910e1542881501e0345a8913ce1dc239870ce094dd8210262ec259b135664cc49791562243ea720a31621dc2883f1a21e4c556cd79810b51621942b85309a34443abe1d9234ad9f33ce75cf79d338a6bcd199b32e64cc097f2f25c4b48870de19c3284304604d5706b156a996b1922ae10c3c86d02a2ec318670ca13c1681d02e29c2584707e0a41281902604541)
(k 9 55 0x8d59c4f85107a0dcb49a53262ec4596304a2dc438790e219c218b3856d7511a19c1485507e08c0e80d15b0da07433843072264bd8155647b97a1c4228b2b1a6543ca7245c4285b95f04a30cab88910e1e43b8710a20d4198050cea39c7382604b780f5570e219c2085108e10c129590f2704d59a5346684c798b13e22c0c2adad26f4438b735a0bd5a44c8790ce0cd472e66fcc99855f41b128c0a81101abd8f74e502a013e67b4e99bd32a63cbe8452f254d6734666c269852ea5bcb49170f204c6489f10a1945888b0de0a40b8cd15e21c5b9ef39a604b5a9a2d62243b9470e215c1481501e4ec1281310aa08831390b21542883f17b2d62143c8770ae084328410764ecb295322e24c3983f0e21bc3385103e0646484d072035594d4e28ab14e02280159cb30fe1c4328610be06c2c83f1ee0e4558a713e21c4187709611c1282102a04c068144b39c93522dc3591658d16873376774e586709ea380f06b1021ccb18d116e1943085509e6557b30e5c42e2478a313e1e4318510960a40e81b02e04cbb2d657cc295b1c50da644b885b02e04c498732be11c4f8670ba13c1a82501e56d590b383701e13cad87f51d5317b55ccc98d0a70378d656cbf97d2be2043895907eab8bb15e24d350b38c78830ce27d5b2fe654d98b710e2eca328e79c1199331a7fce39c534a58c558510860fc0e95f16304a04ca38ab0f21dc398530a2064069ee29cba85b85103a0340086899d0de19c0098d10e5cc11935086074068af0a22acaf8a72ae20c3c82107a644cc91aac856ca32be2dc4194715629c3b83f07a0740696a9c83689f2ae3245388710619c3081b01e56c2d84f03a05c66daf3356d)))
(k 8 57 0x8f13a16c2a84d05a0544b8870e60743384305206c0a3176cf81ea9a6844591e07437a1b3ba5dcb182d1ee25c3984d1660debf9b930a5ac2b82903604d6d2e675cbc8c90ea2bce29710920940b84e8ab2d25bcab9530ea1548d85309a0cc24abe04428eb69527640d55b26e618b51221740c31160f40a8da0d40d80d234479db3aa6bc4988703661a1d412744d89a30ca134c69832e63243e8352be034f29d73a66dcb2a9a764d287526e714dc9852f25c4b595b16a2bc528830c617414819026124128170225e89510a47c02d91a618b30c629c4285d0ae135390a712e174498870ee3154726e5ac8f8ab12a20cb7))
(br 98
(k 9 57 0x5955d553566b4d183330e14c0a80907a144258212359d2c61f40c8130f61dc2195922e2dc588ab1521d4348650aa1141c82704a044248519370aa14c588a908a0d4cd2f25cca382bb0a6a4d39a109a05c33c5f85b0262dcca87b11e83cb995904699ecb9b935612cc19ad34e45cc28330530b6bd9e937e694a39a33161dc3a8ab03d91a55c538770aa1241381902e04c08ad22ae2ccb19652b633c268a51521ac29adebe8ad831e518690a610c1e97e705089dd3266442d8510961140e8331ac1491a874f59e9372124138190222a5553ca764e29b534605c458130f65645898535269cc397928e3244887d0ee1d42a8254cc11a1cc228b53666bcd49a53465eccd9973265e42995904e2a40c977066324248250262c40b88b0ee1d42a84b0229998730a5c42b87b16658c269612ca2442dada03b017c590e22097e814db9a73460843284b08608c0e99311e2ecda96316e0f48d2b21545540980f0065a9e53b21f43b8ab28e4dc548110f605c3a82508a0d539)
(k 9 53 0x998372f65c4b49650862543b80d016024029631561a44b8932341e81900e28c9b8132762e4538910221f4238c78a942e854fd9f537661cb591704e094558910ee19c2d857026044b323cbf8832ee56c648730c60ac2f82ac4b823c5d96915629c4081f624288d64682702e044cda1d026004ada18c298431ac378870626c4d196316a144bd9612ca2e40d8a512a2040291a12d5b38a6e4cb98515609c12817026045393b26dcda9a12f22c40c8d789109a09c098b130629c2986f05a07c56c5d813012b6a092d6144258190398610a213c2383305a08c5d8b10124685309a0657b0258352c220c2884503a55c5891a2944a88f0321cc3783904e05c63046a72714138690a60940c8171c464a9a5c414d2ad894dcd380eca90158bb0de12c56d393666f43125482b0ba074538850c214441a664680ad7b1c4234873de06429c25b2e714128130223250ea013d217d55052734d196535269cbc8b12d22544989104e05d3b2fcac849041ade564318c917225c40861066064bb84582d01ea39dd3ae754db9851261dcb185309a5ac489672ca28c2544382b0ee17c2382717608c418910c61341481b02e05451a7608d4ecb796d22e2e40c8b112e18c26843066244bf0bf0ea18c2681d4e4b705a5550aa23c3e85b0d6468b114a244ad80b1161dc239590a224c438810de114138250460640b8130220bb27620c10a0140197eab91a794dc9af34e694c29792c65643b8250a21141382303205c0981101a9c9c53466842494717214c2183f07a0740bdaaac784e44284307aaa82303a0556737a5c4b58550622c46656944a7d4ed9d936e6d4d39a33423245c891106134ab80328e469850ca124b52de12ccf)))))))))))
(br 118
(br 154
(br 109
(br 171
(k 9 33 0x21591312574798c117a0c40b81501a08b2765c40d8150221ac7929a2f42483702e2760dc188170225098d19e624014c13be6d59d3b61d43045f83919e32c3b85909a0ec1b81101e0341983105a05c0a8ca05084a0ec068750a212c03aea5bc6a8632764e48b8f317a264488850fa1040f8b903a0543295d07104e07c0d80f00ab698a0ea17e13e1d42b85109610c1782d0521dc0e9421fc268e118aca82fd9576d118d50da6189f0f20dc2a84d08a5748b8990fa16cea8510ee1241882f052074028b98550a21041f83906e07c0d81902a2fcc105128c6a84f99e1ec26cc701a0861f4c567c37e5f82e82503a06c028015bcb893918a134644af8d50522fd7f14d1aa3143e847036eba233ea75431c3f8410720dc1581901a0147719110e518cf6cc2e2618990fe1f46aa76aa84ec0b8c328c19767ca32e40a8973ea7a4209b13466342281d17e1ac2c83d13a0a30923146187d0b61b41b815016024028e75546787704e0f433c4f9424ecb8a2518e6c4a99822ba2542c80d19e5e85fca153531)
(k 9 54 0x56c9b142cf9831e62ac0f87f0ce16c2480f01a0a10a21041d83905e07c0c817022cd8558bf57cf184d0aa2a4ca97f5542859330e604678b90c11861742684918a1441e8050bf15f2e67ec059e93be744e29bb36e21c708a30f615cd49a73421440d8051ce33c178bd17220ccab3e5ec2fd8939e18402acfada8255b0bfab632c478c708a0145d8ab1061fc1b8870ee16c2b8510920ed4d37a3cc5e4ca97319e624bd8a91121b41e83537a274d49a33ee76ce49b335e6b4c998d1562644a85b092c398122e9c81cc4f8770c2534ea9d134622ccc8cb10e13c3586319e9c84917a57ced9c93666c4c29af35a65cc998d312604b88d51822ac5087f0b6ba8cc8438250f21543a84107a0856d3fa7a4e997b0da1c70fe2ac158250c617c288410920f41d83706a0b4108055553939e6a4d39a334261cba9711c21345e8b910a1141e83103e0745d889096bf857072304368690a613c2e83f0760b40880d04bb86aaa23432844fe9fb3ee7d4798b911e754d19a118e2fc4588306e05a2e43485d06a06c0c81502203433c14815026044078279426a4d39871c22f42a80d172bf87b67cb688722ead812d5f0ae1542694d5bcc0861574da93114e01cdc7644354c30ae805554708850ced6ade28cdd9f13ae6d4d487d16f13e25c3e8710b21041c82501a0a17fc2f89714e2643584705a644f285509a2a4d994d1c21e4d887d0b2aaafe5d418231c6785909a124ad8c511e16c1b9c9554279a93425d45e8b910a1845cc638a711e104c998d3122643085b0a20dd9134e73cc0a7213a1c4328490820e406b0ea9818214c168050921040d80d016bc86d4e430cae9e33a26ec268a310e15cb8aaa6dcda9b332e614c189930229c988f319e1f53b))
(br 95
(br 115
(k 7 33 0x15d0ae0bc3884304205d370c611c1a9331726946789f126044c9146ae96f436854fa9db12a664b889310645c6088d1020c49b9e33425dc5cab665cc898915b4e4d99ad16a266aa856c30cc92842f8a6916724c0800261942cd9311551cd02e0ec1781d5c50d9e73722d53b55c3488d22c198351662b4bc8790ce0ec1782d0265d4428450325fc4f8930e602c4795b322604bd97719e2e4148198c10e6ab8468cf4ecd5)
(br 106
(k 8 51 0x22d6d18a1e4368690ce1942f8470221041a82b026ab84693a2aeaf9ed3ce192aea053de7644c83d3826d4d39a512a62c658bb15e20c298272f22f29b9ad30a31c5583195713e0ec2d6254ad88f0ca0640b81319e184648330220146383d1820fd572e66245989918a2bdbf12603fb7e0dc1e81b6644c97f15e13cb98430226b4ef8730ce18c059834528850da0f412774da9e10f22ac9b9771e6104bc9af166ae97b19d2359130603c4d83f2be0bcf69e93ba74cd982d0061af0ba12c1e93abfa1b41a7bcec9cd3826d41c9ad34a62cc28cf18a0dc1981700a2ec328310222bc558b512e20c298272f21353b07305a02c448c4b7e2d69da0f18a1e42082240287967db141277463a66aa81040895718e1bc3486307605caa8c22ccba84e95b1332ec4b8530220a57f2f633d4d)
(k 9 55 0x21c2884d00e114218390620840b8b918622d029ef3b2704d186f102624c28050662ec328a134a044e68af07e09c192ababa864ff9d134e5e4608b515620c1140880d0020d6ab98d2e22ac5e8b916a29c1faea78ccb8574ce9c73625cc4195f05621c3c871002ad9813fa45c258232ae79cda98d18229d391572be4e4578691124c45383f18620c3f86f09a5341980507a04c5aaaa1560344f8c96b41761942182300a13d9f08b0bc368312f608c0483702e3145e8131522640a8112f220cb791718223c3f83d2d6cfa153e679c989b5366604d18a70de4ecd79a71660d64ec988a71061942e8590a20f40e81302218c258e632dbf054aae67c3793b106dd8ab0363664c4538cb15a24c4182303a13ccf98131a53455b1261410ca68b312607c0e81715a0ec558a70e602cc086f0ca18414806a33b222e4fc9e73966ccce95d14e24c478650960c40eaae04080b67d5b07155d0a9f73e676cea9b330a6045581f28c988cb30c2d656cc691717229c65863366ab9a50c54e4d39851561fc28aea86c02f0c61040daaa1fc648bb1722b4438cb1422141480b57dad33c16a13c2682f0262f89f08a0c40295531c9b895)))
(br 186
(k 9 48 0x2fead9c9302534638830f61b425aa62b60bc1d80d065afea99831e631c5d88311e99864af245c4cc788bb0aa2e41d8b51064a9b735e57cb78b307a08c18623d332ba29c4a86d21cd299d32e6546084317a164ce89310a5dc5c84d05627c4487d0ce3c4d398310618c288110af31cd185d0b657cea82310e2ec799890c210196a518b90b20c4c48f10a21141f82303a0440699e39c1eab6724d699316629d3931a5c406d02a4380700a6187f08a0f41882f03a04406817c518f13523844b85921ccb30e54c639d72f65c4af811250ab61bc3681d94657c6385107e6783a85f08a0f41881d3a60fc399ce35429a1ac2a81d15a27c1981b02e054c30e131c8b8850ce18c4492a60c18a1cc2381b2b61440a8e7142254338630666743686105a0a4109d328cd79a330657c2c8d50860f41181d31a044b7afe0770b62cca310e60c998d518e25c2b643ade57ca9ae6ab8ab84504e0341a81d41181d036618b50c614427829384d299d30617455c1998e62cc48b91161766a9ad2a664cbb82100e30537)
(k 9 51 0x3141d80b0126aaaa64d0a9bb36e6844996b32a62cc386f0a62d45486514e2844085508e2143a863a726a4d39a317a2de2a43284314224c3aa9a6047893b15a4c45c8630574cb0e21b4308c8b3206c0a8090d21442082f06a014cb12622c4187b0e61b4798610b615d3911e2341d8e706333cc2ab60ea2ec558950c22a4498730da19c2485b0760d409a9a6ccc98a70fe3229d98115b2da3c4538951061ec70aa64c400732c555915fcc99870c631c4988d0da16c478e73f676c13232c0aae218c1699e7d4a996d55c4ec99863d6d54d0d8770e2e4832d5b44287d0da133f67e4fa9ed3d2794d39a5342604a688322e2042887d0f61d4388491c23045a8b312a11e1fc038e709f27245c7081718e29c508910c60b4cf3ea54c5dc39831036b69cb16aab84faba61499b7613600c0c760c618bd16a45c4788b04a578971060d42d8570aa0a43f9c2302678c10fa1c4a6b3e5182742383706a06c0a8095fc63d9132cbc99f1767ecbd8f316a2543d86d0b60eca338e6bcc396b1261cc3095f07e05c6a8a927223c468832761962ec5586114220c3f81b0e64eccf1ce68c2c8ba1730de11c4b8f30ea1b43183931228c3fa033fa78cee9d72f230c2b96d116aa9533a26f4d89a330220c678c111e4c5ad02b69c8e70a238464b2284ce49b53666b4c998d22e304598ab14e2844c8951021fc192304388bb1522cc4985b07623c468830da18d331ceaa9812625342a4042b9e678b3644c78c10c61f43b8750e2125713ea77cc09532da67d0f9ed3965345a87b13625440aae0ad1420dc1481b01229c4284f0ee16c2883b06a25c0a996ae9466bcaf93708635826c32c56c3099e25c3d8690b967c5087755cd68ab3061f4a343671c399af3461c4b796b2be4dc6086b0b21142183f03a044874327fc1e823))))
(br 166
(br 112
(k 9 49 0x2d219c288470560a40a8a301e20c028030020c4a116687cd098d0b658c4285d0aa0e40c8110652ce0145585d01a104b78a707258cb088910a1f41b82102a004cb126324af8bd0428192ba01469156679e92d605714e24426996a984a8a90560a40f80d00a4e43e8730e2144169b661421c1420dc0c80959c799467b4259e13b2734e29ab34a68cc691b0ba2ac5389b0e616c99819e54baa5748d8890fa1742883d0720257500a13a5e96912a03503a0440680500214e005852d21241e82704201abaa092f4ee9c5312554798cf0ee1cc2a83905a6d9375047540a87105a004c281b0ce0f4189812f646c798bd1461cc0b9b65bc678890222ac158052be0249b93315e24c3796708905605c098110126684d166529a12d2584ae8c90d21362bc4788309a36c2b83505e0b4099392826acd396b2360a2599631260e617c332ce4a84904e14e5045531c5cd149a52d64cc0a871146312aa95b2365745e88740a6c4be96d19e32c3384907a0a41382304201c0085bc4798b2be46c0e8c91121840b81525451a2740a7ccd898d2fa5acb196d19e19c2483d05209c1182100e00419e005bb0aa3240489b0b602c0395f2de15c2984f33e8a50796b2da58c4588709211c1482103eaa91f196669792c2244268a39af3465ac2c86d2a624c0e8710f662cbe96d09a584af95719e274338190920b42283f07a0a41382304201c008105692820fc0c801554c698719631c2aa4ba72051aba4ab0a684bcace0bd07e26c3580512222c2085b09a0443687b1522243084303a61c0d81701b02a8f8770a30c21ac2c85308205c088c71bcd09530154e4951965f4bc86709e1241e82904e154d896d236004274218350462041f83b06e07c0c85512e1dc398290b21b43386108217c2684907a0cc1882d04e04410817002329b66f4c3)
(br 77
(k 9 40 0x2ae2043784d0c205c2397e23c3985d0a32a63cc6389d0fa144108af0ae2ac228432ae0fc0e95517e2243d8d541e24c4882928e23d6d30e2cc508185a30792aa0f41c83100a0056d040a66a9a1d342284285c13a658c8d95d23e4c45399a30a7385d4cd27247c8d8f13622ec528a1132254498910ee1a4a90e095322e32c5588309afa87f0fa1cc3183904e064088a38bd02f5412a4853025843284f30a67402ada3cc528990ee1446a8528a10f618c2e83f0e6669313ae6d9d10a508a10c2082712a15620c1332045596923e19cb18db002284f69bd236c7a1d14e744cd32a264c18788652da4c48d899122045a37543c4cb3525fcb780505094a14a20c338551b52a4c197915e264a38b3555c11ce24c3b8690951e26a96116323628c8f9a9346674bc95f262284148f110ec28668311a911619c0d81913224c438690c21549514e28c2e84d0422855d02a89d08a6586b0460f4108e71322a4ad62414609c11a722f4798850ee14402819495354648418c71662142d84516f0aa1441d82904e06c0a8ba84507618d55589052014c717e71429cb783d04ab48bd4dc2146a8b314a18c0c8032de2bc3e87b2aebf9610a92aa1456d08f13a2fcaf8af14e19cbb1752da5a4788a32c20acf323633e5d45991717a2144187d0e60f4058af0c6175471b658c7a44283114e60c578a313e5b45e95d4c4cd183082014b68408a9082064ab8a3306604b695f14e66851342574c29612d22b43b8455f45d454c618831aa1f43185d09602c02aaaa39dd39670cd398717660c5f9811e22145e9312ba31e5bcc39831e25fcae9570ce46c42845006ad99a8a4bc95f2722b44c8711221ddbf00310ad8919452a0f3d27148d89d1121f4b199a4c4aea293425e4488850ea144268bd192604c28ad1321dc389421a451c6a8570720ec0888f1121bc3685508a10c1e82302e00c2f4db3162ec5f9d131a61cbe9612a64e47886939d7b)
(k 9 53 0x36c668bd2a601caea3f9965bcb59610569aa284488870fa55c3985d0aa0c5370015311b62ac5389f0e61442483101a2fc84424815062084668930ee1cc388690ae14c2883d06e0b4068050b78510866583f1b62242f4cd39257cab90a624bfaea79cf099d0179020c4029531561cca383f3125bc5388f1163350a9c536a5fcb583d072704638db00224444b2a5f40e24e88908a0e41a83105aaa9611752360d4788cf09a2b44f8693543e8feb69d136e61c2aec485f861082024188454ccf49bd34e61cc096b2c259cb19530fa09c1087528e47c8d8bd14e1742d85505f29539392614c097f2de47c5789302a2441188b0b609c2a8f1062044a38770ba10c1e87d1427a4ed9a130e5acb08ab11254c5e8ad14e214cf0f64a8753d279ce2987112044c09cd37a6c4c59852f25acb191f2ce5842083f0765049c8bd0e22943b8270aa1340f8190951e4498338710be02c2384303205ca089d26604c5e82315e1e45384d04e084bf1223c45d8ad30d049ef0abaaa62cc389930a5ac8b8f113a24c488830ea60c2a96103eaf8266598a70c615ca995b3343b84d31c4b80c5390bd8ab2a645c678970de044a104a8730c2174baa825bcb09171562641e8270420445097e615894127bc2440f81957cdb1410fa27c268bd17622c388572ea614b59611e22644b8931222c23345e8ab0fa004229b62143b95f69417e2bc1c89f07a0840f99a504798f11762644b8930ee21cc909caf62bc5f86919e83d049ef12e24ce717509a0440686787b0760c46d8af0ba15c5f8ab1262443e86b0321922bc4383f34660cb996b13e58cad8ab13a2243e86750485312604b09330c233431c2e87f0fa0e4138bd10a0646495b23627ca99410ee4cc7989315e2ac458690c213423845056094078011753345699f2be10c755b4a9)))
(br 170
(br 112
(br 160
(k 8 38 0xa10aa0642cd1f07a0840382896a0d4950721a42482d046614ab8890ce1842a8470820f41381500204e5495d33a08403aea0a409b5d4951566acbe96d04a574378552b62744884907a0a4138230420640380131cf39c70c612a2a4069471063243185b0762943d87f0fa1cc2e8550920e414831166518508ab946825009cd2b65743e8c70c20af0d213c2380f28c6387701a014b338e2ac1f99e78429d8302280d2bc639e603295e275671561745389b0b60bc028ae9467842199612e14a22c4383904e0449b0ca1ac2680d00a035432845079913fa674158870ee1ac2c84d02e04495284f38f300910e1ac3484704e054028a11860cc0b8971161bc2683902228ccb19e4ecdb)
(br 156
(k 8 27 0x1d42f84d26ccf8a342a7f4ee9d73620f41781319e08cb393b11a12412213c2384106e0640a99e2ac3b84908a0e4118872ccd596a16c119532be18424841042054038cf0ce59cf09c733a654ae93b05a044c31e619413a0941080d0f2b397509a10c0880532c2be47cb38770e609c3284b08a0e41982f00a004c30ba134188830ce17426841056144148270020849b15659c798c30de5742483305a28c5380531c679b639a5d4798cb15e23cdc83d0460740082d495244b08750d21043c95d3ba6c4b686505a0a4c5)
(br 101
(k 5 24 0x3121942984305a09c0287f20457a092c2794e89c53226342e8c506e0840a80106382d04204402ace22a29)
(br 155
(k 8 48 0x350ea0544d8611421c423c408010ae0642a83b15229c4d85b02e0442d22043482f5d42f65389263a090175840a80835eca731c4084b056094508ce18475c1985505a06cbe93b2cccd00fcc79ef3a66e4a987d0ce11c098f61a4cd3262784a81f0aa29c5d03382704602c048030420048f06714e07c648a91261dc3084d08e1140a8112bc6b322668a508e0bc6289302a1141c82704601c549d138e1d4e09b334a0ac5785709a12414801042164be93b16a2343e83d0620d21f42682d02ad89fd3ba094ae8651e41c4872f218c134438a50522042887d016014ae8490c20e4fa83105a06cbaa2b3fa774ed98503a29c228c912e154418c73ee754dd9331261dccf9932f21c43286307a7989100b3204cd1ecad8530760cc1782704205c048010aa57c0a98e1a4e587905221c1c98b11a65cbc947276284358650c602d83)
(k 9 47 0x2841884107a0b4078c905207c0e98ab39cd39618ce39ab34a5e4af8ab1361f43084304620712a074dc99d3225f4c78611920f41a82966cb09171061fc1187d0c617418827022ba9e1061aea0f43a8310522043f8650921841285d3345283f0a91021542184114e2443b8670c212c1d80110e1141681902e04c0885384507a1c43084b00e274e89af2f2244b095f1521640e838961764c36245840ca508c50022a4378a330cfe9e73966e45289b12a1841f95e0d43f8130ee1c42884f0aa14c1991e86cff9c336e2840789d38263cbf8c918a0b45789712216c068950d60fc188150ce72c519170fa59829c2183304e04c008232bcb791f5dcc185a8450862544586505a584548a51121f43c8530a20e41a81702208d12a2243e8730761843886b06a09c118170265585b03e0242baee7ecab85d0aa798209b10220aa574bb8910e61ac218450b509210c149861943183d05626c62a1b41a7ece68ab0961263144187d0b612c67b5a57d610c20b50ee1cc338650c20d42283d1520948d174dc82cd611c4bc8a53069d8c701026695e3d8a305e0543499714a25c048550760d434a0f4558610021640b8a906e0a41081f02228cf09db3aa72ce39bb35e5ec268cd0b611c2184105609c0580700a31c6f19224c3582d0490cd2cd0480b3d675c558930ca0fc088c53966e4c998b28e25c2383312a054284672bcc33fa0891ec2b8550a613c1d83505e0ac0f8091fc2ea1942784107e07c0c80f2c22a4308ab0062540a893072578c511a7eccb87d14a1ac2e85b0ae0ec1a8093cd3305cc038a30aa1341c81704303205c08805002669862a4c788307e79ce59171e618c3f85d0621422ba0640d8071361cc108170b65181d01e628cf3062943ea8e6d84a87f08a2843e8790c21c42a8510976cd07a093967a4eb96113a4ccbb9f116d0aa11c1f83305a5dc4e8910f218c2c84b08a0f55d35a634c59852d658caf87b18e24d53)))))
(br 98
(br 109
(k 9 46 0x30d692da5c4528510820b40f8191321341096f2ba58c2842c83f05a07c28c5f0e686cb79610765095332a7b4d89a50367bcf59e93ae60cd799d2de5849891f1e60ec488d50221640f89507e2942783d08a2649b19a04b9423999b2e25846a8150fe11c2583f07607c0b8b629c04a06c0c81528c54986036946704a114e5ccf49b12c26941c8452625b46a87d0aa0fc1d8ca10412ecf96f2be3cc3181f4c15b45388b02655a8e13658c0f8950a20ec158cd1861a42982d04a074028478770a20b40087108e09c0785f0a6074a11bc0a366d9f0711320553108a2a4af86686f09e0f42283f30cf49631aa10c638f22fc5d83c8478990b222c2687507e0342f95f23e1cc2183104a08c388c315f25cb68bb19f04605d7f05a0140066789914a014c18391862ec4d8312fcca8b685b1321e4398450620b44fbfa0f2f495232c24819014a00aea5484b9320b4028491860bc148913d26c5990c183102a3c97b3167f4fc9e93c2764c98f32e61c42482502e664e687532a27c2e82d00a624952c209b0f21a4298490861041e82b04e094058052444caba18203954c14abe47c8b8f317e2ec318372ad3908f2ae5a43985b0b21341e81d02e03c6a8cd2c24c43e8630860c42be9c92e6dc6785d1561fd3b)
(br 102
(k 9 38 0x6784f95d05a054078679732ce55c5282d12a1fc0b85d2de06c0785e54c53877d750ba1cc2880d0b20543196f14e1fc1f81316c4d85707605081501a024009462d986a3963051952598cb18e2fc5d8036618f30ca11c1e83102e13c13c0048f0620444a94224a253fa6e4c89311360642355d2c60f41682102e04c5598302a1440897e4c43d8750b61542384107e07c0c80b0522e9cd1752a4b087d1662940d615c1e83704e22c5f4ccb827d4bf961234c994702a1f43a8190aa6095304931d370b517d07a0c40a80505a2e628c0bad2382d896d2ae1f4658c70ea18c2a971124c88b303217e31ca943a7f4dc81b4a10ea1342083b05a0646380f0152a4a38650aa4c45d2c229408d4dc0d8150220343196d2fc599d92de51c3e87503205c098458d27acc99612a62ec2d8550960a46598299833ab89820923ca1d3d246cc88650aa0f41696302ee01571304af8bb14e1fc2c8472d21e4b18952343d82d02630c1b1521d43496116a2ad3b)
(k 9 53 0xa100654c4888d2d21942884f0960bc1481515e51cae814c25a8e6a9db23625c5d9832660f62642d87f0ea15c2a84303a6486a98e0c34cc6489902a5748f91b1aa33c3185732c9884cc3493914e244108150c42bab38510522cc5d5b315d0529d95319631c538990469820f25483705a0a40ca722ce14e06439a7217159cf49792a647c648c70ba1cc32b66704d598515636818a62679e138e54c1489f03613c3f8c908229c378510c60ec059312daa38733d67a4579ad32a054d28b3132724df98b30a5f449861a765dc638a513625c488770a94e4ed8bb01a4cd9103160c3d9464dc1185e40b81100a6a83881d0263c8a716314e1cd390326144b9b108627cba96f17611655c618b3156114138190260144ba6e0c48da0943284d0364698502630c2189f08a064ba9612ae1745584102e054088054cc1ccba96f2be23c0996d2d65848f9171660944f87f0ca114198232d4168104088790861c43785301a134109aa06499045b1230c1881513e548df98e32e08c558a50a612c2383d0620540994211698800e5785f0ba14c258410760540291a08408809146874fa9c52c66e4cb9792ea5c4b78172be25cb68ab08a0b40c8131525849891f14e14450857324bf00bc790d65dcb087d1e624c4787f0ee1cc0e81900a579fb0e21ecec85b12e78caf82d19215c218574478710826242b82d0ec488472ce5845787b2ec2d23ca8e2ac5d55333e46c9d91f0ba27c95)))
(br 175
(k 9 50 0xcf3825f44c85709226c4a8752844b87d2f218c2083f07602f3162ae06c0b8111cf2f2cf9aa86cf48c89b16b4bf2ce7fcf599328e46c3a85b0860a4508508bb15616c1e82900e20c3984306602cf49612363245a84b06e6795b0fa1dc0fa76244c191f2da45c2a81630d4ab8173553b19a7a4ea99330a244408750460bf0620940b80b284a90ee60cb896122e1f42a81f1c10970861040287d0621fc3a85f0ba09c55a767a4ed98b2ea0ac4f9365bcb697323e1bcad9b632c6382ea294b52ae20c4885b05e05c008cf13a2643c86704e27c348150c61841684d08e4385904b85d0a20fc1380913a30cd78c111627c4987302cb324696a824fa9832c21a4338370c6184188152ba2ac2397e16a639eb0160bf57515a0b3f67e4fb9f33be044e69b32f65849d91719e2ec398630ba06c1b82502e1b4db07f23cc880a8db186825029db39a5dcb091718e20c2382102254841035254ce87d0bf02536cfe9f93d278cd89912f65849d91b12a24c4087f0da16c3e8790ea1045483726c24a7219627c3986d08656cd59972f65dc8b89311a1242082f05aa983542f83703e3221e4ba9710865846a85709a05c088a90aa07c0d81918e1d42083f07202cc3335079ab2f22643182d02616a014018fe60c1ca1166464a2b45283d049fb3ba74cdc99130a5e4bb8c111610c6389f1321e43681112e0b4098710d21040586308a0ec3065e45089908ab1bb65844986ab8a7c454822ccd55cbf27224537)
(br 182
(k 9 44 0x6698d0e233c5d89d12e24c3e81508a2fc3381862bc288ab00222c2b87d0e21742684305217d99164d52c60b533d4132654c3b89107a29c17e408450820553903533c2f8770e6654c998d12260cbb9712a62ac4f8971061ec338430620546d96b2662bc4e87d0ba11c66912184089890c499a36c558930ee10cc13222ec20803521c0c82101a02c038050065999e36c452a422c408150ee1a42b83d00e3aa1ec3b8750de1741c81502201c648c11060f41680506231c5d8910fa54811e07c0d98631ccd0511926796625c25c3e86f072044029b617627c1e82518e30c4782d046044068052ea1a4ee97d26624c2389d1221e43084531610cb58071c4cf95b1544e4a08539474065ac579672b62ac268470560940f9332a4308d518c6582ce43a820cd15e5a83ba66244338630b53246a99600f28c8f1b65ec8b8e712606396a354648a94ccbb833d6758cbf15329cbc8678d544e7dc2d84f3b667ca993323e25c328630be10c1881f1ce2443b85d1b615c2583d0f2a3832ccca2941e77ce29bf31a62cbf9732f646c8b8a912216c4788d1061cc2e8370660a41096a16a678db4426244f8693ea674c895d156184248414e47f098b122243242884102a38851cc8912674c698b2c65745f8bb126ba86904b891186a396318e2fc5d8b51e62bc4998203599a2c8c112e1e43a86308205c08866c29811166a39dd574dc99331a5e48d8bb1261a4b19aa0ba2bca38970ee19c0f8110ca0aa2d44e89711e20c3b9830e60a4089822a4598329867a4d289885902a08c71055146638c88bf324348cc9aa24c48a6608a18e056608590fe2fcdb4e49b)
(br 189
(br 77
(k 9 45 0x1085509a0ac1da660f26a8c13ba72ce18032c6574cb9852f229c3481f1321c4ab81ac1888307276c3f82b2ea2580b2ea5843f95d3222bc0c9ad082254448790a213408823c4f0ce1342e82527c2badd8830fe15c25825016624d50a766d37335149dd30a5e44c8710d21140f81560644481b3549d2665c4b48a71462043084d06e755068831522853b2fca98910ee05a85309a0c44184a93e9b8a52a66697d3ba5e4608a30ee63815e0640e89d02e02c2d8110fa0ac650aa134019822d4598950f61e43a8514c48f806e024cd3542395b0e65e4988a713220c408770d218c2e85308a07d472360a391e55c33851334df8ab2a60fc4a83b31a584ad93118e2ec598a90e216c0e8170cd0a385726214c2399a9b87127cb7a293ba6144881f0d21140d8b89d515229c508a3102184bf2f21dcc30c10489822a43a96f0a229c3387b51cf499131656c8b8631322542083f03e3544187d03605418c5489912a1ac4487303e06c0a9563cc3f96106f4ecc283f8070025f8c736c0c71060e4a39310860a4e58010fe1340895e2d4b88a914e154fd95312a16c2549f2361ac4c41f98666a2930a1dc2281f07615e519dd2c647c4c87102589f0c21341c83703230c30dbb334599d530a18655c8b8c716627c30857096df91f1522643f87108a5f9791426481ac5f9522ac418292b61dc0c93b4e40212741b9d507a0c40b8692fc4784305236cc496f2b654c8b86f1421d4be86486f0b60ec0b9864e4e7)
(br 84
(k 8 39 0x598cf2f22443885709f02206a5389114a6189519276cc18830ee1740f8451ce19a09c4c8910aa084bc8bb09a1d439cd69a50c2714d582b316614bb8c317667c3a86315e2542187b122ea9830ee1866499515617e294508990ee1c43086d08a07c3c93a64c41a76236a991f0618830fe1f43c85d0aa9d8bb14a1ecdb18e023c6b07a5287303936ce29a532e5e4448212ae70c6d81333ccf8c113a264189bf05a20c318114ed029832c22ac4f8272fc3e87b0ba10419c188830fe1f40180129c33ce708e27605c3d92a1d4578770db1561f43b86131cbb8454e43cc2e839066044648770e227c4c8910f21141e83241682704205c098c33345d8990e219c2b97e9985f84f93322e324579c32ee5bc584ba9632b64ec8b8830160cc5281111e27c2b99f1ec20cc10ba669391221dd37)
(k 9 41 0x57ace02c1b91728c3999e60d039e135e5bcb596326e1a46a8ab0b21142183f07a08c0e8354b38a513e1e43785d0ae1cc29a661aa1043555d32e204188c133e5c45388ac2783d14e4e9862945a86f4ec218a12fa3aa1743499e4c48f81cc1382500a5aa725f87701a99267ccb99331255ca99390ee2843a8a326247c3791b14a2242192a18619b6453b0fe02c448c92e6144398250360754714a2043e8530ae2ac5fc7f3f609c5a8830b60c4b786b13e2ec8f84488133cb30c30d619c32857086624b792a35a5f45a8790ce1942884307a1742b93b4c4cf9832b645c3185cc3583110610cb491f23645c4f8291021742b83d04e075892842d4528a113a2542e83d06205420c13c528c307209c108a110211cb358c3c82b31616a0e41880f55cbf01b9971021743e829284d887b0ea1542883f2c256c6a87f0721a4ed87954c0ac1c83706209c0780084e85d0a21041e8b53aa0f2d6b5e78cad8570a60acbf0329422544181d0f21ac2e8570a61041f82707a0ec1c83101e3d97109f28e1ec2d84b052c187d0ea155330ae8a71420f45289f04e634ab041b6a9d800b9e56c0fca396f362664cb97708609c0d9860124572fc8bb8282d039af1820a40189f033634c99eb0f616c2a8472ec1062b86f05663c2a8c100a55cc19530ea11ca391713e1e42d8030f6cd8b08550a69987d4dccd)))
(br 23
(k 0 0 0x0)
(br 36
(k 0 0 0x0)
(br 40
(k 0 0 0x0)
(br 261
(k 0 0 0x0)
(br 274
(k 0 0 0x0)
(br 70
(k 8 37 0xbe9465985901a30c338a12de1dcad85d18218c578ab13e10c1f83d18b1562040285d13b26e30c4581d14a184028c11562041e8670be175972662bc4f8830c610c5091f2b61e4cd17609a0668d62543515628c4f86109ac49dd39a1bc2e8bb0f247c0f4558a713e1bc1088b08e10c208314e44c9d915e27404d0d4a530419cc32fc099754188052cc2685f142114114bf3244b829c3486308e0f4be8070b660cf99e939a64c489892e62742f8a11061d4b795322e25c4f89365c3ea1a8730de1842f84322c5d8af0f61dcec9ce17e05d21905614c2b81b02a3688b2fa1742a83f75409c31194194a1304c88b512a1643d8750be17615c21839204cd1ce5049c8a712e24c4887709a1149b09c8c11762bc5389f0f22644985b08e1042a83f33c4187d0f61d42182c87b0f217c1c99a0cd3044087508a4d9311221dda5)
(br 84
(k 9 47 0xc30ce18c1f827022a397712e24c4187501627616c2a88f06e05c018971b65fcf99cd326244638930362b63cc9d87333e5fccf2a645c3a8c289312231ccd8750c616ca985506e00d3758c8f89f1790fe5ccb08f313a2544883b0e619c3198f0d217358cbe94700a5c4ad8e707a29c3983b14627cef98313a1d54132a02fdbb1c4cf14e24c399911362445089708e56c3e83900e1742b89d32a254c197928e07c4c8631820da1f42f85d0622d40b2beace254c19ce38e22cb097928e46c4b82113a26c3981100a348754ec01cc709b17e23e1a42083f0762fc3c80b30ccd09f2b69baae02d41e82504605c3521c5f80512a244418750ba01d4106ac792fc008a736cf69a5136654bf97722e304558110150fe0fc0699a47ca9979132b7863851986774c28990e219c2280319254c4b8a1106664a089312299817e16c1682102262d3b2c65e4ba97322e24c3c85d08e1042283d02e16a4599318e3044f86333c3e8a723676cc197723e2aca99372662744d89712a20c3a8074e419c2e87f163504bc81135a45c2c85d13e0ecca98b2fe02c4896a4e4fa9e1322634b591f0d219c3084707e679832c22bc0a89d13218c20833c1181f0ba669563045d88301a44186a584678af14e11c2099a254ee82d1761c42285ac2082102e04c03ac622d4123e5e44c82eca515609c10a725dc0897e1af15e5ccb596723e0b4538690ce16c2b95706646c6799a6398512e0fe27c4c863086304458870e61ac1980d0cf9951161bc2e8074e42744a85709a1bc2e83b1860e40a80b27229c3983d58c8b8210225f85b04e19f4e4830bf1060f418821284ec83f83102e0ad4719a2ac3051b30a6d84a94119e5dc9b9852662bc3b86139d89)
(k 7 36 0x964586a8a510647c3186132cbf28254c8d87b0ea1543b8189462aca38931221042fc9508a1544183f0e61ac3384103605c0a86330430609d9f4e4da9610de0ecd998b2a658c6b40d81518e2fc0c89d0c60ec37a62644c28a712a1fc3d8750be164a09b62041165282e86317e46c2185b36a674659331762cc57883052508b5372644d69a52c231c3f8750aa10422c4e8550da1841f83b0322943784107207cb09023544a99a0db354e7)))))))))))))
(br 174
(br 98
(br 157
(k 8 40 0x33a5843f9f13926d4d499330a55c4985f1922f4389392362644b8b330629cb181af2bc1b82b04a08c0980b335a102a60cb58bd1921646a8990ca1541eaf65e4f68910ee0ea0ec0e80b19a2142d80515629c508630861fc3785d0960a4609b62b460c3a85906e0049c8951222142e85109a1142083d01a4e4b085303655c3b8350ca0f40e8ad1c230421819172678010f61d43185d0820dc668d514260c4c8db10a1bf2cc508790ba0f40486b0ca18c21ad246d7b0358bf2bc3f85b0aa10c148cf324f695b59c2f4788a10e21bc3683d0720c40298557c08d1867259d45285cfd9af32661cbe9631661d42585d0b6154218f32c2669ed3422f45c8991221dc31a6e19a3245d8971261ec3b86d0be36d31)
(k 9 62 0x679fd3ce78ce79872c62642c83f07a0ec0e80d04101a015673de7ac219573461ec398450462c630c609b61b4da85d11a6bcb095f22e29c3f8c1bc272457d7d12a0f21ec3685901a1141f8052ce58cb084307a2f45685d0d20d41181d02255ce115633e14223c1b81902e559671221dc3883d1aa0ec07808a3688b23cff9c137a5c4b79570ae3244b83b0b614c0a8771aa0f49c83102e1c456891412714bc8550322e45398626c1a43c89b0e225c149615d4f68bd13203491e7081b02a16d1ac5c42a83105205c0886938227c4899522e30409ab65e43f9613ce054cf0cf46c30dc70e626c1acab3ee5dc3185e4c32c247c3789b11a578c917229c4c87b28c15e3345389908a0ec0e85933c3d8770e215cb308b00fc8d26c0620256d02e5588b0aa668678d61746a8990e214c1e83b657ab63c8a73cc2ccb78192722e45582f35a05c4f89b0aa25cd78770a6354648f117a244428710c60a31161c40e85b30c0f81759c8f87f2be2642e92a15656c0887b1922b46aa0b3be68cbe9632ae2643886b0ba16c2a83d0760d40b80160c15c0b65184b8325c4179eb35668cb795f0d61141e82303ab482135e5d44c9632721c41f85184fab6865049fd3de7b4d79933065c4b78f32721040f8192c257c3d86b0aa0fc1d8790a10f21141f83d0464bafa29c30c128070022c60cca12360c41086a4a15f4fb86b3346a86084b8950a21041782b04e0940580528cb796317a1ec13c790a6d29b6a38192054089862ac4b88506658c3d8d514e2443f83f51c25cdb3926848b98b30e5ccaf8cb18e2644984307aa98c49712d280cf99e93ba72ce489b2fa58c3a8650b61541f81730cb0a253ee63cb98311822143f84f052668bf172174639ed2be6844b87719224c388630862ea6a9c117a6acc591715f0ca18c1482154cbc9391762b44c89107a9b9852d608d54d31))
(br 112
(k 8 42 0x5d59c6db0a0648790e230c4988b10616c2b84b07e074b785905208c00ab606215c1c8b30da164148790120141e4188192549d81d38233d089b559cc68ab14ec282bcd19872fa5bcb59630b21142183f07a0e40280118e5856714e26c3981d35608d754122354116755c5d5532fe45c478af34a2ac0b8a72c254c8b87f17a18c2e8550520ec0898f3ee72cd79832de2cc4185b07e0f47981899e58caf82303a2da0d45085d03a0244a99aba9e9382a39e101685b0a20ec1c8255d4a3504638730e2274e09b52fe08cbd8f31220a4038810ae684c695f0025f4bc9172ae54c6784d0420743688d0f29c84a86499a5a4f49e138e704bc8ad1222343883d00e9b8254b081912e14c4e83934a63cc182300e004b691713620c2483d04e3244287f0c60fc1482118938a7041480115a6a49b8971220f4f30ba15a0f44399ea398b2726346597d30a5ad95)
(br 175
(k 7 60 0x5d46dada88d0f9f93ee77cf99f13da78cec9d70d274c459ab2de1b41d8f10b20cc1780d11a1bc3084f09258c1e83505a04c569aa264318cf0c310e1943185709610c1f82759cf497126ea39a131a62cbb8bf17624c0d217c1b81f10a05c0885fa6e6a9a13265f4b89632ae46c6d8a110e2043986f09a12c1ea7661cb585a47f34a684c79872d62f43681902226cbe9631561cc3785309a12c0bb0a5cc63866aa62ea9c8cb)
(k 9 53 0x2545089110a18c2e84d16916608c618991221fc3b8570a61340f80700223eb3b2a72c558a751d009af13a684c698b30e5c4b596107a2fc5d80d56114e2643296915a284488790ee0f25a49891b13a0a44888f1121c4378690b215c288350560da1442684307a0ec1c82303e004f108ab39714ecb9806a06c5d98655cb89170d216c788830ae02ccd2de67c988991221dc318214dc9c80c13559b02a6684c9b646c1e8bf30232c5d8a71262b45c88d0de07c0d8550760a40c80700a1c4d515654c6585704e08c0088b17e1fc9b88f15a20cb791b14e28c438810e61a43084d07aa09712722841084dca98911061c43485d0a60f43f8d29a33365c4b78612c655c7986d02e6da8e584d091b17e0b9255392622ec584ca86f17a2b4508790da1849ba76bd936884be80b967d5b2a613c0f8ad042724d49952fa5ecbc9632362cc4c85b6249da0b31a61cc097f26245c78b0a1e62fc4288b14224c3483d1ce2bc558970ee1b4be88710621d15a63cc49572a6164148f317a1b43486107a2857b2fa7d4f69af2de46cb085d51c658bb0e72fa2cc458a71261b42782110a1ac2e8594e4c2941332605754127bc16813079192244349692a683cd098b3125ccb58cb18e2fc5d89306a18912e47c8d8c70460145f86306a1e428b0a2acf09a934a674b88f313e714a3889504e09810cb1222f45685d08517a2e45389f13a25c3b84f0ca1742983d01200cc944278cd0993312074c28bf17631c4986904790a58ca38890de1440e80900e00c008752e246c59a827049b02b4cf2046497f2e65aca991b17629c4b8151221dc8d31a3c40b19b616c2c81526c579771e21a42486757b2cca08ad12e0b54718e2ec0f23f85d0209965bca38c3052215413063ccad871332304088db59cc69731672fc33c468971221dc3885f0860b55704e8910b20bc67861066054568970e21a42482d026a38c7192a99aa4c56d))))
(br 76
(k 0 0 0x0)
(br 157
(k 0 0 0x0)
(br 182
(br 163
(br 106
(k 6 36 0x13627c0996709a0cc1881b03205c0a8132cc893346787704a1c42980116515a2941e835049eb38a704c19612822e4568750d210416811)
(br 115
(k 7 24 0x4688b0fa1a42c9330ae274298510960dc18829046044018ba9b63c44f80b1822cc3780ea4daea469610ae4c4608330222a44e8710ca16c1a99278ce08c33125f4488170de035ace01c198290225688b02e04c5399e4cca3)
(k 9 46 0x278a311a0449c8070160b4068011920dc2b81d0a205c4b8530960c40980559cb09412d45389d0b21342082130c8b8bd1221f43486318a224a987917b062ad20c40097122e19c378f12626bcd48570862a4ab2b61846244d8790ca17c2183d03e0445e8708790a204cc50a30f21a42f8410a21342183d03a16a08c2d84b05613c238ab0820740d81700a0549b08f00a628f15d42241781f0363393133a304c313a0fe23c0d8111310fa1a4218330625781f0be56c853342e86b4b308607c0a81116f2d257c0b95707a4c4788e119230c2c85503a044e296a3ccad8c10fa1e4318610960c313e044af833046035a90b210c1e81e8430c6184128510b21141180700a12c8b15619c1f82143f85f2d4608630c212c1e99a2e575056aea2342984105208c02b3e1941890a246b320d25488518601a334559613d279cf19e10c671cbd97d15a45c608a702a519311571520543c88508e0ed711920b45e877314e089105d4ce9892fa03c798011c22bc2898a054b088d07a6950a8c31122f464887335069c938219c309412724c4218ad12220c048648ab0360bc7f48542a21c6684b16669432971392674799411c229c4688910619c3085128c4e4ba91f12220c058510960a402b2a6043b81d6442e4388a903223c2e84f0960ec0b8510ea98aad9af2a610c11821ac6604b78c90ce0fc15208c0e80322c1f8bd5d4e4830c6b3025e4b79311e62e42187f07e0657b2e2b399e1821c42683305a0342f42f4cd15707a08cbd8e1056134428630d21842c855012548051e66243b87105a3047502399e5bc0a91f34a674cc98f2be624c197f2f626c278171221f42e81101a15335a7a4f28150d67041e9b532e2443e8f26946684f0960bc1480b2e26740bb7a5843b85113e146328051565a4988e108a6a425cbd04b0d214c078913047982d3144e86182d03a0ac04805002304628a9654db)))
(br 152
(k 7 43 0x244b51b618c238410720b40f9790e231505a093de7a4f09bf0ce324348bd1121f4308790a219a2d4279b510669c4988f0f61d4449952de5ac3e8770e61c43384307e1142c90a5047146287337e5dcaba2143a7e4f097f1120f4ca98d156274228870fa01cad2f618a214c13722eccf9832fa2ccd29a333a61c798af)
(k 9 54 0x8906a034b49973c6754d49170ee12c0b80b32ca335656c4986318e7ecfa8a93c272ce39613365ec609711061cc2196f04db1e5a4ad8491c206cb79c12d645c788c111a22c348630826442a4c532a16cb89e12c220c2580b1922746a99a39c0ea96ac7aea5a4e08f310664c619e93c6784ee80539a71c069a93225f4b889d0e679c318072665dcdf9bb23e1922244087309e1a43084b0920bc1481d01e00d5b30e46c6389111a1dc0c2b06b4ab6518db0ea96a89509a0f416644c39832b60446d8072de1a43386305200cc29fd3d26fcde91f15e244b49c33465dc3b9712d64cc5189d59c36c06247c25946ba85d4b79967f4f39e33826a4cb95b122194088053127a44eace784e596b54cce85bd5319e184788bb1662bc4f8570922b42ac5f8930f61d42d936044d5504bc9089025a8c513616c2a80d17227c0a8011221c4228890c60fc1881137a5dcc898d30e6043089d18229c3c8750e61a42085a8c513a1842383b02a04c0780d2f66f4a90ce0f287c3b97f196194028e70ce1d50a9f93d26a40c88933a634c09c913a204308510660bc0e88736c17e628a907a074bd0cb504d39ab176694c59832c246c3e8af08d0f21cc308510960bc3d82906784305204cc4933062cf94118a31c308c12fc3b8750ce065b1e518590aa1442183f07a0ec0e80d1cec184504631e1d41381b0deb1e6245c8051863cc4f82d1821dcc503a6d81b63c8432a56756c55833ca917a124178051c21b60b403a82422b08204b510a1f4338630c214417b32634bf9175d53905a97e1a4208111222344487d0b6154b38f10db55c5cc2a8ad0b60bc3c9611e226c4487d0d218c2083100aba9b335a634bf8ab0ce1855f)))
(br 160
(k 8 47 0x1762bc5186910202e4a50fa0f4429b62ec639f304a0856739609cd59a530a46c5589f1360a3214c285507a08c0f807002b0a0f34e5ac788b51662b4498770820a562567112daa1d41e824ff9c537e1a42c83704a014e69cb35668cc696f2362ac5389f0fa10cc28770821cc1d96133c9b93315e1d4a944a82cce9770a2124178b793902a2f41682b04e08c0580900a0345a4d29a30a60cc0698b31261cb596326e12c168250160142b4b091e46c6496a0840399d0ce4cc148af03390e11c568130ee2ac348190820fc1d82d2360340580714e014cf37e28cc18f303b8110125199617414e4a91f19e32c3184907a0a41382304201c0096731c17c1080502faa61841e82300e294379ab04e004a90c30aa13c148070025191b36ce1)
(br 181
(k 0 0 0x0)
(br 156
(k 8 44 0x36c31845046054078090b654b323043a84f0960a40c8f10fa18460ca987326d15a0937a2e417ab6254fc9b50921e42884104a95356c1451f754c68174c88b915a12444885306ad99d1e21f434879366104d7997326634c397712a184c796322e1fd5f15629c22c3a8670aa1242380910eb085a8796b49b82d44288310209c108070fa1542483305a08c09b320d41782901e00418ae682303a005532f6034dc83d37a36c6586308e1041887933a1a433861384be8b303110582f0460740697a29c0299e0618192d41e97722e19c5282110a20c3f87d0c61842e823022034e1664c18b90f60fc20c67c2884908608c0b81501a4b82d0561523c8a73f26d8348790ba144f32c22360c43d8a72c24dc998970fa1042884f0560a40589b1e22cc578496b42a40c80b0a213c208ad1661241780339d47)
(k 9 40 0x61aa65ccbf8c110a18c5f95b2f245c798874dccb97d2ce20c8f91b1b633c598af1462f233618c20ab62b40d4b882f0461462b4648b90e61141d89f32a0fc1e82303a19f13c60841076014cd1aa1dccf3065e41460bc1181d67cb88d510a1ac2c83d0aa0fc1c81f0321f4668791565cc8d86307658cdb26629cc50c523e5dc9991b1922cc4f8970822b4578fe19a9b8ad83d84f09a1241dace104c19172f255c1a81702a29c4186112e224438ab0fe10cf305e55b5ece702104a8890c216c0f81b02e055993d6094e69bd34a58c4d9530ce1040083d0520845398606a1845985502e004108ad15e1bc33823366104bb8c90c60fc0e97a83c3e80299e1360a4009e670a8e32d9734256c2f82933a254c79792d224c378630920bc128e112e3543b8710861a413ebd98f32a5e4b995b12e24c4596354c6a55f1966ccd29812ce47c8d8f31b633c5786d99112a0db26c1a82702656d5f32a54c798af0f61bc2482f0518b908e5a43e8770b21142083f046074048ab14e6786184f05a09c029b61a4c5029385471770de33c658a707a08d855845d8a5)))))))))))
(br 154
(br 123
(br 152
(k 5 25 0x5a937072644c59852fa5e4558610d211c1a94d16e2bc9d8b10ea36c4b88b0ce18caa873)
(br 155
(k 9 46 0x9b11a224318310f6c585b0ae07c2180531a13cc498730a6043585306a0bc4a855a9a85c5a87b06f08b2fcf19d932e3045584d0b603c479a33261ec8d01181122c6119203456a1308a04c3b832b56b783b99f32e63cc39853523042387f0fa13c7989f0f66ac5886315ebf867d794ecdd9b50eb95518e1eca686f574d58172fe6a4f29c33726dcd99b132e644c298316a2c45289109abd82b4c91125645a9a90baba84584f06a0cc0faa608f5bcba8932be03c6487b08e1dc338550260340ac5a85b08e09c378ad14a154269752de244a68b10f61440baf63cced87d0cd936638d33fe54d57354cc8b314617b0c610cae9367f4ee9d336e2a4d582f35269ccb9951e6154d883f0660b4008b312e24c3a8a11461cc648ad16a03b936b78851922043a82d026004598a907e0bc068a714625c4987f0e618c3085306a0cc2aaaa10e1cc2b851032a9809c1dc519864d8b31a67fce99531e61cc1982f55c07712eaf9869d9c25c40fe6a8630ae1aa5d9ad3362bc388510fa2a41766a91e74ccb88305a136638873562cc354d98a912220c3786d0ae4a849841274798a536e6546484516a0fc068a71461ccf1)
(br 76
(k 0 0 0x0)
(br 182
(br 106
(k 9 49 0x13664ca68cf16a2443184d0665bd553d271cde9bb36a6a4cd9892f63cc5788f0960ccafe535333f66acc398517a1e4c09c52f623cff9751c21545887b15a64cc89772ca3c4698cf0eeb59d517668c63ca68f30a21041882903600c5f9991e2384268c706e2c44482d0425944287d0c615c1282d55506fc4882d66c3b8610860cc3593e0d4499ae84cbb8d310a0bc24c068012b4493aa5bc01927c9b64c0d66640b81302202c678c708a0c43b8730ce1941180171c7329a114ae9872ea0c43b9551e200c638690b207c0489d10a0043e8630a20bc3d86706e65c4d9936ecd084b10613c2396f2fe754af8be0fc0de478730ae1241f82703a06c0b826d9b5543e86722d009df39e046c061141881902e044058032fecea174227acf39db2ea1dca68c137e68c1b9972b2384158b50e21a432851046034009551e62c43e8c75ec2c45e879026034009b6ab9a70ad0bf95a9996f11e594aa85117f2be12c239970b61055718221553)
(k 9 40 0x29c4d8872ee23c4185708a2fcaa9711161e423859801384f09df3aa734c997d2ee5c4b28a710628c4897b2d4e788b2aa1055715501a2cd6f34e2ca2244f85509e0ac1282117e2dc578a311e0cc458b30ea0b448a7257417e25c2c855082a68b51061f42880d2aa69ccc9770bf11e22c2c82d0ea9c8631928743b9ad2ba1149d32a6245d80b5572a623c5d8a912619c3186108e0d4649cf35a69cce98315e1a49c8bf14620c2898218209b05a2caceaae60cbd12e574d399127273cd68bb15e20c2e8570a246885002d5702d59b17e1ac2983f05e02d57704319791520b4d59852f65d4648ab2f42784116b54c429ad3122ec5b87914e698166469362c40c8a907e0bc1681303f85f08a0bc28819086ab89134223c0996a6544e9ad16e2bc418790c61742b8a73c411a6b8e10a66b4c98c918e2244984307e0cc1782d01a0040c42e8c71122143285f0860f41b8155acd59a737662cc29832f22fc5d8b715e2ac4b88f02622cf303d630c0d8031ac09aae4e4518570866ba0335a64c4197b1c231c5b8af1562143b84103397a624e29bd366684ca97f2aa4e45f8d3046384638b111e214418332cc3c99e136244168d736c39806123d570fa2dcc586b15620c2dea999e614c18032be1069c8af12e1530ea19c1d83503a044039921bc3485f0ba9995d112709f93125c4638c117e2ec4f88d0f2154ad))
(k 8 53 0x19e31c6481700a608750be1341681335c177624bf064cc180d0e6004ae91a33c648c708a03c3b84303e05c6d9792ee20c3d83f0c60cc11ade5ed5f2d67a4de8704c71262143986f0c611c0a8d3066c3489511e144178230261849d1222d50b8cf08a5753b1168440b8111bf534da8d318e10cbf3caab9ab0608922fc3195929a33c478330d219c1b83502a2bc5d9ae6dca98ce84d04e5f8c90e603434851046064a68af1561f42d81702212c008290921140d8132fe85d088533d6794d58792f264c378632b254c3d8435ac638b712e20d33354548a71020b70022d45283f05e6a81aa0e4198c905a0640981101a0055f2d56f0d555cea9951522043a97d1b61842a835384b8939)))))
(br 121
(br 106
(k 9 58 0xd30aa0a411ab6604ab8e118a2641ac5d89d1321943184b11e15c2983531615608c328ad99b26639c3386f2742280b19e08c008cb0e213c1981700a31c2383904207c0cada1941e837022ab97540a574188a52f26944c9650a65f8551b62f8f11723041762b44c86f0a60dc13ab6249b311669c5a8ae9330fa9d9ad3262cc56cd39853022ac4c89507a35c59ab207906a02427407a1e557266e39cf2ca31c0f84b3c286d089c52e65741857935a5f8be814d99af35623c148db09564c598930a609c4582d655c0b8112fd9f2ba794d986708e644c28b30526b4d59930b610cb28e10fa1ed3b1335655515d1591322342e84906e27caa88b0aa08434c2582702e04d571566ac8bb3e86c3c460837042c59c735e69c9d9b33626145a80824d97e88d0fa1542682d029f33ca74c3398101e6ac7087d0f61bc2d8ad98e79ce79b31ce6bcd18f11822e45988f11683cef99730e2ac2a85308e10c1382332608b805595bd37)
(br 51
(k 0 0 0x0)
(br 98
(k 9 55 0x36df9ae15cbc84712613c13843336624bd9711922143c8730a60ec159172fe5ac5d8350af34d8314a33d0d9e336e6ac3f86316d3422643f84502e045910a25bc658a90462de6c4d49a7346684658a91a62e44884706a1520542784302ec39972e2294db16b0b6be823aea794568698430460c7574db2d619564427d8319137e6e4db9a132e384698a507a2840bb3e84cb796b152ad8b503845b0ea1a43283d06a0c411ababa85188b5cc598ad8db2ca5fc7096f05e5acbd95d22e31c0b8a911614c2284307e0f4698cb1822d43e8230ea5d459871022b68ad0336468950325943f86f0860f41b82b022208a91220c4d70ae284ba8b50f21a4b6a053e675ce09a31662b4538851a65faae09d0ea1cc38aaa1442583906a06c0b8112ae2cd5935a2dc17e4e4578a11221f43b8750b214c1a82f04604c0882aa5f8272742d9752722e43a84b0860c417813022ab8952b26cc649ad34e384638b735cc98bb1962b5330ab9b63c44287b1663245d8330d209f0860f40d8a702a18c2f85b06611c1780336c5f8bb16622c3daba4cc5b8b515a2353b0312c8b36b69830ccaba22c3999130e2143c8635fcbd9a916d3065c43581d5d4b999316662c4783305b4bf16622c3e8770ea1345c84905a09c10aaeb59e93766dcbe9b135a6acd39852f22ec5b8af15a2953115605faaa26c488850221ec3b85b0a211cd306a0a4ba88b0fa1d43886f09209cac8ad1464ec5281a4b366c7899730a5c4988b916e27d37)
(k 9 64 0x9f01e0340483585f4678851060dc0c801554ab93115e25c3084106a06c598c9152244448052ba10e1cc1386f0a20dc1882503e9d9b534a1a4638bb0c611c5b9825f9ab1561f43d8591c264c3b8087774448790ee1cc378090d61a42f85d076004a355d9119623c45821c698cb18e15c029895b45f8a11121e405e54d0d63043c8350fa1141c8233243697d1121bc2e81d1c27b4cb85f16a0345cab61a4459ce32cc49712d634c6387313e5693135a2dc5581ecc899d32e5c4c39853063045c87308a0345a99231c5b8230fa15c298371662ac458890ee0744f8970a216c3783104a15a708594dc5d88f27269cd29932caba98b16684d06a053da78cee9db0b66ec4899131210cc39170ba2d4398630660b40695a2aead9e732e5ecb58b91161dc328aba6269cd29993264cc5d8af13223c9d9652722843e8570a6144188252aa27c348591ae4a84d88d35a2ccc28732de2bc558a70f21845497b0d20d41126b8af03a2443e9391666ccd787935a6acce98114e5ec5b8ab26e5bcae94d152214348610820d5833261dc318abb2232c988bb11e22c2c93a05196b2ca45c538571421142183f07a0e40893701201c02aaeba87112a074d69ab34e694c9885316614578132764cc658c71762dc5589912223c459e2294ac8db))))
(br 120
(br 152
(k 6 35 0x5d04999e5e8051ceba9c136a2343c86d08a126ba94634c6085116a294488850fa1b4228390460740a98aab9bd32662c4593b3d22ac4c9533f271cd698513a60cd297d)
(br 155
(k 8 39 0x11a29a23c0c80334cb798101a2c44388509a0755936a6a4c8869aae29cbd3626542884516a66ccb97f2e64ec5189f13a20c3e84687255906201455cbd8c116e1b43182f01a698a90722ba5197a30cd885108a2ae5a98518e648a51121c43781dca98910ca644b9aae5fc5b86105e62cbb89d1862ec5788d11614c1c81ac9b1810ba13c008d315e5dc478830c20b43b82303e04c068c703e80b002628c112620c4786508e0bcbb276ae9b72b6ac9ab30a45c5a8136588618775644c82f5fcc295f2b631c4186309e0041365888f15e294468830e21842f85d0b61641f83905e0b415b826acbb8b55bcd5)
(br 182
(br 172
(k 9 43 0x4386f0621b41d82301600c6b2fe5dcb591718e2dc4982d0321f41480914e2ac0082ac3e86d0660b41481b016358a709a064098b162c599e130a60cb893315e0d30420340088d0c61cc0886d0521755713657c5d8473ce6ccd39a330a60cb796b032304228b31622ac998ce96f176194168c12ea248b735a22c22c35c4b88b07e1a41c8090e2ba93311a30449aa62bcc5069ab64cc618c116e1a45888b10613c1c83505a04c4780119e55c599710ba7385dd9f2ae10cbd9730e65ac658770a2324a68b314e104579ed3b66cc109ad34664cc69830ce18c2a8852de57c558b110e20c4087d0c21140e93a03ab58670660bc658c304a0142685d0b20d41882d03a0240089117a2498d0ca184068d743e11ce29b92ea23c4e85f44a7f4278bf8330021cc1698b06e634738670620746b9d512620c3085554c5d81b42a84b0860e41a83305e0b41482504207c0c813022ce8b315620c3286109e1242280d2ae0054d30608d30c1982d19631c588730ce18c308571ae1142182903205c098110160053330a2bcd5)
(k 9 39 0xb98cf14625c4087311a5895d3725943889c89caea594548891ac5d8af1021f41180f2f622c4d8851061fc3d8790d2194c897515214c4e8291aa5bd0d962ad9b52fa5c4b59170c22cc37e2e856d9f05e0940d81902e054078010b2ab60bccf3be45c5997b18e29d913f26d4c98e7112060b3e248a90521f4378650a60c4c535cc491710a2cc53869057c1782b052094048c102a01dd5124d32fe27414ce7436855049c52a632cba9625743386102cc2181d0231682f33c2cc179a65e82cc0c9ae32cbb96f22e1942e8c518226c348010c7126004348210fe1dc3386308e0d40d88319286d0a9533f679cbd8b310a1cc378433222489d355573060d50675bc35d5738a28cb136a2bc4693945285439a1140a6e4429a12a6204678c314e16c2c83902a1aa2ec2b8d71121cc2283d5d4ca8710c217c16a9a0fc1365989b10606591312574a986508629c5487d0e21842f85b0ae1141f83905a1741ae5a8c11660d44786314625c1185d152224348650626542c85708e1141caea1dd573f26145d8b71562eaa689d36a1ccc19ad15e1e487))
(k 9 50 0x3da0c44e59f2d65e9e32e245c4987326635c2883b06a064032c78e71ae194508c3152234428830fe1dc3985317b3622a44283b0420354d0ae1440f842992589953121142f46484560c05d2c4bb97122e324548412ae5eaea0b61f4488750d21942f84b0820e41481100e3c95d0e219d01a699ab15e07c5d55d3f278ce09a532e654c497f2e64ec9989f0fa1dc258d70f21cc548830e21b42b85108a45c9513a22402488910a1f43c85306212c2282f04a08c0c81301e03400b3ea6962065a9ab7ab21c454c008890e61c42b85108a0e40f8775d430817aabaeaae93b3540ba8c518222c3182d2f4a131e624498412ca4ec3f8790e615c2883b03e064ba9b918e2843f8153fa6299530e45cbd8e71061943083305e5344c867122204319e32725955733cd282f53932c4e9e733660cbb89b12e2543d8770ea1c43480a1565390920c406b3a5c4648c71762bc548950ea1c41b8172ea1a4329ae0679832e25948b88b08207c608bb15e1a41c8293143c8670a20b5755749988928c18aab9394127c4a980d192264418650c21541f82f03e94218c5789907e0c40c8112f4f39a533660cbb93312e1ec4e895112214348671362043a94a3162845287507227402db9a51aea1144688b1061fc368135f44888907e254b5))))
(br 76
(k 0 0 0x0)
(br 112
(br 155
(k 9 63 0x39a1e4398690c61742c85708a1041a81d03231cd59ef3be74cdb8371062bce69cb15202ce487d0e210cb12b661c3989110a1041f9a14427a4e79b114a1e42c8570a20b413630c2ab4a2bc0086315a214368690ce1641c83505e074029aa6544095d5bcee9d50c20ab2f50da15412174fe9e93ba2dcdd8a512e20c3e8790e61bc538670ae14c28845046439bd07d28caaa9a6e4da99932e64cbb91718a1d4c88af9bd0aa0cc1685786f0be1742c84f0382c8b3ece9ef3ca6e43184f3c277ccb9cf39668c3e97706a21c428810e2194178250065e430ab634cc191716e1cc3385503142781700a2dc1c83303a034018af7048b87510a1f42680b002cf99530e5dcb98a50e615416b1629c28ade17f0eeb795f0a2ba9dd30aac8bd85709a075532762d415b5bd750a684d56c3255d2fa78cf09d516a65cc0b3e86d049e736664c319c704f564da95530654c30c528970c617427afe76caf8671832eabd8ae85d09e0bc588ad4ed57)
(br 170
(k 9 55 0x2f27d4e59ef3c6774eb9d136a6b4cb8a705e6c40386b12e1641c80516632c5299330a2dc2d83b11e22c6188515654c9d87d19e17905e05c0aafe519c736e5ecda9af35a6143283d04607408b3629509a0d402784ed99732662c9d8730d61142182716e1dc35a0bc0095f275069db39a6d4c88c90ee1d42f8590720dc1981902e0440298633c55831036272a99b635a15d0fa4eb3a834a98c907205f06e06c0b815664854524cc5981115e24c348ceb22814ee9b514a1d42c831254b58639aa34ca68e71060a105a6143193b11e1ccbd8b314e074009332d654c6a8cf1921d402851022628ce96d42a835029ef39a62cbc8a50ca1642283902201416e0bc0a81302203455b3e62cb99772d633c428670c61641c81d06a0cc1680119613a15c1a83304e044148d639c028611666a8d30eab7ab22a4438810aa1ad2ee9c8d51561541897d2f229cb796b27624c3c8d3192294428750ca1642482904e08c1081100e004b5)
(br 173
(k 9 53 0x15d0ae1443d96d08607432a294be88f1121145095e15c3c8568aeaf2774348231622a4f49cf2d66f4d2819022684f195914a1e4398451aa1942b8515fcd18cf36ea688731e5dcdc99730a57c704bd96b2ba2441f8790ae1445b434849082054ca83b03e064648c70b20fc1c8951222242b8510f26843082d01a01c1363c8bd01a14422ab2a682096d2d601c528cf0c631c168950f215c2884506605d912fa14d2ea50a1501a694be86905a6d9970d50660c40b8113156f16f12a5a85e53319e2d4548a511e9d9170ad0c20cc178250062f43985fc4797a1a42b85108a08c3288b96f266224308d51a631c5e81d12e08c4586500eb6aea0664496fc458b55b4b12ba33a0836ed750ea0fd7d38e3ce2f4e49b73465ec448650b20dc698610aa324418870860f41181d17f0c21642a83703e06c0bade33c5483336c0de21cdb2f62a4488890f21c4398650ae144168231aaa693b02792e0940880b16a0ac1381900a1858355c3144a8910fa1dc398330e215c2280510e2a61fc9987b07a2a46d43a7f4ec9b934662cbb8cb12a1f43285904a0846981d02a2fe1940e8071a60bcbd9b95d4bd1756f4fc95719e2bc3b8730e215c2282d9830461b610c6783504601cba98a63d5d32a2140bfab2084bd674ae94d10a2043e93a509d13620242a4408870fa124238072b25eda506f4652f4a508207c0682c45287d284f09d134657c9d84d03a274c189139271ce09b134e65c4185d19e34cab96d07e0ec0c8950c21041c81f01a024ad0c78cb0fa33caf8a512a22c3281d6e4268430022c4248092ba3c85100d76fcd48870a6b69a52765fd9f2f654c698794123144a82310a58857dcd36e654628793d654cbf97b5d5129f93c6704d08a52d539)
(k 9 48 0xde5bc3985f116998cf126244448790ae6d42884501a33c618870462cc998830e60441996f2be19c3084308ac88519b685d08a053ca78cd19950d20fc1281d1a62243281481a42484307a0b412823036cd8c33150b8890fa1dc3a865274388a90db534ff98d1020b3006518bd10e20c2282332a075750b108b28cad55c08336cd198b16e0e406afa1ac579cd34e5e4698ab1260792c55f3e26b4cb98d30a5dc598812ea14422a722be0dc138cf05236c3a8730ca0949c9e939a24c558710d65ecba96f3160cc088af26669cc197916e0b4704518af16e10c2e99316222c4483932260c558230d64e4d089111e5e9ad30aac808b1e4328610be1642083f0721cc1681d02203405b22ab9aa0a32feba9c73265dcaf8830ee1cc678c71221341f96a03f8f632c568d31120ac598a91222143e84d2b21142081d02a00c319624cc678393725ecd59a7316654c288110e5e45b97f2eeb5833c0e8ad3255d09715a324548690c217c2d8590ae14c1f83905a0440783d02d44199e1eca343664cfa9ab30a2dcbb8d507e57c5883397705a09c068055bc35d335d42ae1f43c8570a20a40c81101a01c028653254d36a03c9aa15c2883b5bcc5a093fa774ea9b52d62ea34ccf3b6654c289310eac86b85308e0146295d41e13420a093d279cf19e13826d4cb9953162442289d36d53))))
(br 106
(br 155
(k 8 54 0xc486506613c1b83104a0a40b81301a1a400ade176baa1b4127a4f19df3ba76cbd9a93aa71ce29bd3766dccb8b513e2342e8b90be1641a81761341982103e06c0c82902e458590ae104178150260345b89f0ca17c1d81101ea697e854bc9931826cc04502245adeaa9b52ee2bc2280f2fe8a5079f33da77ce79bd0aa6cc5d87b09e10c0f99b026cfa0d43685509a0940e5dc378670c602cf09f73b60ecba9d73aa734dd9e536a6144f87705e0342fab269c4995327617e18b1661b42e837052034bf18222c3e87b0ee16c2484704224c8d326784c08550ac93b2ee05c2d85708e0dc0980116620c2481f0f61143bb3a604178932b6214ab9171722b4368690ca1842e8550660c41482100a3c824d592ae64c8b9926bcd595305f9928850d9f1392684c482303a004608b30de154108b92ae2f43485d05eba8ab8035555d)
(k 9 58 0x8b14d08b2ea03c6480d5bd0485b0165ec4981842580711a05c0885b0b20a54d2f61ec378670c60bc1180b4cd5b38a664bb8c1172174b28b7056d6f5345b8930e617459ab26d4d9997326644c698116a0bf0de0f42d849274198950fa1c41b8c101a0045c86516a1a418833a6459f29a25c4987b0ce1040980b12c2f9df2f65742793322e1bc468730c60bc068116e089633c4682f6cc8f0ad89217cd717b1160341982f2cc5953b55c5bd049c53326243d97f2ee36c608b90ba574b28bd34a784da9b335e6b4cb993322634c08b716a2cc3984f5e42c4308570aa11c1d8350560a41181117e12ac78b70ee1cc724c09170c20f4058052ea0a4ae87b1b60bc0a80d16e2543b83101eb798d2fe04e2ccbdaae5dcb2ae61bb26c1780d13307203d5b39e2e43082d022d6f13e25c1cada5746484907a6a4c68613160ecc38530be6c42d84f06e6d89554cd8b5ab9a2b44e8750aa0f3e677cec9b930a5e42683302e3245a95b38a1044d81902612c178db0225fa093d6774ed8453565fcbb80f2a635c4f93b19e25c4987d0ee1241481793b574b287b023d9f3825bc6b8b30c61bc178172fc4987d0f60dc1482755c1a501e5f8b71664e8af0760a44b8930ee14c08b2264c6985b04cd973ca34c3b81301eb78cf2a664cc296501a4ec6b89f12e24c2f83b56555))
(br 94
(br 153
(k 6 27 0x15e62c0c8b31522340299131a5c4068b916e6bc5a8810760dc1a81d0bb01e6b9570de2fc2721742983756cbd9824ec6188b)
(br 155
(k 7 31 0x5d40680b00ed58c93c271cda89f3526940299d2e62744888d1067042d8591972e62c40e80d2fe28c4487d13eac856cb78b310e084548a712aa683d00e2041883505a08c0e80d16e5f8c117217e9d827cc954c2bcc316a1660bc3581b0920fcbd83d0226bc1b8b503a34c608c313aab86f)
(k 9 46 0x36c178135bcd58a31728b5109e336a2844b8950ce0ccc585f0166ecc780d3ee76ce989f1ae33cea97708d1822d4408ad1622a57b3ba75cc39390e5b460ac0b813022c7f0fadf8c10822cc0f81705e76cda80f31e5c45189f11217c2984f08e0b50360640e8fe22c4084103e05d97026cda273d664cc38c30ad0be13c1b82505e04c698c11162186d88106e17c248330265386b016c1c82903e074038031fcd71a630c598a30820d40b8050025bc539b71821f42782f05a04c068648bf0d6034c989b1221642085f8ba534ed8b136d310609b635d059d73a6034c99872e22d4598ad11a2042f8435ccbb8cf1911822041f8b51520c43e87504a04ca982f0f61a41e85f83302e16c2782f1a604cdb2b217d7b55cd28bb15e0a35744888d0b210c34a1842d801352ae9db67ce98b100097567db119f22e0b40586085b1460e41680b30c34c4888507a5d4418810f61d42f85b09e0343042080d29a2342180512217c27b3e479db08d1f43182f2ee2a40de1d4298b90da1a4338650c60d42c85f05eae8e98cf1160cc0e8c31621b40594d2ba25c3f86900eba94218723c5f9750b60bc318cf35234c0798f2fe5ccd755c2f6ba96f1aea98ba9910a111a13c0c80d37266cb2a0d3e2764c888b67c1bdc70baa9a0bcd888532230454b7a68c535571650ea1ac338475b4ea85b10e33e2bc139572ca574339531822e42f80d1530720b40e80735c2db1e1861ec5785b5dc15e588db34d3913933e89d12a0b40a76ce99a71a62ec5789510a1ec378370d610c0694d06d0b610c4281911e1f42984d15e21c4186317cea841316324bd9792e245d5956cde8750de1ac318370065753144a7c4249df3b2694d38a10d2024bea1b3f6784ed9c73622cc1189d12a244df855d310c617c1181d59432eabb027e4bc9ab30a1ecbf8bb15e33e644bb8af1521ec2d87d0ca9c97b2b22dd3b)))
(k 9 50 0xe25f8a90ee1842d84907e16a0bc2a855c871621842883f00e2fc4f8390c60ad5b3165c4b29170624c57534a5dcaa93316e2cc578971572aa45c1e8a107e0dc4b8392a6054579ae17e1842d847234da89d9336b49b80da2043082901a1d55705883905a0459f5345b85f19f18206c08aba855049531660fc548a70f619c3185b05e16d07eab85f6445a87d2b50d8730620942b815e0456d2ba30c5484507a0d4118bf14265cb88d307e0c42f83704abd8b916e25c4985302e0872b42a45986307a05c0a85f0162fc4b88100e1cc3386108e0dc1280355c3b8570a60c49b16f2fe33c0c87d0462c41389b1a62e44080d2ee5c4608b512617c2295d2ae0facea0937a65c6b85133215c2983104aad9655d46445f8a10be5750d8730da15c1f83104a469a5176554c902287d0be34c3a83d15220c398510ae0dc1281d2de79cf19c73826d49d8c30a60d4468bf157644cc8bb062649a53424cc4888f1ae554578a10c24a830cad1acbc9ff08a7f4f69d136665cc99771822e40687d07a1dc1f8b71021ec2d953276254aea1b37a694cc9551ae2ec5488d0ae1441299222c448730e21bc9d2b236c34859))))))))
(br 156
(k 0 0 0x0)
(br 166
(br 102
(br 121
(br 153
(k 8 44 0x70aaa6dcab9370fe1542aeaa8a51db5ec059af342634c19812c21d4b78adb2a0ae0c41582103eba9b716ec49ef38a0442de20c0780b18e28c4287f0a20ccaf17e60c3a8030b6154138bb66cfa9590045a523c368c768c67cad96b0ba12c248470065640c81145c5893113e2ea254da98d3065a41f9312d65847b8c70960bc578790be10c128b728e6b81a22143cb4a2bc198ad0ea1b43485d0820dc1482714208c1080700207517601c0091a1ec65aaab79a12ea844f59dd3b675cea9bb36a6ac7b8a305651c588d726227dad0a53c40a38f2578095557b2b62ed10a033ea2949b3e616cf79ed3866acd489f2d655c568f118e2c44586b0aa10c6b83305e07c098030648391b56d3a66dc9b82d1c232cd5)
(k 9 44 0x1661742b85117e0ad09604c43851072004d35a4ab0a613cf78c18370062dc9b03f9a6c69ed0622aa5d41b83305e0b4c48da0be20cc704e8b715a1e42e81301a71405b167ccc7987106e585b19d08606cb98b314a1f42383b06e31cbb336b780dc179c2bf9dd3b619e0ac23c6d81702a2de5b9e31922c4579dd2ea6ecdb98105633d7b3b675cb09371ae0b30660b56f19e2bc3182b3b65ec7f1461a30fe15cab026caf16e60c238390660b40c8110023555537a6e4db9a11e258cac85d04e34c2841382503205c0981159cc0af67bc6b8cf0c48ae21c138850f61e42e85b0720b40d811002354db38a16702e034359aa58cb08a31422043185d0861041a81310e35c6784d9b66dc9b822c06807002468ad162604b19592dceb8678ad0c600c378452ce4dcd36b4bead212a59cc097d1e22b419937575470162cfade6994719e1f43197f2f65b4b38db15258d5b28e20c358310be16c9b2ea7bcae9db3a66dcd099f2e645c6886906a0bc0980d0e618c678c706658c298d705a1a367cc785d34212c3a8730de11c1897f10a5ecb696322e1f46b8cf16219c3197556cc688b2d236cc396755cb596519627c2340a81301a12c5fc2884f07e0ec1c9b60bc02835d5516223c4688b08a104b298b3065f43085f5b4235a50f238210c1f8393060bc0980d00abd86496e2ec4284086d0ca0e41a9e22b461c5b8d70e61bc2882f056054b286d17e55ce29a308632cd326e2bc2c6d2aba2ad31))
(br 123
(br 153
(k 8 46 0x26d9f0d20b4458850ea12c0e831006604ba8c90c21542083305e09c56afe7b4f19cb35269cc598930e2c4528630a615e316bda073ea78cef9dd3b670cd98550f613c1d9c231c2d21ec2784706202c638a50fa1541982d02600c56af602faf6578c70760d41582703e044e13962c4e09c33525644585d4dc5542b83114a06d6b1373ea7cced9c337218cd99a934e5f4a38810ea17456b6e7bcab88704d96d08a76cec9d33966340683514a0bcb98613520443a98930e1f4168e11922c4188550266a8b336e69ca385d0b60cd8f2a634426c428650a6104028bd02600c5297328e3243480d16629c438810c61741681b3c46b931)
(k 9 61 0x9b23cb30d283903605c0a81166c3f9a68b509a0d3d275cc195f10618c2f8cf1922dc3586706a0cc1380d06b1521e43682900e0045282f31216c288390660b4048ab8395557b0e604c5641f83903e034398ad2ac34c2a9a68a512a2141a6acaf8434027f4fc9f305a17c2a9db39e72ce483338e6bcd49833021040f89d13e1cc4d95a5cd029ed3ae74ce89b12b2584ab8a50a20c40980d2aa6a9b902d245b6a1b40c81500e2343c85d0b211c1283d0ae1442183706204c068d114a125670e619c318333a60b40f9573c4f78528650be1ec3a86f0da18c2e8510860f40c89b06a9895317e29ce08254aa9310161e43185d0ae06d4719231c548690ce14cd723e0bd82b01a0147963c3f8730be09c0d853ade59cce8ab0b7936a396113e07f1161cc328610ba0640880516235c9b5a43620bc1682500a124698870761bca99a133e59ca38cf4c4398d755c26c539531c233c42aba1626898736c15c0086502254c648530462c42883d03a04e638870aa0cc1680d14e5cc378af036825046084038010223595530c2ec62c3e260d692ba55d7b0b67ccf693611c2a81f15a1840981e420af615c2783f05e07c0998b1fcff9530bd15a75cab83103a6c4ac81f30654c2884501a2acd30ad0aa14c2283d0622bc690bd2c41543e8530a20c41180d0122ec0f9926240b78de6187d07213c0f88f10a15c9b0610222c44282d0d21442583d06207c0e80734c2a83301a5cce1354224278390660b40f80d0a512a1cc2d83317a3da0d2e630c5681519219c588550a2124138210221fcb31591623245e8850d21842283f06a0cc1782d026034698a73da51cb995314a21c398513c42aa708852c22fc588870e60a41281f02a2ecd12629b96b))
(br 95
(k 0 0 0x0)
(br 109
(k 6 30 0xb684f09209c04803042284589590a92f4aa9e91920da4a86109208c4d84f0760a4138210320048f17b554f697f2e63245485b03a0ca3381f2c228c0398633c3e839)
(br 107
(k 5 16 0x1332fa14cb588705a34c688cb18e2ec3385d1424c4af965)
(br 152
(k 5 16 0x3289f0a20a43083d05a004ae8310d331e184c68c73125746582d594529372662743e875)
(br 178
(k 0 0 0x0)
(br 155
(k 9 53 0x2b40de0dc0895710e4a8332b668cbe96103a3244095f0ce54c5886d0961241582904e0941182100e0046a8b49751dd07e0c4088da28cbe8b1092478170bd04201c008d52bce101b45eb3a6aa030ba024195c13da54ca388708a06911e0f4f79ed3ce6acd39a925513a2142a2c45486d05a0a41080700202926c26c8f0a607cad8690ae154288330620b40e80d354ab84a81d00e004248ad1525085d0a9b16ba9c25f4d314a20c3e826c7086f04a1a43083506604c069aa844d597d1622045282f05a11e26c028891061f43c84f0920cc1682904e08403801284ba85d31c5ec698a314221c418810b21f4398130234358350560840980b5ecd38576b4e98a31926fc419a92fa55ca38272ea5642a84733607cc588708730c2f657afe708850ea5984a83c44d89d0ea0ec1698e51c588a511615c0f80d354398850ba05e2bc5485d07a01c3a81f03a06c6181534cb7029c3b2ac43857092024549590620ac009572a615410806a09c1081d0360b4088072841eca702ebd80142a7cca98d50920a4c304ab5a6c4109831461244e8292cc1aa0fc158170220057b2c21242382904207c058b215e5b9d714a20c3e804d8311e0bc418170fe14c2495f08e0a405801029883254a995f0ba1241882904e08c10807002d6a0503e5d42ac1782d03e04c06b3e136ad95931d5502f4d526ce59d338a6e4db9af3366c4d597f2e62dc4e8830f61141a83305a04c569890d20bc068a714629450887102174bb02b8af0920a41097f0ba13c1e82d03e05c51809002b496100e57c1395313a1641c8332b20c4299332ae854ebaaa2dcd48ad10a2f4599c21d4ec9b931a5cc8b88b0da08d23ca51061f41127097307245c5687504e084c71762c4d1)
(k 9 48 0x19660cad8650662b4318295b42f49b40a2942883d01a6a8b741a7a4ec9d338a6dcca98d2fa29c518a110e2042e82d1732b62942989b11a22c3686b0ca18c2584707655c2282704a01c312bd8b115a234458850da1040b99f08e07c439532ea0be021c5f30c408111061f436863086104198210263db362b44286b0ba62c1c8170a90f665b5ab79fd3b675cea8c90cb16620c6889511a124198688ad192619d731a2dc3196118f1aa12c2484107202c1985b986aaa153ea2aa29c4386d10a14c1c8cb35269cc08a901212a215029fd3c676cea9d71466a44386d0c614d613ba2b464b5a579a3065ade1aa254368490560a413b5a2c2a98d1aae5f4648a510e1cc579fd2d618ced9d52f6234198fe7081b41c83705a0a41380f01601c00ad231e67c3188306228cae89d2b21f42d8590f59a62fa004e10b23442b85107e2946b3de7b4c185d16e0d31422942c8475ecb18b1152274458871062043e8630ba0fc0f85f14605d1b2beb39cb38e55c4d8330cf10e59c2497d2be2c4419590fa1e43683d0ba0e41682904e084038050023555b06189b07a2b4428630c210c1f83303a1b49516220c3e83905201c008d50ce2ac538a56a49989f0f60830b20e43e8cf3ba654c195f0f2194308431126aa0538a6e4ad95910e18c2f85d0ae0f41980d14e13a22c2f4548ca20c3e85d0a20e4649c217a2a9a91a228c794b334289d0f9f53de79cee9db392224148210f21b43085f09610c1a81f03a034f135e6a4cf9730ca564ce95f2b647c3185d066064384ca80d1a26993313a4297d0eab6822d673061f43c8670026ac2e83105a014999a558410209c1e8a92ae05c998c90960aced82503a06c008af2da57cb3af68a4038d53de7b4e996110e56c8f81f35e2f67b4e595f07e6bcbe95b1520cc1895734c136bd96e75c528831692ae1745b8471aa3244284f0720cc1681f2b66787d55547)))))))))
(br 153
(k 9 51 0x25c2784d0462f93ab68af0ce1942783904a01c098750aa11c1b81713e24c478790c20fc198fe66ca388b0f60c43e9593ce75c2d83d14a254ec9b70222ece99872f24dc22c3c81a59f1642da013f679cf09d736a634b494713e2b4468890fa09415b5ec3f12e35c528931161eca386b254de9570791b49b057ade638688ad0ca1444a84311e1f4078750b6154188bb02f8d72fc648970fa16c2582f0262f43d98103f97e2cc2782f0f63444b80f2bcc19410c95d4ed8750aa0442f4428730ca15c2a831022588469550b61540889f1261ec0980f0be5dada7ccec9d302e738c303284d0820cc1482501e0342343c87109a0642283505206c0b81100232a0d41982301a00430adeac8ad02ab68c71121ccc19d93a269c4c87507a75c9ba053d274cd898d14a624db8133c43c432c4d8550860bc008ad162cf8932d65fc8b8a51862fc5596e54c2fc12e2ac4f8790de5d41a96e004798b597e31cab82fcaf63ca0ada78cd88a50118152bc6c4c185313e05c429610c6654bc9593361bc7989712623c4182b04604c0897e7ecfa9df2ea504ab8c70321fcf59d92a616c258455546b9a70bd96e6e4d398d31661c5288b0ca614a098f1e61fc398c71e218c5f9362641d50e215c1e97f10616c2783904e08c0c89d5ec9b3fe7ccf79d33966acd39532823244b8850fa0bc1681301a34401a6e7b84e813631c3db7e2dc58af67d4798cb0ad08e2cc3286305e9b95e6dce18111ae54cab9a328224c17522c7b85f2bd8f0560af1960b40b8cf8170ca184218390420540780d00e014489ce55c528630aa0cc088c71e6ac94115a1a40660bc148230421240c80131cac9b134e55cd1b0654c3682bdad1961640a85b0ae155755bce1)
(br 155
(br 123
(k 9 45 0x34d9562c2c92288cac9810f2084bf8c91621840d8c28da87d0aa0d3e67b4e49b72821f4638770c607cb9a1341e77cb09471061ecd599b0a39362c43e81f2be324428630921842783f06a0cc1681301a2b57b0578770c64d8f31621842a83f06a0cc1782d026034569c23161341c81f0022aa3a8f319214c5886311e1944b8478c916218c2882703a06cd33da504168358590ae1341f83505a07c098092fc1780d1a22ec19a252c213c6ac2fc1882d04e08c0b80d00619d7b28e54c5f15e058847062c7b166d4b996128e504618af1061f43185722cacad208f2b4af86f1c26042989f106504578630622f6604a08a512e18cca936215753b60e20cc698830ae0a4578bb41a69ccd96118e18c2883d97b38e194de9c136a69ca399b30e5ccb09591e62bc4286331215c2985106e2f5790fa7b411a19c2d84f08217c9b1061f43782f02615ca391e2f210c1881902e044d101a0590a21041981f6fcba84305e0b4d48f30ae034e12820950c6004d33fe7b4638512f25d4798d119220c0b97eae84d817dd55ed57)
(k 9 52 0x30cc797f11a55c4287d0ce1941a83700da69b16ba8be78c2b84d97f10a1f4378652c42dec185bc2f8410b20ec9b2ba2cc2284306a0b41081300e5d88f11a14c1984a88f08609c5b89911a15c2a83706a0c4c18290460840b8070026980d1a20bc33656c6489f1762744c84126c2783305a04c0684d86b1620bc68b06774e791715516232575126194ae87b2bca99ce6f41a255811e1642683703e18ce16fc5b84f18e1ecdd9b936a634c19850ee4da0d1921a41982d176584ad89904b22c5295713e1d559069b164d95b40e77ce484338e1ecdd9b535e5fcab89f13a00cbda153ba684a986f1862944183b1ac3e99b15f16444856c008b122e2943e8c715a22428936479ff3a66dcd597328e184228350660b40983f87b13a16cae8c918e04c6189f12e55c4994711220c3e8610b20fc0a8af2cc1780d1a27882f64889307607c0c9412ae3244f9368ad08a0f416824ff9ef3d274c3c9b73562145e8890425ccac8d115a1842784506a0cc1782d0260345b97e1b32b44b8571260ecab94703e3c4648850ee19c2d8550a6144188230b1060c592445981d0222941c89311e0643185309a07c0b89f2fc2de4a8bf0b6154d326c26d592e63443e817cc7384f3))
(br 160
(k 9 50 0x2ce6941a9ce7241087509a324638510622cc4b8931120ec0b80b2c66ccca9612aa54c6589f0bd2ba0544c89712a24c1d9613ae6ecda9b335e66cc69750e65a4b28110b62cc1088909e0bd07a0e40d81767cc69550ea1ccd89af2ae32c4c8850f2135632a632463936234b591f186294308468db18e05c0891f0e616c2984105208c0996b13e1dc3a85105a035c7563d6326cf73a26dc2bcad9610b618e2bd8304203cc8f0ea1c4158170223695a13433aae92a884f69d517a214338530a20c4068b12ca5841b9550ae06423c0f81d00e5f8b359c06e1bce72aa5d42996719231c3c87106615c108bb0c61842d83906a0bc16877026034db18616326c588730c20fc178353dc8f9a6047004b12c5a0f2ea3244287d09a17ab69f33ce594d98c30ea2cc5288d59ca991f34a5ac8b8cf19631c4f96e46c558b78af14a2143b83b16303685107a0740c80167c20ab658a053fa2dca98c30ca0fc1b4ad06e0c40b81122c244b142683c3881d41a7dcdd9af30e5842991f0ca35c418cf14a1f41685918e1dc208350320540980f01a32a55c0095314a2343e8650ae154298cf0a21241c82d0321640b807052ad9832d62146595559c5585e81d07a05c038050c702a46c738a50ae0645589b1122143e839254aaaea0842d2598e719e1942a83f042054ad8a5196214104ab8850d632c528650aa1241d8290460840380160cd58430955d4f691b1562c4790af3dce10d8b0a2b6674b495319e24c1280d1660bd2442683103e06c0c87d15eb38a516e588d711a1841083baba6547b8ad87507a0857331a2acf1)
(br 123
(k 8 36 0xd30de1a40085909e1d4389630a20c46d05e23c3e83f07233cd49a53426045b8850820142c43f84d0ea1b40d8190d20843284500234c0bebd81126c136ce91258c4e85b86b0ce16c2c85308a084088011b62742584707e478cf2f4ca82d0260341222757b31e624b195f1e60e44b8930e6114178271b668816ebd8a52c61fc3b86508a0fc178f63cc4c8f112e19c69820ccf18609c0b8131acf79ed3521cc2dcdb126b39d717917b19227c1482704222c368670720d402ad27fcfa9f33de24c1796737a6bc3984d16905e66c6786706ad69751a61fc309db2aeaa81a2488bd0ca16c2684107e0cc1682b04e0840d8190fe6d85eb367f4e48f319e1dc338ab01ab0824cbd19220c2884506a06c0980d2be7a4f19dd3ae744e79bf32a574c48e12aa3cc788570663446785f07e0b4d7)
(k 9 45 0x8346c3c9632ae5542a89b009d7b1ae27c49883026599810aa574b08ad07a064488c911610c3f85f05e07c5e8bfaf67dce79cd396724d09c336e6c4d799d3025746b8ad13225c1eb7e1622542380f016b38530866a4499610931664583db567bcad82f2bce701ccb683b026034b18bd5ec3083706235c6887f12e24c2984306601c589ce22c2a82f2dc558a50488a50c25548f8250820840d9c2234598ad33c0d624c2b805564e69af3566a4569753fa7b4d197909a1042d8271ae2dc1680109233c2747936247cab85530c0b81102b8ab10a24c398690b61440784d0861041f81b02a2549b0aa0d42f25884dab65843985709e0d41882f02e58ce73ba554678b723e1840b100e00c009c2b4ace04c06866d630b10820d40a81301a5ece1356324f784a8110b68d9666991706d2ba684ca9812ae20c1f8af14a27c4686105a1f42c4f29d93a6734d59a532a6045e86107e2642ac2b8c31161ec4f8931acd795714a59845813022688d7012d672b4ca8993126048b8851061f46797f2e655c4f8690b615c288310260346bab6774f10d7046084b38550a610c1e88d0792bc588d119e22c488ac88b11a2241c8370f219c3285b0ae13c1992e05c0884587509e0f41481301a02cf10612ce5843781301a554459a6798011b3e6b83b2dc3681539c5e8ab1a669c8f91b1a230c528610be0ccdb))))))
(br 88
(k 0 0 0x0)
(br 170
(br 141
(k 0 0 0x0)
(br 102
(br 121
(br 153
(k 8 54 0xc10820840b8d20b79565ac7b8330462ce41b7e7a45d8b50a613c2da13c2397e2242f853086479610a921ca38750aa0ba4dc448850660b4008bb2dc4591a1f40c81102a91a31c3a84908609c0b81302222d9b2b23dc058570a2104dd9b333a5a4688730de1542183706ab883f0c95fd0a9ef3d2784ed9d93726acc998d2c22dc258af13a2541e8291713b664cb084b5ad059df18e6fc479af3161d4ac8a10c491a31c21819022b394735c0d4548a310a1cc368490860ac1381b03205c088f607f0ea1a41eb8216c008291ae2d40289d05e22cc482d3165d4b09370f632c638a510a144269470820940980d35416f2ec559591ee14c1982b032044659a226c5bd7b3ae4dcec9ab13e16e1bc0986b09a10c19a762760cc5788715228c1589f0de1e49b8f676c3142b83b06a0ac1381751c988a10cb35dad0c900692a04105a4289518e0a45a8750724080114a354e898d0422a4af0352dce1)
(br 101
(k 0 0 0x0)
(br 155
(k 8 39 0x34c6b435ae78d6c062a4da9a6468c709a18b0a656ca38c91820045485b14a20c2884d06e2756f0b72fc5997f2764c43eaee1362343f8b516628c4e86f0a20748d10204c558f728e31c4587b0ea16c2a84714a0a40d30d55d23cba9af73cc196110610c2c655cbf16628ca38c702e04c5288b1061ec3a85b0aa09c55847052da8a3afe1340cb1215227656c3e86507a2ec4081b11617c288292359b05bcab5dc1f4109bb3722843085510a644ba8a50ce0cc178f675cea9cb36a1942598927628c2981fc4386b0ca1542583906e0cc1681f016b7805ac49a63143a83300e2945184b13a224428830fa0e48f16e4ed9f03f8b323c4181d2345bc558550660b4ad9472763dc2e84307a1cc1785f16e28c428650a63782b016a14c1c82900259a762141e8731361942f85d05e3f84b022bf9c21692ae2d452831056074059593842f85d0222ec02a2ac0388b0a6134148470564d9a63246384305e6a89f)
(br 99
(k 0 0 0x0)
(br 152
(k 6 32 0xc10de0660653b39a634438612fe0e41680b36c6489d0a25b48b83511a214408610be16406aae574be96339e66cc19772e65ac5f8bb1662bc36cd7)
(br 157
(k 9 42 0x16e254398871021d589234348110fa5c44588508609c1181d2b60640b8131b6824f79e90f631e2fc598751161441581d02e1cc5ec4f3ea764d99652fe05415c6f34a64cac8a11361fc2687907e06d6315e19c648b196626cc997f15d1fd149c703e46a2143a80ca398b3ea7ccb28b53de7b4e99cd37a6ecad9591b622c3584d08e10c1b82f026044d50b771428c5b8b510e20433841076064548af33c3dc548a11160e44287b0ce18c258430560740d8110160392bc508850fa02c2d8570aa0ec1a81d01200459823574fd9d30d61942e8db38462c0a8af19208c308790ce63cd287f4067d4f99ef3d274cc695b2b233c4382702236c5086b03204f3545b8a30de2844086108220c9b18a134166314088396642b82938a0050a86b0b658cfd9c71a2174664b71b670ad20f70e621cad819022146629612ba13c248170265f87f3d264cb482719212c4d87b0f219c2fc5a84d05e0a4138171161ac099aa1b618c9f0169423545a88710205ccf0b338557)
(k 9 38 0x10197f16e1fc3980b36264c4183497118205c678ab1161341980b67c0bebd8699591923043389b09e09c1088910a1e42e82d022014db6b4784609973260e58910a084de9b119222c448690aa1746942a8016548d422715009ef2ea1340c8468d36b4fa8790220d72341741a80134cf69d338a22c348170262ac6d8f6df83f99f0d619c0d9f515c17c3386109e0b40e8011663844186d06618cb6971068863056154248475ec1982d092c497f3be21cb89fb3c67d4f79d7396154679830ce0d4f397d0a20ec6887d0f211c21ab622c8d0e181767c379c52fa1f4b086d082144238c91820b4458870ce18c0d8b315c0882b6469ae1742d8590a21341680903e34c6d88b1ed5d1522940d31edad5bc1ec6d8c90fa1e42e88333e64cb08851a622ced9d3306344b781155c166324548a504e5ccab1a235c608570aa1342bd5b5dc0248151643682b2bc598a51121742b84f09a12c2381700216656c8b8c114a1f4eb8830e617c2883d05606c0b2b489d11e0043e8510820c41595e5742eaf66bcb08db1164d9f319e10c1785980135cd5)))))))
(br 153
(k 8 37 0x5fc5b8730c61742983b03631cab8a50fe10432cba866c5f2a623429c1c84904213c254be824902d69bd2b670468986b79fd3b675cea8c90248750224085a8650a60e4189a21066b4cb152234dc89506392a6a8a50a11061bc3286108e0e413815214af0408650a6144208290025784f0760d40497f06e0ac0895935a1f41c88518d05a0342595900e4dc8b8c91061cc218410aa2945a8a30c60dd531aa3141989528e4ec468fe0fe6442183905e0b4558f64ec378a713620c1993733e674c998b2e651c5289510e11c1481510a2dcaf3f654cf73842545b46d13702e0641b46b13726d7b14a104bf1ae4c45d971)
(br 101
(k 0 0 0x0)
(br 107
(k 4 14 0x36c3d8352d6594ac8d31a22fc598af0ce58c638bb)
(br 112
(br 155
(k 9 27 0x15b06e044009a62de17c1b8d52d45289d10618408112a4da2d44681ce18b714e1545088905a1856f36a54c33833056638bf875062024cc9990123143c82901e02dad42e7ace29af28e3246ab621846657d0ca28e10c1c8370062146ab7a14e585633b6bd8b18598f66ecda95902a354618a713619c2d85702e5fca99e528eba8a31db0f21cc3081d0d98f629c3e85309e0a40a87f2c6bd84e84f2c22044aa29112294419361869d8851aaab8ce8390520046286901918a0946a9fb3d27141c831422f8a0f4126f43c811051bd251c6887d0ba1ad7a4c70d20c41482503a0656110a2f6094bb98903a6982b97b0ea34c4387d0222143c8392faf08bb95b3164ec8b8c52a628c378490221ee10c1181f01e54cab82530caf9e73c220c63828c510bac4ba27055d1610352fe1941382100e005b52ae0a41181864aafe59a153b26f4a99b1312204ad85d03a81b05a0740680316a10c1e82f01e02c04855142409533d28a4f69910ca2481258915d5844295b2b26886387f2b207cc59632fe55ca994727656c5188710a1ac328570720cc1288d1f569)
(k 9 52 0x2cc8f059cb36244287f07a1742384302203c5842e847086044528612a41580b22a91a30c3484b022014009427dcac82908503e06403902314d699e5dc116618850fa124238353ee5b8248b707e29c2598f3dcc58af1560f72fa3245b8811421341c99e3444e89b0ea1242dc4a8750661242081d01a05440b1231261aba60c3144586195e6c459a0f3ce754d98c904663c428830421fc3e85d096074142408d50820cccf0a3344c1ad218c1e42a8432b60940d81701201c18c29c3285904e559d13621d42783b106c4a0937a60c088c910a1f41c9b616654c119b32e6584ad8112b2294338612da1f42e8510620640b8110160259d2fe70cdc9b718a1e4318552ee5743a8290023446d97d2a61a2d88694227f4ed9d73aa6ecda9892b64ec5482b5ec2ee2dc1d8ab11216c0c8a707205c129865186987d09210c138032d4cb91f0ce9b13121d42182101200d7b047b36174109367cc459ef39a6acad8408753622245a83d0520440096107211e6a9b90426189d99f0fe21c348a315e0a4118012ba5cc108850c61741f8332dc4187d034989574fc9b12b2194409b61aa884149893ea5b4dc9592a67b86282f83d0024688308912420ca316a12a7b9a2b483f83d05a044038030ba1542383b06208c0f8e283905a044008c31662bc3c8231aa012b497d1925855d3d66e4d999723e2d4284813da2a4cf1c5362674bb97d07a169664bb9732c257cad95923e1d43283d0620a408801354c88a914a332b7aea19f0ba0f41782d02a04407833192698698810720643c8b536e64c2a8332e65846483d05205cbf8a912a3dc0e98665cbb8350260349d87d05b48926c2f95d23e004688a910a1f43485d0aa0d45183305e0b40980d5ec1865d44287d0e61841882b23c3fab6294418630ba98603f14e1a43080f22e30d9b426834f78891661cc3383d04e00c8d45a57c56c0d49db32575891aa67823caf9866daaea38c7))
(k 9 50 0xaf84d08b0ab85316a1ac2d84d04ebd8c314a2140d96f2c61bcac88b0fe9b837abe1165a44183301666cac98306b09a654428c117b01e0143f4427bcf69832c22bc018ab02e574e688b3769d81788e01b91abd96b15674cb08af1161cc2682f02e00c630262be15618c1e9af33665c5a88b09a03d3b0be0ccdd80114a3f9ff03e19d0620640a82303e0055d3866e4db9972ea05c0996508ec497e02b574c18310420440396313670cdb8bb32636c5787b0ea10cb7354548a12e629c8f80acdb54cb685a98311e2144087306211c5087d0d218c0980d0fe0d412a0345485b36c0d86f2ac254448850f60ec0d8db2be2945a96e0cc168c941e6dcbb9672a62bc3083f05ea381525082f2d60645b99b0de9d96f2a618c2f9312e25b4638af0b612c2082903e6781ec238270460740d81702a03c0580135408adaa3a0f3aa6dcd597d2e259ca993123e33c648871022a4348630aa0d41982f05a04c068bd83301a02c2f96302230caf835316508b707e29cbb96b2ca184299a614e688b3))))))
(br 123
(br 104
(k 9 53 0xb52d2b38b510a1cc3085908209c1180514a07b635633d271cc997908601ca3a113ae72ce29bf34a5fc648750925bc318330225b86f15e614b9845032274368671e612a2143e86505203c0291a16c67a1d3d2714e19b936e64cc29832f2564a38c908a0840c81302230c3da7600cc597f2e65a4b08db0ea1242182302e2bc25452823122634f28331865fcdf9b932e614b996b2b218c1081116a5baf654c6b823cfe9f33d677ce69cb38e6bccd99307663cc19572a60a4a38d70ea18c258271e6468af1c2998214b582faae2c6bd9c531659ca384707e04419d624bf0b6064bc829042ae87515d3866e4cb9910b2614b095928e094118a51b622c3a8630225ba76694c197f2de5cca98d70de19d5f18e18f2fcca843326644c196f2ba54c6d8370520446787518e1dc3786315e1a42d857897052054b78630ba57cae8c100616c4183b1b633c638c30de094b72ee594b18bb5b43843a84908a0bc1181902631c3788b04e05c4b83e8350422d4188170060621f4a51c251c3a86157cf68f30229b91f)
(br 153
(k 8 49 0x2bc3c8490424e9c12b25044f8970b60e41b83102e0440398b5fc3c97e4a9ab45285d0aa1141a81cff9f73d676ce69b53265e4ba94115e27c3d86f0b651cac8c716a20c3a83906e0a41881702201cb72d20d630c1b82b05201ce13967243284306612a565039b13ca1c42881b41a824fc9f53ba724e19b532a23c128c10f218c0686935a2d4108850850621a43f86f0c61842184107a23c6d3fe7ccf69cd33655ca093712e1cc3281c4328e15a49b42e8443a91a0c104620c3f87d0760ac0b81551cfa9e732e1ccc5885306174298b72b25044b863002c8d22c3684544e7e40b9bb372654ba8f30363246086308208c0981fc2b8530a207c068030620dc2680708e5ecc7815234608490462bc418190262ac34863086359db2f25046389716e26cbf5b41ac4f8cd9366b953)
(k 9 45 0x18b19d00681cfa9e73b273cb09630ca564428268c313ed69751e634c22c6183703657d5d0c303605441b76c9a230fe1ec2744486f0ca1742d85909a0e41b81106205c428ea15f62cbf43e83cdb9ab1920cc0980d09b0ac84d07e0cc4f8130fe05c4197e1dc3a82903e5fd5f15d55cdbb7e31e2ec448390461a4d6a2941260cb5a113d266cac8792c23cc428450322ca1f46d8850f21d4398310f62dc9b3ee05c0886102747f3b271cde9b53360dcc18f319e2ec5784b0665f8af88d0ea1240cc118010c216c0b8070b211c1a82d04a04d895ed5d38631e66c3386337e614bc96116a25c4586508a08c0c8170220146749b3e67bc178130e63850aa0f3725943aad204189b08a08c0c81301ebd8df80f00670cb59652c20dc5a873136af9e902e044bf3de7acdd9b51c21f43d87555cdba765cc8f85b83d05231c618bb0ca0cc108010b1936136ab9752e6c69c336e192ce82d5046b867567312144e69cb38a6d43a83906e0cc1889738e70cdc9ab34a65cc89732ca47c6786508605c088d316a2ac4f891116134238452de5d56d2a60c1ada156b7831e2d49d26e1d432859062b783b02e0446980a8b70ceb695f0febd8931ad0b2ba9db28218216ab69410ea1a423aae36c1d95f12623c1b88b1060840b96e1b4358670ca12c428270320444f84f8f30de004478b712e19c2784704634cb4982504399570feae93683cdb8333565dcb99672a633c3083f06a0bc1681301a32547)))
(br 112
(k 9 47 0x2660743484d23e10c1f8fa083344628c304a01bc5159c6189b0ea14c158094cd079852d64dc628050b647ca096657ca98430771ae45c628c310a14c218c72dc31c358632be02cab2741c8d30ca0fe58cb095f2a64dc5585f03a0ec8f88f0ee18c2182d1a21ac328091ae26c448830fa55c3d8670b615c1a91a2c234c3d84910a3cc6587d18e67c3181915d505673f2774e285b2fe10d9d3da6e4af91f36258c998750d230a47c8b96319e32c6386f6b4f282502e4dc135a52a62d41c8b4ada294328f20c493a55c9d9170b20dc198d314a0c30f21a49d59c9505201c009bd2da33c6586507205c08b225e416613c4b84328e4ec9b8d718626c4986f0ae14c268ec96f18a25c298752553311e1e4009850763722943784d0920d40e815012005630429a20af634950924681c4f69c52f224c299471e61d4a983500e99a1541a824f39db39a6d4cd9973225dcb59692be33c1d8c716e23c328370660c4008d35b40b831c218410024e93727635c5bd4742a6d46788d0ca0cc148fa47c1c8115640e7196294458850ea1cc2982109209c128070020a49d2dc558cf1061f43383315b0954ccc711a1941c8b517408f0f24a8c515e1a40e98e4dc8f98930a5fcbc95f19e51c738c31162143284907209c108191a62d575)
(br 97
(k 0 0 0x0)
(br 143
(k 0 0 0x0)
(br 175
(k 0 0 0x0)
(br 115
(k 9 47 0x2ae254bf08235c079930fe0442d86f31e5e4ba8431633065e40489f03603cc998f03a55c798410762d42d84702e5d459a6e134b29471261dc3d87505206431a20c3f85b02e1dc950d102e04403b2343715d6fc079e530a044649792ca2d44887109a13cc69db3725fa7610cac9732b60a412a598d10ee33c3f8b50ca1742182904e08c1081702201c00a8e45c16612c2483115e194478850fa1ec1080159cac96913e0ca8950ca0c4bf59c649594ecf384332656c9b875052999535ed079ef12e0cc1781301b2762d40b89f12617c2184e93635c1981105793607a1ed3b09f09e0ac1d8350660bc1681301a5d84360c255752a63061ecd79b53265d4109732821d4ae96f0ee17c0b81115e35c5a8930de0cc2241d96f066574b18af02e0446b8c90be05409b162ed079652a6b385f9e93765dcba9652c254c1d8210162ec6b8b30de0bc3f83302625c3997312651d0a979086ac8292dc01f5044183906e51cb71920cc088bb1321b43285f08a6d808a0ec952ccbc9652a633c5a8630022dcd317622c2188f0d21341a80d0ce6b4b789f04255c3980f2f635c1981b026114bc81934a324ba94116e12cbf1b6644bb9630ee05c0889b057b3e54c798b30fa14c229750420455d1a65fc678750bfaf610c1d83505e0b40686b9b63cc5a893002a380856742582f0860a4068054cc9d2ba874ca9571921ec1b81716a86d089b93365e4a99933225fcbb96319e2bc3a8650b612422819026044379a25956d)
(k 9 48 0x5744e8b302224c5584710616c3785304e0bf2340b81100ab487b16a6e4da9b1322504c29791165d4b287f0ea0a45288f09d0760dc1982700e00c11a55c6784b0720dc19831192064528690ca1242396308a09cae97e10d3b40e0a4e395b2b236c0b81113307a0ec5a95d06e05c59c8d51cbaaf60bf12e23cac93722e35c388d113e2644593a504218cf0ea1940b81165cf797319631c178131572ba764dc98b0ca27c5d8330225fc9b9b132e594b184702e076d6a1b22e33c558a518e33ac19eb08664c3e84f1161d4149750b315e7a4ec9b5316174238bb0ea1940b8112f65943e9610a211452ace09f0a61449d0ae1d42f84d08e0dc199b62c6ac8d71960f61bc6085b1562143f8232de32c4f88b0520b22143e84709e0b41184b0e61bc2f85309a22c3f8210862bc17e3593b3264dc3d85b0962ec658c715e1f45588b0524eb3a5e41bc4fab25d43a86502e045332e60b38ab02226c1388f04224c792b2764e68d73565d4118a50fe664ca9892f20b40e95e36c459370ca11a6081751cc51691370de01c6382904e214318610865ec168bf574f29b936665cbc9652b255c1a8cb16a124d30ae9651122d43d84d0869d80bf6fc9b34a65cc98612c65849b8930f611ced8274ec2686f0970961141a83304e0640b81101a00d330860b44ecd13725e5893de614b796b2b222c698d719631c178130c92ca14c9d8c70ee2bc998d719e2cc4f8830fa1942884d0860640980f012a09752e60a58d0358132b659c138170022ec2684719626d049c516a6882119608c0b86f06e04c048c70c20cc5789f0a61342383504e1fc5f2b25f9790ea16c2182911664d0d9eb0221f43d84b28e34c3b82f82502a02cdb02100eae9772c633c598aea825956d)))))))))
(br 155
(br 123
(k 9 40 0x63c69c31ad21d412a1ac3282f02a2c86f0b61541983104207c238372ae0dc3f8690ca0a4118070f61d43786d08209c0b85139e3584a8470820a41386f62ced9c910a4d84a8770ea1bcb98650660c4178130f6319d32a63441f8d48850ea1041b8310d638abe66cb0817a274148070f60fc19a76af8710ee5bc3a9932fe5d4b08d118e2bc2584336a1bc5a547336654c39736941ec8f2823cc62c15e1a4119e24d85943e1843f8b9336695109c934e5845580d16914423d412c6c480fe9d8d63343884939e2bc4e8012fe5bc798850de074a39e92e63242b9573b658c2895317266c6883d8f30a21942f82f01a47941234136a395310a324169a518612cb78f317e25c4994111618c1782b3562ecac816416825046074618c110a0cc2582b04e00d530a6c59a6024abe5d88f15e7e4f79ed34204cba9732de0343f8750da0fc0c9573fe6ecc597f28e2e4378531e6504a98fa14726c619752fe5e4b99530ee1c49d8830c21541f8350660bc1681d0260340e2b495a2bce1)
(k 9 39 0x34a359812ee05c4c8270260343d8690ae0f40f9bd30c6387d37655c0093b05a2cca399b30e654a98830c22f66950ba11406774419892c61d4328b18830de17c29b826acb995322e114068c488f0c21442084506a0cc1781301a4ec1189d0fa56d8b2ee51c348ac87d0c21642a84506a5999a34418e15c2984f0224d8ab87f0c605c3e85d0ae1141c82d0420640884f0af16e31c4187f0fa18c2e82109e0d41682903ab4ab26ac348ad10a17b51c0364db7e0cce983d2f20d4d596f2c231c5b8930d21842a82f01a2b43b86334ce10790861041d83505e09c1080b00a3164eca38430520840296e84d019d92ae54c648990d21942e81101a34ce72822e430aa098b0c2604bf9732c256c648c5186304378690ce18c2a82704601c009530b20a41095715318a1b4338590c60a4008c717656cabaf6884f79ed15328e0e41b82f0460055f2f217f1061a43084705a0a4068013c5591562821841697b2f22b4ab869385750275632dcc097f2ae83ced9b52ee5cc648ad08a034bd83305e04cbf18905581526c5689d09220c3e86f0660b4348533342e81bc1195662cad8e710a1dc2183d05e4ece12f2324488710c628e24c2982b13e0d4ab83305a4ec458690c610c2082f01aac8990bb08f2b24d8c918e2ac4193b2fc6884e8d2b8289d10a133da774df9b535e63ca38b300a5a4b095b0d26ac2888d06255c368b915a104c49750b33848b8c9314f3))
(br 157
(k 9 54 0x17b3dcd59852d6344598350660b40697719e2143082f0262dce58c505d56ccc87b9c261cb28418150223842d24d87d0c2174218351af5ecf48cf08232442849026798bb96e594cd0472f686d079ef3ce784ed9ab3063446485f17616c1a83305e06c0980d18a594618bd0c20b4db03cb4622c318073166141796906e074228e10ae56d0f9872c63cc4b87b0a610c1082ec3c9362643085b08a10c1a82d0460840980d67ced96531a33c2a83339caf95923619500e7b89731660c6084b16655c19815f16cf713ac686d1721d4318292ae51c668b315e2443c8710960c4168230ca0ea0044a83582901e014018531a90d216403bc2144c59ee75c669613fe194acaf6468db09d16e0fc0197e5841a8092ca51c2c87d0f61dc3a85b0aa1440987978516a2141e7ccf79ed3d26eccc9792ae3046d897062064c289511614c2283305e05c089ce46c2b43c8690ce174e10634b091a564418752ae46ca38f31b62e44c84b08a05c09bc2fa95b0c50a2114b08cd0321942345b85b19e5846d85507608c008cd05605c4886508a1cc7c4f35ed109ef31a044ab8670711668041f9db03e56c428830ee5e501a2343e835059f334655c4487d0ba15c2a83b06a08c0085999a584c79c208d0b20dc1881b0323242882d03a044f757c8dad20951ee07c798730a20dc2c82319e1c44287d0be18c2e8570a62441882503a70865176a0ace19a0d13dcad8f309655c8d8990da1ac328450660440385e44195e3dc668890760a40c82ecaf2dcc08c100258c4e86d0ba08c6d42e831022004608cf2c66543191e2b2175650f71fcab91b5ed109ef0ce0ce82503e04c0880f3dc0a217c1f81b02ece86502261965192ea91b0d20ca1141982903e03da742218cb587d07a0b55f59c12a4db4a714d599315610cf1)
(br 120
(k 8 40 0x8143e837132e08674ad0ba024953322d606c4b8712ae3cc3a8570a61440683110681d890cab39753ba714d596331a5cca98bd0022ac7b84fb4a34c2083302201cdf8232de45c648c11ce04c4e8830fa1742d83f03e05ccf84f0ae02c1b400a36bd96344224cd794118922cf795f1e60cd70c14c8b352604a091711e0047b99f2be58c739751e63243982f89111210c47851312334ab00499aab815abc9ee1cc59cbc9750fa39c3083100234c598f3086ac82483711a0ec0295723639c6087305a0740b8ab704d598f22e3357b5b406b3342484706a024008ad0a617c2b84307a07c488d113220c3a9673122744aaf68f85785792a15c2a8432ae00415e6b99a5042541c82900215e0540399a7e4a994119e3042b85102669ab6a3965)
(br 160
(k 9 43 0x6d19d2b5670479726d9a6584d799931a5d4248d713e2cc4e8ab10a20c27c3a85face16c24ada122d29730fa17e2ac4987b0ea1642a8232ea3f9e7067d8528e04f2541681b02e0241482704601c00b1268cc398301a38212a252ea21422ace584c684305d8fe20c0f80cc1780303e0348f2fca38730ce10c0e8db16671cc3ada6644f86983f8450764a8b31065d407c4f815192264bf15a1f49b39cb281841b8070620740086f08f2fcd33ce1246b98d35e5cc238b3156274428830fe1f4b691a17626c1ae4e89711620c2984908e0ec188390660dc0e81702a02c2f8bb36c5b5750862c65f9732ca5b91f1861752c20c40d8c90ee0b4138bb15e2ac2884b08a1040b9af1160e44287f08e35219c2884b08e105475b4d19e319f6750285cb0a6644c825c7f1a60db2e4b72c2b3973020c1182100ecface6351f2ae2c258c459672da804d29992de27438849062c49653dc274a38d31162143e83d0760e4128b08e2114598671e6054208c711a20c3b85106e07cab8578630a20559b2d614d6741281d0098d2c62241280311e48f70438b6a7551481d10a1f4d292a714d59753da2aca98550044a8e0c40880b00acdada5e93631c1782d01a55c308532ce7d4419ab332614b99531e633c4281d16e15c2a83f06a0cc099ee7091b)
(br 143
(k 0 0 0x0)
(br 123
(k 8 32 0x5784b05605c07af6b39cd38e714d59a53325dcac9531ae2ac4f89b12e1cc2183682d01e03434c5c8672ee20c3985105eb38db3326eca9ad272c1f44788d12e20c5b86708613e2bd7b5ecba85130257c0f81d112304228c902e27c3b85732a30c4b84b2e4b19612ae66c1ac2f91614c6d9992b203fad224c358413aabc9cf2be72ce49a932a624b18cd2c25d424c7085f09603c4b87f0360a624c4289f0e609479332624c19812ea2bc7989d6741943889d03a054af89f0ce12c138c312e22c418730a206c2491a112e68b1b5e4d8608db3440e21141d8250360440780526c708790b20dc5780d35d6d)
(k 9 57 0x469690ae0442881d02618a08c008892de0841a9a91260eccf8671a204c38981346164b19612be56c56857022b39753da5e42d8170ce95701ab69932be19c2283501246c568930a62443b85507a2be30cb18850a61041e82d02e02438ace7b42b4b095710a15c2a8530a21041f83502e04d5b2f254cd30cd12a584b71061f4314224098093342181133c15e2cc1481701600c2b87b2ea22c5d41d80113a2644485501658c3e85706a0a40bab66bcb0ace7e4a984339c1ec1a81f0220b4ace6b42287d086578c91121942e8352542a8cd18605c608b91326bb7672cc486f08e60cc083322e1ac2b8172fe7346088b0ba0acd7a173ba845029ed3ce764eb86901a74ce89630ca704249571ce344678c513225c6b8931221dc3885307a0b43242b83502e0544782348f067caf5b4d70a205c0a99a78c6884156c19c3e8910d21942e81508205cb086b0ae2acd696f16622c3884f1e4c997902d9790ba06c4b83108e1c43385106a0ad6935e664c987d2ea5bc2b83b02e2ccb19611c23044980331e35c6888b0d6b39e62f613a734cc81719e1942983906602c488d11820d44980d5b4b195313235c1782bc66ad22443e8590820341a51e49b2a61842e84505e05c1681d02655c0ba07c0c8130023c87d5a4e680d1a224c478110e185746c6b0da22cafada7e4ba9633845dc4487d0ba1142081902e34cab035c0680b0022f56d39c388690aa0f57906b12a79ab2072c8f26cd30d61842d84106a0bc0980d13a5640a96719207462983056344608710d213c248330971223044c8951161e4248470860ac0b80b0265582d0d308611c1b8172dc4f95f23630cdb))))))))))))))))
(vacT 132))
(vacT 131)))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H1_R1_H2

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H1_R1.H2 := by
  intro c hl hr h0 h1 h2 h3 hne hav
  exact useF (by decide) closedF6 (by simp [h1, h2, h3]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
