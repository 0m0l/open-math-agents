import OMAReductions.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R2.H3.R1.H1.R1.H4.R1.H4.R1.H1.R1.H1.R1.H1.R1.H2`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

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
    ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, true), (170, false), (162, false)] (rootF 4) ∧
    ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, true)] (rootF 4) ∧
    ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, true)] (rootF 4) :=
  ⟨(pb 1
(pb 2
(vacF 130)
(pb 3
(vacF 131)
(brp 154
(vacF 154)
(brp 122
(brp 170
(vacF 170)
(brp 162
(vacF 162)
(up (br 158
(br 160
(br 126
(br 145
(k 7 12 0x679de2e608f5d46697e3845c42cc64ca532a23d7502edbb34e3ccb318b35e42c2dcab64d731750d569cbf33d6305885ccd56643325d4b394a72ac62e60468853c4cf58d7132c08d12a2c4ef33420448861cef2ce62cb11c231659cb51870b32d45892a67831ecead2754ca97535561)
(br 139
(k 7 13 0x5b46657514305598e59870862cb3a922ca72971294cb15f1432de51caf9612d4d764c12e17e326af94a2dc5085095f5c42bcc392a6a84496a0a13544a99a12a61ce15a40a751c6b8bf5cc25c5f8a70bf1cab985f966ab85a8ba97b584b896d1752f6b28528b530eb48b09652ad431731736846847290209762c394bf0bf5ec354ab2dc29c658b49752e25a865af62ea394bf0d52aca559ccf)
(k 8 17 0xaf2c631e1e42d42fca55d4294af2c42dcb9859d632d40c763d631631bc5b8ab96316108b1562d56308155d8f2c4e315f1570de5a8afad65985c45b9625f853857c97149149164b538ca533c2dc2c61e22d45c48d2c4811715accf13a16252996064ca559cafaea61cb48b696b16d64c33d752625c46b56958cd70294b10b759c5385d4b28baac652956678408205752944c8ba89902caea528ba9626796a2ae57c5d4ab16a659ca0971652d58f15f2c612ab49492942925acb48529652d2c796a6b8bb064d5f5ecb4863d7555c156c78a158c5a4baace14ab996b31c1ca2922ad932d252996708cc9310408ab57cb30b70b1aea584b28d70abaf659902175204205995cc2045d495332b396b33c1d42548d162b481a45091a14e3ac2bc2bd5f38cb15c4cd)))
(br 120
(k 8 16 0x2fc0812d5751626596b2ae03458b2ce474b50d72c5750ce93132c6b9675ac58d431930664a4962335753ac989650b50b33456955cb705f4b496533a65ad64bc5f46642dcd35a5570684b30955a4b70eb0b15a4cb0cb1a6988b1a46ba850c2c4cb2cc919325e8698bdafa2facc85ed6710b5ccd1885b165ad751675945ec382cb8b897d62d630b1947162204bd1a21624c8524b10b159c850b131610ab396aba8ba8b155ccb17b1650ba99558cabae62f661d672dc59cbdad65c418e55cbd1a30718c7205752d46bcb15f52f063cb72faab84285aaea17b5c45d45aafa4cac6a199e1475c4b285b8bdabe342a3aea2762ae5b8698cead6af870459ad6a39430b10bf255755a42f6af82556958c2dd5733c162cd867ac65ac2f6089524bd9622644a8bd5d56504aaea51d6948cd5)
(br 114
(k 8 16 0x17e2ce2ac2c45f45d4b138cb096a2ae5f8588ba94a4299e0a71c6558b186794e5a8bf0d11750c224429414a2c8b133c4db625a8478b399e2ccd317eab85e8589c62fc6c4f90b535c12e489572cc2aceb5842aeb397317eb596e0478b334d570595572f4cf034db159d6b059ca7156678584be97538cb54bc9916716b57c64d570af89164c64d5715f2d4a5017ac597316abaaae988eb0b09221222fc55825c55aea4294a12e2445d499099584bd0811325a99e05aace2ceb996f2d6ba80bd26d7510ad8ac6919960b72d42eab2859cab92ec999610605bac2bd9872ce162ab91e0bd55ccb17d1751765b8cb0bdac217d2e6625b155cba9325a99e0cb5942d4bd8d117b32d612ad43)
(br 186
(br 102
(k 8 16 0x3ac26e34c8f17eab8ab9660b53ac7d048c8116ab09ae16a5a414e5aaaeb3855cd72c42c420458a1627c5bcaf8b184096a918d317e5e8b495624659ced32c19eb088585f9372dd5728c28c38c658cf45c33c8b8c79a65ba860859c61465599e0ab902284e34c47c8678a13b444ca19651af28668cb50810f25f8a13ad2f1690cf34c3ac35ccf1da5a8d799f1712ce6656f19e1615bcb396b1675ec5c9de91840971332509e61992845c833c685992841ecbd0a12c5690d084fad25096617e7c850859cbf142bd8a30309992844aad2918bd8951bb0b312ad08f906b8aa91b32524790bd067d490cf5ed230d73e4791a134c28569224d5)
(br 90
(br 164
(k 6 9 0xc59670a535c3265285f5932dca38ed33c1e6688cf1da19e6b8678e118b35cb76bc1e6b28c58cf55ceb1470cb0cb35d630ed33e33c5b8b09aeb386bcd71a615e594cf3cd23)
(k 8 16 0x6985844933c588a19e61612dc798d89626b89883cd0b184e10cf3b40cf1dabeb922daca848ccb18435c59cd31963dcaf834d7d1c433cb39dad89021da1daa18d88d7b4279ad216e2625a43cceb32c3165b86c49910227cf31b51696c4b135c17e57d0b1e66985f871a5e2ce594f30c9b2e2c6c59a332c21479ad232666cd181bce3392d796950ccf0a19962be48d673b5710891b124658967063af663c2ae98b465b41b133c98aaec58d8ace5b8659460699316c4d09964c81c2918eb132684b75840d7b1661ccd99e2945999338c68ceb0a53852f16708b2c432cb39a355cb08a35a41c63ac55cb3a62d89931af1d6d286bad21d65a5b911731e132b19612ce5a5a150cbd0b29e60e496ed79cb33c23a2c25eb925942c6e4b2ac981a155ca3724658a39e61886587096e3cc50cbd5a4d1))
(k 1 0 0x0)))
(k 8 16 0xb7a921d633c6857d55c2caaf86dc408f95f557674286b895721428648d6516557c48cb8ac61a6ab8abb126a8624bd123584588ab01a64897a254234d09a5345610d12c24282f561624b70bf19609f1125b9a6ab8a391750c2543e4689716f462442b3234c33cb0ac6798488b105ed65674142e0b8a0ae33a57baa2aecc9892542dc558bf0918bf11a5984a8bf11e5d8a19563c82359d0b6ac6d097228e579f20c2224b69652f4284c5ae233a62c30ecead61f2b0abe6a8588c590a17a17ac5ac20bd585890d106b9620d72f6d69c262c688688b20af6bc5f58b0e31ae2c82c9b559cbd584b707096e17a10a584b758c3b47089f19e3445e9a6ab8a3862cb75ac62c32cf70cb2bd1750c65c585673161472c2cf96f34c6c4d7ac628651c5bd612bcf32d569)))))
(br 120
(br 104
(br 106
(k 8 12 0x970851fc1fc9d14631c5ec63b7a2e657d8d017357d23306bf95763549033259b424289f95b246059634635236849d0b722410aadb7ab68cc82cc8d18ede8de912b285b842c4993a1962fc992cc2fc2ccbd16e9f82cc5505e95e28c558fa15e3883881c52122c5192a1661665790a678274b32257518d15b09157c2448528e578ba8af31c2acbf15728c25428d2305531a488468c692a6784692e27e11e678972141445589711a4496e1de31a658bf18d15e67867aea5e825c634d70a333c8d2cd69)
(k 8 14 0x1694e48d2ca0adb3a5b8ab95b0bd50db12da0b517ad8ae21d616612a12ab58bd56cb70b728e4385b9262b616e5eabebaa3a2e22462e2ad891b1a5e82d69f97a56c1b465a46b29322be04696e59a3a55816b1668d97e11e4bd5f2f463848d5f2d656ccb15b0b223c1652ea4091b56c5a56b2e65996e16e31c75859cbf96e59aae858b495f2e60862d6c68635752d25955710b1692dab584c99b5d48532c51caf8b6ad61664298d16b08f57d0b1cf0deb62ad85b8b5835c59b0e33ec596eadb7231d650b595f595754e4196af9490af8b231d654bc5ccb885d59b594c385d4bd11ab685b8b5b3651d6950ccf))
(br 181
(br 106
(k 8 13 0x2862460ef6e4d09669082cc9517a2c4196909221662ea5e9462421dedc98d2bc2f44857531d690918b31472bc2ccc74842ea6398d2f58105a4c751c31c6babe1ae3bc6398356c1de598c72f467ae227e0b3077b02ada42de813eabb02ce8b8b2a0cf57d8d0cb19e34c57c3bc57ab62b691855ca315e67a420851669097e17e2cc9519d1676845197aba8166ada422f5652640b768c5cc6596228ea18bd5a42d2a18a199e35d6304986f3265985e93e17a2c424259b266786595e2ce5b8d709f8cf62c5c43ab3a59cbf56c8b)
(k 8 14 0x658658698cb3bd5b0599322e657ccb19d5a42be34ccb17e5b82f4cb31c2644fc4c9752d457d7131a6ba3a0af57c57cad847a869082fc53943484cd0b11325082e97d0478b150c2c4beb1659d2132a1812fa909712ae5b48d0aba42b296a39426456ca196e4bc5d45d4d2b1659c62d650c7372b698d4e41812ca4887326453859cb12d451c8b32cbd33c0b52fccf0b355c64cb483163165796a2eab399eaf8678634cf55ce532c17a3924c4b99666783465e932698c7059cb7394cb56d0b))
(br 195
(k 7 13 0x5baca5f4baab657cbd28635c2be2be5eaea2ea48c5d54756c1a64fd5f5c42b659aca6a93208f2c49793917d0d6afa5d5471212f628e7e98d2fab18c9aca1662ca9c82f4e34bd5f0c5abe2c6a38baab618b57d653549933c1faaf8bd13b35c2ca4798d062cfd23da71652be59c59442d3956cb70ca90b3f45b8b497121458b2602dd654e55b16757d750cda8e2c42fa5c5632da8e8be85f5ad51d5b50c2e2b197d28e17d38d5f0b15952f33cb5)
(k 8 14 0x28e5887e83f5472c45d46682c4b742d5733c0ada1651caf9232626596e2c623a5b98e15f0a748ccb0b7196718af99a5e842842b360b898f32d632b6162afaea2ce2c62fa2c6bab36a19322c631ebaaae15751caf838d5f5c4286d8823d7557c58c995f45c45d55f59d2f05d28e204234550a39712e663563163286b49160b357cabaea2da5d53f3f4cf0be99608f262658cd14735cb70d716d2ca64d5b2ae16732c5c55b2aeba8b384aa8e55d2f15b4e4cf654b5))))
(br 155
(br 118
(k 6 11 0xb70c71a65d55f0be95f0cd1a6c4827d835d4b7276ab85f86255f2ea34c15ead96e2b6122b49762d22dc5598e908af82dd6955c57cb8aea669aa0b717662d570d558cf3)
(k 8 16 0x10b1e62c227e79827d5b08f57d0b34c2945b98e2c24e427256d0b31c524f338416a7089c8fd0eb0eb0b3afe58c9f9e6a483acf35843f49cab65a9ae27205bab69c95713f3ccb534c13f584b70ab9753cc20458ac256cb53346ab2a06985e8d516e9188596a17e35c5ab069c86a92306b96a2fcb73f55b07c9ae1ae85834c56cd748c0b535d23384c784ca165b8d5585870b498d292156ba95b4842dc5d50b2d21f45a427e5d93b2b65b8b4a166b82165bad2b3ac217656c9d85b9991751ca5a8d342d570970f92be5b82dd8b1d61675a4bb0c198b5a457d9132a17e35cb3b12ad8b286b9f20bb35cd52ceb0a461f213a6a9561ae31235cabad20d362cbaabe2ae1aead8ab85fb0ec5aca1ae346af86bb1eb0a169c8b0862cb391a909391915d4634ba9612ca5a87c8eb55c2ae2d4d711e0d0a7642d5759d693ccd1))
(br 145
(br 173
(br 101
(k 8 15 0x2fc3546984f8ef16e3e85a49f09f3bc678bf68c2424cae219e394548d197a19eb89162da17ac0851aea2eabeace19e5aad60e12a45ab2a1392fc234679663165a8b7b3a19a1f42bcbf9661aa2fc5b8cf62d691690bf8af5a58916ab39a21911c27e85fafe1fa7287e8e517a1fa5484c857cd72c45ea42ba8af8b099e5a846cba8579621ae4fb7e0d527c5e8b75fc5f8428b533267ad21ca3543845e91a11ab38b55bd1704895e176d185286a97528c175355212bc8505c8bd27c5f84695e668b4975040b12c596a2721aa668b526ced)
(br 126
(k 6 10 0x3025d5210d6b022547359915f5a4baa2e6a84c8830729323c8bf0b31a3394b39715ac2c45996a6785acc89692cc2cc5899e2fc61cb88d5334ef)
(br 141
(k 7 10 0xd105a4af3b4598344b497a5f82f49f0af2cc21c4c97e2dcb534c169344bf0bf274669aa2d21da6987699a0bd34cb49a211a26459cd52fc264b33bc5c461c2dc5e9ca4c85f86a99a5d451a2e051ada9c9a22da16216c5fc4f95217a27d9f5d45d41c2cab62b18bfb0e5a835adf99f2d4b582dcb534422e344b70b72d4a95a4d7)
(k 8 15 0xb497e0b917a9096919a59830e5fc52589604b50d116a1a22d44db0e9085cdb735ab49ae0790bb57c17561c689ae22e344bf5fc5fc5d5892742dcd31910d361c2346b8bf13a8bac205c9de698b395e1bd604bf0b35d56b4845ac37ab58b58ef61c2fcf2b32b4961067d5f5a575334d50bf9ae2fc1de66587062d8330ebf868aca0b361cb79810af2fd6b0af0af2fc2fca162521050a42242604bf2742846baea6a94616615e688674b39da5f8584cf16a384d70ef1650ef1ec3465985aaceb59a619e7286059914259c5a85aad66b8bd8f90cf594d12643bc33c5196b16b3bcb3059caf13a5ac519326b84e9750a32ce7697e1ae1ae5d85197e3224e8624c89ad5a4af344d502644f8bf2ccd307296b2cc508b533c0d35a42bc1e9222a45185191a6899519519f594c4820c4db5a2cab3b0e5a85a99f5acd72dd39))))
(br 163
(k 8 12 0x1aa2366b8344eb0d50d519eb98798e119e5a96614e1aa4e4d13bc12235a5d4b546c3cceb35d610ca8caaeab998f0485175fcceb2668c3b4ba8d6ae20cd94e6bae6b1835d730b558d6d0ce9892eab997f5bccb17f08b85eb3ab99a332c3549c85d57332cd757c16a3dcd102dccf1c2538599a23557306a8d15cc5cc989da68c68c67d9d262bf99619a19619a799da196688688ce8d12bcd53bc2d446cb713911b1a6798579aa2dcd10b98af32c2ea65afe0b516632d7f46d1735d69)
(br 164
(k 8 17 0x3844846acc58c58c593aca96a6b8624908a959cd30d72ce1625a99a3440b519a2c5755946045f416267a2e0b09ae5a8cd6543125a9dabaace57c5d4584b52feb19960bf9732d4c3aca4ec3947083363d8b135c5b8bb1963942dcd32d4688cd59c1a26b8ba9c2b1a3603125d4d359cbf8e129c598605630b39733069f8b2ac6ba9ae0af2c66797f1752ca9f9965a8bf8b98bf96ab19a20b358cba8d19955841625a8ba98d6243c86c4635e1332c491a312beace669e60af8b38b38b33448d5fd8d2ca372b08af96718b08d59d8d1da2fe3c99a604162b38cd5d4d5)
(br 175
(br 126
(k 6 11 0x59d6b07297e5a99e33406b1672ed172fcd519d1690c491eb78b4962c58c59c25fc6745c472b16b58c685d96945d671672d4cb)
(br 156
(k 8 13 0x16e1aabf967042ccb2d4708d568c5fc196708d3042cd3196394b52fc32cd562c584152b4b162c24c827cc7b165a97f35c5d45a9892dab3ad631634abf826cb71965a85987c9672fe478678f909b1765b9ae32c234d55b42dcc985b9f232c2dcb2b4a1d634c6458713a30e2dc35cd313ad291a0c9b62b296ab083e462cb71aa6b8634429aa1365b97e13f37ec59631a66585b8f72fed1819ec599615ebdaceb49a204f8af62cc482bd6959c59cb519917aba99634a2145a8d508f196b48b4ace17b59d752fced)
(k 7 13 0xd30d12fc5a45a4b50eb61c2e659ccd5acd70c59175a41a2b4b4622e68cb3aea3462ce162d1aea5a8be9210bd054afa244e52421ae584b56342166fc27c6b99d67d3f2c6b49751750e53723125d57d6345d52159d6b32c16935c659750912d21875a57f0d717e32d7509b050aea5f85a57532d9945c3322feb497e7699a17e0931ee1665d8d7196b4afe1671ae8b85d9da2ce658d1ad6ba8c89690cb1ee196ba89d45c35d871c55ad61484d5)))
(k 7 15 0x19a63c4c8316658d563c6ba2e13219670b2a0b98d72fe34ac5b1e2cac3a7231e66859539654d11d12ca2ca68863c5b9ae2ca599673162ca659a73425e868b2a1a632a6bb5a5a8c687e96a1952a45aaeab8819e3344e4d162c6a97e0fd0d53345cd6962ccb1de1695fc334b49de2d2b99660912d21f21f2468b73446a87c9529c831a7cb4a4e862c6aad2669ae1665cc1621a5264bd27c5fd6535cb51930fd16ac398d59d6b)))))
(br 105
(br 180
(br 118
(k 8 15 0x2361425f8b386a96b2845f96e15e2fc5b99e1aa9d8cb06793b50cb5ac63164c40c5b0612ec791e26260c9f17ed18c72dc26d3b09f14e176779e616a16e478bf0b529c2dca133d5711b0d7ada8988d9131de32da30cb65c2f432c479223842ac5b9a216e15e6a8f33342dc23d1b2a59d05b8cf18e4a8b78c499e5a833cb519a1125e93e0f627c6795613e189336cf96f23c7795236e6bcc39931af66caf50c9885e85a96e1632dc8508535479942a382256b037a2632c09768cb762d5704a89109b2849f11232cd508f4e55f)
(k 8 15 0x5844e4b09570469e6a183d82cd47384558d1a163cd1b05f97a6580cb23cb3abe3d89fa1661c68d3108f08f164474594859222caa192a23a2f4a133c3cc56d0b224b72d412a3e4b71211e63e4b90b716142ca90b72727082869097107b474b70cb42c33cab0b70b72fc236c59a323ca18b088932cbd08e96e2b668d1b38450c658d73ccb51aa0ef32e33e89a8e1733cc44cb705b91e33c2dc6797e3bda30d18cf2fc779aaab82fca10bf31635cb756c2dc31a31ac099b67ccb9bf4854309f1c23547999645ad60b53843856505d8a73cc14e79a8e236498779562dc5e91a2be7c8ab82365acb72fc57859996ad8ab96763c32d5f42cd1))
(br 175
(k 7 10 0x42c559a23b40d1485611da0bf33c5855b2d4b705a8c59674fc18ebaab66585985999690ad62ea1f2688b516b3b467aae0284b3aea7682cd8d2eab5a426a842c6782fd8b1ae59c995ac56c5958b2ce16756cb561c384558b71f2688b398b3b539)
(k 8 17 0x2b6c18ada8e42c21633ccd10b35595059a8e0ad93160cb7384286c799e2ea4e4aba1610b2ce538b29674fcf32d432c1f2c196e2b61665fa162ac4fcf33442920bf2855b60ccd98f0f333c50c65931175142ada8e7685094326205d4b755cf92625f8af032622d21354b328659cef0b53465c4cf0cf63c4e4ba8a39610f3594b50b5604c6a7eb5833c33c4f93b2f5211ca1322b650c9da425b85398d46c2445089d1322163844c952ca8ab8cd15763417a167264b71a12e4cf1732ce56c799433e5210ad8f924433d573956b03e5573342b64f856c9f2dc65a427685e90b0f626465835e478b3b162fd5714232617358cab9652ce4c9470c4961484c6a762c259d6b0ab28e1894853b14716755d9b1675acb291ea18859732ea11662c66ca396b2ced088350cf333c1432bc7b0a117e0c9932d18c9ae259c4eccdb5aa199e1672bc5f96f46c65ab615b46d312d57d)))
(br 175
(br 90
(k 8 15 0x1c61a238c38c8f585af0c685791d5a561312c58a109f9c6b3862d8715b4fc1935d4b4ab63d8eb2ae2d2b59ae1a35d468c52a161672d21472c4b3ab62cd750c5a7e1aeb48b3585170e5038da359c6baea55ccf0cf0cf216728b0ace1222d22e259d752c459cc72c26bad62ae5d4ed32c18e38c5f8529961935acd742c61cb716916e33c5f8c73b5390cf02fad198d23cb38d29322266bc5b967113085afad196723db133c624cb0cb18b2fa67ac27281d689885afe5ccb30eb0758b331ce318d326342cd8685a35ec68d7333c31c679dad78cb0d0966216718d0996b3aea05f8cb295a32d69ca5e0e131e1662e25b4b4b422ceba98733c33c5fad62d66585c4c398d33cd70c71ae19ea48cb16d2eab38594ba99e32ce52950b0b396e1667082dc5d1021122948d15b3065ac59ca51ec64c5b93216e4f84787b07b64cb58b7384d745cfd)
(k 8 11 0x2ea242285871212ea1874849d052b165acfd644d50c3aea30e30e6aa7230e7e9ae2721394bd9119132c1f24e8ada426a82896e1a13543426ab1a13a1675ad6d2ca9c91a196342122214a50bb18d244624af5acd516eb49a225e2ea55c2d242850aea10a24caf3552109f8bd89f5a4285753543ac3ad754bc4fcba96932ccd06ab162dab38b3aea9c9da2ea4bc6684b8f925e72859aae1ca2ceba9960ed1675d4cb5a42145ad6913f334334685576643347b8b9a7ec6857865ab63dc294bb05994266aea31a31a90975274d502845a5672940f2d08b72d65993f35456ce53f517))
(k 8 12 0x68832da3306768c182dd8b0cd60c8b19b0ed1832ca6ab16ba816a529c63445ba368b83b5992369daae0d12ea2626583e57533c8daae05b8cf5d45991b55cd517335d6b02dd3b17d33d572d6b1838d1b14632c42cb70b71966793b0eb0a1075674d50d516a6b85d48b27e67ad61462d6858679aa4ec19a2d4548b135cb396e688ab866ad64ec354334548b55acb72722d6659da18935c2f416a2c4b735d1b0d155c29417a52a622ea7696b32c189284cd1831e4624669832142bcbaad619a489aa16a33c3065c4a51715ac25cb7354fd45d5b)))))))
(br 178
(br 160
(br 126
(br 179
(k 8 17 0x4ed5709d9d7664665e11cabd98727219566d750e1b164ec2c45b8c95ec22ec58b0a16216674ca9995ec5eccca76eb8eb97b276c38dc8c708f2c455cc966c156a184caae62c5857516161c216b09b133231c79af6beb7a0ba9ab50c85b5e1756f59b316c796b08596f6e4588798b72cc71862d170b542c799ae18f25e57cb58b72ccc706596e0bd19a5b85b96a858deb360b166c66ccb19915f6e50b0b32f666cc729457c2c2b78b137ac786394a558458ab33662c2acb3066a1666cd70a332cc92d667b26376376558ccb165ac2922f5bd1ca2be2fc5b8cf6657b272bb85b84b8b71925accf17e9f859861cba97a7785e865b3217a5f9aa0ef35a37ab8ac26682ccb139523)
(k 8 20 0x2ee5e8cf163324bf0ef1c6588c5ad614a394b1aea57d790bd9964ecb58af93b15f60ce3066a4619f3065ead6778de85f9ca5c43c2afb5a1ca25c5faea17e9cb16b08326afb3213e2be5d4b7b6217e17a3ad754fc2fd3958573033d7517e728b184bc5f99eb98639c60a519e5f57516e6585f97535cb50718b74bc62ca33842dc4bc38c5b97e529aa1962cc778294eb2e65f8d73245f4cd5240ef48ccd0589923542dc718ef06d102ce99a3e86a97e16e1232fcd51ca38466b160a493f2fcd51c231c8f0c5817ebaa16b99d65a4d74dc32c1166588308b23ccf0c90c928c524cc9aa19717331e6797728d170cb022d9b45c1b16bdb51997645c5bd326584bcb1e324be99e2fa798beaee5acb15d414a678e517a3552f04784795635ccf33543))
(br 156
(k 8 16 0x614550da38419e3842ecf31b45b8f10798ba2a9a20da332ba87c812e368b533c59ce509f9932d4b49a631d8f09f847ccf2864a8f911f384b5067a3e2fce52dc585236b40a52d648ccf1b46a4ba859dc116766467d851e4d51a60704c28f26a8da638f10cf20417ecf8b3aae72b7a56804faeea1b4ac79732f26143acc29691e548c18f7349111350da50b9a4636b3a17e4bcc29ca2d430663c3e57b0f931c3e59f15f5a59d332ba850c615612261cab384a1a23542fc699ca2e859d9f1d65a4c7aea2c678b7a0e560c5a463cc9ac24dc17e8fb16af9630cf50c19ec7862cb52f64ecb759c5845d56748dad2f40ad30a679720aa688c29aa33a6f4bd0518f3344568778eb2f434423ceb2fc718b198e18503cb3ec7b7a6a8da1a21a23cc2345c99e3683446d294172e087caf6344d505bb5a35a286cfb1e5eb4a19f2fc5ac3e56344c979672d56d)
(br 120
(k 8 15 0xd72ce62d492f64499a15ace8b497a17b33c2f6679aa31e5b8324ab17533c34c7b86aa2615aba96ebb85b8d70af31c17b31ce31aec7822c51b3608f1063daf62fa11e2cccd2accf45d430648bd063ace85885afa216668b196748d7532c30e5bcde9751bd5ecc9ace292c58baaf219a1755ccc5ac6988688c91755dc758529aa898c98638cf58cb78638558832fa67af619633d771d6a1a5e2da2de33ab48cf05e99eba867969355435ac362d49793160cca8659cd51cd0ad50db11311972f2e6aea6688982b57947ccb98b099058b6291ace2cebaafa16904baea59c672f41548d171071ad2cc95a0892b45b8cf1aa1122044aaea6682625eaea2fc2d65ba262625dc42d1f334334d897559cd367557)
(br 114
(k 8 13 0x33d990b12349913728609955d676c46942e62fcb38b133c8d099162deac20584b9b62678c8b325b8b08a494a65aea19e19e7b9672ea18b59c33c34d755847b8ba98b1b11ad2f6d2ac25f96e16116e5accf4bc0cf50c992d628634a5f4deac26652f0afac262cbf04caae1bd2656159c5842eeb39611615ec5a8c26657532cbd1310b397a6581a6bc9912045c8b10b98abace524a1b622e96e07844dc8fb3e24b4a0cf0493e4816c4b7584cd0cf0cf2fc6685586117e246658d68658bf184b50b089519a2fc615ec19e5f46155de102f6bca862865a86f57955cb099e2d6167654b0aae6986e4b099e294cb1e4122a18678cb2eabd8658cf4bc3e416b6f56733c33cdea3e1a950cc88e09a959c23e418995e57d55d990678b7524988678b30d69bd59c2d4698bf47cb758432e988c18919623062c57d0b599e8face30664d6155c2fa67865865956b3855962058956678f9335436c4ad)
(br 102
(br 180
(k 6 9 0xf32ae15762d371751e615aabaf211f0798b762d3755d9d0d30e0b16568d2999354ba8698ad0ad325790f30cf15e558ccad633264833eccaee69b3aa185b8ce96315a7996b1aa5d573)
(br 204
(k 7 12 0x1062ac5e833c64a8655c957642aec89121572dc59c5599625e32d750579460952ad750492dd43674254254c9095124589e62923221676dd9d316ab8bc9735ac59c2dd494bc5dca485985b8ab3ac7cb3aa183ccab19233a524918d322413e34d9d2f41e4f95d45d0ab9a637a2c450cab8f223e6499e0cf34c890914fc7c95a0b71f2b38bd89185cc892dd7552462dbd157226ce8648489a6a1827c59aee4fc6796b1f217550cab47cd5)
(k 8 16 0x810813e4a4b4a0f90950cfade40b4ab0b5a1f2ce88912317e29228c6f5f9324324c7149065902325f92d45e5572f6308d68a4a5e2c2246a49e60955842e659c896e4569f20f3524cb0c8ac22f6dc862c48c4faf6dc9cd0c76954935479091a9228636648cf31230919126bd950890cda46b3b0e0c92b5971232c6112b9962a48568cb205dd0b735a4a873498ae633e262cb8bdb3a63d4313159c6b5612f426ecb82c691b5ea4844b3a2ee6bd4319733ab3ae2112102224eb0890812dcd30b90f26a9f2091b2ea48cb9bb584c88b8840a86ce8d68ab9433e531695b1)))
(k 7 13 0xd6aea2ea3e446b6219750c384678678d1173286719461435a4585b10b4a86362b0b5a5baea2d22d2d88c5861584cb059d796f40c2b0b5a1a513f6b4deac2d89325e85e55717d5acd694313f0f91926b4792d21235843cd4313f2461231e42dcbf6f5490b75c43256934c0d36b4610a48c2649c2050c7938cf9292beaea5696d))))))
(br 161
(br 139
(k 8 14 0x524448b8962265750a518f2bd671675acd50678d76042bd6905699e7b8294634b718163cb599e23a38cc71962d663c598b996935a679aeba96a1623145e8c70d732ca905299616a2c2568b08bd97d1612d57501bc4197a4cb021e13325688d0ad2442b4bd6351302458d2b49533c0cb08f634bd03daea2d6488bbb325699e7b823ccf18d254b739416b23c4fc9b35417f26cb734416b65c5fd5b354c70c71752dc2f656cc71565e9c63123542c5750b1126668c78831931c6b996e6b8ad97b156156b983585b8b3b364583359914a55bae1cb5cc1ec41af61fa19a59c64ca55ccb495608f22d9b7142ea16d635672e64584186b11ebd8ba8c68fd59c2cc4799a19ab6956c78598a30fd20c1ae51b360be35cb705b96619a20c5198a55835e41af666c334c595647823c7b96a1672cc4784188f66cbd2657d12f065c8f2f5750d718f1564799a59c2cecd9733dd6b33cf1)
(br 181
(k 8 13 0x1675f46682ea6356744cb50b505b9ee15289820cfd15a44c5599a5d42a4d35a4c903dd690cd0cf3f59932419a7bb1a0eb325750c69925d4ab13f2ea34c7b9692d57317317a2e6688d308313166c3bcab09fb326357313f34cc9063ab64fcd509f8669136647b9751a664ad209567c28c7eaea2ea4c82ac2c59b67c6691e679e20b73c433cfd07596966413e758d509f19e6b9fa2d42d4f91caba82d49f09f34c578604ba97d332634e533d1305e8d70cf34d693dc6042bc604cc99ebb95b59d19)
(br 104
(k 6 11 0x3cc12e44d692dc32c5b89795231a2d569324193474cf067b26bc8658ab19a635770c915632c1563dc9919667831a4599e518d566c16e5ead2788558b70a30f12dc6a85a9e6c685d4b496e28c2dcab33537)
(br 188
(k 8 15 0xccaa66481534fcfd2ea6499e19a798cf92f31e558698679cabe8668ad0bd0f719a568679fa64ad20ad39466ca985d4cd99e588f33f41627ead28c85e8174b11fa1222cc478a512a204bd19b156668c533c25e0ca2f4cf75c6993b32427ea98cf5a4f103ac54aea648146ba99e19e7e8bb92f11d11f2f4cf5ccf10f10f13f57d0694c099e78975066ccf2ee63c5bb0219b33d75395192641673f49c9892ea05ba3ad89391fa294baae667866ad22d21696b5750cf1753ac2a45ead27e84fc8fbae4bc474668bd2ea6793b3c4b69923262f4b38cd2725a43345a479aea604c91752d22d25682b569334b734c1bd33cf115a0ad5843e4d699b7142ee4c97a336c7b020f36f4c7833d5b6b5751755a433c3cc604c799e325673f5190cbad23c4336b4963704b398f5f4b5)
(k 7 11 0x16e6b8e111d19a16927cf88f61755a5af16915a5d47ea6e55cb69920c999eb98f91e62e65a41ee5c5692b45ccb4aea6482d256aea26e898f70baa3e5a49b99a5b9a61f21023e4708d36f463cb898134a8e8234c099e3c247454aea19e56b1a0e12b5690cb03c96235eb389133c6bcc93f519)))))
(br 164
(br 195
(br 126
(k 8 12 0xd51671670bf2324c8bb354a51c21672d41465a9e22ea2d5191672325384b848a320c6916529e217e25e23cb38c694a4896a2ee464a775ccf05f8c1ab65a85186797e3146aa324dc10222cb50910bf1666786789b236136ad9ae8b8a73c4b70c19ae38cad86651904699a78857d8b1ad56cb533c35cf31c2be82eecc93229c2fc5cceb0bf56d831990f364c332c999e63435db159c224598a73342fc678eb08b14e77a5e0adb066b8992f227e33ca75d4c9)
(k 8 13 0x78845d7f0d7afe6252163417f1766ba466681ae5a85685696aba8be875b7a484cd0cd6942b4e52dc4842b4908611221d648ca91ca195764de99a5bb1ab08708c68d32d459d7d15f0c49752dc649ae34c2dcd53c40b7634e139427664864abe16a34cb085a9532be7c96e0c929c35cb748c2ea9187896e8b82ec9f16d2cc5b8bf354cd46c2fc7285b99a31a16a29ccd3240a73245b95a0ad4c45b8eb3346246245399a6785f8cf354f10c51212ce14e7899e1e264afa9781a2918c93340d7b1246a2e192334325190cd5f4a96342cc5689f866b6616705d334d748c3846795a26ebeaea5a82dd370d35f43bc2765984f8ef3343129d9ae3557f19e0d16f4b686799a5f435cb559d23484f3))
(br 139
(k 8 14 0x5a86a99a1212ce6b86a8b72fcfd05cd1b6347e856831cad02cc895cccd2dc2ce528b305f8634a529d732b66782dd1b33616ec585bab62e6679ae7ebae0d717333c2dc5f8c70b398d5cccf294fd0529aa56b8a7885b8b999e1795ccad8d73f41e2c9abebe82d478b1a2ea17e5a85f82d4cf59cd70793262dcd53f51908d866b1258467c2dc7987996a32ccd5d416e3cc4caea2423c4b119ac69ae0bf9e6c69a218d234d2859cbf0b711b2fc16e2ed8d2248d0f2668362668f2ba85b467cbf8588b75d4cd35cf135523)
(k 8 19 0x5285696e08c83eae60cb1f523325752a42ea0a33258d196918584c92dc9b99a19a9082944fcba8c511b4c4c925e569e20cd2dc6485b8678548ad1f4c905499266aea4dc5cd2105485495abaa320ad46c979e20b099ac686b8324cd46c634cb0f916e33cad5d43346b823c5699ac69213cd232d41e6b6848c7d0afb4ab0835e62cb3a46469a50b3a46b98d33cc2dce5192c687996a18d234f106c523123624f33343352f0f319a16a648f15d4d111b2be23657cc902f658db133cd28d89a51325b8e12d459c4c9920e342c3365299e789fa16e1c616a698ba9e23949095a05bb625a85ab4a19e7885f82fcb75d44fcbba5e0a74bd9319f2eeb39927e879827d751a66499ab9834c658cf2b479a465f579)))
(br 159
(br 173
(br 181
(k 7 12 0x1750659522c42c4fd5a4664665693342f45a8cf0d73f42f4cd0b732c2dcd10d718a6a82dcb99fa332669925f8cc97519f17933adcad2698cd8c8981191664d497e336668c8b4a1cd30ad89995cc069a36354bd2fc1666a8b5334334cb19f2d245c5a95adc86687e8b73242fcd505e9fa3546699e8f845cd71aa2fc2fcb70ef17e354679fa2b427ccb2c4f1)
(k 8 16 0x6591b0ba96732c6a8cea725f86455f3f49b85891b15a19e9c845cfd354f10b51fa1ae548cd1a21962c4254d71871522d461d9f2fc2fd670b53341ae7eb06af84884e5791a2b49a60859fa584b54dc5d422e4751b15a354bf06a95a17e61cbd4e43228d962236668ca9831621ae33d1718561c6b426d71334fd3c41e21790d561cf12d27e9372c45184dcaf96a272d285a85aa72b482365e8bca72d28b53c42d4585173942d4a995f30630e5a435d832be8b9fa5fbd25b87e86786696e5a8669a21fa355171391a23f43f472a2e27258438c70a361622f261cbf3f4b511b1172d25b99aaf8688b50a91ca12a61c8e96d1672b4b5169334b734c2722d442cfd61d377145d4b08cd0d719e42c5a5533f442c3d8ad16e19e659e22361965843acf15d42168f86b97311f33c3ad5f5e4fd26442c42d6906baeaa9871abe3221662766bb2a16616e6baf27e8b38b132c57d612d41aa788b5344c9))
(k 8 15 0xbab2211b5e4659e22ea648719873f4216c382fd8746c6c5931875d4236c399b17632d392d46c4ba8c6a726883f41bb5ac68b0ab487e818f5d4cd34c2fcfd0bf46d695e51f13932261c3f42fd1b272b492365c19a69834d1b1e6b48324f30ba9e65d817e7eaf232a5a8caaea8d8cf8668cf9e2cc97531a33e634b517eb5a3eb985ac7eae6b6aa61aa4e47987e975175272c38315873ccb518d29c4e41ae57cb3a72c68cd3453711719359c6345e8ba96b33429c29d870cf2a6bc96b3f406bb1a3f4b745d5f0cd11b5d446d8d07b05f96e2a6649b346c6596a2ce31a669e619ab59a6b98d29ad1b959c15275829cc9635750c097e35a2d6c0ace1d632c30e654d8b1a6baea5a861d730d71950cb2a4a71953446456b634cd0ca96b16b33ca717916b30e668c396b64429c2a45eaf2ba9d61915acd53f5230334bb3cc16e759ab0eb356caa4619233431ac796a3223223257516ac3866987345534dd61))
(br 169
(br 155
(k 8 14 0x918789aa0f748c7c862d5f0c2a465f87b9de5ea723cc23438426254992568b083c4ad634635391572c2728ce961157624cd0eb5d4b70ad31a7982353918d624635610c95d4d11fa19a16ec6866aea31a0f9634ad0b75d56107cb1a9c8648eb1c63940f26b975384fd06b9bd0ad2dc8b2c619a3ad750b734c649e65ab2a091ac25b867cd74e47e8584b71923846a8d39a64f86698f0d71a234c2dcb50b53348f3cc31a1aead8ba9d6b085b85a9f29c8644a516a322649fa5f83f4919aa272688f33bd87)
(br 152
(k 7 11 0x16a3351b1e630e648568c898916b196569ca16755ca911b1965aa4618d2ae5a86995ac0864846d872f41922f4990c91172f42f49930ece87185aca730e6995a19e2f448cb9a2e61d89634654cd92f2f20cf59c32d9b5ac1322d51b14625e5b87195ac3b7a7883356318b16e6986f469ad622e669960bf16a5e8e118d17e69a3615a16e324cd3cd69)
(k 8 13 0x59c33c5a9fa8c855d673c433d5b0b518756d69030e345b948c6b433d952d6246c396ab08918568f144c48cfd5cc3bc2941a69096eaf8af85b96a5ac372b586f4bd3447345b9ad2d5692fc2fc3146b8a518e6a85f96e1795ac6399e7885e8ca96a5acbc86a8d30d32fc61cd748461c34c67af20d49ae2fcbd2d57548d5b0c28de85e4fd61cc699e788c3abe17a6643f46787e97a1aac6851829c6597a679e2069b1a5f96ab585eaf20c59a65386885199e31a699de31a16a5e9aec3a46b3a7204ec6b4bcb7a614cf326b3b0e0cf1d65f8cb17938c89abe5cd2f)))
(br 171
(k 8 18 0x719830cc9a9091aeecead635219a3c4b4b3a688788cf8678ad48466b32bcab606999a2fa15a66b323327eab6c8811956d995ad8b03452156d7f0bca4229c5e4b519134419accb76b68bc85e4d3484caac219b3c4162634f16441a639478af20d33bc678dd9af5e55b5f434c5ac654b514e14ebc8334d31e24799e19e6b86686996a5f815a6796618a5f9ca91ace19956cb38624bd99e1a6b08adb0619d068b4a5e5992f6ad97e5fc1a26342f4d33c4bc8b559d230678bd31ebc8694d30cf0bd345bd56d6916111f31667d7957d3910b0e11a6798569f248c1a67c85ba4666848ca91233347e9921c21213f47910b06696e758c91c64585f9ca16e5d456c9195a19a62c56b1a6996a05f9673329197a306644c59672ea798cc878ace5ec1f56917a3e460d5b2dc3e41f25b9e623c3cca317f1a616e798bf11e9199a68a6e45c2c2af97d4bc48c5ec48cb52dd31)
(br 152
(k 1 0 0x0)
(br 155
(k 5 7 0x1a62fc6bb5a1460b56a42fd852dcd10d51a635c3542bd232dc16e6b85e8b72fd0b61d39)
(br 90
(k 7 13 0x58c64c5b83795f35d873f434c61cb70932760b735cbca466140cf32d230bcabe61c081254cf9ae2fd232ddad1215acbd091946052af25ac9199e908468c18a942c2bc679232f4bf3f42dc484f10cfaf261d5f0d31962fc19f6b4b71876142f56735d235b539)
(k 8 15 0x8586996e1a614617a5b8c53c4cf0e51a691a720bd047ca5246246244d32f4f14e46483228c9fa0b133c6a9e208f99e5e87e8679e27355f0af0b7146678519ae91a722720ad048b4a3c4bd4e52134c59cc961c990d330a12133c22cc297e35d870614fd0ad34d690578bf183614d51ca2422f4d31ae9182f5cd2f21133545e8deb06c29e29c8cb8d70dca463162bc679793c53906a9754e4ef06299e3551f12119a1b948c26417acdaf278a725fb3233e3126786785e86796d61c2f59b3c42f4dc9a69caceb59170d2867828c9096733d2316e468d302545196e2cccf0234b733d6d3c41469185f8b75a448c8d08d1215a4d30cf0cf11f694ba85f94a2d257cba9665b8106bc99eb582ccb719628d233c4bd4e4176468c392e1465acf116d0cf16e5b4f10bf30ab4835d211a92dab383685797a5fa469c8c9354d1))))))))))
(br 186
(br 160
(br 126
(br 164
(br 190
(k 6 10 0xb389933ce5040b7a4c4bb835e3c99e5dd572d433ccd06b852acecc99219a325610bbb9232459d9909509892a5dd6733ce1)
(k 8 17 0x8917329459c664a33842cc59c6b4812e6678cd98314a9f9ae26e32c5f9d6065912bb93f1732ccd50678eb2d4174cd1c22c662cbd859ccf66cb886f56727e2a6585936b4bb8eb3242244b89f8cc8cb5dcc93543168b8ccaee624c188b99b59c2fd630bf18e2dd530bf2ae17e55cc9b4e62416a2fc78b12326dcace17ea9a1652bae13213f35c2fceb3243246695619a1c60c954ceb6b4b70b51ad324e104b8b717ebb93f35459c0bf59c59c59cbf1de38cc99566a8b3992bb92f1671d611ec9aa622e5b8718cb0c759c648bf05a97e6ba1652b66286156334cf052b366ba8e1ca0cda2e62466c9893f3268594a13162431d932dc2dcf32d412e528b538416a758295973166242d4e50b716a708d39893325699eab85293f19b64cd50d79163ac336de93f59c6659332431262daf095354664c918b312324eb0d38deb36372cf99e624cc94a1aa38c324d71d60a315acd8ab33d9354dc5))
(br 176
(k 8 16 0x58848c4916a6789d0e32b41b4cd0eb09738c3ac6bc38d8b28659ccf2d462c679ae0ab38cad0eb0af0ef2c4678b748c5a99a40819abd8ab1025682ccb53ac1e4d73240792d42d52333c5b8bd98e1b44fc9193a2d25886799270866828c66902254b50114cd2044a86687192a24962275d50189c613f38cad1ae27450c2c4e31ae5a833e51db12c4324ad0e31ae0b319277a464099a3626aae216a0cd3bd2312e0ef0b32ac5f8b56c4311a502c42464a902d6bc23c2da8cb9932ee5f42ccbe98f69462c63d3f0a9b16c98b36b5c9764334648bf1b44909518f2be1b163cb1192685fd05f8b51ae388610e11ae348c96b5692f417a408b10ab0871ad254b50c78b76b4b117a15612a5a8bd162be99e1432d46b8b31960cb1e497384e5)
(br 161
(k 8 15 0x17b19562c22c1bc63afa2fa664b166c45cc919b2f6d099e1952f606f23c23c8b16632daf19537a3166eccdb5e162bd9066789f63c1962cccf5dc20438466afa2de649e612a394684bd0cb5a435cbdb5a5acb8a8e0d52bc2ac708c7af65acc70c738c0e335e458de166b982d48f08f25438c890811175ccb32ac22c5597b0ab38472906678c796b11e1c25785599e5d8678ab19a65845d8f0b533cd758c176778cb17a08f2de27d9329428c668c716218e2ec1bc559622b5190b1116334831ad1c9079295b52e2326bc9a12d42c422ca515635a5a9e22de27c6b99267818e4d8cb1ae3bcc90d718e5e8478588cd5cc2c4ab30e679d618e35c3c4684b509f324cf5a553)
(br 155
(k 7 13 0x1c63ac5a4d742c16e758648e52fd231b506b4c93ac354ef62c192daace1993246ab221932eeb398e14a0bf324c70509925e8284bd16e13e4099a1927085e9aace82d45fad216a9f8528b73acd754c10b1c22f46ab3a23c64d6731c354bf016a52b26858499d66b85d96eaf848c5e9aa35d63)
(br 152
(k 7 13 0x664cf59c2ce659ca18f59ccb98b2f419aab866466aae6b42fce50d0aae5e99eb98b3ae22ce1d632cb399e42d6f0ccae6196b3ad628e2aeb9867aceb4859c5f8cb2f4529ad0c70f117e5e84499a17e5882c44c8c7b16684bd2e25a9c61622ccb38cb3942ac32cb38589562d4cf0539566386397a7082645e96a102668a535d63)
(br 179
(br 171
(k 7 13 0x2dc8b90b16b31c798c88cb1c92d4bd8970be9955cc216b999618f54dbb065b8e654ce99166c21632db558c5f471591199624d0af6d799e0588cd8de728bf12e392b88bc9c92f4cf6f4192da97116a21662c971c93426f412e2c4cf6d4bd0bb1965fad2097097354cb09711e2f4bf0bf39466c2b425c5a94a2c4cb0970b12fcbb14e1bb68cb585a8bb5ecb333d23)
(br 177
(k 7 13 0xc48d70d52fc668e31ca09fbba3666e4890dcbaa52b3210b4fc32e74c8f48cbbb6236207933ce56f4d0b220d0b3248ddd052b2a685d5372079395bd1231230fc99ed79691dd68573312d6af234216a08133c5b8b138c33cbd1ae325ad1897556d048cf110b6bc2d4bf0af16a2c4ab33c17e38caf35442c5f9ae19e0ab33c3c96a0529629195e2fccb0b4a160b51568599e6382b45299e0cf2945596a2f4658bf39448c5785297e1922fccf2edb5)
(k 8 15 0x15611e09533223c3c9aa5f82f4a33bd23028c5d9aa32cbf0bb3bc718d717731ca505d9ae11e1767799610b23c6598e0d51c6528cb2fd6902ec992fc6682948b0c92ec3c45f96212a2c4ab05592a66bca0bf6545594632a0d6728729026245e96a19236a5a8b116f16f2c599032c8b294558b1394790b5156324e10e50bb2ac394bf19a1563323c9461ca5a95a1565ccc733c3543545ecc72d65982acb30b6966b5859af6678bb02d45eb420e298ec9ada85855b362ec64d7b17b1765b9c62165ac14a2cd0b64cd70529b52dac98478d794a2f64b9a133c5ad3f0dab2617abdad23ae19d25cdab666857732d5f)))
(k 7 12 0x6bc1e6759230e3b5e2d6c599ecc8e518f37a1cad09235e4162bc8648cd1aa0b1664b999ec58728a12e62f2669de1aa14a0e529579162679c61733246686497e6baa60c719638c72ae635d6306b9a168c1d63266a9661aa35e2cccf38c6bae6af832458b5a58d6d)))))))
(br 156
(br 118
(k 6 11 0x1a6c197b05fb3617e5e57b1d6af83ad5f0eb2fd6b47c6b5430bf54cb181aa2d4bf0a317a658b49a61a612a678bd97e2d265ac69185596b57d67)
(br 182
(k 7 12 0x31c17a8999e32c31cd31aec79230cf1af23ec28699f219e6888997aa38a398f0699f21026796a1f234c6b93a10a1aa579a216e0da678d1185354b91230812d41ae4e8b509d34440b1e5eac21aa2f433c91b1eb38678f92ce3555f)
(br 94
(k 8 15 0x44cb49851130d718e44d8554c1b948d5359c5a4d0abe09742c34cc195f6cc326a995f306d08248cf10b25c558cf82492e0e25a8ef38469b1e1833ad470d30b535c708cb48d6111f0b49af31259cbcb0a2ce19ebca2650d532c60b721613a558d36cc42cbb9836841964e8d351c13a999691d69183549712333c4e8d315435435c6993a3086999f17e72ac2de81b434d235dc0dac79a15cc63c4dda116168c8f85ed1f5e431ee88b7366b9abe19ea187595f51c4dc385610c751d690cf0bf24634d612f21a613a63a6e1c233d4354c5dc67c67aa619635c69a4657d6767412a8f86786b869b3a31eb9875b162e662cb74dca197954c4dd5f16958dcd)
(k 7 11 0xd115332a294e10e11a2b0852abe1a61f268859cd709328e58cb39a279854d7b0cfaa6b396316126e59d5f385ad1aa19634c294e10a9967614614a51ca678654e13e434c2c2919c20bdb26b08b4a86156b385eccf8a359d2333c1432c267b3e0b099e72af65a433c659c25bb5a16918e3c85d9850cf48c246b392e31c2ce585852fc6d354ad))))
(br 120
(br 171
(k 8 17 0x2dd1f26e1d6a18b4af248c2dc758e31969880d535d2352435489b5e292cb86796947c48d370eb196a18b48eb1cd33d8b2ce08f1965e8c94c42b4d2989064b421929884e9d6eeaf2668cc82dcd31aa56848cad5c42ccd10550eb19e5b9bf17326e518e30e32623ac47c5ed4333cc70cf2ee12ab493134cb38518d348c2dc6a8d12ce4e97a0cb0bd28c5699513e2465dc989a12dc8104a8812f4c90bd354204d13359d0b485b8d748d6717347cc59431235241230b132db52f6b394317328619abd98b524cf5f42b45cc5e57b2d662cb70cf0d799e6586790b5a5670eb19d5dc14a2dd7b1960b532db517b5e4cf50d1d)
(br 161
(k 7 12 0x4bc0e32f5312f6b185ed635dc5f42d48e83d91d0b55f46696d5ed6333c7586785798b19e8bad217b2d2b1ad611d31c34c638cb35438c11f5ed9331c67cd7294b485185a8a31ec6bcb49162f25b46695632ccf0c919e2945885195619e5bcb73ad53)
(k 8 15 0xb4adaaf98b0b317abc831cb497b58d3105a97b33c5a45a4bf19e19ebda162d29188598e07f1de91877877a46b48b685a88b2f4cf18ea9821c558b14745e84ba1616d2d4cf57d6716d16d3246689d0810a3324ad16233d4916917b0c72f6af96b0518c754c31c678c98b757d7b1b12a6a3817eafaf6b5b0a8f8ce8a32be31cc5969031d536757b17b58d3708913a1b95ecb4b0a15f345d509d2f56d08b0cf16e659b10658659562da47b362a6dd8c296d62d6916d14a48c5b4cf28c28c2dccb31c18ecfad619d166166558ce99e32d5f2dabdace0d716632cc591259c18eb38dc98b1231236e56767d6d1232dabda926a81d6bcabe35a5f46147559d57c0d56755f5ed670be8c719a98831262ccf18e5e8cd59c16733c32d8b4c57b58d2f)))
(br 114
(br 101
(k 7 14 0x2c2408b394a2ce708990a50b51675f4b705baf64cc9197d3849d0bf2c203f93e4085f4792942ac9192f0b521c9933c4bce10beac214e12e5f4cf0c2a5e5b8428972956742cad15716142ccd1bd3423162a651cd7b5a6841c430b7ab0843a463420e15f4d0ac2b9818561614bc855c9750c58c205574c4bd)
(k 8 15 0xd88b52f616a0812d47097a5ec10e2c4cf17e56b5a2f6668d890b1b162c33cb505facebdafa19a7582466797a27434c6792a2c41021d626c712f4bf05f8b0afa4082cdb12e45e8b13341c269859c23c858ccaf6d78b9a3e62d7d1671c62ce35eb98dab16be96b16748c7933c1a62f61024f8f248ccf1992dc5899a0d32fcbd2b5570f90d32b41e41e42ec558fe147254be96a12a4644b8b0906bd8a98970f631e54cbb0a528e5f4ab2d6b985d8b9af6ab95a0f7264bd33c274568cd0cd1a6ab811f2c24a99e35c58afa5a8bd1d65ba86051cbeaf656855cad2942ce2e63eafa5a82b5616b42ce4c4b096a2864b97a678d105ed31292584ab3352f))
(br 102
(br 180
(k 8 16 0x11f54c8b835c585a51a21a4bd06999216a34c490c21a4324ed25459cb907c8ba3247690a0d334450cbd2245896e22e584255991432ceb88f92b465c192a1859d7134a89b3a33a2e2b3b16316675370285cd254cc8f95cc2c4449230793e56d0568953e45eac26a85899d17d08fb32768a18ed6b447c510b0b5a348d525411f2844a971069625cd0b89420ed15495674b68c496d6b445066cd31da325ad2e23546d16117247cf905b96a2c4559a27982ce50cb15c42ac5a97a16e2acd10f21232f427cd3224cb)
(br 60
(k 8 16 0x2cca98ab26e0452c4e2a622aea18ceb5a26250d630b506b962cc8af1572cc55ace16a67c639332f616a1722c45590275ac20eb1da428f34bc1562c49182054333c2d448cef3cdad2b44c448c35a98962408ab1993b4cb0cf0649d6428718d319e192559232fa2c4ad19631635e62c6b9671675ecb1867aae918ab3cc1b465813e428f348dbd0f3196449daa481661195dc1aeab8b308f59d236c448cd8891aae19ebd8ed6641765b44f8b69622da59a46dc912a48224b38b3b220bb225492c2ee827d49112e699d254d50b096a2fc5685989504998e4e8b58bb27c27d230952bc2d63783798e48cad09508f2b42b4871572465ac9f19f24cbf09f2ae2cc55cbf34c08f2d6c892367c6393304a9dabd9566a82cd670af47c2bcd73ccf9)
(br 48
(k 8 14 0xd3055cd70d34c50b20432a44842c2d4d32dc978718b590b34cad2045099e13e33c33cd30ad1a61ae5a8698b55b52302d4cf34cb90b52da4481a571284f305b850d192248317e2863cc32a5f4b70f327d5734cf90524af18e2ec5a9e619e978b389f32c2e4b73b45cc464cc8c89991665092a1b42e4448d305b96b225195c40b313e13e698b996e8c9122fcf935434c5185b9723544486a942112658448a15b4bd0584bd1f4518810a1146428de95a31642cb597b0c72c23cccf0a199e3546d64c2ceb58bb09b3162ecb5966bb8428a10a713635c35cb51462859f19f1b53f05baae1422ce598d73cc6aa4633229226e525572be1776c4cc848db1332a4aceee85dc56a862dc16ecc9aa8c96d224c9)
(br 204
(k 8 16 0x8cb3a196081196899d6bc844a3e4dd5f2862fa4c4205231a232448c5ec2ed773366b4c91233b4890225911ab674d508932d5f59c13a232588a13ac1e63ad796842f2d0a7e48c204a48918508c96742551912319233d490d51da1aa91b22cf8b98cea865257b0a1aee10a6498e0c933aa19d634c89034d6722439a448d350c50cd13e553081131624448224d5464354c90b98ad19e648d10f9262408a10a11924498e1233226a8a48c8b1659c509793b57b58c11219e409ae0d72fa5b8d78f90d748cd09aa8c85ec978ad33c2c427ceb08133cf31a12ee6a8ed0d711e919421da35433c918b71f219e769020b73e4d12fc2c4408851e62b42cc112d799b50d770b708128c11227c5b214eb0b317e35d231431dd5e5a13242b41166a8ed09b13e5e91203796e246409311249d0f92ee688316a1aee29259d233244c4a134d57)
(br 216
(br 36
(k 7 15 0x48ddd52434c2e834cf92dc2d4ed1492c426c699aa448225432ce584bd0ab1a434c758b11232ac55c5a8ab0b534c7657d3cc4c45f8b50d695a2bc5b9a625e558d69236546b59d1d95f4cf065a4647cf297a246674ed0b515a1ae50da53e48104997a2044a81f5711021b523036ac20ef5c5432ce2542dcbd5dc214eb1634c4c9)
(k 8 15 0xd535a1da4a8bd0ab0a30ed2ac950ab2c22c60b755c6597e9897a1962f42f4b748c32c5b9a61262543f86b8ba0ca1ae2e96e2ce5847585d23c518cb2d41562c25a9d616a698ed214569020fa07d2dc5686a86d6841f41046d5dc9892a214246b0885123524813240310cf9470c5bd584a18585bd59c50dcd0d6a46354a3a923e8795672921d61deb094977448dad21448cbd1bd05a9d635a5f5231236f467ac2524812c43242e8678758d32dc33c655570a7146b3992a4829c69a920da5a9da12316e32469a926a83e8168648cad68b50ba3b48119d35a3b4684bb9aa4c49511323e59c58cab85ab129897a03ccc97754933a3b41da5a9f2163324b3b5a1962d4bd16315f6b51902ccf90ab96748d49464d50c489))
(br 228
(k 8 16 0xab1f41943e97a0eb1f5490b117e1da2c4ab04c4293ac9d16a408f9032cab2742ac7d3444a82fc3acb7204588584eb2ac4a8d2123354b894214216e5e895324102658f934e09d54c588a10b10558bf2046893a0fa64ac27583ac7c82fcc71d6408692741464092a131254c91310ab1d64e9621463aca17540b13ac102588bd19291ac24c45dd672a60ab204f94cc3cc6482056148c48c798da1e614291aee1423245899e1a27c8c8a6217d584eb2d43cc1f4c910b1aa326649cb10b6bcb30509aa3ac3acc917abb856879971284204bd0a12c416e3cc8125458458ca1b463b4c933c2fcb38ef0ef2ce79a462c6988408f31aa7caf617a081324588a13ac2fd230811929881b49892a12a408b105b079ae298942678918b10b12466789197a4782fc810d12d43445f93a2b4f955c49)
(k 7 14 0x9faa658d951da2f43e5c50cb2c6525a55e40f348c6a8ed17a4482ce91912d7848c8964c0ed5245e9123d8b186aabe598408c59493aa5ec8933c3ccaf9d6c4816a7cbba0f37747c83cceb1473e4d11623248cb5a5f43e467c5a93316210265d7b6b40b53e4758b12f6d69a2065865a46d6bb23e4bd04a885102d6992d28214f967561)))))))
(br 90
(br 180
(k 8 16 0x14758459cbe86f51f62c0fa254bb1735ec7598b0c2b097a0710d08e2d6ac28e88e8bd5b4284da9da2623163122c438ace5e4b0898afa5e81c5614741620e2325612f4bcb5a35a614162c285897a34d670bd3456d0bd057d67316448a38f2c2842af2769960ed2e265876aae56833ca99c23e428c6597a23e0cf3e447ca3064d1f54ca3b5a35a5b8cb6d4ed1ad0c73e43843845e99e17a6ba2e47d7d0d30ad1c67c8a397a3456d50c344192688da26e11207954c4a84aa8e678e147ced09518533c7c8c71c23246595a3b25b425561474f3)
(br 60
(k 8 16 0x32c32cdc96233c5681925f45f4e32b45284fcad175bd03adc935c7d17d2742166585299e0a532a65992b6a922a608f33d2f0799a611e50cbe99ea4833d670ab54c0bf54d8b0cf2464fc5dd9359c21c6791e37a1536f56d5e459d7d524cb0a995f614953b424c0b0aaebe9472da56823cafaf65ac58d8b0a33262a65248f50cab9da678e11a67c833d790918eb2c42aced09d1da4084099e6583acb10fa27406d28e67a3a2749958419233c76a920684cf1d63e58f585430cb12335c32ceb06488134223e76a8667aa6518b387c9c6286698b0862c69ac254c76a866795a0919a64fc638cb17d33c62c4a9ae2464fc7c9c2b08b0b0a09f95ab38ed524584678c90cf30a768768c93ad530ad0cf6d433d611675e5633cc1c6b082da639c63b5674bdad)
(br 48
(k 8 16 0x4fc48cc295e09550c5aca184796b1ec5d857996898a195747ccf09190233cab97e28632cc70799661f24bcc71760bb2d6638ad2dc3b42555711d2fa35a56a86678bd3840d6abe14667af61924d98b0cf42c5f96e0c96acc5856837a98ac655cbd2da85a5e12f31c146bd99ea1833cad0b896e33d1d1850a52056d0891614fc528b1a62112b697a6589785788927e659da7182a8f704a96e50cbd0b71c21e6d686597a4e832d3f1612e2644bcb268e8678f31922f56d35c0b0afa7c9772464c55719303593ab389fa6e26c6b89fa3e79835a474bb2165b93218f33662cb597733cc9823cbb2d67c93150c0b74fc91b5a5c4c28ab97e56816e9f8c917a2ce918b30bd4c47690e44c2f4bf32cd3)
(br 216
(k 8 16 0x1bd59ca18c92c21c61c262cc7ace0e31c2c586d4e31aeb38d355c55c2dc2dd636d4384698d759d4330a58419e5dc1025ba5eb1868491ace16ea1aae10238561052ace25e989611c44bc3ad612657d0b1a620408b22c4388896d5672866145f56132cbd065abe0eb2043b231663d3f1f26141c4e1124bd585ad032d3f167615ad1ad384ad0d1ac64dcaf9730cb0b72aea1a9216e1c6978539e60922f458d711232ee19e48d89524cb59c1963e56764459d85091957524246a499158d8b0678c59a6aba3e7686859731634c0b16d54358c3b21b4cf0316f43ada11710cb2f577081062264b35842dc584cb57d1d)
(br 228
(k 8 16 0x3845e8d106bada0fabe8758588fa2942c8a14742c42845288135c2f4d11c24e83251d17a3686a0cb204649da1022ae5b42c5ad0812f4d71da1962dc5886597e18e979c635a2f4e10f916e2c445c5934420454c5ba862da79840996262979922e86588f9312fa584bd13a1613adad0a50c93ad6d0bea926b4ed1c4102b08b0a3a2b45e86786bd8b13a75b5a3b40eb326d69022845eada2c21c233c584a489d3ad7d067ac28e9771da19e5dc75833dad3b56d1442c26b4b68ed145231632c21f458ca996147434aaba921231c219e3857d5845851d0b998b27462ccf54dad17119e35aa495a054ccf18b48c97b5ab080cf32d6125ed6ae636aab97a14950c5cca498b55ced764324698d10eb4742da7999e2b41c24bd930cf3cc2da6799225e19e799d61a691b5a16d59cbd14325e524ed1b42f4d687185d0f327435a799a65f428ced15a408e10a19a64c9f24c449)
(k 7 15 0x68a3a57d791da1793b48eb6a5f42044e96d1f2ca9ad1951b54743cc1a2798b11922f4eb18b0ad144cf05699e17a1e64e9d6ec8c58ad4fc34c6b8bd19291b5a0eb2466b8919a633d7d05d9a615634c5e8ad6b4f95845e435a5b8e10813b4204ad52420468ada1da1e635e678eb246d68bd22589))))))
(k 1 0 0x0)))))))
(br 164
(br 145
(br 106
(k 7 12 0x193274a98b131a176192598af0bb983112d89620b33bc2c45d9ae2bc790792fccd1830bf2742545882ccc91196c4891b133e33e6c5671955b4790bf91eab99a05f90a25435cb39126689d6343162aead99e1121211ec9d15b2fe59ca30a35b4136a996d0af58d8d35cf145c4c83155b0cd2cebb84a889324ed)
(br 101
(k 8 13 0x152395531e22ae19ea996a1921525ab2a2ce6557706796a2fe548728e119e26658ace56c2a466c8f0f127d575f42940af2d42d411e5a8f68b9ae58811e4fda317e5a858a2e5b81de58afa28ce127422e4e8294b10589ae858648a998933c2dc33d533126b8ba5aada1520f2325791792642fc6796a45c5f5332b42fa59c8b8a70d708945cb52c41028b96e66856c625675f4628274448f22accd153079173132c483c8bf54d79067aa6628678d315329c19ea9ada56d8b05f8c699ea985f46bd892bc7b59c15e6bd6717e315772d410e3d953324ed)
(k 8 14 0x3061895b4a506c58d08f274b50b55b429c6499aca870a2e13a5b57909f0ad9a65f8cd0b50b52ec728cd18d162216b98b3ab6be99e5686982b46b952274be833ce116734c32ab683eb5a2a64e858afa6b96a1926542fc204d32fa1626b96a6696eb080fe3bcb38af324be8c50758fa6b95214616629cc9055d7d26c5f4eb0b15b4d70d734cb50ab96a1892d56733c4dc13e2c4b52ae6b8aba6659c76859d7b3bccd3cc314778634a715b09d16723c5b97e5a9a61de34ce109d16d2a45398d2fa0f63cc45cb7051a2e5899a1ca4c8cf8b097135a362ca97d6341ec12a3d83d9625b8d18b142c6342c4490c27093a11215727cf303d93e6483c97d2c4cd10b05faa6624b10b13cc67c9f5b4b535d1b)))
(br 140
(k 8 16 0x2b4b70c954c324cd15333c3acf309f95b1f259dad09f2de7985b59b0b3aee66cadb5a678708cf1b316e3cc7c8e12b419e56859c5495a1a6c0aee54cc90cf06996ebb82a4c954c224d99f26696d6545dc3f4f332a5296a2ee0d32d46a8cf2b45dd6d0c196e3068d8d533454c60cd71aa7e854cc90a996a698c6b0615359ca775c1fa2f634cf359c775770cf0568fd33c2ecef1ae16a5fb5e236538d354cc1b661ca29c5b9831673cd7d61c19a6a80f26a8ad196528f954c54c2a65f9fa1aa54ccd19360cc90d71fa16a1fab394a0873f4c90589ae549e61c21fa79afa99860d3f1f20933f46685a84499a5b8ad33c17ea980c554cbb9fa788ad33ca50cd1aebe8458cd32454c5299619238ab697d38c13a2b5ad3842b6664cd0b31ae2fc6e4d389f2942ee3c844992659fa2ae19231256c893f42756d15a2141872b626c6f2e632c89334b735517)
(br 155
(k 6 10 0x6a8c90d52dd770bb9aa325530d32ae0bd9535dc79354ed0c297d2d46a8c71a217d3bcd31d6798528604a55f42ae568b3847aae5ab2a05a85a992799ae15a2ae5a98e35435c6a97e9986a8b73450b)
(br 120
(br 195
(k 6 9 0x17d2b65dc7e83067eab62da71a2e33619a978529fa5f42d428d4316ead99e15b3067e87e9465ecc696d3542dc2d43e87e8a3334cf1d61a21fa6794a31a0cf294fd1d6648c68fd35553)
(k 8 14 0x1312dcc6ace0cb2d4528b69a235416a7e99e16f2ae35e635672b65ba2ec483555b60c35455cb725e42cc919507e992ad86a835d172dd850d7ada1af5b4a50c51922d4fd1af334cf54c192bc8b6b2a0cd3546246a9563f51751c6bc27cab8628adaae67a2e05299ede8bb9170c533d9559c4bc4c50b0d7a5e42ccf1730bb87b33c32d0b6bc32485b06ad86491719eab96abe86486b94a15751cbb9531570a519215a69ace8594e0a53f4a18cb14e678b397932a35c3467e99e5f40a53f429d7d33c1fa5297d18e324e30cf0b15f428cc932d0b2d46a83546797713ac6851cd519e3256d19a6885f8528bf3542c4e3058a8e2da2c4a535c294b68224d5334112204cd0d714e2fca5040b6628656d472d4fd33c0e313628ccd4bc8d8669aa1773556d0ad93138c38cc72b414e679670a513e6b9fa648324529c625e1ae2fc4789514e7e95733d7d45d9b))
(k 8 14 0x60ca395315725e54d8d056d836b46559b12f51c65553035d1756cd533429c7593f326b689f9931d62a42a55b3b415742c97a2e33466c9790b4cc76afa19a27c56c0e346c6bab6c1856c9f51dad18328e2ae4fb362ce9782ae6b8955f4b38ad2da4bd0b0d703b4796bccf03c99e75aa65a84fd830ad97d2fd0b25e51c38aad8eb54cfd0909a52dc33cd687c9311e615a5b50b2dc3e467aa65a8ab85bab619aa999216a76818a76a421965aa8e063867aae4859529c5dc85842cc916ead86550b4c456c42d6714750c2dc4caae3ccf902cebb95a66d432ae3cccf2d448450d7719b05dcad12a678b74855b0cf3cc19ee68f955ced5f4d3)))))
(br 156
(br 173
(br 118
(k 8 15 0x2dc6796b06a8e324c4f85d8b505a97eb599e12a16a274bf2dc2dca98cf17e65abe09d57c3445684985b8f621c21c7917e548bd5a42be57850c952dc4f851c7b2ee8f96a0c51522be568f204cabe6a8a916e2b4264c56443265ad5f0f62ce47cb71965a82a49506795a3c86b4ad16a44ad2909a616e27c23e5b85b97e27d770ce96ec18344b71aa24269c5b9a6afa6e0790c560c3e451ada5f85689f09f28c0d51e462a4212e2be3c9ad4ccaf04f9465f8628a55a42426b4af2d45e99616932ce10bd0568af314354628bd32d2113e09932c628d693627cb505e862cf918ad383c9aa90856ad232cbf34c5a41129095e15a32cbb05689518a4294605932cb533d23)
(br 182
(k 7 12 0x344a542c5b85a8d71a21c52d4b599e09d2ce5acd13555f0d10226508bf2867c96e177284568af902678af9470b71ecb58cb2f4b534c17a18a2f452a420d11d65fa1617a31cd55acf105b9a61f235c16e6b97a32c28c42ccb33cb51aa0bf35a57cd54cd23)
(k 8 15 0x48cd71a64c89b8998b548ce10bf1373849f0919c252835c6997e18e35c6596a8581e52317e34c344f1354142708d50952426996e1a61ad34ce10bf2947c828eaf96a0d32d5232d667848c6986996b26499a426b4d52b435c734a387352357c9706b89d26435533049abe6897e16b48c1c6549332fc2fcd15a45ac39a4c979484688c734c1aa34c51a4618973433c6d2664c85e5230d7051a46678c77342fd5f1a6b59422f223632c47cb70b75e55f035cb742d3705b87b1966b8cf1c29185187c8b995f54c3129ba1630ebb96e3462fc57cd35ac48416e909a616eb48cb51c18757c4f854b5a30ab59a335c7085788d97e57cd31792d667a46e696a1aa2d422c4caf209515e859a251c39a90832dcd5a4758c75ac1ad51c6b55f5e4116a995f1215dc4845ba8ec38e68a112a2fc638458c528d6b33c61c33d790ef5ad233c4bd)))
(br 163
(k 7 13 0x16d0f9484768a998e5ac3545a8bc8d12f4354ad1435ac46cb199319319319b61d9d07b19ecba8664432a8fae65b4ed5a434417b33cc3a865e450cbcad25ccbd0a191f5acad0cf5b4f1034cb5ae68f817abd97333c76af216a3b57f11f5b55f06286a9969986ab2a0bd196d6af20cf6b42f4d72d523)
(br 169
(br 155
(k 7 11 0x31c7289098a1c256863dad2d40ad6344e9aa13a798918ad385330c70cc94a3558d34418e6a85a9ae16a5f8d08dcb0a5086fd8f16e294d12f42f42fcc6a7e05b96a6985d90b35c34c539c231a2f4d548c17a4a8e32958707597e1a20b72a463ad2274ab03d952224c5885091a425a59118e6985f85298e0bf484484c518e698f212327c5b8e30d32fc708c72d4ed)
(k 8 13 0x18d0bd32ab485b8679de2d25e8999962f21c22f4a75cd230f915a2f42b5690bd0bd5e5232fc05eae691995634b502dced32c6b8769770bc97a312684ed5a4bf0f70dfad231cef1692fc5a55f076ad22b4cf34c3365ac6599e19e529e21560d3384a70ef2d61de999962f217a8d98b1960ef6356b35c2f42f4d30611326a97e14e1965e96b0e1056ad66a8b597a06b2f4b5634cf0b5055b1a31a5a99e3bc3542d4cf19134cbf0ef0cb2fc634cf5a4ed48d670bf44c1773369f8df9deb483b4b517a678b58cf0c399e5acbc8b71de31cbd3c543))
(k 6 10 0x3445ccd185f8dcb1a3c45aad666d6718b26e1e6b98b9abe0d1b5a5a8b38cb1c2bb84e87c9692b59516916ac3a46b08af85e96d1dab4ac606885eac23b5774dc2dc79868476aee69ad217933cf102f4cf0bd5a4f15ad43))))
(br 152
(k 8 16 0x798708d31923345ea4617b07eae6ab99e15733417b55d7333c55cd748c19a7999234c17f2e62b42c4bd1bb2e666ad29199618547cb98d35ad470c4a4663d670cb91f0614d699e7eae632d4711f5ad63034c33cc955cad05893719aab96b2dc42c2549199e7e82c5231232d4648d332d5b16b19605a96eb985ead222e6594706b8d35a4658659e2b582dd8328e5ac5ac336b59e2679faad866d6b59c2f27e96b58d3f1632ae5ac45c669472d615a3345aaeeb48438a316a334bd0548ad11716a5e8cd5a57d05f423c16e3daf64bc56ca32f40f64799a678638b712f3242f45185199a679c619a6ba2e7893717d34d43)
(br 176
(br 159
(br 90
(br 202
(k 7 15 0x15a15aa98cd18b3f4b6833d5328e35a54cf334c978a99f216e1a635cc919e1ae4f832db92e6a9859ccd3e462ce148c19a918919fad28b68d364454c35d231a65b5870810d68b6aa64089933c2546c5ad0b70f62ee9189f0cd54ca93247083acfd19a5883accd3e51902a67599263c54d232dc13e5d8d73cd370c906b47b13e2ee66865aa6649522a6334d11532da0e32a4fd19a58834c7999a48c2b56d3e569)
(br 94
(k 6 12 0x2b661cbc8c3b42a998f15351c22e6492f28eb98a388dad22a6c39a61175cc196c9ab661cbc96715b68d5f26e11b34c67851d1b11b316a99ae3165e454cd73ac17314ea9af235ad197732d23)
(k 8 14 0x15f0d748d6d0f90c26685d9a313a75819e3cb0a5c4fd0fd6c43243cccd16d16d185d50d0adac69b11b11c25687984095333c5dcc91852c4fd1142d2c783b66786784a9e669b1e18f54cc925eb9835d730ad18b5ccc7aa691832d7351c3b6758b9a3656d5f07596926ebb8b999e19e2ee6585d9c211b196bb9a62366ba464bc32c32d230d798d5cceb2b6afb46173059b5e7182557335cc90c9aa6684bb8b998b63d190b30b12da274d748c32c6b835d9356d5f45dad1e325e2740e363433c71b0e5e55315f4bcad0b108133c1ae5b96715325e719923846bc918c7abe5e41f2c5b621c638569034d1b316c7b465688b93ad681aec7ae633ea9871b160f963d870e330e2dd5f1ad25e3c6197784b4b5a4bd8f68d6d0f917119e4bc34c408a93e58709535a5c4b48a995b2f23aca932416e799a21961a219e3b646cf36b58f25e3e5a3335c5)))
(k 8 16 0x14e64864b8ac6819f3247ca2ee2ada0d74641968c8d35e4385690972e62b42b4e317318f1c634cad0ad57d791695b4c96b4688688d318b2160a73841ec32ca75a4254d32b4759921a64e864adaca85f8b9854d1725e42d8d097b0e22eb9b3e1c651816e91af2759920a738428ce31ae32c29c32d172fc32cd35a4bd2a426ed69190bf0e107b07b67ccf4646995a3ac15f6b51932ac689b97a72842c5f8c95a433d190c931a16e3f833d1926e32a9194616e75854d791961521627cb2a2f25ead253816e858f334cd13343248c832d5348c4643852363c63c33c70a462ee63c1d667a4613e5dcc9075a4685b0e16933c9186b9920c948ce1654a70cb23235c5f8709921962fc32c5fa46324d545cfd))
(br 161
(br 155
(k 5 9 0xc3ba615b3463d8eb13317a1a63acb52ac2f4d11db3cd770c90ef61d53)
(k 8 15 0x2acd095312f0bd2dac796622e31e75b9625e3ac8bb5e22e3ad930bc99528e17aa996a12a6c4659a231e54c6bcab0b532d1719a67845d9f1de19e2a46692a28e5dc0fd33c6ab5e8b82a5175b5ad15334413e8b97ab485a8cb1e608e96ac799e1f2a98c78adaee1951af68d771e635664cbb8bbb2a68c2ec6558b33d8f2d57d0d10d154c6547c88f8cf5dc19ec399554cb55a4d31871335f430e4c834c8e8c73e4758d70d89a36b4334f9069ae66bc3acbd8d361d1d33cb563c39475cd1838cab07091d6546696e0d6bb6ca99ed784f8cf0cf15a3728eb2a698648cd1a633d872d42ad335dc654c599331e19e19a6cc6bc6bdb333c6483c8a968469b2a1ae342b997963cb5019a5a96e7c8eb0cd1bd09915a254b8a3a1ca5c4fd2d4cf61d5307e9872e22a6654e533c0f933ce55f4bb82ecc596a32c7157b09755d8f02cc35ac791e5a9c211d33ce305699e2ac5b8cb395af45d19))
(br 163
(k 8 14 0x63a3618ead85986b579166ad9c615b2dcd708e9fa758678b1087474cb1ad0e34743ac38c75a3ab98568bd18a6b4b8afa23a1665e8598bc8b338c62b5ab4855c255694742dd6d0952f4b89ae0b32b6708979c619612a2c4b335c2be8e9871335f416e8e86593eb99d65482f458ad2152b99fa0c19732d22f5792d453933334c91730598cf5ccb496a065ae68e8669f26886445b8f34845a82ccb546c2d56961c16a32d5b09096e23ea98ad996b982d51d1961966682428eab654cad5a456c5a82551d5a51b5e4d30588b70b726c1ad2c57f46cd708bafe02c44f9ae615bb5fc5ea6635abc9960eb61c999790ab3540d6b76bf85eaa6999967784d86a9de35c3846b4274b697d2c46695335c274999aa65854cb71ad32c6b4a98d699eca8324fd0679fa324274f316ed6af275ae616e33c33cd504f8af19e8b99619a132095162d681ed7f27ca996a5b82f51732c6a9ae0fd5e4ef56d23)
(k 7 12 0x1de19216aad87597e59d5f15f19f35c1c6638a715f35c65b5e2be648ad8c91d67787597e8c862cad9aa384778b38d79de35e35e77b16658c595f0cb3bcd748c306344bd93342c216ad8f313348c48c85ad2588c18d1354324758e12b635e9182f4eb0b748d870918eb10b2b59529c3acd10c90bb17e918638d717e2465e86b992ad85f8bd3ad3354d37))))
(br 180
(br 161
(br 120
(k 8 14 0x35a64a8e1793365c4bb97d33c1712f27e96d33d472d41792d4fd1c5334648664cf2dd6b0c93442ee146cd95307b162bc8a987eb36458c499b0a32c56b1966797a2d654c344cf077aa633d870d151cd50b10c70af0a531c588ad17ade8a3af66a8ad8a3af61475c42249535c5e99a1891aa5b9a20d12a65b9ee16e16e9f8d715b2f66385e89f992669c632661c2546a8a391e2b651b363265f46b1af14766c7b08f2ac2a6459770a55c45597d62c4fc6758719965cbb99f5ac17a2c45190623d7b33d17)
(br 105
(k 8 17 0x6a8a916b2f40f213e6795a2f415a0610f256b7a3847b1f213e54c798da54816e3d9c20f24f92a0dab12568a11771e62dca985b93e5491218e27c3848996e2e24fc872ce42813e568f2659da0769e65484296e2f4d116b17954ca3833cd516e224659da16e6899a19627c2f45b45e9f213e6485b84f98b23eda96719676aa61562a60ad54ced1f24fb362a62b666caf19f0bcb3e1f2b6b364f8cd8e117a2dd1f08f32d471530ad15edf93f5ac1ec51c8f13e4fc27c27c7b47cf30ed2e20892ad771712ee798ada8e0a119a5b85d8b73b4654112909da56aa62e2b583466b41c5212e256b6abe8bd33cb5)
(k 8 15 0x18e3165dcf30628a916a334ed1a2a986585baa60f627c45ce32b454c4f854ce11eced0bba2ebe8a39535b413e8b8872f46b4ca8bd1770cf54d7b09f8ef2246656d35454c6aba61aa7b81466b8ab45c634665cd33a6b46656d3549f3346343b46b4bd51cb585fdad0bd33c6b49f5f433c33daf2feb882e6d697133d530b8a2e35a1ec5f4b151c2c56b17117f19eb18b8aaebb82f4caae619ec686fd9f62c33d930cf6bd5373451ca9af22f66b4336d6aa635abbada5a8354bd8cb14714735c9f09f38435ccf45c0a35c4d717a5a9fa6485a96b1aa19e1aeb5854cb599e5a8d50c71ae32c354cf1628b9fa1ad384ad0fd5f405d2d4cf15304799e6aad61621715acd545c3546b9f20d51bc12a678d745c5585885d2d4b733519)))
(br 159
(br 163
(k 7 14 0xcf1a60b734d79035d1b07196a5b8fd19a648718678b11927e835cb135435a354952f41666a99a788214b50af8f62f464962334cb047ced46c658b519a69ab60d70b53f46a87e99215f2d4cb0d534d5b5b405ab5a588cd56c91afe08f9622dccf19223a162d699b32c1e2589aa3cd73)
(k 8 15 0x7e8f308e8a932c33cad0b133433c5e433cb52c48b9fa22e3164dcb999a6aa3216b16a6b8e119533c2d4d30f319e2fc3cc588bd35c15a5a8fd38416a798bd16e66af216e68869846cd32d4678cd99a2fced47c2dc8b848ccb2d6d193757cb382dc30642dad162549c63442a4d705acd72d4648d12fc2c4528c50b59ae648bd0bd344f1012a7696e548b385b8d754c4f9830bd42cb52d66982d4d102c4a92dc5acb50af96b2a4c90a92951d0a90c945c5a95a19b57c688afa2e5acbd069a165accd07b2a6334ed32c2be668d317e16e17e306598d73c417a57ccd5ac334d68ccada64a2e344769aa0f1334334c90e11ad2a66486b86a97eb585fa1604a9e24645f8e2af2b599e4586486496e384346b595f2a66b85ad8517a5c4cf2d416e32ccf0cf0cb2cc46c6f4a12e65f9aa16e16a28c66b4633668cbf35d173f55b))
(br 163
(k 8 17 0x31c648d30b51732f2698b88b69526499604496a1da66cf934c34c35a698cb3b478af28d82d66999a3c4d50c716218e8d88e87b14a21c5899616a1a235a718a98a935d1b0b51a221ccb1aa17a1aa2c46bae27e8cd863860d172da599aa1aa7e99a6482a4768b532c196579aa0a932c19a2c4a99962fe8d96a1ad334d535c196bc9de918688dc9ae0b32546b8cd3243f45b98e18518e7e99e0b735c2f4b696618eb58d13545e46899605a9ae314b70d72bc638b31de0c53f4cf033d172cc334b69ae6a822d7932cb13c43542845684f8b70ef16e56952768668ef07919a7699615e32cd10cb95e66c6596a69ab60ed46c1dab899b027ca90b52dc33ec284fab64a9da8d9a60cf35c709fa05ac2f2614952d4539620b1614a508b314fd05cd6b2f27e97a678d319a344f11853cd1f)
(k 8 14 0x668bf1c612332c32cc597e57d67119123232549de1ae3541aa669de27c2b4b597ead82fc27cc73b4142ce876b5a5c4cd0ce99a31cbd1a2192344176908b519a3aced3cc63c17e5e8cd1a26a9460d318e768a51920f26a8334d69aa998334d5654ad0cd30e3446a8908909aa7696e1cd6b42a5872426145e9fa0ad8b160c3067698b62460cd518363cb70d50d534c16aad9ae3ad230d51bf1aa5d85f47698f62c66b122e6759e61d618f644b9852b163acceb2a1d660c3358b4cc1aadd85fb163ac26c5cc5298b2ec324669d65b9daa986685a8c79993f413e5499a3459518f4cd0b55d37))))
(br 161
(k 7 16 0x1470a3992d098931e342342768c907b9ab67c19a67b5e8baa6192b58c798928e27e35e156d096b1a267aa67882d42d5a108b334cf0ab06596a22da318f28e14722c684cb1a128ead8429a267af202ad9f2ce55da131e1eea399e5dc15ed0867a8eada2e15e3bc63c6859f2ce33ead99e5dd6b3c45e4b99a6cd8312b582d5ad2f6a38b58bda8e5bab634d87)
(br 159
(k 8 14 0xb586796a16a69845c5a88bb165ac3ad7932c3168b9aa05a99eb58324bf35ebc833d8b16f32d173f5191172e616a0b532cd71aad185a9735ac0fd10b32c5d96ad18ed05487cb3e5a8fd5ad6757c2fc3f46aa3216aafac651c38c1a65f96a0bd2d4d705b8d713e2f4b51da668a319f1e26a822e322d19793423b55f15f10e34c5f97354c2f56b2d4192b99466585acbf2e67583225cd6b179684f116b058ad667a321e22e65f91945c2fd5f0d70a535a1a96b48133c204758d732457cd09732f4b53f55b)
(k 8 14 0x1d60b599e3551f19f1d65ed9116b5ccf130e33e69816a7c9a6354658b59d630a684fd57c9186988b9fa1ae46c2be578cf32c32cd32d41961966b96a1aa7e97b48c3bc7185b99a17a8d85882c57922ccb0cf45c1668b9aa344f156c0fd15b0d7294cb2d43542a4cb3241913b45a857cb135ccb0cb32428459ca3176334d548c1d632cc90fd35c79817ec28c297617e2ed991ae7e8605850cb6649d3551954d330eb0bd1b7195192bdae634c19245c6a9e2c8a8e1aa17e6594748c66ca3abe4bd57)))))))))
(br 142
(br 180
(br 159
(k 8 13 0x38c1c65a996674b98698589ae28e6aad605f9ae0b554ccf3f51f0fd1962c45c47cb2a1953f5830f96441fa34d836143bc658c896d32a32216e5fb5a2e26b58311717ec29fad3835433eb59173f4bf6741922d5950cab065185a96d07199235d952c42a65a95f3060d5644295831920a560cd745c316674d50b535d6b2fd1b56c2dc0cb1ae655c52d51b1e6b382c4d516b32c7b86b87899612a2a4c90b11965a8684b8a2e22e1963546b962b586596a3b4bf56d7f)
(br 157
(k 8 14 0x1832f20b75e45a97e1ee46c484d303dc8db1e1ee46d5f2d458ccf38c1a6548f716b484ef11b0c59a65b8d71aa5fac209738c6b91b1aa236ce80cf50587674dd82f54158446cb53f4504f3017a5b96ab08f362416a25c5999e0cf25c518a91162d42f25aa366b87085988b35c12ecc99e1c2324bb3bc2d43c45a99e5faaeb386b870846d8335c3bc5f8634b535d6755d7f05492134c58c33c5b9a6ab83c8bf9e22fec39630ed34cd50af9ae22cb59633f55b)
(k 8 13 0x1ad17a1ad254b11e202159d664cb0c9895654255c11ad32ab08b1ada1536fc17e5d8384cf28d8719918e3c82f59b3321925f867b0e4582557b32666caf674fd59c55c6b5630d6ac23cc342b1aaeb39a502ddad584b8b2a31217ab08f35b4b503325faa63dccb16728279856c78aa66aa6617a0d746c2a4cb5845fcb096b11632c30a61c8b56c18ead84f96135d1b1613dcb105bac22b615b3556b16a16a8d962c8834d9506498e0b092a5a9ae16a69a3608f1c22acc71873246b9fa15e1667885791b31c699aa11b35cf760c32a5a96b1d62ac17a3146795a1660ef5acd335435cb70778569da699960fd16e6b865b4a15a2dcd32d55b48547)))
(br 144
(k 8 16 0x2d47680cf2d55717216ab1afa2b6c3833ced05e5575f4b530e56a8628e32a5a8a396b0f9058cbb16362d4333c35ea3ab60cf63ca3aae1572f267a765aafa0b751d910c58ab50cb58a1ab654d875842ae0cf3f4b5ab69d82b66b96e2f4658d30498cb1462ac5085a94a116294b166c1c41c56311a16a5085a94abe99e19e30e5b9a2a19e22b60b519e7e8d34ec54c56cb515730e634d35855f0c386a9da1aa688eb2fc0beab664cb53f4ab8d535c33c5a8bf95716a769961aa1da659562c255c2ae2dd7d56c55d5f0d52cc5f41e634661cad1792b6ab8bb98b16161caf9572657d2d4cf34d49)
(br 126
(br 160
(k 8 18 0x192524b68718b31ae19275ac22be524525572c65acbe8a495765c524332a4aae58d8b0c91872d6ce8b18c95f5610a9a7e5bcb1ada2c25f4ccae65f8af81e44096a0f26a840992b085fadac885247933217b28c30ea48f22c67883245eb7a1bd3257d0e0afa2f25f5bd2959900f2a494a1b4468852c2648b517ad099e17d6642faccaf6bb814abcb320af2de598cf192cab262d60bf674c9ae25b53f0d5192356356bd8d7b3234217a5f56161c0592341e4ad5f5bd33c5bc324cf15ec98be8a499d3225c4cf32630e15e61d935b4a50578cf5ed7727ee4ace17e3bc57ce32e60cf5f5430951575c45dc2c64a8ccb7aabafab3859875b5a5c43aa678d8ae213a75afab0838c8134a2ce694bd5b4b1)
(k 8 16 0x162a18648a39aa35c32a33cc38a3b0a18750d8d2c59f0a9a66c8838c6b9662f2654c395333d674645f831c658659aa2866796208bb362f267a864ec56d8727eb382c553276c889f8b59530cf50ca39624bd731732662a616b4fd7356cab97e18519964ca51993ac678192a9a66ad86645faa62b6b59672c69f859d9955c23e5e59f51d195b44cc9d8c9058a8e5a8bf0ce96b2fc644644bf2d4b393b25e1aa35c71a660b538d475b55f06b96a16259c1e2d2ab69f82fd3f0e4a7e7892f54c1872d67897d59d435c43146484c85f8f217ecf8a30bf35d1714e19e54cc196a17e1aa8b8448c90679ae5ab1a0cf63464b0e192beace18a35c355670be845c9f9ae29d8328c1ae8b97d0bcafa6349914e5f8c68ef1aa2fd2f325730598d725e648c385ba2e2fa45cc92fc16719e709660122c6b161e457a5e679c632c33c2441229f99e1e4e32fc4fc3c8b392a2163258335cb557d49))
(k 8 15 0x3dc9784bca917a65a8e2d62b4979572c2196162b092f51c19e7bb12b68c497731e5ac19235ed6b2ab99871675f4b68d350cb88b38679ee60c2eeb3a865fc714a99614bcab8c3862ccb1c21b14fc4fc8f2fe2cc62d7918b59ce34bc1d64e8d755d5f1950bb8c5ac2b387597e5b8a195a1ee6586baae2ce79a320f360c2dc32cadaae5f9a6a486647b9713545f5430cf1bd2e2ce833d575f4c486b83bcab214deb0ab38b38b385a8afa66a994128e658cd8332cfad62d668a7e4ec30258a8e504266b3aae6a8a385acb38b167d3f46c2b46a85dcadb3622e2d46899e50433d8759d435b4f1))))
(br 182
(br 120
(br 106
(k 8 18 0x27e34acf85893964c61d3b56c70547286634272678af0bf9eea48a497f27255c4fc9d88b122b597e50c2461467157f52446d3f13b5ac28c5f8cda92ab848c214cf28c5b86655f2ee9f9574e4a1ace0b332c2acc716b2925fa26688e18b398e67c51cd29395ec31cb189cb3e17e58cb3af633e226b1b4ab58b19fa14744ca1ad2a086b9130afb8a30aa3859cd748d490669aead822c46ca335c4d8bf54c51c67aae16e2fc26c5acbf67c5996908d97e17eb58b49aeada7e0d759c58cbf504059cc6b366796922cb591e26c33ca30a399a558b495e16b1565cccd2cc5a4cf828d9b59cd715b08f33c8986695e67cc750d1713b139292918b5a8e2be54cad9570615673445986749f56d6b14109356da12fc57c28d532ac2acf709f16951caf85ac8b0bd2926696748c4b8bf07b3dccb0ad99213ed096b126162a38588b38b1274524cd03f86f2beb38b1157334b348cd70cd34a6f46655b31d33)
(br 103
(br 126
(k 8 16 0x55ccd51c4fc5f54915350c27d470be99b524a70cda8635aa3962bc8b38bd0cda724fca19473144fcbf14729c22ca393b2866682e69f8bf0bf54c8b19f14ea39432c56b066d431712c4c4ac62fcb58c9858a86b38588b356c50d53059a86ab8b99430cd56c69c56d6b2fd3f0d72b61562c54351d170cd15b09358d210b193b23cb1063d4358cb58c4ace57c102be96b56c4853908551caf18919b1ad18f2c56317d59d43058a8659d3b179276a985cd5330e58d490812d230e5a45c5632c443a8e4582142f4911ad204cd0a19622b64994967c5c457c81644525674fcb5023d43334cf8244bd1bd1877245e90217a668204b5112214c914917a52ace11e1b51bd08148d8958d672c541)
(k 8 14 0x59d3f2ae0c5a922ceb18d355d890cd0408893359d034dc55a4c3a422a6674f71492c459c22c8b96b1172d62d587046b0e68a4205d22c35e478b345c23c4496a6683d8479167bb120ce2ce688624b48ba20c59c66cb48ba5588bae6458b58ad9161e5870c399b56caf1533dca317d0c48852d42bcd166ccb50c2fc27c19356d6b234bba4259c22c5ac4585bab62bd210af28c5acbf2d428c28ca505ad5b18750d2115b28c7b91a15b4845f82cc8d11eb38ad9462e9a214617755cb58cd923196ada4215b2ceb59572c65f8f72f539))
(k 8 17 0x2663ac2a6ce9a234ca085f8a19c62b61fa5f856ccd18ea382351b1891fa6ba9218e54c234b99aea187ea822867196e8b80d2204cd4fc8d95b07e91b2ae6697a4f828228c909ae31cb71410a18e25e9a2528504a197a55828e56ac613f334166a49532b66ba3615b35c56823c9f95a2d2c499a31d431173f429ccb2c413b59d530c716b32d410b58d14fc344cb56c4ed571570b732c698ab9a2a4a1616954c59c668f714134cad0ad28c2dc2b65ba2616e7b9670af28d9d13f33a50c5699614e27634cceb3258d570b51490bf56c8b14135c276ad94627e0ef22c9d93315335d5b0d750c2254933435d673f4c90a30469a250567017e688cb5ad5b42d39)))
(br 126
(br 106
(k 8 15 0x2c6122284685672f4695492e20b99674fca98cea8e8c8ab0a315b4eca993f48c4644fd232fc1225ea8257d6b15f0b158412e8c9731535a4af9632fc12e324cb1ae236236c885b92e5fab608933432c64abe0c93345f8f4ace8ca920b357d2f0669961925a4d751c28e5cccd25e59c2ed8750c1e424460d492bed2967048ac2524b3b921620af59dc1306b4a828b8598a51532825f8a1149149664c395b2be648a99471672ae598778971ae2bd930b58b359c2fce319f32d770b597e2cc4b8af56d1904786693e658ad95e14233a142c48f087962d5304e8f09896655359cb08a9abe33e2d6b3aae2c2a097e2a60cb136a997e35ab08b0a8251cef48d33)
(br 113
(k 7 12 0x2825e8282c998959cb50b095b2ae54cb50a517aa09472c42245c84897a1125a822cbd0f2224b1335190b513f282488b913f2c4bf0a713f052a7e58c2957917a27e588adb0eaf96a0c759c2acb888114266858caf9025a85f9670bf2ceb197a3264fd495050b)
(br 117
(k 8 15 0xa52d40f25a8bd42c484b712116a282484bd32c42caf8798bd50427e2825eac2266a995728e9199a24613f2c4a48b94641234fcb5ac24eca394929c51ca188ca920afb0ecf99125e2a8af89195f2c4122668b72fc2059125e9f85ccb5a7e54c9d9472864bc56cbf2924596a146196214a1962162528bf19a2861225f97aa099e25e28e4cca194961c4cc28ed6b0e0d72d4a9292664790be8bd724af8790bd5a5410a116635c35c35ca30a31266786296e21c32cb125e5a867cb496abc82a4af96a6656b4fc2dc4f8b32fe3bc3bd5b16128e8f9430b595b2a69f8b0a82524a19460b11ad2d6b0a7e50435d5313b332ab9430d72d2a3859a926683bcb9a7e2e6a0854a925f92f22cc9)
(k 8 14 0x16b51ca48b5a7e8c99e029d3f335612b654d2309714925ebc96b09d93f29c27c66c5889f4648b13328e16b584a748c29d69334c902445e8b1584b3a460b378459c59b926496909f8852c4654b78a4af65a4cd13f29459cbd066ac262ca4b0e67a820b74fc2dc9983469da4259c334b3a160a524454889121204b72d427e27ed689fb0659c4e5212d4bd57c26619e9f859cf319ea494614a5f845d3f2d65e89f844848a921225a99e19b19ea384f8b54fc16b4fd17266a997a66a32058cb3102509690bd33ccd14a1022be5ad0b13f08133cb499a5a816e0f2679025a9460b52dc244bd09116a6797ea08e49692be29250c9d95b05cd3f3328c89fad2a98a983cac25a54115359ca308b0a517aa093309b216a497e1022cc858408a15044ed690b51423d8504b991605d22c9f05126c3da7e1532e65e8a9b5a276b495f169504205952245a48587b56ccd324d7))))
(br 144
(br 145
(k 8 15 0xd716703796635d7f19e7987695aab8314679da2ce698d705f8df9890872fc5ac9f32ced0af0b573cb099e0ad2fc1365dced2bc5e862cad27c2d4cf16e698c49aead815e31432cbf3b430e32cb533c2dcd10bd1a26bab6afa7206995a35d57076aae59c65c33d673162cebf97362433d630ed57ccb0cdace1a65685fdad16260cbbac216659c2fe459631a61ae578cf2d42d5cd0cd0cf1aec38bfaaebeb1279a922922c239a0bf3b46796aa496b32d53)
(k 8 15 0x14909d55c9793b05b867996ad84f9ae9c81694ecb75843b4524d116333d2f01dab499e1da5ba76196a4aae27657c18922ccf0d3abe18a5b9733b55b4e4bf03796b5f40abb36418af1575dc46afaa18aba920cf4ec2b658cab99e1575f57705a93b31acd88f867b1a31d5309f15ebbad2a19da0ab1f219f5acad9775f40ad2ec6255b54d6950c169396a995b2ecb5aae1695dc5dd572be5ac50d614ecb704f95b54caf9960ef2faab847d7702e5bd1612d455d7733cd08584b53e57d08d0cf174bc817654b1276861cb52e461c5dd7908910619ec58af3b4ad0ef3456950c1debb829c5699ebea9279831215ecd9da5dd690cf047d832ee7696e5ad5b0c4879b36768798cf63c3b5770f35cc1f25fad6ab817e6785a96e17e17e5b89b0c532ced56d5f4e4d3))
(br 156
(br 145
(k 8 17 0xa08a098718d5ad3f3061a23541666899e3066bab62821a762d6b2ee32a505ad3063325e45498504ccd3b16c499b0b4b12cb899aeed68b196960c3066aaf60bd34462c678c53b42d66288d89d2d6c59aa0cf28c5b9aecfab63220cb67c3559906b8b3344bc9330b53b5ad56d5f0ed1aa062b326ab3e5ed572fc3460f96456b2fc35c698d563c63ccf0c51962fd9b0af02d589504bf05aa82c78c58cb66d6305a9961a23b4b597eaf857cb597732c0af6656b06a95e768d30a33445dcbd3bc5b8568c5166146658b595e1965a99e1462d45e8b70a333cd71330bd3447c8af8429910af5a4d104cca1322ccad6266d19aa2666e421454ad23725dc6e59928ced0f92d4bf56d6706aabe1a262c62cd30d11526b8c58d10bf0d12f42747935cd5584f7)
(k 8 15 0x16e314ed1ae33d671770634d534476abe0999aaaf867c5295f354658ccad68582d55f33c4ecaf96e1aa76ab62beab97e0658873b45babe5ac4ecaf842cd10b71f25a8d39daad8af86455f56d6b0c899eab97e3dc2dcad94705dcc796a5bad216b16951cb533d1334c0f944c1a68999e4bd8f17e032cd544ccf17e2265bad21a72dcb598f5ec1a618f16e6999e8996a0d11832ee344b91852ee60cbd18325e5a96e0379aa344679560c744cb49a618b33c6b96a28657b1e18b16a2b4cf0c596a6985e9ae1a65c8d2860d8b6145c9aa0e4b4ac58d73456b58416a2b411e699f21631855a4ab1426a8cf87cac65ea26a3835469ace6b4c899f16760c7b89f9c51da2dcbf57d41))
(br 102
(br 180
(k 8 15 0x65a2e2f6c3a8e17a99899a763460d75050b0f90ca8ca9529f8caa8e5a8ca85aa8ec385ccbd23e62d412dc9985042fc69987244bd0ad1727c9aa18b48c5fc8593b0d751ca096e68ac21aa2b65b822cbd32c66c6255b34c2f53333236a51cc48d50d559c3e4ad4ed571331230d732a5a85ab0e54d610f90599f2b08d1504067a4634d674ed570549ae61c998bf9a2504508ab06b95247cc90cb34d473cc2c22b451d410ad66c66cab19b34dad0f70f3199214518ad324558324ad19b3cc559a6cf876869aee19233632cd31aaa395344c27c5188504f8af664369aa1aa33cad0c599e67cd7a8215e33cab45d43)
(k 8 14 0x4e96132c6aa463dc6486ec312d7899b22685670f91892c25e8999aa8caae25eafa76054b12ca8ca8f95841e67843e5610f3215230d1b12d091a08948c11a0f71953348c91091684d5161324152c49daa48355230d554c32a9186ed231c56456b18f19232291b0e1522c4654f91c9355195842d4658b0a3616a58464a5e1925acad1da22e6aabe9f8768c788baa65dc549920f73256b50c1aa246be848cd53122b42b4a74655715757c1da5f42fab39e6c483c8599923b432ab38449da18d45d5f16755d233554915f123232c48ad0768b398b1da91a925acd554c62c1daa4abe9786991915b246ce83459d0adb3e2b4b3ad64bd5f0c916b4642eea4a46122af9aa9f81c627c679925ad7350d99))
(br 180
(k 8 16 0x2ce10b1f22c5c556c1a635dc554c44c7186995aa3a362be19656afe1477142b53b55c2a61a656a2619234c679ee0c92b56706d1a22c48550c4cc46c34d131eea394111326634c32268a76ab83b47ca262c54362409f93b35a589ae1232c4d13cc13f1d658b0a0be688588a19a20eb2c459234b70a998927628ebe9951746143459f32246868b5a286146468da678678679622fc638469a20bf1e4d33e46b4234b10d144c344f732423e23c6b8872442fc710d717e8d86b96228c2867b857cf74fc3dd412662465f9965eac21612dc38c688ed46c59c589e607b9963cd534cc46c3242bc5e85ea366bac21d646c1da4f846ced2dcd305095734c6495a898cf856a26658649eea38714588bf0bf6751b2fe0b117e6b81f269848cb116e6b96ad1862d173242c4bb99161c2dc7c8b105696e64b2a11a68ac29f82bc5dca99a6b38649ee05aa8e6983122dc57a8e699da89a86548d5)
(k 7 11 0x44cb3aae1622324fd5311351d6b0f30658b151c69aae11a33e2e86b962a4b121920b3a46768cf32c17ea493f34c7995a067b8a19ec4856a7eafa5e0b315f62ce314712368c47d6b33c54c2cd4918f2be5ad3f3241622dd4715335a48c45c5babe9f8798c18c197e5b86b5235f54935c226a383dd6b4fcd358454c979611ee07ca265ad7d34d43)))))))
(br 190
(br 160
(br 126
(br 177
(k 8 13 0x2c24dc38c1aea199e6683346b8579c234e5f86699e988e78c598317ed78b4b1eb08478d750dad0b096648c162718d717e988b0898b62664cf6442fcb483c9691a12e6cc99e0f215a6d5695845dc33dbd2d2a182ac6856133cbb8b326248db106797a33612a6f4bb82c4e548db512319b755bf0ea9b57c5a16c46ecd08334811bf2c450899705991b50e0bcadfad2c4ace03c4b998e18e2d4bf4c4e30c8b5e14eb98788bf05f8a76c4b52f62cc3c4ab59c2cc5f8ab05eb62989a562c23d4333d2f)
(k 8 15 0x2d4668e568466462ca1b7a38a6f57b33c5ed7759cb48cf816ad09bd34a275ab1231e638c678de9c25785f8deace2ce589cabd82f651ca1baa524b899a3065f8678bf1ae19275b3e0b5b7a6782c4669de91acec380716f4af0b10e1255877a42f659caf6b5695843ac5c4184b097a1a1316b39715a435c9d0c90e127466a920c959c668648cd524796f41de30619e60cd099ab9860d7365c33d4346432433ccd5242dc638e30cd35c5fa6e3ca19b644b996b342342658d085889908f335bd5eccf13b336b48598cd48d67063ace097255491672c4e166416e59ccb1c21675aca184b92325e3365ccbf73c2925faee0f22fc4aac22ce50c59d992c4cf39557))
(br 120
(k 7 14 0xad09d0cf6244bcad59c44c33d890c919e4c8294c71922f60d1a62d8b165e4b985a85a9bd132d897b59ccf4bc31cad098a5e0b519e97b1265ac62ce50d6b0bc8eb1a689842cd317b33c394ad47c62419ec486494a21656b32a485b8b985ab5e5ec6599e14a2646582d5b56c5a109d98b2dc658ad0cf58d6959d57)
(br 114
(k 8 14 0xa49436255714358c19e2ae5fb3e0cf244f70cf32c0911ee5eccf1f25b99a18b286678bf0cf17a65a5eb085ed6300cb3dc912f4cf5842c497aae4c82ee19e668f750c33462466ace32c62d734bd630b1838af63dcbd05f9ae2c42fccf2340bd33cf72cea18234cf2f66842e4f93342345ecbd19a9786857b12f62c669672c665867cb396333cbd866b262f647d8502487133c5f9f256ac218f2f6d78b08cfb5eb98c197b1835851f0c1ac2c58588ad0c596e66a6e18b67d4305f885ac216e6991f3e42f64c8f1b1616132da133c32cd08990bf16256a46b3aaed887b92f0a495a32e5242b5790b747c2c54367c5e49b91f132c88b98ad60c97aae2762928597b07099e568bd8c4a46d082aebd99e978b1891aae65855ccf2eea1ace05fa3e2463cad0ace2ce47c4caf2ab9435ad99)
(br 102
(k 8 18 0x11f2dc5cc5cd916dc33c5ccb720cbd869a4632c0d7b3e72cc99232e65dd9d7343e45ccb76dc5d342525571231f24c56312f1a350c2f67992f1960a348c6597b5243ccb1142b396b1430b1524b985249159c19ea4997177246ce9021462e679942abb1232e62cbc8cf8ef5842f6b0a3e19e33e2464aac2714d886b8b31deab891b3ab387c9611bd1a1664c3946a1818751d9d50cbc8abb16312312abace1a62f43acb5a8e1a67c81ee4892ac4ac25b8a18abace246b097132d6906480f26499e698f9254b88244d317b52432459c324832cc20c4f99e1a62f667a92ab8f9664ad)
(k 7 14 0x1130c599eb1857ace32c2c62bc6996750cad0a3b0a2c435a19e46833c8d35c9530a5b8f90d30952ce1a68f834c912fcb72f40f725467dad2ce5b86597aa18b38d723e33ea18cb28c1c63162bce1254384f92b5610658cf23419eb0b0e23e50c7695e2ce69833d6758c2c2b395a798588f92e21130c5b1e4a8bf2dc659a61a656859d8f58d57)))))
(br 164
(br 176
(k 7 13 0x17750cb386b8cf45c3ad330c59a6d185dccf1e657c97b0e2b657c59ccf15f35c5f8678bf32d230cf12f6342a4ab8978c999e25e85b021f233c9796aca8af9833022be5dce125e3160ad265191a667b0e196999ca0cf033c5896ad193316761d231923e58d334192192858e14cc17e64859d5f38467a2e2eec39fa1bd0af334c3830e91afe5a9e630e334cf068ccf0f361cb534d21)
(br 171
(k 7 15 0x34cb53b47285b92f2163e49d0e119e8b832cb512f2f24e87c8cf33433d1706589d1792ce634d32d42465499a76b121620cf4843125dc919210bf33ced34c8d8768ca8cb1d6c08d72743b4654d3634b50698c519e7c867af27293222e34c46c6996a0f919e53833cbb869b1aca96a196999ca034d77324589663cc67858a463e4cd052b3233c2f291b7a1775e4d3484ad0f32f217e4bc664cd3245e4e10b517e3c4cf032466b32678bf45cfd)
(br 173
(k 7 14 0x33c18133cb534c15a30e624b533d2119209516a32c2d4a314a2c4cf1172b4f108d0f608b1772be625872d40a1b0264cc396a0bb926c399a78a2e678678d70f660cbb99222e22e5f97942c0c72d583384fd0e510b18961cf10e107b324859fa32a61d7b1176051b)
(k 8 15 0x32d890e53025684e8b99835e42ccc19ca7e897b0e2f22f219a7cb1a8d87282d52f33c649321fa236c4819a7eb1a4857f0fd32c3352f45c16a678c905aa42658cd3b433c45c16a67a5e16a768cd93212f37a5a931246658979e6e28729c546c1f23c490b8abf82d432ccc8e357c2d4e50ab2ee78a5e0cf17734daf1192eede9311f2a184bcc919a384699231ca2d47ca36568918679a612332c2bc7b99e35c604d32d428645c91b1a1a631a5a9e60b5244f90f3242de99919915232ced3342a468491332346c09ca0b542c1964bcb533cf16240f6234c915f42c4bcde8e5078a5e625870d0a8662470878878b16dea2e5e4cf0e119e1c28b864af2bb85fcb50cf3c5313f567))))
(br 180
(br 163
(br 126
(k 6 12 0xd70c90b538423e5ac8b33cb10cf192187246538b52f46fd7122e2fe23e584b515b45c6f4b1af2d699a050cbd0b1af2589e26786145dc30e4a962a19610e323ead99e1c6668a19965a833cf135d21)
(k 8 14 0x6b8b09a632c6f4584c911b35c584f717a58858845cbd6240c950c659ee569e223635c6586b8e119e34d431432c20c938c6ba3632cb12d40c92c434cf95847886b8f30589e68f95b2d40b11f2b09521af5843851f11f2c223e589ae5aa360cda3e56cd3069a367195ac18718d316304a992a18718eb15ab085acad95a69812a769850b091a7c9a616e708c518e8d96a1e265a26048cbd35cb7068d8950c2dd6133c33cad15b1612c6918679e2658196b096a67432c19656c8f96e5a97a14e07b13e234cf2d4ad1431e632c10637a2d47b50c8f80f657a866755b2b4ed34d2106987b0b355cc905aa8656c24269ad616ab099e3e434cb1868c75a260b334d5b1ad1631a6d196b35d6116130ebf845cf10ab30e5a820cb534c11e6993e12a34cf72f6a196e2c245c34ced32c2c2324ef0918b5584d72f250c50cb583d9964c4d30eb2d65ed1f3cccd))
(br 161
(k 8 14 0x909710ed22e3cd6713327645d9919b1171924599e2762422b4b39da2e219eb396a69834cb51a3066c4fb7634ccd66416a67a42b58648648af3345a85b8af187336679e28b8116788b50ad34ccf4ed5b0cd0cd3c45fc6b8898e2069a263dcb396e32ccf2d40cf61cb58b58cb6fc7996a0cf2f466a2e1bf23e698cb3b5890cf0a9384718cd0f323e0e611a2f268cb398b254b896a679a622e7895a1ae33c45c1622d5b533d2106796a19e8bace7eac618b48427c34ccf68c34c3dc3dccf1ded1ad61a634e8f8ef0bbb46cf86799f59d790c90b53cc36a68cb55dd871af4cc1af5dcc945d61)
(k 7 13 0x6b96a12e5acb70c386b96a7eb120fd33cad07eab61c2bfa321954842b55b12106bccf2d55b58c306d19851336b456cb5067ab662d216f48d8f758419e2f22d4998970b73c50b0ad2fc3345a9a61622d4798569dacd8ccb12abace1fa1f267431656d212ce3358902a50b2423e5bd12318b2dc79ac6665950f30f36653355d37)))
(br 163
(k 7 16 0x6041c26585a99e2ac44c19e8996a362ab9a60cf5dc6986bd8722e1a6d19232d40cf2468b96a17a99b5a0eb2d49193a0d32d648cb53e43dc5995b1d648c7c92f2a58105b9a63e4cd17716a0a733c5a9620cf35a589920a733465a467e856ccf0ef19e1630579e6999872c417f274578c4932798cf2d432cbd35d231232ac0b5625232ee0265635e53b17930ead8ad8ef17750d6b33c2d42d42d49956c23c2dc1a52f4cf50c9914eb59f269a42b08f1)
(k 8 16 0x9097e3f5630b72663cc0eb394a742c59c1ae91a4263434ccd0d31fa19e728bca425384bd950d30bc9a667a425a89185ea4299a7645d57066aee1d6798302d697725e5a85dccd2ce7e99219e5ac0ad624b597703c95a3156733c4a82f465a2e5acbba262d6669ca19e6b48b9773f519067a2619e62c61c5dcc397a1f20f933cbb97ab59329086349099e6684ecb31771815acf905697744c396898f72ee5ad8119a1220359892cc4a9322d64ec8f2f42643cd8b0cfb024191a041aae3d89f2b5211ad634cf2d4d350d61)))))
(br 164
(k 7 12 0x69cd5695870bc9c232c6b8cf0c194a2dcbf187484b505299612112a5b96a385170658d723433c33cbf12135ca50c992f33c5b98a060ca5051b065b9ae0912be5b97e2cd17354f10af9212d46aa6e1e615b18754c264c514a6797e2c20792cc6ba2e2641e461c991614ccbf35519)
(k 8 17 0x16aa9804c9e267891848d892e66796aada7246456d3f047d632b667923232a395f5e460c9b9670678bd1aa4ec60d3f5ac4ecb5857c85a7e4dc2ce678d74edc513b27ec18c193b2ce2c4bd2d46b42dd8345d5b0d51ae1960cf56c708e32d4b591714e58816e64ccf58c33c6a867ac6ad86795b1aac3a42a38ad91f0cf5e41aebc84a96b1722f4cf2fc27e31ce30bf35c2ce6b9e61af1e40bf1e458b8a1a761daf22cb185f838da72c53f33c2c4b39c217e30eb397a1951e66b8ca9c2c196a27e17e35d5b2ce8baa6b48998b38b50d54cc354ef48c4e43846aa46ad891891a662461ae5aab629d3705a467b2a5a86bad64cd3b0a724608f8b72d66788b9aa8c93711748c48cb594e5882d55321657c33d2315f1ae8b8919aa16eb597e24626e2d57712310b61d6b2beb3a7e23219e2d26a8b548448c354628d74658351d61)))))))))))
(vacT 122)))))
(vacT 129)),
(pb 1
(pb 2
(vacF 130)
(pb 3
(vacF 131)
(brp 154
(vacF 154)
(brp 122
(vacF 122)
(brp 142
(vacF 142)
(brp 134
(vacF 134)
(brp 158
(vacF 158)
(brp 162
(up (br 126
(br 140
(br 114
(br 95
(k 8 15 0x9b04ba2e11b2b65dca512e488ad11715a548a99652e4b701d53f2444e8a90912b45c9ce1221674441d4b72a4274b90c19572362dd6718557c0ea075144b711ac185f5570d18ea26c4696ebb95f56c6846856708d56cc2ad6598a995f05b8eaab82f6ab8ea4a8af91a2ae2745aca93145c9d609f6140f24e97256c56c56ca9b0a4d94a618438ab8c316b1655e54114e47ca50693142948917d14a614b38bdad61662955b05dd572b659cac94a2fa5ac295672b236af209f1a4c52442be59cc309145c2ce48ad615b5ac3422956b0debc8ada2eab8ba85683c83512a52af2a08b594e5499e19127e56cd096b2824e81864eb3aac8274528b35d4952ca12e0c357ca989e5ac30c30c59cfb22e4e861917294b5b06c285ac8713629426cc196b0b3a2e5289e1f64cc22e52ace22ea9859d855acadb32136295572244fc2dd5b2ee2ce614872e4d5)
(br 172
(k 8 15 0x27c35c4785794e2ca27cbb96611e2542d6bb9664899e528122bb8c297921c2dc678f25285293a65875829c5c8cb07935c2549b16c1e44daf25284d89721c09530a3c94a24412a5c932598758970468d6528951664e9860349ce488cf09d2043022de599ce33c2cc1ce5999e30c912641f65b9810e7244604ab04092e2be7598613e1327396609129cbc99e4a839c39991196594bb96e14339cab14e2be2fa4e9860bb94e14eb98ab63cbc99e04899e30655ce72ca4c9663c98a0cf2ec13ec1887061254b30bb8950fb25c610fb0fb5dd811365c821d8519e2e43ec4d9860d6254254b9991183614492cc3ecca9a30fb7945acd1977674c2b024c85b8439722e6674c28ab1852dd3319119d57c69cbb9835cc70c57cbb9835cd33173654b306144fae65984e996342614b95ac2cc26cbb97209b1f4a51a130a644950ce9666144b8a5274c31e4d5)
(br 179
(k 8 15 0x16504c8b72cc0de2dcb325438c1776656510e614b30b3254a507788b92ebb972172579aa10e5d85c9650ad11ead85c8a725c3bc53aee14a25d850568ef12e23d5b21c5dc8f8d0877aee37877b7e2dc2dc2b46f21c614ab8af16e9d846c6f14a0ad594b757c2f6778af5acb30b70b914e4b8bc94a2f6644236bb8b71850312a46f6b4b3254c301d44c96617925c2dc2dc752cc7930cc50568a530c66cb2852aa65dc29c56ad6bc835ca90b594e26422ca93144ecad17714e558568a711652b1e2ee62c57d5b15f5ec62d8f14115730d3b165346b59660e21865995d30a18b166a08c3644174714beb22bc83797923e5dc5dcaf9665ad7b254336bc8c32a6282c58a08c34ec2cd6b21ccf)
(k 8 15 0x14a2745c96e0fb5245c8738b71721ce598af12ead9aa0cd94abc89911f282568a70a7166b599e2ae0972e412e548b92cc3ec1e4b32b55b0ad0b72d64caf209d3558530c1de14e3bc479d627c29c9709f0fa529861322e656caf9865ac3149f2cc2cc2ccc517317357c2444098a18aabb2209730c9f2dc2dc6143ad7d12e13eb98a5166619720b756c2e456cb715f2cc3bd6b614d504d98a354bb0b70af1660fb64427c57d912e4b70fb23e5d9aa1432ae56c9b0c516616e3155b5dce70c88970be93a11e4b9bb69c25d7356c3bc7d91f0752fa4e9d617d30657d5b15b55c57d6b2cc2cc5acb98e65ec2cc9f2942b654c4f94abc98615b1735acb3177346c78598a747c2a63791f5e4cf5d495))))
(br 106
(br 164
(k 8 15 0x166bdace1775d55717556c5b55f0baaee2f659430c5baea16eb996d2dec18664c196d2fd5f16d0bdb420f2b2861aea604a51813245bace17760c46cc1b264fc60d750f11833423cb0aac9f62ce2b6ba822d8157c15b5d4b38f261b622ca3063c8ac8c18f2785751836045d455cc1b02615a30c36c4991831672b21af54ccd9595d5931730e31de12e5faa6c2817eccaa6ad85f8b3b3219b28c2fc975d44e839d5b2ce57aee9982a65fada59c56c5b53f60c2ee5f857acec0830d5b0d3ab6a986486655b69d77196ba81e4a559517)
(br 74
(br 194
(k 7 13 0x1991995d42e6ccace1368b8ad97319b5d4b385b85bace5a4af947664fb11f0b31421462747b3bcc30eeb32332b3ad61d135a67d5f13b22214ac991b16e63d671dd17b68459d8f5d5af1670735595d4458acb561de8d89d3ec5fce797545c7a4e8ad62b6222b387dad2d68274ef07911625cb330d83)
(k 8 15 0x15b54cab95f2eec88664b5ab646d831af2227145ad7b0bd8896b5a11ad31ec88c8b2ab3856da10789b1765ad32a18f59d410abb9ac085ed6b0a11a356da115b294774a09cd22427d8f08918f59cb9bfa17356cafbe22be0cd16e2948959c2e66188956c714d08e2ecb322b62bed0b52039d5b57dc531e66464c63d67504125a1645750bfbb25cc2eaad87da7eca8a18c1ab6655a915b69435abab422fe5ccb39772b6c083c85991b11b60c5dd3f3ed915645fcc58518bf15f46c57d833ec1768dad616745caf0dd9f6ba82ce599bb3ecd29ad05b9f62ea1f6c18b1346ad94373450c284e69f6cab3215e0d0ace2b6bab322d6579de1e66957f0ef0b32bd7330d69))
(br 54
(k 8 15 0x1a10ad962b69590b6912c0824c9d11210e648738c92e417251a8e7d84cce6b020c959cb29596749917505ed7556cb392e12e1e65c8b15b467c2c51159463d690b91432c46b28e8b85647d9910bb9f6b38f655dc10b9ab259cab8bf5ac35c5f8b6ace51c2942b2ad8b9a8e2b2b384eabeed9f61162745788895934263d754cc17e998999622222f646da113363d6705293b59cfb6bc2ceb6ad61e63bc2cc2ccde9162fc4e85f8ef5d5330b319f2fcb3a2e09f2942fc599322245d427d1b1162b25d9722b659c4493a7db06c2941)
(br 44
(k 8 16 0x7dace55cb595f0b5b3ab98c08eeaea0796759139a528b28b3bd2b6828cba99533a6f5670c8ace18a2ceceaca5284e8b1077946b385acef1f6528a15b43bc59cc716e1465f8cd2da1de4e912bb87d8284c332a186c19530af51c28eb694a4cc2cc6586197e17e57ad67783ec999de4485884eb2273ab616b28e17e73ada9f87d8c515b6543cc3bcb117eb596d16d15b32a508c511a61ad218313a59cb115e14a5f975173564147284a31122cc4e8a53ec2fc2c4ac8f606113ae48f160c9905296267ca396745c3cc28cac9ae2b2658bf5ac11a598599422741e4a530d85)
(k 8 15 0x3c8bf04e9121756747929466828656cb31f42ccf30998bf18f26ce72d6b6856ca196745d6916d38cb10439762ac10aac96b2cc2ea388990ba91731c8908d8cb1360e26192e1473ec8b98e3c94a17e2140c24fc8d90e16960d590fb0d5b426c5331675b47925cb90598b39ae23c4d8f20f21de31c872243bc27c892fc9d1832ce3061deb38b34cc3528b9695b413659d3314acc877ad614a26c9d2c43cc7a4ef0dcada6583bc518518af5cc39c9d2cc5d44587993a44a660bf67c39c39cb156c35d6728e8b826d83010e2cd6d2e4851122342cc2dd67284a30b390e638af967274fb07b0b32345c81e4b3274c30c585)))))
(br 102
(br 117
(k 8 14 0x16e57d7514e1952dd730cc8ab14eb9ad608b27e508b48af84fb16cc962ae85ac6bd7513e778bc96b22c2dc2dd412d654c504458a9199152ba8afa7e5249f5cc3564f85fcb722454c2fe4496e2ac2a6cc859abe4f8ce34e57cbf84f84f97e35d6b0bf90a5585984697e35cb74fd5d32418f14eba8324a91732956d504664282ba8a99165489509556579054854ae6ba8538ef2556b1792d633a69d9919d15b69d3f574cf1772d62b6d28c916d0b713e23d5f0ce59852856c528f24aaf20bf324658b114229217b23c57ccb0a56455b0c52fab996d0abb0654c52af23c81e4a511a18a57cb119d9901d455b32588ad8af8952fe16235e57cb356c13e4aae6cc8a51e42fcc90952842954917b15f2cc2cccb1a721c47c9f0bf32456c3bd535e4a95d4c3)
(k 8 14 0x538539622d2ae9c62dc648c3058af22ce19b2a651c8b5e4a902a56d644bd8a9af2173295675042ccb58a70b15e4f10be8c59668ba9217b2ce56d171675acbc868cbb93b29c59c59d79504e32542d6368ccaf252468ca935c224bd8224bbb32ababa6782955315d28ead84fc498b357454ad603d95ea389f91b14e2bc935dc2da549772929d85993e11619c5245ec659522922fcac9223a84792a0d0a923c83a95e468328950911730de1945f9525256d29456c665832ee0baae6338ad84696621e528f22e657b4e2d65cccb0d78b633214aba8debd8f661814a61b321b430c30cb327e56cb495233216661aba58862d5d17516d20d4118617646c5d55b0cc906bdaf215b1574ecba8505751412f2ccaf62da2a6bc95b46daf1bc162418bdaceb58b595b3162f6b3830d7b06f54c1a168d6b27d790c593f1995d56b5dcbf1ad09f2baa98a996b2eaa083d84fa36bb8a497530d7333cef))
(br 100
(br 117
(k 8 15 0x5f432699adacc9790628b98fa4593f2a42b6458ad93a4fcb29460c50fa4b85990a0558c33bcb115747caf89f22c504bc83bcb10b31ae5b8598a327d5d4fc1ae3eca4ada23ec0877af24e83bd5b13f16b3bcb31f62be30d1f21d8317d2d65ccbc95d1ad2924e8bc95d4fc628aeb02ac836258b5a1162f22ae322af9660fa4d8598cf314b12a44fcbf877852ada15226c7d03e9364e8548cf314b16643ed491495641f44b8d79862665ad431af27e7d8a98c31995acef04b8c3274cb21d7505d5ad2cac19572b62be4ccad9652d6cc84284514a0c355c9d08b27e06a4e95213a5d46d5e417b1d4529862ea595b552413f08922d9d1d46748557430c186af95b0c354d99199574b581743a86d22c5947395312e42b062a6ab98a1533bc2745fd3325c618a48d08d195b2ee685752a425c6193a4fc5ad991d412ec890a3322155d5b4bf)
(k 8 15 0x3322ce5989728c9f81763e8a92c42a45f94a15325c25d5d16722cb58568bf14e22ca921c13b66cb79732d6519ae678cd89fb160aba2e30cb30c8a2e4d9432f2ad857815ed3ab6598ada7e7d84b9790ab98a4d83e99e1369f85d80aa338bb6642145bd752a55b0a922c56d3f2cc55c9997950cb10cf27e0f625c5d5430af3ec4fcb956c1369f9ae0b956c1d4af17515ab793f2cc2b6c1aba518a185184689d6054907b0cad689fabaac826d771771462dc186332aeadad397f1493325755756c2bac58b709b60c60c5b55b28c56d7f4fc56ccf2fce7))
(br 120
(k 8 15 0x1ce3eaea2bcc70c8854aea152b69791f41523e86a2ea1f42f25496b5b45394a3262345b5750b32dab581b4a529d850b313f29c45d751752ce6156b0a90a95d4488b39592a65ac8b0a72bd79254cf0c291a0ea614c308b214cb0c30539625b852829c3d94a27c488813cc1022f2ba94a619ae2b215e59ca716b2f662c5f9670b29662bd5b45c15e599860791b44a84a9221674fca95e42b657cb99795645f96b0a994a30c4086959c5ac64d791651965ac9114e2f2a19624585387d08130c2f662d1763cb58c2af2ba99e2e6166ad8bf02c4a922c22c9530abc8ac8b11362cc2c434260c81162598af56c5fc5fc912ae5fa2e2b62cc2fd75059859b0655d5b2c4c339cc50ad98e16631c9f9622dc2bcbf0b330cad)
(br 92
(k 8 14 0x15d2dc6b8c73ac5a4598294518bf0a52c4468d796d1524e9d6659862d64cc22cb12ba0af2cc4b87794a05b106528b996625ca308110661414e6156b5cc4b95d564d707912e3acc73cc2d6ac82ed671675742ce2c55d17e5cc8b0b58ab17eba98677822d6b31e27eae9d66782ad330b70b72bc5642bd6718e67859db12c55d38c60c13ac18254b75d4c707b3066142ccc50914fd591ae2b65f85982bd5b13aac8565430870578f6ac98356cc70564b156ccf17e35d170c08565732b6be98a2fd330b32b6166564254255592745fb562f66b4c289d5d4c3059b064fc5f8b9ab22b22ccaf574e7)
(k 8 16 0x5fc8f8f2116588a30b714e2ca2d23d8488a98b3aca3c8a98bcaca5183c98627ca535c20cb33cc054af2b38f20835e4a30bf05658f50ca71730815656b0995742fc294be86d2c454c9501b5652c42c4254a554d75079565793accf030d5b0813ed991162b64e8574b34fc56c0c360d5b2ae57cb3069dbb56d7d05d274c7856d535e5750ab8ba2045d49915b655911652ae1332ba55cb317926d732fe0eb122598c315e09f92e5b8af26c55cc18758cf6645f4889661525f57515e47ab658862da711e13a5b8be9172baab89f9575fc2bc4e9a10af1835757d0af0b3244bf89d2ae6184e84e986594b756cbf0971760b325c684bb2642f22cc9922c5786b4be9324e8abb022ba2bac1ad22b61795fcfb15618e5f825d5b286306b99572cc22ed697d2742cc4e95e3c8b995b2ae588c289d0b156c2cc7d97730a56caf1954fc91564e7)))))))
(br 173
(br 120
(br 159
(k 6 13 0x2fc2e6678ac8cf0cf16e2fccd19285af2458b58bc9924c82a42a58330a8596b6547d86586797e2dced0578b139c2c467858992354b306a9366b83246ab225b86b99a16e0d6f08ad2fd17)
(br 186
(k 8 15 0x4789b30c568b11172162dc7384d85fad62dcc319551c33c10262986d6833ca317e5942fc2b4a36b4c90d1861b5ae68b598a0f6bc8b5ada588ed2a419eb583549728e2b47db5a4a83342cccf204bc8638738b145c15e668b133c684a39aa16235e06575d9145c8b0b73ec9504098a26450840962362569860c934251d7910b192458679861ae2c45f8cf45ca90669022b422c5f9525e4ed7543b432455cc18ad3b59b0c91dab997d1f60639ce35c67afa166324668224cd31c65ccf17d2ddaf0972fc39cad45c65c5f86f4a51da4d8a10a10ed3157d0a55cc5ccad30d490858c30cf45ca504a9622b5ad066ca345c5cc599f62c43ec684b48bdabe2fd1760c14a2858330c5acd0ada6a8508ad0790e26286a8c319e529793b585)
(k 8 15 0x31c498bf149152648bc9ce1ce588498e73b42da2a4c912a17d3b5490ed614d286a8e72ccb70a52f22a4588b30a930a32d6b33c618b28be97e1662fa61ace3826b56d1bb5e430c66d676141ec6b49130aac825c2a4c315ad683dbd20e75f4b2b8217d2cd856451702d66a856992598bc99e30c6d0d71862fe648cb19e4083a4c197d0d3afab68da2b4bf0b29595fc3a4c9afaa48c1858861b062da5fad234260d9107b2da19231471b06be9520d518a35d830a51aaac9671831aa2b4bf1832c4326beada18674b0a1922d6b38739d22a65f8bf96b2c42dc598bf0bf3342fcc304b97e4d8c28bf33c39c0d65f99e5b4b145c19a768c28a997e67a3ed5916216292738cf0cf146564325831ad292668af97e768b386b8d5192c18e926457c5b8ed3ec3a439e6a8cb2fc679861661462c4ac9ce09769cbf0d535c224cf1971362b430cbf1120ed2056d3351716712a2a41cf355832ce3a5855acaf)))
(br 125
(br 95
(k 7 13 0x644e51da35c648b284b8274a3116395831772be5ac91354b71a71a708f2945f4c8859abe5b9ca0a5394519d22da25c322c19ca6a857830a2949d57da709d2beba9960b33940935f4439913958346c394d1ad6618e70e70a50e52e439cc530c28c2e57f324091294e535411e618e716e324d71a711a18af08658e52b42b4c1afe0ad5dd6b0d6b4e5ad5d3b517)
(br 97
(k 8 16 0x15e23e518953144c86a942166728c902a57505d4c896e4e92a2ea59c2ead69912ce4395e7082bce128c778639ce0871a912abeace059afae6aea2eec89ca1a957c64c8d8518c7324bc8b35f42fa63b227495a0b757c3067095e1d61c23b430670aee578d719b23c77b9e04aace5fc5b8d73846f18317557cb78ef68c7482b4e91da354c70cb03c991354ef1d61422742745090e2b251c60cb709d5f4953843b41663b9aa6284a9672fa12a21d833943145f4a13a412a708af9ca1795f4af9d256a3ec281c2c195e0ad3a4c70e51c21fc3847291e8b83951768c3de2da3a57d1bf694cd95e1c23943b470a36d799f2fe5bd7765c2dc2dc57ab212e7286446a92a0b728e4a85b94212a4b9c2ba8664ba9aa5184c8be92a15e508324ad1426382b4c928c284973a573)
(k 8 16 0x971d215a4399635c28c15a2ea4e8a31524385d47b29408921ca5354ed31c32ce1028c7b31c6b9920b3354254d724c0b960c658c56b432ce102e674874abe3d874a8ed69921670e92ce06347c87614b99961961ecc707b0448518f67481ec9d14670ae63acc91c6bb82b4871c628d65095183142438bf95f095274438bfaeec8823ec19462d6acb4a33246cbaad2306d48306c893a2cc34a52895166ac860da717551ca3159146146395755ad7309138cd52dc35435cc90449913545696e9d86a8644d532c578bb0438c89466a8c918e15e2ee4fc2255f21c66cbb89759c5dd5932ced0d535c09d166b38a313f21ccb02ccb49a53226a96e0913066a9763222eeac859ace2be43996c2827e57c872ea6595a70a2e2ea0d517251b0a18e18328cc92b430a628c7564e7)))
(br 135
(br 118
(k 8 15 0x3d83d8c935462a8e5785785dcaf644cd17304383d93a5c8a561427430a3d94a2a4890872b45dc1923d8cd51c8b9360568831124386f09b3254709b45caf31c13a23c5483229c8f65698e0f62bc5d99212e2ecc51911523227487497512e6483d8c92e4324bb06d3149b39c1913249b05c8528c926c644ad1ec13a4d8ad25c3a43a49b224c72dc51c5c859ca913228c56821cad5d45287395e638a9976718cf977011644b0625cd50c8aea4e43248954c3956b2dc2ba66855c97355172fc5d454cbf177072aee54cbf5e466c55cbf59c214c505cb26614568bf19155c2fd7547ccf)
(br 139
(k 7 13 0x4d96e16e5f85f9aa0ad5e4cf06a8b69925985886a99118a59b0a087324ad0ba99218a2ae25cc96449b39c26c16e528891362fce5183574d709d09d2246a8cd09d2ec33a448972b212e39642cbbab2c28734890c594ac28a15d41124799a1992242ce52891614a315d30a30a5b9472c4cb1a318e2ceae8ac93a28c294614ba8c1b2244b7615e172d185195931d9735c162658cf2b4e1)
(br 153
(k 6 9 0x6b8564d52cc5d85f8c91ae2ed530bf9533bc5acbf1c24986b8e50e58d72d6b98ad384394bf2dc0b32c4c516e2e66a8c99920c52c4be8a4992ba828cb35dce7)
(k 8 14 0x32409db325799215e6a85190e24cef1ca0c2b06324e70b10549ae5b86b9921c65fa161cea38cd97d28e6786b8bf0a333c33cb754c30a192384354614e92ddcf05ba16355a335c2e45f8d18bf2dce50b10af354ef0b701e4e12dcb132c0de6b8bf33d6b22c1995e45f8893226486449517d3a45c8cc99209b324d739c678d50e719e7185acd70c895a2ee598bc962679ca4c8a38649472d6089324b73a4678888cf38c7387498317f1bce10779921d2a38719aa3843a42d6748e165d0b0d72dc67b9e0cf38c51c37851cb134671899354162629ce13218a739d21d21d215e2cc5d9de9d9922fe15e6b88f38416268ce3093314162629ce3a43a4739920b132c5b8a108d32432cad3848b66416ee68678d52fc11a2fc8b2c439c708b10bf33d7d3955d))))
(br 115
(br 139
(k 8 14 0x588bf93661434edf93f2fec185fd832b43066fda72fe5f8324384b32b45fcb79362ae1665d5a70c32eabf97e17732ef097f17717f17e4d986ac826da70598c51bc23c4d98ebf8bf97e1361665fcbf6bd835f43065d431d936142ccad17b2fd5f0c30a31dc28c25cd50d0afe5d85197217611e5998a09735428cc92bc146478729755bcc326c2846b86784b9aa5983c895315850c90cf28c5d451aee568678549921ca3583589b30cbf17f15a2fa615750579755bc1e57f26c15e5697e6385981bc479663b8ad0af3525f86a8c918a4d86a8cf2b22fe628bf8b317e64916222324a12c591)
(k 8 13 0x598c19656442c48d16f324324594c55a42cc5d5770b33146486bd9930a58afa12a12a2fa2fd773145086295a13a1732fa729665882c45f952664c965426c5085dc872e42b4c317e15a2a45c99e09b2fcc53b42eab78852be18a5ccc8859afa11e618c92c42e6598e35dc67c3ad9b0b75dcaf97e99860cc91622fe2fcb307085989535464b062c56905f95a2e433cb10ad3257d5746fccc8d3a7e394be86fd830b167cb997d0cf89b31426cde99230617eb990a17e17e2fa4798a33cb15e48b0c904a8e50c7714b2b22322ac84d8b997e648648a366d792650b))
(br 100
(br 175
(k 6 13 0x17302bd0b5ace911f01b4af2925f8a50bf32ce90468a13342b4b69733a4b330c6a82245f9d26b823e638cf16eb98196d19865f8664ceae6b59d617e5cc2fcad0892e60ee618cb0e92b45ccbf47ced)
(k 8 15 0x8b8b719731c1bcef0e11675742cc5684b9decb99e03068f95e569c2618d50a31de334d70cf2fc2fc5489f89f97f33473469c5ba7e5fd83574306aead6068d992ea6297e619d612e18aba8618cf65c66435a57b225b4890b718e146678c32b454c8b96b1aa3066197e7687584fceb60c574e911f17e7696b0ef1ad19112ed584c86b8972a662b321c269caf47cb583851f1da2bc26ce907915e77aee1d608b69c578d3aee5951f17766c2dd532d65f98634e19a54d5d051a3e2a6bc8c517e76855d1f17ecd8ce8e68bbb3acc9795accf19936268c2da7485b99a102519da1deb5861af20ed2f266952a3819d2fc3325faf2e79af04bb3231d1f3ac5782fc8b33c6a8cc95d1995ac709ae08b0bf5d5a31495e4ca85b8bf5745242fd5d0bf30caf0bf5ace942d73))
(k 8 16 0x166679ca0b31d25b9a114a19930a588b95f46b85b8b11522e4529d61ae29469c334eb23c2da529960df9a710ebe985394b768c3ac614e55acc30c31aa4c8be8be8e9186614664c28a95b4870b718617534e8f9ca31c5b4619aa4e8c2850b32d29da2a621c2dcd50d724d330a49912b42dc528478a530c629ca334644d51ae8b866ccf0b999e3bd6b1aa16233cb5860cd542c22cb757405e4652f6549d61d6294234a11a32a5993342a41627596d3145c99e35c5b4d530c8b8cc97516d34aaf86948d45c17530ccd11ac1830d9b5ac60cba861b76a9869cd29bb5b4d53b569))))))
(br 143
(br 125
(k 8 14 0x1730c30c36843942845f4b338425d9114a1c21c21c2c89861912ccd52dd8504b84b95e61ad217b17b3b464876b166585683d9d23146ecc29961962fce52dc196cb8773765cc18325c64c9d146b996e2ec2acb997e6a8dd82fa4ba36322c9b2e2fc0ed5d59b61464c326579c2b9986bbace0758619592ce5d45f94a769961d21a72fceb0e92b414a186759d22fd733243062ce5682cc951d2b9856985294c30c332c0b360cb9986294bf39430a2b219b294e927ccb0e95cc2547584a8beb0a2ce565732ccc338421c31c64c2945992a5bae61ca2e6bb97e17e684ac8870910b325446c8711b2fc890c3175274c18508bf34a8d82cc9510e7294ac29aaaf8bd8bd8bb8628e11aabdb0aac832d85346af818ebfab218ebd821d7557d9b0a318619730c57d85384628618c931c0b7694ae855abe09b25caf986c29aac18564749922dc2d2619c23142be7498e18e25c30aac92a28cd55cd47)
(br 120
(k 8 12 0x10b0bf0cdace55c31eb29674fd730b9ab2326b3b0a67859caf1674fc204b8ae66489f8f316e2ae3269fa162e63245499e1923342ea1f57333cb113f0c93a45cc3284a97e6784f89faca54cd726435c14a4aa1628651ca485faa617e32d671526482fccd029d6717e64ae628e336b39532c4cf22d7906140a526d855d4c715e6a85cd590af2ea5185dd8b1855ec336b38a35cca733c244558af0b39772be5690e0af14e6489156459ca994665827d5f30615733c65aee54c2ea4b8af27e6a97e0bf6b42ac9f9022a65f46a55f2b213e54d795245a45cd3f14a224af04d90214a5f54914922575334ed)
(br 135
(k 8 13 0x58867aa67282e4cf19670838415a70b2a14a72ace31655c1ec66d575cc594c9973394cf15760c33d4729c2ce728b38b10972dc74af24c8a984dae60ca30a14d831832d256856aa60971762984a85d99a56ae6708709aa30612aaf8254e154cd7065183185326b3a162fca98cb0614a554cb29362ae54c51caf9572c442d6717eb99ca6185f5830b719eb98ef10b05f99e5b8ef0e53558b1850cb5dce95743165a4146a985cca766c2e654d9b2fccf22c5a430ad58c19672d2ddaea0a999ebab162eebf9562e606698e30d5364c54c334c35dc2fc2dc2fccd5dd8b26ced)
(br 100
(k 8 15 0x50c2ce60d990669de28e75936bc84b8cd37619a6b84fd832f675aba3065fca986b93659cc30cd2ba14e708c32b45f826d911cd286ac8dd8558c365d6713f3321d6448a195326ccd065aa65f9da326326595711d6165322b8a7e54cb4819eb29de2a674833ccd3843162fd650b155ceb66414aac86785496219e669de2ce19e669c227e7494e16515913f594eb0665cd5c4e95e4991670d51d2385771570bf0caaae62b32594eb0d71d6b485dd672d2579860b34fc33462ca335c59c0fa6796219e1762bd6927e669de2362242dd3f3a433c22d0b1860b12ac799834fceb5746445a43acc51463aa5f5775642acb493f19eb38e90a91722ee2ee574af04f9166791214226ceb1992ba5e53f33433c19a67aa62aebb97e76ae619a171294e904eaee5a5a30b31732fceb0bf028474844962ccae611655cbf3ad5d1731860b92ceb999e32c332b495a11233c60cb69733acbf3b55f)
(k 7 14 0x66c6797b15332da7054af259d751d635c196614e50bb8b339459ccf57460c5b4c29867581aab695d17769cb48c8aaec584eb06614274275855ec2ba55cd399b5b4bdb4a76abe0b717533ced0679d61565babe1da6a866d5730d73)))))
(br 152
(br 135
(br 171
(k 7 11 0x336628d705d54117563d8b33c8b0e726c18a2e6ba9ce1167089d2ec66c33d7728e65832d730cb2ce3065fb3661877859cb99862dcbf0bf32c65c30d7335c12f395730ba9ca5f832ce559c1cab39ae678b38dc8d765c6e5733856b)
(k 8 15 0x66ce117338c7d814e70ae665ad20e75cc31465b1e0d70d739c35c5f8c33957360c37661afe0e932c384cd0e52fc71aee162162678d71bb3341f635d830b994e669c215e2c46642557d384e95ad5d0ab0589792ba66866975294334f10bf04eb260cb2fc6bad63225057529435c993a50b1730c72f27185680f263ae62b463c63b0a5386385d4c729c2ea639622e45d4cb38c6145c864c4a94e142b598e6b8ba9851165da1617d2ea32c29d830cd5dce30cb31cab384030ad5b06c89562e66586f4bf5ace518316b394d70cb3c45cc216538ca1851941946bae632d6b05ac4329c4795a7098632a0a74bd9b19b25ebe9770e117532d8f17525e1c2395410e55758b0569960651792ea5694e2fab98cc8dc94ec29c237a5f8379ae0816f45cccb3c56b33d67))
(k 8 19 0x18334e0ed31c628c30e9179644d70b99865745cd0b2fd530394bf3b4aeaae1a75cd7d061871aba7084598a1467684fd0b1861c6bc8ae8c32e43ac574e7314334628ef5ac294574a10c590e568c53b4bf5a406d38cb10af0a92ba6586594e2dc1995757331ce1070a166b8538af16e76859ce130c17331d6716732c718598eb1c61c2658384ba94e2dc79ace668ef06599a768e52ac18f0c78cf176b394e30d730ad32c574ab867ace719c20a532ce90b995d2a62eab39c26b82c45d8b719630d572ba7292e1d273830cb11731262a61d28594a0e314a859561523a4b71731de6199a39c5ac29575186162ae9ca3b4bf50432cb58e316b5cc33445ad20a531c2fc102ba94e678659d214e2d65f84099e66ace7882fcc315d384fb))
(br 161
(k 8 14 0x1bb384ad17f1171daa9b9a35a15267867865ad6cc8538af3b43b4c71ad3326b8eb65c54c1624bcb3b325c56b16b26431e5ad951d219e4bce11993ccbc94e14e2b26789f85199ea99da4cd7315919e4cc18a558599771dc27e2a66785997555d912b4062afaba8ddab2bb85fcc58be284d4a7e4da2e1da1774cd595cc09b5ec2ea6795a8bad27384fc6acc59664d826cc718f2d6599aa11213f39c9b324156224c733414a41816245b2e2aca7166678c583d829cc922c4db366b8324e70e731cad3c43262f6ac8708d71aab4832c6aad2b3a2e4ec2d2bf9ce3365a56b065ace15927cd519238439c2ecd51921ce6380e121caf15927d9732d175dcfb)
(br 179
(br 95
(br 159
(k 6 13 0x1da0d5af2438439aa2acb49111da978668d515657d6b0c19da46cb70a51c605d4ad2954116b0b895aa095d3a45b99a2d26aa161da324b4814aa095d0cb5ad8b42ccf)
(br 103
(k 8 15 0xab04b9e21e254a1632c15278ad62ec156c58cb012ec59e25cd7542c57d7b1850ed6656b19c2cc1e23bd2f0f123c519560cd0b72a4f10cd1415cc156488a718678a5e1aa51a161de1e25499615228c254504d096d2a4ba9710b1614f109516628cd51ae3bd6b1e42d2668b10850da1622163498a0ba668c93c442c6156b3162d6b99aa0861bcd71de0b95e432c2158b21c314c93b48b032d731662fa295411c46f457d852825dd6b03b55f6cca999b17d2ee6156b21c0b15956b2ee32c295415e4e5)
(br 180
(k 7 11 0x15d3541833552f2a61b93b457a2e1aa35cc3216de86a8c318b25e192bf9bb3b421c768888449aa558378a51123550b0d52dce31aecc814a66a162f2768c90ed3c4196a99de16e6b8324ddb325c46ed852166aaea10b16e45c619aa35d1b)
(k 8 17 0xa09aa979170559c63550b16e14a3bcc30979865ac5b95f28211b346af9aa728c189798645c35d0b2d61d21aa30c469caaf8618d511766c21c6185ccd518e978658d745c85a1e37215a8b8659da5f432cc33221d285abe10e4bc8b86b9861c6859e25282be3ec789aa32c8716e1961da16e589aa8b846c0d23b4529ca354fb6e4164cb16261830cf10c33a46ba164bb0a0c6196354870e930c196748e342c42cb70788438684b5942254cd1e45ac9d15e6a825cc33a4b301766a8b121c4bc659864b8ac9562dce50b12220bb146669921ca6645cc5cd8522e1227d96d6e45088bb223245d4b59e2192a09aa15628c15643996768768b9a165b9120439aa3252f0768ef354658769c61aa728c92ac21d1101ac7f3545c8e9183394c30e32dc30c28c5d86b12e30cd509d19a2ec518b689d12e6a8e53b5170b98cc8f20a732c9d3a430a78aea38d0b29577))))
(br 125
(k 8 16 0x32c6381c65b96632c518bb12e1c62ec658b321c639aa0ad17219662aee32216630614a8d89d31c26631d7732c5d8b722431c773540c8972bb90e2cce32ac2ec658c701127793a5585098e11b31cb31462ecd51ae1125b9920e31921c62cd5f0c930a2e65795f60cb70b31bb15621c5baee16e6a97606b18b25d0f16e156af853ad6658d738446c518438a12bc5dc2fe5ed772761c33563c462a1e1c257b06c28578ee1854bc3b5775cc970c28650ee3c89519618e25c8d89d12a6a8c287739412a7295a07729ce92944bc3547090f614395730b71c23a4ad2ccc300af324e1224bb1bb0af65ccb0cb1863245dc6a8b71493241ecd70bb9ca3247095add83f8bb8c32bc30c519aecb94a0970973b457c0f657887384a532c5b850986057c875dccb0972dc12edc986728658af96e6a860cc335d8517730a5bc2b4c30a5186cb8bc9da197224c90c935c25c649aab482b460d850ad30c3065acaf65ce12cd17)
(br 135
(br 103
(k 8 15 0x12f2ae85830d852e62b455b2628255c72b16316112b5842ca5162c28ba96b5cc2e62e66157542c614d086658520c5784aaea15eb9ad6042946858ab62ce117515725ec58ab0c29861c26f4ba95a15a152dea821162ac891852eab9ad67682e658a1631e162858ab62c6f4448dcb0a6856b394a71732d62e45cc5cca5054ae6294e50e50e5295850a91ca4483488d0b3294ad1e4282528d197515e569462e61524496211614a729aa2e62e6629850792e6614a906156b224b13c4cb0c9b7216b32c70b460b9b3637a5cd6b68c650b58b5ae6d191214a2d654ccd8dec29ae2ae12f664ba8caaae858ae8295a329cbb99615e7686592f1dad5825cc78729412eaca8991595e50b1dac985c81bcab50466ced06acb15e48b54c162a085882c54163ccb0a519529cab0bb94a21666ca76c414aa09322821b5504b122c0518cb2950b336a0b4616963c3957d5742aced62ce3)
(br 180
(k 7 13 0x708559c61de38d8b2e61ae1c61de6b4c28c36ed8312f21645d8b6f40b142cb9860cb994e638d18c998e6b8bb0ad2e6619c20ee196156779125ccd50bb3b414a2250b1112c40a742ccb14a35c294cd176708a09aa17762c5d9da71b320ab38c6b8a08559da45d8b03bcab54dbb11732c61810265b2e18eb99850c71c22e4529c63546185c8614c7294d742d75)
(br 89
(k 6 11 0x2ac648376bb99318b57438d332acd522e0b13a42821bce935c1e4bb9563245ccae9aa1967882e4b10a514e574cd15d2ac284d538d0b183021d932ee1bce52b42e4af8979932ee3c50b5ccc3)
(k 8 14 0x19a2ec18545ce11c65786598e0ed18e5ac5accb2ac196559927782e6708d522e15d2666a86a9c2558c315a658099b1e574b92ac659aa31c859c61c635c6388b99635613a6598618e18e7182e47b11a1ca6199611a196619ae85b0a4b85183a48b99619732cab25c0e145d972e61967195e1bb0ab2bce32ec6383d855ad62ec659de05d9deb987295a61814e8583950b3368b88baee6586598626632ce305d93322e089196dcad6858b58cb30cd703ca1610b29c65ad61ae6198ec28394778b99850f66bad60c965cc28ad03c9ca619961121c23bcddaee2ee354e30ad0af38c850cb31cab01d22b92e394cb0b90cb3148f0a092e55818ce91ca10a35c7b1565385398e2820e550575132718614d730d0b64ca5))))
(br 120
(k 7 14 0xb30b5916116448b30b11755ac59b0a6785ac890c365c354b5b0a6b85dccb1930c757c4596614131c669c616632614ac28c99664581622959322ce305991632cb5ae66781aa6196616e29ccb0b5845b5eb99a905298e2c45eda332e224a70c305298a53b0a19235430cc532ccf06394a19e5f430a4594a14a538294cf2e65b8cb2c42545399a71aea16e0a529ce30a096b22429d8515f38ccf4fd0b)
(br 175
(k 6 10 0x768e118f0378ba92e6794a71831ccb5cc12e326b98ad384748529ca598528326ba94ab99ae19e4fda90cf0c30b596667ae611221c679da196748da8e935cc9)
(br 160
(k 8 15 0x2e6679c21c232c2ba2a4e133c5a4679e65382b57317315e33cf32cc4fce916f1662e6334cf15e4fcd71de1750c5861a5e708ed1de5d59915eb48ba9691d23b4294e364cbb93f28439463831ce11aa394cb0b738c146378b70e32e6538890e323c384728e332c27e7083797731e31e5896b394648ed2b4cf1de1960a5394cf18e3cc6a85b9c63bcb32ac19e56830c0de15a1bc5894a7183794e678679730cf2945693f32ce502e652aead782e6ceb322e6baad219e31e25e64ae6c983786394a718be8c919656864a7e708618b71ae4fce942c97)
(k 8 15 0x19629c768cf0c735c7787681568bb32cb8ce88d8cb6ec6b8cb9deae91219e29c13b33c830b330c28ccb3847795a12e3347085e50b29c66d5d1da4bc0c7a3659a5e1652e263cb79662de6ba1614ecd81c2bca162ea6658f33c19e675995ad930538579867083d8c33a4768cc8af32c1962bcf30ed2ac619de0ce8f22bce11662d67799ebb8ae8ae8599862f2574c597529ce118f1e65bc3328595333cd70a72f230cef12f14e76ad215e4bc2bd6b12f1e62dcb30cd9792d6799ae2ba678b58cf29c14e3b5771a95accb4fd73)))))))
(br 125
(k 7 13 0x9f9590e69aac2a5eb98615594ec224166c99362fcc29735bcbd98306497e5643857317d5957717b05998a29464afe68c39c30a5d8b7354648c34bc64cc2859a5eb98ac9c609f38461852ae614a648e33a42e268469d851d65dd8b34630ab98728e35ecbf05f9661aa3ac0e346cd50d7384a51992cd8560d5f)
(br 135
(k 8 13 0x192c58ab3b44cce10669da778768ab38c1d2af9592fe4ec3b46198b54c38c1333a4cb5cc32d970749964d832c4c9923b432ce51c65f8b993b0ed62cef5dc970c713332c5cc54cef30c26cb99ae2be718768a99ca384748b98e95658517f0ed62c2ec998c35cc334658c93bc18e769c6bb94a30a5fc6153b11755c62c5657357c0acaf285aae216b99651654ec45d5f64c1865d432d59394648f11ce3162e662d5d266748e35dcb30bb9a33365d5572be0ed2fc1925faf238d530ab97e35c5382ca53a5e5645fa1608522d8b0b32ec5d4cb5cccf)
(k 8 14 0x748cb5fc6b81c6678468d19c66a85b9ae3ac748c9574618c5832cd3b16438bf93a316649da5f85b8eb059aba728e90c513a76830262ab21deb2868cc357c1af4bd7933c3cc3c8af0a719612e32cbf3a44eaee0b35645fcaf8d73342dce909f2165dca98c32fceb1772be5c4b686b8c5594d181de97acabca7e64ae60eb2ee5f81668b82dd77574bf57c55cbbb2e3167787585fabe02b55f60cbdaba0bf62d172cd7f076abe718718be9ae2ba0e5332aeaee34e5dd332f2598618acaf23b4cf17f2be18a6b87696518a5ecbf3ac0e160d5d4fd7339c1335cca9916192192ac95729c196ba8565732fcc309f9772ae5f8a99ae8b8614bfa2e22ed18ed57cf1)))))))))
(br 118
(br 173
(br 115
(br 116
(k 8 16 0x13a5789106e46523c7185795a2be19b2a6479322e64c43d90e3764e4a993e4d96a1062b450cbf841ae6177524214812ba5695e1491465682c8810975249d1990ad20485043c4fa920aa2742c95e3d8a492e5a85fcb55749b324574b903e85095e718aa96d2e44785a8578972ee5c85caea1c6bf8dc8dc96e47b0a2ba1b91bcbbb0a524ad04b95a5b4c88bf99112ec282d45d8af6146d1490daaf84b8b51751b55526cd515f19213617526c8f2d4c307908b2d4116132c096a08f2d47926c1022d4d327e4885a89b25c27c2ae878ddafe27c9b15a34e5fd852ec05926c791021b4204ae90a5798a13f2d44e97e0c56144e84e95a15a6982b48f1a61a6356a98afb0a4d96a17d2f2a395f306578beb7a1222b41ec4d93acc8c09790c916e578ddb3215a33657c9b11e4eafe1a604db36ae9812bc2b42b4c5665390b91552da614629361921365c8c5106b985a8c938c35a4085aa92614ad5d4c7)
(br 161
(k 5 9 0xaf10e26d750568b7146648cd99e33626cd3064ade33d5344c2ee778bf93634559)
(br 136
(k 8 16 0xb51a62ec6884585a97e16a3d9865dc2e42fcb55644c444cc50a90d128d5515915528c306698a323c9fb761163943c85a90a28c5497e2d8b997f0c556417644c564b5244548285591e58515f2b2c083155960c2d42d4619421425549b5d45540f25098626cbf07597e18a34c30cbf6ed7d0cf1a22d49f9463885689b0b52842b4c309b1420b526d1315a698c89a21aa23caa8c328c316758a12aa5f93a0c2b4e19e15a618b55f5b90a12142e4618bb17e16a698d160c64c38c5f90a37247abe15f2d4688bb077b066187597e4d838ca31a20be94677b4e34e34e499832fc2aa6a8bf1a2dd8be8c8aaa284c35dc87)
(k 7 14 0x19227489863ab21c60872d45b94222621ca495a04e8d623caf1772b4d1113192628bb9722aa3145c8215131922743c8f621c5189726d7517f2fc11e38cad0ca8568bf96e30d9951cd38354aeafec1a262260de4d8ef1990ad5d48f28c5d4be8665312b46a97eab8aa8bb8d6afeac8ccaf211ec1827555332332bc8c55d539))))
(br 105
(br 91
(br 86
(k 8 14 0x2eac895e15e448a383192222c3b89f11219619e2bd910c195eb4848abeb38478892ce618f21390c323c50857ad650d2113c0991e257d211ca2a4911742a6a485acaf292b983a97707b2d45dc79186be88784bae615ebe857912908484af17d62c91022cc348448abe748618cf83d8c364c236afb2262dad1850c2ae6ba830a74986af96969c2a45cc9d654484afafa37e3544f99f044aea878dface1d235446cbab7e236d6abe0f6185292ba9d21755ccbeaae1523244e8d146d1f60c484b384f90ab5a2611204f8c619c8930c44d6b0be1a4bf)
(br 194
(k 7 13 0x23c65813acc82748930cd52fc57c284c32e62bea384784795522632c5f93a03a9224f942b582a6b58c32241c6c99f20c32247c95e28e0af20d6b1ecb53a416b1ec1422747b112a38b995f3e4b51910e32d427c4e97e28e1f6b985f986509aa12151ccb5d459c898b39421865f8548508cb1772fd5515523c5758b1830cb5dc61ace4382bcb509f284e944405e17d1f14738c2d4b390623c2bcb39961c61dc478cb21c11a6888f44d1b)
(k 8 16 0x2be5a8f114210ec8b025d4bc8aeb4a11a1c65a81e4bf3357d1770bbb322eec59830f9605a53221a96055f07711a35a3d89f0bf30c2d4749f2be85099109cb02644890fb0a4a266449094247d731770af07b44cb538c2743e44f8c32d4bf08913208724497345fd1942243346890e152334224c32fc2d423e5f95223e68a26242173484b519a13e25c4489913a5f810e4892e1f24c977344651751f244c21ca907c9862225497e13290942e6823c5795f11f15eb9912059c793226a97522416b665135cc5d5210b99127494216b5cc57d210cd1212255332c2e67c95d09d1422a457ca9ae6cc85492e09d3e45482d6cc9164498609d445312fc1762a5830a951caf9531bb2eabb8c90a11692e6ae9aa718488669522142429c91a68ada04f996bb96b1532eeba8449af0afa26508a995f32d731751315dc9d9531995acbf08d1473541ec67c935dc5dd3b2a67185f8cd34555)))
(br 103
(k 8 16 0x11310e484478329861572225aca116b11e5482a487264bf0e3242578ab889ae62d657c186abafa909692b41c68d85795a648bb8ef0a938c4449c97e089838ae6628892a419455c8d99338cb50cda3e15738cbaaee1aac082eabba2223e6ab0a508b597719b1525ac265774442d5392fdd116717344c32654b225684c8508ad46cc90b513216a38c5f9aa2ee5ac5d45d4c0a72af97d1af29233248aae568be83d89f2b543486050a3b2669c17e5087196a2b5210b395a38c23c4397e0ad485934e40bf43c2fd5f0c55cc17e5aaaa2bcd55ac1525f8b51421311992857332216b5dd55745110af056a7615ab5afa5554305acbbaaac283bd6b5cc15eb995f224718be95a8db561135ac23c224c318a2bc23c4c4872fd111132b423c5faae226a1ade0af82bd435f5212b45ac10a3356b4442a5390b519a2a55715a5f85f8ad12130a5cc5fb4615a2fd77284bb)
(br 97
(br 136
(k 6 10 0x508ad0a111e3b85bc8f05bdbb23d690c511ebe9772bc0f2334438da4d8be86883d9524385cc891672a4568f2122749de1694c45f4671691cf12ebe91e17725d570ba91e55c890af5acbf)
(br 141
(k 7 13 0x3a45691e11e1dc3a48915526c1772847707107123c74936af8af95a4f84784d8e215f614e90714c435457ce92243a4c706a94244c57ce925c57cad47c2b411f28447b0a3443a4891472b5930c765c6fc3795f18e1d223c274ad47d8318518e23d6b0d11f623e568775dcaf)
(k 8 15 0x21cd10449365a815e35847caf11e3bc7b484ad015e4496a3145691e5f8314ba8f10892fc2ea8f8ef5f4ad55c0c52fc5696d5cc5dd550aa8e22aa47c134b68712fcb518a0af8f25a4bf1772bc4849705a8772bc778f6508898b98af484ad0ef16a1bb1e46693e2265682748f2ae5f8c9225750bf07712227cc513617e448484792b53905d44486d27413e7c8892d4bf15e0912bcc50478f63bc6649093e1756647c9212ee5f94222656ad66a84789705f96a2e65695e08f2d4568be93e0b523cc518317d47caf64c11f1de2fcc55cc664665495f557049889942578194c515a2249f0af23c5fad60ea1552848918a0891e42fc5789f5ccbe95a18a3685799a0be95a15e5548923c30a8f93627c5acbf2d57517517311f13e44b265ac16d2859915e47813e8f89b64c14215e5ab264782da5a91eb5b0a18a16a9c8d1ad65f85f85091e5acad57ce9)))
(br 157
(k 8 13 0x5d8b517e478af15a9c82bcbf08f3351104c91e2fce904d881112578ad11ea18778cd8224e93e46a95e25c1aab59572fc2fc1bd212b450cd385faae4d83a4ab97e25c17e2b56b22250caf5dc930b512117744411247844906614e918a578748a1a420de4795a0991d21d29c86689d444af050d212bcad26c324484c519a26cef09095e4b8f622211e6884c84d9d22843ec4195e0cd8f64d8af23cb50af2a415e749921c626cbb0aa9aa2aabb84b8469a22d454a722d211e4496b0675dc4ba222fa555572fc87)
(br 163
(br 67
(k 7 12 0x8d8d508f08f26d5f08f30a1d22ea1753a4abb363d9368784c8af89926c0f64c49b1c446c9c8ee11e65c1ec9b20c9f08907b26c5d45d47b11b20c9f284658888889de33664ccb0cb4e41dc284659deb58508d1196358cba3635a27246cf91aa32e3d91e57813e4da365acab84796d4e4a9)
(k 8 15 0xad0ab8ab97526c5f4bab265ac4896a2a46691e0911526292e0992b42d4c509083267489e2d2cf9832d51f09923c2b50f26c4e4a931c4e43542aa6a9d24e87484e9aa5ad130d50e90a96449d112669790cd0d6a368986651b2b4326d68c9b321363bd752ba7496b324314b597330a14269c6056b1a7644d504d96a1e25ccc895a315394842e63596b32caf0478c29c2748c29f21d24887481e51b54c4e4f926c23c32467c909753063c8629d21d2279360e9242629223d8314771212ba3e49b33407b18a6a839e4d8891ece95d43bc4da7217332e5e4c29d21d29c91164c1dc77ad612e1ec5ac909126582251f19618a3b8c19368d95e09b46c31511111334a90cb01ec9d0f25797d16a7483247b16a17d60ccfa424d85d43368f88f314284629363d847c9b3244447489b2d646caf2620731ec5791b25d132b49f))
(br 169
(k 7 12 0x1362a4b591e0912d42d49b31c77826cb51de5086690f2ec3a4ad1770cb484644b99d2176176b98893343341aa668e90cd4c4bb26c614908489d2111142236478ee6685a5430cd4449c8314b98f6574e90748cd67cafa362223a53126cb51950508e91e243c7b26cad27c26c35426d1113119a4f84fa72478ba9960852624f9775acbf)
(br 175
(k 7 13 0x57a360c71365a8af16b2fc484ad3541215d59f16b4e45ad111852d67489708f2b59b0568d88ad2bd1b17ebb83ed732ea26c664ba821c66ad6b997e0a15cc57b26136568485a719215e5cc26cad64c5cc224ad5ace916b2ea6588988711310ecc8af19917e4ea2212e1f2b988917312e3e4bf15a9c8cc817ca123eb984488f942c282262fb0a6282d6cc942142c28ee0c6658614f923c0c55ccd4b0634a1cac1b0a3249b09b0c944cad46c9f)
(k 8 15 0x3142e6cf84497ecc8744ef6146153f1131131d25795a0c52445a8890b5152438368b556465c448cb0cb5cccd15a1120793545488899a2197ed1866ccbb324fc5d5a319b19b66443da35cc44c2f8578ca2e6508484b518a236314af1dc5748f04c992448cc8ae9991524386658b0c52ea74911334bf73c10e5f8b9a223367491b6142ec5cd851311125f9962c85f8b9b822d266c17e334c52dab9b322d2314f90d29955cccd887856ad2c5aba2d243cb98cb1e2c290a0c28c52bce90890be5689897e32cc7065cc53ec0ee7d8cdb2e508c09063021d2484c098a15e449de2fa2226699917319a5d8cca625f85d57d2425685d57d32d77))))))))
(br 120
(br 156
(k 7 13 0x3145686885e5472d616eaf99638c32c688d52fc2fcc3071af2679161831791836456d2f690890ab228c3546197e5782da518bf34415e186b689b2d4528529a20d516ed48c319b2eec881ec4f996355b92b435432c678f6322b6983315215d45e4e5)
(br 106
(k 8 18 0x2fe1835ad852da06591619e909222f618e19631d59186bf890ad63347b0c0ad6b6b5619630c32a16ac0aae5f9ca17e33465a7e0cd149294568a48c928cc71491a2678cb0a314929457cb730c37630d770e8b0ab686299215a314336c28529a2b682dc9b1864bb065f83d85b8b50c889f30a4d86b09b1dc3e8d118523ca504c8f60f6528af83c96e27c9b2b4c708f13e306af9861a2678bf485750d296960c51cc18f639e6183d82b4628f619e15a3d85f8cb19e1426198ad7a4213632c5f992ba86583d9cd484911855b466d4306391e32c30cbf5acaf)
(k 7 13 0xb72fc678c317704289922c57ad62ae56818e4fad630d7f32c09f2dcc70c193e16eb5856aee5f8cf0d796e23cc30a10a1136619770c32dc284cd825c6696e30d532eeb685baae2ae0a996b5b4ad0973152127c1af51c34ec8aa619e15a4fb36908cd1eccb5d420c1e4c717518e5182424c99e578cd9962ea27e35e458e51af0d6b5ea98fb0f6ba93b1775ad9f0e54c4b70e30b731c484cb2b543)))
(br 135
(br 106
(br 186
(k 8 12 0xb53421a9614a10bf2b2aa8b98bf30adc8aa85dd8515adc8a166432222599089344629922ce1a2d685cd6d3e40b2e685699215a5082c98a555990fb9cd1bf5dd996443324e8dc9831b90cf74cdeb363c8b98bbb725a8748b5b32aa8bbb22c2ba209f60cb59770ad18a2ec2b47b07d0648f6439de6382ed1738c22c5ac872fc28c23c7b1765bb7616b16a09d6f4a11925685b85b88f98e568bb0ad3245f8264508712b42bce317e5ab9a1c66fcd187d39ac8817e458c92bc1b4b794617e5d8579426283882d4e90a5315b92e6316315cd0e93325099161521)
(br 114
(k 4 7 0x19e2fe718b70d18aeb52554cc99155cbf)
(br 204
(k 8 13 0x19e17f3bc488344872426795e0893ec3b8af2dc5f85f98e3221f638d3913e322122578bfb0a9097615e33c14a638773142bc08f15e3da426388f99e5683ec890c711e6285194218e3b8ad2dc18e5288716b2bcbf17f2ae1742da5287d18a9c88b9c6181484c895a14a1dc9f2ec79031d6d2aa644790bf28c1e4a103d8f22ec9f15e66814217f2d644b0a2bec88ad3ecb71de07b28e27cef2bc2da2cec2ad630ac182dab5946bb9110b722ebf9572fc16d4e4bf15a444bf9572ec9d)
(k 8 14 0x3065ac9c97f074b0a5b4c897f0b7146448d11852b4c70cf9a55b4342b69a5352ae8b5b0a5f85546956d574242d29b122216ebfb0a2be4ec694d6a72139244c1b9a5b4888bfb0a2e62fc11e3a4c72d56b60417e0dac0a722762dd7f64428e639731473bc51ce364caf1951a51936e5851772fec889c8575391a24eada3165fcc29832d6b48372695855ac30aaeaee1a21e56d088b06306c596b2feb495ede89c85a81edaf0b53a4176628ad244734294ad715210629220da224e96b46a4b99cd34a7cb026546555516b16b48415ab5ace2d633c6ec4e97f34aac9131914849109f2762e6a38b58af5dc28ec996b2dc4ed7f3a5850d0ad617e9c8888f92d64e5815b5ab))))
(br 156
(k 8 14 0x1755ccbb16e628368a50ccabe3e45ad771771f24384d8b914a28e568f63c8498c183db365ac1ed7721caf0af8c895a438e1274040b22568578ad0b99f2ba96a13aaa9d24f8112568f93323c8a397315a5dcaf05a8ad3a49d2dcc70a31522bc242ba88fb1664448579051aee57cb5ace5684391f2e4628cc8b70ba9675b56b090aeeab97e67856847ccf28c1bcbb97631c578bb97e03ec8d28d991772bc5e5750a92fcb705685d92211a54b3211a4e8518f92bc5dd7521cd1)
(br 136
(k 6 12 0x26c7184d93e1365b8152c894a23454cbb8e0ad64f8b996e5f851ce32bccd09b15e2ec45ca30aa88d2fc5d8b595e438a99772dcd106697617e3898a3322da4f9571c61551775d4bf16b59c22cc5744cf)
(br 116
(br 99
(k 8 17 0x14714766c2dd5364c2dc16e62b262a627cad66457c21c6147b03db0abc8c951c3e4498ddaeebf95e09f15f13ea98b98b9b0a16a2b57d51d930bf95a1930af60c7b2240f62d44baee2bec99365b93a11212610e4484796e5789f05c8dc8fb2d441b0a4e8438b7062b2e4f8835cc3363d95316e16a2bc3c93e5683e49d09d24c5797eb585dc5ad8500f24d8479bf36244b0a30ad696a1995b4c919b35a5c84082aa42568f60b690e614b53e5471ad30a5ac2755f1851f223d831af5dcb70cc97d2e6614c88d6aaa30a30a5689b2d54705aa42af832e4da8e6487d8c291e0f2448a387926c5fb361362fd77062ae62b4448225992fd6b27c3e4d68c2b62554d499533216d714df99516ec88908fab326b4c954d75)
(k 6 12 0x2a65d857810eb595ebb9530af0651422256b27c5ac4382743e5755ac9f2fccd09f04493e5f96e0ad2ee3d86b4c98dda763d96b16e578224b5a8e2dc9f07789b5ccbb05756b27c27c5baa65f99209354ce3))
(k 6 12 0x1762fc5dccd87297e0f65dce333c1b75cc9d83327cae6c18970e512e5d5770c52b4bf03349f2fd1f0bf23c5dc2fc9f26cb7)))))
(br 125
(br 106
(br 78
(k 7 12 0x5d428c439de2ea4789708b9965a84b8c30c327cad0ad13e5d83a55f0872b43a4c8843aeaa3851a2e11e0f656986638508890871463062ea3d8912242847717523c5fc6454712e74b0a22628c2ea57c890fa7496b196b98ad2dc5fc749390e95d42ee619390c3196332d3abe0f944d6b5b4bf)
(k 8 15 0x6155f46c56865577272aa8b691b15ac88a115f16d4e4c89812d4a189f8618b515a1762d4bf0a52e65b8f22843bc5faaab585fcb5983664c08dc8b5302554e90b51762dd1305a872a3e5b85a93e17747c970294cb46c46cad31c07746d5f1a22b44793f2ec8705d93f1cab597ef385d4b68c28c2aeab996a1472ee18eb586647930d737345cc1b581183336b6866d6d1422d57515a306c2b7216b6643a4b699946c66ccb9850a56657511b17b664c2922aa8568236e6b02b98cb9732ee60d6d11b6145dc8d85ad856655505fada332aa8a488fb0a2da5f96a2b42d4a15d4871391473065dd1b0cc8c35dd7513911b604265990bbadaba90ec8ba211b03b94a2344888f2ec4596e1862b2614bb0bf9767493e1935649709f96a5acbf0bf03c94a21d1b31c0f25d84fa364fcb7946d2832c224b70ad31ca30c72d4186519752fc13e368bf2ecc9))
(br 141
(k 8 12 0x5b8af0cb12e0c947caf96e1965791a1a22bcf918307496a10e568f62943e4a30a345c3e4438a32dcc70af19631c3d88706897638c93071b622b43246590e09147ca32dd770e90b59775cc5acc930a5d8b70b98976b4146c2aee658568be8aa97d0ad1225ab0a22457c3e5835cce931c9f1850a1196b39130cb30a51812e5185196e8f95f11e272579a2057afa644a32ea57c394792b447c2ce5695e17567cc191e30aaf8ba8af12e6590e09f08f17263b0a2be0c722432443aeecb82d4528ca34a44b0a57859cbe95f31cad3a4c3)
(br 156
(k 7 10 0x394ad18a6185b98e186186c89a219615a5ccbf0ad31c1d2c9874afe10e658bf99323cc30e50c3344b757c2d4394b70ad32c6885182a59135aba986a382bc57cb530c112af95a15f2b59b05a8ad27c2b4c3030cad2d58331c2dc6198a38c2da2dc8d0c308d57d9134521)
(br 116
(k 8 13 0x17e1922fc1f2ba98e2ea6593e1851855d4c717d35265a8e0af3253b0dfb0a57c27c27cb9a3e07b30ac198ed68908b998e242c2aee0b531cf90d69776142d44f8614c75dcafa4218e7caea5b88f8bb16a112638448b918a29461430a8f9125a8bf05f4c7484ad5d42fc4485f860d1f225a52f214a2845f8528164b72d4895d41772fa90aea5695e6185785ba7627d4304198e13e5787c8c297327cb71750b70ad31d5f1a930a30a15a438c957caf30c9db260b53e42dd7705698e3143529095d3245f93e1752be5b85698e27c19431573063a4256890912578bf30d6b)
(k 8 15 0x16d30a2be5bc32431cad27d9b484615672ee0ad1ec242d78518975dc25c57d7721c2bc568970b523c5dc9f90e3d8bb97e8b85dc7b2dc13a484b6abe0f23324e9ad1caa38cc85685b485325211cab58e88c95dc9f5d4314274ad0912bc13a11f2748909d2b4870d107b2d48f13e1af57c3d97714a5788f9460bf1123451f25d7509d15e13eb5b26618b5831dad45caf818ab58914842ea5196717e8b94766c614c3051aea2fd775fc0be9969093e3442bc5d8c508165c5b8d11c62fe5f4ad15919b5d44f8af31d1705693e0ad5d4345212bd770d14ed43)))))
(br 100
(br 175
(k 8 15 0x4f8c348415a54c2bcc5089142b6a4210ebb85095527d750d6aea18e1864b831cad08732c629672aaba8bf66439a3157560c60d6b11308732c5f8659131a2b5ada6a84485b51f5cc224ad05a9362b427c579120af64c568449368f98617f5cc2dc57912658e30578875d45d4c32d65f9d23420a955413ed4ab2cc96930235a38cb9afa3322ea438a98c344c66b9a06d6b4688d69521c615333d130a92ee3546190e14226ccd66434426cc709718e71b0612e6b4e96451b)
(br 170
(k 7 13 0xc719e2bc16ad8838d752a49911728e5dca18b9ad617e30cbbaea5b8cc85faea11f28c4e8af175264790af2ea5a99617b66457413a33547276ccafe332b585192e0cd13acc9491a2ba85d55716d5acbf35419a33db11b130c6b468aea16e31c618ccaea17d2ead68cbaee344cf51c25c5789f0e333d171951bb5ec3bd972f25d5530caaeeb9877ad68d85cc9f1de11226cb995e2fce9)
(k 8 16 0x27ea196b0d796e0a16bc66d6d17e6a8c55d41aa33c68aea2fcbf96b2b450c4fcbf86ab5eba8bf2d6658568658cf0ad31d5311711f0b76bd470ef19e31cbaaa6d6826dc327c5d46598635a3322d5cd3551b0a39776bc1811edcd47c51c6198a0caa8e5f4bb98a7481ad30c0f262afa74a8ec981ad30c7d0ef16e31d470b754daf0bf314b68a3839a57a8ed796d32cbc8568a398a0d4a42c1ada0c52da3bdad54ce95d40f68f89f1de32c35447c6ab3217e275772dc23ecc92115a1812daa39832fa2fdb71835244845498a618618ef0e6986c1aea33d5716d0af1de33c5f98a4c4bcad61ad64433e32c9f1de1522ec519591b1334ba99ea98638b71c6c181de6288327d6b46d73)))
(br 95
(br 175
(k 8 14 0x33215a554b38c31aa1817145cc69cc333e6aadab588b85dd1713eb68c305aada2b42a65a8d3ada50a420a10a161430ac09212d4664ad322322aa93a6aaea18173433e5cccd17335468ada196be8baaaa2da5f4ad0b58614d569d6d0be9852da665a72eabb98321c17f12645d9b10e46832cccb364f8c88d398b18acc9b15dc19f12e645995b4d579d110790cb69416a2bcc548432c638d12745d49095a1965a4555990ad604604c319431423eccb52c185d421454b322d4870d6b16604c886296e18665a4219919690b4a12630caf0cb0cb30c2247c8d13549d5b53909f94a0d22da614d52d62d62e66693e5d47c90e2da14acc9752fa3e4c293a15e6181f2ccafa3725ad811c56446b4beafe1735ac61b0a0cdb7215e61b0a1865685a98a5f4b68b6b22baa420bf926578bfb564fc5fd990c2ad66185285298a0af4847c96a27539694e9)
(k 8 15 0x2ce0d0ada2dabbaa666c6196b5d466cbb9755fc2d6684e89ad372ba9913541e4274e51771771ca618c519e5a8394acb2a16b655b90e5061b2a5ab62362c285ddbb0b51cad8b223281e42ee3cb76d09912eab682bdbb1915d4a94444ec24c9d8c88af5b45d4cf06595e61aee322a996b3329c8cd8dd9b913a0c32759105f4c36ec196ca97967c6fcddaea72aee0be995574e52ea13e30c62cd5664d1861aceb58728c5b629daae13a1491e4a518a30a5a9d206691a306b68528c51532dc4ec870c50cc936a993e1166183546190e57b768897f18305095523ecc98327c196b686bcd518ac19865ac1a2b6af2ba843843aea2bcd29794e569))
(br 180
(k 5 8 0x88a7eaf81366a98631c694bc99e16757ca99968d861428ed6b36dd8f918521d75)
(br 175
(k 8 16 0x22232c5b539065b162dacf98546c30a322244c2ab259ccb15a3846381224d8ac996c28a49852b423622632d7561431cf95b4d50af03695e16e448ad136639d24e8e302848f88f3543545b9362b42bc23ec2a367498611330cc508d986668274e900836c4e9614ac8d4adac999f0439361d26c4b3b0ac8a366383626aa36718186d6ace5f46b464ccdace236cfb0a08759c21cc364466996f3819abf9aa065b0a578e33a4264749910c1b6213e3628f89d3a5850d49aab6a362b26b53969432cc0865864c8931c459d20ad11226c659d2065ad6c29aa4e80ad33dab067b5665b020ad33c6accb5b5390ad0a532c136748cb2757f06589b4e4568605393545ac5acc7061ad6659d230a314568cb5fcaf0a115a0569863624d98e08f0c3224c72bc629d230a6784d8b6874b0a1dc224ad136618294e9354cb5d521)
(k 7 15 0x898d514932c518ba99b56435452575334336618cb03546f1ca4d96e19b292ba91b0de6386389f20c1364195edd8b38e90e96ec3a5930bb8af30c658cf1d28d86949d92ebf867ad60e925d75336c28419af15e0d545c3368baee11ea998e0972bcc30c727c5dc669672b25d4cf65c0d52ae1772851b272e897933c1bc1bcc75fc2f26795e718bf8e919a0cd5dccf08899e2ae8f81d2d88cb18ed6afe2ea3a4af51c1d2c285e51b6555317f5ad73))))))))))
(br 170
(br 180
(br 141
(k 8 15 0xab34c2acc70ab2bc1a65388995e618b70d327c30a5aa5e0d15646b52f061433d7356414e679464bcb51a288b4a0558c359c9794732c67867c5dccf5cc32d9711f59c33cc30979966396a08933ca90bb96a16a3bd6734c8705c9962d430a5a99e0cf191344a34e57905a9962d654d790bc8ab2a4d115315330c4f8b5af2698368a916a43aea16a16a25e5298e2bc2ce71857ae6614c582d52f15edd8ddb2e4388981eca11d45c4ac9121772e6ac9131135ac6652f1e431444cac97216a718d31123446d694d5029c65a5eb98b997228c4bc9b1122a6664718979732a42a64b93616a448d15d40591e49b0578f65c87d0c713e448a1354c9)
(br 105
(k 8 13 0xcd0cd1aa18f1bb5bc5f9aa89ad61aa44d431732d623ea985b865aeea186ed532d63763456718f5ccf30a10cd16a26d8f1920e6b32614a117e3345a9126aaea2b228e0cb5dcb9ab230ab5b4a316b3854862cb72d4bf2ea16f19f61559063aa630a9d857aeeb38cfa260a915316b5bcb5224bf6ec564565730cb1c214e5a89d95e0b54ec5d58b21d671672e689865d5919b44d6b63d11065aee326342c584497363d670489a2ac859ca996b2a4688b55d539)
(k 8 17 0xcb95d31e2d450c5ab5a34432e2fcb54446ec688c7b5a6a819a649e619a11a5f8548893252f18b2e637e39acbb4615e638f30529360b997e4499a15e334a116d2452f044c7969466826cc763c1e4c95fcd5664336d79a10a951c68cbd8d0aa6688cb826d970a9362b9baa25e1aa2dd7138c65c1522d5111d33cc314d55cc5ec549c6d68775a10a5152e28a99e16b4385b1344362755970bb99b5c4e31ad5cc68996c78d69f1372284335d505cd8f0b76b52f1e6548d13245ac37266cd6ae659c6c553059db929d8b19b362b58d89ad0cdb722e6d69b12d478996c7b0a14a3142944486a9422fccd0dc8f2284c90c7aa662cb39730b99567996b0e317e5e4b72a5990cdae65ecb38152eeb6238ac8aa6152bb8798cb2fe54cb38c7aee5ecd19a11772a651cc78a3ae6c98a1b2ed686b4d7a8e59c63cd7aa65ad850b59e20bf1b4a70a53342fca905f94ab69a21ad51c47d5315328e6a96b1e62a5996ed75)))
(br 152
(br 136
(k 8 14 0x790bf0ab96b2fc5399e17e658913941e418e439a52fc8d84bcbf2bcb904d9022fc44c9131417e3c9420f25c4c69910bb9531672de97897afe1ca5c56b2fc509962ce7081e4b915625cc727432c3265f4912d68989d09159c5f89914269813e7496711b17359c59d8b33c54cbb84f9d26994e1a60e56345f4d30cd9a630d955cc3942e6d896b33c5acd3614314699368982dc1cab793631c26caf6ec59c6184d8c754c31ab389b4bc59c728d3316bbb0a28e0e52925397d4bc5b8634d5a5eb387291b33c1fc31c5257d18b29253a5e33c7908d9494bc619d2b99961856ac5dce50658e54bc62cbdaeeb383c89d1ab1caddaa6316578578c515730c29cbb99633d6b16709f17733d6b0b754cd32fcb5)
(br 116
(k 7 14 0xe7030c3d8b710e5a89732caf0793242bccd05785cd2f3ec0b76e4a4a5e51ca996a0b9a5e5bcbf9f64f9960e4ae6659924e813ecfad61853364f8c35bc326b796b51cd301e4b767cbf8c516b33473b321730a759cf302ec5786e4cb2d5850b531cd68c95cc5f46c4b532ab39994bc16a638c30b534c64ad60ef3243bcd313e13eb98b554d1b)
(k 8 13 0xbf0e533429cc51926645bc394335992dd570cd28c5bc19abbaae59c2ad7f30a25e2a6c6897b2a63cbfae618d5ccc28c29a630a2d4bf0b999accad66586685cc813145c9e62ce17321ccb08733c1732ae6590e5c8558b98b51564399a0815ccc50eaaee5acb99928d8b5851a361e646d6705a99655d8f0b519e3152f17e12f16b2845cd4932cab8678b89428d8b921c32c9d0c89e21e4c926432c2dd6b0b501a6629962365ab62c2821cd365c3cc34d1b5cc04e99652ad65face19633c5c4c7aae1a6324678c28b9869b0ad18d897e6e4cc85ab1a65ad689814a788e717e0b723652b1a2921963946e51b614b50cb1ad6ad7d6c4e29994bc71)))
(br 117
(br 136
(k 8 15 0xc71732fc5ccc305a96f52430cd105396ab88a132c30a6b4cf22614e684189b12925c4cb1c634438c5cd132a41c63a8b51bb0cf2d4792fc2fc54cb88b697e6585fae64eaea2b233c2fea4a5e0b596ab997f173376ba810e30cb532c790bb96d3226881ad2f16e30ccb274bf0cbae663c97a8615615254cbf38c2fc678a944dab07b04c96a0899125a85a9771e44c94e2a4cf0cb25e1c64396e1965d865986156688ab8890591751c4a709b11210e5b8a5089274468d78a72ae3896a19114e55c9d09d35e29cab91a6885d55717f30ca92fce5)
(k 8 15 0x5fcb58f316e12e27ccb0b516b2fc1724f8a912e9785f92f2dce50b996b2244bc79952315991710896642fc4f89732c798a3324344332648cf1990b53944e98532d13064a26519591732ae17f30c57cbb92e9797e38809f68d135ac2fc345ab1ca6bd2f0dda26a183951355c57c32cc882a5794bd57054a26b58f36649905f99912f0e32fca91e431654cb59732fc5e4b6b221a26655922c72a721c619332466cc2aa630ab596f44c30d970648c9b1a899a35fc54cc78c962c38c898b58ccae62eec596eab8c299931e5ecf30558e726ccb83d8f35cc718d150c38c5c8e518a2a4744bc9a26653914733657cbb8c3021c8fa8e538bf0a3a8230ac782fcb9b5e73cc7aa65b87d8bf18b17e4ba5e029c792d44c9ca678789bb0c9292395731a12fc2e58527d1332d75))
(br 103
(br 194
(k 8 16 0xcca5e17334d1b15f0b55cc0e532ca518a2a48d83c88b0a746c6596a0792d45e4b90a7236548ba2ce5ccbb932978979e6d88af82e85aa263325f8ef4bc5cc79ace2264c889996b58899930d31132fc778cb05ab1a31d675ac46cc99e61321e4b38718cb244116b98b9b6239e46d77326d78718b5b165bcb38b5a260a11e5735052f3542d459c362bbb160a9395730795aca71671671de112718cb6c42e637a261933955924459c2ce5ccc5b9e978af8bea5e16abb85dd3b2fc10ed5aced8b5e2be564152315131deb585a838d3b6acc599b0b55ad6713b0b52ee30d6b2fcd344432ebd85dd7b59cb78a3ae62f666c978f31af2e62e644d9f46d531c70c6996cb831adc986b38dc9995cd6b1730cc9b13a2685af54c5ed470d31132a4ccad6bc8d8866cc5b9e64cd50c514e3bd6b05a8f20f26c5af03896a1e444a82658f11730d35aca90d78d32a4f363d75)
(br 201
(k 8 15 0x5dc2d62ad112365388f11b3bc564ba9961532ea658a9a368f843c5591b29c28cef23e12228ccb344898cd8395115ac9c99902659915eb5a5e0caace7997b47c5ac8f9795d4116cda862d618e28cab3bc5d459ce5091564519962f61b12d4ccad631a394cb07296a1ca658b5b565eda323e89835abb99a57c66cbb95f56425c6b4b50a70d694e3d99297847d5f44c66cbb9968dae61112ac272af92f2a65dd8b0e50e52d4cb179332bd8668bba8e0b76bc2a4c93be31ac58c68c723d5f19f0c94bc66d5f1ad5dd7346ce3)
(br 187
(k 8 15 0x9c96e2ce658d51e617e888658bf2e6b586586592f2d6cb97323e38c35e39d11272354688e32e6a195e0cb3225f866a86316978d88224bf1965ccd55ac3162ae978b72d65f9431731122fccb0b505ab166585aad65385cd672ae5ad8f44459cac8c897e0712fc2fd735f42fc43b2a5e5393942dc14eb3ad63cc2a45a827d6b112264d52fc2b2b98b39c61525fa722e6ab8ac8e32e6a19a61965ac19650dd119abd87791f2861e2659a207b15614665b1e21ce30e3196648324cb0c92ce38cd19972d619265af662cbf5d42ea2ea53a8606d1aa225b106b5b129d2f2b2b985097d064b5a7545bae6658648b99566881b4d50b91229c89914221c4b8669a63366bd75028c6d1a2ba83e952264c938d1b)
(br 208
(k 7 15 0x5d4b796b1962a657d1f0f312f6458b088b164ecb58cb59c17d68d6b16b59c5e42d4d29aa28c4bcb712f2658b0c5abe5bc5f4b3ad665834d5f0d30f22a56b4442ba59ccc8e562c394cca76ab82f2c5afa31ab5a723be6ac5e56b346ba97e0b38bf5ada323662c6586391b11b5d54315347d9718f19b1971712f2d1a36ab8ae8abada5c58b1110cb5f45f51b15718b46d7111b5d55f0c7a224e42ac63d535d463d3b59ce3)
(k 8 15 0x9d97b2223bcc589799647c5c543029d2f2dca1838a361de25e46ca70b544d1111b0a71169793219b31646ca717b17b3151308d94e2acef0a90a946cd69712e4410ba96e55c798c5a5e50c2265d4a70a74bd1b2241925e4a499918d3952f0e55d42365a8af2ea3951332d731952ea62c5ccc590e2eac89673444e4d88a992f3466e5951b9322b682cec89324e57d2f62364bc9caf216aba8b38afaea32a62cc7ae610e2ea898648a94bc4ec65acec68bc98d5ec334ba95722216e6a829c284b72a52f68c431732be1aaba8b72224e41aa66a86378668b995f0ba96a66a36639c60bcaa6658ba93b44457c32d730b74ec635534e422c2ec5f4cd9cabd8cd8d5282c58ba99632259d3b55c5cccd8332cdae65b45cd790cb5d5a316d0cb18b22d7318b5d58d4bcbf)))))
(br 187
(br 68
(br 186
(k 8 16 0x344c29975c4f0b5a15e5fccb854b0ad08c29676e4342a996b2fc1a2b6b2208fb3667d6711b6bc6157f32e15332db319b32ed5816e5face1af32c55cbf32e8faf617e19759ccb197197614fb5ac27c34c7195e3aa6386399a2dd437440d354da11531e2f09cd088b1a775b136a362745910cd1e1191744d119b3225482a58b3bad8baa1572fc538a99930bf59c1865f99a658659112bc2fc579c60bf21c2fca71a327c558b595e699ca0cb3ead8854db118d62de11977445ec3345b8bf196c5b723626185790f18b2f65fb6aa487d82dd1f0cb27c57a822ced782d5b13a46bc74a1e1965ec32cc32d65f861857a3669b0a2f623ea183a4d78d363468593316a98658fb30ca3b5add853812e2ad8b29ccb0ea8cd32d972fe0d8b6a65ace1a6087156538a396e25ccb47c3364d97b16e2ac659c6c78978f30973541e4cb0d146c0975247911b3346b4b56c4c9)
(br 141
(k 7 13 0x1f618e7183165b99638c2826a9f6c28c90e30d51a238cb712f1f66388f83c98611f1e49796e15f2acc732c19647c790c94bca7066d1132c34ce31a2324af59c6c4b6847cd116732c7194617f23e519851cac685096706a96a7186a9f63252f64418e6a91114e1111e4d30d130a488c6a72ac831cb50d534c354c933412f18557c6c5712d45c4cd1466386693e08716731c6c57118615d21c4c9965a8698b5334af171324e9)
(br 114
(k 7 11 0x34410e5c82756b2fe4bc24c5ec9b55cbf15621e25ce33542d6b38b39322ce6a8b399132a9c993043855c8d354bf334cb0b38c32d4718b38cb34c1965284d96a09daae6a859c8732c2ae6a8cb30c9d1ad30a6347116b0c355ca92fd11)
(k 8 14 0xbf6c4b582fcd54bc354f30d54e44bcb59390bf12e334639aa6587186a97e09f31ccb4440b56c5852e27486891117e1022e468864cb396a889962646681144398e334e91925789c89c96b3542d4cb13b55c196d885b85fb760b52fd6b0579222d4cb4446842a45ab1a9c86590f14e47d9359c32cab80a962db144462d3959d910b99960916354311164c6356b272ac82fc5b9aa1aaa186584f8cb3556b3340cb2d42ced88d8922b5b0a3346c4c68da204244578991923355d0b50d2a223cae2749a61112726588882fd11644d119a3a44e46a865a2216713b5fcc58d60508b732d1129c5ac61ade5f85f8c5b225c4e973c4446a86a91159c59c6a8d14e416e65a5e1966685c4c73a42d688826d7f13b1368896b3545052f1671bb444bf8a0a5e5accb1852e27497ed5862d5716717eb59430cb14e3448fa7216b09f5cccb0e962c32ccb8618af29d6715950d1134c9d))))
(br 82
(br 141
(k 7 11 0x4bc30ce90c6aea30a23eddab23a57b0ab0ab31c71a7212e394748cd27c47c4386a8f25d429d59055aea3a5410711853544c8d10793a45cc2ce6a8779d2c28ac9a2489f61aa669960c21d213e5d8cd1e4489420b935463829ca395e0b718ec285b9ca97832a3e6586a88f92f32c748cd26c284264c70af96e658cd38cb5)
(br 114
(k 7 16 0x1c61f661aea0ab344718bf1671752fc7132c16a2ac2fa468712fccb1869c84d855c4ec654c8aae2c8351571c4a097e17e718f225e5ac578c316e32cab9a21851b1635670875d4ac8a09572fcb9065991344913543442accb26414e5a84d9862fe27638d5707929c26cb705f1c62dccb2fd11)
(br 186
(k 7 13 0x43c4d8ab10f322688c29f61a21564d9962f666c204cb1855acbf0cb0cbaceb59ab33613665c688659b533655a861976d4c2868b2230ac6af6e88c29430c347c30a2dcd518e7d8c28a4ace3a46697e17e2dc6155315671838cab06b15626cbf0bf20c2725589b43c354fb34415e38cab06d58b18631aa9a92614bf09d3ec2fc668fb34461430c4097e5a996dd8c28c29363165ed7117b3443bc2f66a9c65585a9851852ac718d132d8f)
(k 8 17 0x13b1de2222765acbf1acb98b594e50c718fb0d52221a29c9961913441325fa720b6957316358b593b24cb797e2dc322689de27237e4ecbf26cd519a09b2765f8b719a7487d8b515613929cb797e6593a12f3542fd110d14e431aa49d21de1d27d8748d12fa334cb0a49aa3a45b432d8d32a888e0a725f93af082fd7f06aaceb5815e274cb31a0f2b697e8886883c97e9c8244d527217e88ab21de18e2bce31a22825f8ac8a49851e4504b98bf2bccb4bc13aa497133438c5f8b68708e3196c29a52f21a55fcc9ae23c85c4bf19a32c9d3a5ab))))
(br 141
(k 7 14 0x18b3460c9644644d1191192bf8ef28c30c699850c310e658c982accb21d7306995e718d10e310e6485fcd119238c77946b3864d672e63a25e46498d5fc5fd7556466c504634d897f24461b0a06c4bf9965dae67d8b99de196538659363626acc9975272688658af65d2f0cb1de26c0b56c5ad2ba54d730b509f5cc2d5b132eb886a9b11b13146acd28b39536c4b52ea5fd8515f38ce9)
(k 8 15 0x25e12f72d7312f62c32e5fc7d97e32ccd8af1670a74bd8b0fb05f99688ae61962bc38d8b64dcf16713b44474874aae1d259d9334c59c3264d8bf3a45fcf30acb26196b386597e0bf2746b53b2cebfa2219631a19638cc6b621c6d0ace1c61a65f9976b4ac8e94e40b7354fb1a23bc26c5d93b2fc3bc5f8d162c2d4c599697b5605face65959071ace2fd7f0b709b2fc362b999617ebf832d6764d110cb17b645571730d5a7655cbf0c299663d8b326979ca0a334467d8531e2cecb86197e1ab47c1968fb1e196b3aa615719671b161963164d8e332575))))
(br 82
(br 194
(br 116
(k 7 16 0xcb17e0af0af0ea16446c7132c5f8625a81c42c9aa0b265b3201dc449472dcfb09f30c718ef15e6a84bcb509d04ea5e665732dc2e69792e0b73ec9f1de0b99412dc592bccb1c215e43cc50d50ccae69795f1994eca98c32fc7905b9a331a9799b06593a2844b8af1766a846c5e4af3ecc518615e1121476accb2dc5d82dccb38c2bcc32d491)
(br 136
(k 7 15 0x775af1842d4508c71723bc32c639360652ea6597e18e7186597529c0d1996ee86a196389ca3cb92059112264709ca5d43846a8c30b53da658f69a52fc32c5fbfa3cb621c654822c8d8559ca2bccb1763146185a8ab31c91)
(k 8 15 0x46cb517e0d0aa68dace6583c9e61732be6586591b6accc8618b999668c30d8d3952f068a3631a65839254c7932c32cc325eee82fc68a5e12e13a5584e97e0a992f734f6b920f2d896a658e21a20792d4cb1e279aea1c63cc21cba85aaa60d22be47d531e4cb0a48c72d40f265b329786652f2a65f932077ace2fc0e4a8eaf96f32c5fa26b58ac8790a3b5e226c795e31a1c45f9ca39209144dcd31a4e8c6b32bf84d8cb0e5079664578720659f62e6718c31dee78b5b32332c68c72443826846389b33228479322a0a5e372744362a9b763426c4c8b1e392062b92ee8f216ad884d9e23d8e882fc878e24eb321e2634f6a82ba844c7d9671eccc83425655f32c15f32c77112314fb2442d4ac92f2ea4b85d4b3a3e44c59ccb11f1a2488b59673bcab0b996b1e4baa8210e13647c2dce32d4a146cd5)))
(k 8 16 0x2ce728f313b3ec2d47d8a995665847cc30b532c8799a1962ac7d98e0b735444466813eafa260f28f8ef354c30778fb1e4cc8cd15f46cc715f1131d2b89490e9146a9851d1366466c54cab106dd9964d82d6779aa04d9aa3a4ef51c5accb25e1962ad5317b16b59c54d1f12f3ec3345196b32c3ece930d9715f2d6063abe3cc6c5475c4c786c59519563c6557131a728c6a9235651c32d6b1363ccc7b326a84f8558cb57c156578c751c1d25786a8cb27c8f98619647cf366c31c226af94731e658af96b272618b89d2a085a89b14e0d530c629f63bc7984d91b31d2f5cc2eaa085d539322122659aa0c74e457861922122438f1332ac8c8887a22156196a08c7adaba84d939664a3029cc316d3ed3918e38416e7db229785599a6885055f15f15f2dc5ccdc98d2bcd514766c32c2fe558558af51cd50729aa5bb1e18d1a257846cd12dc46ccd0b523663a5e2ce21edd97954ce3))
(k 8 16 0x1cab983953b59ca98a9863d6721dab1730c599634c618e957c1de9d9171971dea995f59d1b0a398f5cc2e288aa60e94443a469a26af8a98a3ae65ecd50af98f4456711f11f59cf3057ccb18a898a986a90eb388997369457c27d5328e7497946d930cb276384e88cc86aa36ac84d97e236898332ac9aa2fc8993a28e13aaf9d2089a366655f08da26a38cca76d289d87493b6ad8f5fc32c63413a196a9bce2765648709d655ab31e1d96acccb361f6c9ace31e39e63ccb62c62c316d8ace63d7d05d8cfb6238272428ed9b62438af13a695ab0a71410716c5ab176282c69ca36217e6ab321961b332cb718a34429cc746d730e791b19f6ad735e52f050497acecd847d9b17f23ebd8cc9b119b6bd7351c67c47c74c65b3e59cdfb3633e33ed6af6a9825ecdae635e64cc5aa65ed792be2fe59c38c2ac684c8972b3865a3ea98cd8cb5cc6c58b63d75)))))))
(br 161
(br 115
(k 7 14 0x638cf0c917531438ccf6d46d53f0888baaf65fdb55a45a4ef564b796d08f05c99e718759a2063afa75936ab8ad05fceb564b796d2d2b9826d310c5b5e64cbb8bba7e34d690cf2d2cb8b69750ad2ea3adaf1de2f61ab26ceb63c314cb8d11362b4c9ade19e5d5772d22e2136728d34c591069a6227e5d89faee5a42de5d49b3e467835e4d8c5484eb5cd53)
(br 125
(k 7 16 0x27e648b597732c6981a632c2ad1b65c688cd844b2256855ae6bb85dd172764bd6927e5781a2df893176bb92f3bc45c5a52f2d619f5f4f91751a646d7712f5ccb70778af5dcc759c354355710ef2d215e658bf9771772bcb996e1de2ee579a60af5dc8b98e448df99b1694bc344344c7196215771aa3a4a51771771a2d299b4fc19727d7f2e614eb59773ad59)
(br 120
(k 8 16 0x2b26792f27619e59c98b1e1a615617b2bd3b59d770e6aee1a66a819abd8eb5dd7555c5d438c38ceb2dc20c559962da6bc35e759775d4c707184490610668b5e2da2ea689971ab2ea71956678659ca1c619e4493134d530558a526c5dcab9671395b4e30c5132988525312b57d17b0bb94eab96b69433c14e63ceb27e19a67aa61a64fd7725e2eeb5ae618e2ac2bc32e38ca515e638cb16734d770538548af34455068868aead490214e0c691632c578d359c81156cb8728b38aa718acae66786684c857946678cb0af34d311532ce32c2ad594fd9b0e319b32c2dc3457917f325750c931c2f2ba99e23e33c569a612f29c62cb71969f8cb8cb991564b98ad2bd69)
(br 105
(k 8 17 0x6351737e5ac7789f2de2de2b4b586b42ac44dbd262cd95ab38cd8cd89d95ab39c66782bd670719672841974446529c6282bc2447959cad33d77062ab22b21753255333466d670e919a292b686c55333c33c2bc604e96d42bcc556419e57acebb85c46357930219abaaa630215666d672dabba7e2e214e32e2de2aca72f2668c70c599a5b8cf54c2bc67ace9884c43353f27c4fcef15e33d6b5cc5f45cccf2762e62e62e6bb9564ed670c719ea9833d7d5acf90538a91422bc2a5790558bb0b532d770e34ec2bd9b1aa438194b690e648d118a0c92bcad59c26cdd8850a7444bc85cd1159c2f2a9aea2da6a99a1972e65d46a8da32e1c62225d5976d4629735c468ab244d69)
(k 7 13 0xcd2b22b4b3a7e1ad0f635eb8b6a73436a73571152344a75d435428cd883d95a0f66a8da9cd5d57719e1673bc67a7608932c65c5dca333c59cc754d1b075468aa6baada054d756bd1b057b9e19e19ea995946d77063daf54cbb9d609f54c67a622ea59cb596d4fc28c4293f1672b46a8af1af19eba96d5a57308d97733c5d5691733ad7d)))))
(br 143
(br 171
(k 8 15 0x394c30b8a826583a54117f2da332b9b36028cd125c9b1732be25d1b2dc14e5b59b0c325c3d8b685bae63351b34c2ba2ba25cb730636a2ea4baa6336dd80d52259966c5b8e55cc5f4b6af64d97e17525c3a5410bf5f425c438b697eaf87b0bf171504a532d7705e5410f366c1a67985d5af62ce5ae6458c88afb322be1ed755ec19aa08334a32b2116d7ae62e6afa362ce5d459c5e575504be95f32ccf19b15a0cb66c569a615d3242a68d98e192678c319b2fc0a717e74aa61d226c5fb3614e5b854c4fb165c4ad0f319e2dc3a57746cd35cc306ae8ad32234215abc9ca13a2fc56b3232e5cc5f874b9ab8a829885f862d5f32c5e46593231660cb994613a192cc9e633657c798a0b0662c2d5735d4eb)
(br 156
(k 8 14 0x2fa1a2b98cf17f5dd591835e4b68b686896d3ac31e3a431c6a8d3485935cc1cab98d31561365b8699a23ac5b4cb5dc56424256ada67832c75ada2e62e65b8c8996bb97eaf8ac9730d360c31e548c79a26b57508757c5fad218330c604b6abe196c7824c46cb734c2dccb0d330c32cbf0d51bb30c2e6569bb34c316cb9962822e6bc9a21aa1aa528cb2fcab5dc0fa4486294ad0830cb90d31865686998a1795dcaf8cbb1e65830ccb2fc6b4bc8c190e2f2c79a2b48c997719b17e16d57cbe8cc8e566c8715f4845b42a4ad1a25ccb4b1e15a65c5d4ab0bf5b57762c1a2789690ccaee57c2b59b504b985d4a52fd7b33d67)
(br 141
(br 175
(k 8 15 0xb504399631cad1851522b4d31a23243244f8ab0cd2ce1564399615e30627d8530c564c19671856c4ba96ebb81267486cd730ad64ccd90ec285585ab0a2ee336c28d999b64c87066d75614bf93e658bb863cd2b262741aa4e95ec28c797519b27c59d770c964d7334c5dcb6864cb50f2075112284e969416a388e944c5d49d09b0cb64c87614c325c2b459cb98cd2dc6884e87d8ab31c628d161415ab68c982bd412a62a65a8ab19366d132b207913a578873a5850a996e362558d159ccb0ad2fe02d4b744cd515a5d425c579d2c287489d59cc32940a964c2b42b59363c64c55ae6898285731a2c89590d6973332b69915d45cc11e69a26c58a08548be8cb056b266196a1522bc17cc795a186479a62e66ccba9568985d45d4a134d59614cf)
(br 169
(k 7 13 0x136214314ad0ab17118e5b9691cd0ab44c5189933c28cc55cc1bb5d4790569d22844c87498a136ba96709893e33c5389f89f5d4cd0cd2dd7334c2ac16d65ccf2d216e30d852f2898b686a8e2ada51b2219e376519910c30b533c5188992e34c50b0aba82d49b1961714c4c71711755b4bc9867485d415a508ba96a8999e0b72acd10cf3246987485b9695d4c75cc5cc13f735735d4714778a11d23556d33541)
(k 8 15 0xd51922e6354cd1733a4306c2ab2066d312d2578b73cc3bc0c55ccaf3cc32cb75dc224c306185b9aa31d850628b90ab354644d125c5385d4224649d2618d12bc3266146898629c2ac8732c2d2439910628f6b98688c928cb75dcfb16916930abe830a6ed315f42bc5b8c35a40f6578b71aab9b0616ec7825cc303d9795cc619753260ee30dbb2bc30c930cb0c55ccab17330a0ee568d12dd7734d6717b1412fac18d2afe1775fc2f6306ba8618b75dcbf9f6c2ab2306b685ece29930c560c3157f214192bf95a3065fcc786585eca33457917934d755a547)))
(br 186
(br 106
(k 7 14 0x17727ecdb065ec3c4e6ae61b9322322bdaee0cb3c58f0c797b614b6a8231eb9ace27e30a48430ac8b1e0ab17e5289092e19667b36788c583db365cc62d9143c0cb342d8866df92746858f332c2852ace1b1614c7b166446856d505530a51a933cb98cd85fd9b2ac294cb6145b426c504c89f62ac32c970a55ed850c3185734c896d5dc9d16d19b61425cbd99e35e614ab63d5f)
(k 8 20 0xbf18b34c30c5f831c62aa634c54cc30c32a6b38bdabe4bb0a19a5285f8fb4fc0be96e32255acebd85057b2ee2f6c7ad2186282bd86197b6155f067ace5bc51c5e42fcf133d7b0a51d610e0a127c25cc3484c7b0a16d2d4c298f33d5f18f18557d6966c28219b33d8f59d8b06158f62c31ec29796ec2fc78878b0a33d9b03449730a33cf1644142b698557c344cc85288504d96e294618d7b2614a5096a1711e4775992758517933664cdd9992b4614508a515ae68c299b326da8c784b8ad2dc614ab19ec59910a50ab186c28558c3322448cd97933d6705a9a161456856902b6a82a99960b3b762ceb9ad26ac2d2a9b1616a30a2cebcad2cd8a9969644be85cccdab22ee12e65ace09b2dc25ccb19e13666aa6788376c1af22f630acdace1690c361425cd119eb3ae604b93a6586596a1522d4569a613a688bc99e1a62d4558cf33553504f3))
(k 8 15 0x1ab2dc67866a8219ab4aa616954c971412d2698c8ae61ab54cbb8538578cf22d9b0d10ad34d69034d9b5c4bbae6316344568c597130a6597b5056707db0663c5059b07d96e5cd7704b84baee7d98612e2e62944b96e31c294cb06649112eb98cb173294c30619960a093e658659864bb0aaf8af82bd5f30cbbade025cc326d8509732d4719b4fc16e4b8d598e2e2136b6820ca5316c299643c0a71312d49b15aa09a61a632c1966649718e30d8557d533a42be618cd09896e15f15ebb98664825d8531c3c45dcfb0c2b221f666d7759c07db065b9360d61f61f64e94a25cc319b0af5dcab57c3ed3f35419b565470eb074b36c2abe2cebb96932c26c56832d672d2788c5afa05184299ab495d325733cd7f)))))
(br 137
(br 179
(br 103
(k 8 11 0x2be5a85a837acd95e42a821692a657cc9044868ae642a82ba8c28d319b18f62d0f0cb5a461468a8218563c65ae611234c568508569852d50f1752da615410c296ab9ad66a85d464abe16a3543da1e2ea634504ba9420ad634c58bb43c5ac659921683257b064af6b58c68ad2ec658861921915d46f56b43c19257864aea15e15eba96ab98324af2eab48ba8b6ad62e6bc85cd911755b436abaaf2cd865865ad6c2a8242a5e1735ac2ac2dc32d2f2d55f0d35a511)
(br 180
(k 7 10 0x1c644468c16e30da35d4d5030d7557c192cc8af0978af32465cb99855e575214cb0b734c0cb3ec4bc579a33246990a8d834d5f15f32c16e8d9aa0b6b1e69a220893545cc6b5750daae6cc8cc88565c5e4c799b2eac299619b32c64d8b0c946ce34bdb9)
(k 8 13 0x2eaaf97f32c34d110d30b557d1b0a70b53142bec887dae61f6cd85aafa14e7885a99b15aa09960cb73c5d5410a096e30cf13452f12f0ad3546285388d95e2ac5b9c60af5ac5b471abe6583ed412d62d6b986aa1e66c28268b061a24855f30c1e21f65b897b22688c508f0c32bc07938c8d96a5b821c5a96e30cfb3544bc4bc214ab2bc63430c6c5416e457c8d8b995e4296a08531a9785b93357cfb32d852942ec668af8bb021d0f2be508c28895042dd7330cd50c30d52bcd111b0ab504689c62be0bb57d750afb060b557cb70ab63d1b2ae0b723c5584794e2363a45b81d2c196e4495eb59a67c84bccb046c2bd6b34cb516b1ab4bccb5f40ad4bccb16e3345f4cd9a62363c4c36445ac38cb591b2febe992043a5e25e2bcb5992658b712f30c69ae60af10e15e5599618f32c5cd6b2dc25e6599215e618d350531)))
(br 185
(br 198
(k 8 15 0x2221f619e34c31e579969884c46646593e33d9f62c758d298f6156b574978c58bf8bf4c43e43c42b5411863ac7c97e09f1792dcf943d6b0eb39c1ca989991f297aae25e2dc888d50cf32c28267a362360e73ac15a8d88da5e67b5e07d2da6a91b2ea7c9421850b53e51b0d50d53e446ccf192978b68eb55c33c75867b0ab58e7855b5e46d9362c25e6a82fc5b97f3626a9f21aa6156b06a9f232d750d30f92ed1b06a8cb295931753acfb0b515e13e5d83349f0a11125a9a609f34c284af30c34c6592e0b535443c5b8f92ec32ce319a0af2d4c3294e957c0c59921c6d796eab8274b70b75d4cb05d52f0c916a8db5e5accf17518f25ebc96b23616e39c619d2c28bc867a5e19e30a5f9aa18639ce92367c84bcb59ca0569ca1cab59e265866b3225e648b593a1713251b4c553)
(br 209
(k 8 15 0xc283249f21e18a69ad2a385a57f17f3a48891b60c0f116932c64afe3ac6986599763c9f0a70d52dc61a1e1d65a4bf5ac2f24c446cc5062b826aad60b598a66cd3444ba99e0618b73ec5f8c52f2c29492da97851c60cb70f111b3245d93e2d65bcd34c44bdaf02dd0f5ac718bb16b30c314bf3e410f5e4d796e75aae12f6bc325750d7830cd51961aa32c9f3ec67b0a17b33632daf2fca512f30a3a4970bf09f1763065f9aa2d667834c9f1867483a4bb2d62ea30c5d8b59a67d96e7c8ba8e599b2fe4f9572227583ecb72d628e618cf64d5f)
(br 220
(k 8 16 0x2bc8532c18f0c561430c97992d7996196196c7af2ba86652f5ac34cbaa2231e1cd6656906ab8212e749796145d4889d61ca67ab230aa48909a50cb62c16e504cb0ad34ce90718bf614615410c997532cc30b594132646c64d9b614b68c29215d4d529439a0bf3ec5d96b18ac2838c5da5eb69aa31eba82bcd518a5acd381c65bb5ec985b9a72f65ad753a43543322bd8334c34cb70d338d1b3e418b27cba9962d65b9d60c96bc32d110a91f25b835e509769787c8c5b0a17563c64b5e8d8326658bf66462d855accf57c316a08e719964c3adaf05b8b69d2698749862fc2beb69aa1795245249f1cd664bd98a7c8b58a4af26545ad6d4c557)
(br 231
(br 117
(k 6 8 0x292c183c8bf0a128e648c56647185f8ba8baaa64f85f8a996eaf82dcbf19910a6149f5ac13e6494133ccb0e71532fd11)
(k 8 17 0x65aa618634a628a395332c5e58b4bc8d87dafe18a18a6598b57c12f5f4ba99157c32c6283ed9930d5901b32dc53a5e2fcbf9f6ac81f65b88b13e2bc559aa28e28ea096f32c3a4e30cb1aa0af2d44b9d261abe18a2826586297ea9b0a528af8325af5d462d2f065abec9834a0de64b5eafa361a56156b18525e30ab58a0996bc99e31e61431eb6b4a0e9574a4b2a3627057d1572d6bc8a99851535e4a498f5d43a433d8508daba628b5869aaebc9752140fb5ac74aba1d24bc3a56b18346d5f0bcad6ab93e2be18557d1b0e319e9785f87dabeba82dcc307709f29c57ca395e2be5b9a62fc67ad62d6abbfe15f46c19e31474abe978af91b5fc5b5577a416a698b595e2363067d89b2dc5ac54ce92ae618a996b33c0d562c8b2d61aa4d97ed39f20bf5acc792f28e5bc5ad6d02fd992bac18d4827cd36656b55c5ac8d99e16a3c46185b99a09f3c45f9961495e45258132446ccf54d31))
(br 77
(k 8 14 0x183664988b48a9b1e57c27d571534c4cb0d38cb57c34d573a42deac82dce59d2af861aaec986984c4c318a262c795f39c54caf97e8889884285f99a2bc214c9152cc87c99330a4e87d9930daad238ec9af233638e7db0a14e16a5d8af9f616e39d7b064ad265b5ebaa5e0af96ec192f0bb54d1b065abe1930cb326af94a0c79a72dd5f3e435e6a8509531aac7ad2ba8b78d331e2a65f8c2abe888c1953069b064fa3633663c4c48db025b4cc873aea2fa5d55f32618a54c3c45d55f66d850e91852955907d9af4cc65c5e5af33e69c6bd8f5d4354af236b4a5e0a98e7654b889799f60d3155dfb)
(k 8 15 0x6b5691110cb94766c3a5b516932d6b0c5262ab9a62625ac6c4b5b0a44432cb5b26d58988b58ab8cf2be4f9530eead6a09962d61f6c29aa0c95ace90d386794132d6b2aec98628c78b599e57cd31852625a4bf44432c5d8688d51922be5b9f61a2324e70e70af324b599e30a5a49897e97b322f2282da8d88d8a8219678b0a18a141344325496bc64d79141614cf06295f6d4505853e418ac29bb3b225e25ed798b6d4332e29853aa33254ccb5e5695d45d45b867d7527c34d8f064aa66784f92f0d333c5b98a12f564af062b0a31e34ac299e1c6c998357d1b))))))
(br 182
(br 116
(k 7 17 0x2d45b8cb1c6af8244c515f28265816e6a8c30c9b223eca089732d5f294314d3614192a08b51a63ecbea622be079274509a61a60af91ea38b594e39c578ee22427c739360fb5ac34d5f2dc57ce32d416a4d8ba95734cbb1470895ac3524fabe668b597d28204d94a4f81e49b12206b176d49425aabe15e15e5a941224c30b505aabe2049b314f9)
(br 136
(k 7 10 0x1835a417518b22d535a4ab96b2fc62c4b869d691993ac19a7596923c694334eb284bf1a72ea152b5866c8f0a908913e6a9426999e0916942b45f99e294c557c3ac315310558a957cb797b33cbe8548d51bb2842a4c52f637233d8b5a4e7)
(br 106
(k 8 18 0x335993161af0b5225850a997b31644b323457517564c54c62d5f16a2bd1b0baabe1f6a3afe33208793a3155315362c7db0a2d29791b2fe07db0a6656951cab8a0ad62fe16a18b73d2f1c1392b58c7aea5fd8557c16f32c32caf1c61c68d99957cabb265280e366d5f32e508cc9494bc2846298b5ac2bcd102d51b57cb5b26047b0a2b468b1e5257533c11e2ea67aa60ba9a6a39535a4724b496b2fc63ca396f3265fcab96b0aead6c5a1e17f09f65d6b0b718a2d5473ec2fc5798109f664979a718b55c1a2c58508d11c6cd85bb061c6c985aafe8d85a8d10c32fd6b0cd0fb0b72849d0c0850b1ed78fb2d57557cf9)
(br 226
(k 8 15 0x689cede87caea15a6989884d83b96e0f210a4e97e07d142408972a4eb0214812625f8af3345683ac57d49324e30cd30c3163255317557cb599e2d210a5484293a2b4214549410a918b215695d4d14bc16eaf89887597e57d6b15f5fc57d5715f2ae4b8a095f294c98b599e15eb48af866cf11ad1a2af8408d1504eb090abe344cf0d687d9a2af83449b54d695d4cb0a999e3ec15ec19535a429467abe262196b48d116b34c57c2d8af95318f2beb496a25c558b595f34ccf2b51b)
(k 8 16 0x33221e376b4aa619e332c2abe08533c989b95ac19e4bd5f64c5acb4afe19e5a469831ec6b0a31ec996918f2955f46c0cf17ed785f9f631447833cd0b36336c798507d90e1c650b2665831eb498532cad1930c9a66658c9b9635ec196eaf87599b0cf06f4dcb36c7ad22bec2996a383258b31e0eb39cc5b2219239c25c5697e33d9b0cd8e763c6bcc9316b4864abe35e61426c26d8f5a4136b489f12e7882edaf3a6af996a9866c57d4132d6b03458f54cb58d31850284cf74c32c2845a99e34daf63d5f46d7506656b1a157c316a98a9abed786bcd0aa6c8aea5f557)))))
(br 152
(k 7 15 0x34d850c2865ad6de856b329785a8cb9a68897f5a439c32e6149f19a30c678bf19618b32c5782debeb2e698cf0b79f65fb36376196c7865b0a19e19e56b2ea08c59970d368d695ad5d0e92f230a0c5192c88cb5bcf10bf19915a15a3146490a978ccad632e8dad22362b45ac6158f0cf62cbc996a0aa617e34c31e2fd7131618b34d6b06590a34cccaf2a083ad9139d57)
(br 188
(k 8 13 0x64c30d6f0fb1d633d6b1d2ac8cd8c28fb46d5d0de9990eb1a2ba8cb2fe30a332658659753456b18335e30acf869b1e5fd1b51d69073d4166c66ca0867b5e0b51e478b0aba835eba90ab48344cb9d61d6c68cd97535e614f10d78bf3ac30d851af33c38c214d16450f0c90ba2ea31666ce31996eccb8ccb0a42ad2978214ba99e09732c67ad28d87c9d2a98504d318b1a27385b97e32e38c628bf5f42e42fc4f9b512e6484d8bf1a25d847885334504878e73523065f8e32dc2dc22c2dcbf39cc5097282153504bf32ceb0e31a23c45a8a08cb18a5f97d29557)
(k 7 12 0xcf62d535d42de12f6bcc28658eb3c57554d9b18b55c1f24bd8b07cb165bc97862d573a5830739af55d7b5f4316b79832f6274be85ecb70af04bb0a699d232c64b263320ad395810c0b36302c198b21c1a9634c0b3264833cc95f43522fd8d306326be98115a1aa2fc688c36149d4bc2ec5f4c6b162f62ba362c097d62c5ed9918b60cd19d60cb3ad9355d5f))))))
(br 152
(br 141
(k 8 13 0xe6b9259ca983a5cd605710c52e2306c09536b459c27ce906794613e7495a3355d060d6b05dca719e4faae06299a53aa6b985b8b98c319638caf11e3bd6734c60c6645697355c5e4569735ec0c33a466ababb82b55719a18674ae21d2b68334d315618e33d730cf06694e69b16b5814a748c9069b2e5e4cd3bc1925384f99a33d7354d411830b50cb59c2ba3c95a1c61c631456ace4299210a32430cad0c331430643843aee54cb534d6905fc9f17d60c30d773a4fb)
(k 8 15 0xcd62c09b62d692f65dc38ab4ada17eb5a5e2ee19a0e531422ccd3c4658336719162ec6599297ace05face97afe1967980569cec597e34d9155c62c18e3cb7627e5a8c5046b325b4d68ccaba15e34a15eccaba50862c9f9912ce5fdb51535b419cc5204cd0ad13a10e32cb517d196b5855d83173186b585aaa65f833c5aca997e0b594e4f8cf15718b5acbf5b417e409712fa62ae66683165ab0a16e30cad16b2fc30cc50669c21c216e2bccd6ec32c9d1771772fc6596abeace0bf19e5bc19727cbf2dea9ae6c886685acbf0b985097e38ccd54c2b4578c3156b3b763062ce5dd8b0bf5ac875a4d3032275ae660c3959b2fc64418ab99772ae5f85fad2dd8b9b2e1572fd7f0678b51ca5f8d362c0ad60c5a98e5cc6987298a4d82b5730b9644e339d11))
(br 179
(br 95
(br 159
(k 6 9 0xb98c6b5666c1994bd8d336b58604c2b723625ab162d612f5acb560d5f08718508916adda762ac66caf97732d69)
(br 124
(k 7 14 0x5cc274d5224af89c92f2e612f3ec19a2ae438f22ee699768782757f0d52ea978e916e31ab5abe5a84bc30c6296d3a4b516d1869c97b5f457c518639750678b69868795f5ac25e60cb5b0ab99aa0c5355570b9ad65b86642ec9d15e978c327655c2dc314c35ace90c32da1b55d430c62c6eca35dd6d16d60d0f043a5e5ac5babe36ab98b9afa9cb7219e3a4272b6975061ad6c29aa2da25c295b514697a820668a96652f043b769c8dc9bb5d569)
(br 103
(k 8 17 0xd31ca10e5b42ee2ba42a1e0e508722d0f2825a95f2e65ed6b0c296a5ecaba426a86a96e18528255cbb8f20855ac8b1ca658d18850991af2148b2ee5043c43368797d18645862c8b504b4b7a0ad152438548d18f25286a99a10e42b320c31c45ac873952f16b16b16b34d730b50a13222d52f0b55ad5f09db221ca6597b5f46656944416a6288d0a32a45a4315772b4504484cc8b690206b5b4a918a3c8569ca528bb8a55e45dcb9034d813165f4b496d4ec4ec4ec65adabb865854adacd8635b52da0b55b5775ac1022a5991ca568b48b595ab990e9c8b689c8d199b6f4c297743c3257d18557c32541032cf15dc30d6b2fa57ca0af618627255871deb5ac2aecd9692ec504b497732d530cd2da31414a879852ee5f52162c3145ad855cd75)
(br 180
(k 7 12 0x16d3761926585785e4af6e4362355b96642145685695e2da6aaee3225e4c597b2eeba8c74bc5e42da448bba5e32cc95fc1aa294574ad21c628a92f22f2baa722da152c59750615535d5bb4446ec16e44a225d45dc8b95332cd3)
(br 187
(k 8 15 0x8b857a7617639e1aacc857b561a24e9751ca4986886a8d11ca316ba9764ec874bc5184ec872dc3ecc305da2e19b4bc4cd751b15cc6190e658a09911835fc5d56d1d21732ec5d58b0d11aa38c354bb6443553b0e92eabda5e0962beba97f32c66c354b50b53a45b4cb282b58614c897b57c27443996196b9a2215a5f4644c50cc8a96e432c87b22196be9411e2b68314f15e53929445c498499411411ac2bd3b07190e1d2579f6978499a61a616b4ec8719c1f6648498d6bf8ba89d95e518bf856a5e4e4518354ad5ac3ece910f444c30c89aa1aab58a32ac57c558fb16b34cb705b8888c59734bc876cccd9532d6322558c332c89)
(k 7 13 0x13b0c30cb57d750590bb0d124c851962e416460cc585ab624297521c164c30c31e23626ab1a35663a5e22e25e4993b16e31a61afe2a61bb54c5fd5f27660c66caf8a9aeab69413547485d55f44411266cb995f354176af97332ca0ad616a3223065ad0f16b57dcf0853c41aac886a96a17366ccb1e23958d1911e263863afa18e30d414bca5))))))
(br 101
(br 82
(k 7 12 0xbab0a9981d25bb0a5d8c29771942ecbaada0c8a5eb99212da67846d8f38c45c2dc57abe32e4fc2dd5f02651b45caf5dc29c2049095e0af18529d9b2e65a865cb98ad5dd7d17764466c2b46a9755dd694bc2ee579867d941)
(k 8 18 0x77ae632232e14ecda5e3bc0fe31c614872d42bcc957c57cd305babe4bc778d88ab2bd731e25043243259916d36a2b4c2aea1de2bc2bca70569e6b79a605390e7d8af9a608716e69b1e2ea2b42dc853251b5a48906cc46dad2a65a8d9a5e3263b6bab3630d5f2fa1733360b2bea5e7d8bf8cdaea7894117f10e316087614d5b3665d2f1de17d2bcd319210e0872d464bbe19b2ec99b0a38d5f1e25043bcaf8cd95e23697ae6bb8bb9531931170d32dc798f228d8f1862f29782ba569731e45199231657c2eac5a5e44425e2bd9b15630d1b21d6925c17714e8d9755ccc582ecd31e25043168d99357cb70cd15ecd82d4a715e0fb66c1f6578664fb29c8919b25c870632dc3da5e3ccb5a7e06a92f2d656897885614a98c30915dcb509116a1aade8c3062986ba8b58c2b36579e22ee614614f15f40f2ba8b51e2b486a8c6a5e66cc7ae6504cf))
(br 125
(br 141
(k 8 14 0xad2ea11a0f6bb8439f228d83029d7f0e10a3344644d5087324ef17519257aee55825c3f9760f221c1426996e1a65d8c91a257a2e15e2e6778dc97d31c5bad618331c344b58c29d22b4224568a305aafa644e91a2bb95e618126b495e0bbb226a8e11c61bb35569179344224c92dc0b55a4c929c2dc628e11913442d4c92ec14e1aa3449764460c6ed775a4c34bc34c638749861861722b4c721c2245f4f90449f22949d0b50c719330c5d4719a64482d4d5294872dc4fc344b718e1b52b5693255f)
(k 8 15 0x7795f18645c112638224ab18631c8705a98e5dad62d65b82dc63b5e70c31d9b0c95a42b4c2b22bf86a8af9861aa2be6198e2be5b8af830cd128cbe83155f1a25b9f20ba98a634be8893e43e4e36842f26edbd0b734d694e418e1762bd5f089142619f24fc16e38d7f1860449de61b260b530d6b5dce9025cd50ad324b98c1860d912947c9771755ccb49a25b813abb871ad26494e05190e24c4c8c89692425b9a2177224c92bc778568b493f18519b175614d5b225ec2ea42ad24b9a20ad1912d26892e2dcd51925d8224d52ea0c29aa448e92eabb8728519a25296930d2f))
(br 119
(k 8 15 0x2b47192e12e5d8af1562245ec63cbb85d9694bc970c315e5a455912b985cd773529f8cf0428559522ec21caf5a40718f232e38c5590eb4a364b8cf644236bb9695f45ac9c87991b2d61e646cb595abb88d96b61431635662c9727e7996b2a633c61ae62a63769d86286fc4e5771e4af08915629c578a121d1b11b2a6236bb8d562d6934c1855ac0f6889395dcc31533222ee322c5afe2a662cc7a221462d2a9a72062c89355b95acab43c0568a32ad535d4c5865c890529aac2ad655d41)
(br 83
(k 8 15 0xb584bd9127e8d8174438c88f22d51b5a46784e4f91c62b43e58515716b4e45acf30c5aaecd87996b4eccf0b58ab4fc0d6bb99e2bd730e28c590e1863cc23cab6ed1118b3764e4b70ab64c27eddaea15623c579791920b72ee9f90e0f261a36b49a62720bea5e678b71a615633cf32e6c5823c518ab33c79b360e50cf5d4618d6bd89f8cd99e5cd6b3c4306274578c2aea9789ca2e15a61818d0e32e6429a34bccf17634d9b22c63ccd8cda22052b7688b065585a5171f2116978ab8bea5e54ccf62c4bc4e4c30b53721995cd390c6ae6cd85b48968465c6883c8a91ca2d44295ade86385a8ad6344289797d16a88b0a6786985f5390a32d4cf0933a4f95ad0f0cf0bb30662c0a91e45199e3e56b4e431c5d45698533c33cc30ad2d65d856b169786992f3a541)
(k 8 17 0xd52d4139294bb0872221a29c956878a0957222072aee87828d0f1915fcab9761725a9aa4b819a9782952f3548b177121354519112ac4e42b52f2825d8a0a76578789412dc4445785dc62d69444b70b73a409915243860c892e662caf15a5b90f16923d390af16ec995734c4bcba83a43557f25d7712f2d25b93f3242e6bd8b98b69561212d45c8ab62c9d97b3542ac5dd211772be644b499b18b2b55319b5cc9d97b4e42e62145c8c918b2d48b2769782dc569a619a5ccab0ad21e2842e6c7956c597b444cf04bd0f2ec056a5e87976176d58f22bc6998e0a32e66389f81ed2f5a4b70b705b9aac782ee5b92e6489784b99263abe15a31c3842244790e5b821d6906a90e5b82648712e3e55f2bc2bd3f34d1b))))))
(br 175
(k 8 14 0x6486a4302438c92b46bd850af3c52f1a933474b160cc993614e904d9761766285ecbb344344be98d0eb6a4b70c5b0a6586a8eb14a61a5e7d835660c5d96e9782d4a51d66582fa6796a565110bb1862dc614614b696a2424b8c932ce95cc4bc284ab8738af11e2e6508fb4bc872fe25e64832ca53a4e306a8cf0be9d2bbb1618b5dda31d65ecb986a84b95748430a529d2bf862d5732c2f6d786657b306d18635ab04ba76cc84eb06bf84e8b68c6aee614cb1b127e648be8cc9d65b45b5771b16152162c30acc874b56b9a5e0509763364d8eb5cc5cd831a762c3a4d78635b11db3627a420cb57f46c44bd8d33ed3b1668c870758e6b0a6847905ab0672afe39a2e6c68c597f5b45fd7d05ab169f8bf98b3ac9d444bf)
(k 8 15 0x13b0ef5bc5ec19e3ac33cd32fc4d8cb1c61a656b16ab8196c5aae1594bcc58658e35d43ac718cb55c55c65afecd9e20659d6a98614718eb54c17ebb85f850aee9f8cf34d110c29774bc34c34cc544474ab2071976cd83245d9de2fd8b1962941c6508a717e1a66299e3e462ceb55d730614bca5eb98738bba5e4ece90b9aeec998b05dcbf2b2889732ea4bd6f05dc664325750cf5e52f1d25fb162223a4e30f935e2ea69c52869dab3166c4c6aee3ad110654c098d2fcf90bb1c607966431c9d26d854bd7354c1773a5732babf81f21794bccf08719e17515a43b765bd770759762f26797754cbf19b2a610ebb8e717d33ce362c2fcba87498b1752ecf919b64c027cbf66ce5b325daee16e16eba9d6b9aae8786145f57f2f65bc5cd774bc6a85295d3a4fb)))))))))
(br 114
(br 174
(br 136
(br 140
(br 102
(k 7 10 0xb3aee2eec58538ad5cc2d616733d8b19631e31667865abe30d735dcb306191a15f2cce13ac05bae6ca99b306a48bb85596b59cbf9736353f070b8216e30c30c4f9662ee67b321661864d80a256b821661f424495765776555b)
(k 8 15 0xb38564448953bc2ccb394e23cc3196065966bb8bb97e059ad646cc31a62dc9face226186b38224d19865fab60ab2ae32a32a675655ad6721e16b59c5ccb35f45eccd9775242ccb98bbace63d8b1671671672cd7756c2b6b396e6795a0f72cebb95f3062fe6546157318559d590c2ab22be166ac977724564b715f336614bb9491592eeec86ed7730ae4ace7058d067b9e2ce34c5f85f98632c5baee12217707b1749111a265670b9b5a44b1a0ba2345acc32a61eebb86bb0659c62d8f17716730cb3615b113f35e17e3ac598cf62cb38598b5acebb85f85f85facebbab605d2b269861acec2b025a8ac8739850c2862469ad1596742543e89915acab921d656c3dc5991a12e275670479d617721cc799e4a86788996619eb38b3ab656b3211a32a4a86788d226254c2b1e0eb1562b64b91a11a3e870ace30a3a8ad16a43835a6148d184348b50ea598996c4d1))
(br 170
(k 8 15 0x2ac2ccd359c2fc184d088b2cc31a655492e218d2fc59c2dcb59572fd776849d0fa17719e25cbf16e0fa5792207b12ed89711670f2d08899221862ac891711712d625da1149177684891225f91a6a89902dc614ab2346849d59c59c950811aa2ac738448c69856c45dda12e24697e688738b79732fa2ceb590e35a354be8b597d68513131089684f71b13a4166878cf098b62c68be9710eb634635315cc2ccd18e91b13423c88d18d265850f734410e5983c99e122c688111a5f85a0eb18f32a98ae60c311a354892cc1662e86191a35418666c859aeb386796711a538449ee3a58516734408d30d311663545b84899e5f8de2fe276ab8cb15b2dc354354cb0cb2dc5384c8a717e67ace18617f6b46a9123445f8952cc32c1866597e196688a73dc30c5c4d53a5770eb11215b354be8e71868982249d95f2fc2fd3167c57c1ecb32767b8d09322e26c4e926cb5)
(br 190
(k 8 14 0x39ceb0c31a616a16b2b4870a742ccf1772ccd0ace1ce067a1e27269b1eb3b0a1c232c594d08e1334614b10b395a2cccf0b118b21630c5795a6842b4c58d7166e6842cb111a1663a4b398b2b46859b614d30d709930cbb86b8b3302226e096273ab6039d5b18d2cdc90711c27583c95f704136618b39a616e5faee39a392c28c28f2d08328bf33cb504697317e5b8c315634c6799a0cd724cc89537a16619ed382ccd75fd852c434c34d0b1863067384b82fcf70d33a4b31bb1a6b3aee1af316e4b0a34e55ccf2b549)
(br 135
(k 8 14 0x19f594b12fe35abb8c0b06ad8c08895cc335a1058983166adb0a0ab1864e8911993065ac175812c460cad4c455cb5949131614bf816ebb8eb334cf866b0631658ae6068b3e588598b717e68583058b32684cd56c19a33ac1ab6292bf8a4ae631615e2c430cbf0cb31659aee6bcadace0cb156b38bf0ad1ae3325f8cc9865885dda1061b42488b99c216534e63d732dc5899a98bc24681cd2c55b1675dd9b0604d0aee302c1ab6d782fd812ce634b88618bf15b15b60c95685a30cf0c0b826855b62c19667860d8156d730c0ab6bf8cd8cdacec28c68ca8b318d59d7734232a565855240cf5dc186d08cf66c55ace1ae2cc618bf60c748538c09ae26c604bf32a614b14c4b5)
(k 8 15 0x5a9d64fc2fc58ab615a988275af0bf56c2fd310b331e6b96e0ad4c4598daa7e33a16298906332a485f89895b17e1711e53f08333ccd06197e27c6798f22c17e5898f19e7182ca62d830cb5dcbf05d8b28e160d312b633ccd1d263cb773427e469320c2ade988b38ad96e5f82dc4f97e16eb3a7e2cc2265685694e2fccf2d4d30b51771810d8bea2e6c0b6a5a85fb3a16a16e2d4bf6856716739ac286357733a17e33a59b422ee0b3346c1afe1a76642cd7f19960c6bd8d5cdcd1d10bb8eb1a35fdc91af6158d05891242c235851852cdb118534617ec5967684b55255f)))))
(br 156
(k 8 15 0x1a62fd6b1aa30c3e4c79ce162758c799e2fa16263c3368b8c35f5850d4abe5cca08b118f342594b50b516215f34c30cbf3157d3e45ac2c5732be3362c54133c07c8cf5f58534c30a65a821a6ceaeeb38384618b319e0b36147585899e89afa2ce5aaf22e628ec28bb83ed8560c3ad7330c34d0b0c7ace5ec17759cb75cccf0cf1993926c4c197f2fabb9a10c319e3326757759d5f47c16e0c296a5bb06b9ab616a2ce558b597e30a59c5dcbf1132ced9874b1e1776c4bc90b5f4316af89d98b31eb39131772fda125c0d52fd6b21639caf889b1e16e30c354558c359c7b8bf5dcb31a1069ace1865faee3460b321cdf89f2fc2fcb72eeb5ab622675831eb3b0a38c6887baee17d16e4a8b52ee5f8bd97317b2fd1f33d55)
(br 141
(br 160
(k 6 11 0x1aa06a9d2bb96617e354cf1771f213267a3215f3dc6c5551d2c28bb89fae66142ccc30bf33d1f1770cb17e334833061c2334588cf62c5dc5f870b0620cad0cd684b584f8c33a531)
(br 140
(k 8 13 0x951d457c8d1950cd2bebbb3a17e5dcad11f29260459c4b8af966bb84bab64c8568bf17756c5ac6bd5f0d7abe196bbb167b8a997334633a5cd5f2d62d663d8d44c5cc5cd852f2ac99e09f1794fc5e4cf1995dcad044863cb759c6792a0cf2b4f703bc5995abb856ab66687785a9ee5f4b3b0ad882b24eb0a2ee2ee5acb359c224cd17333d9d38444c2e65b89f0b323c2dc9b0911125399a2742dc2cccf0b731413e0de6796629c2dc698b999ece99a2e87105bace2266283799e3dc9905fcbc97d0b72d45d172315b10b70b3ad63165b99a2e59d2fcf9)
(br 125
(k 7 11 0xbe82fa77aeeb395f0bf2dc3142feaa8e2046b0a59abe18abe8e902fcb3314ad30c2345f82dc5f98a4e8b90be93e30c314af8ba2be5b96a7c8a48ad98b5cc17e7c8890fa27e4a8ad06854923e4f8c28599265acbf16ee68c28a493e2dcb557c2ce5b8bfa8e1675dd5f0b316e5dd6b554d5)
(br 170
(k 7 12 0x57d6719a15f2fe4699d15f3a42d49930c5dc27cb59662e42cc9716e2e216627da116e2bea496a6a86bc5cd131322266a96a1126699e2ce16eb9826cd55fc7788999e09b44c992ac316ad96b0af93e2e65f4b591a18a3499e2ac2d4234c530c334234b70598712f646986ce8e906796e2be33d6b0b756c166b38c5abe5c5a1354bf)
(k 8 15 0x7c96e16e67830647d8b2dc6f0cf2642658f0718a71aa5b96b21616e679590b3aee4fc7c98563c7349923427c4fcb723e2a616e3556b2fc6795916763cb51772e652418a7c97759c13e7c90b0b5a266785f91f19e61ab613a26459c6c5472b5855f452417ebe93f59d9b0cf2261d22e689b0a11f60cd785bae630abe833d7d16ec5a922fa3e4675a130ab38605490b75ccbf85b8ce98533c354b3a7e183524b39f22ce2f659d9d30ad091a0ad2e6678dfb0a3627cafa5f87c8be9a117d6a5671671a10c319e89b62c28d497d18319e3e4565856345ecbeb42a4830c614d525c5dda111330a678355a12cd1f2d55f)))))
(br 171
(br 116
(k 7 12 0x1a65f45a94105fa1e17e18d43c3159534cb50c515b17327cd317ebe8a4abe2cea09f203acb76547c8a495b66cb510f0ad96e34cc507c9a631439a628d325cb10629f256c34cb12d57d0beae6af9410b72b614ebbaaa8582d5490b55cc6c55510f56c2d4f90f9504d5)
(br 106
(k 7 10 0x67ad623e5b866d6731635222660dcd56c7345a98b5cd0f05f9595cce702f659a2618b684bf524306d0a3eaf83e58b34247d410ccb7a332ad86f56b31ad08d885ddb1674ca99905996762c5f8699670892fd6b685bb0cf2b6cf85f95b44d55)
(br 101
(k 7 11 0x2620ad2cd0b33450485ace5642d457cbf16b44c2be4485f5731315ad0f0ad464cd1321191735dc99564c308702cc8d2ee4659d0beaee4c4ad334ac9c205d11a2b48705a8ba2349119b31e5ac1325aaaa2d6a0ace177314314b5564cf)
(br 86
(k 7 14 0x12e47c18b504878c5afa2822d6879622f6d7ace47c62d491670a4afa66ae66788f9191412fa2ee8c99a1865f8b598f59c8996611f60cb58b58c196e878b588d16acd8708c51861621b12c58339c34ccd11f33c33cbf5f47d4525c51c5594316e2af26a4714b2b0222e226738e119ebea32ad85a96b1ce0c55acc5863c5aacecda1e16219e33218f33d9562d6718619e62ccd0e2b1619e30c5b8d25acbf50531)
(k 8 13 0x47c13e11ac1b9a8784683ac8d2fccf967554738b28f94642d47084b9722e61726984895b1728c99a2ca16a166204c560c60cb92fc4c434c4d99a19e19e3e4b508131456cb92fd9f067a3e1cd5f55b2c4504aa8c787cad68c885ae6b38aa8554b92fc1a6668e307393a2aa879732fc8d0eb1720cf5ccb3ad68cb3a2e85547c85fa62c5858ae6232ad847d7315b17d33a33ac5ae68795f1735043445fa32c18275191192d44657d13b2d6464bf1a12faaa8b5ae6b38e22b623eb99492321c63e438ccf67c2eeb9ab216b2b68c83e4d7a325a9410b55542d57359c99)))))
(br 181
(br 116
(k 6 12 0xad9f634c2e665443d812d4af859cb997118539ad898a6057d3e410f0ad5cd812d4d51315042cc5dcd52e26645baaa17d2aa698c284fcb718635d672d416a6b8cb1730af5f4d30b51b12bd5556d0b)
(k 8 15 0x2622cc710b996e858334a7384384ab10b16e4c8568a715b0a73ec10253a1e1325a8bf30c1322b4cf50419d33433cbf2b26193e26256cac8f72ce2fcb70c302dd0f6746999a504334ad2b2708ad8ad85a99e4fd6742da30b3b0a2dc758898c2ace2b43444caaa6793f05f8cd43c2d4384cd554a0a62c68b381b559d99594c095a22e42c554cf16e18b33cbf0989192b42ccab3345ccb38993ddb10d31670ab16e668bf43c186668c596e8cb3abb81772fc5898343d5b0cd3061f256d131a137a1f22be598cf1735dc43cafb42ceace4687c8c089f9a92b41a6af99b615671670b35cc604b99f6ad96a032c5faeeed859c899662fc68d5b0891672cc2ccbf5dcd36c402e8712fc89244678b310b0ad8cd2fc8911333c17e22ccd2ccd36843a268d852b6ccaaa0cf1a959567504d5))
(k 7 14 0x7d98609d56cbb8b395b336878c79770d998f2d4acb0aaf8acae62be166a39770e919aadaaa6a82d4c35f416655456caaa1e181614b53549910f0aaab62b6b99aa0c29662ce7c9aa18f3555557c30d7d2325b82dcaf98f0b718557cc794723457c6056714756ca496a6a9192fa568be85dcb70bba1ec787da8e31e5dd5f354cb))))))
(br 102
(br 190
(br 136
(k 7 14 0x56c6781222c4a715a1168b99e18323c2b44799e61827d6b15a599a62ce2cc5cd5f2ac59c59c32d7330c758538c5ace5accf057cbb96e9985b8cf45d5b43c0c532c479c230c5cc4ec4ecc359cab85b82b45dd912f65f88f13e61ab657c15b2f627cc32fcafad659811e5fab657c5dc4f859986b9861ad67582b56714e2ce2e659c4f966b58ab96b0b315aad88f0b35ccc333d19)
(br 116
(k 6 10 0xb98bf30c7580ad1b4599e217eaf81365f84095e369a661ab617343c34d6b0a72b626cc3173186af94115b18a5f9f22f626c26d5b21615529c7ca1e2fca5)
(br 86
(k 7 13 0x789862ae2c50f16b2ac2ace107915f14930cf11562be8c94a11642cd305bace0610cb28259a3243c699c245c0f214127cab12f43c788bf2ccc35dc3162eeb9842d733365ed1f55c55d490bb83c94eb291950caf845d432f6232bb8a097b4bd670bba3244cb3ad6678528cf10b0cf11b2165ac6d30cd308b99e0bf11f55cbd8cb1a408e5ec2cc5293e32c690a23c9861861a4e14640a532d1743c42c0a527c5f88f55cc33c55b)
(br 186
(k 7 14 0xab0c343c5f8bf87c8c69d6b9833accae6b597b17362c2cc7896b22ead82cd734bc2d65ccbba32a182ccc326c18a409731732d62ee26d5b30cbf2dc15261830c9d0ab2a4b3055a3234c0c28cab670827479119384eb10b0549560ab55445c61a323c86a2fca532c65c4d83e4a71555ac59d1734c2d64e83c94a1862dc6782cccf5aca946456c5391704098a2a4529861522d65999e5f80c319133c2e9661962fca52a5555051b)
(k 8 13 0x2e685826c8f966618ad9735dc2dc6186190b0c32eeb59660bf30ceb32c11a8c91750c04797e59986978216346b5ae65b99e1734642fc5dd1955c979f217e2be11a858e12cc2fccf0af8e15dcbc96b05391a67a3211717e29cd30bf9865acbc95f464f946c2322ace11412ca42c28e8c95b2ce2ee3e4b3ae62fd572dc34c33c5dd73062ae67ca32a18b38aaae69783e4719a62aa14e69ae61f256c2f25acb999eaa97e19e3425481a94a3e51946c14e3e5191a615651c5ac7c8538ccad6abae62e65f8678f90f95cc22c53a328d89991726cb7029d732dd2f04bcbf19b464cf1c21472368c8b59172fc699f24785589f0b595b14a8596e0a722ebb821d772ac29d0b384cb6745d)))))
(br 140
(br 186
(br 106
(k 8 14 0x25415a3c88b8c88f29f8674bf1ae7c93a05121ca517214a5acac86185fad66842fd59274890c1a2e09d15a2251727e22e2dc554bf1565294154c0bf2944d8ab15a8b8b75dc254568ac91216e26cf904d8ad1e409a4d9125298627e50c59d772e6196aa95b5adbb1770bd9335dcab85b85bae63065fab62e6ac9861a356c685552662b6568999b15cd5f1552cea0859d5f1a12beaa8555672ac698c69555cc2eed89a16756b2cc6c4674aab3207d555a1065aee2aad08ab4cc112b38bbaaa8b844b222aa2e4b38795058f)
(br 136
(k 7 12 0x13a0a562c2748f32c6284e96614a14a5583096e06f2cc26ca530cd10ab0d72a6528cf0a52dc0de4e93e2d659829c5994abb8758a5052aee599863c81e4a532a68454c14a61ab6e682cc70ab659dad0ca98b735772546e46d58d35a0cf166228757d46559119d18d644adb420c37341659d294a9)
(k 8 14 0x295832ee3165dcad99e1d65ac54c678ce9f2b98bb8f962c17e5acc356cb718f1955ac11e8b8a71955e4cf0cf2ac14e6794a19f31ea98a995a5642b5772e62e6b596ea189f86749d09d152348ac912294c302e94e2cc21c618b70d216e3c8892740c24e8448ea0b72747927c4fcc69772ac2ee55822ebb9531772ad9d1e4a503496e0d2b58a52b4e132c2b652864d5f2cc27d7703796b0ceb4229c458ba5486182ead64483c889294cf0b313e1666182ccbc92a069504ad14a679c20b356c6456713f0308d256859941274e11411862cebb94a11614a3c8d39526796e2b62cc1525b98f65454d791795042be5998f0a95e56b3e51b)))
(br 188
(k 7 10 0xb7244f946c0f9675730ada8e2b63e57355c2dc5482ae5499ece829ccf29433c6984899d2fcf946c5d017356c9faa65dcb7174cb0b9a3633a64c9fa862ee46c33c8d94ab38708c319131a09f1b59d33d571c513f11b2d6a99997d42959556cad)
(k 8 13 0x2e66185984fd111aa222678f94ec166889435dc684385952dd670ad09d35446cb308d3455f032c5ada10cb224c31773848d0538294b7156659c219d16b2ee5eca746ccf17431ec98c99665acad8b39932fe5acadb322be33ab596f6840955ada117212a67859833c2ccc36856b2258d1ad2820b597e8b817eb59126185ca82c686185f8529864485c9a15ad9d5dcd5554c880b330da305cace50caa8895ad8d0255a1112c6b2a0bbad6708b39431575cc2957f0c328614ab9ad65b8618708b999eb5a361730a55fda332a09d172598a50b32256b3559d0da9221f450c9d027e64ca568c790a53462e6b593f244244468d5091295776741e5910cda7e2cc21c598d18a24a848848ab6628ce94a6359544559)))
(br 135
(br 136
(k 7 10 0x17e2cd675945258d173352162c6a622ee594235730ca8f230d711732a6ba8ba9651751735956b4c5cd0295b14cc5645959d2355b1493165cc22ece94956438433a468c332d670294b9b3abab2a1335258d6e42eead9710cf0ad56ce10c31c2bf82dd330b734461ae62b62ccc50c599e56ca917322e56c59d334c591)
(br 116
(k 6 9 0x112aa95b2cc2256b0b30b3354ada1628226256cb727c112aa8554a742ca094a04d96e5ad332e25e427ca7131504f9)
(br 151
(k 7 12 0x558cf05f9aa6187b0504cf594595772b415ebb996b38b585ad730a519e56acec583c5675fc2dc5d4c30a52b42e661996a482b45cd9d594b88c58c5ad62d6658a0aca282b3859ccc98f5ad735d5310c306794e2fcb705d11a11a448eb1661752162e94a6587085ccbb9c211a619960ba528708bf052ae665870afe5bb3a08930c276449732fc2ace304f9122cccb35555)
(k 8 15 0x3763062d6c597f67406758329d6b175732b2173675911171a2ad81d6384c894eb98b99ae47c14e7597e2e6ad8d10eb14a4daea06196616230d3116733d7914a081112678b11862942b6c89c2ba8bf82fd1756c8988596b59d652b427c538ad0a396b2a4578a50a52b4e115618b45c5cd0b0528eb5cc98ad6131166295572b4b71770ad2b2295730b39556756b30c2ac2629996b2e611742d5b2dc14a448224ad1a43144c4ad204c30579122b42b42dceb1734c44493a0d12ac5694a70aea6580bf45d7f1830ab15abf9861913857559c4ec62d570c32fec9842cc59123857555432c9982dd0b13332d755cc5d4a39332fead8678569a908d0f914a33db9675672fe06197e448b988964c5cccf5545cc4487895a2fd5b5acd5))))
(br 120
(k 7 16 0x13e6ec478634e916b5d5311bb0a5081595312b414aaa9661020f252af21473a427d6b11ead85acad05cc9f2aa56c479862fc5594a2aa266af9732820bf5556b2ccd509b2dc2822ccd52c42f6618618bf4bc156b395518b26cb705395a1a65b8ab50c50c63c9b17e554d50c305faf25b830cbf3555b45c16b2fcd51792dccf0d516e13f3a45b85d4a71aa67ace08d2cc5548932c3a433d570b732d1f05985b996618b9ad60b75acad56d0b)
(br 105
(br 160
(k 7 12 0x5d4174708d52cc15ab8818633c4eb46abaea16e316ab96b595310ba8ba16eb29551d2bc85b854d750bca7e2beb985baeeb2867aaa8d82dc255755ccd51d215a5d45ccc196619ed08618cf4c55747c12a6a85d4b996e5accb1d22b567)
(k 8 15 0xe11912dc23c8991f17559c2fc8991f644c30d52ee8b8e68c6b522ea56d9d22662d6b0cb1ae2dc5f8ef19e13e3545ace90cf13e8888f96e618618619d2bc8a9885aea21632d5716563ca38b88caaca888bc9112ea3263529faca2cabbad65383842fc77ad62dd5b2623e4354cf055c7933c17427d570b28e11e5752dc6587c9d22ae564b5a22538578538f22ae2aebc95a0bf5acd50bf2dc634baa2261b721655ac46c659596743443149f16e13e2fcc34446747356b3548d10b13f44455c2dd1b33c56c5e4cf22c5d44c4e90b7a6214e67a222dcc311113f2ac2ccb7345915cc2625b84c51716e7084f88b9963857510b0a733c1754c46794e5b8ba09f2042259516e7482fc6786844e97e449862d633d1735555))
(k 8 15 0xb296b32c4bc568d52d6b38b988f0a72dc23c5ba860bb8a7294a396b08d2620a742c6194ab98ee6582cc7735432c2f6678b3354e30a53442ea61823452a62658529aa1aaa1936aa88f833a6a56559c8d0d08d52ee3448d5245d45ad9911a5655b0bbae659cad85d55b45c2eab9a662eab5b7214a2fe46cc315b4cc21d17644166b59790bd94e19e0c6b3a5ecbaad65c53145cb71592d65d452846c8d08d4bc2356b1022948f08d16614aba96e618e90a516e0619665ac7913322e0b355d6b22448b422be56432c61ad66549991756c0ca8f22255730cb5861922bb9aaaa8b2867aa619e5dd5702a5992f6ba8e915a0a51022a4ad595310bc96555c12a5e5dd5d5670618cf06586596e5494aba81e5771726a8e95542ea554b99654c56b504bf))))))
(br 190
(br 78
(br 97
(br 136
(k 7 13 0x5cc5dcab8bd8cbaaeaa85f9195acb30cb077a320912aeaa97e43cb359c464464ef08f1b44649b0d31365a8bf0bf13617e0692fdbf1a72dc478ef13e8c9660bf314598cb17727c2c48f1195fc9708f036afe23c9b1660f6778bf39d5b05faae2fe5cd190bf1af17e8cab62de55c35ed1ab6346b996b554eb)
(br 156
(k 6 10 0xac95f0898b597e2be4d94a136326b983497e55cb30bf196372614dbae613659aeeaa82dc6a51b2fc3728b9bf0fb2825acf90d717252b0a2cc2fd771852b567)
(k 8 14 0x2aa2d68c94eb988c9ae2e64d84ed7f2f65f8c9a3e17e232ba8caa3ead85988b91956cb9ace2262ce44d571574642fc898e211355c3465dd6b464294bf67416a25c464b99f62fd5b0ada3226c2b63897e5288988c8f2598bb8aaad6564439d6ba9961ce57c7d8bb84cb0ab38b599d0b30e25f85faeaaa8538b32ee071675855cd2f12f0a09774bd67059aeaad8589131ce2ea34c1de2cc9b39c588bf56c56c6d08c94923ebaaeeab95a14923e25e3287ba3215f13e47c47a32e293217e55caf85f84f8da326af84fa3209f1b4d356cad0479f21525f84d8ab97e598356d0aaa1f27d855cbf17944d190b3a32c083e4bf2ce6985f9363882895ace88c9490b32322fc2a45acbf295550cb0bf2cd670bf2be5fca49f23066bcbf8d305fb468f8b5abe10e47c2a4bf3ed5b5d51b)))
(br 105
(k 8 13 0x1a304d8f658835c1dcb715a5aa1608b5acca97902dd1b254fb0b713e2c4ad38415a5a9ce11f3ec7390b1411432ce8b8658b73ec538bf5dc9705ba36162748b399310b32c42c70a364bb0a0b71e41ec2dd410a08fb2dc8d93e4a89c8a096e2365cc9f15a85830ab3a825885690b2ac27c2dca716a888ab89c8ad2d4a09ce598b38a495b17359c9c96e0b127c2ea4a9672dc47a862ae2fcad8a48ceab6af8af845c932fd6746c2d6bc8afa923525e42d581058932ccab650c2dd673a4f9)
(k 8 14 0x1ed7556c26643c5f82d5556557744459d410971852b4b9a5e5b8b988d8aa93615e2665ad0f5cc4bcb58b59392d58529443c1d25a9172955b04096a0e92d4a51572cea092e30a2aabb96f16757c27c554a75ccab42c2d67d88ba1e2eea08558a09192aa439730972b5750ada6626655825cbba2e8c9852f2ac9c265859d0b15a2642d442c4bd1725c43c7d9662b62b6aa9d62fcb702725b88daea7d92a1562f28cab22b2759c215a264565770888ad2d44c84e57328657cbba663ecb314313217e979d60fa1365a8990bf2b412a8896e2f245d5756ce708c82dceb2fd5708da262325f8264fb5255f11b17e17e2dce956c2fc4c846c5f9f6464b759cf931427c3ecb5a364e41ec5b85b8bf33652a2e504504b10c29d255c5cc74aaa2be9c8ab96750425c30a5a8ac8b59d22d6c29965285a9621d22e6ab96b2dd0f42c2f2504adaae2862c499272738af8ad83ed3959cb711723239d430b717e504e93e4d7)))
(br 54
(br 98
(k 8 13 0x2ce21e2d5a30de1865f8aa8aa97e1f2b3a721868f8af9361cea181ce2cd5730c3c47390238424434cc30b344c5e4bf27267830db11674e456d79286588488859022c52f2b429c3ec42cb584faf224cd317e7c842d1f1792ce15e25d1f34c2b640aaa15e27c488bc92e136599f60ad1664f8a712e788c195f2fcc33a42b45e45697e0e90e2d896a11a17e4092e1222d65f87916a25cb31732722f25f82ccc315a2d47909795a4899e0812fc1cc59cc329c56c2fd5f26c19e3c96a7c8254b50953ece10590bf26c32eba92f2ce2b5772ac2fc5ac68c6a5672922cebc9862ea13e7496a699628d826cc322e0d3156a196716a09129d0b1773463899e19e06533cb52c42c443c2c42c4b534c4cce76ec13661858ad685ab60954cc5ac39cc3244588b52cd11)
(br 97
(br 86
(k 7 11 0x23e614a497907daeeb38af8778af17e22287ace292898858fb2368f9662ae1575045ad0f1a6b3859a2652417359d5727217e8faf26782c51b11f2d43a4ba8cf04992a3a49f15e2365f9a605f9811228fa367d8899111625d4e70e92262fc2fcb13c55b)
(k 8 16 0x6157326457d1f0bbb2e19e47c47b0a5cc5face0b959c528878dda260772945cd773ec554b99852cc994bc47c1627c85897356c23e5c93617956cb5b0a6988f94a0771396151315f26c47c57c9b2e4fb18515f2cc0bfaf23b8b318d1c5130fa5295b0ad94a4d9e22ae56cbf0d715f10b2aeb9a3e2ae57d1311f2ee3e5670588ca15f27c9b17330a8f8bf56c295552d4e90d1a920ca6144d86b9a6ad869ace2ce44c1626bab617f13e35d5b1d24d8ad9732cc1771dcb30b326c1dc1bcd715b26c791b13a5552d5110712820a747c47c9b06512a5f9a60d188fb9a6ecd4ab65e423eadb0a1f212a5f98559c3a413659a22aab6217730ab3867aaa9c96a11f1674bcfb11323e3ecaf9492b64d84c89515f3a41d25a8e2c286ecbc94923e59c5acc095f306ad8e229259caa95b3a4bf2951b))
(k 8 14 0x4e4748749392e443c739621325982be2aa5296b15527ce9236858758afab6888c288f23670861539173444e72d42ac70822d5714e588ad8588e750c9905a8b338429c709620952d4539f28d858815a6155b28659cb15ad110b50b9a8e1625ad5f3e414e2d42b55b2825acb142ce934c1768c8718878bba32599322324784391128216614e50450d791944a84e57930a719325884786ba222f24c888868d111ec1c45551129c0e23293227246c97966b98d89390d71665ac5ad6744497b0a0e225e4e48f12f0714e4599327196a1620a72c5572364e416aad95f68c464a18ab17737a2ee8cace2b644cb511343d6b1572d619b316c78aba16b38b3af256d171732ca0b16f45cc5599b4e4bb842c694bcba834ad6b3a825699e0488295a331a47c7133c2f2679628d82ae478b133d39047d4111f1c423ea096618b276ab9675e4cf11b56cad15f3a4bf)))
(br 70
(br 133
(k 8 14 0x2be0ad30c2b4cf1770a733c71aaa2661c61c652868d775cc1865482723c8b252b0aaa996978cb85aa222721331774bccb236b98af8d34455556455c8896222230c346162b5a2246d831832b44455956c46c55cb11834e51f1731a91b156c254adbb2568788cb15b2b59d05699657c2b4614cb33d6b02aa52ae6bb852b0a38c25c33a2d4cb5cccf071052b3a659860b732c43ca50b330c1665046916e20c558c296a57ccf2b52f0538af96aaa85ad850c3674d346c2cc2cc6b96a21e61843cc51b12d49744567)
(br 199
(k 7 11 0x59c6f4b3139222c2859d392ae7c87c844ce71f2ca83ace71f24453316745cc50f90b72be5cd390e71673e4992ae14a8d875a226b8b39111332dc504a50a515f13925e52b0a8b996336226568a0ae6316ab81962b51759cac8594ad44d4317346ccf)
(br 221
(k 8 16 0x578a90254712d45496e16e1866995a0c3444b10c31a632ce104d977444a19ce0e211e0f155c47d5b1f659cad1852b6554b3895162389861861865b93915a5f82fc7127215a3585643896f2d6c29772b68b9960872b2659c25289c8c51762fc32c2fd2f272618659c20e72d4658bf18630a58a22758568a399608796e2fc54aae113314cb15917e2a4ada3625e12f314b70c546c588e222613e8d8ab2e613eab83ba5e43c99173078aaead8abace5acad15706f59cb9a72618aa9652e60ad986caaae266a193939c2ac56d0f0b3aee43c314d788f13ead8b3ae661859c5f93b2ae6185f9735ac1565cc5f98697aaa2d62acd31330c356ce7444b31492ce2ae5ac34d6750c59d2f05f9a68d8b38d317e5cc59d6b4e4f9)
(br 89
(br 136
(k 6 10 0xd31671ee173314ab17eb58e7073ab60bf56d7715b2b29d9571832762e617e8c90f68cdface0bf59c5cc5faaab59862be21e314b715616e5f8ad9ce1bf21eb395930d3307398a0c356cb3b0a34cb1)
(k 8 14 0x56ca18c52325551b0aaae63228d96e16746c2b68d88dace47b0a12f2dc2fc3ecc50c530c554c29672d456cb146c4bd431c433c30cb9a5e44c2e667919174cb0708cf0a930d1b04898a34c0deb599e05f922ab8b9a5e2364bca930cb70678e146ca18b58c54bc5d0b58c29863c8a9167384464a532c1966185552f2dc2d6d397346c2266192f0c332ca51c59d08984f91f46cc32861671551dcc34bc59c628ac8a925e6196e12a314b11431734bce712f11932c14c554e31594651b0b550c2268cad6679321ee25e2ce8d95716b5cc4bd4911315f46d5b08dab68f98615b2d646cc31a6588b59670aface2fd1b25e5b8a192f39c59c57cab98650c2e661a5e2caa08ad85dd191a6b3ad66795a1970cf0c357cbf55433cb3b0a19e19eaaa26177555730cf50c18330d5f0c359c504cf47d39))
(k 8 13 0x4bc2be59cf909930d1b15509b30d3913911e5f86195a2ae2aeaa88da3e59c236b9a5e11b5cc47d8b4e414eaa9675accf0d30478ef17ead98618675a2215a1c24b8b3856a3e678eb05699e0b27094a658758f930a5cc17e5b8b11170b130c5aa223322c42dc6197e8dab605fb624455b28616aaab5a0cf554a18aa88dae6af88c8bbaaab5b3e0b71865685b96a16a58845cc507917e6188896a1860c32fcc52dc186d89412c497173117276ab88ba8633a15ac2ad66787089c94319d5accf0cf8ad45c8db0a12a614c32944e45b91b1627cace2d63bcbf8aa9f638c554628fb5cc32c2c4529862f65ac32d7333c314f959c315434bc71)))))
(br 86
(br 103
(k 8 15 0x8c9790c5a5e316ba8bab2e5e54955c1ce45d7506457563d652f2a188f8ba92f68d5f1432f244d6b10b1c13b2978478ba99655c979862164ec42d9b654655850a199b464336a195734d1709daaebc89d91713b1ec63c34b3614e588ab9862ae34d0b0c5b4697b7a02c56562c47d7b0b16bd5730a0796f46f4bd9652c4c2a5e3369ca8221e0cb43d7930a0a743c69a16b585e4b5a721a332c5b88c8d317e21c464b35ad110c59965ad7510f2d645c70459a82978cd82cd6b4645aa86bbace0e12d4b391317e16757c2d657c692fc7398623243c5d4b58bf5dc27c3d8d8843cb35d455cbf5dcb50bf11b2d51f21c59c39cc32c42aeb38b39a639c32230d572365faf21572d457d6b11f0b568c2d56b186ba8b142d5b)
(br 173
(k 7 17 0x1360af9a64a8579d20fe4388f8871de34c790af16e5a8f130c4b8578b38e912e21cb744410e5e49b17934c5f97739c38c738c31968587d88c9961f634c30c3ec6996e25d1f254e10bf07087b22c3bd6b0771de619a65885b90b0c5048a66588ab97e738589c22361de08a2ae3497e0bf46d5f46421c898bf0910fe749f61d21d27d96a1622fcf10bb88f444e730cb308f95f13e2263a4f105b3ecc316215730cbf216384a5)
(k 8 14 0x5cd191572bea497907947cc308f986858e111f29211110b46cd30e132c528c359d8507d8d307091721669ace57c14e45cd355c9708596e2ce52850567384cb17e10f17ea485f87d8fab38b38baaae8c986bb88f847c1bc8fb5a618619392c434d110d32822c4e159ca4839cfb17315f47cc31735ac14930d0f23225c43cb51c218673aae13b55c859471a357cb59a62be15f30d1332d9317317547cab94315715730cafa9216e05a996b997b1195ac5593b08fa328d9860fb16a618d33842dc30d0f42d675dcb3)))
(br 98
(k 8 14 0xa49f21f62cd6702d511132d1ab647c3ac1e47d87592a618f912f39c74887861843d0b33d750c34e443d1112f39c4e4f91d232b2e2ee2b61d275a1623e1568885b91f222ad84b9115dc2dc749d661865859d0b5ac29cab12f30c23e298888a2174b512f3c432c4c91b272bc99e0b716630cfb0e943c559f21320ab444b306f33cad888aee3e4e75cc2f2678b31f21ce11f46c5cce711b33cb331e16546d79264102ba8bb96712a4c96e0e709130c30ca92cc19e48889b7ac7a228c8236619110912dcb30b316e2367c8e956c2dc30c810e93e4971830e744c2dce93ac9b)
(br 97
(k 8 13 0x1730eb166978194c0932658b98eb0558e71dcb34e456cb99413a48c88f9732364e456d110ad90e1112cc56c9726c2aa1de43a222b62be59a368c89c8aa8e744465ae6ba8af91f05987919121d194443e42cc971913ecb727232d671731661d633cb984e5732cd5509719eb3a5e5485cca90e226c5e43ac679029c825d5b1d67480e2679ae2aa6589b166888898afab627255c5b91b59cf92d447c2a44c939554788789d20f72ccfb0bb9e23ec5a88796e1f62ac19e4b87914ccb043da331a29825cfb47c995cc32c3ecafa361e2216af9d22be555390dd9e2ad9360de2ce3c84a9750952647b816c992f22ea598e69b133a59c711e51b464a5)
(k 8 16 0xaf9411f62b6528ada1e2ac43c0f25295214a152bb95b25c5dc9104e5591d247c38d672942acb31590af94a7485295f21d5b2d50b0ab1e20cb5cd410b3053aee2d6b296e8c8538bb97938c38d6525e2aa465410718d214e505771415945052f5cc990b30ab1ce4a8538558a70a75cca09668c8558a08f121ce30779c61de8c8bb8b717750c88ae62829cace065ad6196a0ae63bc5cce32860bbae6a0966979520a932c0ab8f2ba8b3a5e46ca18ba1795dd3938c32d110b306f2f2294e31c410e29d110658438a720d110a9102baae6079174e3194b533c12e2eeb38ac97713eb995b42cb90eb0b91111d65a9ce16e444b314a0b99d65a8658a092e2e65243a55b15b59cb529412a888b739d0b0194b51ee408528b396e3c82e9220a538c9516512e4c838c8cace10b59d732a4cf0b91390f25b8e93e4d7)))))))
(br 198
(br 62
(br 103
(br 140
(k 7 10 0x1752dc2ccc7aca1772dd6716517759d6b2b216516b59cb717323e5695955c31e2d6598ec98b1025a9ee166166b582eca916a2b58f44c2b4b58ab93b2d60deb39522e6276b396a43a2211357c57d752aa5943dc89ad615557c5cd490aa979204afaea5a8644b53462655946c2ae5994305d9a226459c578b31c495059ca187163cb5095344714ccad68988996b0b72d6b995913b03d96ab589d96b55d6721cd5)
(k 8 17 0xad5ac344b9a262261a907b216b9ace2b51168c68d1f17315a15a354ab9a2a4838cd515216b2a46aae617510246c2a4b75cc448175751222eaab9c61c4362408ab865922cb84bc43ae6548b99128880395d5af6c438c91354b506a821cd5444b5345550b51535e4988b98e35542e6988498a538d2f0b71a238c5552f2545ccf75043bc898ad0d115aa1832688aea4bc89ae6738b58598b75d463c2cc718b715aba8719734442222dd735ac871971c6ac8468aa97335513059b1644c1522d4458b5a165385550b1775accb1952cd73052952718b98e314e21656842ccb10b2b47196a32a68cb359d2f43c3dcac8a98528e21a25cd6b3542cc6586aab2ab853843d7332c2d4e34bc5e4c78b350cf1))
(br 97
(br 152
(k 7 10 0xb709b234b517316e5483a5571731d2ba8aa9732dc54cb3a362e69794a25e5cc29d1b16e3a56b05a8910a70d621ca95542ce43843ae687a222ae60cb5846b2216b4bc444599ceb98469f617555cb58baacaa0855ca53c4ad)
(br 117
(k 4 7 0x9785a9190a75551112f32c2325b92a2823ece9)
(k 8 15 0x18305a8f157c2d66a9572364ecafa32b38ab88d8b5232afa922fe5bc3862adbb232b58bfa76aa8464950971571aa4a96e2f2898b58b5aaa97855c3ed6716a438978d6254930af97f0d1a32b395535446459c78b2214eaa932ac8aa8baae65ac21e97ace888b395508d2824a8558a095529c778569733ed2f16716a16a878dd9e211159d912e6554bca262165046ecfb0b9b76789d252b262322be3ec8c9ee1f616b222b393b3dc15eaca1edd87d86a89794e15a77ace1f6aa82d56732c46d1f21c7486582dc87a3e4d865afe14e2aa65ace2ce46c978e93ec9711f17f6ec12aaab2e1d2bc89787d92a3a549068aaa2aa4684496a1d278ace5287d897a1e3a43a59311159c43d6b5cc1f6a48a4b2e5fc1129d96b0f75ed550abb068f8b592f5cc25c344fb15664422277a322365655f0d53c44450f2e6b3966bb844ca496a09946c44c2e56b03796b59c95355191413a4f9)))
(br 107
(k 6 11 0x1132d44c8af9191ce2d6254b30b508d1735047887496a5285553b2d657cb364cd50a515f0a559c2d6af8af9aab996a2e6a084aaaa39d0b0d521e21e748b31750b53a4eb27e5b8748b30e92dcf9)
(br 106
(k 8 15 0x12e46cb785056f55442cc195f59c57c464e755c0bdace77a32b5825c8791a11a738878a49ce5a850cb99ce4ec5ccb72d68c839d571593bc31e2ae97b62b9aaa0ef564ab9672be2beb59733c4a088788f94318170457d492d42d43ec8d6441a24682dccb2ae5a8971f6aa8aaa821667894ac9832c7d88f8fb26c7190f2d46bc2d4d12aeaa8aaa823c41a25d82b46896e7d8a08559a27788f87da764d87486891759c564fb0b99f65b8aaa822b259d0f32c0fb59c87157554ac84396e0b5464a0b1e16a859c64b84d8b59673ec3a42d5671e243ccb0b93bc2ac2865592e21c57cbb38c89167236292ab8b9ad62822928c9910e359cb992a2d63eca0a5e32e43caf860d67286c8955564b35dc5cc578b30aface12e59d192dcf908d1662861f6b394916b074a92afae65a8a19ce12a286ac860cb590eb3a325053f)
(k 7 13 0x13212eaca8616627e14346421d732cc5648d39c2cc4696a10e3dd55444528a19110e74fc2be39d11282598a50aaa224396e27e15625ea08b29f643d310a512f43c5bc16a98a1e5585ac689563162dc4396a15629c5a94aaaa222820438b9a5e5592ebb83c4ab2be504aa85bae65984b84bd5512f43c17743c713a4b50b9952468aaa8252a16658f9)))))
(br 70
(br 136
(br 140
(k 7 12 0x4ec45c1c4439a2af8b3b1e2beb98688b51961365b835835ace0d6554bf30d77030d6b2fe35ca1ab217ec1873a26758bb96b2be2d61262acd159d3f13b13b1575dc525832e66182fc4ed67554ab859d832eeac9651a31675555f18f2beb99a23065dcbd97317357d330b3b86554af87bae630c2ee618ab30a554bf5acb3)
(br 135
(k 7 14 0x4bc4bd6b18b2a61d66156b2fc16a32c998c31995aca51a32665985a8b3065ad6aab261964cc3bc69ad6bbace0b34bc5f9571676bc5555f5fc2fc659ad0bb94a30c30cb316b615675cc13332d2f0bb92e5f82e6594ab98697966266ac8c58cf9ae59c59962a485592f0c5a2e5ccbf0c34cc0a532c56ace1c930cbf5ac5acbb96f2e655c2b5652c531)
(k 8 12 0x4cd6f4c42dd731170d150cb9aca1a2ac8644d155c2868982fd312920b734421d6b0b72fc61ace2d659d135ccd30d704897e17e2cc5b9ae346658658b31566888b82ad9d3266885fad612e3442cd6b614d359c23c5985f85b8b52cda35255f059d774ec4ed7f2de2de1495bcbbb76a98d6ae62b217b564b79a10bf10b61459abe1126846155963cb568c5dc31e558d8854b425face15359c2f65faeec885a8e73dc6fc72461564d118f06899626c59cbf0bf38d771771b159cac869abe63d8545c059ace559960892d4d50ab30c0a71deb390e44cd30ac956166699a216618698830d675dc2a42a4a516727644b423acbf5ad55)))
(br 106
(br 170
(k 7 12 0x21cb704f294ac96b0af16a1562d65a8b994a4489d91b16755cd16c416ed8897b1e2d6186ac84490e3d85ccbba5e326b385fb22ab8b5a823085ac992b211b186d08f0ab22eec885f97316b30c5ab62448923164cc2fd6b1590c32363bc34497966b58b5887a5eb98b584c91b2d6a9acec2830c8916b2645acd10991a2b999ecc80d62c8ee3447785a9ae38c16e3447125c1c4cf0b726c0e21672764e8b590e10ebb8b2528972fc91)
(br 194
(k 7 13 0x18f1868c85dda13eca08d78d7b1ebf8d993b0d09f6c1817eb38b212621c5284896e7d8294fb1935051f0d32cd1b11b11b59d8f57c6444ecd1abe0b39f6af8c1a328dab2061abe13a2ccfb524ac88b89d96a3327d97321e3c4c198f59ca0a5e2be0d744cc58fb5cc724d89810ad1863ec2b42b4d3186af8cc9b1392b9b721f2306c7a321a6244f159d6b)
(k 8 13 0x910591225fcb59672e67c83ed81186306309120891855912f1675ac10e8cab21e27b9320d0b22345670f150c1123455f1e2a49411b10fb089644610ac8c28c84b9e11592bec89a20e2184449e2ce85acf70aba3eb98678f944c57c4fd6511363d7f0708892d4688529e225e59417e3dd5f5fc2cd6f3ec2dd73525cd1341434bd652ae14a5243ec3ecb759c14ab9852aceabbae28644c50d1f09facabf9496cc06b5cd1313f326078b62ce8ceb02bbace232a1ad63522268c91f19d5cc44d4363cad1cd2322e6352b399e6645ac59c63db1674e6aee50414ad98b76446c53f07da3e0991e2ceace2e61af795674642945bb22c08236af8b70b759cfb044abe464c31322326887d8d15cc3ecf152433a645670fb5244654356495)))
(br 86
(k 8 12 0x17350c524af9662862cd190bf1ee8f88d93f19e55c46c32c8d8e219e43a621f62ae33d1f0cf196988af95759c32c2d8789411c52f0cf1968594aeb8a48988a08fb5952f033d1f46ca48b357c4bcafafe1ce1c2b28cf50c50c525931495dc45c644c328298aaed988d9312fe55c22eaf8aba1e3c48cace2e62268ca86c7867867830d9b3ec1a6598cf27eaf8619e21bd1a92e63599e17e33ca50cb6150f59c1a6b9861829d2f22665867aae8785cccf19630d414c4226b98bbace8c859d1950d6b)
(br 206
(k 7 13 0x35c3dcb306191e9793a22e22e6783ec87a5e053aaa166b3a5eb5824ab27085498665846cc317608babe5551b25e5f90f1e2042d2f43c2162ad5545ccb0cb33c5f8ba528678b989508b8c355cbf067ae629c718bf13130d2f2a425c879550f93ec788e25b84a8658e34bc12a5b9864c85f8f705b99e19e528e11552ae6199604aaae5b87b850d5933d6b2643428c82fc4a98633d5546cd1)
(k 8 15 0x19e2d44bc5f9432aa25e5a96e16e43c7b87255559c30d130b718633cb532c5ac7d8c2abe2ce2cc57cb39f65294116716e8c832c614b595f2ee618b719e52aaa8d8b58b72542aa528619551732aa67a3612a14946cf7157236b396e0b73dc89a86688b10bf0b9a62c182d573232b38898558a95ac0cf2fc85ad63dc8994a658478a7167087b760a743d8f1551c6282c2a1654871852ae65b838cc297342c6796a65859ccb2ec2dc2e6679965fa5e0b599e6588c96ea1832ca50c29967085ccaf96a678244fb2821191c42ce5f8b2204b52dc1a67092a08f166af9412c461459d0b0b533d5546c5d1811670b70cf59cb9aae4bc39c2cccf50c46c59d19286ac92a0f11f69791b6141621664fc7c92a5b833c952beac83ed1b615490b70858cf18697830d2f2cca9030d2f2dd4909116b3455955499)))))
(br 86
(br 140
(k 7 14 0x2ca10eafaea44c63caface0875d4354bf0ba92a37e7b8bf59423ebfabe0c317e888598b763d670698778779666a830c699aa5faceb5aee1a950cbb8a1ade644b98c7aea10e2fd570f72265d55f059b26b58c78bba222765b85dcb319b276c7a8631e22e55b2618b5dc316675995956b09d98b59466d6b55d6705d4c7b8a59d575e4cf0fb0b75ac1c24459b0b75dc5dd6b0871f60b560469ad62fcd559d3f)
(br 160
(k 7 12 0x64d836145e55706e58535457cc31932ae67aea30619e0ba355850b75cd7509517e528e954c27ebaaca0cf1968d8c585dd1b64419e8d92f5cd6502d45490e3225949133c7384a8b999e7088f98618b10e2fc2e96e0975d44194a65aae0c597e678c35ad31)
(br 120
(k 7 13 0x1ce2942cc1c4b71a66a8b38a51730af59c2cd6b44cc316b2266580e29794a3063660fb47cb70cb63d5f0c307d94a8f9675cc45c52aa6171372b3ad60e2a49aac28748b305f8b3196166b58d335461ace17e166688d306aaea65885aae8f873a86bb83765ad6516e5e41c47494a2d6295531732d632c59d9b55cc315739d31)
(k 8 14 0x5dcb885f8d122643c5dc529313ecb9aca13339cb9aa619eaf845c5fabe4447148890b266878c98b713f16ee29f6b385ac5894e39c16b2dcd330c5e444ca985ba867390f10b22222287acec88b59f611f33c9fabe328ab897889aae226a9a622260d1645652aea1829c738af16b2fc2a4898bf0bba2254c85ace678b39131d2c78988cf17e5bae6698a197313f16eb3866c9faceb59f609fb8a19e2169fad619e5b8678245851126a88b9b1352b2a22b38499851a363c3466796e8f8d88d50ba1aa1aa2eb463a54957c59c1aa49861567444b30e90ab0bf25d6716731e598c786596e8faee1661964bc5ad57041a1662c2fd6b44421d8f59c5ad790cb47ccf08118f12f59c5d0e1152205950389c22045ad8f5953143cb5))))
(br 140
(k 8 14 0x618b58e132c7caea1ae2ae6987ca361a68885dcac9c2444cb1745247b85bace2ea6741a2a19ceac911265dd0af88bab22642e6af875aaa5b8b38af9862ce7ca36ba82eeb3bca16668c8baaa88b5a2b21572dc5fd110e750cb99d61573ac88abe222255670c334218675ad60e15acaf888ace9f8255670b711b2fd573e5c518f2b217eaf82ce4a89b30c254af099ab2658b71571330c35ac45d572245b93b08715625d672fd7716b061282ba8ab85ac68da116ebaaaa5f8558aa98530cbb89516e63d670af96730c332aaad68985a860c8930c4c85dcc28c2998aa9a2ac96604aae6af82d66897e2556706116a265594fc2cc44cc78ba96eaf8b9ad615e2dc1bcd759c2bebf96b09317b16ab58b759cbf3e4d5)
(br 170
(br 106
(k 7 13 0x16a504e97242d432cb711330c5592225e3a4ac84bb92068a1eb583897e2ce54c970971c2978b5afecc83a4a48df8d0ace4ecbf1c4708fb1564885a8ab18610f19959ca52b24ecbf225850708b5b324482fd6b3446646655f15f2d659da12b263d850d12820e9504ac8c2c99660e95046843444ec879125cce1382f08504e9141345c90ab0d12d42ce3897e0712fcb724577)
(k 8 15 0x30cb9a5e5ac5255902dc2ad2f2a4618bc9d134210f32c54b7270856549265dd1b9061996548978cc9a11bb564cb385ad0a912f0cb65c4d897ae685817e5487785faae389962642fd1b0ab97e5b98608932c388d1384a55d415932ce106106596e4bca905dcfb156658ac9a6708ba18605d43c4385f855d0f1c4c315611725d0b32c12261a361f630c1026197e5b94a3ba21c10f42c6194a97932ce8b985cd2f2ee0d3156dd99745c654224a51325a8879972e6b599617332cb70ab0b75cc4d9761525f8196bb8bd96f68dad0bf2945ecbb82a4bf19444b2a1596542fc8994ab58ba8caaee4d8a4ae661817759da12b2d68acb2a15630ca5345111950b50388912d443c244b532ca542ce9))
(k 8 16 0x16eb982dcd559c1126a975132444c32662226885ac615732beba8e90619a657d1110f10f2dc43d110d1186698e76446516b16b30c614d516716b2dc46ca99752861312dd5715316ec7855dcd4446a47c96716e2bd6b34d7311139c564bc94906a57525e372c2ace32a54d4914956459c445315adc90bf2ae14a658658bf0cb4c51114926432ce91853546143c3843ecd53065c4345531435659108d86aafe7d897b46097166d1a220b8b9ad19d22226043466a87d8b11d2255c5525730ba8d346c352ba9961f2748244126489a62fec093b614302c2b526a8bb97335227e688b344567052a363a40b76cc75dbf6143ec498b731ee69aa1cd3545b86ab0ad1a3eaf96a11b1770c1b0ac9abe19357c57c708a9986153332dc9aac2aea8f8528b71731ae3a45f8b998632d3155d41))))))
(br 206
(br 70
(br 170
(br 187
(k 8 16 0x3bc2445399615e2fcc98cf16e69ad61936851b2224e4356d081a28897ed8b5a17e2226554916b0bb3545b9110d52ae376b597ed8b3e0389860e24449c9965285f89116b45c2dc26c913ecd511b2221ce2fcd507129c9c9a27b82246899638c244ed8599863b6b58c7a2e5588594e1bb1125ccc30cb354fb0d109130c8b8a72fd2f0b38b71ce688e319334c444538ad9862228b97e0b71a28d8993ed9116b1aa3445ac990991aa7d8166b598618a354fb0cb45c4c8f622222e3eccb0fb2dc688488d1264a709d18a1aa4c8d134c68c59d174e559)
(br 143
(k 5 9 0x8d973354355530e8afe1aab99862be5cccf21651c3458f)
(br 77
(k 6 9 0xcc97e122665592f6236332bfb0aaf8ca8898d551c858ccabe63c2fea38c9abe67cc7999565731110f735454cbf1115656f)
(br 55
(k 7 12 0x1670ccb16b58464b317e1aa50ccf262b7838ccf5ec6657316b15966467d5f1995ec34d6f61444c5f9851851a162c67ace1d65fcab92f12f2225f9435bc564d78d599915332a32a9798f35ad88d8a22c288891b4c57373c0eb5bcbd96b4445ed390a518617ebda360cf5cc5ccb7b0a2e66147bad60eb2fc678f75ecb7061ade097ae65ac2cd67664244b5adec28578b30b32fccf355b9)
(br 44
(k 8 14 0x6590b085996998ad84e48d94a3158545c22e2fca512f2ccd516f1b115964c355955cc45ccaaf661859c62855966708d31852225ecc30c31a65b8332c995b32c599aa19962c354664c36143557b2fd6b0e11a614a2dcd51670e31730b9b32c299697a1e05babe598b998543c3bcc29a6618498294d52dc14a6aa5e2fe2d6c295f12f3acad9860c356d172fda3068917564898c28e8aa62feaf830cdfafed0897b2a42c614c9b1eb38558b318a30c6a90b16e39c698bf0915656f0979531b157ccd8ccab26182cd2f0b31968599b4cc724d15cdcf)
(k 7 13 0x31e17f4bc186688cb17634d670c32fc8916b2ceac8878d30bfab25fade1993a2b59ad32a3a2ac99b1b163d73091332186698e342c4e430d1b222097b1612f614d5664cf8c2887a16c98979112162dc6a98563d6b10b0cb17e22254912b7830d1315f2d6b382dd6b2fc85af6038986384859962d6888538711865b82fc710cb1f41e4b30bf1f630c8935416e3c83ca720c36147116b444c55cdb9))))))
(br 172
(k 8 14 0x186628999ce15b39cd51733ec1224e4c50c297e5285cd6b15b2ce998cc9f66aabe1572941962fc6194a88833c5f8c19662d6bbace2e65ac7dab66aa1e0bf56c2eea19a222e38c11b56d773442fd7f57c1772b6999ce68c56cca9a6b98ad89c9432fe5cdd116f6ec56cbb9732ccfb6444e4658b70b75cc59833c558b7264264b33445282dd7314a2bc294c31732cc2cc3b93216668859b461f6bb8a19366a9e21a35fc2eebf911236c18bb8cdace3465dd7f1d137226d7364c5cc2e65399616b33c2ccc346c3142ee528f288807d295831e4d511134414ea191109b3066a932e485dcc1b465acb38b5ae6ab85b8cb0ab9a230655c99354f10529960c3315110889664c832c9933c1e4164d114a5b9221962fc45cb708916b2951107d183654d51950e12225998a22250c6a8d196b55c9960519)
(br 194
(k 8 12 0x18144c8f8a38ddaee66cc1ab65bcb58889ad11b16b56c2fd1f60c18146d1f2d67b83ed1b08b8cb222c0afe5ad130d1983524cca5eaf8bd8998d32ce2ceb588985bace7dae62d61c21b15acd5196b391318f2a65dcb78b9ad697a1e17e226b5869869ad6b3844cb39f61f62e6cc97e45d1b02b599362b39734bd5f6e40a530d6710b57c2dd730d99aa60cad866c66da13556731ebf8196355676e46e5731735dd6b05bab69c9e21771996e56719616b0bf2eeb38afa2663cd55fc3445fcfb2d62bebd9770cf16eb987c8c31a15fcc799b59d1b0d12e61ee1663dcd117eaf8344f75ac2fc598b713b30d6744519)
(br 192
(k 8 15 0x1495dcad96b02dd5715743cc31a330622669ad6b988b9ce113306ad9f617311b60cfb2b60f93ed1322e5ad5f15b0b39322b67d9950899772ce69ad6b98e70c1aae19555d732b6196b3868d6744456c2eeadae62eeb3ad68784bc8d89b524b395b2ee2722dc6aa3e2b68b96b57de104c4c98b75ccb3852abe61856d5f45c47cad8adaee16e295673ed910618d524c4bc4bc56a62684b7089b3619e2dcad867aee2ce85ae6b582dccf12f0e2618978f711f59cd5294f103065ccfb46c45d7f57c2fe6191355c34689ad61730a750c8896b294f70ad0d522e30c1aaca95a528618d568414ac89a12dc30cd08bd9175dd1107cb465dd6b59d19)
(br 220
(k 7 12 0x1732322be46487996388a18389863ecd50f132a45c2366197e1aa7d95a1e222e3ecbf4e445c2e656cc315b45cad0988f27d8489aa15f45c87829c7906aaee7b8bf3eca513915a2ae5f92f2a4b70b990b33c3545b8e73ec524bd9911915dc3557330db30b99f62e615a5cd673c4196196bb85f8cb33d672261172fd5b43c16eb39934656b)
(k 8 15 0x2f6222c18295b1332b98c18ad97e4c4b7131286c787090b18317356c6c57f2ce6186a44fdb16cc56cb71e16645fca192f2b6c8835a35ae6b06d899923215f6c4ccb22888c8b1e6884c5832b6332c58c1b1e16e63d7f45dcf05250f17f57c222d6ae663db106885b9f62ae4bd0f1110c1ace52abed889794315f167222b99861f6688afa2eccbc21392ae2be979432e6d89e21f62ce5cd99464444ad8b38d10bf56db108c96e59cc7b2a31e56cc98e898f59d170ad96e59cfb645771a90b3a3243c33cf1654cc86a85bb2ac8830c2dd9946c60c57cc1afe6a9f68f83ec699bb59c43ccc86dc6ecd3785675cd6b))))))
(br 86
(br 140
(k 7 12 0x47c5adb91a331e0abb36c7ace1a2594ca9665ad751956045ac594528af98f14a8f85ed1f33d670b294a2ca6789b44d930b594354cc087b8bf57c2d66aace9f8294870a1b2a1756f56504ed576bcb394a23ec999e0baaa6678e74fd7919b0cf0a71a2438b701e565444529861561de618af0499f65b83c99e34cd559c1672dcb5aea2ca8885b96b5fcab865af25f832cb716744433c2dcc346c2ce6057317eb58a191b2d62fc2ce8d96b30dbf3dd77)
(br 120
(k 8 12 0x186205672b61772b64c8bca62ab840842c995dd6b16b2162dc39175069aaec08a210b24c4c4c304c9cec78618995ac4c4b706f23e372bb8a2b281965b8d342c314e71742e659cad84bd6710f2ae98aee0b3aaedc8458de898ab9366194a1361f68f8645652be5cd3f07db021662ae5f94a2ce644b70d163d7702fcb729449852b02ad859d771731735dd815ac2fc294d89b96cc3ec56d5f2dc6e4bbad62d64fd8f5d457c5ac5b89b0b31d2bbab60a531eaf856cfb2dca9a3e2b61a2afa920bdabe54cc799b1bc6046e56b5dd67614d5)
(br 200
(k 8 12 0xbb9672ca0e755c16e73ab659c3ec3146d594811791ce1ce8b834d6544445c7396e2e8ba96715f16743cc31f66a88b85cd0f2b6618619f621e1f66a8879861f6af8aa5285dcbf10b56c2ce4445e4cf31e51c5b9a6b985dd5b037b66b39653ec2b6b98adaca16ebc8264cf0de12f294c78ad9aa216888cb5dd670ad99e25e708c34c50f0f43ec42c59d0f15b3ecafb4610f10b4fd670c34c46f04c517186344dc9991bd650879810b73ed670d31f6a18738599f6ad8222adb3222e36e7dace1ce45c45d0f10f0872dcfb785655dc51)
(k 8 13 0x15b1aa0ba19e1a6619323265284589911f2ee594fb355731731365dce70bf16619e615132920a505996e294d53ec67a3eaf8bc95b11f1b42d6678ab8711666194a07e16e2cd770de1473ed1f3542ee5f86a8cf44c33cc0a625e432d4923e2ea1e0b396e6a8a717745c59c2955b2e610e409860d53ec56cc98b3aee4c50f5ac57c22e10e67b2a878c30444c343ca515b2ce7d82e9ce22e30c57c57d6b34c7381968bace30d0f0b5ab647c5ad673ecd5614102b29950fb17e33ca516b0b33ec1f6528c2833d672e6d8ad6388b396b63cd50c339d7517322e21e678e75e5b9))))
(br 140
(br 106
(k 8 13 0x14a25cd111e2642ec8908b9124daea0ef2762ec2ccd759c266559961961332cd672dc1ae3423465ad812cd671a1554342d79991a660d8530c790890970792cc0f2d18c21661de5fda3224c306bad64c81de43977184d10c99852ee3d9834cd5904f9863441e4cb0a526c5ac4cce715f15f59cb59862d6a3966898c28c28cc8615d42be7d9172d6c08604c3266ac912276332b588dabe09da92bb8d0ace2ee68d5f1832a657d751a31f22aabbad6618b38d0aaa8b85fd852ea2cebb9594cc7916f2ea0611ccbd99160c5acc2b321595dd57344bf)
(k 8 14 0x1a155c30ca517911755c5d0871ee2fd6b02ae73b1e54cbb96b1735643dcb750c6193234254c1d62fda35ac17568d6b2a6528baaee16b44cac8bf2f2ab825cb70ab9865297745c10eba8778b597521d77384cb05acb3b0a0f2bc8c29935d4a5052b0a1a159cc29663a843aee15f3ec5dcd12d62ee61859cacaee1ee61966708628bc9a62be5d455d7930c314bc8528d36145e5755acf946c39c998b98b9aa66196b0b3167605a10554b396b30c739661864db260e73453f1672262a630cd19961864d86196e1965d86197e2b2664d1294344266b9866d7559c2fcbf97322ec088d868ab2aab5a16e2aa17eac96730ca55dd11))
(br 170
(br 106
(k 8 12 0x54c3455f2f63323ed732ce03e9965b8899860c326c26ccb2ac61455cd125c24434626cdcb32c28c29d27d83448b96b13c488dcb325f94a1955cc55cbf06f15639c684bf4cc1ce999321956145bca3b427d8739a31a12fcac9a217e34c665b9061aae13269b42b596638234626c34d756845ac2fd756e4c884c86189b1ec748915645ac51dad6655b10f0ab91234cc30cb2ce8b834c6455730cbf0c316626c2dcd30892fc749913ec644d09c92b2688658af16e1865acbf24577)
(k 8 16 0xd31312dc614e71753845d0e10ba26442c738e1615a10e10e722e3845d56405f90234cc30d342da31ce30a2242dcfb2645cc2e65b9f67086590b0c539c1bcc317e26d330bbab215b5d4b7b4205ca362e8e16145d53109b262cca2e1961594e44e4e726434c5f8699ce2ad110d0a22709a2d684081ecab18a345110cb05d34d0b0889564c898867c878d35dcb797b2e688840a721731a2888a21a22249930c0d3174a91022e64c97717e0d3444ab9a2738618b984091f16b5dd672b265834c619122b2688acae68885cd932f69c84bd6b0c9ab2b996e70b2a099a162164ccb595621e2162ad850ab5dd171f66582dd172fc4bc8f86585c8910711e4b72765f859cbf0711e4890a71965589c89d8bf4445b9360ba92f32c2dc5dccb55c710892645cc4da22879861961774bc32cb743c5dcab3842228788895621e6189c861a224bcbf344a5))
(k 8 15 0x16b2b62ee2cea99573165ac2fd5b43c7395f16731e56ced864cadb927756b16b68ccaae60af967384fb12f39c1f632c8daea2e69c98614a63c4cc43cc3184d508dab621e2956745c5cc17ecc8d357c59c97864d672b66a86a9d25d50f5ac5bcad96b655850c322e56c45c2dd7334c45ce70659c22e65b9110b313356cc28598c35ccd543d592f20bbad616e444c30c35e4d303559b0b9a8e8f8b9aeead9f60758f95cd992b66a42d60fb3551f14acc85ad9956d850fb52406aa263789b0e10b70b751cd547cfb22ec0abe2e65ac1aa8991f57c0d55ad8556c39d571532be17eb593119956c54d493521c2bcaea87b9a1732b6204c31770f273856d731ce5484c4adae611e32cd13842e69985cc4d9867d8d117e528878c31732b67d9aa0444c31312dd7334c5ccad85cd5b2dc5cd673ec73b022ee50c3556707095b43c56cbb9ce9982e6619a6d18c0b2aac84c817595384528e75e591)))))
(br 214
(br 86
(br 178
(k 8 14 0x2c430d771ce4fc21c8c99e42c50c16ab395b22eaf857d1f2ee7d8bf92f43c1aabf8bba5e50cf105fd67354a1a32262a09263262ce4bd770bbae64645dd9165432243c59d195dd1708bb229f8878f14c459c98a82c7833c5053f47c2e68f8d31622be64446d195dc3168c95f2824e49799e2829face0fb5cc2ce678bb9ee8ca8623257c3ec60d1f25457d670c32fc6ec599751a959db910f2c45ccc19772fec8ab61415cc4bd0f3229896e3222ee64cadace3169882febb8c1a1ead85ba86738a190f66c654e68628d5b2ac8ae61831664d8cc9670896057746511)
(br 173
(k 8 14 0xcc8665cd2dc34c6e4fb21e3725a8cd8b33c54706aa3234e57c5a8d3b9a75c10e4cd1954c54db932a5bb5209cb2a3462896e37626c2fc9d98368c5dce74445fc3a5a351c16aa38b70d30d32dd731112fc13211257a2251c5b8b395f17e8d85baea8c86ed113265fcba9ce16e789862be0d527246cb3196a38e11832ee51c47cc193b28e5dc21ce91ec11f57cc317551cbb88c9c2599312dc51ce73ed8105cd77306788e71773ec3a46457f43c3528d8dcaea5fd5f1832722be8d81f6afb622cc3ed815d42d46185a9913725b9d2a385dd6708bb724885a9d260c2d4b98c334c6446457717b60ccd8599335cce744585)
(br 169
(k 7 12 0x9f993464b897718f05ba826a53f2e25dd730c9aea63c6457759c19559c63d435dc16eb9a7ec08a08c0ae698862c989411d2b98988c0897abe5cc4bd0f6cc1aa78b1e50463ca0b7221e88ace3261d2a086985b8174cb6c54121e3c57547d85)
(k 8 16 0x5dc2dc66d4731e1131f6c998346c25ce90b719628e61afec28c9b168f834659aea19e898bb8344d52dc2ea5b8a3b26598d191b33d1f5cc50c354af8a18d53c49313f18b3265ccf110b644b70d18b74bd4122232a19533c2166798636657cfb64c46478868cd51561964bca193933c34c465a32dcb51b10f2a32644b9a221e25b9863667daee2321e23068c96a2ee7d95f4fc30c78a62c08bb85dcc796a3c463c64ccf505b5171099885b46c9abe19e9fb520f14bcbb99b31e98aea15f2ee4ed7f1d23229c9411774bc3ec23e9c8e906f4bd4111b1414bd7317f236af96e15f3226985d5b943c34c65a821aa2c45590b3c44e4cf63c6e4c99b1045db963c645830c319662d7743d1161567))))
(br 170
(br 136
(k 7 11 0x2b62b60ce618e11aa2657708592f1471bb326bbb222ce28eb7b421362fcb9ae25a8bb92f1cd12f5cc29d975c45ecc9b2261b461435dc2b25c4891db061ab644b4225c34c5fa62baa2e2fe1366ac6acd10e7b565f9bb5dc5dc30d315cc5dc26d7108592f5c4315b95cd9317f3263444c4bfb2e3726f5bb5ec64c64d5b5bd95)
(k 8 15 0x17330a25ebb85dd2f64c34661afe23e2dcbb9d52e68d88b8bb9ce0870a945c348992dc10e22eac8ba346408a09772dce11770559c2ac9470bbab2232439322e221cb730ccb0b70cb6e46e4c310b068b42564c368c42d771a30d16845cdb92ee70a5e1412dc65cd08c9997504ac8adb722b6d198618630a5ba2e8daea19619621e3ec891ec6882247b26c5d4bf1430b70bf2257534c488bf8ba8ba9a64bcbf92e07daea3c8892363d8916145fc5fd5904cc7b565751596642ea5aa8e0cc9a15d47917e244b756c5fc2e6979992fe46c4f13311f18f6e599346ba8684c31335645d49514744ca184c8fb46c7b057cfb5d4a19a6599aa17e2ce65826c5d46f54cbf832cd117e4ed770bf1a21a2708c2986b392e12f59c17ed0abe326bb8bbb1e5985f8ba84b91f59d850c3166bb96e16e5dc1665b97e1a62fe4d9771a2acab69c82d45b8e2314e9))
(br 172
(k 7 13 0xbbab628668a223549787057b4e4c28345435fc64c42cd31335dc70439cc556c4bc69b0ab98d48999a364445d7f11b1aa3a585074b46b9abe2ce5dc3859106aacec28655112eaada1e3222ee8d86186b8c532c68c8ba86ba81c262b4613356c5ed77302c89754446145d4c31323445d53335519)
(br 173
(k 7 11 0x19117f684d50b5322322bf9473a41f6c8a720bf4445fce72be0b744451d935cc3264e4e72be2228c9860bb4446595f17f2365fa2e0b738a8d9430d517e17e5b9854e41aaa38b73a4fb60416ec283ec6043ed997141aa7da8e43c790e11a60f287a22e683026e55f2dc306d4a223026154709b0fb5dc62b425a868cd513330668cb708bb0622edc8d4b468887351f3461a32ddd757c43c5baee18a615a146575)
(k 8 14 0x7492f23628e6a8bf8c29732362ee2fed1996baa322721865ccbbaea16e0618e15057546d85064d852ccdf86157568cd547c22262818a87a222dc6ab222ee35217e5dd1757c50c45c2fed198688847dbf715190629a34457360431e8c88cabe6e5750c305fc97aeed09aa3a41d2c992f2fec78266d096a177684c7a32ba82fe8c9aa1913552f0fb3a416aaf8c7ae631e31e5ab72ba96e3069cb0a25e1961936e45d52f2dc0de4ba720cb42ce96154159c4642fc8f85d497ace87830c28eba96e3a51f272a08b3a260d09aa32c5baea8cb0a30239d430e91435dc392ba9954fc75ae64c553)))))
(br 140
(k 7 11 0x33dc555cbf0e28e2b626e4bcab62fe56d771431b956c294c9af227e14a2dd5b19ee28a48c89b9326372caaf2d9aa60cb19ebc95763d7505ddb3294dc8c18cf71450452b1e19e31e32663db954c5ed410a55dc6cccd941191282c7844d8f6e4d55d446c46ccd9411862823460f2c7b226a8c7aeebab2ab3817416e7b9675dd9905dd17664a08f215b445950e299e38a3caf22b618b326bc8bcab659db917950432633cb76a46bd8f5d565)
(br 135
(k 8 15 0xdcab65fc97aee18356c372ada26b5863cb58a550431e9788b8e121630c0f26a99eb5b72b38dc8dc8a998f0cf1956e56b59d571d2bc8ab89789794a2fec795759c3a451ce2af24455b6442b630c6a8b395b54c56d6b3c40cb186988cf2b664456db9292e28b399118b2d62d6b3a6228e3225bab62a6a4b2a1b118547c5ad671c4d50659b159c55d491b956cc894a3caea2ce60c306b3a6262c63d7f2920811627882dd83061aceb597f1e5a90b39312b67886a5670c3524c78f2262a0aea17e16b31e186c18f2abaf20cf18b2c462cb5aee47d4166565)
(k 8 16 0xb39b95d42d659c8716b6ed6509d2cec2834cb10bf971654d49750b398f5c4dc96b1b956d8535456cb3859d6b59456c529315d4c33c4262b29572b673838a336529862dc5dcd50d30c34bcbaa16b385b967177355430b7a26226ab8589532f2a19ce306306738baa8e14739d7717728e39ce2af2ad85e46156760c2dc4bda35c4a38295675dcfb6440cf38c1c6bab16ab8abade5ac7143558f0b727210e529bb32663d850a55e466cbcaae1312744c48719b10e528cdb7619ebc8678cb63d750978a533c33c25ca532d0b13f16633d6b59c2d62c58b13113f42c3525e4bab725ac5899e196bbaceb28c196506586e4d5614614bf54d7518b0cf0cc8c321633cd32c4748bf5e557010e8599630c2fccf1533557518b18633d39061a622f654ccf55d6747d41)))))))))
(br 106
(br 174
(br 170
(br 103
(k 8 16 0x31616eb982dd8544c56c56cd348431ab599d2d212a0d35ace11ee3cc6c5410166b58b773c8f91a21599615670f72d60d3234778f759d970708b55ac508b7334122698508234b505d284cb0c696a6b9ee1ee46cab99a448878ab1ce15e1e6b396a16a11a659ee6885186999f2ceb586348b39c6685ac50b460de5a86c4b5634428499115dc254484b92dc684bb91b16e669ee5f8518bdaae12134c51890aae499470d30b39a6bb95f2ae5b82e4d30369a648a220b38fa8895e32e51c17ec6abe16abb862d5f2e651d1346ce3)
(br 173
(k 8 13 0x1691676146144e59533a3626485b8ceb56bf85b8e946c6ece08748d367417eceb5a0af7059519d0d30e32bd670b53a417ec58af655b144417e578718b71ce9c85fb3a1ce30c2fd110e32dc30d9d34c19a69aae46da15dc6145dd951774442221a671aee33ec2b4266465d1b54c19d336d89950e71d26b466ccd6657f2da0fab0a654e91a1335772f6a38bf857a1e087912658b33343465f86ad6732e66d8510f5fcb985ccbfb3a089335950bf1ab1cf62c674d2aeef4995615b13a42dc62c16ec5b62749f613a1a11bf6ad852fe62d210bf75c6c417ed0a42668618bf59c5cc684bf33234d9f3bd6b)
(br 89
(k 8 15 0x6898f17eb5873d5f1e65c43cd571971a22fc90ade17e34479ad6c589d9111b12feaf8bf95f2f6a38afb420ccabe3cc6987995eb38d5999342274ef17e48413a6fd990b384c97e368fb02fcaf7a4b56c4e95ac08d0b534ce11c63cc1e43682e96a74874a26d8b1ec28236ca8b99e6b396b17f1975accd226b482365fce31bb3cc15edd9c26685ad8d33a6542143c86ed6b0bf38c1ce2fdbb4ec6d04a9a62bc2551b335b116b274634635c932a6754909db6211b1b46689d6744ed396b455c362c59735fd713a45cc62cbd9ab0af2d46849d44415ec79ad08895ec69a14e4bf8e18fb2e62fd6b0b58b513a8882bd6b6ec0f288b3a5a45b8c593b16e9c9a616e126578579e615677a36b38648d0b1631634d571570c90cd2fce90ef34d6b1572d65c57b48577)
(br 180
(k 8 15 0x1c61a138c8dace0e344cd31332ce5a8899732bc324508d097f09b4cc26caf2d4f71772e633abd8c5b3e2ee67cb517363c0ef46d7731e15e79ace1925dc51cbb96a11b5dd675fc3dcbf25c0f31c6c787787195ebbace1c612a6485fcb51764d8d10e319263cb93dc2d4899672365acd311b2fc6d1131460c916ab686585a9775fc4ecbb18b2ddaf3dc59c4fa362362765b45b5773dcbf0bf17f38d990bb99638c3dcb586d2fcd30bf2fe16a7b9f61ee709122ee1deb5863c63d6b68cbb9ee3cccd)
(k 8 13 0x2ac334d31f60f246c879c61a65fcab97e0bf09f06d2d4d309f46db113a74834cd7bc2316d08d0a361c60c3524bf236dd8c5afe0d31962fd111d211f1d25a85a95628d1b11b335b10d097e0fe2fccb5ac2ac2acb71b12fc47c2dccb0bb38da108d13a13a6588534d393dc1e6b393b2a60d8ace8dabe23633e9caf61b13dcd9afe1995fd470ebae60d8b3a7997f59d8f05b8af38c1b442cd315e1c68d85b93a2ae46c5cc38d1b5fd713a446cd0888b622221968daa6356196a998b4e4bf8bfa8e1c63bd3b3dc16e9c869aae316bfa4217e3ccd08b98718cb2168898b6c415f6c4e323e15677a3616e31ad68e0b0a111635b1090b16d08b9b1e9c86498f5fd675dc97)))))
(br 173
(br 180
(k 7 14 0x2fe69c34cbf9a718b0af0cc962c5afe2fe62b065b8e0b4230a2bc6647dafe30669a8e306648c58d39af2fe2fd8311307d30a5895e30a5a8306518c197ed1839d33316588488b12bc1cec290a335990bf18539ccea7e2da2dac08598d3adac5857885b16c2866b3a69a220cd3846983e4d760c346cc97e3ec18a60da318e18362ce096215e34ccd3bd6b15302c53f17e5fce309f3bd83226376614858c959d1b)
(br 135
(k 8 12 0x2da2dac182ccef5dda133a6a40e93429cb4a6a585139177614c584e5b160c2da615a519b684615a95ac6ecb58e6b3ac08d287cad6bf95e0e92bc508cd9cd0c92bd9d2da2da5fda51a56145fc2fe74ad62fec2b521212eed2813ae6b3ac1b42de88898b1f50bf2ae335cd5dc7357f0ddad61815adcd0dd983285570af39a39a5887497e8886ed6d2d6334c902c5117357f66c1a35ace28c97d435a60d110cf9833bc6785f89f3e47dad6e6ae632e5dc7498b07d55cce85b96b0af28417e2dd832342fccd24419a5bafe2d61d2bb9851571855ad830bf30616eb5afe0c960cb59c516b51d9d275a566439a59da10bb9260e721cc955c5dcc18b69962eeab98151c5dcab8abb162aeb996e08b32422dcd0ad2d459d852e688859c8f1f618b15e508c08d2b0a2b4b5192748d08c53162bcef5acd3)
(k 8 14 0x2d621c2263a56b2742362fe4e42fc8fb325bb065dc1af714cb93960da103bc8fb3268447d1b60d470bf27e5bc3a57f0c70c72fc0e92749f5bd130d093acfad6d288d8e92d6648718a49d21421dece8c513f1de74ad61663bc3bc60d4922c3a4c316a88844c6293e2d669cbf96e5dcfb1b13026642fd0b19917f6545dd9d2dcd485084e99960c669de3523a462aa61d21d2c0877890afed4ad616e7d82925baee66c27e5bb0654ce33257305b82d58318327ee68598c90bf2dc50aee88ae60c75fc2dd73694e7)))
(br 164
(br 175
(k 8 16 0x73aee68434ce30bf1a67c85ecf71b334666c605ab332bb8f95fc38c6057f324316d093f7142d45dce31f218d5dce29855fdb117f2f62fec5b4e1ce3166985b9595fc38cbf9922fed2b3a1f2664598598f95fc9f9853a42cc7b8c299e2ce9f8b38628498f75b58b0f717e2d57b17b61438c5f8cdb0ac1b4233a3029f8b9b0a16a2ccd4afeac859c1f6b9b56c687db161f6bd83e5732d43e4274bf18b19d3e4e360c2d43dda7614b7060ce30e36053f3251b19d068c791a52d5c919b6657f1832e61d259b622f662c38cbdaced08c69831b105bb62c6ae62e6c2a7e2ce62c2fd6f05b96a5b4335a5332b985aaf6122664d8b0a678bf8bf9d22e62fe16ac1b1630a5b4ce9d25f8bface17e3245fcb51d26585f86f19a17e7b8379a62bce35dd11)
(k 6 11 0xbf8b38c1aae5fc1ce9f89f8c585bb5e2cce760c16e468b68668c3734d302458539cca94215a166738d8b0a5aaee888c2ab206c4f346c46d99302c18ab8ef0e35fc9faee0d8a22bb9121ce1de5fc9f9575dcb332573))
(br 143
(k 8 18 0x2ce12ec284687b98508d8f313f335cd1a769459b1e0893a4b71bc2345b98618530c5b942b987482e67b96d16d55d770f761467abe5f83565b85b8d8b0a4babe4fc7982b28d8d89850cb2b2bfaeeaf93f3dcb50b38344f75fd770ce9d946c2d5570b75fc2365d8ab0bf9862fce91de448abada0579e65585fcf71533a4bb0b39e62a674a369f85dcb39e659ae664851c5ccc585fa1632d773a45dd7f43c60c19d3a4c781368d8e957c3dcaf3165baee4fd7316727e1ee4e577342b6851c59d39704d4863d670ab60cef05a8d88c1abe4ba367bb0a31a59cc185ed47306095754d4b422f6b3b0a15e15e1b48da7eb98192bb9a159c33d8562cf350460cbf80ab3dcc1ae662d5f15f0b73dd7f0b9a36b3aee30659cb31734fcfb)
(br 179
(br 160
(k 7 14 0x62c5eda92da352c78e78d88c785f855aee30dbb684678de24c2742fd832ee3526c58f2dd850cf17b6855718b31e68467b3a0c92ccf30558559a631c618fb10f2da62cc798535c57cb317e7c8778c35dc9f83688992a37a5ec25436b0a448879a230a1c287b2e2b4b98bf33d6b)
(br 180
(k 7 13 0x6f463db10ddada5ecc1b5a2f6d087b91719b316c786658b5dc33266d8560d7f0d095e34c34d851770cb34d9d057b3a19d2cc568cb34ce118327677813b3259d68c30c5bb760bf0e4a7664b3a33a65aee7ba220b73421af2dc63abe7d8ce85b9c63bcd315915a3144ec63b3a5f8ce86b55f71457cb70ef17e38aafb42b682dcddaee65c5dda117b1de428c73246b435e718f767438c779a6c78afb0a8d85ccc90c92b4f3)
(k 8 14 0x216678bb93f0a133d8b30a16619e5095e31416e09fb623bd8b5dc196bb95e13f764c51776bd9d3246c4615c1185604615a92d42ac5b97716b17722ebf93f66c2febb9927d866da10559de2fe71aee06f4d75ad9d1a9314f918f3062162ee33d6b31eb98685c116b674d48b68f96642ae7199e2d66658566ca105696b5dc3e5a93422ee73cb5b0a31e5acd0ada5a81c6cd9735dcc943c634c08b598d18118d2b4b54fc6345aaee0c6ad635e509f22220b7744a13469f8d982ddd114288aee2ee2fc4fc0cb5ddd1224f716605d96e34d7738cc96742d646c508698cd0509f61665fa3671834c2ed1b0b3334e33259d68431a9f9770bb867b42508b50b716a7c97e1f2234d1177342604c9067977332888c78c1b422eecda362eebf9c6b680bf5ada133c2dcb58c78b7342ce8378b72d4f9192d48d08d88f74443dcd99423628d97f6155f)))
(k 8 15 0xb726c0d32b5472be17f5bc674bfabe4d8af9627b8c197f17f236af9c628e5ac5ad5f15f5a4b30bf95318331e7bad20d69eeb4abe4486ec31ce75a428eb495346cab96b6841a22fd411a638c0a166d1b0bf5ad5f19d39ccf19b0bf54cab85a828cc31a52dc284af16a878ab0ce98b504bf0748a117ea09a6b5830d9b16a0d15fc5f8c68d11ab2fd9f0d717ecbad65bcfb0af2365fd690c599b46c3ec3165ab1ebf8d486a49f0bf3dda316ab5abe7c85fccfad662c54ce31ce0e30a11c68dabe142b58e733c46c34c2be748c51f609f28cd730c28c3149f31c3142be4f8de5f850956b588d86b8a117eb599e07b97e2d4698c75ac438b599e2e80d760c7b99f19eb595773455c3dc67ad6116c7b160b51eeb596d0d8ad63e8b5b3a09f62c508fb46c5ec2ad6b5fd5f04eb3e63c2d6ceabe9987d8bf314b73e573))))))
(br 182
(br 181
(br 124
(br 140
(k 6 14 0x57c598bf15f33e618bb0bf60c519670bf5d41cb166cc9a12ea3799a19a5789f9990d0b32d18af0518b32745f85999a2bc224bb69c316378ba861abe4e8ba95e4f8f2594d7)
(k 8 16 0x50a2604f9a6598d70b51b916e8d83c98614a67c27c618b546d5b1a334e31c5aae65f867823c6a4a12d4d30b52cc61423cd330c558d3827c27ca122c558c33dcbf44d5f02d4b718527d5f03b96e2ec63ae60af93a898b99a528cd70790c327430c91061922af8adae62e6468b52fcfb18502d463912ad91e0792ec5b822446b72694a30b71125082748909d284c335c1d2334ba9aeb981122b6b996e6b84788b34c678ab1732bc2ac3723c8ab15e3e98e04e96e6985798e5a8469a21460f21ec9d30d130a31f634434aad9161a222c6789f5cc5a84e9865fa1e07933e2bc30d7535c59c30a7d85a8b734c6384795f30ce90a396e0791124e986142579ae1ae16e35ca10a133c6385095eb98af9660a516e488af1562d4d111b2e630c5797e2ce63d6544d41))
(br 104
(k 7 11 0x1551f643c8c84298e21e2acaf1412aa488ad9a51a119614acc97b46416732ca55549d1a90a30b32b6898b391319d2b4af724166439c90af2be325a11a92b57527e27e5f9e22ce5dc35cf116716a5dcfb0b3abe5cc4ec618935dc5b97e28217eaa95f1e244812236aaa2ce2cea09551225a8b39e26793f3dc1e2cd867a3227e3bcab1935ccf3)
(br 184
(k 6 10 0x2be17eaa8cb95f0879de3c4a50898f157ca095a22665c34e6aca5724cfae6c983dcdfabe2823c4cdacec28cf8554bf185504789ee2aa798ef0f15cccf0cf97e5cd3f)
(br 194
(k 8 13 0xc59deba8788879d20f17046e4cc8c33a46786b8f11a659abe07493a5283dd99244fb44c694ba8d082b4d3356899753c42be3828793a04e942af8d30bbae665c56a1edc8dc9e217332e8787050f0a3b7ed4b362ea6e46a58157cb51e90d49812d49d694e956c5fc3365a85a9993526e4c799b3dd5f18f1995dc66c1bd09334cb52b5b93a50f1971bd382d59a15043bcbd81124e9de618b51f68c846463da932edc82eaafb52e88dca826842b59b3c567)
(k 8 15 0x10f078b1ab383dc79089089912599e2d083c45a8fb167504ad2e6c982b4f717e3bc2fcf11935cccf19f1a134ac587795f0e91ab2d50f1f61d26945a97e1a678b02ad865cb9aee32ec9843caf91b2fc32e87829445a1e5f8d33bc35c2ea3350f3bc698668e92fd731672ea32e749f6ad8598b11750619122fd6709d03eaced082f6b3b425cccd2cc372ba84e9a51a62bc66b16ad8b3b2677a320b14642be6490f1555cc7d9770c90cb3165f8fb0a528e0c7324ad43c18e2bd971ae3925fae617ed284e9d15555b3a47b88a1732fccf6643ec788464fb0baa322fc7b8455cc192284698fb3a55f6653f)))))
(br 153
(br 173
(k 7 9 0x22221e3367385ba7250c50da11a52e63c59d5dc15a878e70b72227485a5116746a4cc85f99f16e718d7863a1e7785a51116e13ad0828c6d324e75d5530325ad64c0b16a57534244cd11110e74e45d5a166466ccf9936155f)
(br 180
(k 8 14 0xef11960cce99b32e62c7057f1b4684c78ceaa6688bf8778e763ccdb0a18f1676e456b0a07196ad08b1201324c283bd8f6e46b5d51b433a0e3295a107d324850c931e6f4d696a68aea15a2fc5d4e30ab1ce15634273873b5aba9a227651cef08cb5a7986f58f1bb51d852bc15e5288516223456838c8517e28e57d130b34bca19ce0e744c43d6717e50c91052a5e2b4fb0b3b1e065b1e6ed7554cef0ef12259cf36640bfb36376ce8b3b0665dad1b45fc898ad1de0da4d8cb63c376889430a35fc5fc451a51a55fc2fcbfb76196c79225d5990b3b761f666d7f6142feaf8c91e22fc2e62eaaf96a3ec2dcbf0b52c4a50cb22250c97344f7)
(k 8 14 0x57ce30a08c91e25f8f30cb3dc2fcaf9190bf43ce359ca18718a497e1c61ee27671abe3c432c5fa8215e2fc78a323ed670d7993464af8216d5b421c632d8f175444444c7b26b3b0a4b8718ba97e332af83dcbf068abe718f117550438c38d99464464fb59c1de38c88999464694685753323320f76857573c97abe2322321a1465996bc789410c78505d3685756e567614392a4822659dab634555bd15f356d2ae22bec0866cafb02ba859d193365cc1c63cc77b1eaa839674996af8af9f6cc8b38e58ccabe67ce31ab3c477b42c994a2ea1f6898e085cd9963c65c979ad226b8aaa60c6a4e799961428e7387dabe3bc51caf9e2d08baaee08b1d22be3c5850bb9262dc7897e464970a095f3a4ad064d0f60c60da12ee5046855f30c16e569f615a16e9d8ab12e718ef59cb3)))
(br 125
(br 163
(k 8 19 0x16e0f10ad6656944c3e55f07cae634e66cb4b0a1696b42ccb4b0a3e5830b919238c19b605cd16a3c41de439422e58509d16a7c8324a30ef21c6449d3455b07c95527428c69cc880ee4f8f2285cd1a25546493a2b55b6641668faf6ba8c18b489b2944b93f1855d4bb9ee302173336c28f90b9b520c2c88b9b3216a3223695a38d5b5d4665553a407185a95ac09976b4356d6b225ec6b4c185d5a75cc274bab36226d2b0a01c6df9d2e79a764439a3365093abab3222668ab607196aad9f2226376ba8bf9eeb4a722b616e71818ec19d266d5f1ae2be3065ecd1ad27ba362ee5a52f)
(br 208
(k 7 14 0x3bc7baee1ab6bc7b861b36c1847c7786189745d7b5d5670b70b75dc18560c9745c1b44e8d130c39c61b36ad8c18d591330c66cc19ee1930a5344ccb3e30c7c8c199f186c2aeaaf830a344618e3346bb838d832dc66c5a58345d6711756c13662c60cbf2942442d460c4994a5f8a096e71abe8d83dd5f0c98b357d5511b4fc2363bca305b9a346cb512e3064eace9784bd6717f0559464bc7b8b734446c9b5dd43)
(br 226
(k 8 15 0x1ad34a25e4ec5d44e91b57cb30518c195f2745683c96a3446d56c4ec97a7e2ea07d5d4569664fc5d49f9912745d460457c60cafab6645932d23693f6b40fa10a36966a481164fd7f25e5989d5c4c91671674ec979f2063ab62b62c87cad2c185a456b066885a8ad1e2316ad8569a2b2868abe09d2cd4902b47913a59ae25b864c8b897aceb899b27660c6ac9f8c0a3639a326b988d8c9ae2718daaf89d859d9160c4e5650f757c4fd710adb225a5753443c41e40afb923e87793a3cb4a634bab260d11c6c99222be39ac9b02a485c567167236c185fa762ce979753e4a5)
(k 7 12 0x2ca2362d27b9a21a2ad8ad9a72eec2834d5b2365a4a09770c18f2b29f21652ce61450cb3aee3c8d29652ce5aae2236614529771f2a4859dad1731753c5490a52e61d2afae22be295810d31bd295e90850ad28c4eb321495fc979431495d42b42ec7b94a25e5d459ca5215995dc4ecaf9654fc644ba82eef48dad68528af90accad233205293acc9830c31b457cbb9a2ba94356cc9))))
(br 139
(br 113
(br 102
(k 7 11 0x4fcb4b3e2d288888888ad25684fcab146648508b30d32c46485f83c8d643ca518f14217e6495acc825e55d5567c9fae217e17eaa8d315566c554c90c5aee64c9fabea480cf2d5a12be14a5faaa5051b1712fe60cad8adb325ed47)
(br 90
(k 8 15 0x1412d215aaf9a21420f762c9b3e4b88afaea2aa57d490ad181524524971691ee6897132413f0da5247c8d2ae2e2828cd73259f14319b2be978bf9433dc66c504f9292ba835956e585fc8b15f3dcba8aaa924b8af8afaaa5051b2944fc5fcf70f94bcb88518ab14a2cd7505183c99f26c6f13f1ee5d43c94a1462945f92e368b89412be0d71e4528da8d84fc54d2f1932ea2cd5f2fee5822c4d8f214a648458e21163e4a167c61442c6b2442ee57d552828d85f864aea1927b92e2eb420bfa2662cc9abe19319b62d7515ab392f07c9161f2baaae46c2e2aaa86c782ea8799b28c5fc56cc199b5d51317f3dd47)
(br 72
(k 7 14 0xbf0a32861462ad2f0ab146bf80d65f8ba52b4209f9ce5d8ab9a62e41acab0a146c59c8d85d32655c5554325c1ee5594ac78879852be2feb48d114a568698b3b0a06d236d6ad20451743e85095acc8aa8bf5251115f2aa236a096e17f55547)
(k 8 16 0xb11692aa889470b916e2fc50421cc90d72aa5245994a03591b29439cb112ecc8fa27e614b90379361624b85c8ab10e6481ac970d767c3e91b2946d0c91851f21551bd492944bc6493646976336232156aa9411b4324b89ce13f5c4bf3320da39d8503697e7c8c286d43c2eeaaa9251828c7384babe2fc31e5d81f5671bd0f1855046d2b40452248712e2c459c284a1ae25c82c4286589724b8da0da2369f93616717e4b88895646850cb9136569a63c83085d5692364fc6d3322aab8856d3f236689491550973245f9ee0b91e45c4c90452e2aa827ee592f5a48d9391b4344368cf87b92e1b4c911b5c47d0b90c921e6891a5d84fc3697218b2e44686d25c4d8a134c85))))
(br 123
(k 7 13 0x9c8c599b5fc8dabe1462dcc587c96946c2dd7f376236336d1855b7623628cbfaf61a146cbb0ab376c594a2ee2eeba992b397e18514154d671a35a466d7b05f8ab57c5a4c962c12eb48698ab12e57c2eaa995f2fc890c5b1e54c65d772e25285f8b39a267aaa65862c9c8344a56756918f3165ec59c6155f295750a38cdabeb4afe1675042fecd98b57cf90baace67a261550d15a5532ce5fc1ce888cb5dd43)
(br 121
(k 6 11 0x1430b359c6b8d09192ce2ceb48b8866aeeaa94a09b1a2aa8d305886b19aa19e215e555671555a459d1963c0af25cbf9661665dcb48aa9692ed4302ec8725ccb09d15e28c669ae64947)
(k 8 14 0x6b8aaa8644ccb8a195a614226598d709b50c28cbb98356c67cbf11315750cad1bc07950ccf18303cabe2b58b1ab176a196619e48850826cbb2c42cca31692b46649156c64cbb98318b57c344ccab64e8478bb98f50c2eac1966286bf92e88856815aa193613a28cd70a32fd3f056c7960c85842cad2ae50c60cafab6e596609b146ad826d5b176a192e6482eea48d15d43455b28609fafed6859d432ae65d7116761414614a43aea4fcd1684286d085930a5246896e2d21920c95d4d105f942325716845fd3f0592e2344b70bf9572865993f2b43222ced0aea15e336baa921a29f8bd98b5c4a57140972eeaa99b08933d430ad59c0b72248b18b2864d9aec7866cab2fe5ec5d468ab6a39e216719b54c66d7f0cd0bb5d55f46459c59cc343c28c274ad9865fcbf11951cf9))))
(br 160
(br 124
(k 6 9 0x46c44d7505fa2631a372c58ddb42baaa61d262c2dce313935c226baaa6c79650bab4217b1bcc31a11865285d96e0d767d8f59c2ea6ac9b0c7a2665c59a365ed47)
(k 8 20 0x2362f63c8bd95318b59c93059ce32e425e2f68d9c63c8ef1e22ce7494a1a959c54cb39d22ce978979c622638d1b63c1c68d9771915ccbda8e2a65dcd3823e48aa61e2ba9670e312297b420ef2bed381aed0a36dd819b44cc18c6a3607917426c6593aa9bf24e478b723a660cb3ba21c63c5a11b95a5750ba9c6978e881d28dabee096764d8f08dad20e3684c8aea19b5d55f51d850b728e34a69cc7a5e3161720da3c93f46dc50d703caa68f847ce95cc236afa2611357ce30a9992798748e359d9318333e44c615673c57111912f59c2ee9c93f2d2685bb1e669cce87992f0e359d9317b18b19659c798124389c60e3685672d5c92723c4b4aea16763c39d2f0f105796a6782d436967685695d42be789668982dd3b0bf1dea9877b1e1ae38c55a8e0e344c5fabe16a38d6946cd1))
(br 209
(br 97
(k 8 15 0x3a4524f716727660c694c88f10e918acc8cca923dcbaaee57cb499215519e43c64cb39e2b88f91ad5a42feb48cf66c1f2baab60a519e7887bad256c35aad9d2afb8a05ed671672eaad9733bc2b63dd752925faee2e659c3bd6960c3dd7117118356caa9d288864c1af17ebba32bd8bba364bc5fc2fd7766d670f31e2ab835eba9831752fcef1e2ad8bf8f125e1f2ba8275753dd5f6845a43dd5f21e2262ae66a322d2322d687b9a22eeb899911b68555089afe788668649553a47891b56d47)
(br 90
(br 163
(k 6 13 0xd7afe55c5fc8f9e68c819e6ba32cd88c9a656c1b573069aae8789f8f73c42e234d5734217165c38d7b46c6b47888db42bfaaa1ee1ab4e4e934e55d5f)
(k 8 17 0x10f07bae2bb93f2b65a43a45fce330617738c60cf962c60cbb9922e62e6aaae21775548ca92f4855d491935c55f04bca50718f267aaa43c7889f8baab62721c697b160a50936b4e90e92e66a549113344524498a4a16718748859c6b8b26276126295ab5fc7babe2be5bc5d55b0a50d15a4cf292cd82ce68ad212623668ab65c4a4b0621e5ccb49f2e285fcba84ba7e788af825d0b396ba97f38c30662cd3abe7b866cf12aa3068c9e615f085abee59c643d2f0b70e35dc5dc7b8b39e6aa8d313f2ee5fd6946da119f35a5c46889715543c7883e5572768c87bad212e1e2568979932ea718879a20459e268a322ea2ea68ad22327cace17f38c9c819e899a2336c2aea191614b893f3a42d2bf9ee1c659cf957c2ce3e51946c57cc98f91e24fcba9695cd8f))
(k 6 10 0xad8d09771921263247993aaa85fad216e24c648e357c28c598f31de0c73bc3ccd71f24e83e49d2fd19051ca338c4e93b1de878518f70f72b44ecbf0568f722cb727e1922be568c88ad63c325a15d4f1)))
(br 78
(k 7 13 0x1ee11156caf8970a395b644b339c2b65ec54cc795f19139d750e75fc59c779e6e4877967166f0879873af612e5ec529de1662ce7797515b55c63cf3645994641667385f9ee14a778644cc9ceadaaa1553164ecef2260a316673ab63e50f)
(k 8 18 0xa18b30af11625c3dda91c433ca18af8752ccb50f75a433219c850cf0e31a1292738f372439d9922c2944289711314621c33c21c97214e70973bc7c95e2aa15e63cb54e45548c8439922d4610b50b116a12e7795e0e321e2d438cc9214214e75d5690558529165185286f10e578a3861ab611652a26788588a316a9f84b8e73dc7d15f1e243c06b644a52d256851aaa488464b52d215628e3bc28ce72141bc9b2bc644b485f8c89ce2be5a96908731eaa95e9c8aa9223c443c1e6529472d443c738b55543cc58ad22d21e65aa323922eab49923221ce899e225e1e26497e4585aa7e17f1362fd5f2aa5a430cf13dc6d06b1761460b339c851221c62b67396a146799161ce2fcb49ee0b32b6899e24fc8d))))))))
(br 102
(br 160
(br 179
(k 7 14 0x27e5dcc992a12a0b7664e15d4b485dcbd9992e61a62d6678b5aee3265dca55949f92a0719567085accf1df08965c8caee10f1427094acc8cca7e2f6d0aea193594595773aa2f6385750d58f75dcc9b822ca9f8da27e6641926ec7092aba8f35a59d17b0bf165166358c3674b983763588c986ce830cb5b3a5f831e5acb3675735d4f91a90c91f571)
(k 8 15 0x8f851cb588c94a6787191f64d990cf0cf1e664c05599ecc8a56bc322a9a7ebaa3e4649506b8e929571074831e5acd7136cea32ba8c7aca7c83e4cc8fa284674d70f7332e0ad20ef23ebb9a311b326c896b11b31abd8c99775cc1a15ad8d0c7b26b98c9af6173634b58da09509522450b1a6542e447c8911f11f26c5f8ef11b65c9506d5cd9d5ddc115318f5cc336b995f64c64d6b0ce99ebdb321120f26bc44b4a09d4bcab84eb4a1536bccb973664a15c5550e487791b64433d9925433c44ae218d3322f66651b254b89661731735ad9319e5a5131530c6b32aaa321ae464f916547d8b))
(br 153
(k 8 15 0x14304ab5a655671ad5541664a88c9f2cead26342ee166b492aac8ac977524564b88b9a921495ccaf8b58b5ae6aa8879555c4b31f256c2e60ab38474aaa306a4966286525770ef1d2b895b1f24eb9e2921555c4b39490aaae259cac9495cc524b8aee52846487ace15aaf8b99a118d5ac2fed69931c93a571554342b38b3aee19d57cbbae6ac9662ce57cf90bb97b5655b6ac0ceacebf84d8bf2e265cc784489b17ebfaaa1835c5735a47c9ee1f21af59d6907084a8e122471a1e2fd5b1930bf1f2306325ad5a4adae635239aad86e5672b65a59d57c2b65a4708bf25454d490895c5551530bb84f9565cc2555f2cc32ca11492b4e10cfa2e2ce5fd5f2ee5cce30b99f2c181951ed0f1af1bc5faa65acef46575)
(br 139
(br 170
(k 7 13 0x2fe15eb5971684286679a619eba8d789b316798b58f32ea665690d313617e78aee044996bb8b58c319e5f8c58bf32eb49ee196286332b59472cce10c8b565d414a5ac2cd75186359473855b02fd7f5dc5dc5dd8f2d23245fcbb9711ee52b3e1995fd4709516963ca382c84a8f2528b484d895684524b894a16aa39122925c4a1192ba851ccf2b60b333d7746ce3)
(k 8 15 0x193644bbaceb28a19915c41ac594ad19b17eb3afe11626c6493f524186baab62ce11156da905face3c4325cd352ba97111b33a56cbab221932ee718f92b6c58d48e31f217538c78ab65c57f11105f84d96a7c8e11e2c68b382d4a5594166c6afe718e68699c6b8a92af8708b31932ee6845c599029599674c8aea718b29753e4332568788cc9c61c256aeaada1e2224bc6b57f2ea32e38c2fc6b0bf30c3847995ace85fc1c2e699d5d54718617538c7895aad834c34da567c568718f12cc2b4c950d6902e5695fc50c3322cd5b0d350d6915b2fe659c216e13ac796b14a15b23c31ea196b09556caf8c32cc2d2508ad32ce15d42865fd690358c795a4a843a920d66b4a4966ba9e22f654cab95f1435a45242ea6796959cbfb3e1995fd4738d19))
(br 181
(br 140
(k 7 10 0x11e0a5554cb08f2b5990c3254306ad98b28615f30d670aab1a2beceae6598bf9731672e6ba84a99917556c34d771c118d665a15547045d5553163166984a9997742fecc973675693bc166698ad0ef116634952ea788186ceaea1a35a4b998d35cf9)
(k 8 16 0x1653e433c734f95c41e2e0887b3233a090b3a1a62bd993bc74ae6306af8b99e2ac8748e10b53e478aeaad816e8789f9e2ad95f5fc67431ad48bab3aaf827e6983bd770ef1ee9f99227e704f16747c85945a9663e5a95cc1e2e0830cef1e2ce8619f287ace15e316708f90d37041a63e4704c797f3dd7344d690332cead2568b48b50f732478ae6a18ba8c583bc6585b9c2b9b2618b2ea4f8e156d990778f30a132d9917e908cc8f48e11ee4a87b97eb4830d691de2fc2cc3bccb0f7332b48cc99eb985f87b9ded0ae221e34c34ccc8e08599c221665b2612abb8778799963847bad21962fe3bcb34857304a9ae3c4878d32240f75a4c319956cbb97ece8b98166bbb624a834d7748417e4a9216842fd9963555))
(br 97
(br 202
(k 7 14 0xadb065fcbd875d5b5dc709671f2ba8b88baa921495d5193c42cc7ca1e3223323e55b0798f759c59cf9675690a48f12ea448a494a157292bb9661662eeb38a3ab211926c59cf12943c47791f33d9304aace664b8ad216617eb39f215e5243ba748d31f23848caea29278ab6b985983b8a107896656c678fa2eea4ae64643cc7b9121665f82e2a39e24bc7ba2617f1665bc51c78ae6c98789491eebb897ad21d23c55b26d55)
(br 216
(k 8 15 0xb89655cc5d45cc7ca26af8bb97346432c748d30bbae6649751e21535d5195242cc3dd135a41c234222406f6bc6995f254e11928c8f15d45fc674ee8ef232232708f15d5730735af0e1675751995fd6956c5dcb48c895b06d0d322459aee3e42bc3847c8f36647bad2d6819216678b26b28afafe1de2d2156b99661125f8cb5dc3248791917e5cd91674177465dd0b315a1c26449514a17e2ccc9675751731e2234b4ae20fa244c88f10952341e2d09121a12cc5cc59aee648678b31f28cb1ab38d085cc4dae2c99770b8b2eba85c5932fecc8b895f2de5cc67864cbfae617ec8ab60d21b56907d17e2cc26c891d217e5a4ba92a245776b451c07ba3eddb22bb8af97715f51cd0afe2a62a6bb8448e156c224a55d428ebf9930f75dd736742a6d085f8a9b4219626c5996e2364884d8448fa64aee08926ca563555)
(k 8 12 0x5fc47d5f0f95c45cd590f11732ee5d51919932631abf869ae26755f5240cea32cc9755fd691831195d4c881668caeaaf85cc57c789195dd9d0c9a32c6ab21e21e23e8ad5c41f2ce9991ee34d6959c06bcb325477a32ba8f103a5756a41e2bab3a645731cd33a44469ad2ad8bf8a386651957c5657309b14a1ab6b4529995cd7164c5ecb993b5a41732cc891754644ec9791b2fccf0ceb56326698b8a3612a524b8aea17f236b89692eae6aee15f34266cbbaea342ab91b56d55)))
(k 8 13 0x15b1192e67c9495d4292af95914959cb9b1a2ce57cb99495c41195248d9731f2c68a48e697357d750b98e359d711f42861a65d55b1755cdcd5a417322d710ab9435c4b49a63dc1cd32e55da15c51b07b8bb98f38c6c4e9292d69715d463cc995904491b1b446d496858d5544845cd711f21e2a49192d21f243ca48b89492421f2b4ae61f28c8a4973224524524908f95cc56d0f2d21f28c8fae68e48892d21a63dca108d8b359cb8866d932a6b995b1ab1a63dd77524524192c9947292598b899e56cb4b5a1472cc67a42aab2a2e65245255f16764456cd49492e2ba82cc5c478a7e33cadae643c3c519654644a19111ad2bee09715a4ad))))))
(br 198
(br 70
(br 170
(br 103
(k 6 12 0x621b12d61885c9a6c28e49a20f76bc69a9230a25468a7266445c3422ce8bb5e5058511b1393dcac941344345991995248506d29205f1b4389492fc5ac1ee5647146cd124416b22c7b9a21ee5acbf1a638d21)
(br 89
(k 7 13 0x779465cc5fc970cc90a45cb58c3085504af0778fb22e5ac6890a8d84296f2e60c5a2e5ac8559c909a60b3b565cc6bcaf6145ccb39a630a12f614e346c57c3cc73916688578d3236a496a0ac8f6226699910b2505850891b41c23bc495245ec61567077b0ab597366430cb5a421ce564908bf3449d)
(k 8 16 0x36273c644d10d112f38d1b12a4841424289d0a11212e47b0cc9961862d4d11420ab18645c9d9533dc7797e488b388d8dc9eeaf8b7b422e6c7b5e2be4bc44d6b0979ee2d68d8ef1044a9915044ec35e35ec78cdb32688cd98b45c196c7a663ed67088abe2bed999b0f763c2dc97a821a290ae60f757cacaf64b83dcb50b70f64e94115966469912c28614e31de2722726881c46897e284913dc32c55c244f72fc9d15e2543bc57a921a60492d4f7045cf71f6c28d12924e9120af3bc1225f9ee90838cb91172fc5fca096a34a274fb09b1de04489145cf738c3dcbf12f11b6b4699f636816e63c912827b838c9d8b72827b8c964446d590c92fc504ab93a6883dcb51171f63449d03889b3dc5f8389a642c915244a817f244f7344698e30f330d2125d77)))
(br 164
(k 8 12 0x578cf30a34c25eb39772de1e266d653ec16a484789a22e213f60d6768c344618b394a2864fcc911b54c66557654998b39f6b98d88c183e8ad59cb28c1aae5a8c2b32068b3ab38ac89260430c8baae1a259cb9b324e8579e28c87b97f0d30e30cf3dc69897a7e5a87b8c33c5a306c4b53dc46c910f71ce1f24893a1ee1ee4eb324845fcf134464cc595716746c0b338c5fb1616ebfb663321a24e83e967245110c99ce3dc719928b83dc9f96a1834bc9d09f8a54bc9117f6646989f9ab1a6c985f8f716e39a21c910f72751b3ed5f)
(br 161
(k 6 10 0x2eeb58b59a64cc594ab8b29a2564b993339c2dc6786bcd1336458af1a65ccf11ad1a266455d594645c446c3c57727eb296b177564fb)
(br 179
(br 194
(k 8 14 0x16b12f0e35fcb586dd6b2427b8e110b6c55f1770f710e2cc6849d57ccd9f63421f6e78d3362664b5a1e1662bc294c7834ce34446187ba661d96c4c78f90c79ee34cb50b33856b57c1c966469ad626657cb596e332cd9590b5abed09f6186266778d798322c6bcc182acef275ab0c326645caf1110e15acd30778f92759943db906accdb427d8d8871a2e10e2cc4e9f61835fcf757d910b72fe2d633c5b832d6b63c910fb1735ad8319b37a37ac78d799133621e3bdab60c294679ee1ae284679224587d96b0fb2ccd30cb1172d622e59b0634caf3c46bc6c4bf96b2365a84b82fdb146c2ec5aa7ec185d8af6642fe7096b0d1186778cc9e64e84596b3c519)
(k 7 15 0xaf21e1a25a89123212255cf10379f22ee1c63dc46cfb192688cb9995c490b2235e3e50f0599a21a2d49e21f28cbca2be43c8c84587bb0655c3c4d89912b242833cf12444e9a2322368b98878f15dc3c4cf48413a7d9193e59d0b50f73c422ece96b0d364c67a42242b895a07b9924646d0b308919e698bb9ee1735acaf3c495))
(k 7 13 0xe36c51b222c28a08cf54c0fb57cf75ac33cb588dabec98a0813a3dcd75ac2d47da36af9f28988d8d3332ab8ce9930674f72b2bb8dfaf65c43dd732dec28c285ccb8a828daa6326aba3e119644b29731195ac6c40fb306e787da36c2a3e1ee90817e8db0a8c88cb323064bc908bf1ee7cabe1a266444cf955d7f)))))
(br 62
(br 159
(k 6 10 0x2ce5a9a238c68c21459d9516768cc90ce992b5ae60bba2ea198b2fe32ab99ce2be5ac57d7316b1aeb38b9a3e7d8508b75041c6ba868d835640bb274fb1832d5670ef5ad19)
(br 124
(k 6 8 0xb288c86bad61424654104eabe7d8604604f744cb55cc07bb52af96a16e0d7274a13ec2d44ea32b382cc2748d9f6af846d6746549)
(br 187
(br 164
(k 7 11 0x3c48c8344f11de3ec5aaaaba8648b50b5464550689193bc7d87783457f2e63bcb31f67393a0e7554665190b75cc57ce911f2e62765989b196788345553bcaf04b89b08b92125c9109b1964485a8915cd550648cb554f109b11732d5f0893ecf7)
(k 8 14 0x54ccc9575cc5059d08d85b9ee55d736441ad1de9783ed7521c644d689128c6d1c10f31cedd85797538c0ef46dc165cb992a11b55c392a09575d4ac9a208927638c6d0e32540b754cb5a821f69d8ce9226885b8e3282b99ee0f33262dcd11de2e66bcb31c690aaa021c55ca33444aaeaaa85658f1652b2555ad332bfa321925ac998f10e70ab9ce38d1764413a8b834599594b5959464604ac971165664b59f605d4c8b5e55dbf3441ee718af0e346d172d611b244fb555430d1071abe7d8778e31a27050f0cc9813246c4878fb70573173057ab268857b8278838cd10d109125e719f61c6878294ac9f6cb8e09e216a3c475cfb192b9b221121ee688659de11b1eed88fb5cc1a26582ac973bc3dc4e9f6488489c138d550cf09d3bc2744b9f60852d677b32332718f146567))
(br 103
(k 7 13 0x21e18f50573055ae6048956778f734412ea09c62e6878a4942aa850cd12e62ea5ec5d517554a09ce46438c38c588da15950c50cab9c62e68d8719732aaba9a20af9a257973524554344b5a322ea465490a52d6b985cd7515eb39e6292554b9831eaa8c7ace1555d55f6bca0849922689ee5a85d48917352422cac8c78438951c5751ee688ac96b1672b25acaf0b329263d75464f1)
(k 8 14 0xbf91b1c65a8b39650524e096a16a619d2af85aad6b98e094924213a2bc344b51213bdaf09755d550cb0b595e778779550ef5cc9d0af38d0f0e323e16aaaa8210a2924e8e0859ce95c4a496a7d859c27d1330c778b9895292186688b59de2925695e0c3484b88a09a2ba9e22de5cc63d6711311335e578fb1e2af8af96760c59c3bc57ae6b58d68ac8acaaa306b39a25c45acaaa42de85255f2e65ac15e438b70c357cb598f59dab1711496e4af8b59495cc63cb5aaa2bec8983282ba859cb5a321e65a8d7aaa57c7d94146c2b2c896715739c16a2bd670b552416b2bcd13c55f28216f55c13a778c19e61e6c791759c3c47d8c3292af8b38ef5ad190d10f111b38d5f0d1aeaab8ac98f2beb3862ce735e5056f1191de2b2484d15ad55684b3)))))
(br 86
(br 159
(k 6 10 0x3457332450d910c9167244fb0b8b2223eb986c5851a26447dace1c62beb986495f59d492d461466575316595410fb0fb1deb38688b552519)
(br 103
(k 6 11 0x5095f045ce359c50a1e0e30b31c6af8689eeb394311b09134c63cf70712dc3dd6b5cc2be7b8af95e34d492d40a138d135041b4344f30f352519)
(br 187
(k 7 13 0xba96e64c788c5a1e34e294504c29210f1344b711b3255f2ae46417eaf96b2ae12157c7d96547d7f0b28aba2ec89731f654c5cd6b50c05b96a3c595266b985ba321a21a2bf8d896a0cb62c71a2eafa9212143cc88d309d09d5cc6450f3243ae488489427d86985ad8543cc8868abe11157d4906046d1a2b58c93ecb50489a619263cb59ee1eee086595e788274b711f3cc4ecef1e209d254d346567)
(k 8 14 0xf1484464c79952be322b8ace2be19239c6996a2e6788afa32a4822e4a9713c4a48789a21929081c45d2d44bd415942d46f49d55c1e2464dc878abe15e69aceb5832287a4224459ca483444a8e2578a4aea7894a0b5282b98788c78ba94a2dd4147c1661665aa922922ea3dcf12945042d42cd412dc3c45d5412951f0a496a8883c4d1175236a091363d5f0f10fb2be18643c2fc78a2e10e3c4fb14252bae0b32d487a2217321666cf10f122e878af8599e25ab1eb387d8af90f0b3057966748389222be699e22be34cb559c3c5415ad85))))
(br 170
(br 187
(k 7 13 0x704d688b859d17685490abb42504c89a21420fb3a4bf16b22e504af095166618509411924d8a085faae2ccd10a094228210e295570a53dcd11413a43172464425e21e2dce96145f85fb82a08d11842ce5ac32c5ada5342a0b0a22ed687b8e13441c2345671ce3bc5f834cc30cb5042fca09a27bb829c83ec1428f84a9493ecf707da926585a9d24482b25594a6885acf714a3bcbf2441d24c9950f31de6186489134521)
(k 8 17 0x5d4bf9730c9abe1de5ccafaea5fdb317f68422e5b8fb59c5ec68d7f13359d5917f1415cc45d67242c783dc2d4d719926ca08fb0891ae708cc97e05b97e17e618b596a2d67d9ee488cc9de13343c244b596a2d67d9413a5850fb159664614915243a4c9a422be5ac4887b991504724c89211573cd933442fe1a22fd6b2de59c196559e612270b0a1a21f6c28bf3bda1294286282c5ade5d4b3855ad6232344e10a1aea4b8b597f2be5bcc30d146c5acef1590bdaea46cbf8bd986af877b1e1c163c63d415cc392664e90ab2e6708bf8b39c22fc7d9861a6664749deb5b0a0f332a30ab596a1de998fb16b2b261863d8512a7254116b1c27042247092a9c8359a21863452164cb3))
(br 194
(k 8 13 0x13b5fd1918333219635c2dd730b996e684fb5d431635c504e919305f94ad99f6236c7ae68985fd591c93325657503025a94a7d8c9a8274825d7b23616abf87d86191b6fca53dd1f57c5fc2dc5648d85b8c5a2e392d1a5e1ee3a4acafe5a89797f11b0f7684fb28446ccca32afa920e91a9244ba87496e1dd6cd995042e67b8f944c2d54954c2ea709591de0d73e42d4e91f6465135ac0f92fd5f12f16e66c5ad5f3ec1861867cad687835e9ca1e9985b8d31a95ac5ac5acd366c2d6358f91b93027093b1d219b5ac166b5a365d4d357c1c2b58e943cb50529753d27d8384fb6859118331e5ac6745aca10618d75ac1a6b5b42cc9c20d35ac2ccc33bc2d669b0231e45c16677ad6604f346567)
(br 74
(k 7 15 0xb75242dd730998c35cc2cc2dc773ec16730c3ed733e44b93f2fca107dabe3442ee5b8d1342b395964411763d671a155c5cc73abe2e6b58bf83cc77b422dd6715f524ab96b0ab9a24cd595dc5ac7d8689de9f8b382cce12be55cb9b02524f94645cc1f677a322e61de8ca7e648c99993224fd41)
(k 8 15 0xab8fb50caf816e9faa616e1aea99f218f3021f2c9a264843dc8fae2afae63324fc50d590bf3e51907385baa6b987145cce911368427ed1ab25a8598f911b0875ccfb0fb30c3ec892855f0bf91357cba9772b28ca922be15750c7db221a21eed48385913ec3bd0f59c08d9f617ebf87cb46e682dcf96a41125a9a2afa92f289a064a92192b3abe2ce8782bea49927d8cc9211a23e57314306845b9f67cace1f29081cd57d812fe5ecba96f2ee7d87c986a49420f945c688bfabe2ee0f944cd1abea48dc89d9831c2a48cc9a13e45247cb021c960caf8c1aee2eecc98f3456706057318159cf95ac39268ab28c8232b588cb1e7c9935059d)))))))
(br 206
(br 70
(br 144
(k 7 12 0x56d730979deaa8ad9e228e166649e616f55416eb38bd999555850ab0f121e2b2b98bd8915545549d25d770f30aa93a738c19e2598778bf0e343c78ab6688645670b31c633cc2aaa1e263d6515556ca3a2e1b92860cb43c18a619a61a65fab67784e8af1a63443dc30c7797e6785f966aa8aa9e61a23366ac69ab61a6599e23e56b)
(br 120
(k 8 14 0x2ac6ac6996630256459cf715b2ce2ce5983b89b22c2dcf77a426c112b5966698ca8458f72b616eb48d37a4ad1411775acaf08b13f1ee3d89f8b32b6c188b9a62bdad25459cc18910a314a5a4f7047c912dc9fab2119594192528cf1692cc244c1b22b38c1ab2146ad916688ac84fd815bc5fd5f0f75ec2b6cd95f07db9a4cd595dc244c19a22ae565950bfb9a654f08bfb62b2a9213f0cb1664fd672b24bc970ab16e2b49f9221664bc7996b1492b6d38ad91327c5ac5ad591af2822cc79acede8ac83c9132ce5b99645811f57cc796e1a2ac85bace1d159cc35fc59d6b3dc2dc196b3a822e6464569415ac504991590b359c4656b2b66195e23e44c32d6734d85)
(br 78
(br 172
(k 6 11 0x52848b0a077966c29c21733bc2d6878699c21c28cb0a2bea49861662ae3099903097e232554ab3bc21e5f9226886b856d0f2e677a6605fb464cc6156b57c17e1ed85332aa8b59a67b85dcbf8bbab6689951335cce7)
(k 8 17 0x2eed2afe2b647cbfabe2beb788da3230651cafae654c44c0d743c77b061de5fab6b587444bc43cdbad6dcb32119186e4b42b383e5572b61ce22e7c8f7186af86995f232b585fc2367bb0a3e4524c1a5eaf8afade1f2b59f62be0dab982fdad46456cb591961435cb58bf0b73ecf918411351d1906d32451c649f60bf57c7d8c1a321a6c2ad64cb022922d6525a52320f92448cb520bbb9a232b7b92d09a22d659c1136158107db022fcf91a2b98b3a1eca88f9673321e615f665735ad410d6ae62b67d9956440910c2785770e756d91157122645a10b598f59c978778d156d99191193665ad16f2f6a48e48e7869b9207b16b34c796ada12822be1ee3bc3bd2f5ad99059dc91c93dca50a56649161555))
(br 60
(br 124
(k 7 12 0x57cc794744d732921f6b788cad617634c664dca1e2d634cbf56c1e68c85db3e22e8d84ba821f615e6e56b0b75057359c2fc11b2ed5f3ec1667dae62e6878c19130bf16b385671572ce43a321492b67db4ac088c88c95e3dc2ce8ca2e34c46459ad62b645cbf16750569)
(br 164
(k 7 12 0x1672b25944c9c630c798b797b0c35dc2b2999de19e22ebb9eeaa8c097b2de27eb28ccaee2aa7b9f62aa22e3ed7734c2b27d96539c2a62dcbb0b734c2ec5b8a511b2ccfb08916e27e7d87d9927b8599172645ecbf97730d5f)
(br 194
(br 74
(k 7 11 0x15523e5f8e716b34c3dc555a55042ec43c5faaa22e698738b99693dd130898b597e6855550443c698b5a823cd6705ba828f8e204f9ee35cc31ce1c65b8738b391f3dcbb0c31762e45b9a62d85acbf1731762362ed553ec738aaa1e1c639d5f11b1596656908daaa47c89a820b746c46ce134cb3)
(br 44
(k 6 12 0xbb43c5791938c4bc294f72fc4bce71e605797e5288c9e61c2599861ee22669861a1e14a30cbf2323cd6b18315b2bc0ab1ec59976b38438c19672cca315534d17017e978b35ccbbaaa2265cd6b12f59c5cd691693cd41)
(k 8 16 0xafb42183564899535cc1eec791728e1e66ed6b05f9ee2bc3dcd7b761ee44cb59a6d887bab21b138cc7aa62d61eeb78b79a6d0aaa1ce0c334c738d09f6ac913061a365acbf56c44c5acaca3255499051cc79a12a6236af889ad6d8aaa5a5410384b31bc6e43ec8caee2aa1bcd36c43dc9916b50435e8c9413cd6710f15f28e7d94147c04f27cbf0c516b3425c9a60bf59caa94a167226388a0919133555a12bc0244bf13638aaa59cf72dc464295411f68f857d1f08b22e1a65ddb11f647c5ad412b2aa8acab611f11e7b84b9f65bb4a11713e186559a629450447c8714a1860e343ca50f31ec712bc136528c198a51b761962dc34d6b07995e3dd330cb2d66ec5ba2ec78a08d30af3842bce30ac9a64b83bd411c6518f32cc31)))
(br 214
(k 7 12 0x4489b17e1932feac99115b60464469aaa7d82fd672e6322aa8aa9672ca7db6215b2cec096916916934d5545c2aad58f74cc324465912aa1eeac9320e20e22fd691173243ec3ecf716560c9f96915513322417e998c95a59928c1f42cd771861f630c430e71433ec9b1e61ee8f97611739c23e59a1e166665552bc5cc51c618b3a2e8d94334c95)
(k 8 14 0x16ebb88bab63cc564e708f9833ec5d8bf05dd833ed731555051b1550e7167167644fb0fb35eaa8aa967505773dc1e65d84d8e71922fcf70f750569059ace5a45a5412b62ee505552bc3221eebbaaa56c64cbb844aaab38c89432d6186112b5ab618656ca99675cd81177112112adab215b2e6b594116b16b50d175a4d30b309b16b2b2594b36f49f8ad96705b9363d8a09c62b65f826cef2ce1de5f8f31c6598b3a32b484d8a31864488b8ab0af11738c598b99ae2d677a1e21e56caa9172fc2fc8795530c3cc718999de16559caf17e8c85dd672d2a094a376324d28b5ad21f6c881f6b2bc25045047d98f6446fc6fd775a425c314bd94634c6f1e6b3899a862d21ee3cd6b31eaa82cea08c32251f25599)))))
(br 72
(k 8 17 0x2947981dca517ecc8cf1133e44bc5fa7e2821f27d87197e8d86282fca52b62c8ad8b599e0b2529a252410f2b4a50f333c8b08b3e4344a0a7e10e2cedd8b9a822ee38d5517e8d9460618ad28c4391343c7387c97e14a2b6aa8acad221e39caa9136145a4aa8bf1b4a48f94cc30ab38659855547ca8257823650468ad2744710888f35a5bb31e2ee7d80d72fc59cfb614a516b33d130fb50c5640fb614a557c664b99675051f099ad26646acbd830cbf282528e4b4a1a52fc6b8976c417e52b322d617e61ad2c2824c9d97e30c07146d8525cb49a21a267aaa19e34616e68abe3ed4911311b2825a4b59672fcf93dc44cb383dc614ef1e6b591626421c7b8bf2266187b91317ea48a1889a827c8ad9810872d6c285f96b4fca48f93ecd3)
(k 7 15 0x578ab9a230ad48708b92e62ce5cdb934a2d68c96513f1ee688345655240b22647b876cf72e468b0aaa868868aaa56cb9b22d88166c88c25241eebb949342d68f978417eb58fb1675044c85cca52b62b6b5aaa09b2ec314a314a2b6aa9a22d6345591f20c538426c4b8a33443dc990699422e83ec739a25ad5961599185071b321672e58545c6b533045d67464699f20c918a2ec5fb326883bd6750569))))))
(br 78
(br 170
(br 173
(k 7 13 0x5cc65cb988bb0a3320b7224b9a66748b59732fc68a1e32404c9d2ccad66982dce9342644488a38df8cb97f7456b35acc9f61a22ee3ec698bf30c34c7d8879a2a38bfa761a612a4846e5995cc3327d8d315e30d8506590e27c90852b3230cbf0cb3456b3bc17e998aba2e0bf55cd1133244e7)
(br 187
(k 7 17 0x1127b88ca926584897e156598698bf26c2ccf309b3bcc3079b424c8a48ba8449a6342488e9614fb08799637ea18879f616632d671572fd1701c25989b1de3d8449a661899564244f087b88911b6bda11a155c1de558e7564d107b97e3466fc2fc910ef1ceab9a20891a2f49ad3821a65f9f6c884a9a10b33d21ce3ddc114ae486892261541)
(k 8 16 0xfb1e4184d10749f6a487d9222e623277859c89a322ad3309b09b3bcc32821e66887795f3ed9910f0e11ee3bcab0991ec32c45c9b1de1e63bd1921e2321ae8785b9363d8f21860f27797e1961533dc3dd6b2765f870a1e4880f23db420915ad993ec1963dc5fb32a083725f88b0de878664793ec4c9413a431ea98baabe2b2cc8d59c93323eca0ae61413dc74af62b22b2ccace2ce32ab9a424b85bcbab4210f1ed591a62442be2be5fcb98c35ac5cc7b97e5285f89992e3455916b16e7a5476648961459cc787856f62c25468ad632e63c68aea1a29085d56b0c3564978979c239c266ac8385d137eb5b322b2664f32821591736e5990bf5ac664fb28274832d6b2ce2b2b98b5af690b0a1a17242e64cd5970468430dc96b41d299899186725850d09f6a48518e4a5e688d989995f1a2ac873a821863bd6b0748ef1ce999412d6c78af9732f65ad476641a23e89b0ef30d2164cb3)))
(br 172
(k 7 11 0x3245dc294c968d732be2e630a3bc70afe2eea4a321a6ad8878b9859d731cebb877ab66483222cd832ae30825c798c23bda3464d10c90f72b65f8598a115b2fc242ad852b2664ae60649d22fd5b0d118e2fcef0779123256743c0d330677b0a3843cc614bb8c268a32b58ad82857339c1d224430adc873ae6142bbb32332d2ab60c2b7accace8785dcc2ae630a60d8146533)
(br 186
(br 173
(k 7 12 0x2d66980f9665d151cd48d0b727d8cc8cc84a9c2e883e4cca663ec8bb728783e46653322e87828e77986698c29493322d6dc9a13eca10d10d13327db220c8a8e684fb1b94cc664d139c0d11a330cef5cc196b58e743caf8a382b47b39cfb1210bf0955ccfb3a4c9)
(k 8 14 0xca889a8214730a89863dc923222651c44d6b66451c5bb52604f957c1668caaeb981816148c9b93ec68abe2bec88cc9931b304b95f38547615412ae8f8ab88b8b58f91a2a9a32a1826666d531996e519524326648619336e41a62666fd996e434c748d13255f0649a2c886a45ec50bc21773dcc957c16f3e5e166c34268b227d84cce12de1f22dedc94216b3e41f2e49216e5a10cb2ee648cab228783dda10389f21973e4b996b31e7b8124cb9733e4569c2342eab926140b9b6e785b331e5acf71dd3cc57cb597316b614c788fb265dc224ad3859950450463cb59123021e45dcb58c2166372c2a82141664c8b1e3c2d08519a2708cd9a12ee332c7857ad6798df9a11333ccc78665b95acef46567))
(br 192
(k 8 16 0x6940ef56cb38f2618a1059d173dc56d6b1333a42d6e68a134d5f16717ec8859cca8a55cc6555b02ce52b323063a55b242b9ad617e8b9921673ccbb8b58644d7aee35ed0aced1879855c6f1e6b59320bf2d67c857ce12eeb38f345c44c15f2d6599c235e77ace2fd3346457c45d772e656ce71771a1464c188c87b8e9232c281867c96e183735a11cd2942fd1913f3254911f1ee5dc2949f8f92fc6b8c759d5f2861195dc4fc4bdad324d98192d69857344ccf957c236bbb0651d7315f3424fcbbade0c957cb99a52325dd6b0b59d228e13eb5a260bf46d830910d1a36c18638bf9ce89b9a0b98bf1b4e93245dcb98b99122fd9156cfb)
(k 8 14 0x54cc1889ad6b9b321472d6ccabe15f5dcb7a920c9a2647c8dabe0fb2365b9a156c2be7d97312f43d67030c224ef6650f0c357c664d30cca1e33264cfb56c3064cc3e513664242dbab6b9ad6dc890857da15245ac3327d9333a457cb7a9221e22e5cc2b63e56b43d9959db92842fe372b59a907d94a2dcbfa92af82dc5f90f44c2d646c509f628e69868a1ec18e70993a55b6941e6b3857c0c743cf91ee3cd675ad9919947d4106657f57c2e689ad611717f3eda10a52fecc8504186708ef0ef3cdd16656b59d19)))))
(br 144
(k 7 11 0xc083bd6b594b330a1e22ea594d199217f3c46e4ef5ac16e789a2ad85945956b56c1925ad755cc2d678b0216b56d8566c0c93bd5b117022c6d30d5b3c42ea789a2c8828e45d5b1b954d752e62ee605670ad9a22ce8baca6140cb3c427c6edb93bd5b5ad0f)
(br 120
(k 8 15 0x1bd14a362645930a0852b22bb8505672cd750b9aca2eab3a7e0b344cc88b5aeaad8295733363062447babe50418e89ad6146adb0a08b12e2ee57ace24459d3f0971227b889a82b48ad96911f2b6c28af9670c956c56dd11675041a65041ccbd966b38b5ab60f35051f61456c47c2ce7b8af295b15943dc306ad852ace7d8adad6c083dd671a61a659d131813d2a1ad23884fca515756c5cc47d5f2d63561668991f5042dcb5ab6c28bb95b6443ec52889ad6c087b844c7134d697049515f2ee0d7bd2bbace16669827cd5ad60c36b4c956c13eb5a7e3222266985fa7e2ce50cf75a41ee4fcd117725e7d84d86894a8b8b391f27ea087997718e34d6b5942948f84fc730c32244fca50b35ecc78b59eeb38618b594aadb0a368464d119b45c6c4dc88b8d127e6cc22e30cc717e52b36ba8d8abe0a52326195f60429445d5f61549)
(br 60
(k 8 14 0x998c91f62a616944464b76ad830cc90f30f33dd6930231ec8ace2663bc7d877ace8c86ed5b07ba2650c3ed675a43ecb5b722261deb3a321a628e7db222cea0b823020d6b9ac0986594a0a3e2d22a65a443c5ad696ed5b0e9504112d89410c75a47983cd693dd670dc9f61d257c79a828fb0a22656c15ea1889ab6b4830d6728656c166ad8ad9f650dcd06996622e22e7b93359c1a68ba862ca09e59c5bbd228ed69f6b48718f316744d411c415f604c30c31675047147c56ca187db222ce5981f6b395b64565069ab6c28528528e22cc44d6b0a1a2656c3ed672dc59d8f5a42d60892f6c294a2dd672d2a087d90f167504b295f47dc125430c5d4f32ca30a16e618699c6af8999ce32549)
(k 7 14 0x59cad8a38a51672b6369f63446fca395f2d606d59dad11315f18e3cd6761450c4ccb5ab62661f636acedd8a196707d8e25b87d96706d30c2bc7ba66dd92a113294738cca1e688578e71a6c7ad216b5dc2bc3bd6b6146656927e3cc1ce33d135cc5ccb38b3aca8fa8252438a2be282579335a4a4b320c31f6dc9490caaceb4941614a1))))))
(br 86
(br 214
(br 173
(br 136
(k 6 9 0x1190e11cec084cd811a28781d2699863025a9335cc5cc1d27396a2721843cb22c28738af12230c6887387395e5a8c51534cd69)
(k 8 16 0x33234c54caf9652d41f65a933604b48a48b9b322924643a4d1ae613a7db06078b06618788e345c1b4fb6e46e4465495dc6e55f0fb2161835cc5d4bfb36618c993354c1f64cd932365fd5f60446cbf94306898a46575352ca8af97f23650d910c19e21e2ca8fb0f130d651bb2a631438d1b2865fc315911a2b49922be2323247892a3465a8afa66044b027087916a12a788788e9485751811e217560d732bea48a48b99d7232bab2a0f22546887392204897e8b8fb186344f1242b285fd773061e23a55f1216e58509d1e230c8b9210f11f6c28b29a2c8846cbf9bb1c43ec8709532459ad25b83bc738c90d3b060e2d49e23525a86485ab76b4aea64416a39dcd0b35a47d87d8d2bf85d50f0e334c5d45d4e33ec3ece90b539c1a2578c31a678b0a3460c919157ce90af3c4c30e932abf8519131913a4fb0fb46c30c0dae69f66157560547))
(br 179
(k 8 16 0x1691b446d171691752666c5850b564d5f05fd915dcba99308bb220e12ea3796ac286ece31deb4a1e1a63bc4cc378cf15e79a3230a166459692ea3dc698af3c423e0f734447cfb2662e2d1abe5a826668c6d2d446a1e0b538479a321ee1665782fc97166c28d311f4fcf105791b21c4ec3c46d0d12d4b35a44cc788264448da1ee2be67891344b563c9308912a166688ca9711a230c99ae623e1e25988faee7d83ec78b2616a524c88d15dc166788d8b222d4c7b0a4fd5f0598f22d42ccfb0b312a78ad218b276788789a212a7da325b8d18c318130a1d25aa1e17e2d41b4d35a45a477a328887890f12f1e6b9863abe34c3ccaf0f11936445ccc88699913c5712ea2e6645810af1de8caee2be4643ed914fc3445a86d5a4c9)
(k 8 12 0x1e24a8b15fc2eab987898a2cc5fcfb44c5a4a48a4a7e32a1932cc7da7eb985c4ccaee11963d1719313f3ed911bb0b745c64ad21ce3ecb485a5712d45a491654644b48b495e15e5a4b30af33ccc8913454359427e3c5910cf2921af525774643368fb0a11b286bb8d891f6145c53f5cc1e2c897330a3156954c2362ee326b9aea8c8bb83ed7f17568d9347c4659103ecbfa3eb8b16030c78aea31ec9b463066885b8b33ed1f078a3e5fd476143161d25a8f12feb88c5b326043165fc2d51b2dd855255f)))
(k 8 16 0xa094305a9f61412d663d850bb8f3615913c567063cb559d6911905d55b6140971341caead896a16ac8864827ad20fb275910a34646118502a90e2ea5c41843dd8f192c894a1962dd3f0c2b5e30aa08389755a4185912d659ace2ea5ac22ca356c2ced88504b36a5653c4d10b116b1e470569078a863226a41c6d8991504b48f159d71119167232d89692e21414e459d712d256d915d40d31a3336c1ad22d2788888f16441e28b8fb1691e23a56b6e55b1755045a445c30c306c8969336528d36ccf11171173c4294fb6e46ecc984bdb92ea0b324d396cd4108ba1e2d21de9c92f504156439e2c7864c505ab352878a0b36b5acec28da147147346d49772fe5ad5b17105fab6b5b0a30664c186a398356c5d45d4a3ab6bb8ad94354c30a64d675c5911b10f15ac0f15acc197722edcab60d122ead9471a319163d670e354c1d259cc2b72b5aea2b66656543d21))
(br 173
(br 170
(k 7 11 0x16a45c665190bfb32b988b9362fc244d11852ea254346ba9951a6ac9911c534256599091344e103ec7b1a6618a39662fc73899aa62ee9d9de11b6e4a482fd5f2e64eca39f60baab251cb532a16ac8b46064d5f615591731362fd994cce9)
(k 8 17 0x1d2d48c906890a26cd19493147246a58309f66454c2becc826d993447d9ce1ded08a49c24a84c94935262a3203c8fa64864a32dc861868b0622e2663d9ce02cd1927ce7664698649473ec51cf9199385cd073a2e17f5ec15f2cc950baa2e30d833844ccef46422261888a66b988c846cbf06f2ee8cb420bf60cbb8ba9863068d96e186648ba8e2abe5dd730892325cd473ed81077a32306236af8bfaee236a39f6c88445731a92e622251c3e4b506898a64b9a18adcaea645951a31861c29984cc689ce488688879c2cc8644d1186778d31333a5590e70e12d4322564e12dc39c8d83ecb55d5a11392e62fed085b95f46c3ed7560c1175fd0f1832727d8afa3627e739222720c30b52dda35d4d30578e7089175112aca1e0915655f2d4224bb9733ece90ef17517f3bcfb0fb39c6982ea57d812d4e951d85))
(br 124
(k 6 11 0x30a5d45f82dd85326342bf85bb02a484988d82dcb56846158f57c16ebb98531e22e2d4bb93b2be60d814643146e5852e287ace1f61765ec51c665193ec2be60cfb186b399515f4ccb718563d73)
(br 159
(k 5 10 0x1674642368babe18146c0c92ad7733657c9dace51cfb02ad673ed73)
(br 89
(k 8 13 0x738b564c39d9121e32e1434ccc28f634d1917f0e7236a48998ac96a32673ae60e15cc25e70b0a51cfb0fb3a55f0bb9a11852dcfb0619de8783a42d5756155f117046c9513364d812ea70879b0a16e7d8ba9333bd1959c2864cd7f19959c4ccb3aea316af8688baa6662c69ade28e2665ec63d731ec5d52f1470b99e63ec7b46c384d315916e57cc783224d9f6a38aca66749396142ea8c851cb3956ca8b38e71953841c2d18891367487491151cb510f1995cc464e11193bc42c6651927273a66156173664e71e668839cb70b70e95cd5f2767db261a21e6618bd9de0b5167654c322e3d8689ce22e698bf9753ec2bc6549b1f6264e95dd55)
(k 8 13 0x2a62e65d5190f71a347c1833451f19670864ca496a74abe2fe5ec485931590f75fc9c8f634c1ec3dd5f07b51c57cd35d45cc57ca4b4617e3729ca6628e7d9d2aa8c18e49816546049ca661968b82544496e66c2dd2f276684fb59c17f30cc98d157c4ccafa3217f57c3bcc91ce2b28c8fb5241a28f9432e6a988785f9f61813ec6acbaa1ec28658379f63246450f344614c0999286322c9ae618a344798578fb3bc5fa32b3823265a2e22e4d84d8cb30c69869834c792dcfb0d32fc136388fb0fb2fce918b23632c9d97b3455517323211f5fc5645fcb73842d4e957c5654307b97e34c6150f04a96e7d8c905b9f68cace0a19a67b8d10d11673cccb0d32fc488689c22ea16e489f60a190e3ec4d96a16aca8993a55522577)))))))))))
(br 98
(br 102
(br 116
(k 8 14 0x812fcf91733845cc5f4f909f1d42cc085b62beaea2fa5b56b56cbf30c0811e4c31a32cebe96b29442c6189897703aa62ba95b0791d60815f42d56b56c2fa5ac754c4c32fc2bce109f04f9868588d90b29ca555416a5f8a70950c89262b64595a23c4d8a705f9f21f23a96a61830caf3cc2b6116b99792ba2b64c44c4915f465079afa0810eaad93130c538a22d40ea5f55b262aa93e698ae85386f2cc2d4eb06507d0ca4f82e8f20a70fa4fafa1731bc4f8bf2dc23c418ba95b1a61665f83c95e4989f2d4f907593129c1e4b515a7085f85cc5716e3c82fcb72169982ea5aceb29c6f2950f1751162bc12a3c8459025b85f8b7023cb32045f5312bc2b61ec758b32043491609895a2bc3d90269842c134b36b4a49715d41a41bc8b040a92ba8a497117e3c82dc792ea4d94a6185791f3ccf1)
(br 136
(k 6 13 0xcf59c204a493132d0f04c46794e87ae61ad244c88524cb19e30d750cb19e06192ad8861b3211a48966be833c598c725431cd15a5193846b8bf05bd434fcb384f9690d75cd310b533cd3)
(br 186
(k 8 17 0x2f223212ab996e14e2e6bca5e678cb0599a232cc3065d550b32aab996a2e613a33c2ec5e4cf2e65ba860da5682d4cf2f214a68a3613a0af8f25b8ad2ccc34642b4b98b723e56d0f040956179464a10a543c43cb98caa32a4996708618cb34c2866784f84f8bf2d243cb73e4d7061afe21e33c2ccbc97e8982ca5ac26cb517f30d0f0b50f9186b9979464b755c0f25b82acb996e708aa9191195e4cf50c29c43c464c32dc978618f6659d6056a1e6181a68d94e30cbc99e7786b8a48d1b5a2ad730b53442d659c42ccf5f41f25a84599e30d731731865acbcad2344d3035c8145c61840b5a0cf2f2654b5860dd92d4815cc5e4599735242865ccbca7e2cc529a2143735713c4f3)
(br 86
(k 6 10 0x27c989a6618aba160bba36be865436afa17d33c65aba8c865a1e13f32c97ad2708578d317d33c879691c27782e65f49f0c311f09f5ccb533c63d6934cf3)
(br 206
(k 8 15 0x2ac0f919e459e615d102708cf1d655ae60f934c9b0e12843845cc7096e4bd0f08b22e65c21633c8b266b99e219e0b91693acb73e450c468a10b7274e10709561c25245494a6580f2679c28da3207596e9791b2fc1c219e16e709d68c8f11a622e1e21027585a59910270ad66585f8708c30812dceb1f21e40813acc30664792dcf91193849d1a6ab867875a7e3e443ce11de9782cc689c23e51b1244642ac384b73ac4642742dd193acf917e21e2fccf1a60812fcef0204d12dc5cc9799e7884d81e4459a6b98b99a211634419e69ae6b48575731a234d553cc85)
(k 8 15 0xb593e69ae62e6345690559a62862d67999e788a18789e6758799de2327c8879552325a4e110b0e11de978464b9b5ea18788678ef17e97983196458a9845ae60d71e4b9aaa7981732dcaa9d62fd571de1f2555430a716e28655832c7946419614a5ba32459c23cd990b10b9a623e423e4599e799a60be97933d191e634c77a3614333c6b4e11f23cc778678eb1f21d65cd431de2867096b1792aa79b560eb465990ef0d116b5ccf334c2d63ac698ef32c5cc5acd33cd5d215b1))))))
(br 174
(br 141
(k 8 14 0xb117e4989f19e35c16b186bf8b72be7d87d91935c2acef08c9731f6ceab21ae15e6181736c4c72d55f02ac4995e3bd7708557c57cc31830b357cb73ec2743c85a9776c43bc85325673842fa2c4d309f857a626b89f8f934cbeae61f28c85cc6fc7791f5f4c79a61f22cd190578ad4c43bcb319d16a5a456a7e64ace17334c34d690cf1668cab2798a389f0bf04fdad324f30f927d731671675dc2fcf930aaf8bb8664c91755507c96a5540bf42c6a49f5cc5cd773245aca39f6ca82ee7093e2fc57cc32aa0368ad30c798f217930c2fc53a164884c93a6984e8c0aee3620f35cd814c4c90f309f30c31c30cfb3841a67c9312c452459931324b55f4e9)
(br 156
(br 170
(k 7 14 0x1ce1ce368f31c2242758c28ef19e3ac5dc79ace2541ae4589d28c19954ce744c2ee2dce71d65f8ba2ee0e72fda10bbace0f359ca98578d35dda161431e1e669ace22657ad217e6159923418534270ace44d7d17930a0c2a16d88eb5f4cc9d20eb484dd83ad2125437a9094617e2642b67396e30cc28cf44c65c2042eae66646c5853a595)
(k 8 17 0x679d65a57330a19e2d660cfb0578c1b321326985a9d27c82dcc2b063a4e10eb33d0f05ccb72c42dce939c0e10b139dbd60d6956c39c234c7a423a45a5835b40274b7234d716b2da1aebfa1e34cb497d09f0c306a49d5ac2757d2dca99ae16b2dd8f1a20e95acc78ab34d733e46782dc8b3ac60c55ca986ed832caad99b5e4bd8ad99b5fc34a565833366cc3e467b1eb985ccad95e34d690ab98560c3e467ae62f2bfafa73a261731f26988b87099e34261a1e30a1a6bb86b8e90c31e66986991731e3cda93e435c6999ebe82fa284d73e45f4e157c11a1f2be8ef2bc698f35a567))
(br 171
(k 8 15 0x1c2173316598324e932c30cbf1debb8324e956c1e6748e14c42326b8e11ce1ce7486b97e7c8ad84d9d21d2898ad0738e117d3a47917d17e32c39cad0b11f242c5f4ca9ce7496a1213a5a543c3a4738bf66c2f21d6be84db2a748519a21d25faaa15a174292ca9d20eb2dc8d0792422fc654e955417f5dc26d5b1f22b66487397e748ad5f49d042b621f22fa674e10b715a738f28cb7a08c9e639c5f90a32c3cca30e72b439c489d210a1193ac708428bf39cb7173232244f30912b42442ccc93a48b0464a33cc0852c4675674642dd733847785d8898bf2dce705f4c739cad070a1e2fa56cc90bb2fa739d23c85549908998339c5d0e75f4ce8ad0e10ad966738f92aa2fc56cbe8859d6649d20e72fc60c7cb3a1f2b39592349d66417d44c30cef0ef33cad09f09742c09f1626657d192ad864a6273827d733e43e412e27c568bf56c7cafa619d215933c4643e57359c5cd313ccd3)
(br 121
(k 7 14 0x1655ccbe9672aa0ad29c6b8b384e9ae7c8eb464738699732aa19e19e69869ae6b3832aac969332ec833d732fe30a5dc67aced886795a8cad60b55cc699553a459c2cc274599690e1166518b59ae33667ace19e10ab4ab28c84e8b3ad2648e70c1a7e169564d309f992b38e70911a65a413a7c8b360c33c6b84e8af38567465731730d31192cc3448c99e275675559d)
(k 8 14 0x6142cc33d0f1562e664b622c4e12b244c77830c679d69087095a1731771831836b4caab68785dcc9554b709f17e0f6758e11f2af8be95519b3322e67c97757c5542c4579ab0b16641024d93abe8c197716a2aaa396e16664ab64fce70e70f218308b15eadafa654b51732be6498615516a708c099219613a2e63c84984e93e699f210b1e427c7c93a2d4664fb15b604e10fb042caf1dead9312ee699860da2b66182d4c33e4bf1313257d1b109f34a18642d7d2aa698618d29f27d82d46a45a93a694f90264cb4c50b09d16275a1e1a516a7c97e2aa56c2b531325955ace9)))))
(br 182
(br 116
(br 82
(k 6 11 0x59caf96b4cd0b1f62161f44fc30c30d811e57118107901f49f5cc27cfb164164bf6649d0b98f14cc1e4998fa09f25eb99f62aa3c5795243c4b995f13b25e25e7355f3ec56d6b484c9)
(br 190
(k 7 13 0xb71e62c4618524c096a64830c5b9167886197e09730c2d4c91f26987c85a89d554a71432ce1bd2d4cc86d11b15a1925ab260da6196619230ceb10b1ce15a618789c11b55b1f2bc856cd30b51d617364d5b32464ce70e76142e26049d16a7c9f605796a2fc42cf12c434c2e67d8d317e4f82fcd32c4f909896a2fc7c96e15b15a3e4d330c0793ad993256b)
(k 8 14 0x43c738fb16b30c5f84d89317e09751cc31e43e8b9824c9b63c1364e4c08daa38b98c30ee2fd6b2d42d428e3c9865685a8e709b16216a5c9a614726c39cb71e418f4cc7d9ce28e3ec1f67c96e3cc4f82dcfb2f2738af8e72c4b502dd215e42dd715541362d58f16e5acf17745d07d93630c1864b86195a186538a317e3685a8fa1dd0eb485813220dabc84c5b537ab88b5b322e99216e30c3c5471730fa3260ee7593f09f56cb532419263cba96a51d5f05cd5f28e5b89302fceb27e978b71772be4bca38f60afab63693f27cc915f0b551c56c9f992738245471472b41f456c6d324c33ec102c785697316e15a13a5b90251ce7191444798889861312b63e8bf0b530c25ceb0429025249b06d2bcc94cdad)))
(br 136
(k 7 12 0x1552acd128c1a66896214a19e344c32fc1835f4d30bf0d159cbaaaa0d12950f5ac4cc2866895e2742bead856d5f15f2b668b7e8988993330c1a25485a4d12bc2a4688fa15b3444cca922c1b49998658816eada665f82145495f2c464457ab65d40af6648515f34c26c598afb0a332569221662b46893a05d2cac89552a51302cca91224584285495a578af97d2746797e8b9ce0cf0cf5f4d30a90c334d691172667382ad5528cf3)
(br 156
(k 8 14 0x18316534e739770fb17e39d5f19e3cc2becc8b53ac2166b8f30c33ac15744cb30a93acb49ce2ce45ccf143028cfb35d673e433d855f426c55ce715a1852e6798f968c3c439d570f159cafa2e14339d3363c56c51817966ce75a46786b9f213363cab9d60c33ed5b44d4708d1e61d61ce3ac8d14a3cc33246c8d33c57cb115f3e443c484f12beb2b1e07894a2d246a261ce57cb151cd106896618652868822c6d2fc372b3b0a6785cd5b17333cef0cf2b61e2c29ae2e67985943ed7d09d0a50a3235b92fa2b65ba1e21e34c28cbf2eab985f96757cd73e42fc2426586657317e678f233643c63c30d995542fd5f22c6e4af9551b9295753ad6b)
(br 206
(k 8 15 0xd71e616b5cceb17334c2d26995a0ad44c3cd1739c46c4cceb13f39cbf06484cce71e2324ad2e6a185cc8b88b9692b45a53339c678ef4bc8d8519733cc324214e71de25e5691b2fc290cf0d73e43bcc91e61d63ccc316b3c4738648e71f24bcfb12f4cc32c1f664a5e0b748430c799466b8799e212f50c799ce3b83e47d8b739c798f10f90a31744857535c9b0324bea265a4e71e2568fa087946484d71a639c3ec50c2146ec4e96e898f339c788248908ba6b8d326c4846789f9ce5683ecb48a996539c77a5e0e755cb71575f43e497ad646cbf5e45941ce56a262fc15a528f928c2ee5b8758644a33c4b497333c44d651f20bf95a899cea182a4192c99a12d25784693a4fce71f2081644ba87514a2424683248d5a4b29d697846a361e21925a52f3ccd1)
(br 186
(k 8 16 0x2b4788cb0a33ac60cf3085684c90f90f325e32cc92d417e5a85684cc812741f4853247896e0a9554604b496a2d22d444c7599299b1e1f232439c7da5e2c5470ef1691995dc5dd473426596b05a9d6978dc8e71e6c2843d990979ce3ec3ed69615cd039d7730ad0887890aaac78c28cb57c4bc7c8eb1e6a393630a3465a856d6b6e45acfb10b4cd730bcb421d6b597e25e2dc35d4714712f2dce705b8aaa5e758b49e61927db461a131ed194e06495a738f31433c51705a52f39c658ef1e628e6ba66d68ba1a235c554b99e60518974bc2925a96e648c31553cc2dc798c332ceb0ad95a17731e5ba861a248454d790c5aa666cbd9ad1ad1a2d0992068aaa5a97b1336b4b9b1e2f63eccda8e978589e6738ea17e3242fc7d9ae2864bc07d33cc916e10f274c332c4bcbf3ac152649e619e0ba7989096e2b4f112113a1912b4f1344a5)
(k 7 12 0x1e61220c955c324b5a863cc619e20c355c798b50bf5e57d1f6698294242ab9a661830cd33242d6b996933cef15b15b6449786f52f5fc2d2de9571572d26157f44c79819289b3627ec78c79131715f59150ce70cf1e61693cc3cd4334c324798595a92e2b59e218f25ea18de9431af2dead8dd9a7332b48c89bd18f2d2a1b26898de889a861993ed695fc4bcf339e01))))))
(br 190
(br 78
(br 116
(k 8 14 0xf30952be2dca49853844f8991672be7c825c75b021e4c90167174a516e858f943c698859770bbb02989920c29c239c39cf91e46049917129264861499244b56542b66983789b15b2d4664f91772b64c9ce2940cb55caa96743ce11e609f1cead8eb2ee64af21f22e257c5ccbbb3264864885b32615550988a527c6649897132414a65a1615b31cb39f28783accc9925f8858989e627c649a6b580a557d1f27c2b64f8de23e5b82446149316e2b8690529221a46f17933240aee05bae6ad9851ec3024f8979d608156c7b1810b9977164a3b3252992044d7357c2fc32ab64f92f1492b659cb70ccab6a39f215b5cc5689b39cfb)
(br 115
(k 8 15 0x4bc5cc3ad7944c3acbc9732fc62ca191345c336a18a19791935fc326a19952f2b99662ae4bca19793ac4bd8556462c978d5afe226b989c8ad3ed5f12f1595dc2e68c8c28b9b26978c98c9911244cc93917f615591192724444c98544cb307992a16e8992f3ac2dc97875aae5faaa3322266754304a986332254332ac93612e0b52bc9b09b30d1345c45cbf16f0c32fc2fc665b944d334445bc665113260da31d7f1192fc45c1b4bf55cad04a8324409362a426de13028b8c0a6611345c99b322fd110b750c50cad5d55b)
(k 8 14 0x57aea47c2bcf959c232b582d68c8baa1e5baae2ea27c0e6b39f2324254d30b9ace989e60878fb1865cc22e4c97eb39f26153935c46416656cb5232888aa9432ee56d752720da0dad69991ad5d4236665676143ccf9032d0f615391e455c244648c0aea8d8554970b75cc59cf94e42d4649e614e2cd1107c9995d5192542cc31c61ab611921ead8b32623b8332ad95717559d193e42dc3783793e0a71bcc71193cc3e4ad986b9843caaa72c29460c356c5995a7085accb2722b42fd110b58a33ec5acbb8c343ce10d33cc2b4bb88d92a4bc888bf324ef05d577061aea464ac843c6f28c5ad1355c324bf2dc324ba8b98c3464f303ca323245183da266581945f98317955cc94bceb)))
(br 54
(br 141
(k 7 14 0x1e6648fb16b1733cc5f8f933c3bcbc91704da3e618b39732d47d84d9f269811317e47c6a55b30ad88ad8bf5e4c334c17e619921227d82bcc902bd5b34cb10bf30cb53a418523eaf857db15ccb50a30a315f11f30ce96145acafae609f30cad3ec2ceb5979464e1)
(br 105
(k 7 15 0x2be3ecbc828e8f9a330c30c7c9f633651d7956c1d2b382e2749ce324678749863e57922eab827c7390b0ab96719223cb50b9b6211eada16619d2ba815b42cb396222630a2fd5b2ce6184c4adb4659cc93a56b0b59d233c8b88f50c26c55c21619ecdb62b39862ce2ce8c9855ac59ca1a2e7983bcb11d21de36274ad614339d17026d131d273856d6b2c433cf32d511)
(br 186
(k 7 13 0xb59d6678b587d8c950c1628c8c78c91e4f30f91f62fd3935c2e656c35cf30f315b2b4c7a864e5330a19e63625693917f17e25ea195215aada2e3ece71391e62864e5171195ac618ad1f67087c86485fb6239cc31f674833cc90c907d95e6190b1f2748b99e61696b4c8856dad32223ed8ae62b43ed49384222524e10b5ae6799ae0ee222478889365ccab94309b4bc50cf303ca92568978ad2fc56ce939cb5)
(k 8 17 0x1832ca55c39c2fccf15ad88678ad50c30a2d48c8ad174174f118516a2b4713cc39c55456cab9ced88b785fab659c619e25ace90c31e630a708e70bf33c7ca721362c4798e11b13a49ca222225aca1839ce92864bc79b9230a44479830c9f1ce35c6786b9e6b989b17ed88708e92b42b42fc2cce71672d6619d23cc6b83d99e78839d1125e3cc1865e4e73a49106b94a39c39c5f96630a2fccf0f33aa2aac29d62aa59ce91f29c8183175676c42e6555b11c411e708e718533c2fcf94e4286738ef1e697850ce71e6568b58bf0c92d47385f8971ce619d23cb561de19233c5a9e612a18e26d130712c450d39159306798c19390c34452f0679314bc44d692b62fcad39c1e63885185a97f2b6ac85aace888b397330a9c87d95a7085f86c4c930c5383856b1f215f5acb10b591f30cc92d42b64e4e7192bc8598f904fa72528c30ad90273847cc3324fb3a4af))))
(br 62
(br 120
(k 7 14 0x1390e906799611679ae64e5ab0529d210b13139ce92d650c1c430ce932c47cf3272b995e0b15246b48114a1ad3cc950b59e632ca90619ae1e6738649d23b864ae2ba8684b31ae3ac2ea73a5e1e6518618619ce7483a47b12e3accb2724d8ba8554ab9d62cc174cf3cd19149028a92618c715b074ab6a49572d2738b4ae22a4ad)
(br 90
(k 7 14 0xb14449c8e90e73e430c3a4c71961463a4eb1ae2ea524748889ce1d27c8cacb89c8578b89494c4e90b31951d96b4e95d46b8cf03299e798658a311f3cc9c8459d275829c7d95e2ce9c9f21923e479a36b981e45d4a49927581e5ad079524e70a4ab63ac39d313a43a43a4648b13ad710479ce1d6799521622b67491b3e49b0898e90f2738748234b31e43a4c95245488999e3ccad)
(k 8 12 0xd703e5193cc30c589830fb0cb325751754bceb0c308d92a2c4c9064ae6678ad3bca9035916254102ac84d85989b4442cd3944c33c599314bc5895e04dab688845d7555c45d4315b1334c479943272588ad05bd312aa598baae63ec5cd434bca939c10b2bc989ce748b98c905ccf94e43e43e59d0a55d44ca321733ccc935c19419e65865aea4bd0f0c31e60955cc4d96e09b4bc993245d4678c31328c833c548f943d393ac04c5732ec952e217330d493247c9d22265242e6758f955c799390979395cc9895b4cc2864c831c56ca9265750b32b49ca2e3d2704265992925c44bcad5e430ce939c79)))
(br 86
(k 8 15 0x2163cc28cc30791492b62948b0538f25782048b30cf1122057992a496a74842cb107893e22e4b8538b52bcc9027c23c5f9025ac29c47857ad6b3a627498633c13e748c33ec1624882c4b3ab633cc33bc0a71de618cf0812d219e47d312456705399e589e669855c2d5430122ca96a45d5752450c5e549594b31491575e45954333c5fc7db0a2de50d3105aa263ec4bd79286b482d4699222c419229259a26a182043c8916547d8a4af2748a9079061917525750ca96a698de8916642cca955d5b39c21e51839c7d8b53a443ca3244e1)
(br 120
(k 6 9 0xd4897b0a1e66984c4951a65c45d08b35a19520433c952bc3ccd31670d332c79b0a5259d08fb0a0cf5cc33d432542e6678d359d39)
(k 8 15 0x992cc3d9ce1130ada2e4cd1117e4bce72bc8d82227395e46cd701623d98622e73a222264c9a616609934cb123228cf30c290f111464a33841a633cf30b88f95aceb059a5e738196759661ce30a7592a0b31ccf907c8f335c46446d85384738a196b0f91735c44bd8522c2fd993ac39c16b615673ccd3174262e688995b262b98af8878b59a6b395b61412a758ef185385550b39f22cecc89530a595a91c5b10cf0bbad650c23261a367088c8d719e798464d717e7c8978f30712bce70679e63e4d319912f614408ad9f275b3a077051b0a5cd0f3845f82945ad852542b2aab327585cd0f3e43e460c5cc45d8559cf334c73a723c8a48c28f30ad9571749b0e72fdb10e1444136978e71e61ce32c39cb71e650c32c59cf32863cb620f219e384951f29c87389b1e688b560e14440f6388bf39c3e41e63e56715539d854e4af0679e61ce888254f34e45f8fb1433e4d31731362d26b8678519f61dce146cb5))))))
(br 206
(br 70
(br 120
(k 7 14 0x1595fcc28c1ab611933c33cc2b36645670689e61a2a18b3a5eb4868ad619235c464a195b39c45ccf0ad0b2a865cc5fc34490ae69c8b9b0a5b8679961a26156b12f0cf59cf322dab0a715f2ce56d1715b19e3ccc30cf242b595e2ae1675a5391963ccd30d115950c3cd6b0d14bd3f)
(br 78
(k 8 19 0xf31c239c8c8738e11492b659c57c5cd2f2ce3cc34d6b725b90d32323cc73922292d2859cf366421eb395b4e5e916b2de2d6cc93973466456da50f34649903ecc93ac5ccf30b5a323243e48ca2616eaf8648d6b224656709c9f25f9ae0979f6b98e6a327088b85fab62be7d9ce2be4647d8b58fb0f32ae8c9f22e6292af85fab655ce70e71e669932c08c08b5a1e2421f273985192236dcae60e748591654088ab650d3311945ce70eb0eb6544c99214339c39d7335c69832cc922239cef0e71ad464a4999119614e15644bc908911e61ceac8acb3215b615390e7122c89a2173324689111131134e4908bf1214bc50c5dd392222de978ac868b2ab996673856ce735c39c32cccad64bcab9d60d5b0ad09912b20914bd491a2146565993842721e56709c9a25cd2f3cd55)
(br 66
(k 7 15 0x6783ecad9192d26147c9761171e46152f0f62365199614e1165199e176689c217e698648689461463451911734cf31212b21736152f0aca8656d17050d1725e1733ed212bc9fb2a2aa2aa56d1722c26c7d9320b4a269c9590af4bc1e543332998d10ad22e699ce2423e43ed852661433ec4c890ad6cc8b296f2e62e6c296907b30629d330b9a426156b0bf16b4859922c2864bc7991628cd11194fceb)
(k 8 16 0xe70e146d390e73ccbb023d3939c254e11e65786896707c9f68d9210e13065793f28c6981f6c29193841bc5b8e11367c8f309fab25a4c29730b3464ad9ce2d22e6798ef0cca1e236b9859a32709460a195b4e426d2f1492b4e719633c146332658b21bc30c7da3e7081dcb99c239cef064aaa39c8c9e65783cd6b1391693ccc322e3ec2e6799f222e3cce734c2fcb99550f660c44c978d5b06c28c1b5a2e656cf90ad9432aa306b5b569093f1912d2554ac88f8f3242b9890b0a26c5645b97ecc8599ad0cb61428d99464eb1e433c19943c8c91b28c46c464a31ac3ec464cb06f28c7938419610f164a30fb46ce117e6b8998c2a724845f84095a226485431331f69785f8a1a424bcbb27e73856856d1130c264e734c067a365185195e8c8d33cc91))))
(br 86
(k 8 17 0x484788908d103cb5a6e55b0e737259874af24fc3cc15eba9ce0ba992ad986368ea2664845ac7393315b30c6d6043cc26ce70c91cec08a986d5e4678ba05b8d33c406f30c793a41e2ad9ce1ce508eac284cc979ce11139cc30549f6648d316725e77844ce734430c648d13cd690f319e5e41e6698f15a42d256d1339c30c788f30bf0baaae5a51339ca90b33a419278856caba26739a2372152b48a10d13c5851532ae196ad83a5770cf54c5dd5743c0cf39d75465496543243c4c319e0409865f8b59e20c31e4c934c11156cbf2920d133c1f6b9ad22d233c7da862f6a48598ab992122888c756d1339c19eb386794679aca10f0c31b4e900dab2a5e788ef1226894a2d20c928c8c851b2212f655691d2428cc97906d604c293a14219514a7da5e0f68c8e9244e1)
(br 202
(k 8 16 0xc88e11d2ad96f0e1192b382de5e460cab97e898d10ab9a2a1b22738738ad9922b2604e11433ac1ce75873ab60e756c7593f2843461a22a4eb2ce4fd75065ab290854af264bb2167324a516714234c73b0a0d996b31ebab7216e3849c9421392842856b604f95cc2a6bc96b1795cca48dc8a109f1ce3a47caf26455b0e918538464ace0eb55cb383c966292ad8649a22942e6529cd12f272509f2baa1e1d21dc39c9b1595cc3ec43ce91563245f8799a252856d73070ae63a585097939384908bf1a21f642ce91cebb8778e10e716e74af64b8858c595b30a326bf8a38c35bc5657339c39cd30c33bc4bc344e73cc204245852e6344e12cc5bc539850c93a45f861aae242b98d13ad55)
(br 214
(k 7 12 0x1ceb99672fe1ce4884cb0228856d733225643e4738e157c7913322e0ba385851912e6acb720c89f61968783a4ba9f63457356c605670eb19646c748d157c45c664d1564c90e11d60c0a227389116f2e6798538913855911b57c3e41e645c538fb174e159d190d30e725e132324e91c27d8cc8d71a630a70a2e25e2863a4979f67585cce71c22e65655b0a90a9264eb0da1e6c2a6614339c39d11075b327984b8eb324664e134555)
(k 8 13 0x2663cc748798e73ac1a6c09f2149684c908b939132665850c9aaa465590adae6c0bd22ee2d62e6adb020bf56c6057357c8c85cc51d5b2327c8af9190f31f2b9b32ba88f87c8d31ce1f670ab62ea8cb0a175484e08708e92ea39c69b0aaab9a0a15cc3365dd733242acad8f916e12e64a1e15b66c44cad8fb5cce70d7181384739994657907784bca73ccab0d13321e4b59c23a434435cbf1d2af810b5cce90e957c3a4bf6642fc779521de384799a26488f94903c8c960d5b0c2979192708ef59c614648f93a43a5910ef0a338474aaa7d84e470870a2e734978659863c8d09491921d273432c4f8b59d264b32ba8adb2216b3a40f22449cb0a708759860e14bcd15550f0eb16e18e32c758b754c664f30759e62b22441b4a33847b0518913849f0eb30c1742ce2eb025d4f9464a5)))))
(br 214
(br 86
(k 8 16 0x50c192b99693cc286ba88b8c916279847c2bc67ace7991130c7d9a61f625e444798b134411134d6930c29c6199e77817eb98d38b7162ad82d2c1ab65c456d731b154c16e17322da719764d5b2deb2a2688822c4eab6306594bf2d22c479afe2d2ba889858ab6066c7b2bc69a2623245d751f6b285a8699a20d333289992192baad2a189f97313f54c5cd4914957c192ba9431435fd690b897545d314bce7057ad21f63245a87d8b4992c8ace2d2988ba9855241672865a8da275810648d12d43248508ca924883ccb321e464324fb122369462c4e1030d492cc9f82d57309790b5cc1ec85ae26490f063a66af8648b50989927895f30c16e648c33ed670788649b15cd312662924cc5cd315dc9faa6054d0f186a49730cab06d499257c6a47da8e1866a4325490b5099b52524c91b5810e715f2dc6e511614192368618c94859156ce9)
(br 136
(k 7 11 0x11a1815cc734ac9910288692558146456cc8975554e11a617e2ce6488795b0c9092245552d40bf5ccc94cce90b998655456cd13bc1d2a19730aaa8e2aa1d2bb864d335cd432cc6a4e69330b9aeaca89999517f245590b9b52734acb321bf4cc54b221333224a9731171b58156c22ead9734fce7)
(k 8 14 0x5547d87d9ce46c688554484e70e7565432640814645657339c3acc31f22ee17339d43061996758a33242a61863eccb3ac2e6998fb39cb72361923ec59d0f0cb57c051aee564a9a8616e8d8ba8c865aaa70aea35e60c16a6490f1f657c68aea2b217eaa81ecc75cc2a6a49430c98f60f675aaa60d7539c2ce1535250f5d4ac95f079122aa9c2978615551555cc25eaa9675c45547389123234d5903acb51a239d550b8a6250cc91a60d4b2ab9ace0b7a662cd5917759ca9a32ba9e61e627e0ba4b85b9d66483c8993e4302b98afb0a708708aa96e21610f59c64d554c4c907c8ca1742dc708991923e47915b244b56542dc5dc7595b09b554c91550b35cce71732e22dc3845baea2b64c4b89921f239d8543c09b1d6ba9925fa661731e44089f1262bea38a48b98bb92eaa832ab6738498614971025b9c2075ae6af857cbb83693e39d7356cc93ece9)))
(k 8 16 0xd1074a42345a92622a6a484c4a9153525950a49e2528798789a63a473ae20a559c3c56b0cb1d23855b17139d85018f6c5752d6704d32e22d6d48738f3344f11c2b28ca85287492f655670f3286a985288d3441435c4ab95b23408995298aae56c56d85054aaeb8b2a738618c92b61d2384a511b51cfb644262ca8f11673443166e465d5b5dc6559b0cf54d490e94843bc708689e252859c598c19b956c988ea0e71c23a55b0e119eb38d112f1573a549655791490e91c2b38708e70b714a74ab6c2825ea49ce1cebc8fb12f1ce788dcb3216a70aca878678c91e61863ccd3056cd130c344c93c428e54d132fe0b132a889751112dcbfab62ca166ca868b325e54339c05aa62408d130a18f215674bc60c43c29567344a3385690152888cca86b28688a9286b48b29952aeba9ce1e216733c79146798b48b138519)))))))
(br 136
(br 140
(br 117
(k 8 13 0xcb2aebf84784e88f2da5f85243f823d6d274bf2cd5b1751130a9a665ad8b5b45b463d7535c3323455f5fc5a5430bf30c3f04e98e13f35c5f8a74ec56ca198b0a75b55316f31e62cbf97717f57c9f18f2ee6782d256d7f2ee2ea5fd6d2fcc31ac2bed8855ad22742ee9fa9213e13ec597718652457d836640afa26b59ad664b4ada17f18b54c62cb70bf30c67b320bf60d3f56d5d1ab09d54c5acaf9560b357c275772a65b84f8b330c5745755f0c795f27d6b18f2be5581c2c1aba54caf96e13e61b3209f57cb58c198633a5ad535d45a43065fcb733aae85d49f14eb5a7e18f5d4538898a75ac1162859927eae8c333d73)
(br 113
(k 7 15 0x2c40fa58832cb123c1aeae88f06d26c1bb574b1284518418f72ea538a95a47b08795f15b51cb10b14ec2baaf97724cb30a38aeabe599922ce2ba2bab395f1665cca1859d8f5fd690a764cab0af95364c5b55b0c58cea2e5b4538d15d5771176541526656d2a60b35b577057adaadb22177674adab232218e0f65388f15e70821d7515e6583d9eeb494a2ce19f59cc595b45c2b68baee3165dc5a57b1772f666d5b574cf)
(k 8 15 0xb51ec27c27d5d33c57424c6d15d33c2ba9f966588c784f8b21b45acb30b533d691752da5a46794a35e33c30c31c18eb494a5dd7327e0a15cc5ccaead66794e2762ba1ee8d81bccf2b57703792a5585591a16b2acc30cf020ccf5ad772be2ee33c9f1772d661ae615f33cb989f62c2bc5dc8b96b0ba8de5ccc30bbb5e5cd5d33d5b2cc2eeb48b496b33c5a4294c71662f65ccbb8a733d590c70166bb8de8b96b33d7d50c21c468689562860c323d5b13f15b664ae94234631d691ec2e6c78b9ad657cb31750adaeaa9854cc75a45245259d1a2bb94a659c213e17719eb384ed6708dacebb96612232d8b0a719e27e13ebb85a8a115a67966b9845d7718d2d42ccd117d5ad430c31963445982fa4882e8850a2ccaba13e2cd692b55b384d3)))
(br 135
(br 117
(k 7 11 0x618b9aba0c1ae63c85393ab58b985a4be8b16656b16aba82d4a99731a2d585dd8b15f5cc57c9dafe19b5cd7d0659865947966455ca9aeaa486585b8b113eae82e6be9652d43385a85aaeecab560a9a925aaea15d1f49d09d3455b)
(k 8 17 0x2be59c32cb717507b59c1965baba17eb58ae96b27d3105faee2d432d5d0bf0b32d4c90b517e5ac9f56c5dc6593110b14e2d56713356ca505d84197513ab5a62294106b599e32615a29469a16069ae62b441a1667832aba98e3262e62b5315ac7b0d30ad33c68956b3821cd156c2dc2b51717318e5dd690bb8d110b5a567053aceb98478af0b73455b2944cc2dd5d18614256a62659c22e657c2da32cb28f22bca50cb15d22ecc8d313319629c32c5590b5d44ccaf2941ec57aee3222c4b28b299142cb359c1752ba8599b59c1a62aeae89795645d6762ccf011e8b86646997545c5d4a715d6c4ab62c2ad831770ab5d457a66b3899a8e2ea60d570a75cd31028ce116533c65aba2ea2ea2c5910c91c22c42cd656642c4cb45c3225886991a294d156ce3))
(br 175
(k 8 14 0x38d930f75a42dc4cd7316a2665acae8ccae65f9d62ba2d4cf0c70c69912d4e10639921a32cce10b533c3dc5accf34d7335211a32cd10aea7e5f8498cf1933a4d70d3064a2e342ae8d1023cd32d2ae9c22ba589660cb2fc6acbda66344a507b2ca5eccf38d670294e92d42e6599c238c5947b8598e3384384a545c2e65f43c93f2d4eb0598e36840bb196b99c219e2fe649c6bb870a7e2ca5f460ccc99227e5a9d6aea9206597e4cceb1a62921a35257d0b98eb5f4b2b825a8be827d7317eb59333a42b4999c60d33845b8bf3455b)
(br 180
(k 8 14 0x2ce2625395d15e5fcab07510b2957508b2ba4bccf1750b72ba152678f2986ad830d9927e988aeada7582665b8cf3acd70e33dc16a42cc596b17f2865cc9b3cc22cbf05795a1332e67b99920c2ac2ee4a89fb463324fae62ce22c5ac559ee2bc59d3f2b4b30ab28634618e548d1b32575730ab26262c2a5432b4a73844bca197f17317f14656d170a34cc36ad696d215750c5ace17ead8b3b2acc8675672ca3dd5d38c2feae85fd6b5cc618b586656b17f4cd7317f56c27d6d17330c30c9997eba8a18ae9ae2ba5f862d5d16a19d5ad7356d3f3acc91472765ac56c276bb96608f56c64ca70ae94e65b2e2b66882dc6594e2ce59ae613f5cc2d567056ab6478b594e15a65a6216a152538be9950b345c5f56b2b41b4599a213f5dc67ae6a19c25b411eae8bf0a728667850ccf45c23cd138c5cc5acd717731618b26d171bb0cf5cd6b50c15e56ace2ee59cd13ccd3)
(br 105
(k 8 14 0x579495dc2ba5b8b78af3840da4789b17e618e356c30c7085b95a38c5f8b30ad17e38d7759c56d6d0a91672ee8b95d15b0a72ba718b585a8c356c56d8b0ad9572d6cd9990b559d430b5192a495a708f333c62ca48af0f30cf2ded18c31a11836655d16f15e33c7185697ed8ace16e38c618e10569c233cb556c27c0832a4cc95a708569e62fd6b4c442c61832d6b15329cb78c327c2fa62d6f1990b593ec594967d5d0ae8e15bd5b1772cc4c46197e157574c8850ca759415a574b396619342c50d9b29c106538b35ace11863dc7999e2ea035d672d4f31770a7594e12b6ca82a468aea2a6b8ad605a96e748b58b594e2d6659c2106524f316b5c55d4fd73)
(k 8 15 0x574c98798524a31362dc4faba54c3cd6b4fc1162542d55d14610b22d6b3cccf2b606797759c9995b65417ea98ad96733d5d38c4bc2b44aa622ee2ea98aae54c64c98ad61cd15a274be99d063dc9735714c55d0b52a65ad3f026d9d2fad69491995755b061a926642aed2ae2528618cc95b5ac56d5d5b4e90b30bf56c0a4a7eb289fab6ca854854a92ba96a10b3065dd5b68c28c638cc93f2ea4f8664d733c664bf1535c56b266133316d88e6b324fc6c433c9f97f66549574eb059859952346654a75242b62eab39520b356ca99676b5b105a93310b29ca9195266d6b22186186b385f4c993f59d6b2b6cc8ad8558cf0ad93e33cb36c42cccc94e0612b549574e1))))))
(br 116
(br 112
(k 8 17 0x2e62ce27e8f92a09547d5f098a8271898816657ab6af8afa7e244ad0e314e575550b382ccc357cad025e57c9514c1fc3095a598638bc95a8f8618ad09f2cc770b590b2cc7595b15b574835cc47c2cd5f19911f30c2cd5d5cc27d5522431c31d5f38c2941c685aee4c49f94e648524b51490a72663326199219256d5d5cc0f28fa82332aa9422fa12a7195504e8952cd7304895a04193e5988715e2dd731c65a8b99551c659d411162fa618a08b50ad8ad27c56caf1b42cebea622e65048947c2fa5ad311662ba5cd3f1f2539a632e112578cba3e0a7225670b394a2ba4499614e3bcad05ba661225a851cb565d5b042ccb09d2dd331532d62fa2dcf90ae87592ab5a6209d3aca529c1f25389895b34c29caf2d57301e4932d421cad17529c224af0cc95e29c254555991e4a538d0f)
(br 124
(br 135
(k 7 12 0x24cbc8ad8a51712daa0814e52adab58b5aba4485b4891132fe4d97317ed38ba8bf9670c756c59cad97e4985b4bf14a578ad8c99366996a2e65041955d1131335cc44cb9b165fc5acbf15d525a72b605aca75cc899a61a6ad844ca495b1e57508f06126caf2d4b716b2ba2ea2d657d7301f57d16ab9aba898abaf20a75acae9411732d56d0b514ea485acc5aae276a497e1472ba2fd7d2da6542cc8596d5d42d57907d16a2fd6b56c9f)
(k 8 15 0x2fa5741492ccad93e31c56c5aca52fc1ee898bf2dcb5052ace2faad85d457ae62e6a48baab61665cd67048afa2925297e5a98618d2eacb85f4955cc6e489ada5e41e42ecf715e372b6ace0dcadab58ce97516b372b6ace2fa5b4b38b75ccbf5045b4ae96b02923293e48842c3b8bf1e44d8ad8b597e4984f8b717e5b4912d42fc2de55cbf1364f95f22d7d0b516e2ae5ac9f29c28e5ad6d2b613609565c57c9b44c24cbf5f42bc53ace6180ad97e4585f986b5856c955f49f09fad6254c782456b30ca394e15e1060791344aafa122b68afb1e4f8b6a8e5a84882244e8ca458c314e0f75f4654792542445e4be92a2fc5b44a88929cb52dd7318b0955cc19d31eafae68982d5c95b4bc82545a96e24d67504d3))
(br 121
(k 8 16 0x27e8f824211b27c5d2cc9b1122922424494aaa862cef0bbace5b51f0bf8d71bc419430832bc62ca197f1de4daaa19915eb69a915abe88f8ef0af26c0955dc4d8af5545dd49097aee2bd672cc47c16e8f97f574574af0af30c5fd6b4c45d4bf8b78fe47ceb054cd72d42d4af0af5ac0ca579865285a9410bb54c16a8d99d574b5a7eb999216b2cc2d65982e6aaaee449312bc0bf9d6b996e1af2dcb30b32bc5ad3122c7b87582d461b26528255412d698841aeeba866c2dd532cebc8b9967504b5a7e788192b69752ba2d6b3a8216a2da5dd412242d42dcb388daba5ad3f0ef30d7311f2ce1732d53f64c5b4ae8a0ae25dc5d4aeace05d89b5751f0b3a825789f5cc5057d02eab98ad20459d7d1672251f1de618448ad0af5cd6b4c4d3)
(br 133
(br 97
(k 7 11 0x5dc528254bb8b52cc65cbb857b266548909b3322fca55cc5cc758af94a8f86987894e2da2dab59752fc29d9359c2fab988f8d30b8aea46cbf59c5cc3325c4bf59d6b16b2ceaea623362bc5d419caf5cc27cd31992e634c204cc8b5adaba8b5869afa8d97e17547c5acaf1a72362da60d6b2fd5f1730812fc102ba8cb136788af2dd5b)
(br 100
(k 8 17 0x19917d5756b0ca97d2545cd5d2d4c882ea759ae0b535c04a93e5b8b535ceb16b2de57c5792f2cd730af5dc57429d772fc2fa5a8578bf5755b5542a6b99992ba2e2664ad8ababaaaaf22fa2b65645dd5d5cc574528eb27ebca3e2de54cae8beab619d5756b4c42be59843ce327e538bb05ad3f2625388b1261ae43cb334c5f89f9310b30baa62538bb97e8795f0a75f42cc6b93116b1b533a53aeeb9bba2b64c4598c8a7e2fcb759c10aa095d09d179332428ba0af214b50812ba0a717e67531504dc97905faceb8864d312b655d9116b1737d5991140d77248116a5c45d5332d65e45ad991d42e67595b332332bb8b5a62be829d992956d)
(k 8 13 0x1411122ee0952baa0a7e5f5670448d35dc2fcb35cc20c698bf02d47917b2544e8bf5cceb0bf2e60d329c5aaee1025cdaf0788b517734d7364c8955455c2d55f1750b992a4845ab2616abb9995544843d8af1c62d6ccada0f23c41ae32d9343c3229f9992fc46c9f96ab394a1552fc9985f56703c8f15b48112aa08b696a2a602d4bf5758b1710b5575735ac31eb996f2ee3c45a8b59a62d65faaa05b5555ac62cc8a82574bf1752d417eb597534d672dd310d30d357434e2fcb7196b584a84fc8db825295d2d55b)))
(br 100
(br 182
(k 8 15 0xf12424295d1315c40a75ad0f13357c04f90acc9715ad73282ee8a481b5a92e22beae87b8f14cc85186d683c4ae9211215c4850eb27e175492d41425c4351995242d4bb8509d616aad8da16a98afa0a1136bb8af97727c6185c85a8b927c5d4a11753324d85d93a2ee5f8c33ac2d46b5331995745740bf7d4be93eccad617e1f45981b4930fe5689b30d5b27e1862a6998a9a825acae9714c4450d69712425a8cc9215ac26c4589d2ea3dd3317b2622d42b4b314e16a2e698936618cc9212245c4e4a823a8999790f15c4cc8cc90f5aca087897115b664c31990cc95e2756b484a5)
(br 210
(k 8 14 0x15d15515d2e62fd5b5dca082dcb517317f4cc7b17757446d4157c2ee5ccb75ac56c4fcbb9432b63d9414ec2d6ca8a19554ec276ca8b995d5ad5b15b2aa574242aa95b5ad7716b11f5755f0793322742d426d5d2e62fd5b06657956d770a72822d4b3262be835d6b10626caf8bc955504484a496a27e4c4bb94e5293e2d657c236505772fe3563dc5fade5cc2956b332aa85dd555e4ac8a49315f52f0b994a0a544d5f15f47c5fcb98bf15f47d7717323e75846d574c444c23e44c955cc2dc664a526c2be4d9661955748916b15f46cbf56cc3)
(br 238
(k 7 13 0x1b44a8b304ab629885acbeab6788ca9792ba15d2b64848993eb585ac5f4caab6bb85fc53ad6cd9861d62ea332bcab65ac18675ab2a38b596716b5f4bc9594bd7315b11f0aea62b581f4aead6ad93e04daaeb996b0b52baad85755b5e5470ccaf25253b1331315ac3ad794bd0f0c30575995cd77027ceb5cd1317362c326978c317133abbace1996a55b19905297e56cb9986a4abe2be262ae8ba97d33ab387593f5e541)
(k 8 14 0x15b4c5b15d45ccafb522ee5545d5732bea48a484a94a24230c8919506c55f6b4a4986bab3a2622e657c224adb62d68448eb2b65542cc75a92caaba0b390a6755d098b5aaa9b902d47d10a255ad32a2954915d6a58d05299d19d655491c557579061943292cc8cab3a0950eb17b2954905aaee90b2a0734a55ccc31cd5acbdb32aa84fc6655b2626c5c50ceae61d6af95517333257c5cd7b46dad0b9ab652456d551493ad9557459c35a758a0a625dd550a9ae6504758e29ad4c4b38e2abe362aaaba13a2ba175311b16545753f0c3295496342cecc95b18d7d4754186cc9493acbb95b6543265dc46d8d554a0813ecc92a25e30d495cca51c557579075f9))))
(k 8 14 0x2eaad8adada3ac2b45c4d4ada5ccb309b09b5245c4a4ada5282e23a912121295731751ee242528a48a546c9b5542b25f4cd96b56c5ac52a622d6bb8bf9730ccaea14a8d890ad6ad8ba95b3ad5f2fc16d0f252a262beb391f052a3ebb8ae9d60ad1b44482846d294b50a99672d6989772fd4104c4ad1124085983387b1662d6758599124c48b0b32bdab1ee35a524988b35d464c2eabd993053ae6b58ba86f56d1317f1ee56cba936529e21674848f84f8b501948127c5f9420ea242be95a0931364f92a2be5d4891752dc2fc0d6408932b44495e0ad3bc2dc8f0b52bc7b56c2bc2dc51c9f2d62d8874c4d3))))))
(br 86
(br 121
(k 8 16 0x50c2bd1f0b32d67782bcc35dc47c77a7e23667898862cc1a6255d1f28664c2ce62d1f286bb8186574b70aba3e4fa620830b55d51f13e9f8ef09f96a23e6195e05a93e8f88590667ae669818b34ccb0d359d3113f05ba621672bd3f32459c574b396d324b319e2da2ee60c2dc578c95cc1c554ca3aea2bc675675e53f0be84aaca5b8b395d2bd3116d0835cc5dd8b10b59ccf34c1061a2baa7e2ea9889f2ad1f50450c2ea5b8b507b9561562bcc591664816ac78d166c1c55e57517963c5797d6ec192a095d2ce3458b34d1f5a459c4fd430a52cc3442fa5e5c11a25b54147cf1)
(br 119
(k 8 16 0xa3834c5ed755dd57147051cbb8dabe8bea3216534cf155d5b25e2ce2cc3c45d4658b34655b5ac17d28eba996232b5ad223e0bb8c355c538b2ad614e8dafa236a09a61775f4a097e5a411227cd309d94e2d6ba8ba2d654c574b16645e4c78baaa65acad94917d29262d5d46d1933c28419661a3211b504464c31bc418a08c32fc2d6b6a1e5285e462d5d15b30ca0b322ee276678594275775741b46554930d5b34ca1830cbb94119eabaea2ce2326794327e5a42e64597718650cb2ab6b585e4ae8aeaa61522facc95d5ad190bcaa62a627d5d17715b54d6b5cc2ea678a9af22ee8fa828d82cab385953f2ee33d792824cc61ae6979922ce14146cc905d49d17529220d9955c2eaab8bb906b58b39531735ac1775746f33d1b46430cab95b43ce1)
(br 113
(br 112
(k 7 12 0x11b17723608732d932feb38648594c90c90cf50452aeab3843c6357359d794bc5ec525932eeab833210abab3a97ad21422ea5041b454ad2346505734bc5951b0d314133c87aae5f419e8daba98819ebe8c946d5b045cd35f543)
(k 8 16 0x539a61665a4ad9e21a68781652fc539162a52f0989654bc5993f26c9d85fab607931c538a9ad24fd4317714115b2ceaf98e28659c5053129c1654fca72a410e5497e8d99209b4bc8d84bd1714e1c845d2f2f25056d0a709b4bd4309b1423248796252824c4c45056516a6493f1493dd2f04fcc913f162294b29e25f51750cab057c29ca0b160f25a9732ad2f2760f2bd85945897743cb9ab62ae56c17729cae992b985d4aea625e4b69655045055f46c2da6481bc690695dc588c95f43257350ccf0b98bc9921ad2e22a4cca621925985a96533c16d504c94fc1169897715f664baafab3a5e2ce0bf59d732be33d1b034caf99e8dab60790a734ccf0be8d333d5b55c59c5e5650af32c2beb3a3610f56d572950b))
(br 123
(k 6 10 0x6496b34c6592f09f1674642ba59d7723eaf8b58beaee2a6b98679691775ac5dc9f8cf54d191730cf1a6a98b3afa23eb49653254315f4bce1)
(br 112
(br 101
(k 7 13 0x3297d0bca3e15298a822d608929d755a416e27c3451f504ab0b703d906bb96b06113e558af9492ba9f84588356c344aead2166524890890a72aca54645a42954114917d2a44093e1022bd5d2845cc20c4f87510a2ba174a14c42fa3dab6152574409122ea2bc2bc812950f)
(k 8 13 0x3241128c8af966ad8adae615e236af8afab6b38a7032457cb346d770afaea232292abafaada3e14eb482bc59a5e0c9156b98b32aeba8aba369884f85ac8f17557c57d7d0b32bd5b15f0b72fa47ace0b75042625b96a16e618af8a9a822626191e06d16aad9732a6282af93e8f85b8336ae96519b5f48f56c5d4505651312b6bc97d47c5cc4494eab84c57d15b54c1264f8d10af45c464b711929d770ba9794fc54d7716513154cab5cc664ad9732fab5855864aa614e9d8c5a2e2ee5945bd9d2fab5ad2a19a610b2cc2d44c4a74bc46442d0f18d2fa698d7aea19d504b483d8833252f59c20d5b14116717656cd347c22e5f4538b4ad60ab2d57334c156ba8af059a920de34c9545c524b50d316a36a32a185f4ae979464af857d5d06f156a0ae604f96abea862be1495d4525952ca5a8af82ad73595410aba825f42d5735e51f46ccf))
(k 6 11 0xb884c4a715b11229cb755c45d4334c4bcaf05996e42c5b4c95d40b5a6269869869aca0dabeab6ab98605aca72c464a8632d3f))))))
(br 186
(br 121
(k 8 17 0xd15e51f1735b420c2dc6bb5e15264c2a56904f91f2a4a49d6b98598a494a13e2dceb26c63ce10b7059a5e498a53455516728635c35d691de1de3165bca197f1deaa9366a43bc216549ae27e5a459ccab5a524b50b394310b2cd995ac59c2aa5bca935c77a8213661ae66484d8658eb0eb19612f2cd6750573059aaa179166a0a3e6895634647c1d464aaa16754cb598b2da08f8ea16ad6912aab766a41532cabca3e62cb695534455455caaa6233ab38e2adac88a198b1de1436ecc5863d7931668a3e186047b1e4493f345675a45240af26d1750caa9675f459cc78b28d9ace0b51a28fb1e5aca4a7e1ece5863ddb0578b72d53f6bc47c9fb2623e13e2bcb38b3a7ea084f98698827cd71367c82e51f33d7334c2daa48950b69022824a869a92dd8d6b5205e4bfad22945959b47ca4bba14ab69a21862824a862c95186d68d6ada16e689495ccf1)
(br 141
(k 8 17 0x4799e1672cc11e2ccb5186344d30abaf223e2ae65ae62a668a820d159cadabe15b30ca085e59932ca48a09792542b659d7704fa82af830d673165cd6b2cc1969f85594a2cc619a28c9c22be0a734c2a4518852fd0b0aa8c9ae62ae0b56b466ca95544c57329d2f0aaa82af88c9412be9f88b90b2fcc91570c732459d5f14146424c479a6708ad99b0a917d3366845dd6d2d4bcaaa2ee0a5554295a31af5ecc5aae594b6a822aa51c23d5707b56c2d48534c66cad97e1792aecd864a5e19b594aba822cac7ae62e611eaaabe679c62be11e5cd431af2be2beb9857d1950419eb996716757cd32ccf91552e60cf54c33d6b4644645ac5294e5f85552f12f2a6538851670ccb3aad8d310a2e62fd555acc90a10719422e68c8bf33c232678d32c4098b4662ccf55caa8aaad619eb984295554cc9504ef)
(br 151
(k 8 17 0x28603256733c2ac6b42545bb325250f5cca70650a150455455461ae65a50f32c32eaa9667089897e1c210f384529962fc5a4528b330cd1167059cc596b43ca75cc599f21663c4f70a309b68c262878c58bb0a52ad5538466c5f85f8ce4fcc90bc88b66c28d8b33c62c3dc5a83da661ee4584391726cc913313145c3245b5492d4ab1732da5882958f0a50f62ac98a1e1462acc93848514118b43c3162d2b9a1e2ace132c05499698ae60a71692d593169166295730a333216ab885195298ace859c62aa4c45547185a8aba825ad3162c2d4bcafe32c2fc55d412be29213e1c8b48a097eb6822cbf28c5045f93316a5b85b95264868cb515f504cf44c5a4aaa860b8996cb986758ef)
(br 101
(br 133
(k 6 14 0x52822e30c89173275990a5204e12e21625a82aa599313849f8504539c22a4a52ac106214af94a21cbf0e109d0e32a51716a112539a635c5c4f1)
(k 8 16 0x1310b3abe0f2878872942953f179564a39c658843c112598f22a45cc5dd0f2c43c4509021125f9de17e0f28c843c788b727c519120b72fca916a1122fc4e8d22922a4a105ba3257c4650f2c451ca485fa3e409d60549d65256d1a23dca530c194aa861b2e11215e29c4f84f9770af5a49fb2e8b97311710e155224b7344d309f1621626985246893a5580d44eb323c8a482c43aad6654a08c3664890b9b3a09f22c83117282af8ab29210a6894a8c84f8b585297354ca394e13e51c8b1412a422434d190d32a4232ccabe8b8228a92e6224c317320430ca982957d45d4928414e30ceb2621462dc45ca394e07516c9f0a730c890618d13ac204892624e8ab0a48f60ca5249f102262558b98758ca224c32845ac65c224a4ab61122058b45c99941085344a543ce1))
(k 8 16 0x8c8254a75cc17343caa94e56c59c5d82e6ad98659a32708789a22b65f8b58539311315ac42cf15cc3c4988675733e58b0d156cd316b08797617343cbead62d68c9f242c3455b35c6a419e538216459922d4d75cc1dc42ca98d9a9216a7c8b1172b988f061ae65987c9a90b55ccd743c504859360f9282b98a0a620a75ccc32fc1f21f2b59535cc2ccc32b618356cbf464eb0d11193ac232709060b55dca9868a2e5acf117d08cad61652f2205692aa689c21a25acf134c3ac14e54ce146414e8c9a6136344f12ac0d765475863d3f5e55307c9626356b5cc2dc5accf2a61c62326788c9d65582f28c99e0cf464e10e11922aa1924299e71b3609f89f3ac38464ad2a98bc8bcb3663c54d6b33d7328d43)))))
(br 66
(br 206
(br 121
(k 7 10 0x15e77a82649550d496678822e44aaa0af3bc594b697747c32c77acea088fad2698708528779720953bc504af2cc3bc9b3241bc2e45058b22cd30b388b2d6599e2b98294b70518a53c57305b9a6b4869aaa1692ec598b7504d1)
(br 141
(k 7 13 0x15529c234b997e2b6554bd8bd97f1775548c8afae6ae86855d6545cd7932442c524bc992344a511708b5cc14298a8214a8c8ac8d3344e116b0a75ecbb86855d3245ac5e4332adad654cc95cc575190ad8cf5cce10c597e384385730e15ac33ca515d2aa5ac66573325413bc34cf9)
(k 8 15 0x7b0ccab220443c1024fae646468ad65d82f2cc9494648794a1a6504575191a250caf0a70ae8a54656b2ace104e857942708ab0665193842aa7095e325430559171f215667a8645871a7e51829cd30528bbaba70a322fc688f71551691d68c8c5820c5594e708688a734c99ae6a1833c8ba865fc689e221e15f22cc91992fc224459732820c5ae6698664eb1a68c94e0d3664d138429c689e2ab96e09899613129c43ccb5cc0a72bcb4a1e719c20e343ca099e2625ccbf0e309f89f94a4c4e345cb5941324156b99f21c67b855845c4597e1167185794e6785f96e17938c4d992344f11331a217e09897ecc8d144d410c9068ad6aa8bcad2316a09164fceb1553bd2f)))
(br 216
(br 151
(k 7 12 0x21e3bd6717f332a48594e31de51d7910f28257c51d692bc32ad5836abbb56b88a08bf664665791f219232a664af5a5730bf875b2a5dc204a38ef1775cd715545cce093159438c2e6aab32b4b5a131554f70e119b17333c5ad313c45cc19eb9b5eaa9411670f95cd5f1550294a733cf10cb1c67095e2f22e65e4b583bd6b32470aaa1c6af898a82cc857ce33dd8d)
(k 8 17 0x33cc90e1192578579561a23c42aa70ae60a73c43c5731a2698aa8cca32119665733acb7033c9895b0598de216539e214e7c9a60b99166451917e2f23c9d65baae044aee4c42ba8c869aaacc9c20d30b4b3e8c9c2a182f257519167156579c206895d224989c22acd305ba32758f11eeb58698578708a734d6b1c6859962d21773dcd1047cd15a4d31915045ac26d432ce5fc558449a61ee1ee5a8d33455511f17131a78b522865ac294678b88ef2f2524c5992192578579565042d6678d13c5ab14915e1162bc689e2e7864864ad61362ccaaaba34423e55a82cc8f7068a3e26c7782551f33cd35ccf3))
(br 236
(k 8 16 0x14e51c1a25d8a75ac149464bb0a529c9f0ccad6142408a528e578b59567082aa70ad61161c65586499e17333c7095e1c23253f50ca30689691a65548c8b5ae6a185cc5a4c6a32a18635191655a4a09a2708384648bf1a6e783851917e1a269b32195634689e2ab96e35262c8f9790b5b5214a689e22ae5941a278acec8816aa1a3e28668868afe1a2b3ad211266469aaa077992b583bcc9574688aa96a0c9254aaa8227e11a294d13c405db32aba3e50cb59a6b99e60649c6d68bb959634192ae96b0678e3166ae864aaa2ad950e12d5730e30c96a55f07cb1a8c8ae9ad50452438d5f23231aaa8b2a821413cc324ca9c6ae84646b5552bec6857d8d1413256509d9de33c7c8689e6ae892f081a6798699c2b98634e157c1c2c695d32a8c833ce3554910678638ae97e33c2aa4697745cc938c324d314113b2ba0bf55427c835acc9026cc95ccaa9e6294ef1411415e4e16651b)
(br 121
(k 6 9 0x5b4789a614147c62cd32864d8598b71672daa09a20f134469ad20b514a688d355447c7084d85989b3bcc916a23e32c7789b34c32c599e216a27e5b8d334573)
(k 8 18 0x1d619217e385196645cc689a614e344f108b9625ac5b8664eb14a4c436a555731a22aa19b5a4adaba1a2bca32b58295192ace132c38c1f2758b48daaf2634e146438c648f71d62d2344e15542d6708b5a32554d30b719e324f10758f133d7350c3aca09691f215e7887086845293f3c47c9690b49c670b6ab3821e708f159d7f05a99e3c4356664649c64fc33270ad214a4fcf11f2b3ae619b3c43c56950c5cc708d69e25a5310e319e2fe62ccc9d6384384b9ad2aa83249d0af2d2718f75b433cef4bc2be1832e65acd30e357d3f282294505313845043855f2aa858f71193bc4bc45cbf15b57c464aa8adae67785ecb297e2aa5ccef57417e2e671a627b8779a6142254e13241731af5ed71554192aaaba2aaaf8574a13845acae8316aa8b5ada5fa822da554d315318b5ad733bccf1413e51b)))))
(br 206
(br 36
(br 141
(k 7 13 0x16b33c5f4a08aeae61492cc32c67aba8c830d192e6196a0942156689c20950679422a44c48c9552e6538f6648122224cf0d323cb315e2a4e11410de2ca574574cf0aea762e66792f29cc90bb9928b88b94115e7091a14e2fc56ccf42ce3037aba5cc538bf0ae8a715eb984e8b59528c89b3245cce11a22325cc5f82a531177554c9067ae670a82778be9410b70cf5ccbe943464f9)
(br 151
(k 7 13 0x899d60e143c5f9963e47786184c49d384274778f909d3846791e1d61c22fc9d0cf3c4b76ac3243c8619411790ab344618ce758ef08794165c718d12e61a355479384262aa85e5411a230ceb1de4eb321310cb19221ebb8ea708cf0c319e788f92bc14e678eb1692e6718ef4fc3c4f7)
(k 8 16 0xbf3bcaf83a95e1667b8f130c5590b0410a0ae6448cca323445ccaa941173112878d11ab1a6665195dc33298919634e103a8a391acc82fc7517d234ef1e211727c5384696b2ee282be8b293111599059a3243c2ee878bba32cc82a5411a26993a26246469829cd3282448ea7085988c9f22fc30cbc8bf0a9504eb1190795f427411e4ea322e61968c8f2324e1044857da32eeb98bf1368784da821366483e49d1dd225193ad9904694e08929c9522e14e6188c8598a75cce101d4b3384d10d1029d7d2f26bae67c9a65baae19e3243249d11922e9f8ab15e0755cc5ccd70c9173464eb11707529c26cb991a34445c893c4b707c8d622eaa8f11a64782ee8b8ab1772d608a538d1464e132d43)))
(br 82
(k 7 14 0x11ea08b5a1e524559c2149384b70ab146119384b996e0b71bc55a2ea1821e164891995cce11ee3bc2aa5e4a0b325249f9c629278a5e03259950425e648bf29c3251719e718504c93bc464a09c28d84d84d8b35cca48a49e22acf30e30c946c38ccf11b2826b8ef0b70ab32c47864a3670826cc93cca904197316b1d6ab96e46c35c97a1e2fcf9)
(br 58
(k 7 12 0x5488b96642c4f8648a19c25185cd430d32247b8f11433ac664384d301e4896645f9d6ab96e17e1c6648658c938432414eb99c25b87589d27e3dcab4bc29c708778e1464384a91a62fc4f88c8f717e34cb71f22ad1b04f952141224b70b30b91732dc9b09b1731f4a93242e6504893c41524d8b905053f26cd32acf3)
(br 34
(k 7 15 0x1c68786797e0ef4645582a51933c1422a4c938c464e105cc509de2fc464e333c28454992156284549c20e31c254a823682ae718ab5045f8648a91c2b9a622827ca3603da1e262a09191730a1465693844f9960d71de62d41015c8b2de282559660ef31664936b9828254a621762e455ae611f26d6934cf3)
(k 8 14 0x2751710f2165388b88794e3d85090e2d6559c227c3845cc5cd9909d2ac5cc55916a1864a7e5186985dd0f33228269aae2d6788418d350c13a21e75aae3dc788e10d31e2a1ae60ae9c2598306b99667581735ad573e45acae9d66b8708709691d6ae9968c83e4ae8ae88b3ad572fcb70b3a1e1d61c265b2e1414c4bf065b164cca08b35cc7785f9e20bb973554bc9c21168584493f324e34bc2cc31d191c62dc5242fc7095264838cb999211a5f8166ae9c68c99e22e1bc539a62163dcd70c916b1af575190c599eb98b993e3841526489313ea09de232504f946c5aca085a4a913e698599e2090992b585caba16628c32cab5041124588334c484f15ccf3)))))
(br 141
(k 8 16 0x6d4c9282b982cd5d4640cf2cc2cc8f0b35cce11362fc539a609b3cc2245188f9363dcc917334c1315ccf35045f867a326b804f94e2e43e99e56c2925391214e52ae60a765cb985394aaa99204d992989735045dcad8a517915b574b597333d1917e778af85a8ad95f2fd0b0b31a6131574b52f27083425a9195dcad855577574b282d5555e411e5a8bf02a5a12d5555f42fc698b55cc554b9abe6785285997319e4587545fd49554b994e1735245291225e4d82aabb852ace9790657c29c5cc4c4bbaaa978328bbaaa2ba4499e56c23442d5b2fca3324e3)
(br 123
(k 4 7 0x2cc2e63c45cd192dd430aa966798cb)
(br 105
(k 6 11 0x42c62c2cd5711e21ce113e2ac56c57444aae19608962ca75cc46439a6bae659c6358b3e47896e0b994e2aa449c232c32cf11c63bc1f25b91ea1855ca185b89f5cd311f233c5bc555411692aa5cd6b224f3)
(k 8 14 0xb35cc8c82fc5e4b398b464d73e41e4be9911925042e685aaa0d75f45384788911aae9554645ccae8a70cf22cbf3ac2945f4aa9c21622a65b977464858bf0aa841885b168795f3845f8ef5accb0b719e27c38477ad217d3e4758e317752519070a2e2e6a491955438c8b8e12ad43055aaa22c59843d971cd316b994e1553845888794a2aa648b997d33ce30aaa625f8f91551962aa5f9413ac77a5e16209b5cca909b224554555732cc5cc8b94a2aa26cab3cc0ab384778f35ac38c778bf4bc465431192e611916b2ace132c2e27c88588f38c23ce11de9782ad311f22943c489064d6f2eeaa9732ba23ea0936798f217e0bf33c7091e0b3384cb0b99192dc65a860655cc2cc5b8bcae67884d8b350432c4d86b89b554b516f2acf322dab))))))))))))))))
(vacT 162)))))))))
(vacT 129)),
(pb 1
(pb 2
(vacF 130)
(pb 3
(vacF 131)
(brp 154
(vacF 154)
(brp 122
(vacF 122)
(brp 142
(vacF 142)
(brp 134
(vacF 134)
(brp 158
(vacF 158)
(brp 162
(vacF 162)
(brp 126
(up (br 186
(br 161
(br 140
(br 121
(k 7 15 0xf65dc116538bd96a17922c2c4b5314b599e12a5d8c39720fa2bc2d45396b33cc104a84a956738bb31c21c21c9b32410e5a9960b13245c58f05ab1e678bb9652945dd590ac92a5c4a09996845c4295175a4332b4ad66a8b585e59b33c29ca48cdae2ac9ae0b11ae6286b9822b263858858822d732949f32c2b25a82c4a70b123c4c98a16252854af26786086099631c870cf3244cc6384788b1772e625ca716b2e4cf254eb)
(br 115
(k 8 14 0xbbab617d6bd611775645cd8f1af2de63c6bc17226c629a9194b9ab24cb0e1592ae664c10cf39413266d592a663cc515932579043aca31e31e6292616563d95169112156deb6618f35460b421ca31467afa10e2b6584a332417312e604990bfaca27c8104daca3c8b13145ccc1192aca2e2ee1622547284b8953146b4b95f45a4b096524c1992c56563c27e4b9772fe63cb9ab20c9aca2cabb9460a32bd5b2b221cc93ec2c41461d4c9055171354b11522b44a8e565541)
(br 139
(k 6 11 0x2fe63cc713e2bc63cb31966a8334519aa6b8594b10bb9652d4b30953341162aca7294166b89492ca628ac829d590691811749515a3e83c895294e507b2ca394d70cc8e55ac3942acb329432d8f354cf)
(k 8 17 0x18e6543947d8cca662eea095616a1d6a08668d097d65412a728eb19aa0b5e2c25643ac8d94e1af5255b282c38be8bea82558c382d4adb0ed286590e32a2e22b261dad332d285390e71866a822ca35aac8529593c5791792b20e24a9cacd8438c98dfaae14a64d672de2b2c384fb36bc87285ab4221c38c72af2a0aa60a756464d650728b99770b1594eb075ae6ac94eca81d65894e6bc72875b463545cc539a35642aeacaf22f25643ac871712c5652d42c4538d508b5658703cb7a0a52ac294953946f4cd054ccd294589d6a0b1e67832ce50b2828cb998a75b321cb36a78ae217759429c45979564e533c2b26785a8d528c33c9f0cf334d75ac50427d6b0558cb19f1dcc393e35d5308b0c51995ac8317214a2a42c2a994625cd733cc9))))
(br 139
(br 125
(k 8 14 0x15e609611492ca584d51975a4336bfab6638609ca15a7085785894a2f42bc5cc5693f1ec14e9f89d112bb9da23c112768224ed10ebb856874b2e5293e0ad294e508f13e6a8528194a52bc5953f0656a4324c88b2a825a4890af27eb9851d9f27e63d610b096b28e4f95a7099632e2ec2bcb0857ae616124cad30431eb085fd77564971772c69f865d7d0c96fd690628c96bc2b53f2fe15e4b8bb0ad31d5b39c242648bd057b2627c67d693043266a9412ca19b2cabfad22d25fc9f2942e6538acb2e16565c934fc5fc5853f56cd7)
(br 120
(k 8 14 0xb59122aca71d22a63a49b0b30b2b2e5a49b35420cbfab62a627e61ca38b29475cc61d5b354d709b0bd8ee2cc1dc599561ab25c579366a85ccd515a638c39731734fcd73cc66c66c4590614a2c40f60f672c6b0952ad7b18f6442956529c16a4587b35c31c294b12cd7317307b07b2ccad99b106d786a8a751c1da3d96514abd859c5394a559126786acab0b9956678504b49565942ad5965c15e6fd7727e32e565693564d8342c8aee66cb896505e96926d5904d95e33d7d56ce7)
(br 115
(k 8 13 0x15e60af613f3145ccc105798a4fc830c52b4ab0771422b4bb0c523c11e3d8cb9612ac2c44a8bd97d1ac23c7b0b12acad33c3545d84795e11e6384185195a67ab60d7a82644b48584af1613857d1425d8d09712ca5a461d5901acad2bc67afaad8b295918e21c5e8b99aa1aa6795659833d872fe1ec1874fc812fead97335c6ac27c5783fb7e3162fe44976bb8565970b69593245b4d56fd6917f1776fc6fd693564b8be99b066dbb0d65788f6bc0d63b4af6fd5b1632b21a33242a664b2266d5b4fc9b)
(k 8 11 0xcb29cb68bb5a418ab999e09b1660ee22425c9b5a42bccb354f316b16254ce90d513f13f354a9ae66b8cb85a5732ae2e6ac8be9775849f13f2e61962b4cf54c15e33c8b176979c20b49e6192599aa0fa29c25c2ac5694e528cb33c19e729ae19b2f46b85989f3242bccb3a43241ae2bc65b26528c78cb2ee5986397725c6fc585471475cc31c2bcd7196cb8bb5a429c52428ca92b451c55cc58bb5f561052af263cb08249672b4970a31062cc658ad324cf38541))))
(br 141
(br 163
(k 7 13 0x1c67682f2cd9c6224cf0ed1ae1da678f10ed5f4c902da589c63246a9e21e26bb0e1d204f997294ed32c27c5589715e708639aa19b35e579c60de25c3c41624bb5e15766cb516161ce304392e658cd84b9631995dcb79936bc5ed8729c1ca5684494e584ab33c336678b4b0e14a33d9335d410d51c617f5a425c67d6927ccb1ae56cfb)
(k 8 14 0x332449de6a8a09ca1a9564b3866a8216332d693b450427c5d9f6708dd8778b28459c2bc8ed5cc3b57716961c6646485f4ab30e324769522fa4b8c3b2616a58c2556105a8e565587035ce15845dcb09c61c63846b88755c971610e3ac63d9655cc32c254669660fa77956c78bd838d7763ca48b4ae65b416ac783ae254e32d5af0b565c32cab58c15a38c5888725c35cc90d0b32b9aaecda82173504ac8bcaca1bd594970b19c625d770ac8892cac79562b263d87066aca0b538d572c6162b98c7ada1c62c612aacae67682d4e3112c386b4ed5e46a425d9768d9b3c4cf16913f0cf5a579051ad276816a22d7333c32ced3c42d25dc9f0d516f37ebb9de15615625c669932b4584cb08b19ab999e2d230e25c3357333cd750553))
(br 144
(br 115
(k 8 13 0xbd0d29823157919315961c6497d52409b314af18e2ec5cc28c559c607d314bb3045dc26c2ac5ead26384d992448b48c709b0ab564c53aced02bc7b1af2ee5d82f5592da559820c9584ac9662ee5f4ac9d69985ccc11931af1266085e8935dc5dc1debbb521de3047517764cc903ab1ebeac20bd3146485e8bd98a5cceb04c8f212e32ebb8ca0ab64d730972f45f495305590579bf58c09b6fcc5565693ec15671832eacb0e5f4c89326789784b89f04daae5657f0895bc66cac8c3ada2b2718315870893ed612bd7704bc6b13e0d657af62c25b437eb6ab2558ca9af17717aac96f1932c22e6d0ada2e6b19f66085dce30f6172584ab17667851c26cc59c617acba5e1974bdbf0a3b2a28e5c9591592eeb695e1572e41c6dfadabf8b087b0b92accf1732fe33cbb5a4b5)
(k 8 14 0xa3ad23d9530d0876ad25787696931c56451d692c2779aa32627ce915328e64c51ca9ad26b8156d6ac23b465c54d735ac5acb48d761ceb0539123b45696133c5643a8b496a173194a515abe879863ad60b33ccb59aa112112b58e333c0e32d45899e19e528b497abc8578578f315654ccb0449595a415ea3ab61692da548a71567584d94a6385a4b50b538ccf3b435415e5984d9ae79825e77992758e308b1c611612a7182c4e32d5590a5224b699ec39e21c61ae3b5530ed0e31debb8a993e2c2c79aa3362a6b48608a9ad263c2ec4f8c75dcd51533acf34dc3b413eac862ac232c7195616a0ef564c94bcfb))
(k 7 11 0x70835ce106393e76aa618a2cc2d4bb0b333413e2921324a9365a8eb09525cd704a9ae539e60a99652942549935c66c31e565735e45cd870adb0e4482f59716927e54d732e2b599e112332b986796b2d426c5596b61cd5066c870ad2accb17335421c498a39565acc70a51522542ac418ac92a12a66ca75cccf3b4f1)))))
(br 159
(br 173
(br 115
(br 176
(k 6 12 0x69c45d9d08b1472be5a9ae1927d83ec5ab0a16a5495d5b4594858b885f85cae26485fb422dda70c51ae16a19cbf54c22ec997957c2c5476bc2d42d4c51492ba5c45a992644e90ac8c945cbd)
(br 88
(k 7 14 0x384648de4dc2bcef1c61161167597e1921925b8298b71066281167598a2e47082e55d324b30ef33c2dc19caf0d22e4bf0569922d4718cf28c4f0c109b314649d22b25e8644c51a732a2bac187d946648d38d556426c5f96a2ba17e5a96e51d6d)
(k 8 14 0x5f9af2dc67c8cb760a30fa9b8b70b316e28d1960c312c88caa3254cc1b4e1de2fc146778fb15e2fda766c60c6a59b16e38d7f0598bf0b364d6d043b4e11969c7b1a72fc3545f870a6e51822c3e94625c499aec18574718834dc3b8d71832fcb705e8ad16a438d50b72e433c66ca338428c5b9aec486089d0e309d464274e52cc1124c96e0b369c5b92e1693045c91919230e3ecd517a5181dc6bb52614718bf12e5a8d38a366d5968c564b28b687d1ae3a4728b905d132644565653145eaf213235c5b85b97e2b20fa3d9aa146648649d218ab686497a5a86497f0ca96d1722b43e9922f4464c569c192c39112d42e462acaae8444142519833242bcc517ed38464cdb4218328cc9322322b2840ab2dd8d48d4b065657f45c9b)))
(br 103
(k 8 14 0x18a2f2b091e17a718728e32c25986856d59c6b83142f5615e44c842cc496ad196b1da0b52d6458a98c53b46a8ef17916a71ad2088ad25acb28ca66457d6d64432c6a8b596257cb28b4aa6b997e2be2b4758af9ae5cc768b9845962778628a52fcc90bf0bd66c64442cbf10b61c5ad730a557c294334bd66da30c396619a18a59ca5199654bf0a561432a51d9f34e2bed19c6378c38c88a3b0ec28294b51160a96446a8b3b0eb58b4aa65f86ed6b31216b67ccaaa6b98578988b595e4a8cd14a2d45e823ca52fd9b47c12ad4852af20b5565850e30f63e85a9950b561cbc8529735ad6d2c4f105f8d218a2f275aa61962fc77962162718d185ad6717466c7145d47c7157911f2a6629611942f2a98b59aa2e612a2b59b654654629621625e4a56641deb98acabe1de47c3bd7966c314599793c41a35e55f38c7b1c52d63243ac7196a17e588588eab2a528c28c296a45cd55b519)
(br 139
(k 8 14 0x18915f1acb987d95f2d20b312e5288b08b3342f417ad0ada4d9e26a85b95f17a1f62da2948937a644c93a43544d9ca5f82325b90e2fc2d4bd0c28b999217a3256119b3463465b97eaf816aa3962162528c93ece915f0b4b361eda33b43ec6655f2d214a17e3c9ca6a82c45789d3ec16257ae608713a7d8a157c164b092e7099619a2a6594b98274b52a659450abe5b8fb05b96154c1ca5b8d224c4c97e16573cd194a1a139e136d19e23ecd50a304e96e2cc5196a1f6509c2336584b98d5324d7)
(br 133
(k 7 13 0x7187195f2d43542c4e33c4af0e319602d483304e34dc59462d370b161cc90b50c138d692dc14a334b50afab24c8ae8af8a52642f45c8e78548bc98b614a4b46528b12d4294b496e7185accd14a19a574b705e916574c93ac26e5b89b97a1492d4a52d618a2f23a8ac932574c93a4bf)
(k 8 16 0x32c13222cbf1d26482fcef354708af89b8f11f66b84dcd51c608f3541c658a36af8c906f2be7697e2be1ae788fb1d62cc778af5ac9300ad25d9b3ec1853ec789aa0c28ad3ed9b2d25cced1ec1ecc932c718498fb1926ba8e0ed62435ce11925ac0bf2e61925988f60ceb1ca38c7096217e17e769872ba13735c28ce30a51835642f4b595d5b4bf2d4d505aad21c69b8bc9e2192b5aca0c917a3857907096262435cd50b116d355a32ca5a86a8d75ac354ed57c2c41aa589e2162afa8e1d619a5f8d703ea3238cd509d3c40e52d4719aa9b8e104d85f8c522c4c89b8fa1365a8cb3ac5ccb09ae1ae32ce11d26489b865ad2324ed54cb7)))))
(br 176
(br 169
(k 7 12 0x1934dc3acca8e15cc5cc708e735ec58d79c6372324e90cf3163345cca39ae19e6593713747c7196a0b74dc26eca98706299eb998b32422c3e2d699a1c6d78c7ada655190caa321ad464cab1617e9193730e5aaba10b32d170ab066a165b8cb19e1aa3a46697e17367cd7987326236c79ae0cb42c3346598f33c63cd762c62cef0e517a2c46a8e10bf1aa668b538d41)
(br 177
(k 7 18 0x141141055a82b999e22e6b8e308b95648cbf1190d50459aa33c5a8a75742f4e948c0668b70ea23ca92ba708538539d25e8d548c7987099ea08bf32c2fc6b8ab31e2825bc9b1c61472ac458609c63164db7673863c2757729c5f8d515617e8b8384649962c46a8ab1c6a3863c48d5d0b317e56ade38c5594739cfb032ce148c0bd334bf029d23156659c23942fc669c6a08c597f39d0b)
(br 185
(k 8 20 0x658ca8e13245b865d6d1aa19e1d612a7099a3aa2d4669921bb254d5655231170e339c708316b7b2a5b85999a0cd2cc6b8d53cdb30a08e71f6d98d48d49d632264c745872f25c8758ef3343343aca91aacaa46b2829cbd07db2e17a539d618b0b13aca716670853a2e2de5b82dd412ca324d7141062cbc8c56ec5188c96e7594e18a1165199647c2ca504eb35c1f4709ca678c58679963ecd519d1415e4c59c616619a658eb06a9926b835cc933cf3075ade19ec58fb0b938ce763c5042ce67827d6f3a4cb1ce35c5f8659562f2282b79d606597e6cc39c6b9a964d6f3ec19e8d8b52f23ece357c1a93adad0eb17932cb509f065af2d699222e6a8759ce1c219a64c3a58f32c63ceb5043aa758549961d632c1de9199a1d6648d56b472b2a1d51c6cb9b30bfb5ad48719a968439c6b8e3196c79953ed47)
(br 201
(k 7 16 0xe132c67a822ac505910e11f635c778a932264814735ccd5046497761c2ee67a321f6af839d771410fb1cebbb66c586680b121d1719216a2f45dca38f653832e8b97978c9f0a728e5b9d23cccb05c9de6a82b4c28c28f21411d4ca8fb2f22ee538b12a4cb384060962b78a317a7d9ce2ce2f27799e9189b8c78e75e414673a2e1922be658cd0324e119a65832ce52dd675050b)
(k 8 15 0xa0ade5dc1c6bb99e2ee1aea09e642c734615b90b53aa2f42dd41054b2a66ade0cd504d497f65c17aacb0e1963341aa6585399abfb1e1f6af8de8668679c2ca95f59c3bc7d8a716e1ce5f873a160c529c2dc6497e7587087d89713a5387d9d61972f4c29d21d565cef32d7748c63c31e2dc63c9f32c5f85f8c789f32ceb09f654778589c23552305bae20aeb1e859a91c6bf8b6b2a7386b4ca8ca99a91835a9199a2dd8f1ad59cd382fd670bf216668e70d70bf59c7196ed9a821d239c3a438c749f62d2538668b796ea0b661ce1c67db1e2d239d11026cc92fc42cb7870ba6282cb8d532c09f3345b9967582d47dba616eb79ce1cf0a76a56f3bd235dd8b)))))
(br 140
(br 172
(k 7 16 0x3761f61c75aca997933d1f17968c2ac718649d69bbb63362f2c98e3872af2b5b8a1ce66cbba922eecb88b813ecba4664dc51cebf88b8bf96e346614cb94933c5e4c929c17e5acd51ca2a65ac13e6ab366b8649793ac68c9b97f04c8c135c64af2738559c6c181233acc968c5899315f2ee64ccf0c939c48c30a919f660cd50ef54c3546fd5d5ad6d)
(br 164
(k 5 8 0x624c1714d485b8779926681edbb192156bbace0558fb5dcd522e16e738598bf32563)
(br 174
(k 8 13 0x654c11f42eed485f8d27296d08b2e4cf0b919e6581d4539362fe459531831ec5ccb3ad60ba254cf3341ca678b735c334558b90ab1ae0ea1126696e2da5f85f98a07d3349f0d8ade5a9921922d417eb69a916e6085b98a13e29c5a8b7334b10d723e674cb847d731922d58b0b999abc8304b55b4cf3ac2e6608b9972316589c634e35c5bc675831956a462cc18cc9a95bd6d3242e66099e3945bc6c573352352bf98a04a9c60fa5bb625b4b89a92e4e7)
(k 8 13 0xe715e35c35cb717e32c654b699233419eb983accd35c334bc9c66140c960ceb19638c33c32ceb1ce1926b8d19c6b986a8d717339c354e33ed6d26eaf838d5f0588e55accf59c0953543bc6b992a091f19d0c51ae33c658c91c6ca8b913731e33aa08c9335730bf19533c608ca98a1de6487282a5411413bc8f99933ca50eb18b38c294ef0ef324cd5e40eb33c8f99619e6a862cf12fc2fcb585ad7319e759ae06b936c59ce156152a09de2825e4e35b553))))
(br 143
(k 8 18 0x335630cd185295792b2768d71830c18bd5e460d8566c42c798c19ae33d8704a8d50d52fc314d7196c2ad60cf1965fccbb360c28cd5accb2e635c30ab58b69955cc5cccd33d6951cb3821ccd844956768cd1ae3545f85f8106a3854996c2b362accf32219e2ac6aae6b18bcaca0cb19a2dc294cf5e41aa61cf30bcac662ccf2d40b190e658c51591126784499a2fd9b3b5490cd05f9dab68b5b2219e2e66b8679da2da564b561419a5cced0cd9365ccd70c599b2e65f8acb0a67af2a99e205f99a3545baee2ba798aea160b50ef2ac5f86a8bf42d8356405a4ab3b4ae99a1da748e52fc574ef0ac91662cd754d3705f84fad651cd516d2b23361a55dc5259b3b4ab1591795ac6a8438ad58d4732c1773166595614732d6b384fb)
(br 155
(k 8 17 0x5745dc24c384a75741cebf8b7aee5f95f68ca982b2798cea46575bb2e624660d631bb08917ec18e354cab0d717e65c2465f85a9ae1ae2fce760c538798bc8f356458c5657939c39c314bf17935d650c915e2f25faba54c9b023d6f2fc5747094e758136629ce1ce79956cd833ac997f32e336c2ab21ceae81ceae95f2cda316f58cfb0bb9411c23b4cd1921415dcd514109b5dcb705ddbf28ce716f1d31d6bb97e0739a72fd230e760d630b75a45dc2acb759c39d490eb1ae2fcc1aa6c5818a538e72f22f2346738e92fd591770b75fc29ceb33618a18a738cd1aa5faba1c617e0d4a92314314e568cc296a61c524719851cabcab257d830bcab20c909b314e75240af3055912e2ee5385a96e524e32cec980b539cc51aa16a66870874b52648748d52fd5d2d2c580c599a4d9d63a46a96e182718a095d33a6442b57915d614719ce0e9192a08a0b2219aae985064b1634e38d835e4bf54d0b)
(br 152
(k 7 14 0x2d4c18bbb16c3829cbf0d1ab25aad216951c5bc2d583575730ae96b38402aca758ce342c508b197e668ae86555d5ccb58b98bf62cb3871852956b199e0ad394b1858cb72d418b2fc55ac619b3a56719e529472d65cccb5040678bd38d4105ba8263ccb58cb594716b0ef1ae32d9b10b61d593c435cfb)
(br 164
(k 8 15 0xef31638c1c2c181f470b0659cb699262415a7084bca532445da919a19a5facab98c4852aca306335791632ca10b29d5905fccb564564d72ce5a8334648529366b85297e8bb360c911735c5b4c19e62b26a8cf46cc5b0e17e769e20ef60c1c95b5831d7336b2879b665dd970d768c6bc6bb260e160c2f2cf879b66b296d5cc26c0f335d9b5cc858bf0bf32d630e293668cbb816e5f8cb3256362c3941c652996324324e159d411631923465bcbfb4a61c19258d1764c35cb18bb9962365fb3616345cbbb1622e3b4649475ccfb)
(k 8 15 0x2dc2d6788b5996678fb1ae022c74ad685ada5f8d191b38c66cb58fb0b78bb8ad142669de053aee658bf17317e669da39415a61453996708dd86c4b50bf66d6b19b1c2c499e91868ccdb7e2d6324cf0e117e858e357d5d2d22161aaca88586ed232ee2ac5bb16da8ce99535a0d548d891bb216d0ada57d4106fc29c2ee5395a5cc5dd97056b7e57a826580cb654598ab65c14a2accb14eb983cd952b54133c196748335410c490e659da2de6a832ced33cbf48c05a996678ab1890b73a4bf1b30b719533dd738d4142d63))))))))
(br 163
(br 143
(br 135
(k 8 16 0x9b33439456c2da52b0a32c3ed6107b12ab996e159304579612e61261ed5b0a52b6659de6a83ec12a1e4fb6145a8d498557422429476b0a2d56d09f0951ed732c26a85a84d8b48a3224ed33417315a614b51ec2d4970b517a1532d4b703cb0a4f9827498e0931da2d2b58b594e14e5598e0ab2b67d9790b75ac5e49f32ce1032647b366ac9b2d62da30a584c112e6a8614fb0951632ae2dc6156b1942d4254a114c5f45a866ad256a6270826cb1a925e41852d4d2ac698860cfb58435a55d315cc4c4c2ad6728708e532cc308b1731855aca705ed6b29c951120953146b4b681ed7b2d62d4a70792e5730a4afa0bcb2a4aad212a2b64396a1465595a15d2e410e56b56449da12a2c45a8b905592e18530caf1492d4ad3843842d4d51466581ed7b17932e5cd6b04592aad8cb394cf)
(br 120
(k 8 13 0x1892a62d6b99ae1121a95ed853262b2b995b066d854c4ad8c49533a2b982d58517a312b99530bd6656d5ac4c42d56d05ab5a6644aae6ca82a46504c93e54c9517333414ac295315314eb996a0b989f29c652f458af2678578eb09f5cc6383159b0bd94e16a09f66ca998a29ae6224cf0524872b422430a43b3608121c66aee54cb509f314cb3b461414ac295b52431c7d8cb0cb2d456c6fd855659b0c29f6af835d850af19ead94961c1dac295b0a53ed730659da1da10ec2b361dab999530e30a30a32d6b30e5a8524c12b66146145b94a5ccfb5b4d5)
(br 125
(k 8 15 0x16a608beab616a1772d4bf95d052b0aad8cc85ab0ab48614875248903487b21c2f56916927cad32c18532c7b0e927c2b577314112659ca0872b43041d45097d31c5f4b992e1af30a638254ad2e66155b14a4c42b6cd97325cb53a40508b521c3f996ad814e27ccb6156b0955cceb0751832dc2dcc2aba5acad97d07532a2b6be8bd5845f45bae67298630a21c4a8a31a90c394631d5b16d6142745dcad946146294c705298e28c4f84f87530cc10c30be1d49769479014a255852b6d284aae612a728f25b85288918e056da52e6519de6089728425c2b2c298e10e65858887185224b72d4d50c29560b7274548ad92e1625583365eab62b6bb98f0449312756309d5ac8732c0694be92a4eb3212ac28e51852d53117313e5aceb15b0a161412ac29735a4b08438955249730ce1)
(k 7 12 0x27c768cb056ccb31cd51ae0e9614c98ad8295a1326748f60cb306c297305e9c23b4748c2a425c55b25c326b58ab16b32c3955b304c316d2f2196c29610ed5cc56ce533c16b326678e106b19664cc313ec28bc96d5cc35a614c3584eb))))
(br 152
(br 173
(k 7 13 0x1690d69ce33d235e4b58708728b89ce1ca57873865196678c38589a91dc14a728e70e712abe8738ca4d8b894277a4661811e618e719e32d232d45c432cb899e1c631266c7299e38426c639ce12a2f472865b3258af21de1c2146679c6146738b761c33d6b43c31c67ce71c21de23cc30e70e530c718cb2c4fb)
(br 125
(k 7 14 0x5885cc9f0b9b325fcc28a92c4e10c29c23bcbfaee658748b11852f617a2d5592d619930a2f49d152b19493845fcc29ce16265cc2830a43a1e0a517ac291eb196b3946142c5a50cb9af2e687843b4e34e34ed796eb1936618d71bb2e60ef2de1cec1a465fc30d7356430d7b18f08f39c6bc5cce91aeb7ac65acc7)
(k 8 18 0xbba46cd9693262d21e275b061ca0be93661826d412f2b499a15667af621eab887ad6cb8c1826c6598343c60cc3a465a460cf156461c619790c343c26d6917930e788668bd5045e4c39412ac186d2969282b6af6061b4abdaae0e543d6b6ecef0659570c32f2b4a4612330ce75fc5a44d9ae066465af26156330655c43c43d8314158c5e4cf65d9b09b19b3064cd0f2822b20b15e5632ac33c5596add83850f043cb165ccf5ece301e50f10f33ce51d21410ab2f65899e5ace10e131c35e2b2e78ccade3a2bf8c9b1e918aba82758678f13cc09f48c5097a30c5a85a99e0c305198ea08b49992c4c2a462f22c499858ad630d0f3842d4e505e96a504e90cf18e788588a7186504f332c7385a84f9163cc518629366b83845e429d7b33c2c467996879410998b566ce738d73)))
(br 164
(br 135
(k 8 15 0x4d8c9af6141294678b99ca17309714abb89f32414ab99c27499614a304284ab0c15cc2ac5cd933342accb17b33ce307b06698631c9b15632c32c26d532f22c2d786bcbc93632d731595ecc10a518e32c62b0a2821961da66997186bd8ddb5ebb9de19b58c3041633b4c1294628cb0e50e512a6098614a70b0a19658c6199b05bac6d7aee7d826c28ca10b71f4e71c210e39ce30c99ce1365b98a1da15e7199a16a2dc3265ba2e16e709961612e6d78ac8992ba7384a826c668614e921cbc8f65a8569e20872d57d3b40c53345a9da5281de3e8f615a0fa5a9d23ecc904a96e2945a9c2638568cb33d5b)
(k 8 16 0x58c35e6a8cb0da96d6bcd71933a4c105844d9de61832c7b0ef30caf56c30c2dc25cc332c32c9f2f235ceb066af26782acbd95e0564af5ec5cc5cc7d2fa558c33041f4cf3bc7585dce326c60cc38bc89b13309f5e4eb5ccd716117761d5b39c1c665ccf1970d50af32d5b17938ced0cb17931c15b31ced314648d514ab9833c614d70ad3bc538cb66c6147595b5ccc3033d5b35c3366bafe15b35c67ae68b8c29730bb98a324ef1c61de38c5b86a9ae30d5b61cf11731971c65cccf1d65dd410998508e12b2c18dcaf62f6c39732c258d85070b3e0c30a516ed2987614b98e304e986355615fd5b1d65dcfb))
(br 176
(br 125
(br 173
(k 7 11 0x2d4c301f45c9625b8519ce13a28cd50ed99f1fc5c46b4e523c356d4847afa1725baba614c35fc38423c7598e38c658e71ae06a96a4987295a1ca5c89d0872a4b757c16a324c7196394718659c20e12dc658439c66aa1e0c931c6a8518d530c6b86a8bd32cef)
(k 8 20 0x61a1e0c343c9f0c71955a4beb1e0c92eea09692fa2d2d39de030d0f2dee78f61121bc0bd2744dade74874a1e2461aa3950f21cb70c918e35c6a8c33bc17a35473a465a46091ed781aaf58b748c72d690c95f57f0c918e1366a8e68f59de684dc9871d65f4c296963c31c1c29191ed785f5cf5fc0b93bcd51c62ba648e106a98261a1e2ee304c2adedd8dd9850bd16a12e6285e80672f49d0f24f89732c25c5dca08b127465c9f31c5f427d7130a619d237623c5bcc316e1863157f39c2dce11ad0cb1de589aa91b561c209f1866385eafa385831ae39471a3603d88732daf1af60c32c6a8e15fc0c92fe355ad48c355856ed330e71c219635c558b714423cb90918c135a615af5bc18e18e2dcd52240a72c4e51d260a1eb18728708e70a30e9146a097a1726a8609cac78748c917a39c618d79aa5a432417a7498e13625c25ce730c6582f4588b93bcd548c2f431e658e71862dc650b72d4eb6b573))
(br 173
(k 8 14 0x654b98618d516ac380e923c6b98619608f30ce51c235430c6a9ae8b8d6af25aabe1962fe12eaf9d233c6a8619ae2ba7084d9ce05498a619793bcc919d15d0b517a6191e33ac2816e614c35fce90b51966a815e47b5e0c517a47847ae26157f39c5f4c28ce83a9d219a62b6217f0cd61c5eb4a0e7302d7afa3255d06584e98a3a4c30c5325950dd9ce2f422cc95e4ef48c196748659c218a33c5e4cb22c2e24d8c9862864936ca9ce33c394cb08119e32a588e11aa7196a0b51caa98cf30ac38376c1afa65c3423bc71b0615e33c658b7162325950cf1aa1366485a8c92c5976bc0d516244b5ed282ddaf196cf8376579ce1ce5185c9c633d875750f)
(br 101
(k 8 14 0x619d633c3ad6917338412130d733bc30c484c13a435cb9afa0bfb0a325331172f2b9abe17716333d972e6a0864d7f15e0a091e5e58f2fe7082dd7f17f5e45fdaf3ac5f4a082dc8f14e11e618975fc12e3257f27ce90c90b70bd3a41d2bf9863f8af0329d232ebc874b1e3149f0b50a9af2654c533c2c4a09e617a708ce8bd355730575bb2fe1162a647b5e18a1d44e8bd192ce9861aa2da618668d50b68f258b5e2f427cc94cc6754103243249d4ccbd1867481ecc517a3a4a0af277a460ab17719e1d2918bbb26cb8999dedd86bc999de19274b560c32043a4e55cd0f)
(k 7 13 0x5ea820cf0cd674748b7af22de33cc548dad3ac324266b995f0d6ae65a861cbeb0616e34a5a9532f263d7339ca09d60cf5051b35c3840956bccf2be5a835e8788796a0c139d7903e99ea0956dd8eb38c43c21e5f4c3b7a06288f30cd548c2460d6ce97330c62b565586282f4cf19a19a618c90c30b133c13a6199262a467585e4ab504ef))))
(br 182
(br 88
(k 6 11 0xcb08f3ec1967885795f2d4649d23ac1570c36ed9f23c7d95f39c32ccf1791f62d4e30c31852ba087574a104799631c528c310e7d8d4af2918bc8fb1526642e55d324ef)
(br 99
(k 8 15 0x6941ec26ccd0ed354376ca8ed3a43a4519ce9181da4d826ced1ced7a46578668eb05e96a324e90ed354324d71ce38d5f0ad1c65e46299e1a92d25746a8f20f2618f105499a3a4c9051aba32ca10e791e21cfb1cd3be306d7af27787683b473b3a3a49b074b5e5a8568b55e46bc7496e14a718648b71aa7d80f24d9da15d1f66a9de05e8f65a85a96e748439c616a7391e0e93b435464aba336274c50dbb3667d791850d574cfb28c6f45aad60b52f42d51732d0f)
(k 8 12 0x605972f232ec48919a5112cc83b5990b56247dae618a1aa7d8e91aec281aa5b9f63ac7383b4ad33c116918e7091b9e0cd73cad30cef0af9121853c47db9e5ccd70891421466086695a1ce5787d96e1d25e46b96a718de0e91c63b4738b743c67428cc533c2ba3b461b361e2d78e70af0439da658c28c495a61a4614639c678af1c6c39de1ce30c5b9f6bb82bd2319f1d233e519ce0ed0a528414a5099a39c2ba3c8619426a8334749da574bc992919de0af025d1732cbd1af2dce91da0b53b4e30e9146314e743c9b)))
(br 174
(k 8 14 0x33661d7f1de7d85fcfb5f430c1d123ce12c40b1335a50c3284354b531c12e4d8cb19f0c33ec25c569967085fcfb0a132c4d9aa5b8bf8a32ee0a318530d7f2c45e4c70c51790c35fc8f26ce70b10629da63839ecd9772fe76996186728bf88f35e7395e1851cd062b52be95a1948f33c19a5e4684bc942dd8284b909b04d9865099a1423258173418e604a16140f2334ed0af0a1376639ce33c30ed29aa2fa284bd087162334638bd325a93bd23025cfb0fb1924496e16e3249b03daee26c58866912778e3050aee17a16e668c926c23c5b83d95e589962f22e4658b133c1cf6a4625bb30abb87d8749363bc3ec354354b51c2e791e17a3846a996cd8478568e36bd830e91a97fc20ce1196cb85f5bb5ec1966ec64b5e1c626cb58cb66cd2b3e638cc9831bb0c56a4ce84396a16abc8bc9bb1d12f2f98e3b3ee6b3633632cc90b71c633d870659bb6a57d07d9c232c32cef1ce38da528d0f)
(br 180
(k 8 14 0x33c294d70a51422d423c4497a70b0a1c239c385852b43ec5e8b538c3bc6b8e34843846a8a105ab7a628ca877848ce70e7246779860ee5a98a1c23ac738ef6bc0c3614e117f39c658eb1de7db9a0cf196e38e2ae61de3327095a35acaaf232a16a16ad69955e42dcfb38cb105799243c2d4674d506485eaf24b8254ed2bc5a98a738739c63ac39cd70ed04a9ad655793bc9b0d69bd2b426c7786fcef1bf3b430d9f48c11e26ced43c354fb0c30c36ece76740f63ec73b3a718778cab3a32a0cb6bd7943cbfae60cfbfaa982f4cd0bd564ce99f1af1af60d956b4624ce9831bf0c543cd7b2e5fd7119f35a624cea4221e1a76bc43d736541da878f8b2a30d9f0fb08914a76ab21e21da879233343b4e1665cd0bfbf21ae1bf37ad29633edf10ed37a0dda1e768ed9f6acb3a17a5cce1614c7)
(br 188
(k 7 12 0x19e35d8518506bb0a788c92e6196878fb73c16acd9c6242183694294f11cd3025ab0a39e64c3a4c1b6e69d7310f1e23ec739c61c62d4bd31c6945ccb50e51ecc28c2b062e6748d697a1f62d4e32c433e35abf83c9de3a523032cbd1ced285e8cb1c639cb543c3bc315ad3249b)
(k 8 14 0x39c5a99507389b3b5e50b9b2a35cc3ba617330c66c4a8c3baa5c4b51e51993157d06bb0e2e43bced324e90c31921aa324618cb2c46285887692a5b84a97209521eea96a0ca2246297a7d8cc92119b2be1dab98afa2e2423a45eb0e6483b4c939c6b4be8beb327d8c3873b321368b82dd993eda567435c7d8e90ef1830b718e2c55f1de7d8e721e1c976cb50cf95f21e7d870a2e3b4bd69445c30c2dc718cb694fb0fb35c3a47d8d761cf1614354354e71713345c4c90b99da0d53b4668c943c73b322e443c7397a1920cf30c23cc73c4758648c3a46778c28b11366645e9ce628788e7078b9ec39ae01e47b254c70d50b92546494624669cb70c72d42643245b94a1aa38c659621923b4a366412ab98e333216a4497a32e38d710718cb21cb186287897a0793b4b71812e460c5e962302724b5695853edcd)))))))))
(br 160
(br 152
(br 177
(br 114
(k 7 12 0x568bf48c5599621e32e19748c60cb76bc32e3a8bd5bc2dc528cbad6879f621e65da305f85fb2e91ace2de2dc2545895eb99861022b432262cbf2ce1c6cb84a9cd5cc664ad2940bf2a43c94a2b4b104a83797e548918b72c5ad059cc59525f8589c65cc1a4ad2f4cf)
(br 112
(k 7 13 0x658af19e3226b869ca52fa3a66358f06510b2949786699ee68638ab1ce18f25e6394e2dc5bcc31ae1ad29c6b99e4aae60b594e156b998e2bc5cc7d98616b5bcb309510f24cd71ad0a71665299ecb8508b505499e17a8597d2940c70c723cb542c73865956d98588cd16a16a39ca912f2841f4678cb2ac6242d49797a2ac2aca92958f1830bd4bcb738c28406f59ca70af3ecc31492ec5245499e0af21ccb0a92f4ad)
(k 8 15 0xbd12ab98b31ae16a2946b97e2e635cc30b999e638cb05ccb30a535c5f99e669e208794a2fccd0ea94a5a8a48be866d7b2945899a678d38cb0378932d419b2fd1b1962364994ad785885297ebd85f98f0be97e32869cf12f617e4194a19a2942f632ca531c45a1e1b52942e98b2f65b4b896a8597a033c8109b2a415e3a96266a165585e80b531d2f2f431a5e97e2c50b2dce3026ccb97312a3ecbd31c6785d9ae1232f4bf18f19948cb139c2d65f85f86c4bf0bf2da59cc71732ce6197a91815e658d730ca516221e17a5f96e02d4792946c4bd35c0c22049b16e2ce6185e94a6682d4bd1732745243c94a65a1609b0ad12a7d97331c2f4d739ce9)))
(br 164
(k 7 12 0x2360e32e662ccf29461852996ab8748664d8a1666cbb94ab38bb82dce10a530c73aae12f38438c70a163cd676cc0cf62c0e315a5299e3cd9b55cc9838c798e155c5bae605286196a748639c285842ca5336678f359dc50bb838c748da9c2c4a1619a2165ecbb99b3859959d7d)
(br 171
(k 8 15 0x16b3bcb98f10ef3cccd1ce1972e612aca86b9322fc19a409c65a85484a8ef102102718719526694a2c45699e2e662c5ccc33a41422e631c9509533432c6685ad970b75ccc7176528b9997274334ad66416e33ce3067b2e9184bdfd0d719e4a867b3ab98678c31965695207196ada89533a142cc8ad574e11730a717b38c294b10970b12d57301961a94a5eca916214a1e4b50a5254bf0a90cb0872fc692b4cf1670b5a1e17eb3b2e17e56827cbf19eb998617e739ca306336b3818f38ca533cd9863ccf2dc73b16038ccf1ae8db1e19ebdb2e31668c2246b833d673165fa1e19659cad5ac5ac9b8bd887b9239d8b32e0b75ec33d6b2fd9d12f19e5ad7316732e19e7197368426c6686cca75cc598cc99d1735ec3957932e5f8ce99631e1cad08728e16656748cbd)
(k 8 14 0xcd1c21955bd0b5cc2de658d796f3358b10b2e6cb865812e7090b1562dccb5cd8f18b0d70b72fd7360cbd8394cb1c6bb83358b066a1631e708b75ec1236745b99abb83345f8e91c68585b8518b731ce10d718e738709e6b9a6e0e317e31c2d4cb0c319631ce11ae85870aee0e515a658729862fc162669de918394cb1d235c394bf1c65b848c48cb13941c62b4e12d42b42e67092a2245899a0d096a718e52f4cf0af19a79ace0bd7241e633d970bf2d45eb421c21ca5f85dcbf62cd186785599a39470833ce50b3384b565c196c59672b5b105687297ec583ece11ae17a72b2ecc82fc639a32f456b3a0ab0c5b62e499e19ecc9a11a167c17a65db10d8b8a2f5c91a36858f5cd6b))))
(br 164
(br 117
(k 6 9 0x7d0cf29413e28c54ccf2945b4bf3242ac4f854ca533c4dcc596e2ae54cc33345bc6b8e30529925fa1605fa16594a50cf2a6668e11c55b573)
(br 187
(k 8 13 0x3a4648619ca3b5bd0e505b9d207530c799de354cd2cc3b56d0cb166166cb8e338418e768e319639c5b87396d0ef334c905b99a5b4d50cd1961f6648a9384890bf0b775c3941664099a3857d0ef0e159cc933c58c2fc2a633cbf6ec2fd1910f15733c9780d667aae5f9c6c5832c5f8e958d970ceaf662c19e30dbb0e9325533bc58c1da668c917ea98d50d51c65ba6e0c3346b18b1a322c67196d3ec2fc3943bcd546431c678ed1aa7185599b316cb8675b33ae66c2dcbdafa1da75db90cf0c365d896ec33c448e31bb28ccb59ca5)
(br 103
(k 8 18 0x5ece30b0ac66b862d2f5cc38436ac49b929438ced0cd9c2648cdadab381a416e3497d2b4e51c20e11f4b696a032902be8719c26683e9790d72d42d4778e159cc90568cd38c224bf3b40d766d572ce17e346b389790b16766c42ccdaae218b3956c583b4bf0c935c62cb39de38d530ed15a38ccb8ab58c3366fd670cbace9796302fdb962d535eca56f41ae668d6853b36b38bf01ca3c4a50d55b4bf0d72ae8cb16316cb9930cb0ad3bd7b0ad17eb78625bb32e14acd82959b5ed670e5095384295d10c95b5737143168586b8a52e614a5fac634e14a7799b0d394a66d73196ab81ca5282b4a53850b1932c665aceeb815a1ca52b7a16a11ebd99a0b35cce155c42cde8cd10b05992ab99c2b3afa11215362cbf3b5af)
(k 7 12 0x6bcb186a8e107d0ad334c92da71432db32fab78b696343c42c366b78c921e8bace1aa5bc5f464ae6978638fb061b5e2de3ed1721e1c685ac638a5c442cdc9716cc21e4bd0b62421c6f51725ecdace33e35cb386ba6e1c2334e354ca5))))
(br 155
(br 102
(k 8 14 0x21e718d754c19d5ecbc8b09792ecc5aa6b482c2719560ab59c665913161923b4bf0e31aa324284cc9daceaa63162dc768b3156aeaee0ef54c2855d3ac1422cceb57c7986b871ace0bd14a2c4e35a43265cd8f2de2e6ab95f2ba5985ccd70890529926babe0b5152294d75bc2e65985a9365b8a703a9922a45b8bd153294bf3ad0b05982f4a72c275ade026d6f3ccb723c102166aeac246459c748b78feb98ad0eb0953b49b31c254ae8639da3a49f08f1cd04491ece9da2cc3b4a119d11eb38584bd3a4254d52fc17e574ed1c257839ab7b165845845859d5ccb48b0aca33a17a325615ec585670bf0bf26d533bd23)
(k 8 17 0x648fad6863839c750b296a3c9921a47695236a1d6328ad2f472b7a03a88592a5880fa919ce3a4ad31c1ce6b96a15a0d1abace8598eb1d22c47d15d3322a4b495a152e68ea06bb5a2c2ae8fa5a99221672b2a12a112ea8918b30b32745a8991f403ea46ce8956555d17a6a805aae6729ae16718e5a8c796e718bf42c16a35c35cbf42c9197a15306b8a12e6a997e594b786babe758329d26485b83c90e16eda8bf1622464a8d88f1754d529415e27c599ce3ac2462750b0a718f48c54af616a7582a50b0b5574b31971563ac2be59a163b84a9671d224627464966284529121562d2858bc8e93ac14e919632bec9ae616942c528eb38cc7042ca75847588915a0c748ce71660b542c759c65e82b448d613ec558eb0b7ae638cc72dc21c5185a98e1d228451ae638c5697606392a0b99612556f16123cb315e918559c66a854c59a1615218e62c7d9612556935ce1))
(br 140
(br 102
(k 7 14 0x2d4cf05b96633d73196061ace919771231661522a6758bb9672d6599863a89192a0af1662c261a465884a859952324a51711122c40f2bc835ace2c4a90548ca6499e77814a54cb599e648648b51422945ccbc832992549d66b8224cc9770cf5c5670bd92ab09aa15364c255770951122a65882f262c951a4930955f45c44a85188f2a454c8917355ca533ce3)
(k 8 16 0x6182b48133d67030cad1d61672a65699ebc8d2059d2368cb584aaf62cec58e79b909515ab3aa63462f6b3abe6784a8568d19770811bc9559cc3030e0d255732942c4b380b3196548a317e75af2116b38d7294c90e50a16640b2718e500cbaa4aace1c62c4132728e31de294ceacede9aa1de0d754d731535842946bace17eb18cc9630a50528a179431e5ede52559933ab39611cd33ab89aa091af2b18bc991316a986a8c799eb081f4bb8b51660fa5285295a618348b515a177254a533c1e44a9aab39caca83421f5755c92040a339c3acbf1533bc7516a2ce5285f9ae549925756d))
(br 176
(br 112
(k 8 15 0x87ace12e71865b1629c2f4448a93ec2dcbe855b1e1f6af9672cc6747d98b2ce35a63c2545e82dc79395c90b78af1ad57c7518f16e4a8b798f394a92cd9306b96a35e2f6ab97717759d7d17d24c0da1f4b119a2b4255770710e51e4d68952d4156d78255af224369520d768cb996764d8f0329526499e14e38ceb0765fd2aec79531b159c58caf0d767c68c6b96757c38c7d8568752f463ca98b32be35c9508592a5f45b85e992b385e96ad6835a328d692a33a3a96e324be9b90dcb5a11b6b5c963c15a3a8890ca5e952b48578cf17d31e2bca7053b9a2b4654d692ab7831c30c9542c42ccf17635abd812ad699ec58b797a0d51c9254cf2de59ace18f2de2de63c678ca54844aba0538cac797a17a6a9962ba2f44781d56f11e54832c650a92b4af3ed23)
(br 102
(k 8 14 0x38c7982d4d704aa1630ce90ab38c306619de598648654d686917a4a8d510f10f68c55b1e12a63cbbafa718649de678162858a917a718ef5a40b99ae548ca1125f9d60b15741f462ccb18b16a5f9d612ab384d8368b30f259cb10b383c9863a85bc792e219481167324ad0b388f1941e4d88ea17a2ccd52242cc2b5670c31673165e8c9194a90c30ce98b1e4d50bd98633c8117a2a4953bc35a648b512a1735bcb385ec6495a778b50674751b4bf30c09531c5b90204f8ca1d5b1224bd3a523)
(k 8 16 0x3a417e759525e8550a91d42a49d0c717a568d681d5232f4b11712d41d459d6535a6481d4c305d102658cf39419e2cce5355bd1ad2e21864a83e96a07515a408b506b8ea3625aae21ae2d55d32433a4e8b118f33c4a858aba6a81f43acb50d09aa4a8f21ae408ad1627282c47d1d610216e2047d394a96541de5e8678c92a46b85f8648b32a463ce31ae3a8648549ce35c9d0ca9ad0a91925e9ce38cad03aca30e32fcbd2d432432cb51c6588648588b5075325ad0b505a996918e8992684bd3a43425a8bd06d55d48cb13556d)))
(br 182
(k 8 14 0x1921863bc798b133471848cc8b2e1ae65cf10ad0ef3346b8650cd32e1e66b8ad2d5ad0c7023ca5334d68ad33c294b116e18e15a679da719021bb2c65f8ef1960f11941da5f8891965299e17e6b8e32a41521deb49122d62162cc1e25299ed086e59b48c54d772fc1da6595a21635e678679da64c63d7716e2be19ea9b427197a33a6b4c79af1cf0bdb925f868dc939ecb86790b38c3543a47996a2f5e16846743c2cb82d5e16ec71b42342daaee0d51da918e4aee1236edaf6255d)
(br 218
(br 112
(k 7 12 0x19e448bd0c33ec5985e99618f23c8789195e15ebb8bb99e07da1e618878af32c72428cab33cad6ec32cd7833d8f6f4b48658cf18f19b33c79b5e19eb4ac621ec98618cf156bbb2e19b4bc2161ae32c976bc68cc9085b5eec8ab33c0cb1566784a95eb1865867b1ec5867b3e9189795f1c716333c6399f63d935cc54c55858d9b0a554ccf0664a517ab49bd42c2c642c63d53294768b764ce3)
(k 8 15 0x5e8e91da324568b51aa0e31a4a905e97e08f2f4cf0e325c3e8d50d52ca5a85f8cf1c658823c42c971a45895a7282462f4ed1aeef8678d50a93bc19e5fb425a41da5faeedd86795a2462ee1e41e45dcbd48cbf3942c67886bcd099e728919633b46ec65aeecb8312bb9d53a42465f9da0bd3a4d710b0ad1a12fccf0d18b15cc56b260ef0cb33d731532c65f83c95a918568bf5dce57e458c336658b98d7ac68598b33c33c6582d4bd42d69087a1657d93067ac654d7738c336395bb10b1cacb8cd9330c75ac2a58b1172ecbf06b9d22b442c569ca1f6394394cb0a92ec8597eb1885867833ce50b518e5e8bf42c55ac619ebb9c602f4e533c858c90e532c638d52fc6b86ecbf3bc216728bd38d536f4a5))
(br 188
(k 8 17 0xe107295ade8c71ae6747182f6ca9e50a508b94a4a8bd335a137a0e145d632cc3bc31eb99973842dce31c512a7685e86fdfd33a7159937217a63dbd2956902b4ed32c2fc42c5e9960792b45f94a7280952a4c314a06930cad394638c96542cc6598f0eaadeb98798a90cb5a4ad3852304a85dac62a6de94a16aca81e4f11de66858c63dbd65c65169049032c692cade9b91e4e50a566417ede8e12a4798ef0e5152768324a52f4ad0e5342162324ce8e51231ca4a835e529ca56b2a15a1e4588953261b958d23076b3663cca9c5372b49c21162546b8ad12f2be63cb59663bc1e4bf335730e2993294b18b18b199ad086bc395a116e8599b18954cc7b2a1a158cc785b855b1e295536f42aced38ccf)
(br 200
(k 8 13 0x384a90cf16519ebb9ca1aa1ca1ca3a4394ad58c648d72165283c92312a5dccc8a9334bf10b1bd33c1522b4cb0cb33c25c394ad2cc33c659862fd230c7b7a3b432d771890678cb624a90e52b46dce79bd30d23072952d0ac63426f59365c0ad6e4e50ed1e62a432cef3341965499f1b1372b78feb1e708ea9951a315272b422c62c670b26b98a9843c9794ac98b30d0af6342cd98b2be0c99af42ca518963c6ada11daa9842cd7b1e326cd8c79566856333ce3)
(k 8 14 0x15207535c0bf48c991232844e9aa2ba4a8a915a1a13244a9d2ca85982cc8142c2cc678b71e63b48905e9de31e1765f9da9187185eda12cc2cd930e35dc2666fc890ef5cccb87795a918ea1462ac224a116616612a448a10b32fd231926a877848cef1e6448e31aab299a06491238c4baee18b724df8e48952b46659748c2465dc16ed7b621955cdc92543624a95a3245499e1df376568cdb2e17a31e71dad72569384152de8c5ad248cdc85e8eaaf62a5a11c932e6fd991b135631ee49a11bb7546ad731ab66437a858858ab19e708cb38d530e332eb88678c990b2f671838d7b2ee5f97357ca5))))))))))
(br 164
(br 140
(br 187
(br 190
(k 6 9 0x12a32c59ccf0e719e718ad0679d609b56ce726e628294295990deab6c09d610e5643ed9915b604e73240c3724cc94a15ad486299d56430d8139461c3bccf0cb30e4cc64864aba75829ccf38ccd)
(br 172
(k 6 10 0x15d66c5599667460cd195d14e9b86ad37346598ae8d51868f8608c91aa2c661830d636e4fb1a326e47c60d5b14e5b587)
(br 217
(k 7 14 0x18b1968b8b391733458cbd98b2ced18c59674cc38c9996f04397eb19f62c61f66a96517b55da91333760c30c30c32dce51ceb1875a667d855cbf5ec3bc59b161332a658ca516360458da932c1d6c58cb1aa3bccd6bc55cd18d1ac66ec55d8b1bb38c21c38d6319a65b361af54d87)
(k 8 15 0x13628d5b0a33ec1664dc7dade7589b99a32c1d4196594b78ea14a629d65f8cf0bf35431460d8114e1ce1667587593629c3ccef0fb1aa6590e18a354bf1930cb3ac30ce51c60fb28c2d4cb0a330c32d932ae6a8778cf0509d65f8a31aa6489987798661c679e652856cb32c633cc386196a17e3bcc907798614a5a9aa6682744a98a17e1633ec4d95b30ce506287d3acc919e38c62c558c3ab616347c594bf13e7d9aa0c3274c084494a6582cceb186354cd2ddd70950bf2dc14a5f9170e316645cc135463861cd530c29c438d533c2cc6a8a132c3acb50659de18b21ce705a996758758d514a5f9921960892d4d50c394a678674a50a759cc30d56a4e50738bf6a45298a0c393e2fe619d62b6678d533511))))
(br 173
(k 8 15 0x5baae2ca0c519abe8a52b218a64b363542d4352ddb5e45d8902fc8f8ef6bc5f4ac852b4a6288f996cd8b330ccf0fb0bf3947587785b98114a8f85a88f94a3025497e23e222564529de08f5fc8f96e16618a5297e6a98616a7185fc6bcbf23e2b2779866682fc604ef30cc90b745d83030e779aa618564c339461c2b2cd9aa19a295af21c27460d872dc2fc03794a619de14a5f9812b26a8d796edd8dd99e0a30c52fceb0ef33461cd5325530c918209b2ca618b7394be8c50cf0b339434ed19aa2fa2fcc50d38bf3149b09b1a71365948717e648608c51aa1aa6498ed48315c50deb8a2e86485d5f4324896042de4a8d50b79660f64d98317e62858c990bb1663045b9aa3242fcb797f314fb564e7)
(br 117
(k 7 11 0x17f60cbe9892cab9835eaeb3613372c305892e67983349f60c67ade2ba17e13e5ccae99e1ce64b361ce618cd8c318957466d3337e7987983351f2e661827cd739d8355c27462cc3a6e35e61cb989989997ec58b53243bc6c4cb30d53)
(k 8 13 0x2a630654cb708730c7782667790e2942bc951ae79823e61ac637a10e61aa6728578c308f1de438b197e1aa21d6d39c35419277986668b891719b08bb12c5b5e19ab986bda35ec30ec58669bd66c66d7b59c2b2dd877992a999e033d9b564b68a515960d732de18645c30cf315939c2f62d58322e08b94aeb91166c295712b26aac6069d594dcd7a660d718b38c142619de1ae79a6652833d8b45c4dd8754d8513713754c54c2a65b9aa32430e59c8faa6619170324d72bc324ef196799822a626626e5583eaf645c3bcc31633ecc139c23e61cf30d745c58c69cb19f65ece72cc2a65b84cc77aa66a861d5330c35459ca9b0e2c661854cd74ccf31633163ec35cb28b19f66a8cb45ca50b98cb45c59d8733d93))))
(br 155
(br 133
(k 8 14 0x17eb98b2af637ea98aca622a6d785cd590c114aa9b261c564c714a9ae61a754d832f65bd851930ebb26b3852af6072d7f27c615835645fae65e47141ad64ccd9775644c5832d56f2c2d180b72aceb3142bc60ca984789893e2bd593145657d39c2f66a97e384161144951d212627c12a6096e136628d514a3c8b39530895643065b9571aa294a99365a8acb0a2de16a314b71aa2943049f2fcd70e709b166314eb0b316135c35ceb3a439ca30a99d65f992998ac8bf0b985ab96ac98a3842b2e59822e61ce3a427cb38d4ade5ecc11c2bea6217e649850c596a3846a873874b163ac5f9923ae2dd7b5dd5d)
(br 121
(k 7 15 0x16147c778c50b09ae4f9823266485999a182294d522c0a530a5a81eca50a554c2d4b093e594c10b296a628a9993324d70c539c30a11f2d59335c2d48f9872ccd526c089166ac8c914a6a87698e33431ce12ac146708c109b3144c46099a1851125a9aa5d88f862d655bceb)
(k 8 16 0x17e18e2fceb0519de1deac9aa394304564d538c334649c21bb1f62c6c297b1611f6d79aa1da55c35585624564b093e59426c3b4d50438a11d72b23c895354649f63a412a7d9c20ab354bf0558fb5fc579c63ad772dc2dc768d50cd04f98531ced1c20bf4cc284c99da6a87198517e1853b4c72d431cc90558614ed26cc70872ec6b8b76bca50bf05b93618e334ab0ab38c2acbf0b70f65d9da1c618a62cbf61d771111bd1924c8284e317e17e64a661ae324b5062cbf3345dce318e768ac8669594cc674528ce99a76981354c109999275aa630a624b297d2b216a16a6283e8bb0dd83a95e274893ec1da2d416e5d84eb067d9124d992bb8328cb9651f45e5530ce9995dc2ac27cfb64d591af1c56241dab1864ac2715830bdb5ebe8cd977565a93045ccbd9533ac5f45082ccac8cd8bb4c5a32d4564304ac85fb065bd311536145ec5f98b5dc6bcb34cc2b2608c49834c579444e7)))
(br 135
(br 187
(br 215
(k 8 13 0xbf42ca987d96e7483ed8138421ce705ecb347c216748619ca5f874917186186728669c26585f8e11923a4fb1533bdb30fb09b55c978618cf32c3ec930fb19639ad1861a665287086599213632cb50c93ec3ec659865bbae0c956c264678c30bf294e51de38511070b160e71e28b85bb46376c385b9f6ad8708e74cc4cc70986be8618ab03766fc7b31c55c5b976ad93659c1267488719a7784489b3ec55c5b85b8cd54c2eccf0cd2ac9786ecb194a33cc32fced)
(k 8 15 0xad85ed6739a5fcd18d58d497f32edf8cb9ab734db9a356d9915b6ec3b58b16718933aad98b10b3460c556d1765c57468d17584e69d2076ac6bf8e696d68cdd87d96d59c614b6b1605296a45c2dcfb58cc588baa621617e8bace748b18d1af60bf45d8b55db918b2ce0bf26d5715747c7d822e5faae658ef0aeaae216d19c60cf56cb38f62da19219259c0f26498ad68bfafa47da91a968c28478b0a23e3ec47da30ed5fdcd664182314e70e7264528e115d0ef39c5f99227c26c6384f9b332c6057d45ce966c39ca996d0769d239c708cf16117e5b4c962d87))
(br 169
(k 8 12 0x30d731c262c3b447ce16bc38c38c6ec9b66c3143168b9ae30d85072986186324ef11732630cd76bc1c2c28324d76bd8729447c564528c36e46e414adcace14ac5861a3ec985e4d711729461ae6326c385f8439de2942dcd39bd35c2f6748ef11f17e7699a1ce136324639da2f261877a66b6b5e608385791da35c35d6718738c2945e4649aeb982d4619ca117294294b53c45ccb38c6b160ab116d7a3e768769925f99e33e17e3b435d170cf98e26ce70639925285a8c93842fc6299ecd8bd8e161c31c31ca50d73843b4cf07b136648bc8d6b3222ec988b8b5624324b0b0e192334334bf3b4b76bd5b)
(br 151
(k 7 12 0x5fcc585f4bcb16ab8bc8385791c52d5310e13ec38c528ed1ca2f270b0a070b12bc9a3336ab8735575f45e41c2538ad0bf2945989b6bc192c99f614e3947398ab2ae619a16a72830c68ccf394a50c09bd3957d0cf0d1a1631ca5186788558bf324324679da19218e33d8938567)
(br 133
(k 8 14 0xf10c1102186788993146a4d7874b2e6147196a088982b19570b556dcd06095b3a4c91932b64443a4889312d438cabb66cd8194528e16942ce728e10611c2264e92d41311d433ca51025a8c33c5890c118a3c41f4b51921927088b9732b652aca0cb2de6ac58d932f666d971855fc6144cd935ccab8cb97302de5ab8acdaf2adab235e3ae16a67862aba35e8bace64c15a708d485b85b9ae21da31a333c68cc914a12a708d18d19c2e696a0c539c26cc70a50a5314cb0a533c31ce10b509d384d745d5b1af1a7070a626bdcb5cc385674cd7d)
(k 8 15 0x61dbb62c35c538e317e2ba65aae2aeb78c98d1b7639a575572f2b981ece30d70b529c6289522c5f8ac8bf32d630a50d72d4568c523e146658ab97ead86b8c4aae5ec2c219e4c557193565a72cab9862cb31c6b195b0d72c61ae33c5daae2624d867822c4dac6b995738c38c284224ed12a5e4628438e32d4c708f68c55c5a86f35c31c09d3b47b12e224b509d0f612eac83db7a30eb28893243a4c526d5b66ce7033c62473b16ab855d9b59daf070996c982ac30c709f6c987d85599e2959b58c18666d63163625850be99e19e3342dce90cf18e76b120cd9d2638cb1ae33c66c2d4c738416a6b8cf0668e12d43857d31d891ec3842e65b8529c26baca1ad04db02be84db36136b89892d413662cb50975f4569cb17d146cd81d25a98ec48c3ab2de82b4c718ab28648b5384e756d17)))))
(br 125
(br 151
(k 6 12 0x1866a8c964c75b526145f8314294d51c2c28c119259439c5b96519238c7085b9aa1d3564c364d731931ca38471ace1c659d77)
(k 8 15 0x9b294c982d4a5614b98c29af08f8a7196ddaeecd8b0851b0e2fc1ca8d97f34e13a17f5f4b55842958560c2bd730352d399347c6fd7f6141cad38a32fe32cbf2e6cdab62c22fd671332c63846a84f9920e51c2c19865580708f6d795e1aa3851f2fe087354bf56c3256f064cc2bae6a8b7b1238563060a423247083255b61d770d7870a3ec185fc23ed297e585830c0b06306d487297ebe97356cb39865b8306b98b7afa609770b9b062c2bb9593245842dec9ab2336bb98a17f6cccd9af1af5dd6339c6ec6582243056114ab782b2eb8cd9c269ce5adeb9b261895bd851635dc694c399b0bb8c72bdbf1832c2b98448255730659da4495e0c92bc13a74afab0b5e1ce5c45646384eac26186a5cb186c48d19731cebe8beaee0ed28cb98c49122959b5bc624618e70cb3a458430d771ce648348e73b42942958319234e32cb7354bf56d17))
(br 120
(br 195
(k 7 12 0x12f1b959466cbeaf667b7a4c4334b889799b46d9359cbb8262539654bcd38d992f624c1ae609f5cc678c6867b1631633433dbd6bcbf0bf59c778e354c0beb12d78d7aca8b8678ef05bb9ed7aa635a30cd78b75dc17d26ca99862a664826cc322ebb85a9ce74845caf1ce30c1ae355cf2fc7791f60d5b)
(br 205
(k 8 14 0xeb15b2ee6a8c902fc9b354658eb1c68586b85fab6738b9871aae1af6b46a8a5116b18d7ab65f41964097d1892fa45ace6782de6bac65cc69cab8649595bc5f4cf56c56c5cccf2eeb382956308f0d71361652946697e64ab62c65cdb317317e2ee4c5b359c4c4b9b8ad898635e1a7624b294a1823344c563326ac864c98ab2b7827cd70b50cd6bccf1ce30d531632a664833cc99652946c435dc54c5670858c918933dd70ce94aacab6bc8678b1875aa655cbf0c52ae658b68c514a5dd6704b98623c2d45299e30657ab604baae14eb19e619a2fc2ac4f996a9815e4a9122b62ae32cbf25c2948133d1f3b41861022245957333ca71532ae316bb8b39772245dc970b994a58d851bd09514a55cbbb160a56bd7333cbf02fd536bc14ab3b2618b54d8535c35c39c6495e0a5324bf19e1571921aa5297e17e738649ae0d793625cbf30c23c1bcbf33dd706197e1367385188f12a678d28c935d7d56d17)
(k 8 13 0x17e32421660cbf30c14a254bf33c26ce756c18638d0b1e616a67ace15b19e8f8bbace2ee55cadb1660ced0638cd0bf35c3025298625c31c1362fcb735c25cc36bc326c089739c35e5299ead819a5f85f9ce33d5b18b5fd570cf10b0bf30d5b59d171891af59c6055315b59439c59c2957d1673126185bc4f96aaca162b22b6c4b4e1860e34c5594bc56d8368c12f4c4750e89ad56d830b754c12f715a535a615591595946241d2c4a1619e978d38c2b8a6e5591af326b28d798518633cc6aa652af212e2a6314eb14a768a99651670bf54c295652fa678ac9890d759435da764c59cc99832a6565d90a70a71572cad79822cc2aed78b28b2b1ac599ee585a8cf85298135d530b55658509b1a735c31c30263b5e578b297e18ebf8d38c733d5b45d73)))
(br 115
(br 185
(k 8 15 0x6b9832a65941a46bafa0bf42d81061dd31d22166b8dcaf2ac9890b796661d6564c54c3b48b3521da1de12a6bab2c98c98bf32417ed78d75f4cf0e98b30c15e46b84c9d2ac9633121c25645657914230e5baa63065646189b3b5850b50a98b53042545e4c996aac860afa324b29ae16a2f62d4bf28416a648bf26c2d45f86baa616a2fc9b3142fc68d7f1833966ccb2ade599d611138ad28a11112fc13e69cc556425e2166b8e317ec19a7038d597159b2d42542fd636241826bc5f8d198a99afa98869c779af60cd183b45a936c49651ad3462f268d9b17f60c734d28d196ad3ab21a94446b55934a2a6594c95843a45b8b79172f2ac84d9da638d18e930238434ed48639a3384edb5e0cf68d315f55b)
(k 8 16 0x5bd330e935e35c77aa61cd444648cfb462ca37616e5faeed78648708b5564e9088b5e1a96bcbf33e3bd8356c38c0bb17e2cda30eb6bcd71deb78cb833c608eb6a4575810d73858b0c58eb2fc718ef6ec5fcc5b0637e6bd7b55c2d4c0866cc50c57943159d0c199d332628e95642a45aa6235e266629316f42d467b02dd86f45bd593143765ab02d2839a598e32d40ee619422b4e10b50c5564564bf0b7946564c0b521662b4e132415e2fcb51a91c2bf8d4ade2de19b1d53c6c0ade0e9604bf2d42fdaf68c15e608d716f31435ccf1a72fc66d7f45d0b56d7d))
(k 7 11 0x678c31c20cf60470a164bc3a47792f60c19e1867794a2de3b4cd1c2a9861ccf59445c6b50b2ca2ca2b277a5e0cf5659b12f5f5930b709f1b130eb78618ed2f25faa62a6798cf17f0bcaae16ab79ae2fc2fd5342ceb1a30af1610ef6bccf97f30c5fb060af17e748d545c2dc658c39ae2fc61c5fb5e17e17e61b3e3bc67aa607f3a426caf19e1d25f8e142d5b)))))))
(br 155
(br 171
(br 174
(k 8 15 0x1a32f618f5ed0b0ed1923162ca5d85caf6738b995f0bb3363255368466c1ded398f62ca99a13cc1ae4d8e334a2e6be8c92f68598216e3cc62cbd9ce0be8bd9824ab9618a2c4971790c11d9159305c96a4c096a3ae136b7992858e59bf54c39c5b99b1e662ca9b5e02f4953046296a2fc42ccdafa28464b4275866d652fa16a33e6fcd396e6841ce334c08e12d57d19285ab64c41365d83344d99d2f2638335a93125e4bf3b412a2845990b31c5382b45896a5d9c21aa7282de639360c917f3149b166858988c4995346b78c0979312cfab615a0379aa27c7d26c1ac5689f02f89f254684b0a424d98a2845fcb31bf2fe5f9792ec5fd7b39c1bc1361624798a3242d4cd2dc4b8b99a31362e6af8858d19765bc8f31c0b7142629ce1592fa629621425e8cd0a1324bf02d450ade31e4799a2fca73ad23)
(br 118
(k 6 11 0xce9162ec759820c4ab662d210bf0bb48475aa6026ccd2ec5f8e31d6a9862db56259903ea422424d8bc9596647598b39d69)
(br 153
(k 6 13 0x72c35d9b19f39613639c5ccbb66d2318f42c15f68c485832ce246a9976b0817a589990315a319966cbf39c6eccda1616210b5cc5f99d665cb1bb63c63d53564eb2b60e148c35cf305d9ae3062b4c50c52fc3158f39d31)
(k 8 18 0x176336919c21761aecd8eb3cc63c1e24a8c97540eb48dcd664bda1618a2fce512318363cbd8ac854ceb2b6b0873a62ea839d8f2a618a858e11592c26a9ca1bb1cb5cccd9ce5ec6b839d6962c71a42336564624394ad9ce11f2dc90ad22fe47da160c31673b1e1621762dc5983ac4d98e4848f17a738638b11ce7083145e9ce5f866c5d9ce4f82ed5917e7289084d8b939c708e5355230385232ec624eb2f6af8b083ad617549088fb1679b465a83cc63ce74c4a9835d5318f16e738e15a42fc63ce70e72be54cc48718e763daf0c968448d315ec6242f6b29ce0e53841ca5fa46324332df8459de73b06ad8a998f17b2a6af8a99e61bf0e517a7395f68cc48b0b1e17665d7b18f17ea9a4675858467d691c668583035dd315a15a4db1e31e718dbae62d2c1aa619f5a59918356c6a4664c7ad2c58d49610c738d7b42d79))))
(br 172
(br 169
(k 8 14 0x6b8b998a574f2875877b0e1e6574d71da19924262b2a1da8f8769730cfab62b6cc923654aeb7624674b9a0970bb3bccfa661aa2d55d03cb3e3bc38a8caba181464990e706b97e39dc53065a85a9da628de87696a69c6b8e147d85087b4e18a3a4c2b3e1b760c2d4e965461435cb51d2c3ac22ee1bb356685811a163cc9336464192c195d0649325eb0e1e61926855d6542f42f4891820a57344f8b716933639acc9832ac79033452b323c97e18e38c5f8c53c40fa4d8e917e649da18a336c18748c2b0618acc8bd73460c60c7935a484cc8bd6e46e439c72a325fa66ce8146cdb7e12ed3869ce792ec395d04d8e33ac6855d63c306df8aeb4e63d8505ba1e21ed38d098547c614dc9a163d7308c83050f38de164c464176d3b0a48c6fc465a756c18e3351964c39cf115b2ba18a5e992193324eb3bd79)
(br 173
(br 133
(k 6 12 0x6b42644a8d69cabc8628bc932c284a85bb9a33ebc81ecc709535c71838c95754166739ca1ad1cab796e35a5fb462f233e394c523e0d50976fdc53066bb0a5a999)
(k 8 17 0xd39aa5dc23d9b1ad1c21aed3b3e18ec98664718e91c2588715a30fb1da1f670b0a6a8c383db0a2663ec72d8506aa3ed188f8c53b4bd1873a43ec3eda30e317e614ed665772dc68c314bc8fb06a9da90878c6aabe6fccfb46664b760c18a4084096a1721aa384648f62f2328b50cbb8a34e3d96516a62b5a0b169cd18315a71ec5f57702fda37159b3940f6d1b6e1db38a778ed9c51c22d59f6147485e4ef2be33ec2b062f469c708d39dacc9ce16a0d38b34ccef17e1ad30a779f62dcd50e905a9d2638d38c715e7787497e6485e85e8779aa3a5ad3326681ecd516e2bc16e6a97e7283a4bc98e11e598354c29f62c4b7384664665971972de6fccfa660ef3ed850c71d2665951a71a7615790db9662fc478b708f5bc23c5f9bb67da339d23))
(br 177
(k 7 11 0x2be48c7982dcd51da18a5e4598574c54c4e70a71ae7993630629c2f43cd730bbb76bf86ed7765c4c59b57430a8f9733b43cc7186fd9b39c1cecd97a60d792ac2deb9891afe2be2627388f9e6d18d0931336615791792622f2332bf8bcb36918d1aee16ac2aba14a304ed2ec2ac19948d7f32e336376bbb0aae8738e14c4fb)
(br 185
(br 133
(k 8 14 0x6b5cf18f64c951a939a63ccfb323941d2754d492a39430a6a5d505bb0ae68e688fb0a3a5ad04a9ae614e568cb50db9bb63c729851d218f16aea85a86690f15e27ca76b43426b9c5614254749852fdcb0e560d870e70eb35add8ca85f59f75cc18d1b96064a46cfb325b82cce719d664346e599935d93070a626758f0b51aa13e6bb0a99860cc796e1c20b5255d50956b4f3074b1ec9af21cb09f1c22d53118f68491b7638a38addb0a1d93a67583adcd33ae585a8e117d3153130abf82d4e7098afa31e639d631ed098516f2fe3ac72a4619239473cd717f38dcb05aafa7496e1aa314648989821aa25c64b9668472c6a5a12d463d853cd5d)
(k 8 14 0x1a10d696535c6a9e62627386b83e9311b93466b9ce17e4d8629791832fa65c28c8b39c13628cc51d25f8ce97931d230c10c1246628c91aa3342ba306bc9ae13e324a719a459e6cd8c98e51c61c670866cc519b17a60d9d19b47cd50ce9933042cd850b54c4b49ce16e326af99b053b3a79871a62e58c787398a18f674c3b061de919310685833551f6ecab18334e1e6608384f30b539d851850d533a798c2abee5873879b0666d3104cc5aafa738e119a0e139cd51d20b7384574bc9ce2de7495f31c2f2648d51ca5fa460e72d4674ed5a4bb0ab07b19b31c64862aca2ca17e6496e1920bf2dcc52c429ce148c396b28664d763c5882d4d723ecd8e98e116f23ecd94e7983f96f064cc55bd231d30c548c5a9791565f857476afed38628d763c2d55f39ceb))
(br 175
(k 7 13 0xf8b0a30a0eb5743947497e332584bf9f6d5823cc998e33273cb30eb2dc13e648e51c21bf614d53ec3ac3550b1ca5fb469187387585f8d71ce1ce75b4663c8f0bbb3a5e45e4ce9990eb0d53ed8568c684c2b1e5b87597730a1d6e59ab69c71413e2dc6bb46216e9ac230ad48d49d3675934cc3ac3ecd387db2638c70b0a3962f4aeb3a5fd9b0ccb3a0908e55fcb568c6a45f9da17f6857902d5cb5fcc9b0a0e1112e599f05bb3ec28e33ed83)
(br 187
(k 8 13 0x29c5a83bc2f4584e92625ab4630a14e2f59d0bf33a352cc9856ad5d0d4aba32e68d9f0cbb366ec584cbb2668cef0ef614326584dd9ce6147095e13e0e927dab15ebf9f691866dad0bf72cb08ae86e59b63c18a2f4668bf66dad0c16659d0c56144643cc5bb9a38c5f8cfac20b32fda90f30fb2dc5f8d39c6c2b5609f14eb787d96e13edf85b85b85a9d28597e1e627d8f68d331971bf6a4734998859bb6fc7ecfb614615d506accd9da3edcd1bf0bd1dae6b5265cc2b320bb1cedf87d8e108f89f0fb3bcb3355a909f1da3ecc709f09f33e7d86aa3e5b8638bb1de6687d8bf9ce42ce305da4612e5b8998b542cbf68d83)
(k 8 14 0x1cb3549887598313372cf31bb26260c598eb39c63c0e7675bb1996a463d6160c6759b64c65c32ed1b8a1ad715930e51cb6b4ae9d23aac18385336650b0d519733a6ac6ac64dcb3ec3ec3ed9d32ecdb5a352192734cb9f6cc85e8ef5e416142cb713231c4ccbb0b70b742cbf07597a66d790589d642c2dce71660e96b4908bd31c39c7293e0e73142f4e92fcb519b0eb384a70b70ef32411e2ddcf3266385d99316e6a9f6d18539871bf0bd332d58cd84c47db36f58cd8fb72da95fc714d585f97abc839c5fb9a4643ecbc9d56a5a357523)))))))
(br 174
(k 8 14 0x33470b1e19a608e2ab661419a79831d2339c334629da185684392c2b026a8da99d1da30afa9c2508708c5b021af624605731230d51e65c8e10b70bf48d8162dcd0ed1d61ca38523079972604c15e46ec69c385b50c13cd7368448c32a609231d6c78cab42b0835cc11d61af354b91cd2f431c6b9c2c296a1af1810b756cc50c52fc6b8714bbb02316674625af654c139c66a320b9b02d084d84d97b0e942d9d06ab3a305bb0bf1dec5aee0bb14222c2f42fd0b26ce709b3b43bccd1c291869c9b0a335c62c1d43296e19abc8859465f9610b93bceb0e10668f626cef1ae0ca284bc8d71d2314bf56cc9)
(br 176
(k 7 13 0x629ce18a2225f9ca1732dcd70609ce748b48c99ae5e82fcbd0a939c63ceb32438c7599a16e27c878d097e05d9d26bcc19ab63cd0b2a1c225c44464ab619260863cc71ce918c79d6bc96a16e334384778e717e6555b07912a3bc2dcd717a2fda10d711138c35ce125c64c74da11fd0e52dcd50b52f4c10b53ac3bc5dcbf48c43c4f82e4e919a3546b97e3ac2ecef32533)
(k 8 13 0x1af6c4c0b0e05fb0e75b221c62d464863d196f43245a9bd2fc1822d4e3075b7a8cb5e1ca232758e31ce2221ae2e4c91ce4c8528e122232438cbd2d55b0b99d639d235e417e7586b99a18f62c4b8c5ae63acf31a738c654e701e6ca9ae2e6738e34842fc735956b42fcbd0a52163246b4eb0eb2f42e4e70bd38c1c6d69c2bc8b182858f2465c8c394ac296a1cd30a6a8d786285f856c97254d56b45e97218317a5f83547d18a295216f416a648c5121121674d504a98e354e3654664bc82ec5589f7347d2ce64469c735bf0ab16e27cb3b5a2f59d077ae635a60c254bd26c718e28f19bb6642dcbd2fdb53342e66384b9c6614e13b569)))))
(br 140
(k 8 14 0x336bc9822f2918918c92f2d79910a5614196648e719b21cc786a8274d79aa91848cc333423c4f8a30d526c6bcd717632cc16ed6d030a664d521cb0821cc79827382ece714a2ad796bce30b130a48c19617e649d639c6bcbb873b1e718c79231e639c2465f992778d79aeb68918d79235e41767790f17e649715858b08715f30c30cbf0162668c914ad79867785b8284ef19619a32cbf30c10e778af9961962dcbf324eb18b35e6a832dbb0b75e4e307d0a13545b86a97216e5e45d98a11e3765f98617e314c939d5b056cc3176778559ca1aa2dc5d8ab38d67)
(br 176
(k 7 10 0x2fcad87185b9961a156cd72d4b38ad86848f6bc778adabec385f864ccb2ce19356c659aeaf8ef3240ef2b673bba2b6cab2232261c1ce5fb5e0eb1af3a4bf62c17e65ace35e1af32d8b06a8d399265b2661c32d673bd230e507497ead857cc3ab6182649ae1aa39c588ab38c61cc58918c969cef0e937662d67073ab626c778ab04d9de6184797e2222ace36bd0f)
(k 8 17 0x63c61471b421c6bb87185db76d78c998564423c768372dd8ad32cef1bb0bb216d7852b2262c67cd79da10e196b598b3bcbf48c35e68438d936ad5f1771620644e52dc30ce70e76bc8f0508604d52d464977322b68b686eca5644d79d21913b4cd0cfb76738e6991394bf021ca13226584b9920ad2841426693613a2a42b4cd324c309b0cd28c17a439965f9de918738e318535c21cb797e61c1de39d9f0e71c608767cbf66cbb98718735dcd0668d51925f8e71c635daf0cdb325dcc2b22878614cb0cb1af33e66c619d6192748659aa5f8e71ae1ce2dce357d5b)))))))))
(br 174
(br 114
(br 172
(br 140
(k 8 12 0x32e0795a9635770c319ec28bf99d19d5dcc298a2be3463ace70e75dc5f45dd8115f67457d8530c67982a487158534a182ce83ecc119634e33edd9a533ac28dd9a50c1675775e425c6757719ecb8738c30cb0ca985315bb2f2919775fd47017e58d7f314609ce0bc9872fcc50c1af25fcd72dc5e4cb99e0c55e45e59d06597f1c6488c1614bd0b716b33d674fc22c3ac68cc130a19d5fc2dd7305bb3abb979302246be8e2b0a62833a9193f3142446097f614bd39d37)
(k 8 14 0x59a469d84e52319f614b518506fd23615391855dd7d0bf0b319657cc29872d47da7e182684182d187db7665cb98254d5684304ce83557369d856945dc7d8c297739d7d0e73141a12f2e2857dc5634bb92a17966cd19a90d4aeebe8beb4af28e29a1136794b297d2ee6285f4b9b4e17357d1b1d110b166e49a95fd852d5491672fe5cc305950bf9ce2927d82ed855cc9196a1ce69cc193f0c19ceabb4a9882ee3acc51821365e45f8c130a91afa15f35c48caf8c2a16bf85dc91afe614c50d5185315a7062ae60c548d7f2fa5e4685810d5635572d42decb979075a1657d731951792fcc697d48c03cb0a9197335448cc517324660b3a2be48cb186b99d177704c2ae69c83d65f57317d17a3857948da769537))
(br 116
(k 7 14 0x1415845886093f2dc12e2fc578d72f45bab617a0f63025e838cb70bf96e12a23cd72345e8b093e6085a98a9b86045a9ae87812e5aa1e6582d5a132aa0a162620d494947cb996757c2fe59cb9abe599312d42cc524a092e4c4bf0b72d60c12fa46a924c40917945258132abea8e262a093b3ecc3)
(br 179
(br 140
(k 6 9 0x133346569770b297b6a45dc584ad654cf030de5244bd5042fa17b5f57730c1815ed7d33c33c30c679655dcb75242d49181855ac9116b654b514131266d2333d3f)
(br 160
(k 7 14 0x19b5cc9d8f29a95ec3765ac538b597e678b709732c6ecb35dc6c4e0865b3262431256b2a2fc1660aa244b12b42bc4c986055cb12b4cf2f46a8c497732c244bf6a5230588245a97940ad33d2365470b129f86782c46d4bd5ad994c4246ca86d4790525b51e5a91e12c2ca96a0c319e4a8bf292584584d49aa488ca9322f5a1)
(k 8 15 0x32d491662921569f86a8c32ccc79f619e0ef0cf2b53b6ec2c41666185b99e11277a7605891267aaed4821ccb0b317a67a7e13f33d7317e91870a1e24606795a70848d65312684bbb52615390dab4221e66d892ca1c2c185b8678b76bc625a157d490b726e2bc67815733da930a59a4616f2dcfb4ec57c2d6d497930a678b70b72fc16eafb5e3523ec85b0e2beb99370b599e0911e43526149133c634af172658d48b932a5fa469f96a2161a90d496ac2abe2ac678b78614c33bc1892cc65470b62166c095a67a461867da760c11862ee17e6188596ef2816af2a1e679222ca32c6284896a1864c8af977305a90254cf2b4e1524684bc96118f61415a2540d291962ec9a10c3615a905fa46614b94e57d)))
(br 95
(br 207
(k 8 15 0xb116ed2ab65248c8a4aae2ae9b94117d2a60c56953927e26ea0b2a1aa1aaa488c93730458b021a15846b8b59731d6c5821d5b28299854cb715617d17a62a469b82dc628eb30c5585b95f33c2ae09362c65abe56cb51771ce60a220cf57cbb9aaa48c19a911e18b5e4bf97323e2f2ad9372dc5fcc193748c2e656da916eb58e34fc9113905a82dd2318639da54e55b0ab1ce3169195f4dc34a29c419192dcaf8e34fcb90bba924fc16ec58e72e64dd53062dcd2e6a9ad616209132cad50531)
(k 8 17 0x23e9f8738d2a72ad88caa62a6998b0a821663ac5f418abe9860c51663acc31a7304b70468b735caf8ab0f296a61a2211f5dcd5524464a0aa61a123c5048c84d9235fcb988cab647cb71c69f9222720b74e55b2325f49997218608d30cb70af96a6a8ed0ab9863057d6042825b97316b43c56c2dd7339c91a621632e64882e4c1a4633aca91f2f22eeb0a723165cd3126e1bb2445cd411195e41229185baee9b891b021234dcb918706fd8b6ecb9a462e6a09632f24dd3154c3b4918608b98bc97f4649b95b262488bc9312c4504488d20ea4c44c4b10d262862c95079232628b514e232674584c5244a08658c52b5952dc4647395f16e2fe5ccada2e3b44dd236a42dc769232e45dce34fdad))
(br 193
(k 8 16 0x8c88585257313126c2fe27cfb11e181524b3464292598ef102b09ce1225cc4d9da628af9411f60eb0599226054927e2c22c24789f936ad96a13b1bcc11734c4e735c136156b98be89b39c6b56117d464c504ed7d39cd72e416a50561112708a48a49851aeaf859a1e04ba8e8f9392765ccfb0c2b4a11e3ed870c29f65257d1395cd5b0af97f0b513e8fa9223e2b62927d9822b64b85baee172c2a8e8c861cb9a92988bb931504c302cdcd43c3ec615230b343c166878fb24616e2e54727ee6ab62b6b985c82b65b9f6a393f47c1c27da92292a09aa16a304be9410c28a3b9a6aab61de56c2bcad9f661456d7330c98839c3bd2356c43cb092315b6157d0ad1872fab09f65cc9898a21e0b518225cc30c34e4fb47cb1)
(k 7 17 0xd526c71851d0f018a5a98611e5b8cf48c878bc88d3ed5b0c3a8e8f8bb9530c096a11ac2b1e16a2dc62a469b81aad8a6e2ee614ad9111c2cc888ac226ed49791e433d3173419e2467382e467a465b90f56c186ad8b0a8e7d81f662a8e8f838c2544d96e6a81dc4d96e62a6e4c5a5026ceb3143ec9bac247ca3afa2e64c541))))))
(br 106
(br 179
(br 160
(k 7 14 0xb79e65b430eda8c59990b719257b2ab4832c9716616b6d4cab326ac2ccdaac6bb85eda116e12a7696b33c684c48ea8754c392ad08e28c795eb2b521a9254e10d4b12b08c58af0c7844b16cc987187685a96d47543bd872ca1de32cb085797e30e4485f942668478c599e12a579c2ce8dd9a90770ef39e3cd8767412a579875842bcbf6541dec38bf2c6b6a4619e19eb985cccf2cc19ecaac22dc16b5ccef16f32c584cf2bc2bc2accd2fd3f)
(br 180
(k 7 12 0xf3714e0871b5a635591c2c3a7210b4dd571592da16d57ce32e61a15b438c85b060fb5dcaf9c2da8624e12be376675596145b40fb5b5770cf16e2fd2362c5b4c286697ec18614b08bf48caf07730a2fcb098acaa7e1de36ab0857ce118d16230cef18b15e79b0a3ec2bc46d5f38d3b)
(k 8 16 0x42c3bc19d5ccb34fc4fd6117e4cd2321e2762464ecb33ec3aad49b54e40b338d5f0fb5cd4907da7e0c4ac62cc85a7e91870aae4cc1c21c2c299d624afa6e0c29de918c29f69d87d9371c2a487d885a6e4e41f657d492766086845ba6e2927d9395dc2169b8fb4fc16e9f8bf0cab529da46f09422723529d89c8caa7626eb08fa3521f5490cd05cda171435c578e36547d0d7b2ab0a7e0bf48c48d8721e392af8d093f35e61c879c66556d14919e0abb429b9821614dd7713b13b5845fa460cb8cf1c6d085dda16c4b09c234238c57b2a2beb6a7eda8246b6a7e2460cf48cafa7e708685870994fc578d5879b429b87153f57c99ab21e64dc5ad5f1f69db0a5a815e77a461774dc564bbae62eeaf82ecc10bb5ddaf5244dc48cc155cad8a4a661ae0b13bc19b6c59d2bc668d716e3625cae6079ae6bbb2e18a1835dcaf8b719ace97e2eeb0a7e1bb48cafada0fb2c24dcef4ecc9)))
(br 155
(br 144
(k 8 15 0x57c970bb8bdb42564e72cc2e65bd9d48c5dcb78b317b584b48d798f38c2cd9730a9d8bb8624d39de91ab61561c69d85bab615b38d53185156276599e60ad95e77a46c38302648b54ec32a2f432471b5ebb9660e71e657cb307d2d5a10ac8f656d8505c89139c5bcbf9732c2578142c29772e630ad39612bcef18e1162b257877879244bf48dab0b50bd3169185fcc5a46d782cda7684246d7b0a56d630328acb0a674bf18a065334a105dc776a45fcbd9692ee5f855da95cc34abd97f0d7624c7ac2276c28b98ce97e6143156165467433a91afe33ac28ceaeeac9ce2ae1929d95915763c5bcad96148c13b27ccd8f619b564a35dcef09f1851575ccc596631622c5d92a2ca246ce8b9b425a4c29721491dc6557330a50819d594ef1ae27de126cf31692a62a62dd872e62f65cd8f13b6146bcac89d9de33a6bcb70912fd771591595dd7f38cc1)
(br 172
(k 8 14 0x5dae6c399531a2eed498132e2ee57d850705817143364795f1232bee6b0a63430a48b2abf8c28604c6b8a346c2afeb48bb8918d085eb82bb891b2a30eb4ae632abf8e690b2d211e166b182bc79315c110b35c8f8fb615391811a15cc3157f17f5a557061d236946942dce6922bb84898505eb0abb8c10448c13a2bb83bd8748c5dc488305732f5856946ac48c48b0e5dc60b02468bb861d6f1875ccbfb8a60448d5732426cd1977173077a465e953276c389195e15342d3f5a59d)
(k 8 13 0x16e42c89177216ad8d7876aee60838cab16e9f82fc558479762bced1e60508f65785793631cef48c5842d25cb8a2c62e4bd0b7246349a932a27e5dc674654c548c910a4b0e58c5795b0468b5624b0a7e09f3cc2bcef0ef2fd2306d15e4fd69335ad077a4630e62d5b0ef16e608778d71b57346095f5a42ac5ba7e1ce246778e30c11412ec5b8e361c39c778e322c1365a8a1192505ab0919de0a362c5b9ce38d3f2c45dcc2857d2322c22d4110b195116a9b0e1890b70cd1d41948f54dc50b08b554c47922026d8956c5da46ab851aee57cc105186296e38c911ae12362c8595f33410b28ce716e3349b08b2e53f2fd9f)))
(br 143
(k 7 13 0x2c62b615ec285dd591850a30c131cef60cfb0c18d097730cfb0fb614ad85199ec3a8e5cc242d4833d8b05f99abd8b1b0a30ac1a92af833d5b166664564af183159614fb0b6aeeafa7218b2ac564cb17e0778d760c1e65799a27c5b9922d62dcbf5cd3f)
(br 173
(br 144
(k 6 12 0x5cc18ab99de648584625a91610bfb4ad4b0e142c08d4981142c282d43149b142d48478a1186315853b54702e4e68d2b52352c29692bc5086a4b91862cc50b0e77a720c198b58433a62caf26c678c1966614ef4ed23)
(br 193
(k 8 14 0xbfb32738ef0c961c6045fce13ec15e778ce8af35e7184783c83c8a12bcef48c14277863a1eb485796a0b13bcc9048c70afe37687b3216e28c2bc4d8a36ed870e30e343d6339c1c6518478e35fc779f6a380d3b5e5852339cb495e3ec2ae6ecc296139c7da1e0b343c0b6b9a4d857ac2e7859b32919de9d866434a519ae30e718719668797f0b92da5f8bf82fd236956317312a5b426c7396d1c138c43d85694585691231af39cbf2bd3905f8e35a40b6b7638dc109b734c2ad21465fd7339d3f)
(k 7 13 0xc590b047850b329c93b18751d0f0a309d9de478c28ef314658a113691891871a7651cfb0ef32439d3f064a460b50b55fcb29a739c2a6b6ad29f8614b50d4a16614d6b9a18b0b92bcb52d62d650ada17761c5dcb6b5ad28caad29c8b287d8c08915cd77524bf05fc8f1421462bc1de3c9362859d51c26c2cc4d87914277a7610b4fca497e0bf28409b142a3a46778b31ae6486b8b319930e30e71a8e276b193343ccd)))
(br 164
(k 8 15 0x3e966668669dec18908cd17e3bd770779665dd591a12ca2c62c6909595dc5bc5bcc117f17ebb8d3b0a6bd83088b069f82ecd716338c564b318b2c65f89d8bdab2276305850c15dc5bcc19662c64ecc599e90b0e738192b9a4233aac86157f3842dc7685b85b9223b4634769776a43b56d08934e66b1615930619a769822cd7f2fc5cc70890b16658346908d19a72feac82644fb465f85648d634e70c2a423342ccbf28455c2b2c296d68cbf98b2d4d70c597e316cf85b84c9662fd830d098b2fcb50930cb684bb8b5334e357c16a2dc2d4e34fc598bb8cf0d70c9142578b7173306598ab4fccd09fb065f99f50469457cb32ee1665dcbf2b20afb065f9a92da564c10bf4fcfb)
(br 144
(k 6 13 0x39a2bc51d331771774ecc7857b065edaf06bcaf4ecc52e60cb356a3afe0459a72bc60a76c5a4607195615691a8ec389d84ec62b2a334c114761d69)
(k 8 17 0xc59a55b454d690c52dab9848cfb2e42dc6bc48d6d62c314af1c6caa7e35e99813f62ccb1470a3b4a3c93f3bc5fa46065a7e91ae61234fc9d9560b348cb51472c661d0f0ef0ef266599920c5a467789197e1c63e85ecc5a464780f2254ef48c7081a51e4ef48c8919d324b31aea082ee5bc999de51c9f8a398b5fd23059a466489994743c34a1f53f13f2d432d69192b9b5a6682fd3918b50461ca0b5617e17ec58a08c928c15cb50bf3353f05fa7e60b3e15e2cc0b31bb2bd3b3bc28c9d9f6919730a3aee0c53ed2307da8ed0b0e1b136a5987d82bccd3bc36ab697e9187d9b50ef48c59b42a0861d4715e5049dad228e1de9187dad22ee48cb4a7215e43c2bd234ec1de2fdab18b1a16bd63097079192598324489de2fd232bd41060ad262b2a21e0bf58d2361583)))))))
(br 98
(br 115
(br 144
(k 7 15 0x61c316af8bbb0e5f89b09b65cc28614305690ef04f9f6bb98531691a7654cc394906bad261d475841825943ada530aa4afe16330e3ac69da116d1a1694c12ca6154916932a9cae60b75dcac9950c7ac25cc32ab095e32abfa462e65fceb0e8ae6197695591a1045b2e5fd592fc684acb2a1a5655613041d6d59636046945889903d9c5564b513b34a488a161432a564c15a537)
(br 116
(k 7 11 0x1ad1734c456c264b32623041ec5ba7e5a82bc6d12e181524ad9661662bc5aa7e648302649952bc2cc9f8af2d537059ac62629995703b5773429cab61612cc69d5b4ec56c0f6d39661f64f8d397e306bf8b74fc262564af0af6540faca9821325aa6ed286849d857a6e598a4b0a2c25fc4eda756c04796248a6e51c245493042fea495b4c57d)
(br 172
(k 8 13 0x55c16a6099d34ea48a48c2ac651c61cb4a7ebf84e57731e58c11e91afe12a22c3acb305fd23254bb15608b42c9f19d34e166bf8b72bd7319d2ae5fd970790bb12322d990ddafe578a9a7e2deb193617d23c2441e42bc60afa2fa6fc588d5b364584591e91afe0be9ab5cc8b10a1235fcc1091afe5a96e2fa5e5572fd3709115f18560cc3b8a6544dd7318126e5ccbd1370b75cd6506095f2ee2bcb1a6e182a482dd374fda70d717d4dc2fa9b962ab835666ce297d48d3732a2c6c281627d982a38305a930a58c715831236553f5fd19)
(br 95
(k 8 16 0x4ca720b1b069cada4dc1e5490af07916e15e5885889f30450ada9f855d37292c0869c6a4b8afe2c2caa7e0b74fd5b0d2981525830c154c998c0a6e55c714d48162adb06caa723483483a9575f448c9915727e49899845a6e5249f96e2fe56c34e2b67957f5249bafa306182beaae0a69f83055768426ea9861ceb0b091659437982a49391a51a74653f2dc54c2ee5b9653069f84ccc155d2312454c2dcbf85b96a60d3f0c1afe4dc3acb713355d1917d16ea48e62460de5f42facfa469b8919834e41d642cb710b0c11d642c6f5f54923c9118b2922fa9b89b8918b77341825bad2a989f89fb065f57f19955d31)
(k 7 12 0x2f62dd471474fc30466461848cc122c8f0bc91ed5828ebc91ec382f24792e16a21e23c972dc9b0cf4fd5b15b2623049f9de3322ae608498758c122c304831365b84da7e9b827d7f04fa8e2cd612e614748cef26219530a17f5ccc2b4a9c8878c31612bc5989b4ec12e3048f1de2fe57a8e1de2e6bfa7ead85793b30a2e69f9310489a526c26d7d52428e2765c89db2a6057d08f16635cb52d2b085fc9f859a92ad851d7f3ed1925583)))))
(br 117
(k 8 15 0x5a452573028d593253715619a5089c8648bb96e9b97e3ec60c66a320b716228cc924619219a9bad22722162b264a6e54cb497e0912fc29c8115617e4c8c9194162cf8a997e123335832844dc595494641472a6b0a465cc47d5f04796e2ac2dcd70ac95f2fe54d0b2fd3717317326e368e91372e62fe5b8cf4845fca49532fcc9054cc34cc2fd37465ab22c17f524678465492dd5b0c2afeaf96b1772163cc5cda70d397ea982f5532fab081232c4d3ae6ac848c22cf3565655fd3715b26e9d83bd612b61863ec5aa3ea3b0e01624597e2653715616e5080ea5b97e5aa1619a2dc638bf3b451c5f8a4abe678a48a9a6e8c9821462d2588324b096e9b95f1f6064ad28582dc66ad25cccf2fc04d99a9b96e2c25387799e1da16e648cf2fd230bf0b595922c5acac97e0b594e23cb1334cf0cb14e2fc6545f959324b74653f)
(br 116
(k 7 15 0x13ed693f0b554c32c5dc16e3d89f2d4fb15b43c2e65ba6e2fa264bf137276d29da2920d25fa160c12b65a8afa165881f6a3937262be97a0b33ec2d44092e2fcc316117730657c2155905ab42c0a92172565370d0857da15b45cd595249b94725c14626cb7034e9d95e2cc93116778a392e1264ecb998626e5fab616e0fa15e7d93e3bc26cbf4fcc9)
(k 8 16 0xa485953f28c16a60a6e14656459ccf4642c259ca304d9422d5370aca8e8cad219e6140cd4ec9face0ad33d5b48c2922ce8f99e19aada1e3ec2d456c9198e12326c5093e9b8ac95b2e615eb3992079122c28a4abe13f1735dd6959c26ca485dd3f186b39921f62b6648a994748c2b6a3ad290826d23334cb05b9231a45dccf024ca1335530153305372924c423e4786b1569f9426693e0d226266857ccd524c31925f9da28e2ac619231234843b427c5a4b1022cb10b330c53ac2186568f215a50a4616148c988ed43c2a6918c32fccd0c335c0c7967182b09854ec5ac5a53956ca993115b51c6b4b3a7e9199e02c4b3ac21f4cf13b2a627cd725c09759c791472464ec9ba42578bf324ef))))
(br 90
(br 194
(br 116
(k 7 11 0xb114930c5e8b70a119b21c5ba8e6585f54715e16ea498e28e2c646d493841d66186199611a5f43168b96e19630ced0599865fc6b9c2a489f8c359d5f13b1312dc524c719618e70856d471c216e6b85b9962163853927657a1e0b756c4cd5317d2c29d94726214717f61c5656335c618b198e1ae1c6468c7305490d74fce7)
(br 112
(k 7 12 0x15f61c9f89f8255c50619662c646cd70c32ee7d9222fe53a9217f35d3756438c4ecd731609190f73d390af51d5b26215e2c646d5f0c33ed490e74fd831ab0dfab25acc796561c19e91867b0e5a419e9195e9d9310579ab31d372be16115f5a4cf4fd67)
(k 8 15 0x48caf97a6585f95f33c32c2dc6bb562322b257d3f33c8b10b1862c42dcbf15f2b227e27eaf9532fccf0b72bec19820b756456435da71492fcb088fad667b0e04ca8e2caa484f89095926537119234d70b933cf30b1149304908cf1311f64dd5909c99e1313025b4aca924dcc127e5f8bf88f1495f45b85c8b4ac211e60c5b97e4a89b84cb06518b094928e9089b9a71375fc1a35fd835243056d5645642dcac97e5e9ae738638bf8aca924c89f85cd1b272ac8a3a422724ed6733c4ec908609ce19e499471a75648d0ac92133c659562be51c4ece72c459cac8739372769096e0c5a7e5649c93b262679672365e84793f2be2da4c5830ca9ae16ec197e484b38bf95f5650b38c57c57cbb91a28e638a4b1254c57c5accd97759ca38b495f5642b2afa9254ccb0af14716309891256caf524c739c28e6593b079524c30aca7e2d2b388fa8e4ec6254933ced)))
(br 178
(k 8 16 0xe309d93f2e4a30e72fc1164fceb1c659cb10d4ace1c6589c217230226e5cb829086a4b4a724fc6a44e4a09c6b386a4bf09d9c6b394162c5a4919671234fd7f0af1232be9faf22728f8cb81e45e4c926ce719a3846b8b185b95e5e46095f38c2dc3044885798b2e4e72fc2c6ac87399217e6b8608e738c6ace10e318b3cccd6a5370ac8c91c69ba32f28714911c235e2b66a45f9ce1596ecd48ac97e7584fceb3342dc21e57ccd33ce30489c670bcaa488c87182be9daee4fce159c61c9f8c104db167386accd0c399ab493f35c4fc6085599a7189f9c29b838c2fda93044fccd1d637670a92da80b330ce10a493b2be50421d3f384cf1773cd6717e4842924089b9490e0a929f969384cd05fa724fc9b94939cad)
(br 226
(br 141
(k 6 13 0x2b411f54d311c228ead99a2fc5cd590639c24ed670569c27984fca0ae62ceb49191592ce7d8bf35c57c51caf99e2be8593b1ad504e30afa8e2ce9f864a9227e5255b2620c30c35ad31504e9)
(br 159
(k 8 17 0xa984897a12285847cd19975b43257f2f2ac9d62a65b4ed17f17e2b26b9ce0ca9922e67995f17e6b8ed05f97f35ce760c60c16e858af99e1227397e7182d66bab238c2ccad38462c4642dcac93115f5b4bf33c3044c4b99792b6679c603e9c6609ce0b726c739921c6709620e10e12d61dac495a678bf18916d504cb0cb3cc624d710b2be71ace0b3a822c4af97332c5fce70b11ce2644dcb738c324738af96e6b8684c91c65cce13a41d94dc9191962430654da15cc5b45e53757c284588569c22620b73ad5b0e159c6ba223cd690e315330698871875a32ad88caf22d256d3718b26eafb4e23e2e6ad8b9ace2b48c859c791d23acbf0b397e5cd5f5ac15e9b871ad21ae4f8759621c63cc575fccd)
(br 195
(k 8 14 0x4dd8115f13b604c5ada2463adb50c197d0b119ac492156dcd0eb0eb50459ccf276276ad867a72ec89b91f0669d638433ce320c4e4a0b16232afad213647c719730e34dc4ec6d539282b3b421a74dc5ac6ba82988738d0835d674ec59d412cc27259ab60e3316b497316d2d2b3871b42678a987199e1c65ac74967505311e459c758c084cb12ad8a993b13b56c5cd410cf17956d3976462c9d9410eb1c69b838ccd0f31666b89d9413ac5cce120c464b691f57d6906b8e799ead84d9674eca38718f35048f864a6ed08718a08a09aeb595b2ce21654d374c48b05bab651c56d3b15b0e726e59d3b282598352b395b1375cce148c47c51d5b0c4a76b3838c7996b59d4133c1d259d414c4af15b06ba6eac83ccd754c2c4e30d70ad56c4d8e326e9d8719594c4c1)
(br 213
(k 8 14 0xb993905119e17e73ab60a29189b97324652462d5b1492ce6785cd6b5b5a11731ce4dc1335cd7d2ce63cc5a82525310c327251c9d8e709b13756c39cbf15b282b98e368459cad91915b38ccf07693956cb9937063a6e70a462922e65ad414c4af1671731f639d5b074ab60e756d812724b8618cf1ce598a49372b67585f8a0ae69189c9a72e256cc49831492a656d791592e648cadafe59dd90c48a0ad6d48af96715f33cd791f5cc4dc62c4aa7219ea49412fc42c679c6d0839d7316b504b39491532fe9ba6245838d332be2f617eb9874af29b81aeb99971815fc71a6eac82be679da2b22fceb04b8933244c4ed3a433c57cb9a1671a920e756c56cfb23e465470e30af9c69b9674ecc1)
(br 96
(k 8 17 0x2da47c8c8b69192ae18331c6851f1a168d5f1815cc3066b58156c604d79a159c2aecd82fc73aaecb85cd57685595242fe1ced7a923cc58a660e32b69991f54c0b756cabb06306a99592ce9889898118954c6843ccb91b56552117f1a15cc66d5f56415f38c5fa163cd674dc302a48d7ada1d29b842ce359d3b0ad232068ce756cacafa4641ce5fabe10b68d735240bf39c216d1ae6465494cc52439d5b0c590b68d5f26671838d192e647d530e708fae6a9a620af19ead84d9ae2b671857ce359d3b062cb396f2a6799ae1ae7482b65f9ae738a998f2fe57ce34ddf303ed5b15f5249ba4259c5f8b3864a922a6685372621f62fd5b10b5cce91373cc2be6b8fb2e62a698848d7315a2165fa6e738a98e715b2628595f38dcf)
(k 7 15 0x7198b2e6070b121f69d9377d46253907498332e87a8ead85f84dc9b0c32fcb319e166216ad9c6d0856cbf1415cc5fce709515b2ce569c2918b3983167504aca622ce13638c312708c4b02a49371a53b29c8b396d4ed5b073b9a25c2921c639d5b26ee682f579254524a0b6a598b5873ab6b68b38a49675cca099ed089c93b26e2b6738b99c215ab3a462da59c9b82b5671a756d3b17f23ea38b9a82b48d38376d3ae662cb3a822e659d494c5e1))))))
(br 210
(br 159
(br 116
(k 6 11 0x658e11613247385b435ccd324ac86596212a70b5a0e76bc5b5592c25e85e85eae64dcaf96e06f384ac8b71ce1722923e99246845ccb1c639ced)
(k 8 16 0x2dc738459721263b45b9c6654684918bb9dab68b08b0afe7342eeb09790a72e25e57f1e42243c9a75b462c62d7f0e6a6e2fea491962462cb9923584910bf98956c765735a431248d7f17758456d6b177342b98d08bd35a3b56d2f21a1504a481da44b2ad48684e1584bc8f218b46462462d6b6a462549111246b097934248815eb5afe2fead8b593b2f2bb88896b32ab98bb82ad775fc3ac70ad666d8b5a5bb33417a6585aceb0ed2dccf15f38c2dce718f2d65041225385399e2e66b8e315c584c58b095b5ac66d7320c56c9d9735245b4b9abe66842d6d0832da6685f9375041026697a518b58669062b6362b999e32451ce317f39c5cc719c2264af962cf85985b4c917e6b86b9ce0b742c769c63845244c4e30d75cc91875a3257c23e16ec59d6384798e317e57d693358308fb4e34e0d747d6b5b4cb873a624dc2dad398352559))
(br 141
(k 6 9 0x708e3061aee74ac21c63a5310859d219e7185bcfb38438433ce357d4906b99a1492be678b138c60ce111f565470e30cf0d78cf334d75853b)
(br 87
(k 8 16 0x2d227652456cd72e64c4e71c214928e2c55b2627185985e55b2764c4ed2824dc6b84ed0b38c2cc3855b0cf35c33ce32d219e3b4896b43845a4d715b38cb9b06668306ad9ce1cea084c5413b4bf01af38c6ba765b428ebba6673ac205c9ceb096d4e432ca38e327635d5b0d74dc0d0ada608cf39c71a929082469b96d2922764dd971375cda709bae69c88fad6ac89b9412761594dc5853b2da5987d937304166384b6b42a489c8b98fb2dc4e4c32da1c22e43e96d39c4e5330648b743c1612dcd739c61a762769bab63165b49b97f0c18e7235494c4e9)
(br 96
(k 7 12 0x11f16d684b0873ab617235c7193257c3121473ec6bd5f7949115f342b685cda15640af9d65f873ab63a4acbcabea920b92fc1f4a498e1ce42cd70b9aaeaca6e0beade739592ae988525a316f292d48adb2e19e5258b16b292b685bcd74dc63c5b4c91c61ae38ccf5853b)
(k 8 16 0xad832d5b0ad9c2678f313735c60cad9bb38ccd14914139c7697e14956ce90a499a3a531059a6e48cd085fa6219e11a98a925ad59038537276598b094933c4dd230992be19a16674859ab2166b7b421ce2e670a461c6564b08bf33d632d226e35a9c89c8d719e1cea3b0e2faa4ab62925053109b9492825988f8b0b5e292ad99e2c22fd230a099e39c704d49da524891371cd56c33474ac2272bc8aca922c23b43b56b5b5a113718b504bfa62d58f20a4b165ac4dd736840e769c5b98960cb58b6a764dc38d4756c23ea394127617f24424561312a49d607da8e4ed5b26e918ada6218b2da58433d736843b4618cf1c638473ab608fabe9c8bf95f5249d9472b67585f82fced1cead93748c4dd316ac28e60c89066b5e678ad9661a7312a48668e95849b8c18bf56da10cd306565230e726e5053158c8b)))))
(br 218
(br 179
(k 7 13 0xb49410af1121a117a61830cad324b3046a9230c589824c42dd3f3a4504cf13f0f627e5dccb07b33c29cab8524ad32c5f8a49922e61725f9691126691a27661863c6856b5b498891504ed17727e5044ec65541067ac2d08524b3282bb9310a099e9f85cc6ba7eb48a618615e3d8b491b25c30caf9412fe598a49414c49f8ee07b3340d65789d9492820f6579666782825995e6195a70855ccf11b2dc9d89f95742ce3)
(br 144
(k 6 12 0x2c22da1d23241927d8bf39c39ce35dd4915f18b18b39d4933c2be58cc3a92d08bfa4618261d6901eca99926b8d48c10c12c6ca8648b4916c089d95e244e718f17e2bce30890bf48c61d6933537)
(br 116
(k 7 14 0x15f2666845b4c0a923429b8384b096d282d0885a6e5985049b93b0c91daa495e0b369cb5b0e276b1859a362fa5cc55c8fabe2169b9473044dcb689db5a57c895dc304bf8afa9229251d1f147282525873ac1622be5e8ed32c584739ae26e66835da13853f09b9412f435ca99c2342738a098618b5049b9870c3a7ebf96e2a67685f90f5ac62c62d495f531)
(br 193
(k 7 14 0x51cd089527e2620bf2be76a7e6682d28fa8e4ecd095f2920d70b0a9266916d5824666b1657ca4a7e10b1926b9827587d8d093313b2bcd70519aea485249127e2e4bf0cb95735c5f97f4c4e70b49ae3ec4fc7da924c4e109894938457cbd1ce1a131e5f53142ce3)
(k 8 15 0x1372923421d691ada10b35c718af8b09491a7272c59c66786093f39c9113f2e45045c9da1c631654d1f2e65fc11f31ebf97917f5a53f4dc27e418718892bc4fd690af4ccd0ac20b199ed381e4448c5a7ed38d3ac6bba920eb246a396b2ae54c998bea624ec48c292c39d64c53716b08fa8ec3ad22c24649893718f1ad5a5731692465cd6d1191774dda90caad21da5a53762ca49a10bbad2bca7edd99a15f3acc389b9c235633ce30cf4fc2765245fcafa6e7588c97333c9185ed472d654c9893b1612929bb0e0e3276679232623c8bf833ceb2d68c89ba4634eafa7e66862d3f13f57cc10a119e4c4918a98d3abe5ac8b0c59d61e5411310ed1aea0885a6e2bea4b0e2622ae9b85f50b03aafa7388d16d3b54930421c2f4cd08329257ced0eb18b1d6b595f0915cc3b57933c5acd704599e73862d0b38d3f2fd9f)))))
(br 182
(k 8 18 0x584584ad96717e91873b5e43c2c258d4127eb989fad21a158c42c768769c619e6b8e71929f8dd9ad161312a0aa65a459cc12ae04d992738b088935c63ce34ec1da658cf4c43b53962c1472c4cf04fd6717e9189199e4c4725693b47984fc4fd6913f2d245947282669d61e66b8ad8b11da748c11871e14fc6093b2d21d2a0992418c191f1ae1f62fc7987699e9f8679c62b2738c39d215b39c324e90e735c71a761da988c192117e0ed56ce94e435c748b499259d412bc78cc496b2fe0cb5dc9193173c2e62e676996246668c917335dab12319b2465cc4530533)
(br 86
(k 7 11 0x988989c238c1ce7198232409132c62ce14fc71864a76192a0ace19639c244e32fc282678a09372c227eb49c2668bb860a6e1c213b2bc9989d93726660992b0821e9d99218e9c843caf51c324608c34cc31c9956c316a99414c4e9)
(br 74
(k 8 15 0x38ce10e3342a38579473a49985fa7e3355b067a46b38919575041ae5786bac61893353f17f17f2bcc717e3053717f2ee4fc31c6b8cf1c226e66ab613b3a49b98211e2764ddad62c35a9b93f282b9848d3f0f30cd3b5370e9504684e159da91110b13a47385f99e19e19a26e6091a1e64091135c43c35c4ecc139ce30d71670a72d266a7e2469c9330ab0af3168d9695049b9c2b0817e609ce0ee1f6619c226630c709ae2a6167504c33a53105998b38d19)
(br 62
(k 8 16 0xa0be23a4988ad8c3b2e38c988cb9674dc684588c913f33573232e081e4e119a3a5a9081142162748c9764192b3846c579927483a4c91373843ac748e1584cd0c91c238c74962428b18b0b0e2ee48caf2d230521018e708cf59c908e90e9325a90e903cb4270a621d21d2d69215842c27389b8e12b627e35d67262585a113f3ac71833ce30b4a7e759060c956c47c2255b2c2d08eb1374c4e918f0989d257a661285888b856caf09732c7599227ce91e633c2422b674890966649ce19e718584a726e1ad584830cf38c999c242c2a3063a47189f8ecb5215e7185fd212b260a6e1af3a51f0e313f385670e71c21472bc8d8b3a7e27e6c58b5a41d2d7a1e26630457a6e0cd1d2b78b3aee1aec1a82b0822c10666a7e758e3465e5)
(k 7 13 0x38d5715e4fcb18abb169b8579392c64dc8d89ba7e5f55b12326eb382fccd32e1c2b3a8221e2ce9183acc113b6bc4ec73ab648c9f83b99218e35c668c976537167505a913f09fb1627e708e333439c70b0616938438d4159c166244e719290862caf1632824ddf5112304e95845a4a0854cc70e932c59cd71dc39c9b11b38d31))))))))))
(br 178
(br 164
(k 7 11 0x2fc6592239c464d48e31a939c5517d06b97e17ed4873873890aeef29c6488ea3524647d0bf9c63ec3ad190c2b4e674bf9ceac821e658cf1c6b387397e484ad1a905f89b1667393f1ae2fe214eb5642b20a3155992244282cca32b4e132411a798558be88d33c6197e0f3304166708679deb98bd8bdafe5cceb0eb57cc90cf0cc99238d7743c324bb832577674678eb504cd)
(br 155
(k 8 15 0x1ec48c5dc6ed2326c4ecad17b24c6ec9f674ab99266862cbb8c5a464fccd09d9ae04d9ae66b16609e617e0bf93f29c2acbf16e858f307d2c4cd0328b31363cc5b8b13345e9820d716ed39bb1572fecf86694648455cbc97f5640ca5b90b2fe36aab97e1ae13635ccd1732326a44396608b334c397219a518224cd0cd214bf19b32e46454cbf08b332305735659d324eb05645795660853815e60b3a5fcab2be6685e96e718ac8578598af2f2ac87197330a30aac9ae6081ae3a9825f8ad07d15e57cb115907d35cb916315f242564c10992f45646095e638af98b0abb2e5fc2f657969674b9a422425185bda933a1945c97e19755cbf8bb97967559324e70598af32436a1f4b319d16618e29c7d38c5a4ad3345dcc293f59ce1)
(k 8 15 0xb108d2e567070ace5e848ccf1623ac33ce30bf17a738d28c1ad270ab61620b75ec648c38225a906495e332c5b3a66a461f6192658b30c93bc71aeeb3a82172385530c91a91f619e39d5b1c65887385c8e7324b48b5a3e5f9590504cf3bc1e66b99228271ace2ce0a30ad2bd67324e115b24608b59c1e6ce86b8799de57ae61d659d792b6648d4a8257ccd4fc242648e72ce0ef32419230c599de9180af33523067a465697d3bc708fb59dbb1c6060941192678648fb38471ace565a90519ce2427d96765c2c4909676153b)))
(br 74
(br 210
(br 102
(k 8 17 0x524c58bbac204f84c4b993e7685b9129f97eb485b88f98b2b66781129f99e2f633d4738c61860869d3f15b51ccf3bd1901a4619d63854957c2b6a3870a922b65853b0599775049d94914756c98ac60d0977584af96b5049894717b1c2ad877a7657a1e04d91ad38ad8579123ac2ee4497b2dc5589f93e13e79875abe7687183167596e4485baf62ac4f84f9e68581ec791d614e2b65793b2be718f316e70a6e26258462c558538bf9561365784d9760f2639da18b3acb097a09b2dc639e614e70a6e18b4dc11a539373ac998aca62b983853b28e2fd5b0cf0c308d6745ac0f26198f31a9d93f2cc6ecd79e619ec5ac228ebf846ae611a11226c5f9da27d370c108d674c58b0afe27eb9899ab65e837627ced4dd313bd23)
(br 112
(k 6 12 0x2c24689b8f25a45089b966091262c283067d9236155b0b95ccb09860e756c1dcfb2e65887195933c2b69c8ada8e524a08ab14126e3c84e5830a11e44dd5958c5051b31c35c3a561087ab64fca09c65cc27e749594dcbd)
(k 8 16 0x137564123584ada8e4c458d372e438cb131c5244dd0b17a1f61612253f2ae34e51c5c8c198ead8cfa6e26e5cd591592f656d3b03792218531d5952456d3139c17e85839d491594dcc73acc10b1937131504a498e0fa5647d85853b27e524989ce609d215b2762764791f1194fcb10a3a32ac8ac8ac9cea48ac8918990b151ca4a323e8a4a6230e48456c4449196b16e9f97e262ac9720bf47ced06093f244908909720eb2e44fc912825f89f919564bd33c3ec4fc7d91a2fa6a4ac94704fa929d8f305cc6f2faa4a6227e51c46ac27385f8585212b2738ac9e69b87d90f17e47c2fc87ac20c139c46a6e5c86084ec60b4e2c24f9ce30ce914726e2b631ca391f2e4504908b597eb089094117e1d638ca12444dd592f4d7)))
(br 202
(br 102
(k 7 15 0x1deb38675232b614e14e91ac2b48919421613bd470af09195eb0a1e19e3bca3a321690ad2c2b3a461da43d5b4ec0eb464beac259cb989191956d3302c2598c70832dc559c22fd671ae2ce3166781e56130cef0ab089584e3123123384ab859d2358573067ace62c71a32a082bd231562461c631ce113e1333acb742c2346642dd3f5a42ec718919332fca1047a46579da2822d23c8b48792ac27e665692342d24cc8d3041dca13cd37)
(k 8 14 0x2ce7184fd6733c3bcb38e716927e3acbf15912359d1915905f942a98918e751cc70c19ce1a14dc4dd8b1f61ce5fad20b72fca10e728e16139c8589f4dd7d35c10626457a6e3ec8c8cf0bea760fb4653f044b064fd5b063ab22fa5a4bba4206f4857b1211753739ce33042fc9b860cbeac22c2b48b4a6211a242565694dce70678889de1c63ece74fc1f671a8e4dd192c415b08d584e708f4dcc109895a2c45098e262a08504fb30ce902bd412b40c5a4615657a82b399e35c2bc59d4126e15eb498e0af56c5cc30657ab64dcc713738c0c495e61a82b38d7284e1))
(br 140
(k 7 11 0x182182488b928e0c12fc244b11791663ecbf87d97aac8a396319e4fcb939c2e433d591627582e4e70bd2ce678b1060ce7162489810c19ce5c8588bd847afe73ab20ac9834fce72a61a35644898151cbd0ac91e59ccf304e3)
(k 8 15 0x524e49813045c8ed0bf30251c7189b8d7244bd05794926215f4ed6730ce113931c12217426e7387d9c63a48d0fb1ce4dd8130419e4696222217411e67860d6135c7491a1ce9b97229219e30cad91a11a3c937384604708718245392fca10e7584ac870a6e5eb9a1811814dcc10a3b0e37eb3838d6756446cac8d25e82f42fccf4fc35d534c430c1ce908c7ace2ce35d590ed38d8713b46c2ce678e71c69f9721590af2beb399e12e584bd04ed6728e5795f30c46cc7385690d58b91c221e37669cd5bcaad887b5247d472664c49b86b8e12fe2c69c95f13959c9886ba661f6a3ab22ce2b62ce679c221e6b8d38d74dc21e6b87099e305614ec046ab26b8e319e0ba2342b25ede5264b09ce1c633c91262608d49da0a111b3ecc319e31ce15257d))))
(br 66
(br 194
(k 7 14 0xe15645b85e9dad28758b39c2918768e91c2292d2ae60e115928e7495e878484b3942af856553070b32a385e8ed167384ac8c5abe9fad2464cb1371722f42e42e82e8a73842bc74b2a5083ec71a8e1ce5ea3216246c5c89b94723670ad26382342a698ad256c29d672c45a44593f2422d24fcbf2b227614e9face5c8cf83bd6721e39c57cbf0e7565692f4cf)
(br 102
(k 8 15 0xeb1de43c91877a320cb38477857857ac633d0f0579de15e4d9924655b0b69de1733847582ccc93bd610e119e2c219277a460ad3bcf31d2b3a8215e3843841de50859992b3a460ed1d69197e36a2b65856d33a0bf56c324918ef584b39062da1deb085fab657ad21c22ce77a821922bc71a3223214e91891b5a0fa6ec0fad69666488cb0614133c19ed69830cf59d230cf2c4ef0b397e192b99da28223c2345094e708b49c6c5a7e0b0a462c20b32ceb0a825a4c921e778e34ec504232bbb5617e1923b47095e91854cbf2e67589191956d330a716666461ceb13b6bc42d5b27e27e79824c4f8599e67785f9da385230a10ed324858e12bc1de2fc5dcaf6ad3302dc890a997e919da166748e11e617e2ac6ec22cbf2dceb62d37)
(k 8 18 0x19eb3828462c7dac226660d3126e58832d315644dc2c65093f32c67ace123087504504cf59c21e65962569c217e23638459ccb262a086591a0af31cad14111731c10f56ccb3845f94274835e90ac215eb48749216a45fd590685695641f65a4c3ac25cc2ccc38af4dd211421deb38ab93f2fc28e4eca085ccaf684b0bc2564e967459c5a43aca109d95e44a42112588d09d2da84cc870a39d25795a136146284ad89f8872cc20c4397e73831c872427782ed3b282748cc87da7650456c565a13169f8d09995a428e2fc83276505873ac1612cc908909f62665f95939c7989d9672b251ced10f2826849d9d257ada1620c1a32cc89b941306c38c5a7e758448b30b989b4dd59057a6e909ce26e31cd68cb14128e4dc971672764dc6595e13727626cbb12e2b421ea395e32d5b09db0e759d23e80a35056713f584cb09b8af5dcad9d20a359cad384c9)))
(k 1 0 0x0))))))))
(br 182
(br 106
(br 164
(br 95
(k 8 13 0xfb09117b1e41267d8d18e71f65a982e28c18fb3248886647917b304ed0cc95739c60d1916f50445d630c096aaf88c95f0b53b42cebda82282b199e1f615315339cbda668c8d3abe34639c7d96a0b557cb99da60b42181266b98cd9da2662d4e71bb2de45d1912f3ec5cd870e796a11b294fb0a545c2fec68bfb027683b58b61d5f1a50d29f6c1ac6c28b98c3a663323ecc5ade3325cc6658b55c464f099930ebd8b98788911422cc3b4b98c5a2e50489076abe4656727462cdd97361c324528b39422ce564912bd8d5dc1675dcfb18b0d3a16d1abe5cc34e5ccc91592d5871c515f69427cb79a568472448b1aa085b963306325171733b53f)
(br 172
(k 8 15 0xc683041bc5b8cf38c5996a8c8c9064c31a3896a4b865abe8c84fcb52f6c28c2b367886185a9aeb98e718517708d9ae2cd853c434a60861446ccf2cc244389ae788e717730a326d29c65a85a992c38599870ef13a22460cbb96617b64cc14645a8c908f13e3bcbb9853c533078b0e57cb99da1a509b464518b30b33c4c10c50c9982d28b783e98a598f234a0a325ed28d21e2388b797b30e2be615931196746149f877b2638da50e3664792941f44d8bd84391b64cbb93f1c416f35cc127e2cc792d44fccc9920b71e4788b531a21c60da5244fb)
(k 8 13 0xbb8af173302694c12364fc5dcb2b0e03c8912d414a3b4d0b9250a8230e16634a52852a660cf684b50cf166449c618660a322ee0af284659da28e9f8999822cc1966b96e78847c9b0f32cc62c4d93b35c61cef324cd0bbb8630c2ac3bdc34cc3bc4ccb316ad78d7a2e38a3b435c8ba32cd8768d7965465870ed0a546471abe0c91776845ba3238cfb0d0af664d4159c0b2966738ef1c6b982d461966af826ca52ee4fc284e31661c6609f618d38c684915052f)))
(br 94
(br 113
(k 7 13 0x598bb60c978b106f2844882bc6f59c2d2a0897a8e28e504afa3628207b68d5f4fc57cc11612b659ca18e2b161aea38b3abec38478b11225796a27e2b6c389cab250c23c0d65795f61d470b3b1e684448915048b05a8a128e87816226cc1146a986096a11e35d4705baa651ca14642cd414cc10f17e4fcb928c4fca109b2d4608608b5244fb)
(br 119
(k 7 13 0x588cd0c22bc488a994259c2fc2fcadab22b6b589188cab29d84e8bf55ca992f0ab10e1425184899a4bd4714715ea098627654ca3832859d6b2a650832ab251d230608de18606f54cad942e682fc6093a2c4c388a8c8b3987505330585231594ec97849ad656d3f02849d09114260b0613a304b125ea394313f504fb)
(k 8 14 0x15b1232fd3f2861ae2b2ad84655b2fca1a661992c4608913ec24651c9f96218f2c5175a41467d95b26615b3ec3ec2fd5b4cd9f25e5085893b0ada66a98ada7e51c978598d71f6ac9432d41868c91f1f6232478a1012ea394321cfb1861169999611b45c564610b3a7e0c2adad615b54d332fc4d830d591532b24d863830d5b60ca113916b4fcac8a12fc09fad6ad8b5a725f8518ad97e4d9222323ec3eccb1431964d8bf2c5cd058832ace18631ccd02f8cd4fc9c97e5088511913b2862cc3ec87196ac85653f2fc710ac8b227e25cbf11e284912d4f1059ace09b2c44889197e1f6b987db3e4bca19ce35d41)))
(br 184
(br 161
(k 6 15 0xb184fcd4936c889789793339c768978e72d5730a3ae661c3b42e6d08cf31e8b9872d6c88768c3ae630e4dab222eb39e20e4b2273ac21de28c979592ce7d8bb993504182738a116a504e3)
(br 159
(k 8 15 0x7d96b3c458478b0e0cfb863c4fb39a0b13c5910a38509e27d96a3062b278b0e8c8c598332259d411470589f645c67ced0ef5ac4658356c2b27da3e06fd6b47d590b59935645acd3b221da5ad9f0ed60c45c60d6b1da5fab6788ac839cfb56caf9821de2d6cf88bb5a1f6608ca8c12d6acac2d28326ad9ce1676148b9e218759c5f9733b456c45c8f97764cb98adad657c57d672c27d941724284588508b98ef324616341dab98c8a3233e2e6ada2e1620e357d9f0c931ec892f16b59c305593ed99)
(k 8 14 0x2b6d58dea321c335a59d196642d664d9f66c2ceaf9821632cc1e4cf0ef1f660d7732272461cdeacea09592ae282978ad87d91b2d65ec2f6d295f56c5ad8767c2362e62c48d99d2d6c0ab62eec386095b58d831870bfb0e3edbd069cfb61c23ec3a3656da50deb0e0ed47c46cfb2aed2af62e661c2c4529f6ccab24bd470a38b099a1933c45aab26b8a38c28c1564fb0b11570fb322acb260cd58577181614609de099a32588a50d719e6bc5795f3165a8a11593ec609c6187464bb9850e357c7d94159c3bc7888cb5e39c3bcac98343c664878f164418128d0f3ec6055f56d3b)))
(br 54
(br 214
(k 8 15 0x27613a2fd5b2a6066b0e43cef51c35cc915b15b4eca39e217b3bc61d67077a3239c2ee5f93b13b64da5059a72788c956c2461ae78b0273c2fdab0c4b7203e9de60a323c5bd54c30419a608a335c71a8e2e6a1a660b956c57c14691ab65889d2c62462fe0c33056f0c15a425d875653b17709f13aaf92f1a131e324a3026cef3046b8bf1921462ac4384d9ce5c8d2922ac83bde913615639c4eca313e3e8e32c53f05898e30c6484e84e8fa18e38cb130408756cb08e328cb90c513618e58851972146738489aeac92f51c51d433ec2fc16664ab61ce7d8584c935c5cc324c79e23ecb4a861911f65ccb48c950d2f15b17e99816678a869c8668b151d17)
(br 224
(k 7 15 0x4ea72ad95328e918b99922fc51cb38bf3c415b6142b62253928e878ab3bc43d7309f85c8ee156449de28e4fc879ae648c986b8b32e63e8b99867889f8c31e25fad610f15348d672b20564e748da5192162788325232fd5b4cc02c58528d4717e246b39331674ed5b27e1a52c4b48a393b2946146154707930e9c85f9854fcb919217e26c23c7d192194c1564162a3a867d84d87791214a2c4e316b2fd41)
(k 8 15 0xbf3bdb961cc8830d6b3c567167061acec39f62463c418acd9892d69980f22eeb39de9187897e61834e7789d48c69ce73ed5b0ef2661a748d5b584b183bd591822b6b5877873ab657c978ac95f59d330b390f156778fb30d3b060431e5acc9b928c9826ac63ce488cac22cedc8b3b02dea66a9891859d2325e356bb95f32639c6bab21cec789195f0bf2b2d296725ed086b83222adbf3ecb38789193222b2d2b267784597eb587d9611a11cead8d745d3f0fb0d28f216235d191e20b12367d9175a5830c50c709130c5c8e73ec1727d9ae2c299ab24bd47)))
(br 44
(br 160
(k 1 0 0x0)
(br 194
(k 7 14 0x232ac8ca85cd6b09d30c19e4896aac9630cf9622be714bf07d8b546d594fc56d333c435c0d74cd932d678aa616a9d832cb991f2d4508ad86556960c47c244fb1d1315593c497a8e17e17e2d47da7e1f6a387dab21870a997e99b3e2722662745ab3eac8c48b54ec356c485ab3e9f8478fb51d5b39c51c7d8d298747c9d9670cb091996b3a7e4bc27ead9592fced)
(k 8 17 0x10f13f4642b67796748c22459d953c422421e7799215b3bd230ef28e8c8166ca912788fa18a2bc4fc57d5b3c4bf09dace0a10f2918c90a31912ce9d9e21e25fab60bf2cc48ab254c978ad89d142a3813a3c8669924bcef17e529862be322ad99f2724bc5cc2e6b598f3c44449798f39d430578f12c54745c1431decf9625641de9197e0a1192cb8599e2464246a997eb38c488c8b5bd25f96703c5392ae5f9672e6ca817e449ce5cc26cf15655b4cc2469c8b395913a28d3f0b5b3e2d69f89cace0b14e452ab205996228d194ed5b17314aa18738b989b564978a551cfb04497e044a66ca89f94a1a51e46956909d3c464ab21120894e452ab2c8ab64bc28426c2842849b2bc8fa8e2fc2bc5fa7e668284c318e2243c4af0618a515e9c89195f4fcbf59ced)))
(br 194
(br 24
(br 159
(k 7 14 0x2ce47c232b58589673c43c47697e458738ac9913c4684c8abe15b32a5f88f0e317e57d670f31ce236af9660bf26c799ae5856911915b5a45ad61159187714b5b222cec48c4b16de8b49611b9342afb1a5a82462ddad2fc2fd9f0a364432cad9624bd170a515f2e468456cb5993564c58c528c1de39ca321c33e738ef1c6564b125e0a33bc43ace2b62d6b38b3abe2d6508e32fcfb)
(k 8 14 0x3ec34a91848cfb5a43ec5894206f1865dcef2fc48c5f852ab22c4f10cd9774cce756c48c618579331f6ac8ad9e2b387d861a462ee9983bd595ad610c358c1aeac8ac9de0b103c95eac9de91835c599de8785a9830b3564e7099ab259cb18acac2304fb046d5938cb3abe9d848ce09613721ab59ccfb021bd70cd795f336c98879231e2c682c589077a46246788caa3257d671b9565994cc43d2f2d2a98ad8e323e0bfb36734315e92dede97b1630739f62d277b7a38cb10f11629c85a5e91692c45ada9342d2b060d3b4ae08382d3b4abd8788f4b4a9c86b8428a51827db320a518257cfb1aeb4ab24bd47))
(k 8 16 0x5dcb3816278b22b598310f10f26638c7916a5cc26631c7916a7d856d331f673830d5b5a430c5289118a14a2bc790fb196588b38850792743096678ab258c2c42ced59de1ce35c464e313307935cb49de0c348cc511959c664998c53ed590e71a731246ce357d3b05f831e8c91e08f67cbf62c1e25f98a16b2fcd74cc0e31de8c8558bf3c43bd2319357d332d2b38b4a5ea983b55f0875ac1e2778739da13e16b32c609562cc0f26849710a5c9f615e39c6b87390e5aab22d6166678b99e639c59ce30c53bc2b2918ab0b339c3bccb1c67d9624bc4bcbb917057d673c4b51da18a59cb98fb1261e23ed592463b48b0ab1531a568457d592d4769c616746cb98ef5acbf4fc3ec478579721de4d85a99638c1bb3ed6130e30ed38af9a50d7236c38c3afee4846da55ec18a35cf107db0ee688f8fb3d2d2a720f147c6b8488791827db32162304628b515eb4ab24bd47))
(k 8 16 0x9f9f62fc9185f9921921925f84899a288428911c42be9f94324613a64864a66608b11591332fc8907719a19a28635ca55cc3523bace1664484fced2b25f9e214a1da48c38ca517e48876912c88b393b1332c463d3f026cfb23e58a8e8c87d9110bf48c7696b091982644644978cd13f2fc911943ec166ac8bf43c9187192317ec883b55917e738f21da196b3826cfb2c42cd2f19a19f4fcbf32439c5f8e35a42cc59c8b88f9da3264ec589673ec21eb3a66cb84cd532b25f9e21670bf45c31e7d9629f96b1531672fd3306591f2c547465e515f15763c3c47dad61ae2be9f87191f1aea3878a861e24899a2be5f857d3921e4ec9f9431431a73ec2253927e8f8bf56497b4a2b648c878fb0c919a0f2ac859a5eb98648e75a456c3344cd595cc448d4ace7880fb51d9f2ce58a322d615b45cb5a7e4bcbf09121e3ec54d1938d95)))))))
(br 98
(br 115
(br 161
(k 8 13 0x13627e4984d9921428897d040ac25cc6ecb313607d304b48678c8a7e5fc6fd872e68b8d60598c11dda919915e4d84bae209b64cbeae62f4b156416330e8b936191302b195a2c661cc0ae6136b4a5e09310656caf0c38be4fc4b9363160b52bd5b2cce909b0bb936584584c16945842ccb09771d62ee4dab2c38b19532ee32ab087585a99ec7826d6368476b222b20acb0e58c9b2d476ad21da54c7542ad935643045d8c39d6c7864c4db4ad08356acb2635264da11533ac74d770bb5a5955cd21)
(br 173
(br 116
(k 7 13 0x2724fcb31613bc5f48f1936141222dc6396212630a4893f186598204caac255c971392bc5306d17a15e408690b30f1204be8bb16e488488488af16a4798656822c910b71862f5390b74fcbf0c1b3e6149d89da1e5bc6143697e0c34ed572a6040b228b8d3b0e2d4c98b74fc988ab8c951c9b)
(k 8 14 0x57c5856f13b0bd4e49f8670c31162bc3bc4e49f96616ab78f64885e85790215e3c93608126c204b79661025785797a47b7635222c2bd3b2a618616a3b53923c9893f69c30c598c71995cc578b8b2e12630c428c76144e43ec59a7e27e5aac216a30c9b13f2f5930ca8971954cc812dc4fc12626d3f64c3bc654ac9832cc2dc9b4e43269d9471934e4cf91e1914e4564cf8ee18656867c5aa724d82dc9b4fc2dc61a76d38272598af19c7785796e272272ac89197d4cc2d53b19f51c8f0ef1362dd3f6ec17951c8f0bea76c88ef55cb10b4b4e3063ec23c5b98630a5a8ed4e43764e48f1532dd330deaeeab822cb74fcbf))
(br 152
(k 5 12 0x1bb51c654c2afe5cd592c615917eb9a922e6ab809b16ac58c5916bc8c3266654bf0768c32fd730bb3bd53)
(k 8 17 0x2746acc3abe2ae5e9852c62b20ef564b18b1969654c30c9afe7da762fa09d35c598ef18230e919bd2ee615594cc3ac6b8ef169655530d0a422beac8aca662b2c38afb062662cac3a5e1d2484316af9832e658d1718722e97861d2f2b261830cb19362b5795fc22c619730c14ccc39de32e09d5bda31335ccc38cb8c3ac2182b99854844849b35c2d45ec5cd9930e58cb30cf6f42a45996361426c0ea59987245770930afb4658c8b0b561c5f45dd734cc769821733b45f4b9a6661c5a8c33acbf16315f1a15ccbf8b9b762c64d8b295f34ab0a4216f2f65fcc3b522be5fd611935cc694c15645bcbd85993616f64c60ae6978608b29d62debb9632fc17476b0a7da921f60fb182b0ab21873ece925ea385ccc5a2e3bc2dc8b97e13b1236ed591d23565bc4997e7d8af8bf2e62e660c5f8c5a5e565a55253f))))
(br 107
(k 8 17 0xa51466188597e16e5a856cc33ec5cc14a458b709d2d454cbf3acb38ad9730fb3ac4ed87149266af96948422c5a9466484ecafa42276b289997909365cb9aa627e5f84ec30ab2a925289cad209b4ec5f852a7251d5b05faa698986192186908cd1532fc9f0b70b9a9251ca994314356c4d94a1b52dd3f45c45c518c32a6146b58cd9532d6668336704b8b8a6b452965334326b998f30e5e465d71564b39211941162d54916b22e9f834a725f8ac96716b2a44fca394927252b0a679e227e2922fe30e4cca303e946b999b56428cc2ace1460ee262b993e2e65088b9732665285289f1024d99a788a984099a56451cc95a4f3)
(br 116
(br 100
(k 8 15 0x918604b09960b092e8f8ef30c43c57936ad830c9714626c5b9d617e17ead85faae5853325e2422becc98108799630c66c9790b09713e61ae62b4b08b98b326d9317d30e3c461d210a5187485d51970af36ab98da94accaee2c21f65b8bf2be16ab99d6a4859d9707795e1de2042467791627cc32b42f4f08790ef1f69087db02b085b8b32b64da760ef196bb877ab613e598979d6a185dcaf8919360bd7256109f2a6b99960a748c4b9de30e0bd585232be1172a66596b5ccb709d16e2bc4d85b9622ce5289f2fd3f)
(k 8 17 0x2745aaa613f2d4102578b73ecb10971f64f99616648c58858ab66385b84da7e5f85989f0b705996e1467785995a2fe2fe5b87f26c7914729c4fa4615f2b648851a8e28e4f9f6147294408205330814e44fa464b848d8515b1de1d64c43e8ee6546b4a98caaeeb98ad9364089c9622b626ca9947167524525730d2529e23321d60f252869524bf30c2dc2d4166878998a748c4b8c289193625cb516315eb996e14e15f5249995743ca50a70a24f99626616e9f97e2be02bc4b902a499656cf117e61a1618213e32c31cef1760f261a4613f2a631c4f84f9869192e04fd7745c918b72944f8a184fa92638a49867d8638304c727c153304c72dd0f0afa92136a98c314a4fcbf3b42726382754725e4ecfb09ca464b8458ad0c726cf10ad8cb51c9d9572a68783ad392fcbd))
(br 117
(k 8 15 0x4e414a85a7e17e30c5b83324fd5b1865acbf2e6332524a3a3e678cb57c05599a31d772a6768b70b742c42cbf0a49963bcc30c29463345acb1143058a86c88518a70a72c55927e0a72c45599ab98b585ad392c4bf0ac9392928f97316b0d64c45ad392925fa161791daad9492a64eca1a42679e219626c51d7309b56c1da8f8a19462c42fe99a424bc970cb058ab217761d432928f99e165162459691475cc5ccc33bc2e661cafa925f8b48ad96e57cb98b99de15f16e4bc8b2fd3f3242be619471620ab27656cef16e2ee2c29d85fa5e16eafa9251c2d655a7e649f62a62a616254d7332c2dcbf0b12feab84e4a388b17ed58a393a17eab8c113354c32a5396b0a717e7da7e19e27e77830d475658758523)
(br 118
(k 8 15 0x8f9431865789f09b2dc0f24d98e08f986528ad9368795f09b0c756d230a18b18a50f2638c33c430d0f0a71473bd235cc2e29883c8bb95f30498a9212322c57d6b1532ad3f2fc106b5890a4625eaf8b3a1e27e14630e6154915951c9fa3e2d2778478a3b0a4fd5b2863283c45e8c9292ac8a3859091b329f877947204a18a1ae228654853a926686490f4bd7306187b153292518ab0912d5670b3a1e97830c8fabe908978a3324ad0791522be9f830c54a72ad82f53154c27c2acb9af60b530c8b524bf33c54c4f94314327e336644b4aa615a50c9c8bba7e2bea48f20c748c9f9336156717d13f6140f2c2b360772ac30a528f61e24f8b713930cfb1491e2b981e442b0ab485cda530a30d5f04d8f25a4c95642ee3b89b2e62d22a64d9572ce28eb183bd4756c9fa462e6af99a16b4e424661ab604fa469caae1865cc5cd4957c525331232925cd5311719e54d43484cb)
(k 8 15 0x2920ad294524b343cc3861d495cc509860ad2a6584c327e2b65cc2d2619875854748c5244597e14e2fc61812e6494e30d731bb0bf4e49f82cab5a7eb084e45891627661ab60668f26197951c30d5348c64c564b3ad64c4565472920851865888f861ab652a7215b23eac85a8ef04096a22d1f334149294294bd16aacb0a116615210bb89daaecb89fad6b394319454c56c595432ae116a98a195f2b69c9472c456c4fd531bb51c29cb598750ca499a0d3a8ed191717b30ea18a1ad6065aaea3b2a30a11f615ab0b161c61452b322f5395657308b18613913922d6b56c11616a5ad5b2ce9cab216b4e5570a716a1628b84f9a916e334b3ad62953f0910a930c236228b99861536ecb39775e4a516aa497e78851c9fa461672c40812d4cd14728c6505a99a30c524a713f28e50cb1131272524a35ccf13cccf))))))
(br 90
(br 113
(br 133
(k 7 11 0x52b1667b8a30e12f2045e8b4aceb1a823463064ecc98c9b0eb3ab20c2ad25cd310e74fc2f4b8967505532ae2be1792bd391a70b74e5872ae54c988ca971066b0e408d08d7ad25ea7ead8879631022cebe89f96357c58c58cc724c39cb716310f59c2c652abe678b1852865a7e33cbbabe43c182c9afabc814a659d227e58d6750549)
(br 115
(k 7 11 0x12f12f26cc724c2926094625e67856cd7204102678d7182ac82a64d8c13a49797a0b9977304b18b199ea48a48c10cf4ed572a619e17933caf0b319531e67ac637a64cb497761c3ec1ed9517f19e23c5a4af1ac28c48ae62e65dcab0b125cc150d21)
(k 8 18 0xa392112f2ee578cb056d212926096e1472bccd14928e639530b72d2a095f17e066cc594aa49532c6978b1a8e15359cab063a8eada1e13f2fcb392f1c92ca69476824c793022be429721c422c229820e21e24287d2c5710458c6a7e5f4a3965334b38bf25e0f233467d1b08b4bca503d87905d1f438b1e5f457d472c457cb39da548d195315b2864fca99461655647903da8e4c457d3f28654ccd0b29ad1ad58458cb2b76668795045049d95359c2b259c4487d3c459d5f0c8a36a096208b2c687a5e4081bc8f08f13f64c695612ae2b655c9f859abe5051b14150ccd0b128c22c282afa365f8ad8bca8e4e42c53b2a650d5913927e4eca0ace15322c8da5e5e8bb96514a3b42f26b45d1a5294b28ed33418246d9b2ca5dca9ab215343c46d7318b57d2f08b0ab1776ed8b19b58cbd91959d490b105589730ea1858aa61874e458cc3a862a8ad855a86102a48b12bcf1484cf)))
(br 115
(br 107
(k 8 13 0x5245d0de2925b89f8b0ab62fc56d9f28c16f30e9dab638aa994315b4fc5fb2227e1463463cae618d5c4a4b2e224b0850c9fae213e2665190213a2243ca92648bf0c28c2a922fc4d8816fc2e6a4aae2ec5d0448911acbd564392604608c931a5857110b0751925985f9825849fa923161365b8a48f6c281431ec988e24d856ca18b326c4b8c11d45084c5af224b097a7485f430aacabe9d842cc196e32468c2dc890c15cc62d61136c98798b9936d08594892c2678608cf16ec2a921825a55313b16f3045bd6907b33c274bb50d21)
(k 8 16 0xb1860cbd963102598b1936a49470b30b3524a0859a622c64dae61633a4624ab8af9634e48f16615e5f85796317e98ab605fae658d4905751cfb048497936224af04d8af17697ac61664e87d982a185d8a30b1ad216151d5b14316f2ee9095e31656c2f5690572a53f2924d80932de60afe2c25785957f61cb1a921d228d411614fc5645196f15e4fd5b0870af2fe5bd210b79365cd2f0af2b64eca350cb30b989b4fca3857a8609f0908ae4d8931af2fe60d612cd4913b27e242a19722b650cad3ecc906097215aa18ad82c29f93956d5908915aa18224af4842c6a18ad4bcb318b2b64fc3b5492fccf))
(br 116
(br 100
(k 8 15 0x34a3aae483c8529e23aa28eb9982298a1b02b88304752f4604d28bd8304a7584216b996629a920a1b4a75442823ee4a864fd73075a86c08c69c9302cb81d5d503ab4ae4ac2b88e29a517743c3ac6188599678852852b1a0b357c795cc3ac295731732be59b022e647cc11a5302b0a923b80b2788de8621e40d288aea8e21e4c1143604755615c456ca9878981182a18ab98115ea3860ac25e8b79b52c227e3043a85912f1863887d8c1ae63cb4a38a08b144a563461c528c11a10c1187295931c45cceb6054926c171304c70c12462ccc32b405853f276d2982286c097a448a98af8a50af94ad28c109b07934ab9b420f2305775244ec4d9a556c27ca992f50d21)
(br 107
(k 7 12 0x15f4fc51c57c57ca11ecbd0b714aa983793f16e295410c5a7e2be5e93e29256c449311531534cc9d8ada725289d97a16b11e56c346a4ae6528a4b0aaf817e3c9731732dd495041855255f2ae4fa1616630a30e2fcc9a92292b994a28e294c292e17ead83047d0fe0de2a815c9b1491fc713c45ac9882c65f8b1ae6a494aa08504bf2f4c3)
(br 101
(k 8 15 0x3c8b17242c4a3b02b88a9a423561629c85ba8e1392c53f6142949fa920ea164262b8891a7e27e2b69cb0a5882c5715042c63a93f52454c9f8b385dd672c6878b1b0a05face87afa17e2c65b8af5cd490e498134a392c2a92af8615492729094a8583d8a38bf21c2eea3818cbf54c9f858d472a63da4629221c5249f9476155f0a38f613f54cc2abe5b85ba827689f95315b48ca0848c302918612e698aa62be9f8b3a825f84e55f2a65ec878bda824484d826d5b48caf84fc9b5cd470be90e35a5dc615391631776154713354d23123505612f416e7d89708f48c5855f2620ee26c5784597e5cd331592be1e457d6315f2bd3916115f59d410b19f62fcb985f9735042bc5f8b1b0a5855f524c3)
(k 7 11 0x2dc584a72f42e29f89f898824a7e3097a1675c4b0a821daa497e0a15c44ed210b31d6a483097a29228452491294c31612e659c4e55b2a6504504a18438af2c430ac094356c2f49f0fb15b26cb745c1423e857c7da8e50490826cfb524750608e2284bd30c1774e4605472bead821d4911256d851412929889886054756c56d39282918c28a997b524ad84f8b71867d82f54748c56ca4abe50cc13b4c7))))
(br 117
(br 102
(k 7 12 0x4eca19470cf106a084fa661a55bd5f1a552452435c2fd4957cad8524d74ec0f26b51f51c2c4bb94950d871730b0ae654d412ae11930e6ba76276ad8538c3856d876b51f51c595431192e60c347d5f5248b16b1ad5cc5ad47286216ad86945eac22c2b48b592320cadb1618b5cc584b59ae1735848c96b47c570bf1360d775447973204e083eb5a286b89e21ae56d5f15f5253f)
(k 8 16 0x14915914926c51c2c23cab217f51c9b2927d8ac89b50c9f14314314328c286ac8f24fc9f2cc2b27d96e05cd432c4a715b0a716b4fc9c94947ca1ab267820d5929207da9250d5930450c9d31c978788ada7217a0bd5ac62d5f22c978b996e9f845a8223e5cd492fc4fc0f230432e45a7e1164384593f644cf0cf24630c8f12329c2469f96e5884fccf2d654c316a995f0b117a9fa462dcbf011667b562864e902286b88c10832be48d3f0fb2624cc2c5391234fcafb0a2620f630c5a4cf47caf8bf27e5e85b8c919ea4ab2658464d6965061d3b27d7f1475ccf32a630e30416927d4708b33c33ca3a7e27ea982056f4ecc916b28251ca98c3a924fcf313f2dca304ed195641ec6784f95f564c916e3c8a49531534fcbf14106097e61d5f42cd7))
(br 118
(br 101
(k 7 16 0x21c5582bd3f3ec50d69131286b9ab211248ccd2be524654c2ace2be524bf033d21182a48ada724fd89033d5b4843ecb49591215ccbba862d2615471854fc326aca92272352a1949246b3856d233347b091ab65ac48d670cda92b18d294957c2bca4ab229223eafaae15e564678afa3ea398627e12e2dc679e2242b984c5692fc18559c6685f99e9885fa664fd2309096719aa493f57d5306f465d9358d6716328659ccd2be52541)
(k 8 14 0x6395b2464c4508528a147c2d2a18a526247c509060a52864d8618a156c8f01ecc750c5089893f47d7307915248ca707b26250c799721431ec2c65391f5ac50c9b0a1936ad8a0a3611f2bc4d9e615347cb72240f2a4931054c8b2bec595b4fc59d412fc2825684e55f17215f2b4c2ace478a397311256455cb489cabe484ad11e8f84ec9face2ceac8c58c5ae60a559cab1675ec9da922b25245cd4747c2425683d9e21462ee6692f5cca0a86538ab93f16757cad8ad88b0831e298aa62ce58d410a99165cc19a45b160cd2ae3c8c35ed492fccf))
(br 120
(br 103
(k 8 14 0x2a6102525590518fa20ccd05ad591ac5194e08129c3e96221613f654cb2d611b1912bc81292518b288f96765459c5954329cb10b313f3aaca94935a6686b8594b356ca48c3a7214aa1a424484847115214e588b3834e8fa8e59cb11394848961456c23c488a533427eac99614914665ace2ce2b23354929c61ca4a420a5322518cd149484891530d7564292ac94e0a520453889335730a50bd51d8519435c16b2cd3b292b3814746dad1877548118711f51cbd1974fc27e17452b460d716652b0ea4ab20912945e99a31647cad96705b88b32d4727658a321311312dd5316b15b2be30ab59634e459d4122c59caf8afa362faab845b0e58d49052a92608438548438e22e8cd16716e5285e8b5b4a2dc914fcbf)
(k 8 12 0x15b27e11256c5cd3f0970a34c4244b3173484c32041f454864d491523884e90213a13a3f97e13628e4ecb3a322fc6b09f1365042745f91b2b609d3ecad8d661a2e13b30d212945244097318616e1594eca493e518b48b748454ca38c9848b0a5c440ab20c32a63588959c4ec6154916950d2129427e5a49f1120a48fe508329020f64494a669e630e27c29c8b05d26c0a2458650c2528ad93a0c23264844e8a39523287107b166409461360b327e4d8fa1464099a2920f6908a395307b524a3224c9))
(k 6 10 0x51ca48c38c29714ec305331a530ea4ab22de2b29d8b4aa651c9f85bca9a86908b29832b2342a194727eb985289b16919e458b49124fccd3245bc2dd3f06533c44854ad216927e584a332541)))))))
(br 82
(br 194
(br 107
(k 7 17 0x998a393f266186186744b2b0e8cab22a64fd672421225e8518638f25c8a39530c33368b9d21530e930cf128451c3c4c322eb483c8f11d21d261abe2d652442ca48b5986ac93b06190b4cd5343c52457d530e910b525170e92926197e090a92146a393930cfb)
(k 8 16 0xac9da57d3f0dd9da1cd3b459d8b1914cd230ed57c62cb5a32a9817f3b4589f6aca8e0790c5abe58ca997e76a922462469f95328e52411f0ef59d6b4fc16245cb3186ad95326215929d470c994ea49e205894e59cf113b2928c9e611e27e51d1f17e7585a4bf2764fca39490c59672fc8fabe17e59d0f0625492fcad82fd4928e54d1f2ce789da67826259c33d47276182a494ec38564a70cf3c5951492b6292af93b27e14943d533b45245654710f2f657c464cb54d3338c122618b7a2e5dc9c88ba7e18225c9c85f16e285471592920c49daa489fa2e30ca993357cbf0a390662c1421e5532b6998a9abe4e49fa4617a1175250b43c17b43ced38ce9))
(br 178
(k 8 15 0x1491924fc27eb582d6b3a768c84654929c29259ae62b659c59d490b74fcbf0cf1592cec98b39590ad9865acc94ec9c85fa7e6b85993b17e1792d69f91735c15933d8722ea499a06bae65acbc99ea18286cf99e0d76f567504f1061b0e1864842b6b599a9d878a861929f88c8b5ab617e56d3f2a61e2a18c3973186a499e0cd29267a82778a1864a9227e1e23eccaa865257309d853a927889d9f6cb8cc83ed5f30ea49530a74fcbf0c10c19914ecc099932519143504eb19b2be564859190a4a16292878c3949464a706f56725e5e8a196721666a823ece3)
(br 218
(br 164
(k 8 14 0x14e2fc2be9099f17e32eb39ae0cf59cef0658a367c979213acc91c625e0cb59cc30679c62fd79067c9f35c658e34cc26664a4225e30cfb3044bc4bcc11410bd97e878a0ace48413e5ecbf17b38cf133c57ca0869cc499357d2132ced0eb032cb989091269ced186af97e1da18358c11276acecd973076af6be8b98ed1c6af850dbb51cf105ed7d3c421c17ec58ef2cedd8b3ac6768d70892f629c998bd99e71a1e0eb1e2618ab8c94cc8ba32668878c997738c09f2fd5f1f66585b8878bf32d1715f1c60c4a66879ae1c932d4142c1e41d6af8a0ae65f827cd71a75ccf11733ecc31211d661c57d991672aede8908d3a160bf68d2f1476f406a3c87127cc1078b1a1731f455ca1b9acc87daf661d77053ae626c22e6b8ef69c3bc878af2be65815c770c126c9f15a5ed93324e9)
(k 8 16 0x67d7f33a625992c619a1da71b061bb334719c12c6588e925e074b061c697832c788c497e6786790b38c6b87898927274aceb1a820bd5a438c67a3219ea0864c65a46b3a7e17e0bf59d3f167167504e30eab063a54757c67c4bc45ccd32435c37e2c5bb19b31eb39e24bd631731c67d8b1a82a189d947121266b98a39d228619b50cddac6216b3867cb11863a4b3a36236b983a5432ce609e20c1724dd867ace878a3abe16632cb9a46077a8e33ebc91714730c6f533335190c595f3b4748f13325faae1213b48b85ac8b08b5a44ecc32666484cd6707799a32e2fc99ace768eb19913309997e658999deb39d29185f8e3192af8b385f9d22666b8dd9c68785f85a4b19dab38b11923a541099af21aecf877b0630627e669d62824cce346553))
(br 202
(br 144
(k 5 7 0xcf22448cc89692e6a99391731ae2ee748eb1733ed43)
(br 184
(k 7 15 0x1824ed970c138cb98f156497856cf12aec8830450cc97345cccd10f38c4fcbf05cdd5564e925e59d990a10c96645489d9e25058d0cb1573a4668c90c92b45f8c8ab617e3ec919417c4246e68919923224fcf112370c246abb4a28e878adafa27ec394165c54ca0864a8e0e9324aba861924bd590a39924fd5b5cc1575dca99da71b922ce3220b13c55969519)
(br 84
(k 7 12 0x678bf0cb0659627784f93613f3acbf3241925989b13f2fcf10c91536443248cace141324bf35c282789c610f38c33d6713f2fced0eb11935c6588f1732324185ccc91360eb4fc30d3b19951d190ed43c5910f38c1da9f9412fc3bc598324ef26c504bf0cf38c4108317e14133d19224cd)
(k 8 13 0x13b46429c8799e42c3ec335193ac3342cc7199f2ce27e5f88933cf10669593ac5f9920788fb1e48c9822fc2665f992224d704f9921ae32c64a1e1927d85da461925f835cf11922fc3c9867481e41e4fb3a40cb2dc578bb5cd0f0a396722487891ae666826674aa64fc48ccd2fc51c75a3214333450d9f0b9a86748bf0ef17eb384fd67464c9164156112a08a133448ce90619d2284a0856d0f16748ccd232e4848ce92c650539173189157644a099a38c564c70b114e28e8c8a08a738c334b3912679e219e3761e2619d213b48c879413341c63b4790e33c438c74a725683a4f10f11d27686796228666ae6e082867489994748c8799633c6b8e309fa4666835cc309fb76112a399a33c3a466ae619a719e20c72c51966481))))
(br 160
(k 6 10 0x3a4bf0e3335492e250ca39691430859ae324619393a45245246bb767886448599a292748b89da71ac60e350cbd)
(br 164
(k 7 13 0x17308c93ec38cb08c9866b9790ac9ae7d88b8b9abe242cf88587d9d633e51c3ad7313b3bc9f0eb04f9ae3bd9330d591a71d634e778758ef64d830ef4bcc90a71f642ce30c9b364444bcc90bd973196758ef30c0f26183c992116788f34cc3cd170c18c333678af26689d82ae4fcc1a2e64864abe4f82fc7784fae61cc29d7b32471a5e2c657c4bc27c57ccb64cd3ae6618658f10ab9964cd0f0c321e25e5f4c1ae62fc19345d7357cc942ce9)
(br 161
(k 6 11 0x6493622e2ee45ccd8fb2665acc925eb98e30e9053853aeeb9831ced22426cb1334224d70a72ee22416b5cca72c4cf0cd1872ee678b138cf1)
(k 8 16 0x789570acad65f9732c61d21d217a5f8f130c0bb96e5f9867687699e1866bab62be42ce31331575ac192ab9d62b26783355735c08f30ccd0b59663b4cf0b5aee2d6678679862322665ad2321e669de0f11f6619aead833d1938d3b0bc856ccf1aeb591746417e30e60ca756442cbbaf23b446419e58ab6b59e248c1da5dc5899613b3acad99235cfb08bab62b676ad2216af8afac69f8304d719233e38cb10b48bcab65e8b4979065af21872f2cd93e2b6192779862625e4b16645e57719b0cd9da5e5992eeeab761d63bc6b9d51c6c1829c6bb0638c735c95c4cd0e09021926b819a918c91f65ccef1aecc8678bb8cd162cc9c619e15b3349b0adb2e6587d99d5cc3c430cc935c33478a322ee71ae21da1da30c678fb3bc32e769960cb3eceb0cd35c2f28c9c65eab24bd47))))))))
(br 178
(br 102
(k 7 13 0x2921435ac4fd9513b43cc917e17e3254117b0c91995ad3f2b654c2825ac8315b116504664ca94e64a76192504c348cef10f087afa63c5586793f42d4138c61c1929f9495cc1c6bcabe3165cd413ac5e48b8a72922925685696b4ec59c5e45684f8ad5ad3f14e11e618aca923285cd6b0cf45d4314903248933d43504244568b1114246c3823ecc96714e7053f0ad50d6b0565872be9f9495e45242254345c50d41214f1)
(br 94
(k 7 15 0x57ce70d750d1702fccf3c5870f12ce2e6a18d70f128675ad62869788baa60ef0f12ccc314e38c564d70f114e6482cc6b992192738609c67da7602fc91ab678a7219e50d6713958c3c55f14314359d570e3564979535e45e45e4c9077a46b591702e657cbf3acc91c635cfb05f8a722e3ec2fd6b67cc1861ccf59c0bf33d871c6ac9e22d62f25acc91791620855e45397e78856cf145c324fb6953f0a309fb5a5f8af93f0cf50d9f25e59d41)
(br 100
(k 8 13 0x1f657cb384fce75644fc664609d6484b11212ce4fc6525e12f5cc7da861d635cac8759f61f61f675a4232ebca921ae3ec3eceb0d71d61ce24cfb3046f579056cb312f3ece711911235ceb4eca18738b597e3ec538b99de35d3f1d42a40a939dbd1bd3ac7550427625e599864fc2fd4113b3eca182824b8a91827799e17e7895a08b1e2b59411630cc9f69d8ada7e50ce71731de2fca18cc9211f432ca18b3149286bc8a1a822e45f91618757cad92f1493322e53b2861662c53f13f2fcfb3ac85)
(k 7 17 0x38c29c4fc5cd4316b2a64eca19162b238ca1af227e2d6a194e678ad94331c59c5fa8228238cad2144fc5e4e70cb11739c2867390ad2802ad9362ccf50c6ba2e5e491b221ce4e4bf08b9cebe845ce71c6af8c3a321ce1ce9c8c30c34ec9f9f65c85251921e276738f104647d39cfb0e31ce1562462768c99e39c7d1f6069524c31941e62dc7d89f830d3b484e709f9ce5f9ae27e1f6a499614e4645b8e71493ece31d4c1))))
(br 66
(br 202
(br 102
(k 7 14 0xb31443c92310f1e255b4a34248ca113f14327e4d8a115a64941204058a7eadb0e51c3c43248fa8e27e45d435cc5ccbf15b28e918649472768cb320dd98956cac89faa655c97876a7650d995a428428666573324878c6a823328c8cb95b0b7266b99193c57102bc778eb19ea19333244ccf113b48d21)
(k 8 16 0xe7051cf332c27ecf967040a7eac85acacb32ab8b4aa619638d47276504cf2c4152b185495e1432a4e314327425e7381e56712f39ca90e343c59cf1143484cf04fccf2a4bf16932ced0788af39c28478851cfb31c204a3a82589d23c2634788565a916735afcae22e2584a91731232e630e48c50c8fae64dab20a9aeeb98eb0ad1475cd5b2467489198759c8c8918b39a74fcbf6641674cd531770eb5cc39cb319ea1a42075ae62e6bba421ce3ad99059d3366478891973485530b30ddab659c8cb322b64d8ef4ec1233a45cc91ab2cca8e17e59c61d5935a9f94122459c2a5c134a3222a5710a999f5cc2cca191f1733ed592322fcb3b320759775cc7da861663bd3b485a10af0b118b16260d3f2a43bcd6ace0ad59d99199564376a19532c290859d3f15e55cbf5a4c9))
(k 7 15 0x8b96b2c60a12c47682f4ed172284589c629c3b4e922e5ad470759daa9856a9210b2c42d27d8ac8afb725a4612f464450a2e27e2a61e2ac9692f41e25ea8e524509da6585c947077972b5859cf145c184166ac8b593f29cf105f9e28b84fc3c54727653ad25e8a98ada7651c43c484f15245645a56713f28e7889f8f12fcbd3b4cf))
(k 1 0 0x0)))))))
(br 178
(br 160
(br 179
(br 159
(k 4 9 0x5e4b7987336678bf3061de9196b)
(k 8 19 0x6eccd96f6653b2e6070d7d37ed4b32352ce8e2b3ebd8f285bb529c855c1d75856f2ae5b8b09573258b1572c215aa186a5570f1b3eb0b16be83857d0550569c23c4a56643c4b7070b32648718b32f2324af0b095a5f4e55ec18b6a45f99755c65ccd9995ed6b1ab15766c6a58b0e52f2b58cdadec7b7a32a3566ec9d8f333605ba16eb97d5843956b6f5870f316b35c63ce318715e1f65b9c20b72d6da8ad39408789745c5b8b9b1e5ac8599616e42cd718e708a49aa15f10b21ccb1b535c6f4c33942be859c65287882b59938438c654e52040ad384c96f421621656bae15a38d2f31e25e558f32be5b8ce885b7267c66c5e50b31ede9952946a42b4e537a352b0ad667b261ca1ca35452b3235215adeb261c20ce9e2678e11c63c82b4e10cf3c4778679c65785b8de8b71bd3b27057d2b4ca9cabdaee2f665c2fc5ac5999e15a659ca3cc324ef0b795e2d6c39993342cc778af17a2fcc38e535523))
(br 161
(k 7 15 0x5498d5dc665930678cb3c41e26782accf324ef0cb38475820c1c25595a679ca1a95dc5299319938422ceb644b10708ef1c65286485797719d3c46f18d5cc2b4ab106678bb82c65599edd8832cc15a5cccf6bc1566785cc4199e31cf11ae2e671b2619967d691d66683847294a26c3357d17d0cf294708cd2b4384b30c763d2f)
(br 155
(k 7 13 0x5514a648e127e27ec88d50a5062cc894ada9aa1f47086c41ce1d6ab8f31de3eb32d487594a6486495a588528859ae38c3245e9ce39429462c52a466a97e13f60cc889fb5a2ee3323ad57059af6b0bca2ae5ecc18afae65dd9d1692b42b45995731635a55d9d48ccd)
(k 8 14 0x1af062d77394306c5b7a1d60cf1d6cc9de38cb155c1ca38cbf58c1a92c591306b98166b5b2e5cc5ac3842a4c94fd9119162c15227e2b4e56c43bc4fcfb13f6bc27edaae6cf8b993b2f62e6afb5a35a6f46359162c32e32e599af2e6db87d95e35eaf8758d562d832c467435cce9920e32bcb793f2bed784ecb313b33c3bd6b077b3a918f29774fd970b8b3ab98c699d2e2c58d68a91710b32a4ef2b4cd15718b2aebd9732de066ae691a7e0cd65c5cd3f5acbf5842d435c294294bf354728e10eb13f28c70992c186bc9f89fae65fb3e27e58cbb99d0eb3265dd8b09fb3a5dcc5b066bc32c7185bd3b3bdbb0be8be966324ad5cccd034a57ca533c7197762c5ecef0529aa316649f6033ce507d354a50b73846a470992cc83e9a91c2c681f4b3335734bd49))))
(br 161
(br 139
(k 8 14 0x18aac81e4b91732ce31e14a439722ce5485195a658b517a7082bce12c418e528d71675acd502b5931a92226296209f9666fcb163cbe83153f09763c326629812fec88628cf12ebe82accf2feb98dfad2ac85fcc51825cc2e57d1732cc5f416655ae66785697d5a52f39c1166a8678af64c2fe638b10c533c33cbd0c53041ce0795eccf302629ca2d26bab218e0a70f26299e35d9f06a95e304a30d507933d674643342ce334d70c531c3146b8b32e6c78598c88cd35d6b3541816458f0c55f42b626c8109b2ac638629620c526cbd182ac8ad9ae738c08b399163c6756b05e559314314a306649114a6296235c564b39668c824c5299b29c244578a314a2c4c516b2cc7384084098a19a59956cb85f4b5b5218a29d590b311b10a1aca729429ccd15935d7333cf1)
(br 125
(k 5 10 0xeb09f0933bc7193b35418acc85ecbb95eac8758c163c2b2579467386aad64bc32ce1)
(br 181
(k 7 12 0xcd3ac59c14e58b2228c978665a53353f057af61c15cc56a7e32a25e70865dbf56465c19e6b8ef14eb999a19a11f15e6692f384ad665691991993ac70856973334b3afa15e14e56433c5599a315730cd224569e21e23246a8648788418f1664cf191354b11c10c53955907295b302678d759d19)
(k 8 18 0x1e604fd9b3bcbbae63ccc90b999e3cc978ab5a41c667867959394564664b13cc64a321ae0a335ce11c6354728b88b49520d75cc568a73845a4b99b518a759922e2159314609d619e6b86a9c619e72a321911935cd2f1912c4204b9ab27396a09919b38c3357333c2b267841867ae66692f2940a718ab999e55825c29d730a7314cf15a588b997a07795a15acb99a1de97833467c7998f2ee539de27e5dc2ee67ad2708cc8c7953334ac9d62d297ae63320a3384668eb65c384bb9930e10f33356919914e77828d3f19a75ae6c88798e15f43bc6b8b98c533c539e264859c2d4cd1d6384f313f2d25dc759922ee177334eb1de394719569b8518c8ab218abe8b98b12d42d44fd734bce70a99a718119b665931c331e2f632e70d53565bd18f1ad6046ed67332bb838c78962b499e332648295692b259cf30bd8c9b02ac82f4976f4e746579))))
(br 159
(br 173
(br 125
(k 4 5 0xbf57c738294bf1621ce15e708d756517)
(k 8 18 0x2e62a433c9b82dcb99d62e62fccf05f99e2dcd71de6482dd0b0bd19230a5cca52b2679e21622b4584589822f41d43e8a33242c4e11a5564e70569c23bc1de2dcc95cc30eb385497e17e668c28cf2c4569e2b59162a630e85875867ae664858838cbf5e464abe09b32416e6497e05297a5f99e16b2fcd5162788172649591e2162c8af2739322d21852e61ce628ad17e38d832dc2fc6bb3654c334658bf052ad21825b9c6858788564f166c2fce719f5cccf0bf2d264460da557c26e5cc0b26a8e52fc71864aa65b93b05f9c6159614f142c3c4cf028cb317ec282ccaf1f460cd715a17f60cc539d951fb15a162c285698526cb085f87899e8f87398ac38e09850ac8b1614569e219e16e5fae6b596a09b0a31aec8828c911725f8c286bb065fcb48b0b0eac9ce0d733405e9366a8614d524473cd72dc1aac8ad61662944985e9366697e162204678d70b161d593c517))
(br 164
(k 7 13 0x57d1b2d438c39dbb1672d4cbb0627660ca712f2ee222295d11c20c92d4cd5cc3362b2b18528cbab216e66b0619e15a6494e7886acd2b063243359b4dc60d5f0a5077992cc870860d11335a55cc2dce291119f694648e10a5334ac8c9b7a5aaf20cd9aebf867835ca53543c4cd1c2b9860d7339d1706652f2ce528d2ab23848b8e712f324fb)
(br 143
(k 7 12 0xfb5cc1d60c563ccf1793cd7332417ec3867467567322c3870b0ac18cdaf22feb18b19f6ac82c452ab235459cd49790eb584c917e3325e45a477987614f10c95cd6b0385695e40cb99e5f8678b5335791930cf5e5853c4384ca8cd0cd17e5aae60cd5cc19ab98ca959614f15ad53)
(k 8 18 0xdcb0e0b514a85b0a5e414e5accb19719f614cf02ad9761c33c64ad67787797e1e2bca46192077b0a78ad6635910b30d75e430a5a9961ca5f8bc9c6af85ac2fcc28c9b2e779aa35c71871abe384fb0b396a5cc18a177695795ccb58744ca8e15cd873240b332461c6ed6b33ca70b994e61c3156b1a55e4eb0ef16a6aa462fe5cc5cd170bf2b2bc9ce0d73842fc32c5ad59385170bd39c322c785c8e717e919aa1d61776b55916f28c5ccbf14e17e5e85f95259cc93ed6119f1ae3bc122628bd1920bfb566299b2c42f55939c42ccd18338c32442cd51c635c6942b27385c97e648d29ca1366b8e35e43146a8b3992ca9320e7314394bf35218a66866b5e2c660cb32ce38c1623045f9ce18a758c90eb33471af217926cd70bc9ce38c5e4d71d6df818a4897e146c18315792c442d676c438c54ceb1532fc6b96161cb50d517f39cfb10b29d37))))
(br 155
(br 125
(k 7 12 0x16228c43cb74ec355230b739cd38bf86b97f2c2376779921772642c6c29e216e2ce614ef48c1b45e98a6a85793b16e708cf8ddade35abf8578b198326cb098a33acc98f05fcc567d8539d590a517739c614b1ab21c2b381ca5b9aa182738e160d490ad96e4842c2614b72c55f)
(br 188
(k 8 13 0x18e2166b8628a30c569ce70b138448cc08d68c1b6e1c66159d19f69d5b1215cc69d6356462c42d692f617b39d230c88cd62ceb19110f23e3bc2dd9f60c59d0b03259f2fd2356d570628ad2dc03c98a7597e648b9875a32232c29ae18e30a609c60e716e8c9ca1c20c29c2528f20e329491ac60bf61ceb0e70e32f438cac967614c10c51ae091314bf394b50bd0b1216718eb0358488eb2fcb998a7387382b2629d65f8f332417e7599a0a918a2d4e717a1695ccc90551872b65a5732dc5a475aae31e614615af3ccd722d531733165ec5cceb0e161461466d7758d49)
(br 195
(k 8 14 0xb98b306496e3bc5f98a758859c6ac8718578799661e6c28bb10b2fc5dcc29c6ac9aa21616e56cc186159d4ec4ec75875ae679ab26b8c285f878b0a3cc478c2b226a8c50ad96e354798ef32428c798564f3322c28c2b1a6baa61853cc17e674eb3246aa921ca1e6a48091564f3614d70244d7564e113b17f42ca49c608f84898abfab22fceb05baf648d6104d8f32c26b84f825cd79e66b8e35a41aeb485b9ca304bf24617e75aa61e23ac2fce31ae17e59c4787098535c5847d15a1766296ead96a13b30a0f361412e2d58542d5935c2dc5fd0b1494ece302dc5585b97f42c675235cd5906b8c55653b3aca7)
(k 7 14 0x529853cd591732ae75855d0b16e718cc8b1ab22bce11591593045f9ca0bf4e46b490ab26d417f484609ce3ac17e26d591627298a0d5a725b88fb7669c5fc58d392d227656cb1b02acb0a16761430ac0ab618156c3ad6f315610c28d71ca6bcbda720e560d810e56346bd6912358c2b2c2961305531611696d462854862a4259c6098b22c2a41ce5f8e31c135ebf991485631b50e709f2fc5b98a2b4e555cb5))))
(br 157
(br 164
(k 7 14 0x2ce1de2cc6b9e239c5fd0f030c9b56c30c69461afe60c335af3161bd465672cc3245646490f30c5651912161456d8335c33c739c618a38c2426b8e312156cb392260c4842b4cd6bcb50b382b279afe6ba32384718c929d870b514a1662b25387918526ce50e53142b66ecb7844afe584eb3241f45fc61cc117f3145aab2738664c6b0631aac9aa384fb)
(br 173
(k 8 16 0x23259ce51d66786a87899e718ac8d78c52c4e7051a1e32e2424d992614d70385a76441cec895a1ad794334ad2ceca8c896930ec282c4e730e1666798a242136ca9a92c2614d72d41813266155f2d21ca9196626c738324b38cd48c788e73bc19e788ef04798a2b2599ce1de6485fd5913628c66a46ca819ccf2be23c1668c8ad73c19a578cf16ebb8bf936c38908a335cc31230614b1167464e50c53c4cf1235fc0af121162599aa334316cf99e919de35c146334d743d6b0438c11ca232584eb1c211e28ce72cc71856428cac9927395e2fe14617f314b139c728e30afb1243c38c62b3e25c6242c59f12e479aa384b70738de3bc384af056afe18515a5babe1ca57962121604cfac223cc316135cfb)
(k 8 15 0x6a8c0969315ad33a1de30e6a84c8ef18a26cc31c63025a4b198d3ed8556406baae38c7d96aca8cabb629c1de54d952fe6196b05ad1921e1233142cc62ad6778e365c43c6b4c28c548c1aa59ad6bf85789085eb5abf8394608bd6b56f3ed59362b086b8c39c630e8c86056b05bcc339466433ca70cf37e332cb9bb33eb59de91833ce50c28c699e72a3238d8709196638cf1564394c28d7072a462fe5998630e30ac09827d819e6a8ca9ca91aae57d67)))
(br 164
(br 195
(br 172
(k 7 14 0x2f23ec48866d6329c58d8d0719823544cb32c286f5970b1b7a2c2306e0ab6d28b39771c10f146d5b6645cc1e238d5b69d790a51b9354304f1615fd167306332a984887390f1e2ccab6ce8d6870426dbb56ccb96f1a75ccb089796f64da515b17769c6ed936641ceadb3a332c285385e4b794e2d4f11f6132cc8b18ccab65bce76f4c5)
(br 112
(k 6 9 0x33d0f1f6b38294a716615f30a598e32d4354fb4bc37a2b4b50cf29ccd0b30fb21c59cc194618359ca718315a0ab5cca74bcc9)
(br 222
(k 7 13 0x62c2ddaf0bb9532955b0a51790a73245a829593314f10cf16e232799ae2a6728be8a538d670c10fa16735c7587d315ad0186628c905a8ca29ccf294f11c62c673a420a53c414a679c631462c538fb3947383ac77878ace529929782a656d9d1791d7186ceb320bf59c718ca22e30c348cb9022d4c515b2b4f10b399b2c66797729ccd)
(k 8 13 0xc986cd996145cd7715b2be4bc6c497b0a25ebbb3e0c53c42d4d51d61993c4d71f6325210cf1e65dca715b15b1923cd9931ab389799d2ee0e35dd8d1a533a3255b60c192c995b0b0abe75856ce343c5cc2b46cdb52fa675930b51923168b8c32faad8be8ccb662b5af3c456c5e464ae62b65a8a75dccd0791ae22217e444e73144444452f2426787198505f96a8895b35439433cd512e1ca7582fc8f1aead8569663061663adad0e71d69783c55b484c52dc2d4649172ee30aaf8539af0ad6645cda54bc0d556c56d9723238d9d19d315831b530a1a53c4c5484a50e30bc9de56c7599243c2acb98da8a995f6759309b33abb8619d60c3674674c956cf1335d1))))
(br 139
(k 7 12 0xd70cf0b98d559cb307d8cb97346d9319e614d73c41735f4b31ae738294878e72facc9a538417e528ad18535c1853c45f9732942dda93540b52cc7da5e21eb397d17d564e119b2be43cb999ac6864c57c35460ca52fc56ccd2dc376cd97333c5fcb9ab2788628c12fe5cc908bf39c2b2878fb38563)
(k 8 15 0xe50cd0b5394bf0c52be56cb98628ad973354a51831935ccd71bd366b384d97319b2e6d989333456c2fcb38cd1aeb996e788b786a4c12ee7786b86bae6334f10c53ac2fc3accd57cc90bf242738678b98b99ca9785cca51cab38bd973334b1a1e0e357c5f8ac9ce19a2feaca1e0a51bb2dccd09119718535cb994a909830d3b4aac85f959324f11850cfab259c3c473a5e34a7086499ab987399f0de99eb38d2ab2878708cd0e156c2d4e31d66155f5ed7915b0acb4ab18d795b05b9ae17e72ac63acc304398628ce107598d2de2b2b1986052acecc96f15958cd505796363428d993857705bb522fc38c32438cb398d354bf06a8c92fd9f0c90b999275a42528e157c18518d5cce530c2dc7185bae62e6c29aa0b3324e14bc0c534aad8b9adeac8e139cfb)))
(br 173
(br 120
(k 7 14 0x5b8cf29414a628bd1830b733cb105e99e4caf20c294ac19f60d519e528c19ad654d496a30a0bf6145685985f99e35ca5352eb98609b1dec39a90a53ecca83158339c242c28d4ace67a461aa3320692fdc13142f418ade94a37acab0a30a336b3b522b56b061cca99e0588996f5991bd654d69a93545acbd6146a4ca96a0fb664332b58bd6a46643eda932a618b531430c38cbd67559)
(k 8 14 0x33c57ceb0b939c0c3294bf0fa1f6186588528872fcad3945ace10cf21e2fc314e70bd1322c439cc50bf295790e706798a35433aac9ca91986186186628e104cab230e518cc98a6a8628ccb52234b13ec48433277a463068785e8a50ef1ca6297eb5b4a242162c28485b135a69458c56b520e16c5851e419e19e71a1e3ec264e70909ad61cd4abe1ce162c28739ae629160e72049083297a15939d850c2ab221e57d67384af1770ad2fc2fd590c3ab2c282b2c298a2ce615a913630a5f9627296a067d791852f25f9231ce2f2ca8739f6de9160e72bc7d8588af1aa2e4bf30c6b49096a17a18a30ce719e35c718589c21593851f61c0b72fce30c2b06564e758d69))
(k 8 15 0x5fc7798a1c2394fb1ae18a06798635ccdad65cd8533a30e33c3c4c316a0a71e22fccf5ad0f1ad352674186708e51e21666a8c5614fb1870cf1b93bc599aa062b76578be9de2cc10e658cc97b2cccf08718a5f9ca0fb6145acb330e2f630a6757333cf148d6701e2b1b0e3ed850fb32ab98708759f60cf61d730bf0ccb52b99e2077b3669c314c3615695ad1f1792be43c2f6678e52fc0c50c52fc15a6785c97e1662fda95ac2d57939433cf148c22ecc8385bd5ad0f59c326394c5a2e1cabcac2ab85ad8b1236bc6e5732be33e61491b0e0eb5cc3ad8b1c6394b5052a1e0c797935d0f17e6780d5294bf614718cb05eb3a5e461c2d66b94a14a488c3ab2c299e78814ace85fb7217e5e4c296a728779b930e2d4d506156b2f2658ad3c52359d53))))))))
(br 194
(br 164
(br 172
(br 90
(br 116
(k 7 10 0xfb06597345c61cb193f39c30cb19c2488468a515f11a618b1851ce343ced0bd9a50c2469ce6086b8b71866f46586194a788bc8f12ee14ab197b2c218708d1932955f30c73922c68b18619e23ea7b5730e7ae65fdcd0c1076ab65cdcf1ad326b1abe0b1afee684d9773461c28fb5ac38e78af8a569c2356169581)
(br 193
(k 5 8 0x57d1b5ec57cd2ac611b3ec3ed1f2321ae46caf9e24dd8d1790916353f)
(br 83
(k 6 12 0x2c65cc5297705e4a55cd2f33c5e4718bfa6e0e238cf142c1e25cccf09f17f326529ae798758449ca88833c7912212f1c635c713c48d046ac6302b987daf65fcbb87da5e768b1898ae635c35cb1a6e3ece1)
(k 8 19 0x18157c1816b5935cc23ede83c5bd68d7b0c9a4215f64d8158c302598c3981314604fb0b37b4528c38fb23e6a8bf9870c0afeb1835d7317f604d57345ec4dc90b0ebe92217965c64d5b2fa5fc634c98f987db9ec09a357c2be37abeb461863846a9f62bebcaf62662665e4d3b021f6605935cdc5073af667c21eb08b199716343c9b97364caf91f33e15f2c2d284c59358d3f065dbf21e47dbd2c6bd8f617b2420991da21c618a561c29476af61dab19820c519b5eced3c5bd10f0cf1ca19e71b0e30e6b59f1c51da5f57b7241d95f4990e31e252b4a17e0be6a51f35465058d7b3c45fc57cbf9322be8db922c244b1a1c630e5ecb98309f638dc93843c432634a8898a5fce719605f9f65e57d3945fc61cbc99e718b18cb0cb0e52767d91f30d8d02998611f14c719732cce10f10bf3ecd5245db))))
(br 98
(k 8 14 0xde9210716644e8af9bd2c61da39c6ab0e1771ce768769aacc8f21872f6e487d937664392bd9630d5664e72445e46b43a4a51aa5f84f82664f9791a464c64ce934e4cb5a5ec0b31e533354e703947930c1e42643cb5a7383c9aa7db4a37a3ec27c27c4ddbd305870fb13e4cdc909108a26e3ec27c8b9ce4c8ed6643b4738fb5ed7d1ad1a70e727c450bc89f2b613eb999e236236bc9ae528326539331f65297d5ec30c999962c617b244ccb0e2b65ccbd99930658cfb1872f6999aa0691cc5289f0a55ec3548506932ced3c41447244ccd51863c830c6a8f21827594a08a3480cf5eca51e464cde8d21aa4a9e21bf715810e504eb026b86f4bdb8a60ce71aa05513ae2baa306d28d28e2b02608be8bb8c19ce2e8730e51ae4f86a8e75edc926464c2958717d5ec5ccc197b69413e6b8e50bf39d8124519)
(br 106
(k 8 14 0x13a59abe5cc6758715f2e66b9e223e61cc1a3209f39c47d3705998730cc0a324c865cad9770ef60d190bbb32c3860859aee9b867cd39ae4bd734cc61caf858d3747c17e2be65a3e789da18d57cb982ee43b32244608b30651223cb0e236b18448791cd0e6b323c82cb1a3326346524460ccc865305b909f1822546597b0a5182b185b8d71962ac57cbf2445dcaf966788c998d1732fe132c998d0a55edc518d60d1915f2e62643c5632f611b5ec6ed6360c19334ebdb0639a2c2ed8ca608b19222e63da2657b19358d99694fb)
(k 8 16 0x8c9a516123430e584d75f4e71e209f0ba31ce7186758bd8b99790fb5dc639610991f6bd9ce42ce305d17b132be88d33c186708709ce3c49d1da2144642fc29cbc9e2053af2789733bccf09f16332c29c65af660c196ce8fb664ed042cf126ebc93310f3b47d9c6153174464f30f130c1867d8bc9e2464af93e13e85830d1911a57c7d9966b856c6b96345c11a6bb0e14709f57ccd846aee6597d3ec3ed37384a505dccb04f9ae1f617e46861b4a65abe34a3ed7d04e996266858bb9da87813e8b9ae7894a1ce1e216e3c4a535c6392a01bf6955f2ee7d996529c27480bf30ecb89dafe5cd0f1334dca50489867d860af20893045e47d94a768608186f4a1e14e9b9790793eca50fb265a50de983234e2857c30cbda6633cb31ae19e245870791227d981295191730e76f442ce4af6266d28608bc8bd977724a71223a5870619221f639c9909d3b5995f4e5))))
(br 116
(br 112
(k 7 13 0x4e857c0d62343d922091336afa2e51cbb8bbac67d99652827ca528e43c32cb70fb2ec5f4c309531ca110f052b1a4fcb1abe5e45cc39e8babec081bc4f8b757d871615f415e28e8d9f658cb982ccada3658d5f30c0612748d95b72458d8131cb5)
(k 8 16 0xb98a993614aad84d8ad8f6294b507b13f23456c2d553294cb1533146045a98e15f236136ad963294568b195b08d08d6041161ac3b996528a38b707727656ca535d5f0bd88f94aafafa0d757d732d41ca2d4294cb57c332afafa5f849851d812d40960c25b8932d4910913024c85a92a2841a4be98a0b317ead8c9ac606b326af8508afb4aad8adafa6594a7d98610f11a21e4c4b52dc2b687864d0f58ca50a1067c909c932c6b8bcb02634b504e8c109d2fccb18a30c32cb545ca557c1bd2956f2bebea160cc8e6b024fcb18a997731230cb532ca505ab020c4b1658c58d472e65f4bb9965282fa6594aad9f62b614aaf96318e3150f3b4302264be98a11a2641644c8608ba2a96a0e30e3254c1186302628d68b196a4c851cd7234be9220b53265fd634c4e7))
(br 151
(k 8 14 0xb98bfaf617d14a618678c7384b51d6173186bd98b39c3b461873af234a14ab786ab1a3b43b58119961d8b1791813b4c3af60f109139d8b1ca3ac6a4728a55eda306aaf6394c39835fcbf0294c15e41cac69873021c2bc96a14a384c09da718618b79831265f84685998217e1a31fcb32942fc2fca50891664f9aa728eb0d53b47382fc5a8c1294e3052891354126489ce6281aa508c696a5b9c27d8af862ced2f2b981e2b899e35414a768c09aa262738769cab999715f38cbf0e73bd53)
(br 144
(k 8 15 0x1830a3b0e6786a9a1306bf86a8fb04896a22e6a8ed39c2cc354618c7294679e2c48316d4b1a1a71aa3b57b0ed2f6bfb3228e0c5b3260ca53b433c768a53c43b46b8312659da52afeb18294768d562c28e73afec38e7876b320912d4528cb05b8cf32ced58c5f58764c196568768e71ae5a8664bcb4e6c43c59330e6285a8bfa2e23e5ccc58cb3b4d56055f0c09ce30626ec496a32c1f63b5731af3163963ec9d97b2dc5cda762433c768cc98b2c6c499618e3142dc529aa33c3ecc30fb3b41da7d8b50ed6643b56332d9357d6f0c085a97b2fe332604cb2fced06a97351c1da30c6aa8ecd866ced2e6bb8294768d39aacc869cd5052b4e67b0eaf9831c93326a57d3c411732ced05a9ae619f6ad81c6489821814dc51d5f35561)
(br 95
(br 207
(k 8 15 0x5cc71a3668c3ec295790e2b1a585811dac58bc9870d53ec618ed5ed5f046c68da9216bdabe4ccb9afa07da36bd9612664fcb9b060afa6ebd8728d5302999735dc46c6c4c688db0269d8b2c2b88052b467296a11b354fb1da30d5f1335dc66430d1b60d6f02ddcd1616ec65a661468b87285c5192946a9860e52946349130e604b50d394a0c32951b13315f2e68b8c32dcf10f130e57c2757326e1315cdbb3b553065049aa634a0ca5a99e2dc5dcaf99930c332bca16528e299b1c557cbbb0230e3ec46c930d566c57cc313330ea98888bc96e738685995dc910a523216a5eda560d5b)
(k 8 14 0x1631635ec7697d0d5634d382dc2d4e7186af8bdab617416a728e323422e3055f061abe4b93f2a634aad87d8b70b745d6335439c56d992debe92217356c6957b31a2e6b781f630cd52dc2dce51c63b5630a10619ca8d88d9c631a1d646c9f18d2d43ed630e50e546d7b2dc694c69995fd5f29454c394c316f39d310538b1a626082a485262604ed0991811a969c2b62a6b79612c67385dcf10a9464be99ede8d22c69898a1c633c7596a2c618226446cb19772c2d7b0260cd50679821531e2678609ce30cb510a16e1a73c47599e09924c8897d1115bc4fcb72c67398a0fb58c7256f1892bed28af8bb9613ed8d1530f122e61d5f604d5245ad))
(k 7 15 0x709f64655b31a4fc56d731195bc5f56107887d823e449f66a8e11ced285a8734a53b43ece14dc14a7da32b18c6ae616a06939c6a9f635c1ae7383ecb73549107d8912cc758d71aa618ed0634b73ec718d70d745c09f394fb30c38c7d9da5288b8638e32d4354fb17f1ae0e52ccfb30ce157c0d53c5170e72d4464b19863b445c314ed29439cbe9c21c21aa8f9f6ad89b97d15f2fa7091958495))))))
(br 172
(br 155
(br 106
(k 8 14 0x8596705face1e68f85d98a2e6314d71943cc8f877a46488605531e21369197a2d268caf8c69691bf2fe1aed1ac6e5857cd716959d9f0245812d26b96319359cd18d1a3eb986b8dface392b991f0bf1ae1ae8f8ca1ae3cc910d72f5872d459cb98dead21932d2628ddace2ce13e6291f5fc5a48fb4e18d5dcb4973675db16331a376b48b38c564c5cda70f10ab4fd9d60ced077aa660caf82f8b70e31e6358b35dc30e598c39813141de62b262be42cc19aeb98b986b8ab17638d9f0e364c798ef59d331230d596e30ead89f99f48d77326276bf8bbb060ef18e91ace2b664c13e91b0e276bf862b06b496319f57cfb)
(br 107
(k 8 14 0x1ad0c52e6a98448c10478b74cc2dc990a529cb905b97e6284685d060b2a5281e4b7264b542c0b55cc4ba164f84c8609734cc7d813eb9a66306bc9ca3062641d6af95b0b75cc3049f4cc7d98a2e62445a45ccafb3ee28b493f1695cd831732d258d312d4e70998993044ec60827cc10b95e46393366c3050b29427c27c9f92e2a62659f0c1932b982e860ae65b854c912165296a11632a5385389f61c59d3307919f1acb993f2d47798a7985284ba760ba60c54c3cd0b61c0b22550b176ca8c3ac22762ec912d42d4c0af211a7d9c237e13eaf84645aaf24cd5309717f16a35a762a65cccd93339cbd)
(k 8 16 0x3024a8bd1791634c4b509896a768608953ec37a6b4714d696e58df72622c6be869cc9b4a58c2f5815e458c2c4272cf981264488bb2625ab2a1532e6e799b3b415f665731de37a1562dcadb5615f3ac5db32091664c167c2be2bd7308315627d9f1dec9a6613e4fc5dcad9933bc60d7f2c67d98a12217e5f4b1132181264302d697d2d4604264588792d448b2a0b51323c8b9a7213e488beb32998bf9f67382fab99ce1621e4b717f2e65385a93e1ce1e4d2932858246488fb2f2be839d230ca4c84ccbf464bd0913b4e50bc8fb39c528bc87385d96e2ac2eec39322ee538d38a9b26bca222d4c11690cd9772a6694e530464cb53b45845785b95327657c5a9822f27397a18261c181305932d46f45aaf2859c62be1812d429d6365464ced1815e4e1)))
(br 157
(br 140
(k 8 15 0x13316a17a17ab598335c6741666aad62d660c5998617a354d73bc3546355f0d558cfb04cce71ca6282c6628d523c728ef30c25c61ce715f30c1ca6199e3261ce619de598cf8ef15e58469cb70e55ac67c23cc31dec99f6ad87186a91e03bc738b76ecc7b9a31eaf9633540f22c64a9ca619f609b39461c6ecb49633ece714e628392d18f361c306d18c317a3cd691bd58c17a6a85298639c29ca36042e45e84b8893558d35d7f16b0579de16623cc31f66a82bc57cb314e61859853ad6678c098d336779ca30e2666a86a9620973548d96e14e61ccf38c30e8d82d4c33cc30c971810bd5a4ef35d67)
(k 8 14 0x6185accf0c55fc2f44cc619de6aa461953bc3bd6b0355816557f43c31a6b8e7186346bfabe1ae33c718d6870b7e30e394cf0cf29c1e47299119e5f4ef48c38a719951da2be61ad2b382cce50e6afe58c58d8335458cbd0d535c2c6619821f53726457f33e604b198a0af0af2be7098638c5f4ef1ae355673ec0c567c1cac9872b024fc2c474b0eaf96a1c25ac2bcbf8b70af8cf2c4e511e26cc3030d6967c6eccf16330ebf9ce2be16e629d215e2cc5acbe9ca34a5a427457ad66a86199e77a460c157c67ce70e71aa77839cc51de5782c4c99de2c6bf82dd8757c3265acd397f11e5895e584c31ae7d8478fb08f3843844b8c096330e5a9ae1aa2c4354b33bc35ccf43d5b))
(br 156
(br 143
(k 7 14 0x18a0e92d46b96b1870b10bf2d55b14758c2fd6b19930e6557333c17e4884db36136c397304a88f17e17eb38d4936c38c39630ef5ad912e64c9aa78832d471870d551cb50f114a3556b43c0b53856b0e15a4c316b0bf16612e5ccb70cb12aa39e230c2d4e90cb0b11630b32bcb530ce10244b71866a8e9314fb)
(br 173
(k 8 18 0x1862d40d751c5b9830c35acd50b518667416a659d2858bd1730c50912c58732a2f4cf3c42e408b2444e8b98f2628cc966322b39aa0af234bd0cf0b13462f4c30b116e2f5332d607930c588c508f1de2bc67932c89ca0b917f2ccc338434e598b38b318a7287299e5a85acb117a11e32c1a45e96b0ef4ccc51361321ecc18bd2ccd53c45fc5fccb0469861965a8c52fc6385e8c53bce948c1622f44e9953143141c5644c51a5394704d510b35d870c5654990c391e1ca2f4cf16330ebf93f0d70c561c74b7e18767c9fb465a834acfaf62f677877ae65dd3339c2cc2cccf1ae1d2ca83a5731deb581ce599673546ba668781625b9960cb0f12dd472d61661667796348cd50ef18a166bf85996318a5f85b98e738694ef2fe1ca5f8d295e59c73c2dcb3afe598df8d5afeb192130cfb)
(k 8 16 0x17f17f17ac38e31de2f660cc396b2fe878a39635f42fe628708e72cc28e6585fccb30ce907398a2f45acd533a18a749de9184687396a384244c50b19ce588b58bf8b358cc3183354fb1331562e6678708d745c33d6b0e116a6182fa5e8b532c22e659c218e3845a98617329c30cb333c5acd50d53cc13a5acc32c616a08767d330c35accb1ad2cce50c0b7e4cc03d9864e84e921244d517adc8679335f4ef48c0a7384628e31ae35433c6b8559c22ecc30e12d5875a42fc71817e9799e0af28c3bcd56fc71af60ee30e1aa6797e14a719562ee21e3bd2332c0b517a679862462cc30c5793f19e30e599de0c30d6678b32fcd50d535c61c2f4c3bdab9ad6788eb92f10e2c6df8b1b361deb598331e0c514a7885a9d214a729861ca3a4718919de18a6196218635c718619ca35448dad2dc2bc6180d6619ad2bcb50d507930c2d48d684e13ed67)))
(br 159
(br 140
(k 8 16 0x2fed585e4e715332c71ab61ae39c71b063267d81e2ad99e0c564c1f6d285e96a29ce532c2f4c19ae1f65fc3155b39c6ec2d4bcab62c67d9c6a385f85b9ae16e2fe17ab39832fcd50bd1aa6582651f16a2d6538adaf268c2d4e51a335ccf0b719e71a362d2306d1859c8f99733c54ce315b1c65b8629ce35c5eb0e35632d170eb19e17a658e31aebc8bb98329c17e5e85f9aa38c6b8ad97f39cfb67c1965e85284c8a730429cb91792f4cf04aaf273839d5b2ce64c5fc7d891ace4c9830991723261ae5c91668d6b354ef)
(k 8 14 0x2fe8ba461aa5fd6b077a46c38bf8e72d448c48d932c65acfb2be1830bf5ada533217e2be7185f9dab486a91716961c7685f8ef5ac2d4b13c41a75a4d296a3b4322c9a2e73835c70a2e1aaaf96b16239ccd9f6ad8dc8d68c1ab62be48c2f4fb24439c584fb305a50cd94a3b4588bd3c5790d70a533c5e8c50ed32c65c5a57f2fc38cd18b8afe5a8b48c39de2d2bf8e339c384fb4c43ac3b40ab32cc551c5a4778d55ac32cb59c27d829416b21ced32cb516213e2ac4897a1da628768d72dc26432cb58a996b2fcbd05f9222545e98a15b2a65ac8b2945acb10932d65a8deac667866c7d9872c61deb5b7e2dcd53c51f0c9996216718d70ed2f22b6c396b2fc67c5ac314b51aecd8bc96b16b3b4cb0628d537ab5b220a510e76ad22162ac3268599e3cc718d761cf101bb46cab5dd9b0779912ad6b2be7d83762ccef35432c634bf0bd3ece50cb14e7088585e59b19b6ecc99de67ccf48d67))
(br 163
(br 143
(k 7 12 0x61b0e6b8678609aa187354c31620a3186355872f4ef02f658ced32c6b8e11a73a4b557c5a4bf8cd857ccb5fced0d52fe5cd9505a99e32d7905a9c533c0ef1aed49aabfb0e2e65ec5e46a86784399676b362e66a4be85a9ae0931ac519aac3b4e788708cb18614e678638c31966aa1e2c61691a51a710eb4ab614ab185284f98abd9da6585a8c11873bcbd8bd98e2f665834ec0b4a5b85bac66a84b84b91e3545382d28d963294cb384fb)
(br 140
(k 8 14 0x19e718c98dcaf67782f4cb0af38c0e36b452af6678244bd14a30e2f433d93254ef6940c999e609de14a2d4e30e30c326c244cb3958105fcd53bc0ab1acef18132ce50c0af2236c39c6ce873833d870adb0e619de0e556cbf99630e4cce302443c996728528609ce3025eccf38c31c304cf04c97a728bd993294ef5e48f06784d9ca08f6ec26d9339c33c72996ad8679695cc11e7286199618673afe29cc51731815fc302b995f32c32d6317330e14ac096366c61cd196346c1835fcb518a294314a717ab49ae0c32945a80993045284792e618bd61c34261af6044b42658c50b730d81394718ce84fae65a45cd8f3562fecf8c3973694c18d397f5ec714b084cafe63c43b022beb19aa0c09692e458afe2fe5e863d7f3145fc5b98211230ebf8b4982dd87246097a6056139cfb)
(br 152
(k 7 13 0x18adc862b362d4d2819ecd8ddaf6718c98618e1694cb1870c35ecef43c17934a728cf61c18638e6e59339467af632c1ca6585399eb9a461772f67797317b38c17ac9996788376c39de5cc538918f168c768b55a434ed28bbb3210f30d871a75a4b19f61e25a43c46ecfb61d7f)
(k 8 17 0x30e2c60cf18ac386ab0277a4616332cc38dd9de878d1abe18718748da326660c63d633ec3b4d18694b09aec38c0af23a416a678ef0c516a0f88ca5a94a0b561c332d3b466a9ae38c3543b4588bd314cb18317abc830d173a4f102dc748beafe3c4c315f3842dc788b53548f0c72bc1866299e11e3947887296a5e430ce932c2f23146a8c72642fabd9690a30c511e6a8be9cac39791d2619de918458b70ef11e246579632f609530c5aad2dd830d811bb61c76afe0d72d59339c23c2faca831ced3a4c3865a2e16a34abe9810b117a78af2c98c08e930eb08c384697d3b418276ad2cea1e2be30c694234c3a1e2be18ecfad2ce8cf98758461c5ecb4b3ed38628d71a731c2c443996778df97b0b561d7f3ed5b))))
(k 8 15 0x2c237a1193bc7388c9ae38c48cbf5859706b861d6b394bf0bf24661cef0ab38c3bcc99c30cfa46c8996b385ad810c361c30d9905fa321962fc73a46cf8bc8e6a46232cd861b22186788c99ce7787186bb3e11e30eb38d73550f56c58c6346781676e4c3394638c699e778c699f3263bcb199691861873b2ec385f97b5cc34e5a96b0dd97e76ad20b497e16b21c4ab36679730bd0c516a7697332c3a467ace0cf294629de31a5a4c39ae38c18677b2678a6221e1de5a4788e34c52f))))))
(br 176
(br 159
(k 8 15 0xa723e22e29cb59ae0b91226a8cb16b384fb07d9aa62857cb51794648b8a398f3167d8384b51233ec45c36e6a8e10d5314fb0e32d47b0385233ec3ecada2e18ab5922c8862ce119e2d6778e51c6539621ce1ce8b85c89b91715b57c911ce3127596e3ec1ca5b94e0ad39c2a6316af9d6678489aa1ce6b8ef22c1f629cb90d565457ca98d51ce489c60af9ca3546b96eb597e1aa196708bb833d23276ca8679195aca702acd51aeb5829ce148cfb13b18b57c57c38523624b58cf9bd5dcb559c3ec2e448a4618b57cb70c51622dc5a85b97e304e70c515f11711a918fb2e45a97a053b169187dabe2d65a8e7384e9)
(br 163
(k 8 14 0xc50879191cead8e35e439c39460a761aa30c5eab67d8878709f68f8779191f6172af8e30609861692c647ab626c0de629f61f6719ce0d78b1ad2739f60fb6bc6f5693bc2d51f0b490f3ece30e31f6af9aa2d2097146619f61aa719c22de464254e72be6bb0623e1ad6055b1c632c57c604c32c61c2c39f60bd1725a97d03ecb530ce103c85eade6285b8b115f2f4b52c665a4615b05aab67098e2d656c7099687830c58cc53ec5f55b39ce90ef17d38c19e17235ed29aa3a45bcc398a77832cd518abf877ab6918758618b539c39cd55a4186748e757d21)
(k 8 15 0x4dc738694c89d2918c30b72461f6c88c30de96eb4b06246644644748bf61cb48355873ed6b0678d51aec88b5a420d5186778e31c235ddb0b52f45a4b59630e730d830bfb060b71c6306598ef3545e87398a30cb10c51bd28d9f2427d86b8b51863ec1632d4b72fa30ce70c548ce94ec34263c718b739c45c61874ad61c63a47096b2d42b67496e316c7a1e18b2fc3a55b0e959c3a4b39de918708d735e61c61d671953140c158d830b559d794dc43c5b858d1921e4dc2d5696553b05edb1394c68918dca1e46448d916ac64c67cc8b0e1cac6ba202c5b909d1e4d56f44dcc11bd326232cf8b3b0e628629d23487783bd672bec985b8bd61c16e8c8c1b9acf87395f0cb48ce90c1b9ac68b39871ae3942d5bd644b91932326446bc74b0e30e91b2a19f2d43bcc510f24616ac39d20d99117348cb3e37257d67355814cd53)))
(br 180
(br 163
(k 8 15 0xfb1c618a18a6189f9bd5e42f4ddb0e186655990e11bd694bc9f6ad87da62067996788539c28f81de38cfb354618618bf9f6738bc8fb0ed1c616216e519f66a86a85a97216212a5b98a7384d8ef17f39cc30b19f639c758254ed38c30cef31d5b0718fb31c62a621ce31c5385fd5b2be7d8639c670839c295794644657312a1de12a788618c539cafab66b82be5a9862e6254d747d830c31810c518e529da07192a588ad0c3314604d50c51ae0ef2846b9aa529e214260478832ced47c1866055b35c7196a39d210cf1de3ec1bb58ccf38d2f)
(br 169
(k 8 13 0x58b3e6445e461b7a19635c718ca85285e9725f85ab3e17e2dc628d760d5b4fc31ede9170f130c33cc7ac617e5aace19533c768e147c19e38d874bc39c6185ab0e3b41ae38cb51dab3a7617e1c639cb52d616a6182f25f8cb3ac6b825e5f8c35e419560cbf2d4c99ce628c98678a565433cbd0d719e19e38c6597abc832c52b22b5859cbf30cf10f10c718b33c78ace38c3bce71bb0da3c426d8b16b58c5e4b198a5f9da98862cf31a738c7586b8c539c2fc6b859c2e58335cf31832f27389f8d73ac4fc5f95f38c61ce12d42fc7183c4af84d98a62cc197e6a82e4d559c58ce13b537)
(k 8 13 0x61ce118b6c4b51da1c67dace0b71c2c5a6e1aa30c5e86a86a986315831230619f6c199b58c30c60c8b18358d950bf92130645ad6322c38714b50cab12858c48d3b2a73832cd394a2dd5f0bf1ce8b8312b399e45caf9da0b76556b0b522e39c7688b8ed1c639c62b7a0d72e65b8e707696e42ce3655831c70d760c8f8b11832d6b99c29f85a8c30eb1ce6287d9c25ac2d614a7685b8629467d9aa2d6654cf2144fc9085ad9133c778af9863266045199567c67c5acd39de4fd8368c38c314619ce35c9b0919de05bb062f4c539c1232bc59ad616e5a9aa3163ece30599f630c5e96b384b14ed5b)))
(k 8 15 0x6b94a4dcf154c3babb98932a30e2ee6559f2fc33d210e917a17a918709816b41c2d68bd62442c7d8bb99f48ca50bd14a485470c31bf48c87ad61bd3ec9186197a384d6b06d285e85a8a542c6189f8c539c0e72465eb3ee694219630c67838c95244de8489320cb0bd33c55042b2a3525e9225882fc908b133c718619ae528488d497ad69e2ad83eca50e91e212151c33c5f8e70991861d25e8a53c5771cf1e2c1ab6bc84dcf154d631af085b4ec3864c64d97142778604e962d23097b1a14234e5ab02645730e91ce1f616b2d4be9d2b18c1b4aa383225f8cb394604e919eb3862d534fd71)))))
(br 114
(br 160
(k 8 16 0x60c9783a4d7196c9814eb38b330d77059ace2ce658bf48c17e54832cad6643425dce31232fc568ca92ad88b982ad730a52fdb50b12ee56a721771772b52f50ccf58c1bd2b4cf05699ebb8bb9e529412a679c2a48b1ad60bf2ce488b397a3842fc694b13c214a78433cb159c0e317e52ace9c8b392217e37a0db97edea46685672a40979676f47917e528bb9672a4708c6922a4b6a054a924dcbf1d22c5cd0d73526545cc6b94a186708524bf09c8deb38b99626792a14903597eb39862ce524cb0c592f5242a4bd9991992c42c53959ca199e56aae0a96542fc2fc952442ae5ccb19476bca18d485a8ad12a7084ab2a17a255a159c2ce4897e678ca8ca99ec983a45f84bace61817ad89c90bf34af292232259d9533c33cb39c2bb8678bf3ad61)
(br 156
(k 7 14 0x12a6b8998fb32a3b4c50c50ef17e2662fc2fdbf32e618b18c532d230bf33d6703c8995cc63c9b0caae66b8bf0658cf9863325f98130e9185f99eb3b3a51c39c564eb1595dc67ac21ce0b742c4f8589ce1d2326c19ae5ed3702c5234dcbf05fa6e8f82f62ccc30bf32c66c5d8cb1662d65899e91aceab82ee2cce7564564cf2ce3ed43)
(br 164
(br 172
(k 8 14 0xed23430c43937264c10de982bc8634b099612e3049b0b738c6781224b9862ce6797e5a88c8a18ccafe5cc6f0b56343049b2c21f6136b982ccc31f639cc10d393668c719972c26b8d197333d931193462fc464c313634a1ce4d96a5855b070b826a4604c68718bf665e55dc950a52ee30214a32626c952ee30239982f4839d5b69c1e46049132c584e16740ab18633c7696a3c81e5a50b31da3ec5dd877249909b8fb2645fb3217719e4cb022162543c8692f223233c4d9323b4c11191371a539cb5061a324dc5a8bb97e9986957b0e727c5ab0e34a2cc368e73ec42d79244c5)
(k 8 16 0xaf95b2c226e46430c71abe232ad861ac2f282d47d9863b5811730c3584e10ed0ab9227385a96117357ceb02ae584eb30c55c57c5e557794e72441861a930d7b2455b0952be3b4a50ad87595b57cc31cec0b061a3694ab97933c5cc57d7b5dcbf15f0a516abc82fcc096a06297ead9613ecc33a462cb9868cb5156186598d49f63525fabe97861cc12b61da42d812ee33c5dcd090b16112a42c4c9822dc18a5b90b16133217ebb98d30da90c317e5286349130e2325299e1e5346618ed0c31da67b02bd8b799931a19e2be2fc7d9862f25592221e2fca517715f6fd8132c1f66180f28c9869d8c38c366c5e452aee11930cb709798225e679da10f2d430c52a665e50b6f443c658c3057ccf2d49538567))
(br 172
(br 98
(k 8 14 0x27448c9b15f1ceb08e099d0fb5857317915b19e5ccb092219e6086795b605190c0b460cf56cb9a2e2c2c397909b3b415e2f24faee2c4fb09f0609f6264e71951325e4cf46543073a86978bb8b98a19828c9910608bb9228caf259cb095b4cc16ab08ad9970af26d231673ec25465456d330e719e2549109f61c59cbd986e484a9821ce30c30dbd1e426430d9509f61d814653b05896e0b50b568cccab6266264eb1792663ed7739c3263ace72ac5dc664c99ce4f82642665f9225e8ab0b53225e45b9621934ccd18d69bd5e47047d860b3acc9ce918c082bcb095616a5ba6609b2d45885a9ce2ad950d196a4f84fb0e1935cd790eb29d0b0bf3b537)
(k 8 18 0x15b15f167465a32fe1333056104ca2e39c55873a321ce67a8632e16f63ccb99309917a50da55e465c5e58f584bf8e0830c9b5ecd1830499664326d1b02ada8e2b616e39c859821ae5e9230c12fc70a6e0fb5fc305790c308c9862dcfb16633c1d22fe7d986a383ed473466b8c3af2ad835d472f2b083ed232c2b392f061ab63ec56cd72e65e4b3a6615e3042b6739aea188882e65ba1618256ce735c918e14dc9517318f50c9b8326b093e26ebb8b09c226e91b0e0c356cb3870a6eb78d189dab617746473a86392b98708918e168d370469825e56169450c718a394315b4cc9b17e286b9891ace04c92a608384d72945e8bf4dd99068cbba8e30e51c9b17ead8919a359c3ec27460a8eb08304fb0e161d370c109933d436059d))
(k 6 13 0x1ce42cbc8678ad8619633ec879d21bd15f2d4c31ae0d1b0221ede9866084a9ce1f6758619c2c1a8e1bd1d6a39674cc3ecb388785a9ce1572f6778d72ce56cc31f6c18e94ec2c45dccf1d239d43)))))
(br 98
(br 164
(br 210
(k 8 17 0x244c09ce2947597e1836a5730c096a5ec26234e7397e605ad56c6f4988bd98b09b1bb2fd5b60465d7103368b873986dd86051765d5b5bcb99d223245c67856d8757cbc9711170c357d6f3345e4978c19bd0c59ce56d170eb30cbf0a518137a18652a2e7485f92f4cc45c236978cb0cb30cdeaf22365a99aab8668489d209118627c6797e302324e92d56105aa861e239d7b2ae0b339c31c30ccd0e932c7986190b35c42c3057b39d730e72e6dd835cf116f39c9b0c11ce8c85aac21e20ca7386198746439d6133d93179099aae60c7308f93a2be458c12c25a97317332c3ed7b1bd61ceb10b1e25ec68d7310b4ccc38c382653330e2d56f39d310cf0e90cb3ec1bc4d9e21d68c98666c19e78a160eb1de618c09d266c5e45aa16648d3865d9334e2fc4d9612d430e4c8b55ece756d59)
(br 234
(br 192
(k 7 13 0x1d64bc4f8cf1ce0e9294c30a511b30c911591224d8ad10b1e630e678294bf32417e6b8cf7a44bcf485f8ba3d24a987091564e70c30c945ce90c92b26588a1ae3763765f8608ddb7aac9ce1ce61ce90738ba1ce3ad591d2649321d218230cd70d70bf1d23a85f93237a5848b39c35c748174b09822b2de9ce4e87395e1cec3842cc133c274578aca5e3a4c92d41d2608ab8e90cb59c3044cab2dd987055324ed)
(k 8 14 0x59cb09172664dc768c38adb36dd8ab96f15b2cedd8738cd464245617940659d68cb3a33a465c118711b30ecdb7622e1936ad335cd590619bb56caf97715f3460cd4645fab6f2830dbb4c42b65dccd8cb33430c76a62b384c4e71d613e34e2297e37668d730e70adb4e5f9732641c46ec9919276ab217e2ce9886599abcb321ce26261d5b0cc9576ec6ed793342fd2f0b52f2664ab8738a5304e90749e20669da33cf110b3a5970bd8cd1d29797e376cc85485f982ab91959c2de32667d793c4cc8bb97b073b76ad9572fc8cab2585bd))
(k 8 16 0xe719e3acc988cb321cead856c85b3226c8c94a3325ecd197909bb322f6738b7b9e1ce4d9191331331f6705995cc3464cd7317365cbcbc2c987783259919939d6f0e75ed5b56435c25eab9ce2f667860cacb32266bd8ef1daad8cc9573ada90b39823acc982fcfb1cead8658fb1ae3bc62cad99764c6eced0ed33c56ceb1ab2f65bcad8afa3659daf6fc2e61e6c9ab259cd7873ab699b021731595bd332f2216b39814c40e756d5912f14325e3ece71da2fcb8af61ce1ce1ae1a31e4e726c39cbf078b46cb8cbaf2ac92f5bc0c1564ccb465c43048b8cbab619966da32f2b78adb027486a4cbab25e497aae1961e2464cf1190c32fcd759dbd0ed1db302e48d4b0e1da33c32c4bcb560567064b02b08304b504896a999811813b4bcaae22e4cc30e19a5a8ed4bca195759c3a473ac21bb55d796f5b5)))
(br 156
(k 7 13 0x1471974dca189b9732d226eaf9572c65e85dc4cc45d4332ab98de8cf2ee8fab25ac3ac7691f2fe22ea183b5733521d29b873a86ca85f8e95e5570cf1594dc5654358d990ac99e2f474860ca939d6106f599117564cf1993a46bace0cf1165e459d632e60cd97e459634dd5717317eaf8cc9770bf1955cc664b195f2eed1a6e0bf5dd67564664b39630e72e6aca862b216648c6795e1d6de863d231ae33d63585d5)
(br 172
(br 163
(k 7 14 0x9b69cc98d28695873ec56d8158426c605612d2ce8778caac2cb84d8d28e735ab0af2332bf8b18ab96358456d815cc3c45dcfb1ce5a54319313632c33d730ddb0e5e57f4c43c41e2d2b523ec346694ed0c96547dae60973b4758759f64d8c0ac28f822e6795b05899ebc8c33c43c4ad8a18fb2b6d28c10956045fd6939d19)
(br 157
(k 6 11 0x4d8ed09b39c42c35c73b521de33da30e72c435c73936ad8d595b32ea183bace16a6043bd3332a3464cce71f6b08166b399e11b66c619ae1932c2618619695fc3ed9f39d19)
(k 8 18 0x15b204910f25984099e3ac608bd8c7b0217b5dcad95e15b254c11ad17ac392e136cc84c9de1369889999513339cbc8bb8e745c3bc5ec999ce1ce5dced2ac2f673873ae25aae615618e8b8759e6181734bc8bba2e678ad8ad936739e21e665c2d4e75a40e95dc7387398256d1725e7d866c4f8cdb2a2ee8b8c3af2678bf8b999e2e66558f39d190cd1923cc4cc17ebf97329c5a82d50b32442cbb85ab1e6b4cc9e62f4eb0a716a6b4af8538648bf4cc5aa162d24f9ae2be0952dd770b5192799da2c630212a608790f4b4a4881e4488b9b02d695e08a27c919bd0910d3ae657a621cd114c166533057c6957364c262b9b32332aba6645822c5d82f4cca464e84a9829993219f5845f8fb064dc1694b498168cb5027cb1b266b5a55e416a4a9da1235cc5bccc8b9ac612ac082c5995a5a30c193646464d7363d9539d37)))
(k 8 13 0x878b19ce50c31eca933030e9199a77860cc32ee3064cdad3ac30e2f464b620c922ed68bd604e90589951813a55b0e93ece751c32a1d2ad8bf99f2ce4cd576f41ce3a4d696219f654d699ad28cf9ad064cad92a73b061d6519671d2c0a7619e0c399e588ab17a1872c4c93ac6048b9d22f665cad8b896273a86b08c1967066ab619eb3a3258439c5e4758e716a3b5570bcaae3b4cd4dc35c464cf03ad1933cb10ed1991e27987899e668e725ea186b856ce70d75848c92a0c316a2fe304fb39c77823e4db06759621a54c4ad8ad93650cbc8ad0c34645dcd6ac26692f51d69))))
(br 90
(br 218
(br 164
(k 8 14 0xcd0cf384748c39210c3276748c9b06598eb1831a52446bd8109150c604e9304312709a93021e438c8f871b1634e62da961c3ec6a43a4e10cf3358d19361c2ccc38cf6045ccc992f1c65295e0b097364c7196633d1b0d19811213ed7b18161cc157c30ec08a50c3abe669315c46fc37ec495e37e608a19892c2d186792f0cf6f46f46ec88848b12376a1aee3362ad312bc30d1b6343024c48b2363059f04b8c3262de8b30af6ac32c719823424c51b1bd34667af61c212f312c0b421cf286679610cf6244bc79982de838d2f4c58759c19e5f8bb9c658459c1e4bba42695a90c5a2ec083ac65cb3982999431675ec4bc609172ee3763057962dbd052b4219e709bd46d57)
(k 8 14 0x58cc196b2e257c1d6d784ece72be6b86b56947c3ac3ad831d20bd2c4c13ed610579ce3ec91860ca51d68f8b0ad60e361c5856957d7f048d6316330430581585730b8ad29884ed2122e242998b49634dcb99791372c28f8608b193b19546c6092f5a56719526647cbc9732ceb88b38a906b94a48c2e56916133c3b58148447c9b866cc7a46b3baa9caae1c637a61ccd25e0af6f4738668d761c38cc1484382336b3ad246c59d7155c2c45986b8ad09b39c1ce979c6b4839ce30c08cd17290ad21ce5699e4c435a38d695c563057ad20970c72cce11c6bb8799821c2588bb83246095ed79ce1712c4d68e73ac48439da1106169484669672bccf585430e918f55c67d692d61d23842fccf0654d7b7a6796938c6dc38c2fc7194a0cf2a4e16f55759c25e14ab3ac655d731634dc2f4488d684a833d636b5d50b11d259cbd385610dd859c2452f1625e8a938c6242f5b12fd632d65c459d694c541))
(br 210
(br 74
(k 8 14 0xa1ac60bd1d648460a8618746d5b15719356c32a9bae62e60c12bce750dc10bba3e56c50dad0c3a86909330abc2248468cc14dd7956419a2fc71ac646d69143066a86b1a821ae50ca388f8cba6e19351d730e750d590ac8cd51d5b4c4204758e319f1e519ad69222e41e473d9f3846b44cde502cd33794bd28647c2f4d6af2ac8c08684e1754304bd3a40b9304e70bd3a5215843a44c42344099a6b8859c608899ad588b30e758408cd12226457c7933c564ad8b998757cb082cc91161604af061ae65849d2367083c8510e71d64c47193217e26c8d30549)
(k 8 14 0x159392604265392d2179564b09825e828266ac24c481159181182b08591024c5d5056cd71971c639d431434cd590d48e332e3468fab24bc98a8e26e2c6a1a82e083465f9ce0f2669611c20334a52fd5b09d0f27593118274855d0b1c22f257cad99e71a922d22ee1aeb4a862b251d5b3522b251ca1af24e438cad8cf524324324c119e2f273ac2908ab941043c7d8d75654756c2b29baf20bf5a49ca3e0d756439c8f8b10e74bc6693638d430e118f56474ac22b62aeac856c7393609b324708cf1d2acb760b7244ac8b795b33c1867599a5f856d7b2ae346af9c60c33a49994119ab0a922863525e55927205eb2e6a4bcab257c50d692bc22c3a457ab633d490e75845a4ac9491e41c6a4871ac23521daad97926e2b6a4961564c14844d))
(br 226
(br 86
(k 6 12 0x4853b1671c233c3855b0e12b6de83d8cf2661d260b02a4833d57057ad2ada861435a438c708e756c35e244c0a92608ad870a9247ccf51c302a4ae21d21c24bc67ace50ca38a3ad2988de8deace52459d311795a541)
(br 74
(k 7 14 0xab89d93738c2f2a195b51c5f842d3730e30ea18a1973137704bcb2630472cbf9672f25cd231ad0e0b2619ea1b0275490ab60c14dc61ce0a8632a66c38da356cb3ad2ac83229b98b2f2af9672ae30eb4a7228e50d3108daaea0860855c9b35c56ce303acd719ef28c0982102d49220e930439ce307197364cad9ae1791326099eac819e45b562e633c0a2c0ab657857d8d46ce116f0cf1c2b395b4c549)
(k 8 14 0xaba7234656cb88e30adb0e908bf5a456c9892117f5a42f2c69213023045fcd1ad25eab218d564484acb024c54915f14356c37a59cd71c92b259cab9c61bd2f6ac97e2be18622c6797e1c6b3b1a17e10b38caf13a19e38cc10e36a581042c649d639d590d755c71936a484c56f2b62b2718304eb1ce38c8dad22b24e4bf2f452459c5f99e2b2918a4ab637ab485c9590ad9c60ea325a9524c1485e5056d812720eb26c71ad25e851d8727254838d69272908ad943262b8809b30464d1f56c6bd5f60430557070abe262acb1aa48ad96905e9ad24217a60ab29b81ae4f92f564678679cea18b494317b2d2ada8e28e1692f5594c450c5a5372ce9c832dc919e4842be718bf15b2be7587199e4c5e109b18632c718bf0bf33dbd0c30ad9366493108b33d8105f8ad98138c6f1e619238c9b305491571675254179465)))
(k 8 15 0x58cc08a1aae3a5595c49c865c9798b5c5690a18c10d18e350cbcac60e750d475a41975a543565210305591d2b881666495912273a42b0830d631635848d833d632b214339c71ad20e7304b4ac290871923282e0bca268b1842c68cbca461c65e5934dd590b98eb565432620b999ea193150450498ace1475ec50cc9b02ad898855d7924246d9706693656dcd1312fc2b650dcd38d690b48e68f2baa59d8109d9ce90982222668c08a3baa50c9b9c2342a0ac24a850d631572862cead8815a419eb18de9b159d411672d24c57104089514730ca09c212a738e9584ad))))
(br 82
(br 210
(br 206
(k 7 14 0x9d99b05fa2e4c49b9d217b1f62fd4960c216385490a094960c6692f6646087697946d572d60a193726256dbb665691812d226e9c95b085ab67197357c51c9b9312865c44c54908b98752452498936136a186389b4dc2bea495b26e5f8999c62864cc618c9a928cbd20cf192399392640e32e67da8e4e43c43ed7150c988e0a6e768465a31432624dca4982131524f15e559)
(k 8 17 0x3b43a41d6af97e0eb2fcfb0fb38d490bf2b28f899a6e1493ed432d24e4564a195b0fb524565334c4262192a1b76286246a3b2e0eb2fd4910b38d791372f22f2b1943292a082f55919a15b335490cd2c6a0a3213119760c4bc4bd432f465ca1ae248569098ac64dc58d43504a48bc9712921175245e5373044e56303ca9250d410a1af2286a0a36ab80e15e5735247193757db515b15b0cc99a8ca8e1f65e5371213465ec3356312f665431232ae69ca38ad8bf13738c28ead8c99574dd971b75cdc11c150c2761e2a199e5e4704bc99a8cab206656965c35d7351ca1a620ed14338c35ce91c2b181de8caf21976653755d411472ae1575e5370cf50d390758d71193cc748679c660827d7909f45c27c74986504cd09baf2504e152495))
(br 218
(k 8 15 0x15e4c47087198919e50dbd2361c619676b0226212f1e6505cf3126edbd0e133d8707d8d19e2618648cd99e3cc7d8dd93130d870e11c699867977137376de89098276af61c91890c597e1c2b98e32bc64d1b63438c60ced0e118932674b9ac08d38e161d4957cb58306e08a1ae20ad18732543485475a43a4c08605732ee998c090f26e17e909da17ebc89b890a86b48735812d259d7109ca4643c2b54128621ea486b8b499a9b8a094926e71919076919524b38485694dcc16f422e384749a137aa49672761e232543067a921d2a1a828daae17f4ec3b43cd370e11d2918f14e419a4856919e4bd43121121272d197351c4bcab8d1a76b887491909b2e20c74bda34c49b82bce95cc32c638788e92fc33c3c50b17a5dce30cf1a32f4ea8559c6dd848db15cd6750563)
(k 8 17 0x2b24e416946d572a450ca3941074a8e50cb392f6057103258156459d417059d1430ccace60d5b1c24e42727890f0cd0e3304264c74dc5faae12359c748639c25a459cb9943232b1a821c21663bd231ae38c7d8719e20c738d371811c6674c10859c62e66687d9ae3b831caf186302608cf10b38d970f10f13a4334c11c61826b9360ed4dcbf06099e335195649515728613755c665435a4704704748e158c382b192aa08a1859d4155d7106646192a5c56956cad)))
(br 202
(k 8 20 0x31c6b9e24dc1d69b9c22c6a186b8cf51c1634dd570abace9d88f873ab633490a8e2320cd6ed5b2764c442c6fd5b3769b8abacecc8718e70b19ce768e10909da3328c99e2f6384cd50d6908c870a86b18d8ace0e14dc668598638cd48d670718bf2e6cc99eaba8213764c30d5b1d646450cb39195a42dece839d375fc1867d83ece319ae08cf1a36744dcd756c1ae9bae6157695790ef1c6b38b985cce735c67a6213339c132739c61c67d867a32a19822f21c69d931075af259c5f8b3982588989ae28e669e21d6332ad9693b4334768e70fb30ce90b105398e23e618b15cc6789b87733415e589c670ab213e3a45dccd0ef19a3ac7498618f55c27d831d273859c619de2ce798e9504588a394326e31ea0854939302d189b94159ce116713742c7488599a0cf3bc6b8e930c3029d9432b23a4e70e71c63a4b10c70ab4dc738739ae3343469c98670bd2099a6e4eca19ce2ae5f8619d214730ccd48561)
(br 112
(k 6 10 0xab95947d97197063b2eaca6e0eead8cba922b626ebc89b8cd505610a498335a306ccaf23c25244c4ed56433ebc9594e4d8ae610f1d2a095b2fe1ad585792e62ee55cb195f2b62aea0a6e16633c504c7524e3)
(br 102
(k 8 13 0x2320bd3c45f8a3986bc96b0a1ab22ae56d4945c30c3c48b15e998a394326e17e989da1665acb1867ac2332bb9312d2a085651926211951d61098a662d276a6e2325854305cd1930c64d17061ceb1e5335245acbb86791b55c50d69262a093e15b30c2b661a925ac8b9330e0ab256c989da19e30cb5859a66b08232678679c6b08618cf55c2c267ac62c6b49315057b1592e60ef30eaca6e1634dc8ca8228e3aa1e15edad1d2a0ac21da14730cef56d23)
(k 8 13 0xa19f61631f6ac8e616ea48d6ac213204995ea193728e7daf6246584584bd2b615b286524e71d23b581163074a2eb085787d8bf58d392e442c1473057914345c4dc63d432927d9ce1ce2c28b8c33a456c39c5ea8676ab20fb2f23b55905c8b11f6aca8e1cea49414c4c70e71224c42927385e5313cc21ea4986d387d9571492622625e49bae650d592d24f85e559302b083ec4fab22c227d3b0e713e22eb0a861cea38b9a621863ed690b09d6186b4a725c89b95915950c30c73ab61ce4dd610b95a4a097a6b8d89792762f2a48a49616041322b6bc8d751c1c65ccbc932a488b91950d591792e62fd310bcab228635228e754d6af2ac9412c4989e23b42b6b487891950c50d391790c3af21ae5e499276ad88c88c9321a33c473af2a1891ac209138cbc91f2e62fced564584d4943504bd16115b2329d8485790d72f235ab08bca3eaca8e4c41ceb096917916145c8c8ed565432e4cf))))))))))))))
(vacT 126))))))))))
(vacT 129))⟩

theorem cube0 : ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, true), (170, false), (162, false)] (rootF 4) := cubeAll.1
theorem cube1 : ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, true)] (rootF 4) := cubeAll.2.1
theorem cube2 : ClosedP 4 [(129, true), (130, false), (131, false), (154, false), (122, false), (142, false), (134, false), (158, false), (162, false), (126, true)] (rootF 4) := cubeAll.2.2

end OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

open OMA.P_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R2_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro c hl hr h0 hc hne hav
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · exact useF (by decide) cube0 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube1 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
  · exact useF (by decide) cube2 hq hl (hl.trans hr.symm) h0 hne (not_goal hav)
