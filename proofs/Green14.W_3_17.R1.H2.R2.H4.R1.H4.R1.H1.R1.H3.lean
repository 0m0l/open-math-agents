import OMAReductions.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Branching certificate for `Green14.W_3_17.R1.H2.R2.H4.R1.H4.R1.H1.R1.H3`.

The lane-parallel unit propagation checker on `Nat` bitmasks (`step`, `advance`, `splitLanes`,
`reject3`) and its soundness proof are adapted from the merged `Green14.W_3_15` certificates by
Michael Siebert, from 218 cells and 15 blue terms to 279 cells and 17 blue terms.
-/

namespace OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H1_R1_H3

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
theorem closedF6 : ClosedP 6 [(129, true), (131, true), (132, false)] (rootF 6) :=
(pb 1
(pb 2
(up (k 0 0 0x0))
(pb 3
(pb 4
(vacF 132)
(pb 5
(up (k 0 0 0x0))
(up (br 157
(br 174
(br 115
(br 187
(k 9 49 0xf32bcc293926235c3d85307f1762643981f31228cbd9391fa3c45cb867cced9ad3020a6ad9656fcb084310e13c078d784708699a1f16683d059a33361741d83906a08c0084d80d182634c48632722e44181708e3bc518871a230c5e8a707e0cc0589ba0f0a611c1381f1a756d1188910e578c29af2fa2dc2784701e35e999b52c221c2f9a3336b3826cd519cbf31228c448d10662f4278b714221c4187d0f60dc038ef0760e41a8010f2114be85d2ca634d79a310a62cda8fd046d699b30a5a49a8a70860fdbb13e55c2d8de81d49d3b26d4b89651f24c46885306e0cc6ecad95e5f8fd0779224c4408450724d4c69571921f4038fd6642bc550bf1de01c7e81f1f23145a98210c1de6490e2f61b4a30b6cf99330e1dc1362ecb3965192184098b714e2244383308e3bced9c730a6d4b09af2f668ccd8d10ba0e43d8437dcc69712ae1dc2d83500233e4f93301adbf06e19c608b916e13c2382703e03c5395e6bc5d8770b604ccf857ab609b6fc7799f43682cec98906618c0b99338e07c2e83902666cbc8770b60d40087a76cbd9712ae4e499b862cc1d823069c1f8330c21742984d06a09c4f8d6598130120ec2f8b705626cd19992b667c28c2b4af09e045790b371c39e4d86f09e0d419817026044068bb2b6339572fd83)
(br 119
(k 8 47 0x1ec2d2df9c310e85d07a033e6564be85d04e05c6b1e622c2d84303e03c22c258bd97916618c0f85308622cc195e05b315310970a60fc418450860f41b83501e4382b4cccd83d8390460d40f8011fc1d8c359c1424599e79cd59a501ed8327a6ecd18f311610c0f80f0e084303e00cac81701e0147984b2bc378350560565ba660ec6199b59c08b4ccaf1fcd59e734ad39a93be2bcac864ad287d07a0b112114f99db27a3c44581f0a668c2e85b0ae0e41a8230021160ac5e85316e174258470465540f97e0ec6199b2ca03e67ace79cd49ab3be75cd298367ce69c73265c49a8a713e26c3b867)
(k 9 48 0x27c4f55b00627a16a578d482288356d0b9ef2e214c2746284302213c5e8a306a2442584106602cbb3024fb3e18a5b49c8f91b6344378630820ec1c82f02e06c21b9e634be8a704f9b62cc4ab5e33c988f309d3126bc0f87b33263421959112054b493110e4f43543282101617cac83304e00c1b86f0a203c2f6df95512a6247c84701e62cc53625f4b08d11863042188709e0478b91762243486507e075bf10e1bc2985f08e10c05ada03c8d1322ccf986116e22c5ed9f2bc7842bcc53021942b9552fa594b08991422543085b5832dcac9852f217c6d88306dada325109df30a5f4b29612aa28c3085f1fccd84b33e75cda81118116e13c9998507207f234b09811f21741c8951121845b8a324461af65f873d6d30e75cda9b107e67cc297d2ca584508991061841881712a6786785787918220c3b9c50c20ec1c83731a08c058013250fa053122842b8350b60ea1041b83521c2e88f1160af73c6183f0665ecb0933106324608b714225c3d8790ee1d41b8352cc6d9fab3837a2159f2fcf79b51fa3c42d8a70f618c2c86709b0ca17c2d8392b60ecdfa0f402774e89853ea7bc339a53325c47e8f905e30c3786314e28c438810e61341aa7a13d5b4368650a9f741e81d019e33c2614d188933a634be9610de18c179cf1661f43d8770b61642a82135e7bced9b51fa3c45188719229c2384366c09e6db1656498a6e64c36c678bb05e29c3784703a09b122214468531fa1cc2784d02ecf86f0be33c9f3be13a0bc0d946584998f116a2cc3d82ece18a373c3f83f3d677cda9b12aa3545097b2c24cc7c8db13a25c3d8790ea11c2083759c315830c615959ceb9b5362594538a112a1ac08847b0619c3083302b0d61bc1d8371463246d8630c207c0d89b18629c1981726ebda0f3e633614217c2383d0760e41b83304a07c0a8055ed352fd57)))
(br 119
(br 106
(br 72
(k 9 40 0x17b27a3c45ec3185f07e0ecddb0662c6685b0aa15a679d32f20ce8b6cc91b1a21cc1e87130a5ecbc9650624444c855182186569e2834f498b33a23c3686b0c614c579853ba5e4189c92222f44c87506e304264008f25640dc3c9110aa1aca10b426401aaa1421ec368550a60f457bc2864628444790be08c2e81117a0043f84b06e01c6288d0d20fc1d81d3b200c2353d0726344c9593363326787b08d0ba12c2483905a0942283f05208c6781d02201ccd1a22c8608618790aa17dcf5841265787b11a1cc358570aa1041d8350460042fc9d1a22644b85b3cd673f21dc0572dccd2da5ac9a8f31a23144c8930760a44185b0fe1d41e82309a87f00a1a428849056358a118282cb09c734666cb58730760e41a82316e254568890ba0042b8cd13e03b3022544d91119a30444b3e07e0bc2381d26a3346080315a224068950ae08c009a318ac1a033c227c9d2fc2a8304b6ad278c1d80139e66cb283f2f65acb08990ea60c73d0bbae6145a4c083d2f65acb085b0aa01c3f85d07e0e441a22b3aee03c8ab26a0e4618c11362542baee6fd019ff392584039eb13e5f9932b279c4b88f1161dc338630aa0fe9ea6e0c133c1f855b560d63c8ad036b5626c2181115662c4f85b2b25dcb496519e18c059266155f)
(br 102
(k 8 34 0x12cf15a4058452ca2fce09bd1e626c2c85706e0d41882302203c27c3982904203c058c4981114a134a07c648c117a564b0a0d392674cc95511a14c302b48c7816d814dd099fb19223420829032bd82cc3f88b1121ac3183b00eb39cf38e6acaa89b33664c648430820cc0ca6607f6056d17b2665541f81931e6edad3fe2f66f4599bb36a64c4583b04607c4682f0322beac91b1e2105a53ba12a0640b8132aa16e0bda527a3242eac216ecc8f203db7609b6759f35a2dcb4aee864ff96527a4cc6fc2bc5b9fb3dc798798fe10c1ec598730d21242382515c99af66644f58307902787f0c60049d30622cc09652be054258110f6094228b22f4608650da2b4b08391e605c234608bf0322f4418890d616c2b83b0720d411817002b48cf59db1)
(k 9 34 0x13d2bc5b9330da16c1d83906a08c0095f186694688cf35ac693331e60cbd969236174149770760c4688530c6254478830d61842584104e0940f81502603c104af0fe7b8568c906a1e50ca133ee7d4f89ef3be5845e8750a263c798c50fe1842198313d13e00c568132223cc348f118a2f45b89b12e1dc2182b2bc0e97b13d2d610c5b8632662f45088b06a314b39990c2de85512a0ee07c0e81900e00c4f4f160446c418ab13e1fc319350c210c579375649d06fc6b1ee6186306d1543988b035036999550d25e4178191420f22644b8750ee18c2984b07203c558c9114b28cf10607401834b62344628610418b30ee4dc790567f4ec9d139a634bc9651a2064018bd0860c40e845192284af3041e40380303a11e1d40e80333e1a47b9825dc6284116e16413e23d112749996503c817006bb89d0fe6d4b28f313222c3d93d0f71822740189511e1c43384f01e22cb49e21dcac8bda6e5785d0960bb8573dcc113a7fcda8ad3365946187726e1cc7989f0fe1740193d072324ac88b0ad1261d4398530a25941483704e20c5b8b30ba0fc1e83900646c319c313e23d5f26c7d)))
(br 155
(k 7 35 0x18b07201c4d85b0820cc0c809334bd1867fc788b713e10c6fc7e8f115a16c4f8750e217c2183f07a08dd32e279c7145689b166664258750e219c2f83d324f697d13225c0f60cc039862bc4187f0ea1842f85d0960fc0f9ee2ac3b959352614458630358573342fcf19c703e15ce19a12ee324628b71662641e87112223c3a85f076619f13da5f4d487730a2ac3189757cbc935)
(br 103
(k 9 45 0x70c3f8730a613c2584306606c0781fdc301e2ac198930c33dc2ccdebb6d19ff39a6a4d29592364d46285f07e0dc335ab43a66cb889f38e5e44185644986d0c206c2e8590960cc0b80713c3f847312b382dc0bace7b8d168d11a0b0d63240f89f07601f59dbb3fe4d4e69713ae694e39ab3523cc1bb3e29c01d933be028487304c316619a3143f85f00e458e7ab22ac4f83738e694b88930470be7b9df35e6acd483f3265e49a91b14ec587717913207cd481d02e01c458131e23442b8c517e17c2c8230322ac4987707609462cac88515627c358930c21642b82504617c910ba11c1380e9916c5b56cf85306604c079e142a84cfe9f93ee77cc496d0ba11c1385f8ad3be164d08b703e0644a86f0a2044068b2ad203c5e9ee564cd4062cc5c40389f0920b41380f0ae0b602c2b9ee7c4d497926a2642f83b17e24c3b805a7a59cac8c908e338c68c111e1842c85504e04c0880f01a244ac8d11923144c8930ee17c2883d07601d1b222af985)
(k 9 46 0x5640d96959c4e99b32629c1d83304204c5a4cd99330a5f4af83303e29c7b86f0760057736a5c46fc5798d2d65840288b07657c4c81110e10c0980309d6acd483f3265ec5b83315a1541c81f2665c42b87714e0b22643485507e0e45684312a1dc2b82302e7b9b50890322643d88f0ae1dc1b81f3c4c30ba10a1ec2d84b03601c60862c230690960940f81b022024018632fc7b81759caf9930860de959715690219ee1ee2fc3487908e23d33234e381f0fd12214c0f8170262cdab14e17ebb9e9031611bbab39c30bf57cbd30c09a7b8af15a2444783b03603c0282cc09b625e8234c34ccf486310629cb70b711e0a40f8071a20845d3344116e0cc5786109a0ac1382503205c09811c3491ab396d15a764c09c52ca28468a2d3260fe4f9ed3d26a4c297d2b24e45389912e24c3b8750e219c2f83d3cc15a1644c986624c28830e2054c19710ea5843b95f1e62dc4b8850c61843485d0960a511004e3384f08e07c0780d334c187f59d0289f0798830960cccd67cf699330a24c2f91118a2ac5383d0ea0830a659c25843334799ed30a314558750be0f4ac9112bc3b81825f99aaf8993521c44b9920af2f46483906a22c59c238193365dc2d8c98632ee57c7b8d103205c008bf30214211c1981115e0d40183ee358ce5988a81469c2d84700623c2b2f4362578249923c4289c734666caf8f70da3444a8910de1742d8470760e41a8230023d98918a22c192579f33d6664b89933022443785d0760e41a8671365dc9e85b046064008b34167a4d199b2c2344f333415e3041581f00e5e9565f48885763cbc935))))
(br 120
(br 103
(k 9 34 0x1cf00627c1ae2447157c55c40931146224418514d4de95b02608d03204d6d2d65943b85080157cda9811569e83f0b3ada122af8ab1fc5b41c83100628c458890e6144028254d7234b70b69ee4d4598910b5b0e20c910ee1fc2b84b08a0ec1a8231668a4fd9c11ee14c1081f036304d18ab116224398435b53d3d26945b4189a931e5e4ab9350c21441d82904e07c038b305d9ee6babe6a85c4b587301e10c8d1714f5af446804ff9bf30e15c299690d8aceed9c53d212c198070509163fabe7bce69632b666cab9310451870b614c138251ee19c048af15621c4086f07e1fc399670a213c2183b06e3aa2291a3045b96311212d6d3342ce57c3f85b07666ccc9572fa1849891b15614c1682900e28c4fb9e05d2c655cc083104a1688f0fa0840d8af1cf2be46c1b83301e77414c0d8130220053d16e0c45943a7a4da8ab0de28ccd0c799a649353f4312488391aa30c5a85905209c038c90b6004608ab0fa1741081511a5b4af80433f44557c3040780356d0ea0d3e24c46183f095016ab85189111e1fc1f82f01e14cabb3e2dc11d67021b0e01c008af58ccd3524d4c5)
(br 126
(k 0 0 0x0)
(br 121
(k 8 30 0xb1845006578b30322644b8870ea1941d82d0460840582043582d0461548d0870e205c9f3866d4bc971166064b53d2c7a173ea1e45b8498b69eed79330ee19c2b85d8c50ea1cc338630a6144248470860bc1682b03a06c0c81701612656c488790ea19c2f84107a2742444987526cf48450261fc0bc06a6a314af2660b51c4458830f207c3b8730da1ac2e84306a0344e85b0462cc2282f02613a22c3f8730521b4318430820d41780d0029a93318a4f83b02f80d0062bc2983b086b687708a1041e93518a1e42b9ae6a83342f8c502e2dc2389912e24c3d87505621caf324146b385199a86cd497d12618c2884908e10cd1)
(k 9 59 0x4d01eb38170226195a5a409a032ae4dc3d8971121642b85307a0d41881f0bb274fd9c53866d4c983b2c61a41b8c504e1d42dcaf2b628c0f48f3ee5f44c9a933610cc79873064cc5a89510618c3085d0960a41640c83d87b93e46c9c96a79cde99d2b61e4628a30ce06e1fc1d82336230cafa053ba72cd59653525c49982b324114b1a0d4067a4ec9d73a672cda9b12ca4cc8d8a312a1041d82d04a6686189b17628c478870ae0ecb735c55815b7c4c34dc5696b0e661cbc8112c681ced9933064cc6884f08a55c6289510618405926cb563c186cfb5e19c598ab0c609998f1922643184762cc1a1542683cf69e90ce244c08773e67c4ed9d31061ec0f95719d26a2ac3385908e0845983f3ba324488415b4bcb5e22c2f84502cc1f89735c2384508207d8f43a7d4f19d30e69e8bb0a62661241f8350660bc0981101a30cab95b12e20c4884f08a0929e98f67c6293e1ae3fa1b03604316ac38ad15625c4587f0e617c288bd8b335eb39cb35267cbc8d105596a24c3196911611c19834b3e0f213c358630961041981d02201c6b81f032b3a050e61141785b8430062543e8110ee1ac3185109211c228410661a47f1a2334f71770fa314598670c60a427a6e0d72d4f49b533e5e43c97b26e104688ad15622c2881f63caf01ee4f95a0d40c85689d12e144188353865ba111920dc6699d082074608048c91562643e8690820c42c8c113a25c3a9630da0f41a91a344c326a7dcd286305207c08cb486d13e124ab89926a2ac1e8510f61d41d91b15718b0820dc1582902e02cb68e2a7a27a030061422f87b0e60ecb18ab3dc176ce92a3249b0d4a7a1f43d86d092004668c90465987f31e3141844a83706a06c0c8170061a95b450a1b13a1d42e81b3a69e9770b3334648c505d1762643a83d0ee08cd1a173d66bcd38cd1660fc0face35615c1b8330ee00c7b8fe55cd757cd5))))
(br 121
(br 107
(k 9 44 0x7b8030023241b4cd05b2741982159c5a88707e4ccfb9db39a72cd49a53365c4b088335611c4f87b02db1e1dc2283956cc98c696b2c24e43b8750ce18c2380758c6345189709624c3b8750d208cb487109a0f4168211ee2d5870fe15e6ec108870d61742d85709a0f41d83504600459c9d07261cc29391a21f27b8775dc8d38a604ac8db04e04f97e669a932607c4c85b1630fe444388f712e0f43684b04206c4c8a312a6a44387d09a07cb53da0827ca173f61dc6495927236c9b3ae6d4be9650f216507e0bc0388d082c389d0f21dc0b85ab5e86d06a073d67a4f29d33525dcb09592aa084998d51921145f87b0be09c018bc961272354018cf12a5a43b84307b19a33c229332621dc2182102e2543cace87ceb95936a5f4d795e82c03e065ad3265849c8f90ee1c42e85b0aa10c648930463f98a0b314624c3b85d33ceb9b530a604998c913621c3f8790be05626c9983b00ebb9ed27a5a4b704a82f0460840089d63c23c318c506a00c5f8b30ae2dc43ad61fd35)
(k 9 72 0x913545b8a713e2344287516a2cc3798a28c4b88710619c3284d09e0b43d8122bb83933216c7b84116638a2442784107606d873549c9552c65c4458810de13410812a1fc3983f07a0ec1c83702e0540297e488db09a28cc519e4445b9a12fa29c6f415a07c0d8170060ac5196e669a932636c538b90f65f47c9a2c4a0f3da4c42e81692445c97e86cfd8430421727b9f93820bc1225f9a25543b8c92e24444086f14631a15c2483906e27c648a3334c98358670ca0bc118cd3965c4aa8c917629c4086f0ae1345199e1148d02e1aa4e47c8970fa1dc3a87109a0b4118389ee04cac91114e1158706249133c188210325b98102fd5b63c9b26218a044649b61fc05618c178132bd079a133627c1c9c10b48b90d21043084305e06c0888d0121642b85306e0d41881f0066a99a7950ca0530a5c43e96127228c4091116e2142683d0d13dc988a710e1dc19aeeb680352e44887308e0ec1c83706605408963166b3a253d272cda9a53025e4b89590e21a4b493d2622b4538a10f217c228272fc4d84d84706604c0893e2bc3387f0f62f219c2c847082084058030b33ce72ce29c3326284c09652f2014648771b6d786b57711e0ec198230aec5a233d64f42f82842f85b06607cb683900246ace6a85a4b083706605c0a81101a3246284712219c0f8bf0be1741d83906a08c018013546d9630b604c59b1ebd83dc5fa234427c4c68332aa0f40e85d07608cdd9a340273ce68b31165a9ad0b61ac008c508e0d44f43185b0b2154248410024893763cfa9e932674cb28c91b62ec0d9aa33d15a1d42e7ecfc9e3382684ac93916e28c428770ea1cc2b84d0bd9ee4dc208c90762cc3384704902a044029b6c393110e86cf29b52e22043f86f2fa29d35))
(br 123
(br 107
(k 9 39 0x9318627224c468810961242283d00e1ab7247c84704a08c2f8cd0816c42297a614b18d11321540be6a8cf0920fc1e83305204c088070e22f4f69a91a22341c96a11a4e44983d06609c0f8051a21dcc2b1a62416a674c48772ce5f4bc93906e054508950ba00c0f8fe2643183d0aa0bc0ec5f84901263cb1b1a5adaf1691a2334ac84117621c4189f0ce18c2d85700e17cd18f6095794acaaeaf9311461820c20c793657caa9ad34a4ccbb9ab30659c5d89d1e4fe8970365a91119e18c334178190261fc3d85f0b21dc3a9a90ba0ec1c83302a0440680e24f8f25a8fa6a93914613a7c86782d17e1ec3185f0ba1642382502a5e98909d344354b193d0ee0f41c82f1f208c27cb51465c86181b89b12e21c2c9a52c606c5f87d0f617c238450720940a83d1f25e9310fe174174ac839066044b943a6b43c81360542d2f43f85d0ae0fcb522231a1f4198af0d60e41b81501a02c09d1c47926cbb8650c61a40dc4d96318612c7458d3aa5dcc10790ca18c1c8f92b22c9aa31e2fc3f8690c2094bb8bd4367ec9899a1a30de608031a25acb393108a0346685708e0ec0a8a307e1fc3385d0b26791ab685e8b51362543e8750220143ce5a8c5a662ec4c88d0da114ac957284e69b12e25b4988a30c60ec069a316a1942183f07608c0b81f03200c00883136264b09d70a60bcd50de30ce99ad2ca4f4d597912e1d45b43a9a52fa12c3195957c2be27c1896d2d65941d8b50466aa012e24c43a833146bb85b48d16a0bc068d7a665e80c8a30ae0ac319b6608ac87d0f61741297d2f21642a84d09211c2284302e2844b9b135a2bc4a9a93121dc41a720fa274ac90215713a0e4c107b11a50931102174269f26d535)
(br 104
(k 6 36 0xb421821234b48db19e20c1b82b0460640a80915a2dc1288b0ba6a9b50c65842585916a21cde87b0c22bcbe8cd14e28c4284d)
(br 106
(br 102
(k 8 30 0x1861ec63c2d4128891161a41f8350660bc0697e044679af2c21840985f8451b62343d8590a610c7f5b40b25c8bf59ceb9b52ca4dc12a5f8a10bb95633cb18db1fc30c5d8410460740a81315a1ec1b81f03201c228aa2d61cc2d84708608c0f8070063185b49f1862743d86308e0dc0d81902a00c5f936af807e468ae0792ac1ac9f06606cb18198af0725b4ac933236444348a106e2ac2389d2345697e7ecc587b09b81b26c3d86906604c0880330c1144a87f0d21842d83f06a0cc0d813022034db5ec16cb18830c6094d2b4626c448470622f4b940e7c4f49c737603ccc9832ee6acb583b0264ccb39610d22ac6784e95a08307206c0781505e0341b807554b397e2bcb7)
(k 9 48 0x7242088d0164ccce89911659ccd96b0c20fc1a82f03a0349a9cf1126650a9dd3766c4d79ab31e634bb9612aa1dc7c8ad13e144c486d8590ae0fc1a82f05a0740980d0160f22f44f8010f619c0e8690be16c2b83f06a0bc0688a22c0f206cc297e5842d8750b215c9e8bb15e1ec109861843b8550770c2124f915ab689500681a98650b021864cc3083b0420340088f00e1b42a95726e1ac5d9c713220c2087703a064d284b07e27c3f8fa0710f2734e489703666cb18150da444c48bb1f22ac0e8990ee0dc2c84c86b06e0d4058cf01d4d45506b234c3106224479a52c212c0f81fc2b84907a0a40885a5f85d0235ad0b200c8918131e67cb19612360a45a5550b684f086bc98f39266cc29611164d47c8756f4302bcba66a50e87f1e49e89907a05789d13220c028015e49e8890fec094216d2222655f31e4dcc196115625c4483d06e0540c80b0062bc4787f07606c25b164d85b47f0b210c1e82900e30c5d80505b23512a213b2594f19d73a66d4d89372222645083e96d0f21d45f8291762b44483f00e59c26c1d88307a0948d57c0665d96b26646c8887515e2b44483b03204c018ab186bd9725a85e82303e0740d80b00625c5b9c92ee46c4c8830ce18c138172ed019bb2da08a36cb693e584558bd86903a2558f15e4da1f3b6184d79ab2d64ccb387506a0cc1780d02604413c3b80513a19c1c8270020d44f88d2b26ec5588901a08cff9c733a66c4c84f8ab07658c1b8190064d9860fc264298650c61141982703a05c0880b0da884f79d33565843381b31e4cc6195f16a5c8254c304a817026d19726f42583f03201ccf1cd0820541b4248370820cc178112c606c06805594cc9ab12a4443081702602f1b45089712a09c0e81b02e04c5a8050ea579810389370c60740d8115a45a87306a08d3d03208f1b4b395f22233c2482706a2dc5081b03205c0680509b4f4aa87a12a20c3386900a1149d2fcc1))
(k 8 43 0x30cad06a0c41481f00e05696e2d8c10e618c2984d08a0dc148251421b435867096124198310226683481900657ca126255caa8a71161cc2584103e074338630aa13c1d82d036064038030a72b4b68890a60c427cc13766689713a2dc5187f0ea4d85a416817012284568072f6104c78332c64dc8d98314e6943184b08a0c4cd03693715a1043c851076004cd0fe69cbe9792c65844e8c316e29c4a8770d228c3a83d0364d9a9176214b90c5abe59d069dd3a6744e39bb35e5844281f34a674f195533258c6789506a18c1ba726144c85f09b08b30cde9bb34a6144e99f33260cb69612ae5548886304e2e4538a310a17c0d88f19e5e85c81d89d12e1d43380311e1b41f83305e0640681317229c4c88b10a11c1295a764da9a92aa2244085f0ba0dcf9))))
(br 90
(k 0 0 0x0)
(br 136
(k 0 0 0x0)
(br 104
(k 5 24 0x9730d5f2da5a4c39650ee0940c8af1b67ece59c537a30c1085b4c115eaa84335c559b526629c44885)
(br 103
(k 6 36 0x55967236b4a0d3de7b4e49ad35258cd299d332614b09592724d45d97d17a2644585d0ae14c1a83103e0dc5387f0ee1c42f83d)
(k 9 50 0x608bd93ecf91b4368549e86f0ce06c5595f2c229c3f863020c338530921041f83103e0640880f00e3487957c67d650a113604c298c316e20c5684d1461cc3786702e4f8214378670c60142d91e27c0db7e6ec53806a34881284d2b5e584cd01748f3344f963036c79851d134a5b4538630c206cbd0dd98f31646c0983b2da2642183d00a07c0e8072ce315009bd39a754b089f09a1243c8711564ea1d362634448670662b4278d53b26d4d69653521760451b43a8650ba0d4118012fc4f87d0760c1a6a5093d2ce2642181f01a58c27cab89b0fa1ac2487104207c6dabe5849896d1350aa0f41a82904207c098ca0640ca154168591461f43a843052014b90e2d293a2043784d1350321a4c509d03e57c25841072084508c506e0ccb18f26d41a44e9633522853935c126e191a0043e8030c60dc168172444b96308a08c3d8331720f44188f05e5844385b0960a41081f03604cab8c30ca174088bb08613d274c381902e05408abe764da96518a4cc208392f4b881841a829036064009aa1d4ab8412aa4e45596917221c1080d1323ca30c3782100a2aa6d8578fa2ad3509a18d4f4c18710de194b49672c6584aa9391461342291a5c4428bc8450826a40c95a14600c4b8452ae59c9a8c31560840980c691a5fbda4f41d9611b62e4598430526b821032843036044009ae1c43483103a714de8b91161cc28845026035692f2104ab8ab354f18b495a5c56d02453d2c65549c86d0820f41481f2344c86508a064ab87104206c0a8132c20345097a46c31e518db046074b286d87309a0740aad208f36cd52360ae5d9e32d606935cbf33e2cc569633144d44d8c5092bd93314e609f233e5640f8c51561344b85f02e01c5a43c88510619c2680d0c21741b81900613c2582903eaf98f34e59cb195b17a28c3a83b0fe18cc9))))))))))
(br 171
(br 120
(br 103
(br 123
(k 8 66 0x57d792621cc7a8d510616c2b8610a24e42784b05e0b4344c88890e609c10800b35cc30ec2d4531060552d4548c343a85ce384304227c299932d221c3b8370fa3585aa624682902e1aeaf84b027c3b8610de1942f85b0aa13c1f83d06e0b41081d03602c028032d4d71fd6d41605904206c0780b01200d8102a2ec3f8172d60dc3b95f1ea0744986f0ce1842283505e0b4d7182845069f509671cd48130da4e41ac368650b214c2884f0961142183d0760b41081902e3ea0332215c588c3082b687312a654448e5ae25f5059e93b275ce99b534a67cc989910a204188a14d411ab6931442835059f33d278cec9d73a6714dd9b936a6c4cf9953021444a8810e61342583105a0a41181902e04ccd)
(k 9 47 0xaa57c8c8c50d21442684b03e06c398171061945488514621c3f83b03383b664c399d2d621ccb98f10664cad8a30ca1041e82b01e06f234d736228420cda87f0021b4168414646283141a7ac0ba0a4138230420740d81705a04c038050027a8a1146244279190760dc1ab3e57ccd1ce0d75b4d49791da2ec4495f272064be9351fa39c648b51321dc5498200dab698f2e221c3082d73cb32d6324af82b17614c5089511e12c1399a8d8d112617c218648cd41602c9896b3524e47381d12a0a91620fc0e80b19c19ccd062c384341a7accd97d1a21dc037867234328610961041482103a06c0199a16c1e97d05a1661b4338130ca13c30849066334a35b4ec9b1142186b4a362da4c43985300630ccb99307a0c4139651421a4ca97d2f24e4688991261dc2180f02143484f0960a40c817006b6962b885f58d912821c450430c0e8190160b40cc2c83f05a0740196610a1642884f0920fc1e82704a0840e81919a03c058ce7dc68c0e80b3d4208d108605f21c713423540b8325e11fce2ada82cec9d733e39c4a84b05217c4383b23cfb83f3d679cdd9b7342654c797f2d64c4448850fe1cc178130de0143685b0a213c1682904e0840f81d03605c17613c2482f05a014148270420740b8ce2d42d8cd85309a0fc1782758c4896670cad8e719203cfd14216216c2184107a0e40781f98680c649c337e684b58e71aa3442f8a30fe00ce98273143341c82d04e10233a32146654bc8072d61f4258430520640b8130a5464df9b134239c0e8bb132124128ed2e20c46a8cd07e02c4a88910a054cf8a10a165c28c2182103a628fd30567))
(k 9 51 0x5a8911421a42683b0360640981109f3dc5b5353d66cc4b96731e61cc18c51622544187f0ea18c3085d0960bc1b461819006091032164228c310e14c2383d07600c1b81b02a0feaf85d0beb69912620bcf736e06f30d7f0ea2fec195b12a12ab3859c1d83702eb69e936e60c1e95b1422742081b334d7026c4686108a1c43184104e09b57cd79952d60245a89d0f61842282f0220349f0d20fcf706a0cc0c80306d26a74cca8b508a1041f97912610c5889543680cd985f23cc195b266464b38c516625c3f8618f718218c0b84f35cd53b24c4548832ec5182c86f10e18c1681d03613a18cbd8512721745a87303e2cccf8a913225c4a87505eaf9a25047e8850178bb18259c1e827032bf8d106f28c59c3f42e834ff9fd3ee76cec9d53967ece193310618acf84f3ae17c28c308530720dc198110ce17c2d84907e0d4058fe5044386311e738218830a256c3083f0720ac13817016334ec87d2d23050d9ff3fa79cf19cb0b88130160fb7666cd72f646ccf8bb1864fa0f2c61341b81b0320542f9d73661c4b39411fa1d41e80306680335caf9411124dc7e8bb15a214398271fc6899213723cad9793ce784dd9b73666a4c38750e260cbd8b30765fc569772824c4548990f610c4a8850c21742583105a0740d817073afe379cb38663c6482f0fe18ced))
(br 118
(br 109
(k 8 37 0x4b84e47914a1d43985114618c1289b11214c268051421f23444285309203c889823f45e8cd15b22229c1d9861521843383b17228c288215048f18f1bcf39bb36e05c21837e618de2e43982b02660cadafe09d3e47f04e97a2b43f48f18a634aa9371aa304fd9c31a22ec278870b60dc179ce618b912a11ccf8ad14a1840a8492be264268390660bc0098306e0492a45684b0820dc009f2844da8c50222b64596315f5a4d481705a4108173e5392eccb9310f93043045c82901e6a8852825f8cf)
(br 193
(k 7 45 0xde3149c82d0d24d8750e217c0b8d117a12c278730920d41982f05606c0981101a0c56fcbb9d33a2714d484d2724cc288710223d44c8750be05c098de76cad99f2f25ac7c8bb1265f4568e710e4d4a097e6dcc99872361dc2d843)
(br 179
(k 9 36 0x23c8d1ce2f4528750b2104be8ad1321ec3881b6cc6185f0a610c2ec5687b092084618810ba1653919203b172264388c915a2740c8970f61d43184706e01d9705cb2e5f97f1761e4358431f254a2b4126048d8d50ee1942782e8810b20fc1a82103602c8d131186668cda7235510a0d3d2714de9b93025f4bc91117a1dc2582d03205c0999e02e81b02a0340599e17c8d39c1f7234cd043982b497d2f23243a85f0033329c8ad9331765c47c80119225c3a85f0960cc0a867126238cd9792c6324448670ae08c1081502602c5d89318c4c42584503a0543c8e27a4c08bd03210239e6187512e1741a81f2a4b582d1aa2e4bf0cf02e1161542383f1ce1645c82115a25c498770ea1c43485f09a10c1983105a05c04a623f91b5b409884903a01d6d2fdbf0de5e4648910fa1ec2c85502e00c1fc0d81701e02ce704e83cdb9872361dc2d8435ec04c80b00eb891a664349d52d6166a08650b31bd109e938a6f4dc9812da3145e8910960b40e81902e04c21ce733cfd)
(k 9 44 0x5a5849d3b272c5c8112b61340a9413443e43698f4127e4e89cb3526043a869172b185b4d105a0a40c8a31324d43a8690ca1341b817022dd8548ce6845697e6ccc99870ee1143022844984f05a05c3f87503a1741782915a5f8650c6144ad8b95a42589a84b3044d879052b3e6aa1b3ce4c47e87d0f616423607407805176112598bb0fe22c0282b5b50f9ed1921b4cba1b0ca3d4fbb362e40a4fd3625848d4427a4e29bd372604af91109a12c1681902e04c5e86ed6d2b63d45080115228cd899726668c369693ee4dc0886653136265cca8c915268cad8d100272cfbb36584af8b910e1465fc649bb40e7d4d199b2d613c2381e4572be6bcd196b342654b080d302324108132ed0d9ff3f2764ad9331822e5770e5b7e5c4b095f17222c43b9287c26818a608790424687f13a1341982d03205c4588709e04ccbb3e8842cc4585d88509606c3c86508229c4482d05207c078a302e1fc398630a211c1980b5a46938a5f872d6d2f60f4138110026a87b06095b65c7a8d508e2ec5989d0d21942884f02e1ec3326ec6a9c51665f96b0d21040091b1822444587d0b61642a82702214e28c0b99e824b086799319205cbb96b2c256c6288b03e044478535c45d87b08eb68b08c917a2ec3d86900e23cfd43e4cc5a4df9bd362604bb8892664447a8d5192274d18690ca0c59f1912aaaf83f45396b2222f4038890d219426817026584cf33e5dc9b9331ea354688c91762743d8190f211db71bf32e68cd099d32a64c8d8fd08e13c5d8910b21540195f36e1ec2d8275ecc33341330460840e81701626c4c8690c615c258c512e1ec3c84501a9c8fd6442c84917273843))))
(br 115
(br 126
(k 8 58 0x2b8a70e61bc2884d04e08c0989b1221341b82902603c5e82726e1445c86909611c1e82f056064088bb05a67c1c8173062843a83106f59ccb97715927cd28ad162bfa174027f4fd9f73b6764ea9330f602c479cb3866bc254cf314c688305688616c2782f0362ece188b0ce14c1f83506207c0580314e11601d5906e09c6297714260c3a98209f5fcad9712ca5844c81b0e630ced9d931a0cc0b8bb0a613c3388715b03601c0f98270c1b82f36c1363f8d787b09e1341c8b527cc9)
(br 160
(k 0 0 0x0)
(br 156
(k 9 50 0x5640a8110022d4569673b6764ea9b7396714e19b936618cd29a130210c0187f0ce64c509791f22ec4f87d0f61e43484b06609c0c81702617c05733220c3f8790ea1a46084b02a5f89f0c382980b00a6082159cac96109219c4f87f0e617c2099e56c8d38a36ce59b92f20cc0b9bd0ad13e1ec2f85b04e4dada7cce99b533e0575fc0e660cb083905e2e4568852b6bf8f22f50b9fb3ee754e293302e27cfe9db3b2734e59c32aa1d4059a509d14e7cced9d93ae754e89c5352594b088b02e004ad84702260cda96907202ccf81507f2ec3a85306e6d97719e2661343e5990720bc1fcd73ae2b42749142283cda9a92ca05c0098683d049fd3f66bcfb9eb3ce76ceb9cd38a70cd48d116660c998ad10a0bc0589111e65513a1141a754e896514e6d400b7a764b48cf0a60dc0a8111827cc3a97e2c43444887d0ea3e4b53140222442984d06e0bc1681702a30450ab22e45a8751628546b9af066694c6851146224438830aa13c17aac8451765546b8b30fe19c509b533cd8808217a618830d21943081d34a4e97e054089873de754db8ad08a67c274b14220cc678469463e4ec98d112154298516442da4e8891f2584508550a61441c81702a0446088b10e13c2383709f06e0ac0997619f5fd5b36d35)
(k 9 62 0xbd1fc5988509203d6d0f2054c3ace3e4648c314e2844f89502e00d6d15a29c3a86d0a20d41181501e61d049fd36e79ceb81b34a5dcb09372663e4648b913e25c2d83d01625401955314b53e66c43093539a72cd499305c8d117a13c138a30c22746488d11221c4285106a5ab3e7e4e099d32a5648c8db13220c348670c61142082f0260c68d610c9f0b90ae14c5a89d10a1441b81f67c488bf0c666c998b32b22ce2fcec86939a6dcd98150da6c4d299306e5f45d9370163544a9772c22844f8670c246899075186bd9df2b61222e43c8671aa324448c312e21c2d85309e06d6935260cbc8a71350ce18c308570960bc35c2583d07205c0a8110064898140277cec95b2b2214298371b35a406a7540e81333cd29550ce60c7c8750c65fcbb93526625c0f8d114e5ec9b8c91662744297a1e41ac4b97f2f656caa9371922244a87105a054059cb03e22cd54641e42280f14e07c5c8950d20b40a81101667cb095519e2142d89715a06cc5304c8847))))
(br 109
(br 126
(k 9 43 0x2983b03e04c079820ee25c2183906a0bc15825026044078194cd0f25a4ad594c787f0ba14433c248450760e41b81f03a04403805083334f69e93c26a4ce8952c256c2082b34ae885093113618c2985106a0a40f8051027a93904789b14e1d4318390365fcb8963186214b4849056b2810942744049c334a63c988052f65e85384313e1c4298350620b41580e25093e06c0c80530cc78513a233cc5142cb87f0ee1140e80714e1acd79df3aa70cd48892c20fc27c7944604d078cf10675cd99672c656c9b8bd0820f41d8370360640a8030890ae11c2283906e1e44d8032fe4e41a8bb12e5ed6578c19c4f81b1520990620a40f91e29c4d9a90ee18c4f90615a6949c89d1321fcad8770ba16c2c8570a60dc1881118a378e59860ac048050ad28406b26cc136668c2598f272224428750e218c1781b0a526246c268a113218c0d89711221432839152254388252b46289d0ba1fc796fc29c1380b0120145d84706e0d41882b052094098c51862a45089d13621c2882d04dc0f81701a334a76742584e8390221fcc51af1068d8c11424f9920989592723243685309e12c0b83b06a07c8314e2a44c84306e0ac018c533c1141584199e25cf99df3865f4dd9371321b42189b91b19e1fc159bd35e5f49c89510a1d42693ecf89d0c611e27c0d88b1121bc028010ea15c268510a51744c97d2c22742383b63c33c3a84757cbd82b4bb3e6604b383b2b633c4d93914e3b94e3044c86309a12c0b9930520546282508e04c2182b07502a4d88b2c62843b8bb41e604b395b0320ec6189d12a4e42081b17a13611c648c325c61c3182b03e06404abe00ceb84e96314e5c47f02d33d7f2c410eb189d11663ce89c53866ecdb9af09a654c691b0b629cb087d0860740b89f0f21cc3085107e0e41081b09f3241065d99e6e541)
(k 9 46 0x4f2b60e45f8730361bc2083f1a233c2684304627c1bcbe98d1628a4e59b735e67ccc98332e2944c8571a25c49b9310c6134a90fa1442c21b49b0b107a06c34952322af8b92d27dc6899a12e344be93726246c428631622b43e8770026349d03087910a18c1d82730420cc09690a122c428d193a82caa86b16d2f62743884707a00c664d517a58c4c96110206d8f08767c3a93659c07e664ca8a713a254428690ae11c1d839334cf95523628c4c8770ea1c43586309a10c188fe78ce3860c1a98d0626445899a2944a84318633c5189910a1c41762749f1325f4b189510a18c1d8370320540185281d0e601c2183103203c0196275cb381b19e608d117a0f4a91a306305e2c43f85d08e0dc1682b02a30d6d32229c408491a27fc5e4bd3c671cc1a727b8704aa9392c22a4448850960dc168030d62b45099d1322a44486708a10c2093e5544287d0c60f41d83703e06c0c81501200daf33e6085299e2f4f69a932229c4587f0ba164268470560bd30c4f8850ee144268450820fc319ea6d464a6a31414a274b88851a22ed8d15a1841c8290f25a47a84705607c628a71122043f85d0b21ae9c9c92b62e4328aa83c8810d206c278830e62a4c89d139a3dc3298d2c20744387f0c21442186b8c52742681507f13e1145d04e02a688ad4e4d091b1722247a85684f03a3547aad25c431e5c43f84102a03c2e84d2a42383705e0ac008d514e2242782d05205c305356056d2627c941))
(br 66
(k 0 0 0x0)
(br 83
(k 0 0 0x0)
(br 126
(k 0 0 0x0)
(br 104
(k 8 54 0x8359c2d00246b1a23cb095917a1a4108990ea1842481d02a608b908a0ac1181902e04c3262542784106a0ac0580900ac8805a01c8d2ee4cc3b82702600cc788f2c621c0294a0c4bb85309a11c178250423e4998bb0c60bf274bd38a09c08a7285d6d3a6254b084916a824ec9b136a2644087b03205c17602d3903eaf9ee1d416a354af9d337a6c4ce99506a644b896b2ca564a08f908e0bc9c81736a2544084f3dc998415a4c195b08612e28cb09331aa2042c8550862c43a8690a209c0a98a1722944087b0ea1a42f85d0b211c1c82b0420551935cdb8c902fe28c438772ee1742d8cf0cf155109e938a054de8b509210c09a721392345286909210c2283d07204d8d1aa0943a9ae80cd084103205d6d00f6135a34e46486316205c0a8b50ea1a42f9aeaf9d736e67cc197b2e25aca093717222c448730ae7a80024697a668ad)
(br 107
(br 96
(k 8 42 0x2707e21c3b81d13e1841180b13a1c4328550a20941081702230c528154650696316677cec9871720b4e59c735264cbb8792da57c9a81b033c0c81702a0143eb76aaa2342e7dcef82d30e564108bd01b9aa65cc997d2f25c4b18870ea0bc518c317a1f43b8530860f40fa1141782d3547cb1e2e20f4178c31760fc138190ee1d421813444b095916a0da332814fb9f53e276ce19a92fa2f4ac8a30c20840891a67ada60c5c82c40189b18664cd198302a5c4078bb142c6a19412694138250f22f426ccd3be4cc5c8770ea27c219521cb302b6959142254368c0ac25545c82f57c57c618b101a31e8d931082334f19832e25944a96b2660bc518a102ab49ee04eada7c82660bc068031761dc1b82503e044f908608cf70a504a08c1081d0320341f81701e678b11acb495b172254618b38b108a0543c8a10c610c168215644b97f18a6dc5998316a9c8c9)
(k 9 50 0xc7abe6f44b8712b24cc8d8a514624c2784505e2745f4ce8130da28c418870c61840b85b07a09c4d99532627cac80b1aa11c1c82f2ee3342f96105a46c4e8a50a24d8c304e1f4ca9930b606c3f84f12258cac8b902620c318550224449985108e0bc23664cb59692ce5641f81301a1fc17823036045993345d8152625c4b08a30ee17c30c5184305e5c4cf3b657cf7126b69b706684305ab695f0a9066ada6a83d014c0f81b03205c0980f00a00ccd5b45485109e034cf18628cf736e5f459893634d498328226437a5e8b285d0920b40d8152ee07c0c8170220247b87b98612c5dc1c88f0ba1641b81902e044810462d50e83f31a1545187d01ab69a112a1dc288bb8c34467bcd988319e18c58a2143a82d0098d2fa594b19550ee17c2a85107e08c0d80b57c02cb93e26e4da9950f21053904e84a2ec239d338a6a49989f0b27244a9a534665c0f961132064259ee5fc598432b22c4bd0e489512223c0b97a619b730610612c973e26e4da99531a56c5c8b51461dc2a85108a1041f8234d48c8c503769ca1b34266c0595b1721fc2898ab6a153d2764e59b12c25048c8f7166244438830ea19c3286109e104198f501285d87f0fa1842e82703a0940c80b5b42d952684ad98316612c12eb693a61ce58b92f4b598d2e24c46a9f209b0f6067a6a2843c87506a5a8953540cf70c479332d4fc977382674c898313a2e4508750d219c3184b08e114208132f4ca9591f20bc5b4b896b2ca564998a112a13c179315a4518933dc3351b41656c2be13c2282f00a7c98d16a28c3c8770aa1442083f0469c9b72fe2cd81))
(k 9 52 0x18c419361141f83b0660bc0880d00a12a28411ad28649981304183b03600c9b4d430819304ed9830ea09b0026640980516a0d69a8b10c260a194267b4b39612b230c4587f0be05c2e82b08d8175b4bd2fcda8ad060936164508730d21541f8351720cc0989502203430c3b81f1061ec3c8730d217c2e8550820fc1982300a03400abe0bc16ab695917a2c44c82f0262842c8450820d4eb9a52ee2543d85f2c29a85b4bd5a5811ea7b9b73225fcad8c916611c2c2074b48cf23412a15c2d84d07a0b40e81930c3286326c5c9d314204caf8b10f667c3183305e014008bd01201c479591722c45689d09a05c0787b0960fcc082327ccf96131e60cb396326620c3986908e0f41d8370360640a80308b022ada23c4183d05a4dcbd9365845697e2da678131610f61642884705e03c4d83f1fcf736e668388370620840d81902e00c0b3845036064018010c6b6a194267a4e28992ca2840a823304109ee5844497e4cc3e85901ed5f3dcc336e644bf95b16611cf928246462897))))))))))
(br 141
(br 160
(k 6 32 0x4d9aec78b514e1dc398b304f4a93b41669e9e2498bb0ee19c0b9ee82c2599e0d6579a71f22fd6338a70cd598b346684c29191862ac4f87f1de1e23b4568ab14226c4389f1aabb82cc3386358d6537e67451955)
(br 86
(k 0 0 0x0)
(br 120
(k 0 0 0x0)
(br 199
(k 0 0 0x0)
(br 172
(k 9 56 0x17b2c62ec318af0e619c1982903e23d813ba764e388b33a1547a97f2fa554b68952622cc4988710a204378b6851082b49a930a584648a71464646287f0be29c3b8730fa14c2786305a0ac8c85109a1041981b0261fc0789d1321d42f84707a09c0183780f2f46499f1820a4274b18bd10a1e43184107a0ec168230360640a8033157f40278cd288f3f67dc1b8b702359d119fd3b6764e188710611e30c608b710e13c3b8830c20ec0183d57cfd03f9ea664c89812aa1bc3184f0922c44c89515f18a3040e8a716e184168270360245f8951065ea7219a304448770be2ec3f84d08e0e41a83304a17e12c0c87f3dccf05b8cd36cd10b735c0538430720cc0bb323c84f1ee3143689113a23c3786904a114cd06f0da14c2183f03a04c3c8bd8970f61dc3a86508e10c1d81f01a1e57f41e76cca98310659d8130a5f44987f0c617c6881c45986932a554dc8fd304d297d342644c29712ca4c41981b1ea29c4788b0a2104378cf12621c4087f0f619c2f85d0b211c148195a4d4857c2283902e00c5586f12e07cbd8a70d218c198072f47a9611422cc4f89b11621c3f8790ee1cc3385f0ae154288490820fc10a7277979)
(k 9 63 0x1820b42d89f0f610cbc8790ba0742c8411ad0fe1742082d00e5e43d85f5ecda9994327d4e29aa88cf49d536e644b893110219c2388f17e84cff9df33664c3187d0f216c2384306606c06ac67d4f89d538a6dcb89310263445e88f0de2a4428810c2154cd38e5845188b10e7b9f734233cbe8d7192314598a71321860811767ecec8d51921341d9ab03e16cc33350b9f73ea684bc9711261d42f85d0c35a4f38990fe18419ab186907617c2d89308a0b40f99e768dc8970aa0d44288b1060cc3185b05206cb39d536a6cc4984703266cb09913125c4988b314227c478810de19c2e85909a0b43b45784b1422944f89b11e0f4cd0b31926cc4b8850aa074038052f211468a0936e264b093105e10c5b8a70ee60cb488f0de19a769db39a24c45b1a744d097d10e1fc3a85f19e7782be33c5e81d15e07c029a22ec068171661642182b016618ab13204c4187f05a0843c86b0d219c3185d09a12c1882307698605c4f85d0ce2f4438830ca18c2884f0960b40195f19e1343f9b62dc508850c23dc644cc9650ba5843a83537a6e4da9b32d2694d0995132634c497d2f227c4587f0e61a43285f0ae1542884107e0941081b1da2cc508870f21dc3383303e01cef0fa2ce27c439611062043d8770aa11c1b82503205cd716a26d39554d49a734661cc29811fa3d45c8b1))))))
(br 153
(br 172
(k 9 61 0x11e12c0b86f0ce18c3085b19215c2881f026b483dc3283f026b48c50a22940c89d132df9d12d6654b8848b3215eef87707961cc139a5e48889310e67d069f115673cda9a934a66cc89853965844d8f51e62043f87b0be4d42e85909e11c14815e5e89d1161cc3085d0ae0e42a85102e04c14cc38a10e25544487f0de1442784907606c0b80b08a30ce19b53062ec28c3085116620c2995e7383085f0aa14c2884b08e1041f8390560840f817026044039ee1dc39c4b88910e20c348650c215c2884f0760e4188233cc7aace29433818778461817022dfada6b9cd396694d099b32a4d44f8b69a5142264458870f61d43985b08609411ab66045589b4e4e38254028f71160ac7a8bd14a2741882503e00cef13e21c1989b33e444e89a52e235d009cf38e66cb08d1146214cd0a30ca1842d84f0860ec0188303d192134e98b745687d05a0940e80ce19a30fe644c584f062224468a330a084458650ba16c1a82b00a244f69b72c20ec4386107208c669e70eeb38a50e70ee619813a271c7a8ab13624c3a9cb0ce15cfd0d502c45c84702eb386281b1866dcda84d39ced96114a12c1d9a235ce59a9342654c086713e9c9cd38e6949a9712d64c4888c9156334116739812da5acad9351ea12c558930ea19c2b9fa66cbc89b65cc98a7)
(br 176
(k 7 51 0xb389d1521f43b86f192609193d20f4ea9b31065ec3d9b5326644bc8a71e617c2784705ac6a194026e4d29891b102d03165c799bd1762d428889052344c187d1ae8ace98a310a07a20ced3f65a455b1a3dd13a1918a204cd0f2aa99b041841032aa8c52f62ac5389f1369c9cd26a5dc888b105b604e59a934e68cc29712da3f47a8b9)
(br 170
(k 9 46 0x5ad992fc4a84302a30c5b8031660443683f39e6a9b336222c149ad33662c988a914e28c4386f10a2d675c5999ac69912b63145e8810f21dc3a85f0de99a057b7e13ccd40a7bcee9c30b62ac4984703222c4385f08662438b1e1d47b9791f22d433809b2fcf75ec6297f0b60351663446281d12664c2f84504ec79de7d4f18833a6724ad8c31762dc4587f0366aad25f41dac68f31321ec3b85b0b2154258450860447b9834e42341682b0460840c81702602c798bd35cfd8e7061867cc113a1fc318610ba14c1882903e1b476a0d36a624258af01710608c3085d0a212cd110a1767985797b2622ac4287f0ba14c2884d076054f744e668f90ce19230c5d82d0b62cc4c8870fe0cc5b81735c2544586f39c0facc84a99a6a85f6342142188731e3dc558670ae354da87b0be1640d99108e624b88f31021fc3c86f0ba13c0c86a8570aa13cd705a1de35c4498d1462046f4f32e22ac76885334182c68cd0ee1546288105a1e43a84f09600c915a417e2144181912e6085f0ba06c2d85905a1e43a84f19a63cbf95b2323245d8a9197002798b31323e4db8ab2d40ac0c87f0fa1742b84d0961142183b0720d41182740c81760c619ae62c458770b667c1accf87d0d219c2e85b0ae11c129e66dcd097f31e18f1e6264bf89506a689de2ac344c18bf0fe0843e86f0f21a4338f309a0eced4e567)
(k 8 47 0x31e77ceb9d318210ce79c714270cdb9b135269c4599930a5f4bc97112e1c48c8c91761ccbb8fd1e230c5b8930fe1d43385f0b608cbf83f2723e47387707a8e71da324178c117a1f427ad239e7e4429f712e76cf598b30a5e4c38c11862ec3f87d0f61dc398590aa0442581701f95e1da5f81a205405b325f9eadf8fd03195e5dc6187b0ee1742b83b0720d41581700673ada6dc788b70b610c11818c7a82b222604bc9711f23b4648c10f211c228cd17a2244287d5a57f59c4c82e81f002cf8458d50e619c318610b60bd35))))
(br 156
(br 160
(k 9 44 0x1a32d2614598a112a1875b41780b39e6c4cd9612aa3c44c84312a1f43d8750b60445882d26b8f114e1142089d5b43a8ed132b19d93ae70cdb9b534266450b1e59456c099652dc36c8f56cf99e73c66ecdb82103a05c4f8510362bc048911ce714e19b534e66cca98911a2cc788b51261ec3c8750e61f4fd0c78c399e6acc98a10f618cdd8fd58d973ca634778c31561fc3e41c9991a22d4c28c315a0f7244ef31a67c7eaee2aa3cc2a8b50d261cbc8451722c45687b0f21d43ba69c3f9a32ee5546187517e21ccb87b56d6d4162cc0c8170b48670c611418ada2541797758c5582d5630f6114189c337a6e4d998b2fa5e4bb8f70c205c098ad0ea1740c8db0db03e174a935e6442a55536260c558a1624ec9a12ca39c58cbe9912f21f4378172da2c6744e28a136a36c098ad10a594cf4167fc5987b0c66bc558792aa5b8468478cf36c11c148033c4d39a12ee2ac3d8790ea7e8b68750e618c2e8570a21242083f0720940f9de2c62744c95558567)
(br 170
(br 109
(k 7 25 0x14a768ce02c2884708606c0b8030cc93a4d8f936a6bc5d95f0e735c5589509e33e04cad8511822ec558990c61141182102e034369da0d10b20cc168bb2b629c5088b112194f910a52afe33c3043f8790ee1741f82d0463443784904a7b8f30428590a61341681b0320246d0a909a1241693a0443ccc53b26b45e83680f3b5670ca96d3426244c84d07208ac69611e6284448850a2124168111ee164f93ae2f58f)
(br 107
(k 8 39 0x59cad95915e14423c1f99e60c4e94a814fb9d104a734d69a53425a4b1961166264218270420440785dd932c6804f29a12fe56c5786509610c1096503e06c478c7ad26dcd997d12a4d4598991065e9b53122cec69bd11e1ece89c738a654ac8bb1021dc3082503e05c078312c6adacc9ee7dcd99b72b62cc4c8152c66b457843042044b49a233213e254608a109623c2b84107207cc9ad272cd79612be26422823042628b707f35620cc996513e72c2282948d3dcac9ad26a19c3e9e61930820849d39c04d83d0660ac0e80900236ada294288b715227c1c83502e0446097e7acec9cb3866ccdb98b26a1ec3b8a332657c5d88312a1e4b5)
(k 9 70 0x30caf8610ba134188091227fcad80fc2c95252a0139213c2582f05a05c368293426740c9da734de993312594508511822dc3b9590c316d0ba1441f83303605cef4327b4d99e136a624be86316e1cc0f89501a294108070950ae1cc3185109606c2083f0720cc1281702a044058011da294bf3260f60541b4a90c61742482d03205ca33062be2fc378a71161dc1b8333ca18cca85d0aa5a41f825564d113e1de57c5b82d142274429a51025e43a86326a08c1080d0c30660940880719e2843787f0c60fc058731da5f99313e0cf046044029a24d45985514227c3f87d0f65843a8690c613424839564c185d3140de0840f81b2d21c4259792ee5e8ab0d227c4187f0ee15c2a85109a104129ee14a2bc1488904a2043d8750be1742c85509211c2182d1227c8b50214bf10214cd111608c0a9630b61642a8292345aa1d3d2794e29b936264c4c87709a04c348451762bc3394a75cde87501bace5b9692b21f40c81705194a6281140a764e89cd35a694d097b2f25849a8ef14227c3f87b0ae1242384304e0941080f3cc4d85a85d0a600c1c8b30578913144581d41fc4583304e044078012bcc52fc2fc4f0bab388739a71cd89ab14e28c448650c20610ba0e4088032fc60c5b8b50ea124119770b70660444599f2fc5b4578891021dc2483506607c0b90eb39cd36a3ccd13ce72cc997913e19c67cbd8610ba0444d81d4608a70c60540981115b0662443786b0260440195e629f335e3e4178b33626344485109b14e02cc30ce09c2b9e50ca1840c6579a25f8688b51422640c87f0f625c3e8670c65645b89a8632f43499313e26c3b87509251afe73879)))
(br 198
(k 0 0 0x0)
(br 215
(k 0 0 0x0)
(br 172
(k 9 53 0x10613c538770e61bc338610aa1041f8193044985f1021442482103e1fc7e81b04e986bf98a22c2f9e33b6764ea9cd38a70cd684f34a614c096126a12c1b8870c219c3183105a57cb188319e27ce88891ee7bc5083dcbd0f2104108672c42885886307e0ec1081d032044279822e45f818c6d03c986154418210fe1dc3786b08218c3084b05a0649d3b26e44284d1fa7a9b536c5787b0ba0af2da05c168832c229c3783f1b4bd9fd32a1dc678630c21741c82542083b05620c1c83702e0440ab3e5a45392236cda98730658cad8bb14a2145182f45f8a71061dc258450de18c2e85507e0e41982d02e05408809002778b73d45c9a22cc2ce6cccc9e13ba764e39c13726dc169b53526543f9bd30a204c197d2ca1e47a81f1b613c3d81b15e23c4388309610c159ee0439ee5ead258c1f8c50422dcd70c516e2244284702a044b69d93ae6b4d49a53426549a87d13e1a47a99330226c7b8a70fe19cf30704af6fc38e17c1e83b0160143e9a534215c138093366040d8031e613c188a10d20d41981356c6785113a5f439b3e29c1df2bc1a82f046014608650c6094bd37e56cb28910ba65cc186132617c2d87d32a584c089f1361e43b8730ce09c2b8550a21041f82115b0ce17c2e8ef274da8b295b2c233c5d8b916227c3e86305a2cacf836af65a4e898a3466bafe754438458cf0e610422c2e44884b07e2cc428770c64e9a21e4154fd36a3cc70cbd9d936a33c5d8b102e1c4b28690a60e4ea83c966854e996107f1b60e44b88b0ba12c5d8b916e1a409afa0fe15e1a40c80d275fd3141060b41091a2cdd159ce7)
(k 9 53 0x5a461cb186506a06c0c80b00e3b4349ad34211c0b8af1325e4bb8f91621f43d8750ce0ecf30b494630e11c05ada58d15a133a673cd39a32be25c3a85508a0fc1081d01a1ad594950ce10c119e260431ace1c32fe689791325945b87f2fc5089f1361e437ec39ab0c22dcf39cd32a25c3d86508e10c59d7f39671cd49a53464d44f89b1991361842f81f09e0fc1c8bf0f618a2f44186b0221441d82103e06c5a9990f61842d84f5e4e49b930221c13d690ca146274d167c339ce5840791ec5d80711e02c4d8770c216c2b84f08e10c1d83906a00c5f82310e03ccf9ce87ce798b3024d47a8a512a19c54b0609d30a3049a9ad3566a4cb9810860640b9a567416ab38b92be604b08a91f220c798690c611c188b39611063c4619e50fe16caf8b710e09c3384705eb485b84711e519cd3564d460c7a8393867dce289b3826f4d199d32a614b095f3023e4498690ce18c238450620bc07b5a72d6d1a130e1740996519e2ec4f8830fa1ec2c8450860ac118170220450cadf8b713e17c1c8870f61842784305620ce731e62c2d8953962945095f07f18a7c9352f4d7010ce71ea044ca98f14a0fc7996542e7c4f79eb67ce79c936e3e44a88939a344b08ce8a116227c428830ae1241a82117ab481f23cc2884b05e0b41481b03205c7684f086c787a88910e1442789b57cb09e316e33c63ca35a4e796526a39c4eada2843c8670be0fc1e82d0520240393639c4a8650c2594519351da2ec3b82733e7ecdd9b7356084d496710e1cc288430720d41982f026044068c340675ce18830d58a109e02cc357cf18cf14a264fd0fd3526547c8f30a213c5889f0825b44d55f1fcdb))))))
(br 154
(k 0 0 0x0)
(br 180
(br 160
(k 8 45 0xa32bc458730061b42b84f08e66dc32c6844ec9d736a6746d84b05e0db33cfd1ee2ac1d96142668c7c8f304602147e8af13e1b40384b00a67bbe36cf396b086ada0333a4c4cd87304e26c0b9831f22ac11b0e2fce69b334a64cc68a72ee5c49b85d06a1520d4178130224c42b6768d713e224388f50da1442784b05a0446a8b10c60bc0b8f139a6ccd099331a4c47b8b314e1ec16633c6d9ae4c43682f04e06c0b86a8c90a62f45c87d0f219c2d8f905a05c08b82894c999539ab19c333a5dc55ada75cb582905588b0c208c0e99b33c5a9313065dc2e83514e16c3193714203c4b89b13e1ec3c8753f58f02a59930a5c4b59633822f4d28578ed1a22f45c87b0f21d42d84363d5b3c66d4d99792fa5dc988f70fd12222c2d9c90f214c0ea7e86d17a2e45a8910e219433d3d30aad8ddb660fd56c5cb825e56715b594c998d1f2cf85488f0ee18c2882d052044ef)
(br 170
(br 102
(k 9 30 0x11a11a0bcb882d0263145085d0720d2044795ed149cd2b62f445826c138130120157b036354608a319222c2796114259cc334263443805cbf10e1f42a8110860a4b1ada17e23c518132b60bc5987b06e2ac438830636fc4898d17a5d85b06a84d05ab199e3aa16c2982b09e5dc9b88f344cd9fb26e2140b83916e13c238432ca0a4d5af6734184678a70ce12420a32694c48b085088316629c4a86f0ba14426849012bd80ad8f0fe1cc0f8c916e02c598950a2b3a1b2e2235e508f0aa12c2386f1a210c1a82f60d1395918a1da1520a4048ed2344f885016af66ccf295910e194319926f41a40c857174174b72c22f62440f85d09a064068051b100e2341e82f03e10d9936a5841d9aa3c9de35c5a9de5ecc897110a5943f9772c22d43686909a004bf95918a2dc58c553c6344cd814d9967cfc99d04482f6c40d81711e7845998f31a5ac6785105219e2796d44e564628950b758caf0bfac67ecea9c9386674b08830ce0823145a885032344398830f618c2383559c8b0010b716621c4287309a5dc9b823b5656ccd83b674b19e52c22d43486ab7a16a35c651e4f30688b72cacc8651922acb69832322f4539b637e4c4548870a207ce69b731a5acb08d715625433877ace1776942e8550920747958915636cb68790ef17e2844a84f0362344187b08e0bccd9890860ed7b1892f6b1b1e5640b22a4488890ce0e44aaf60bc4684909e624e69bf376144c69712b22d4798a711621c3981f4dcf7)
(k 9 45 0x1de3b46b87709211446811ac799935c02535d8f13e5ec398091e6444558910b20e4c506a074429fb19e854648b311220c778ed5b43d8b68f33446540a8071463cc5089b0c61141a87d0ce36d8d16e026cf75ecbd19e0cc8c8a91e63143c82ee58de5306694d095b026464648c50b22cc5388b0f24c44288310217d8f0f71e622d15a1541e7ed099db262324428731ce2ec478871061dc2d84b086b3a170bd10a1b44184b04210cc99c938e6acd29792322ec598a713e1cc1b80333c558b72feb69712d4ce95905e13626cf72ce56c8888b1ce36c5f8bb1123446780113e1d41c83304a0142d48d0d20ef03a3e86906a0cc128056f5029d936e5acb29371922dc5089502a11a3ca3eb1a6a8a914e1041762a47c89b0ae0e404ada2844a98a864d897106d86903ede9b131e5c44688909211456442bca64c4a9310db09204c05803674092215e5136194308212eeb697a16d634bd836b725dccc85b4db1e4b59613b4c1))
(br 187
(k 0 0 0x0)
(br 172
(br 126
(k 9 45 0x1a526e314308b7116224b884704a00c0c907a0ec1c81302209cb2bc213e1fc2784707a0ec1c83103204c01a62192064b383b03600cc35fd11a013fa7eced9d934a6544383709b93630c228bb0fe27c4383123ce18832be6d811a6181b02a044038053bc668b10fa084b195b1922ec5b8b315e2142e99e14e00d9b17215e33c1a8c30fe3884b08e0b44f83906a0145c81b0d62342f85d04e07c0e89b302674c898516e28c448630c20c4108130810722e4e99a73766141d98330208c9e8b711a19c028b118228c44861062084b31b6199674b89850c233c5983503a2c4608510fa5b4189830e264afe21c3d84f11e18a20c2e84b06a22c5d83f972834448630c210c108230bd05a0240282714602cc91b610a2cc4486308a0bc2f90eb39a505fcaf6650188d0427ecd29f73da764e49c70de174339c3366644c093d06228cc28ef0da2cc1d83510e20c3085707236c27a6e7382f489162694429952e221c619630f608505e0ac1381301a6d95b0f6174269927dccd96b1727a893)
(k 8 28 0x2c4208d101a0246d3aa739a52d657c5189b1261d44dc0580700a2ac5183311a0b4b38218353bc5380deb388f7943099f26e1162dc05b46738911265e82106756d1b4ec9812d64dc508690b31a2284418690ca02b0f4ef0c2884bd27a6a9630369aa58cca96726229cb28ce96d3fa764d093139a5c44385132a594f505b9aa678d116316e06c578951426b8c517b18a2cc4087b0d61742884d0661bc6b96d10e19c689e64643dc3485703d12a2243986109a0340284581b02acc9aa1aa0f40081d34a64c7a88b1ee21c4086f0d21442d1991ee204378690a210c1c8ba4dc799de7b8bf1021ecf09c32b64442e8bb1722ac4a99930e5943249885118207c098b114e2041d83336c5ec8c88d11621c2e851066b198118a12211c008ef1a22cc339e66741e66a8012ca314588a711a1b4754ef2e2464791145199a1e61221b4338610aa084c1214c285f))
(br 83
(k 0 0 0x0)
(br 152
(k 0 0 0x0)
(br 173
(br 179
(k 9 40 0x7cb0e0cf02ee18c39832bd15a1f11e12c2182302a48f18d8f5b5069d70cf10613c7697f2221526da1d41a82cf58bf34e30c3f87b57cb888719527a3b46a87d0a213c258c905e0b414817182214ce8e711acf86247391617c579ed41e82d019e93ae60cbc8d71923045e8850fa1e431813d8757cb70c331233d6d45687d0ea1140a764e09113761cc798cd17a1dc258a112a23c2d83f03adf99506363c5b97f3f674cb886d83167ceb86688f0062543f87b0be0755f31461c376ccafe324ed9d93066047c8bd10e1d4338d399b22214c798ed1923045e8850fa13c17b1e67d07a0b3ae5c43cac66dc2be6d9853063243181d30e0cd12e324188b70fa19c3b9b660c5a8951121340f81d0ba588613367dc5788d0f613c1ec2582b18a08c13ca14121842e81f39c1ecb90619b61830566d87d0ae07c4a9627dcf99db3362e45a86111a1ec2d84d09e7a8d19630be15c2581d00e66ced3f460c12a0b4088071868850ea0f4168047399f30a184fd0be07cbc8b936c5a893068d9933cb688b0e657c5d8770a66c4c598106e5fc108650be58c4487507e0d40f98315a25c388670c610cf110a1726885c8c33548887b0ad0c503e788670721aa5a8413cc16a2844886909e105ed10a1642286d3e519)
(br 158
(k 8 28 0xf915f1223e43182b1ce2bc518610be1141a81307b03e7e8fa624c28f30ba1863544287f0ba614248c78871ea6798309e1aa21c3786309e07c099ce3e42c21449713e3e40580900a3cc2e9890fe354678b90a60b4138cd1ce6d83562d0a9631f22f45d87f354518850e61bc3684f09236c679e32fa1dc316624ef8bb2fa24c5a8830f61dc3884d6ad5f03466ab3e9bbe61e6624738db0de1759d0e09da1fc248f90e213c268311e2114208e776d0c86307e8b115e2544987d122234448790e214c268450860dc1a82f04ec7b0e86c30cb898117a2543f8670a2b191e19e1e43a8730c61841a8c288d3546d8a916e39c7043a985152c49862bc108b716a254448830fe1c43184b0620ac5889310a1ec3386112e17c248e70ba16cfd2841aa05c0780b13e0258f1862ec508950fe1041581399b3065acb08b930224c308870b607c4086302a3e5892be7d4e196506a96ac2857ae26dcd7)
(k 9 59 0x34abf9c33fa7ecf791132a224ce83d57f3123e46a8c910a594d09b741e07506a090d262cc08ad0965c4d18ccbca75cea99536c4988f0db9995fd832c21e15fcce9c9412304fd9c331668cb089311e22c4196d32ad39f710e13618ce98850920c4c196134e6544396317a3043e82d15a2444488109a3b45a8af04e2343d84507a0e4788788b50c20bc468830b210c79827354bc9712d624c60c4187b0b209cf940666ccc85b03d49f1e60dc178f110a0f40d8ed1a219c2d82719e3045e8ad0760d401b0e6dcb88936ed8f0fd2222ec5a8910cd3cd0e9fb3f27dcfa9e32e2594f39631e239c648c316e24c3d8770b62bd3702f82b04e07c0e9faaf9039eb17a664c085b192254468890b214c2483706a0c47c9a544a114af9b92e22e43c8570a207c2e42c85507e09c0c817026ce8344d086b0c226d8941e7bc648c117a2143c9192be60c548870f336ccd0f906a07c0d8171aa04c072d298a58c688ad0d20bc329853b45884f06a0641882f026034048790e61c43686107a09c0f8070d21942f85d07e0e41681123c1991e4418750e61c43585f0720d4188132e20bc8f595139ef3866146481d0363d4dd9b72fe1fc768cf3ee76cd096b11a2e45784d02e30ccd8b50f60f50c212c1a81d334f101d41081301a57b061842f83f07209c038479b6738933f59f)))
(k 9 38 0x122094009ea06d2f43dc478b716658cc796a6144083f0f21420fc1e80304a0442a9f20bc6099d2320b45c44b82f12a24c2587f0c61841687b3c4d72f64dc5682a4f536c36c508bf31e7dcf19cd096684cf99d16e624b58850525942882f05a05c0a8fd12e2445a8b311a2c44987b0f215cb90f516625445885102164259de12e3e4788b310a1fc3c85d0961241382e91a768b686909a0b4c69c53826d4c88f51623bc5688908e254634f1312114d507b1361e42b83f00e0146a8bd0ca1040f81d032234408910ae0fc0082f026354f73c287cd397f2323f4768b110a12d8b42a76cec8ef11e71c62c5697f1221a42581d304599b30693126444d8293c22c4468850920f4408412fe08d3dcbd3b62d57b1ae18c0d562dc32f612cc49e93ba76cec9d73925fc8c8fd1da2c45688f11621441887102b38ed96d02e6acd3851326644b584b0aa4647e89b2f636c5a97f0f230456863052c39630b089116a2243d84d052c48bd342204bf9e936669442b1e0fa0ef5ec678b50662c4438730f207c0d81115ab28850aa1440a85e8ad11a21430849082f198f31a6243d83d5c4cd))))))))
(br 160
(k 8 41 0x1843c9b63cc4b89311a1ec3a85b0a606c0b8479a269cbc96b27a10d9f2621bc338d72c2324c78a703a21cb59a512a154288493322641895b04230c3b5672c22f46482bb22744d59950e60832ecdb3f4689d53923dc798d503c4f51da0fc1c8c910e12c098af1262a4449b93f59f2f235c1fa05cf11dac68a133c18616c2984b046074f1023c4ab5e4c4648990ee12c1982700656c194b684b05a0740d8170af35d674166ac1fa7ab1e5e4368d13c4598ad33c9b98313617416e689aa754b091917a29c508792d433c7f2aa3e45f8b9)
(br 170
(k 8 49 0xc30492fc2182900e06b2fcd72621dc0d84d8379f26d96516e2545a8851930365dc1782302e04c5b9312ca2ec4387726e2143785507e5ac3559f03a2ca05c0a9ae1656c55f14e7b868b5a3140c8072da7d4f49d93820a44e87d0726f4d99932b226c318410362bc3f93114219cf33a66dc3c9a5306324608830c496d3cc098b709a0bcda9aa5949b8c308314a344338c909a3040d98f17a0446188710a6d8a70bdb2a5ac618c102216d148633f676c2a9d538e6cc0d98f3de74cc99832b621ced09b244116244ed0fe1ec3286308632a05c098950d67ec2a9610b61642181b04305a6181bc019da3fa092ca2457b09a1bb664c89832ca1356d3b22ca1349b847624af8850b52dc16a5f8d13d21342d8230261fcea96110e2143785507f2dc2fccf1524c45384703a7b8584bf8af35e79a271922ecaf9ae15230c5388b0a13b4db6348c99a7dc3a85f)
(k 9 43 0x1ad61cbb8b112e1ec6187f17e3d4338632fe73431571112284c79852fa5e4d39a52222e44e831ecc99a0f11b609c0e88333c7a8b913a26c498890fe1ec188790ea1cc318430767eada18310a04c3985f09e11c148175fc3099939266cb591117e2cc578a11221ec2e85311a3362ccb59652b606c6788b0c61342283305e07cd52f235c5c897126ac8f907ea7a6acc19110f20cc169191fa2f44588730a5a9b742e3e4b295956d0e9b536630c3f93734e644bd9792ee29c3b82f43185109607c7eab636c769b534a5b49b8f9312bf9932d64c4598f760405e628ed1aa2fc578930a62444b8f91121ec2a8f31322d41ad2d4f335d009fb36a64cb58b31ea344468f7584d798d0d898d4467acf199f30a5ac5c80516a0745989d0ee26c4a89312215c2988d0be174be87939ec88910b35b47b9fb3ee7bcd59a730e65c3c83f00e26cbd9372321045689d12e1d431861076788bf0f6354274238450820bc1680b00e1aa1640f82bae2c69851721fc3c9ae5653d2222f436d813125e4bb8d11923155f))))))))))
(br 152
(br 169
(br 120
(br 179
(k 8 37 0x3361d43682f2e66fc8f97718e2dc3984730cc28ad0da81501a013c66fcbb9730aa5b48b82b1de12c648930ea13c24b1637662cb991716a2b4458770ea1cc2582703e47cab5a4e796529a2944c83f9db10a1d419ad646cbf9ad0d896d126144cf3e67c4f69e53666bcc99791325043b85708e46c2586d12e20c1b8d719231c3a82502a04c078cb58c23615c2a84b04a08d6929a1e4ab8c715ac38668e71ae2a44c8770ea9985b44c8890c214c2883705e458b70ce0546987f0ea11c1862d40a8630c2154198172044c8690ce0fc0e8a930a47c568471a62dc3a99678c998c71561ad6f)
(k 9 47 0x5acb71a66acc797326e3f46388708a20c5586387f0d61742c84907a06c029de2843e828d1b0a11a631cab33c34c428491021f42c84107a0d4068ab64c3680f4b48d308a06c438133bcbb8c715608c088a50a11de678b515a618cb02ad6d664bd9a14127b4f49d73a647cdb8413621945086d05a00466c2a83305a044008c16744cc8d9170da0058941a4dca69a93b42945bc408650b20ac3799e12a769a90da184568e72f64dc778c39630d32de55c8b8d70a607c58c035ef3b4e8a073da72cdc9a731635c698630ae07c0b8132c62dc2099676c328dd88d10a20c3081d0a610c1081966d6d30ecc84685514a1141882d09ac486199b3161ec779872de35c3584d0962ac1682904a084088a138a4dc52831635069a92fe3d45ccbf9af0aa47c7a87f092114188211962ad650459861642a84d06a0cc6d15a1a62943989f1221bc3084507e094458cf3525ec998850da2847697f18a2b44e8790624a9a10813622b54d0026681bca90c216416af20c918614d089ed3ba75cdd9b936662c519330e60ac9b89f31e5cc8f8a51061843f43386109a1241983103e0042e89533cd08d7096669d912e24c3b8e715a5344c9350d243b2206b8810621ae31c3f80f31a2245083133d5d2e661cd98851a6624f69b71ea0f41b418d5fcef575653fa72431c55a9a2b40c126c358d309a0948f865096ae8a13322b41899732263cc49731fa3d4428171020f48d8a30c62ad7b04d86b0c617c2e85b0ae0fc1280500677a6632c1fc339da669d926a24c73b5a5043a871))
(br 126
(br 118
(k 9 45 0x778551722b4558930f61dc308115c4ca98f2f65bcb38c713a264488890820b40c80d03a1120641081118624ce0ada6dcda99d30e5ac4f8051220740a80d0359bb0fa8f2ab98b19e3bc2a8255b4cd3b27141af334008b650877133146244509dd3b224c7382d3a2724c39b538a27cc513acca013be65455c678e712e274e89cd396724ce86b2f647c4984b17e1dc399a10ae1540a8050b2de97f132c880ee508990721142082903a0640880d5c58d07345b284d09731321dc6d97b23e24c738c713a07444b121b45b58505581d644c698b31261cc29731de24c678a31721f43a8710da12460af26c49b8950d20f226c2b85507e0bc0e81fc3584f05609c0d9366d87330e10c7396b1262340a87d0b233c2483305088504e044408010da1842c81d032094c3b1e85d089ed32e64c2e9891860f50a8550821822da054028a10aa044609b70ca18c2e85b07a55d9941279dbb2c65c4664b896f2da18c2083f07a07c0c81118ec686786b09609c0d8110166d99a077b32dd86111220c1f88fac661c2a81f03a63cb791b0da0cd670b6ace194c28cf42a61c498e72e56901fe2d2f43c8770ea18c2d85904e074008510321ac5bc359867a4e28493b624c468cf0e61f4c3855066014488448810fa1e43a86d072529b10aea0935)
(br 119
(k 8 47 0x5bc4a86f096074c337266c2e99731e6240798711e2142482b01215c448830c259c9b8a50c60cc26d1b16210e0fc1d8330620b40f80b2f5692f65c42796b26a3d44c8930de11c1585081b02200d873ce504ca98d3121e43b8730ae144248270b38630be1342383b0161dc1a83303e04d695bc4e91b34c2de1dc2e82103e06c668490666998a15630c528971261dc3984731c5a46282d2360b226c2783f06e0bc059a6654c493514a2744b87708e659cb0c34cc26605c0980514a5e87904e02c6285d11e27c398511625b8550236e3b22b79351261c4349ad1ea34c3f8ae8931021c43484d0820cc12afe386b388d813182c38a533c73875)
(br 187
(k 0 0 0x0)
(br 109
(k 9 44 0xc2b48430fa0f4089ad34e684b38ad07673cc49852e6294b19412360347a8bd13206c3be13d5742e7d4eb8992e270ce09b536269cc293516e0cc2f84704e2ac0fd7b35a624f78d695904e4dc2f82902a34c5b88906604c028c758c3d62185e5f82ac1380f00619cbf6bcdb99317b0418110161157b2fc4ba273de70cd887d35a69c4a9410ee16c0b99331632c4087b15617cb38d676c15711214c278171cecb97e3f81683d42484507aac86183f31e46c5884f2f2b6a1f4366d4ca8331525c4509d755d1398516e58cd895d31228cc5afe2c646c508950925045e8ad13206c3043c81926d9b35a77cf19c50be06ce19b72ce4d4698b715a0e41a833026044068050e639e6f40a9b736a6b4d09892ce4d45b8ad1562644488b066f586b19610e10c4586f02e17c4fa3676c55cb18fe39cbf0ee0b10b2104a083d1ea4d463b7e06c559371ce34c5b8471162244384f07610daf2e3118bf830cbf55c1bf12d5710e2f45b8ab13213c4585f07a0cc1385b8e75fc4496935e2b42d89f65ced8a30f659c06d8f83c37e0831accd8cb236124ca8332824dc638a112a05ccb97eab96935a62cc49632ba28dfb07f2c60a220c0696363cfd9712824dc638c315a04a87300ebf9c711e2244382f31eaba2d41e6dcd89ad31231c5b8ab066574a091b14620c3b86f27d13a0b4127f4698cb3b6f385f86b74d158304588311422242f86f12e1fc2397e294b889d2da4d48d85118a31c668cb18628c4087d0f61dc2c85509a0adab0cd18a23c3b8110b211c1980718e3d50d9f3426614b88b10d615c3984f04e0d30e61542782b052044078675a4189711325643582739e7fce39b132e0dd6316d46cfb9a126a5fc4d4218070a626a2c42884f05e0841497e264158c718a34d570a91322c42a8510920e413a82574cf)
(k 7 53 0x25c4d99331a614b794126a2e4448670c21642382f0263283d02a03cb895713a24c4c9bd35e5ac6581115a1341080b3560892f44385d15a1ec26845082044cd3d2764da81d2820fc4893526e14413217cbd0ca0f4c684103a274ac89326e32c228351224d42897e2142b85509210e678790ee2ce2243d8790ca0fcb51ce2c4ca95d18a6c4608b912e698c715229451883)))))
(br 124
(k 0 0 0x0)
(br 174
(k 9 49 0x60916cd8a303e065592e66c4d798f2e25543980f0ce6acc69852ee5342493322225c418770f21d4648b71321943085f0b21441982f0420540980be0d416829564398610ba15c1292221c4287f0a21141881f09b86f03a3055934cfa8650aa0844e9af35663cc697729a4cc418330c103f3ce61ca685f0f60840f8c70325e8490fe4cc628794320742fcbf83104a07c0881291a5ed591ad0e61f42081d022288bb9330fe1842989d0b25fc4287d0820c41081f02223c5d03d85909e1041a81f1461241982903a0640880f01601c670cb0860cc0f8111fc2743c81902e1741982703a045336ec053afe618cb146254478870262143d86f0c60cc670fe1cc9f04e83706605d332dc2b8550d694e2fc1581d18b4cc35a1f42682ce39af35663c4196f18e0cc1781302203402829c3d9862dc3044e8730ba2142a82918e2fc2f87f1a620c1899b0f61640d80726e6ec9b5ec0677fc63b76b58aaa366484291b33ccd1ce1d4ef1ae2b44dcdb2c647c408b5)
(br 180
(br 115
(k 5 29 0x6986b0c264c2a8371b6844f39d7312794ce9712ca4cc538672b271cda9373225dca08731de1642882f)
(br 90
(k 4 13 0x17e6343d84934cb99331121e432ace29c4f87d)
(br 102
(k 9 35 0x6ecb180e42056d665159330822aad580140255c5188513e304de9b534e2e42a8353146ed9d41a61c66429c648950f2194128510760740d8190d62fd8f3da45c2587d0b184104a0740c80112ac486b0c61445dd7b41e7ccf795718f192b6a3e5bcc393631e58cd598d3121548314665c4283b172044008ab3ce64cc58910fa1242d8590aa0cc158cc9960546787b6ec2086082f052285c916d0da1642a84103a0056730e4697118f0aa1040f8d345683d049fb3da7acef80109e69cb68cb0c65dc998c50c78510920fc1e83b066064078076747933633c5b8122124676640e6e381902eb79b5312594998b713e1fc4cc098050d69b97717b61d91024bfe33c658ed3f67d4f69eb3be774e99a73365c4bb9331a63145b86301e034038013040ce6ec29996b39de0c95bc079e718e4dcc3ab235c5683bc3d86b31e32cbb9331622a4b9b7645c5e8850a61622a4f48a10820d4b89c937a5bcbb93310a3b59138e5ecac8790031b61546734e32cbb9732e218c1796f02233c2d9171ae29c4784b08207d992b22dc299c900222cab8dd97b3ae5ac6b86f066074ab84f30e7040f8c945a7f4ed9a71961ecd30119a655c0b2338db14e1bc3185705e0b40984287b0c616c278350660bc1580d00a08c4581334ca10025dc8b8d703a0447a4bd82f2e65944785107a00491266154e08c917c2ac8f88f10e214418190261741386d0c6184008e29da5944583d06636cb99171ae154588911e59d0ed59cf5)
(k 8 52 0x1cd2de46c658b714e27c3085b0a61041c8350660c40e818602c3d8870b60fc0388f2f4d326e5c45b8830e2778b691a81cec87d0c913625c468830fa1ec198070e2184268350361b55542a6dcca9732ae45c4a8770e615c248270220d32358d3d21e42a8318951262243788d10a1fc3b8610aa1e4ad2ee6242443c8770e61c42485d0a60cc0e81b3146099d2662e416812cbca3e6543198d2ee4cc32cef35661cb796b22e324538853b4b28094bd5642882f))))
(k 9 66 0x64ae211416819026044779a933a61cb596526e45c6b8b112a21c268d316e2d4548608630aa0dc2282b05208358cb896f37a3049b35262cb38cb116734199c303e04c0b24687f15a18c199ab04a04c8f8cb15622c4e8910f618415829042699d30c130e0447a87f1160cc0f8134cc2681f90b2469a62ac268430760dc148210327a99e2c432cd70f08922440981716214c16829042025650c91a621c29835066044028a919631c558b70ba6d84d8590a2104158250260440aada6e446c1f8ed38a6a4b2832b0e34c6456f19e4dcef0b69bb12a27c3584b19607f31ab68950ba0b4644619555ece99b72eeb19c331448837056234bb9170e6754089e94226ecb996f10a0a4189cd072744129f544287c608494367fcfe9f939e72cd097f0fa134049f155c5545fd7b3867e4fa9dd37a6dce79af34e684ce98b2ee5cc558a306e5bc2291113ec48f53b46b9c535261c698b715221c208f49fd2e614c9b9171560d4bb8850f610cbf89f2f60cf03236c128c11361344185709210c1580d012b697b4167f4fc9f13da74cd08531ea6245185f39e714db8ab2de768cebea1f4aa98b5c4dc82f57b3bc1b68d91f2ae5cc8b91118a294428515645ab3202042683906a07d9904a04d632ce5bce29c334262c1b94d266aaa2b402835049df3ba744e49bd35269cc389f2ee33c648c117a00442845082152134cc9f53e67c4f79e93164dc678c510a2043f9c70f2034ef2ae4446b8b515ad899a24c9a81cc358670c61541981b55ce730a5045c875))))))
(br 160
(br 170
(k 3 4 0x7396a3cc778f7)
(br 85
(k 0 0 0x0)
(br 119
(k 0 0 0x0)
(br 171
(k 8 40 0x2b4548951262243c8570a20dc0296a0bd6f4548970d219c318570a211c2284107204c00ad20a4d30649a623c0b94d2e643c6586500e28c4f8911062041d8b50fa1bc7b8690c2144738293c4bb8ed0ea13c08a588b78e718e2a4538a51527840c8c270c9b8d30222c45088f0f61bd008168bb18e2c45680d12e254358650660256933a8b5078c3382684c980501780d5d46799f33264c4a89d08204402b92264db2d627cbd3c67142d5a532a63449833c871a631c4e821022264488790da1a4318590321742282900e789770ea0e461cbc8f11662744687d0f21dc398691221742b8550a21241c8233b4fd)
(k 9 54 0x25409ace43c6c4cf426774e69cb38e6acd48752d65949b91b2ee31c5389b1121ec7b8690a25bc028810720245688914e2544988b10a1ec3a85515e1e42d8770de1ac188b50e2164248413e47988f0a213c2582f05a0840885887912a2244285702e1f4368530a20c4f51e243d750521e21d43b86d08e114208b11122143f8b935a644bb97129a2441c8296941a65a9a508e1142083905205c03b3216f0720dc048cf2da789711861b42a8f9132244468071ee36cc894d1621a414b1a0b2823196468ad39a6e4bb9370ea11c0c85d0da1a43386308a1041c82d00e004f10f11ee30cdc9ab2f24dc6589102e014b89a52e62244287d0f21d4368690ce1141e83900e004f521e36c5c8f3052b48ed04ab5e244f09cd32e26c3985500a00426cdb30e2cc2697926e24c1744481100a00416e1ec2781b0061ac8704e0ec1980d0163162181114a6a46989b18643c6ac46c0a8111021ac22833042309691745c45089912a2242686b2d2186bebc63329b9b65dcb58af126234488850ea2d233cb593718614c088c715e24c4283b0320245f84d3b4bd34a1dc2b815215c2784506a0a40b813022035693726a4c698b23634c5b8a536c6388d10e2143e8550f21d4398530a25883d8912d4034598911da6ccd49a52d6634bb93700e60c3a89d1361ec368690ba0ec148d33c4fd58ce19a333a47c4f8e7)))))
(br 166
(br 120
(k 9 64 0x2ce3b5571de29c738b715e2ac459350aa0c70820842182d052699872f245c8785d072244448830ea1842483f0020d60857b3a2734e59c70fa694ce89f1365fcc09731021646793514eae98903485d0720ac488890ca17c2082904255c429a65b4508a303e3ca2131e82cf49d93a26ccb299531a624b9861196294418810ea164008ed19eb38738d6734e59c734a674c093518e29c4dade1c15756b0214d36c47682d16e31c528a1132244448830fa1842e8550a20c414ac67743d8d88890621a43085d08a0a46288d88f38e2842e9bd31a62cc297d1ea3cc738c7132184bd8b715e22c2c94672cc496b1de2ac3d85564408934cb68ed15a39c5389f1361d4d29350f60acc90c2439ab0d74cc9b82e6c88af14a2243f86107a30cbd9172de0249b8ab1dad88671ad13e19d8913a1f4288275c15b48544e8890c25cdf916513e1fc998cb1562744388910a22c3e8670c21441e8ed1def69fd03b414ac6c89577a42a83d93719231c5282110a1e446d653d276479813356eaa212d62842e858dad0aa5944f86133a0a10f60cd6f7549b9e96f43821f41a821032054088013b46d0b796322e35c4786107a0244880d11a1141c9022cad89d1392714b58f531a604538a10620045915a19f13a0143784337669cd08bb0da29c0fb6260c7987305227c1596b19619c1881715a22c328632c655c8d90f18e3145588308a2842e8550a211a6c4b18c70222b4368651221842a841052b38812e66046b97f574cd04598686d06a0b3e67b4ee9db3aa714e196d37a6ecdc9b736a604068b31561fc3184706e0a41181b03205c0984899e63c998c715e2944f87d1de35cca97926a28c498750d2264f7)
(k 9 56 0x55c328592c62ce07b11620c408770ea1b42684505206c6b9e6314c596b16627c388610b212d9b41a71c5591f2ae46c658c70ce11c6193a7444496f26643c348bd1322223c67843782d056064cd43e865089db0ca0f4309853ca1c4368692fa874b28f706603c80f3356f4dc37ed0ad632cbf8a713e38660c418550a60cc078f302e27c378630820ac4596b3ba5fcd690f0720447b8c718a1953319e7349a8770ea778b38a71464dc4f8971061f4328610b20f491026da12f2628a311221c418670ca1842c85505a7386d8ad15627c428890fa19c2c85109617e1b41b825026699831961ec5787f3566a4d099d31e62cbf97326e20c108050b2064f514a27c4287d04f9ea68cd08af30e5ac5983b10abd9171565bce18a302ce4a9a67aa36244148d7266574308244b38695d90f60d416829032014c4b5a5743e85faf6b19d338a6dcce8a31064dc4f9333cc87867c22aba3dc7a8611522943683d0564cc5ec538a513e214368670ca1841e82d5ac5898934a6e4c88588850ca05d1b15d30634c4f82b2ca31c378a50aa114549551626a4458614dcef04798713e1f4c18390225ac953b4cd2fa39c4c8710d2c696d0368bd1462841a8ed06d9e689cf780517a754618873fa5b43d4d310635a5ecfa9f13a66a48f8c30a60d45d8b315e634438730ba0bc028b71a60a4c49ee16d3062843993676ac66840f755c508bd1460847682919612cdb12210c1a82d5cc34c7684331eb596f26e574878ef15605083905a0840a8113bd8f03e61d049f53e22dcf59d53a66ccd899d1761ccd69a934a68cc49371363dc558a305e306b79732ba2b533334e69852fa5e49a89912e1d4348e71261dc3884d032c0995))
(br 141
(k 0 0 0x0)
(br 171
(br 153
(k 7 44 0xcd31a1cc3683f3b5551fa5d4ae9592223c45a8b115a29c498830e22e4c5346684c696d11e134598750de1140f8970c60bc438830ce1942c8331ae6c4d79a933a28cc799130e604b38f11121cc308570a6144e72ee2a47b8f5)
(br 179
(k 0 0 0x0)
(br 154
(br 120
(k 8 34 0xbf92a5d97312e23c3a86f04e0951ce27c318510960cc0e81702a0440285d0026b88935e47c308d366c6387308a09f33d13a0739670cb791718a1e43a869066074b28071a6b597b02ccb533c698c714e23c4287f0fa1a42086f09a1ec3c8750e618c2985108e114359ee6d4c9828d752742283906e0740a811012014c93d271ce29a92ca6d4d098118e2844c86f02e1b4348610ba0cc00b223d40ea0cc1681d0320540981100a6b95d14e224428170fa1e42b82b046c18ed)
(k 9 54 0xb1042054d889f26c5c8611a60457536e64caa84f11a5a8c13ce6e4da99d0c606998a17c2e8590aa1442784d092ae82102aac82f0260c215c1b82517a82cfe9d734a6648b8d31461bcdb19e2b21e46489b1461742c81d16a3e42a8ad0ce1841680a4c30c90fa1ac27861022014678c52d4ef9db10618c17c4f9370ce13c678690c220c5b4026c4b899d5d4dc95510f18a6d8bf2ece72f65ac10e5b42f8592d634c479370ca13c2684905a0645a8b315a224428810fa1e4388695749d322294644d89a506e63cc38753025bc598930ee2c44a88910e20c328610aa1241981516a2144087d0ce104a91912ea0ac1089d0ee2ec4aa012843f86708a0fc1d81f03a0640880d37216cd79a534206c698a7082644382cb99103e794ae87d0b643c698990ce1ac3181b1761bc5387f0ba1642682b0ee43823c4b84b02621ca13221e4d28d330cd487b36c6389110a0db3045089110a1ec0e8770ba1040c96232cc38b51262042f8468c3126214408770c617c158b333c33cb931e5dcb591f0a27e8b909210c0f88908a0a40a8110f23f4ef89d40a7d4f093719e2f41a8a13b245c638dcaaa6d98f2ee24cb58a70bf819022608690c20fc06b067b4599b13526843f9910ba144159871f2314488810f617c2c84d12a7681c366c11a3e27c1984b03e0640b8150260340081109901e1065686706e0cc0880d00a024264a50ad1e4da9a536c6d4498910e61bc2d84302a2d41f98e0f258836c9d0f21cc3384306606c0b815022024028b50720dc179a62fcc130e18c36ccf3da6a4d099131e5bc5388b10a2043f87b0be1742c85109a0acf70cf10e1740a8051a62a448885102114f5))
(k 9 53 0x768c10d22843184f05e2e26688f694ca9971722d4588ad1261d43886d0d218c2a83f0fd5d4b28a51325759b17a6285d4953c4f49a933a634c39811ee3d46489d11221c3b8670ca1842c8530662a41922544688905a08431ade12c0e81b02e2fc3f87b0860ec1b80734c7c8c70e60d19872e63f47a8c91e22e44287f0e61ac3385505e7699abd8a312e20c1cc5f8bd13225c3b87504e06c3781b49f1c70da19c138953061741d80b0061e43a86307a5ed1386b3dc068bb2c635e379c317e16c5e8992a4769c505e15503605c0880b00a004cd314d09591ce19b39e31c2696258cb98991761dc0997b33216c1c8313fa574439950f63b435810c2788f0561cc388510ae09ccf9365ccae8991da2743b86f0ce0d40f8130d60e6336cf859026c197b1761361a44e8970ee1bc0985304205c5889619a295c70b61d167c5385b0b21442683502e4393e10e574df9a9342644bf9730ae314588a71021ec1786f0ba16c2c85109a12c1982702203405807056739af3f4334589a63e4db))))
(br 86
(k 0 0 0x0)
(br 103
(k 0 0 0x0)
(br 120
(k 0 0 0x0)
(br 143
(k 0 0 0x0)
(br 192
(k 0 0 0x0)
(br 155
(br 153
(k 7 37 0x5fb9e628fd2ecc58510860c5594266d4d59a933a634c48a31120ec438830ca1842c8570a62b210c098baaf676cd58750d216f3356900f0f65ecd598d3321a4bc9690e2ae9ef3ba6ecdc9a72fa1dcef2fe2ac2d266971332654be8a513e2643b8750e21a4318453b47b9a130e6147c8f51e625c49867)
(k 9 52 0x1fa834f69b10ea63c8885131a5e48b8f3146244448870a608411ac599b13e09c5f83900a2441d8990b61441a8013f43784509301a6085dcbf5546498a30d099f53da72cb28f91e628c5088910e1942982d070c91314aa9733966acd28fd1f23cc2e85506a9a98d574d79a933a624c28830ce1842c8618670c20c43b85b0b215c2a84f09611c0b80b0b28c71862e45b9d72fc608f70b606c1fa6143085d08ebf8deb19a313e6849a87989d12e224398710ce1341f81d2c6594618f70baae99531e2ac274048030ba16c558590a20dc1f83305e07c0d8110962957b3863e4db30e18b17e20c5986701e36e044068055a4cd4267b4389c737a60cdc8c70ea04c0c92d231c549362ea1e4189e935a664c69831523dc4eaf674c4599a774d09952fa24c3b871554e59852222ac528973bc312244098c31822f44588306a06185509a094248130220157b5dcdf8dab1221c32865c1c81902201401af63cc459deb499a73cd78690c61ad73cda9c137e0fc2480538e6dc3e83305e6bc2a99d1e616cc798b1922ac4f8111de5bc888970d218c2281301ac69c53426543a8e72fa4d47c8991261dc389da08a3bc499f710a6dcd28ab14e25c1b8f716e2cc649352e27cced9c3342244ca8af08639c35a30cf51822e44b8931221dc1b8f317e2cc218ef37e04c55a153ca684bc93513201505e04d8b1563bd0aa1341e82cf89ed3ca774eb9b535a69cc28bf12e24c3b84306eae9db37a31c0d85d81d0366d87b036cb167dbb3e6ac8f916a0cd1fa324598970ee2a40d8af58cce89931a6ecc493530a2747c8b560c25c79b0e5ecd3))
(k 9 51 0x2bcb51121a43286308a0e41b83502a18a609ab33a644418610b215c0f62f41e8a13366e4c98510860ac0c8170266b416c9f32e31cc48c51162d65c4e79b135a31c5187305e06cd9ace65cae97101231c3685102e06c039b314617c278335ecd59cd39671cd299b17e26c5c45fade6186e4379671466dc4788716cd698318e3145787305e00c3144883310e18cc48f679cd88469165b8d282704603c2d84b07604cbd89b03231c3d9e66697d12e24c3b8713bcca8ab03f85109e0d41682b04206c0c85087f07e0440780b1820b58d3566689d3ea24ccc9952fa2643a8710d2114ed1ee3e4338b48768a53da1244f82b0ae1442382531a1e47c4d79b93626b4d2891052624e695935627cc302d91a27c278191da5645d89b0fe1ec1782b00e7999a31ab997d1f22d4538990ea65a6605485799a21d6b4167fcfb9df35a76cea9cf39a72cdb9b3362694cd9952b231c6186717a11c598a313210c1790f4cc5d8911ee3045a8e713625c3d9ae5dcb296322e4446d8d3))))))))))))
(br 122
(br 156
(br 104
(br 172
(k 8 49 0x2ce5f83304a05c088af2cab395330a5942a8a712a23c158190226943784b2d27f4f39e53b272cca8250e215c2283906e05c099865843b81509d16620c2987b0460440388f0b611c0680900655c2c8770c615c2684502a0dcd726e17417ab393705605c228710ae144238410720dc0a9566d4678f323e36c52840255c1285704604d9f08a47cb98670aa0e40f8150221745986f09a11c1e8031b4b496126e33c6584b0562ac318170125ed5f2c62e41861842e83503eab9a62dc5dc8507786b8430460748d1b45ca053ca774ec9b50de664ca9372ca2dc698cb0123cdad)
(k 9 37 0xc689117a2d44186f0ba33cb49bd1160642356519d1e21542081734c9980b27688f234b19610f62d42782d04a05c618451ee20c3684905204c6b8db17a2ec0c85a823036034029a61dc3985b2ca19e1ac598730de18c2fabeb685e835d9f5b4ab8ed15e2a44c8850320b5594ab899062c18451d32fc4a8770a21041a82b03e05c0a81135c2ec258710b615c2883f03e05408a3e84c678cb116675029e326619c2c8450aab48f104605f84507208c0a8876748d3325dcab9632662bc5481902e194248250262745a870c8d0bf5a45c8a91162243d8772ae61cbd9332ee2145181acbf0aa124c385b0961141882302e7999b1e2b68675693b5670ed17b2be62cbf8c304a2dc4387b0b21544895708a09c0f81d2d28fa033fe5cc9988319e26445823196b09370a907a044b484d096624b68cf2ca264db56c778ab19d0e2194268450720b40e8050b4b16c68770827c4f69dd3a26bcab8bf2c66b4bd93714e2644087699d01a58caf89908a0fc128210122a4788510922742a9c108b0be12420817634c49f10bd6159100f4a93b44e85536ccc8a50b3b1a5ecb48830be1241d8252c655c9b8f914e2643d87708a0640b81502636d6554c34c2d461c458f107a08c0c8db10618c2d8255b432859c5f91a2f4418cb2dc7684b56cf29c136a6bcc89931ee2cc5381e61dc3a8590aa06c2584507a0940b81300636c69adab39952e629c338630920d42d232c0d89d0b21142083d0720145985534c7b8a51062043684302ec79993ca6d4bb8991dab193705a80759c6d8a31322043d8770da1942984b08a06d531ad11208c028870ee1d4338570a613c0d81519667ccc9651ee104ef0bd55d41))
(br 109
(br 118
(k 8 37 0x26cb183d35e6a4cf96703621cb99371962ec4a8770b613c248191860cc1382644288333e7c830d5726c168cb0ee1742784b0520655f3a21441787135a3cc4586589f132214358610be1141f83906e06c0b8050b68a51121c4bf9ad1460cc118bb1e4eb9d33a27349e9371321342495230c1784c8770de0bc1581b09e2b42088510618c3085d02e0540296d0a23067c84d57d5b02ce5f8bb13e1642a83112a22439805172ad88f1021c4269522758919e0cb57c428fe1572fc4b99d39a64c2498b1e61dc2884f15a27c2d81542484507a0d408ab63c9c1366634679891569a91b0ba93d0c887aca8992a4fe9d135a6a4179350ee17a0bca319e73c38aa606e2ec2884908a0e4119570663e40b81101a21541)
(br 124
(k 0 0 0x0)
(br 198
(k 0 0 0x0)
(br 82
(k 7 31 0x362074008d705e4fd1744a82b00a2ac06a82b683906e0d41982f03a04c8f9b11fa33c5d8950ba16c2280126a03444b227243a98506d1162244385319e114a1067d6d504b902f95b1321d41d80d2f4a909b05a284428fd1ae33c4f8770e615c2884107a9e9b50a31022aca991b1962dc4f877032224428750121e439851082568f3)
(br 94
(k 9 39 0x86f1ab6cd9870e24f4ba8231ae23c3586709a57c30dbf38a6bc8d8b71562640d85f83f97b0960845b451aae4dd9b36208cdf9d316e2ac0d866c7f142014ab82350441834c1482103a0240298f66c5b8990d619c29883362504118f64e82b2c62fc348712e646c6b8cb0d619c0c95f0122a44c87509e1341181d0365049d2d25845585f0720445653d1240f6ad8c31061bc1d8a30ce16c2681b6b40490460651f27a4dc658950ba0ccb18d30692fd9b3fa7145b85b2be46c6b87f0d619c0d8c20a9056bd9672824d46b88b10e7346589903228c298292ae565533525946781d41ac07809086bdabe6dc458aca6a6f403102eadada174bc9a9092674c998114e1344785b03e2c622c3884b55ce49ad01a0bebd937236cd85081101a0141684782f05a09c0c80b0126188a05e2b42383717629c458750d61741144085906612c1882d0062ae56d63284d485301236e13c2684b146418f633c5581b16d1321342480d59435a28c4c887036614ad9524d44585309e0bc1689d54c724228051ee2ac5385b07e5cc1b813022a08da19e0c41085913614c1b81502203c518c303a02ca989d2c225433c3588964420c713025e45f817e23c418810ce17c2982102e04c678a35944e8950e216c37815504991521d4644b28c314e21cc08cf04e2ec5689d0ea0343496d19f5045fb722fe55c1882d05609c0d80d016024698b6a822dcc19af26e1fc6ac518f62ada53926141360b41580d7f466ca993716e6fc538872a4698448e27a4e4ad20e217c279ad0360dea0953284fd)
(k 8 51 0x297c40880d0fe57c3b8650c61842284105e06c0c8ea5d48d8d310a654288215a4c488926a3cc5bada2b2154109f5284da9b135a2acb28cf1962644081702a9dd3a672ce29ab10627c5dbc27340a9bd30630c7b8f319e22c4382131e0bab49d92da594658194f4d4809047d6d27a29c4c8890ee3a86503605c3c96326e57c8d8f712a06c9d0ce6bcd581932a624b086507a4f4fe9a11126b4d49691561dc3182d0be0dc1981700a004513ba2140a9b13aa5d41880f16d0a20d4109026d4678bb6940615b44582923633c178b71562544485105ab495a7442b6cf88114e20c2884302a14c0b80b0a30fe0fc1b82102e4d9b535e6acd297319e2844c8450460145b8b49a655d41))))))
(br 120
(k 7 51 0x10e7e8ab14a08c3682d2be03cba8291ae24d672da6a4d28a71426782eccf15e25c419530a60e41a82105209c1280700220ccf1421b43d8650860144d87d2d23f44bab629c4e8614f45696a0538a30c2124b51fa0cc811327c4e49c534620cc69852ee5a4ab91b17627c3d89d0ca26c4b81101a659bd33a654c89832f64dc9a9331ee3bc698790ea1a43386308e11420831)
(br 119
(k 7 41 0x2041464884307e0e41a83305a08c1081f03a06c0a81101a0a954c578270361a86f3365b4b093517e11c1d83301224caf8cb0222cc1581d01e275593625e459d4134c9987d2f434c7e9b135266cc49792ee5ccb294126a28c4f8810fa12c3c8412663dc598770a26199f32a6345385519e5fc798b70da22c39857)
(br 107
(k 9 39 0x3c8052be734e49c73566a4b08b313623c4184901e186d69b7067a7aa99c535e68cc79852f25dcab94126647c578710c20b423c3d825006274ab93307e2cc4184915225c4898f0f21840521dc0d8970b61541e82f05607cc30d6abe9e9c935e63cc38571222dc4187f0c22bc8d38a6040a430c7742e7443f81935e63cc389110e20c3094a17426ada0c32644887f0fa1341782502e2948d8af634c18c19592c24f40f821d5732cba9ad10214c1e98f16d5045b8ab93d1021bc2984d07a05d5f0a954c058d8f5b55f00906a0b413813584068b1ad2874b3a013926ecdb833332284c08af0369e97519f2c612c0496123e0ac698b71662543386307203cb483305e04ca981101aac9bd2f20b603403805504d78cf62c60c7b047a7a0be6ecbb36e18c9989f07a1612ae1f43184b08a0448732cc295376c2ec3f85900254cbfa013f67dcf39c937a6ecdb9a333261cc29812f25dc9a83d26647c2781b19e2bc38b562fc0d6218e184b80709600cbf31e74cab97f05fada8f8bb0a111a4f55f2740b81fc9d0961140b8110026840ec408330220345087b0be12c11819012218218cb2d4a9aea33c32c6789912a1f42d80d2fe564244b4abe594670d3959022b693301a17caf03b2be1a42282504230c26403a3e1fc2bc0b8110cb0ce174009bd1324896509e4b95916e698b69612a633c068b71962ec3e87b07219c2d85909208c5843e8630960e40082b02203402ab29aab62da2540c8bb0fe1f42d83d01a5dc6183584506203c00aca80cf284b2b25fc5085b82365cd99af1ee2cc0f95346cbd058c219022a512a033ce794ec9d73a66dcd89a12ca32ce48a112a1f43c8390a51021fc3e8610862dc2da7aad9c336a264c688f3ccca841)
(br 121
(k 6 23 0xd359cbb97326e2844f8991061a4c287f0720c413a5c85d17e174288350aa4896904aa7a5a8a13723e43496d046ada549a6ad8ab17b564d799131a28c3e86d)
(br 101
(k 8 45 0x9a86108a0640a80d0021ec0de5f87e8910325945695726a20c058bf3d6704cf97557c5387d14606c3224e8890fa1d4028650b6134248430720cc0b811204bd0aa0792fcaf9c536a654b093526626c3e8650a2084f90ad91a57828cad2ea5043d8091361145d853062244328590860d41080d27a4f82ac1682b01602403abe5b82393d2362cc538890de0bc2a84302a3e4008af0a625c248330220340285111a1ec3285908a59c1b82106a618328ab9a6594998c316e204288af1561043c8850ee1d42a84506e4c8571351222ec558990b20cc0aaf223a2b44e82d02a033fe7f4f89ef3d673cd19cd39271cdf9bb3261149e81d266044468890f61845e4d3046c8734d67166214b904695a2f4a503589b0f65e9522b654cb194111615c288490860ec1b82b0320340580900e2fcbc83300655c7e9cb36a2e4548b70aa1e43b8af15a29c4d8850b25a81464095a2f4cf)
(br 153
(k 0 0 0x0)
(br 187
(k 0 0 0x0)
(br 95
(k 8 23 0x2c61bc1d8350360a4118070e600419c6789903a004ab85716a5d45382930c30d3537260c3584c9f26445ecaf97519e13c138230166acd39852362bc4982746b0673e50381906b2b4f39db0030ea2a44e84703204cc30069f230cbd9612ca2d44c8170168daf230cba86709e4f49b8950d218c2381902e3e5a926aad859c7b9bb58c60d5740e79c099d137e684ce93703605d4109b54c5ec4585d07e0ac0c8090de0c230a4c86f0be0e4158193f5592f41cc5484103e23e4596e698ab)
(k 9 60 0x27a694d692a7ecdc96a6c4bc9dd2da0a41180508a6ac5397536a67cc89730ce18c238411026f4ce9952fe27c9a8691061f4519591ee1b4188234bb2820b40d8a71261cc348610a60f41a8ad04207c0c80b00e0ab32a6042996116621c128690960fc1880b2541553d2ae5641b9b52f229c1a9b10024d4d30912ae0ac0d9ee5c85a935156224349422da5299e68cc197b26e46c5489d1361ec3c8651572a62844588507205cf912e1d40af1161ec0e8170fe2ea8f82481902203d592ca4a9dd3625e44983504601c0088715209d4f4ad8671265949a95923e0cc0c81702a0440380106e244156c59faaf9bd05841d81f01e5a92a0d4008b304a19c2282100e13a11c2283f03a06c2be5b48f342674c08b30c212c2384505a0a40e81b02ee58af4f4ab8fd37a09617cad97b0460a4e48a10af10cc89792c247ce1ace4d43484784b052075830b2a7a2bcaba013d678ccc9c936e614a084703611e11c0d9bf15e78cb293509ec789311647cde92e1e1595069e539269c43811092094c89ad2ea5849e81501e54d591aced816e13c079b112609c09807356af8e586f14210c1c80306a01c2783b08ac7a153f66f4d1ab654caca3627a66c9a8630662ec4385b08e0e40b96519e47c4c88b09e1141e83705606cab82d2b27b8de8951420b41195a6997f14e5e81324a9ad16a6acd49850d65d4c68a70de4d42784a95736a26e05c1f82503e06cb50522da9a8b49ee5d43dc2082903604cad57cdc9911f22ae0740b80101e142604ac86f23e2e4498750d61a40b86708a5a4bc93509655c058ab96d2ca58c1e81716a12c3a82d15654c3781301201cfd57cde9bb15a06c55cf72f40ae2c22e4218ab11e1bc2b85305e04c0780759cb533c0865842f82b03e0740793715623c258032f65a9350ce21c548a70820fcaf34c4097f2e62cc528a30fa67cc3)))))))))))
(br 154
(k 9 82 0xa68f73d2794ed8613620e4518970ee56cda9a9102694cc99732a64c3a97d2ee3f45388710a17c2e89d3c406d06e0d419813022004a50860bc0c82501a60c4a9e73ca774e99a32d64cc598972ecad8c90fe1cc2684103e0a458855432714d28a10fa6a9d92fa5cc8b85d1fa1fa23c3f86307e0f40599e789b72a61d4298510de1621e4a337a32cca95917e2f45388b0be9710e616c2283905a0ac1380b0120159d0bf06209c0f80d016014c942e855029e33421c43786d0d21942e8a1422834bd8cb0a257ca985309a064db15a6bcb08b905f9fa2c26ec61ab26bc2f4db0de2b4c69b11aa3dcb694d1ae69804a2c4209ee7886d0ca2f4538b91322544587509226ed29d73a66f4d89952fa56c568a31421f4b088107a4e85d8710ba694659992ee2541e96514e1d43686d97f2ee5bcb593323e2cc2285106a3c46587d0e617cfd15a0d51a610465843052788bf132254458870da124328bd14e2b45197d1421f43083d274de9952c22e58107e9a619626c2681f03223c3886f0da1a43285d0b2104089b66f4d897701a5b4a69331ee28c4090a06780d5346582913a25c3f87d05604b33c6589712a1ec3c8690c61744e96221c409171fa7883482b05209c0880d01200c009a654c5f9bd32a584538b915a22c3a8530622f4509a52442c43c84504e83f0726b9e254aae5e49e8f91e63b45b8af)
(br 153
(br 126
(k 5 29 0x2c21ec1682b01eba9892b25fc3196b26e3c4468890fa1a417aa661c5182515e2b4538a11222142388b)
(br 172
(k 6 31 0x4587b0c62bd753bc30d690b7b5ad28bb1725bd4d2ea5ac318bf1ee2ec078b913a2043d84d5eccd3ca59ccc9852fa5e45289912e24c428770ea1c433841)
(br 166
(k 9 48 0x3d88b1ee0fe1371622241480b1e62cc538a30c609c07af65cc568c92bc5ecf19613be74ce195715621c3985d0b61046b9ee668712fa5bc18816b5ec148d10de578d69163dccd33e1c44b9571261dc268d76343dc68b7a0da0b4b16bd9ad35268c798cb03258d2bd6f176669573ea7c4f79dd33e5f46b8930ee1d438b6202195316218c1c85d3bc1b56d2ae32c5d8d742a7c4cd0620a47903cc3e8790ba669de29c4b8930ee1c4850768f32d62143e99a5ec3c9dd3a26a4cf8a70aa4895b0d98570be03dd375ec459aa67cc88a90f61740f9872b632c4386126cf79a92ae0bc0881ac790be354ad9ed5b4148b69ae29c0950be15c2884500e0b41482163c2dad64dcb78b584f14e459a330e7799a24c38b02614bc8a51322041de458de9873065ecb489909a25c498d71a22ac528750820f41282102a04c07818b5a66a2d07e84506a094027fcfd9f93d2794ef9dd3a672cda9792a62943485b0526c44c8971262343a84d07a094790ce6a9db2ae29c388630c22a4152bf98f30e60cbe97914635c478830fe18c1c8ab12221c408770c214cab9ee2142e827d87324f1)
(k 8 67 0x1922d4418690be0a40a81301e0242ce668cb0fa1a5751a22e4498710720690860940e81702a0440580730cd10f21cc1b85d13e24c3d9792ee56cab8ad136244458830321fc3886f0c61842985106a0cc6b81b41c8370660c41482303e05c0a81100e22d67354249e20193441a9da5845e8b90cd0ad0ce24c258890e25ac2d84d04a55c1897a2ac458850721ec3b85508e044334ed43e7f45c83bccd0b630c3d8770ce11c2081115a32c5c8a70e22944988932416aea0555d4788911162244287b0b65aada3e4508750bf11e2e4588910ca0940c81717a2b45388314227c4d89310e1fc3e8790de1b4318391b73ce29c518910b60944599a3543886a8b10c22b43b8850e61b431851092084098953c43a9872f23e45a8359aeb4aa66c4d29a333e60cc097d2e63dc798bb1662bc4c897))))
(br 155
(br 180
(br 176
(k 0 0 0x0)
(br 197
(k 9 43 0x3545e9b7342674c297715a1d43984103e504ba97116254c5488730c6a86b0961242381101a0140199a534c787940e814c49752ee24c42871062186a99ab342614078910262ac4b8630a6916114148270420740a81301e689413bcbe8b914e14d2a657cd598f2ee61c0e98322e2e4488850fe1842e99a768f916a02c99a2d40b81301e1fcb73cc24c1ad9f30e2dc0ab3345e8af0e614416885534538750c61842383316e61c19a33af6724cc9973265c4ac8fd11658cc297528254c8f08b37654cd19a10526647e89130e5f4798d110a2bc098ab12e24cc1997326614b88630b25d45d4198131e6ac9413bc26c359bb362694c49873025f42b8a71a20cc7b88b16e354334f31f2278dd8ad10a1d4288433421043bd533866c4d28a715e12e15c2a8510861041c831052044038015042f4b731219a56c3184706e0c47780f3cc7883685b92a0145e9aa3e47f34c564148478a90ea1441d82963c648fd0c606c34c568ab0fa09c4f87108e0f40d8793665f48b8851f23b4c29632a62a55f0c915a0f45e96322e3e4798ed1a228c2b98711618c2483b03601d7f18f15307e09c08abe5041a82f1bcdb)
(br 38
(k 0 0 0x0)
(br 206
(k 9 45 0x55c3f85d2de34c6d82b04a02c03af65fcc49871e628c459731725c4428b132e5d436d593e256c34d5767c30cc48a32fe61cb995915e2443f84f0860a47981109b2c430b0254c11a1f40e819112214378610b20b41281507a4a98105209c11807002ca9771e20f70fe16ea6af67799a814d09852fa5044b8930ee1d43183104698730a16c0d97f16e1842c83115e28c0f97b01629cb989f03a5bca997a06436c5b9732f6104588a30a20f4b799219a5ecb793d15e2ac4f80916228c4986f0325f9771410de18c288af3bc2f4b90d33c4fd06d04601c0280103dc1682167cd586f00e634bf88b03e54c788ed0aa07405805534ab8b71722c4cd1e6564d08c09ab1da65cc68db0ea18c058c91161bc178052e62dcf69d938a694c997f0ee16ca089308a154bb8f31722c4149593626844b9577a4ad84a8558c93125cc768b704e08c038051721141481d1620042e84a8610660446d87905202403805002234ad8f11625085505b1e6184198af08e45c7886f05e0a40f80911636cc798d2e656c7b8ed03a3699a6c5d50366c4a9a2c43080511a1e42e83305208ccd05ed4d2ae5dc378571de3b458851335e940a6c4d094112e1dc3181927a2bc498750aa0c49130a6a8f9)
(k 9 37 0x22c788c34f4d399315e24c06f64431a9a55c7c85116a1d5814426e4d099930e5045c8fd32e54c798ab91758cf59852b27048b94d1762b43786b2a41a57b4161447b8a985109e12c1694d57cac8770ba0bc1481b1a30498bb0b60e4038052f49b0c663429c218170222f622cc32a68b4cd15a346ad9a614d3343a8710620a4318f217227c278b115e28c3789705242891342614a08e98af15a29c488892a66344296a15a144148111572a66d9852f62bcfd01561e5912b255c7c8b52820ac5788b10e1d49b7040461d402b821545b86115a1440d8950f61641487f1262440688b11221419b4656df70438b514e24c3d83d11e01c25ba658c588a30ee1d4378632b2798669e25dc5d47b8b713e25c4888b1061bca086315a114149de33e15215e5fc7985d704778ab14e5dcca8b93342f6034419730e61842783305a0055313e2244384705e55cc90ef15e0a485122684c29411261dced0d31de2dc1a8b10c613c0280114d06b4f4d09571722dc31805704bb85d37a814ec8971261dc3883130a1e4448912822b43a8550523e4d52842081d)))))
(k 9 46 0x118ed29a3c46a89105202c2588d0ea1340f81900e02327cc315f07e07c0d97b2a6214179410ee10c334db14a12e588d086d06e3dc5e88b0ea16c1a8fa0de6a857c3e84105e21c6b10a604418810e61bc2984f06a034f11dace8d11722d4518438370660445389110a1fc178730d214c2099109a0fc1d81f334d33422945189f1062043a85109610c6443689d10a0bd7b2fa1c4378632822d42f4538910be234bd99531a3c45a8850fe10c5c8513f4768a918f13213c3f8750e212c5e88111ab091e3e429a56c538710c6164d31165cc4e8752fa7e4f0997102664c995310a324b88ed1462d4ba8b91f23dc35446ab25085787b8ac8510d2c8883356624798af1521faa0ab22a4178951021dc398710de18c2e84b06604c6d8fd16a294219814f436c7bc361a611c2181301629a2b14e106e98ed35e8b50f8113d6614b08911124781bc4e8cd2ae10d9115a54c3f87306686cfc8b514e1d4388410b22bcac99312e45c7985307716222c3f87b0de1441b9367fc3e9fd37624c1d82f30a2246b2e656c148648690ce04c6d84b35e66cc68972f62c4528810fa57c488f12fe5cc8b8f71da10c3781b0fd3346a9853023443245e84b0820dc098070c636c498810fa134af91716206c218d51a230c528970deac848aa6c5836d7514e2944b88d0ea0b427a06c089fa3cc5c8af0de2545289711a20c408c30fa1d4348b10ce14422843504c08cd2e61a6ac83344b84f05e0a4128055d4ed2ee3c46a89130a508f958c778ab))
(br 160
(br 118
(k 0 0 0x0)
(br 180
(br 126
(k 9 46 0xb08448295bcb586f19e29c4988b0a26ac0c20c40c81501211c3797a7641c9a52de7344d85b306854e29890ee144e096114e214368552fa4a83f03a04403859cc91e4e3965067cbd284bf27a0592ec028618bb16e29c2c81500a58c678cb0de14c3385b08a1041f83b03e0740c8011125e98927a1442c24b86ac2282303605c02ac66f4dc9b12c24f4648a313e19c319762ac3c8852c412e14c2783b08a1041581f0324799515618c4286f0b615c1f83903a05c67855022714c496127a1dc538790e6144d336c5895714e18c0e97505227c439531261cc2f85b07e0f412ae21c4328610720b41084395322e1cc1d82d03229c498710be134129cd07e0840e9922ac699f13726841531121f40980b0d21342584504a0740d8192c43795b09e34c5189310a1943085f0820fc1e82133c952f26f42e89b12e1ec3a8ad3da60cb686d06a788a99952e6624c197d0ae5c4b293d16e2cc2983f15e29c4f87d0a20f45885505a26c4b86511620c3c96b0ee77977)
(k 9 52 0x3442e83906a0a40e8190262c66a9d73a620cba8751627a4f29d93722b44a9b736a6c4cc9792e25acb293d0b688907e0844a87b8bb14e27c4796d02ace91a7d4e288737a6e4098b336a5e4128ab0c60a40c8170851960654d2ea59425d3d15a5b95716d29a2ac2784d052084679712a621c3484106a30c8f8d7196214538a98450760d41281d03203405807324569a61f46486b0be6ec5783d04a05c0997a86d08a093de70cdf9a33425e4bb91f14627c438210f21dc2a85109a12c1c80d00e54c398570227142f55b42a18b56cab96319e854eb98f166024449f33da7545398703a2143085b1222fab69533ea6e4c19792ea32c5082503205c098ad8530323422cc5584b02e64c0380312a47ca992261cc29712ae16c0d8a104d8d633c5981712622c3f82100e0141aafa584bd38a0ab03e01c8d19f5b4f9087324d3011a4a9624d854c3d8cb0ba13c258ad234d33ae7d4b88a712e094bab1205734d6359d0da1942a84d0889741a7f4fd9db1922ccea9d338e714e19b92ea6acd19a130a1bc258432de5acb28ab23e28c4f88910e20c0386985b2c625c448851061942583d2daad8a73cc5b4f10fa18517433cfa8cb38e704c183107e21c308ad36a6acb28f91163dc499b300e2fc699bf2de784558a713ebe9ed3ae214dc88916d2f462ccf9bf2da32c0764897a7b4558a74f44b96e5cc2da08d5b2ee29c47883033c8d5f5630ca2bc128b588702e01c0282cab632c558a719228c3297a55ceb9732a6224d117d2de7b4f49e53b275ce99b736a6c4cc8a713e5d4b59652ae3dc678c315e2843e80515a4f4d282aecf9225d4618a110e074d886d04207c0d8f90cf922689b713e2ce558651921f45b8a714625cbd10ade96a0a33446485512e0a4488190fa3540e8b12ea5c4b293d15e29c4f89b12a20c3d8b30ee778db))
(br 81
(k 0 0 0x0)
(br 85
(k 0 0 0x0)
(br 119
(k 0 0 0x0)
(br 194
(k 0 0 0x0)
(br 126
(k 9 50 0x6487f0f21c42a821026214c38770da4b9e93ca6cc4a97d2a629c4e85b0a61441e82711e0ec2842f4488750c614406af212c3465e9fd3ae61c2897d30624431ace86d0a9e714e16c039a602cb3e69a1b43279ce69af2e654c8b85b1960d44f8831021f45399e2cc26c4b84708a0740c8130220345680b0f21a40386d3c463c5f8bd12221c3a84502e5acb12c21bc5f42d83502e5b40982d03e06c07806f2fc6b31e2ec5b8930f61d40784db3e16c1e81b12a5d4b09a65ccbd0fa1e42f44a98b0262dc429712da29c398550222242896216234c3a86d0ca0f41c98604680d2f4d30a20e4a10792941b42283905a0941481f03605c6d95a6540b897e5d87d0f60243c87306a6d8b332417a698b132c408d882502632c648b7092588890560a40680900a2442c48d2ca2e252a1533224c388650be16c1f83d072084362b88052ea5ccad8c90be244448710ca0e41681101a2143e89e8890960cc0b8850120b41281100a195ad33276c4983f0421021642684b0660740880d00a2c4ad91713217c1289e294b52a637215c24815022704d487332e1041e87710204cad8a71264f4448a5122214328212546986133cfb9b332a26c3d8790ea0ec5698313a174369e2b1977)
(k 8 51 0x23ace56c3182f1ae5d8cb2de54c398710a20a40b97515a214268350122d43a8a70d2114a68b883f0420740d88f234fb95338e6e4d59832f21cc2d8a50262740b94d19224c3a8630d21741d83905201c6a99514e25c6885d9ee30c5987b2dcbb84b0c91122143a8690c61742f84b08e10c1481d00e2049b15a1e43686708a1aa3443d8cb19229c3482d27a07cd30fa0791922f22cc2d81b0062844283d3e46783942e7ccd79892ee45c588a512e20c3e8650860c44089e98912e1e43584905a02c17a1241282101a005d55b4144d335cb5422734ca9730d219c3184708a104148075d412a1e4248770e615c6485305a144118052d4a68310263444b8910ea1a4238291aaabac66446d89f))))))))
(br 141
(k 9 53 0x1ad7b334da96b2c2534429171ae2e45885108207d59302835009bd35e1a4c698936263c4b8910fe1d438833152154be9710ee3b42dc5988500e2c4098a914e1cc3497f01266af62742d96f11619cb28d71962ec3a86f0b4952b69f93ea774e99930fe5f4b887112e2043b83758cd68991261742fe6d96f1021f43c85d1de7e8368810fe1ec3886b0c61842e849072789ab32e294ba8b513e0f7ad2284b515258c518931020542584d87b02224c3c87702a2ec2f8570aa1442083f07a07c0b87302f35c5c89f30c17212cbd32ce799d32a564a684f05a2ca27c0a8c32fe28c348570a212c0f99a0ea30c0f9626b44c8f11160cc922788510727a4ef9d92fe2ec1f86f3126e4b584d0760b41081b18624c3481f00e0c604c0880700ab49d338a5645287f0ea6b44e9aa19a2043b85f0b612c1f83d05a30c334d50e4b7eba8a50ba1961dc2f85b0465a9ad2f62644b8930e28b8850332c4986244008bd05e5c4b59632c22e44284d1061a4308490760ac0c86b334ed09303e0640b8753f55b1951261542884505a3f4fa9e53b222ce99bf36a6dcc38ef12a3544888d0fa13c7683d8d309e06c5f8c317a2c44e87d0da1542583700a1e42d8418090061f57b4027d4f284786b0d2134128170265b4b3ade6694d1321d432a6a8d71021d438861092254f106691e6746b8b930e534528991261d438b5275c5086598f2de24d630d08011decc8d514a27c4e8991261fc3b8750e2144208b90da1a42e84756553)
(br 232
(k 0 0 0x0)
(br 177
(br 126
(k 7 30 0x9913615c0f9812ea5b4ac84708a1041281d03205c098a7116a98bb2da5a41a86d08201c578670c614c2384505a0a40984a9ef37a17c1a88f32a604148af1067885f87f0ee1cc3685b0b259403ab65645399e60c548a513a1d4308508cd03a33c5383b07234c3a8cb0da0145f9b62ca1ec129b10f20dc009b93062fcb689b2a65d46589d112184b9)
(br 120
(k 8 46 0x5b12a4687263c3e8550820146d096679f71962743d84d076669dd1022444c87935a5ec319ed37a6e4d59812ea25c1482503205c4d8930261c42e80baaf83133d129bd3726dcc097b2ea1945082902e26c538132d43a8a91650720b45385a8912c4a998118615e17c2984305a0940a81301e4a97b15225c3a8d32dcc1861037b328ad10a0f41a825029f93ea264f69e13b26ac209cf392704da9b335e6a4c999131a5ac7b8cb1662c43089711e1d43485109e124088952a6534d5)
(k 9 55 0x5c8951265d42d87109e1341f8890c22441ead26bcd49a52fe5bc5d8a513a2043c8772f60950a21241181f59cc798713a5ecb7883096ad8f310a5a81b5d554d0899532229ca68f91da36c3a8690ce18c2384508201c0be7c8d73e274ce69bd3265b4b08f714e23c4587d0de1641625d40288d0a65ac5d8a7116619831662bc3c8770c61ae0f4768050ee1ec3a95b1662bc538910f21c4f90448af0ea23cbd11a0c4088850f21540b9a6b49532de15e30c538971021842d8bd13a54c5296f32c5a4a980f6004bd1ac7b8b91662543c8730ae1541e8170ee698a7122214b505f86f0be16d5f32a64cc396f1ee29c4888f1161dda50c197d14e20cb78930ee17a698f716625c20aea645992a42be3e4598a112e1c4278290422744488509600cb13926f4dd9a934a6647988b0da66c539952de59cd89611ee2bc3082529a2458d35a2640c30f635cb52d2ad9c136a6bcca99331a5ac7b88f604ac8d505a1ae01f372044e780d3825e869082b29a531a5fc5385110a04294d17e1040f80b34c548690a25b4b087307a0d56935e635069cf2fe274218812345642b847082034028011225ecb594d0a229c0b8692dc234cf9bb2fe7a4f09db36e64cac8a109e33cb10f23021046341f8910e612c1481f016699e60b78cf2d61340e80d2d4cb89106a004588a70fa19c228630a6104bd13a1e40b86954c604ed0570f62bc4586f05e04c634634b534cca8a713a05c29c3d8b632cbf9d91626186d57b34a64cc19591960d46189d0c20ece585957557cbf98d36c33c05793624ab2764c98db11e07c0e86f664322b48456c4e79af2de2e4209f50bd10635c5d83302230c0f8051720043e83511223c678cb0820bc5b81d16222c48b0254c57cb78331e635c588830ae1542081900211acca0d402774de95b2a63f85bc2296703e0654d13a134af9611962c41185506a0058d354cd)))
(br 83
(k 0 0 0x0)
(br 172
(k 8 43 0x33c6d84d07a0d41280919d31635d0a9830d218c2984a88d0fa1bc2984f09a0d4058ab00611a69cc197f22e2ec6d8d71461f4378690a60f40980328432ec3962b3869ad66442f61f46d94d1de21c2983d3dc3bc6d8650a612c2382b03a06401b0e45c6b84d162af99a81459893011e0f41481f0220340091a619870ca15c22999452824ef9b503e5b46b84d1121a42a83500a0056700957cd52ca668b940a45c6581d16228c4b8930ee1742083104a3c8853ca5f43a871)
(br 173
(k 9 41 0x348d53aa6e4db9a70ba45c678f110a784ba8f916a2f4468670c612c2497d312e2b32cfa1d41e7ccd897f11a0f47158740278c8b8b10de12c2c4af1e260c319db09216abe8853aa6dc34c768db04a354308512e2c086917d2e2ba9d70c18930fe1dc398650c20741f952354208cb0e22d4588290ba13c2582f02adeace764d296b2ca5846fc152c4b3e754fb9d7356694b59652e220c8b9d92c22da794ec9d73aa6dc0a81317a864d89610a22542f997082604bf9712d65946d8670c634d8f16557cd706585d09e1241782901ecb95f3461d43582d15e5ecb78db1121c4378530963f47688b10a114118cd86f0ce18425ace16236c3085d09e12c1782903a055bd40218c7d18917e36c5e8913aa1e45c475ce485b37e694c38b90a26043695f2ea2c59f41e804de9b92d62140f99a5f47cb3a1862f46983d02e91a12c0d8a113e7e48b8570aa1441e81f08914612c3e81f0360144999e08716c4596e6f4d38b107932cbd96a2145c8f30a136c7699d1aa0b478c798950321bc1d81f2da5844586109a0742c46a89103a124c78552c245c429831b6cb8630a91da3545c86d0aa13c2682d01212c24971624234329c52da0ecb28691e61342081d0320142b8d61a63ccb08030fe1cc0597f2d61b45c8b70fa1842981117a3543ca2bc058a309e0ec4a87d0da1943085b0ae0840f81d03604c028d65ec14b3e2145c4553aa1587559d332714c19bd34e5d43485e96ad883f8d719967cb589117218c588f266803ccf0c6184488d53c415e22c0c88906a0843f8750a65e8d33f26f43c85707a2e476a2941a684ce9650e21742884b05e0a40a8d510a13c2f4b51e64b86940e8190261d40786708211c2282d00a004669bd36e60cba86d09261cb68cb12e18c4286106a05cd33fe78c1e8f13f58b)
(k 9 50 0x19a31634c5d87d0e2185bd19e306d9a2944a6847985105a054224588db2fe6ccd08a306225c3b84d1da754678bd0ea1c42592a30636d02a013da25c3b8750e21442684b0660c41480d17a0146d01a6c592a0d413807002284438650522a4cd1e4428684bd12a17c798a31262143e8770ea1c42a85102a0143c8ed2450a9f118934233c428610a20b56d06d3c42e86a9c138e684dc98f3065948b8b10da23c4388509e31ed5a053e25f47c8b512e24c3b8750ba1341d8310f116a25c2683b11e63c3b8172ce26c2183f0061fcd71fa1c46780e25085707e014548ef1721fc148790c21041381f02e03cb3b4663c2487330e2147c8bf09a0746b86b0be00d019e732e26cd30b91366585c4619ee354ed9170ea3f47c8ed1962c43182b08d0ab30c278191c16246a8851f22c42338e60c2c44f8750023543540089325c2d42481b6258f43a2dc3f43e8790262543a8690c6184248470363e46a8ed1622b8368f90d51f22c42999f06a1aa358ae77c4b8b28f70ba2d4788b70261197f17a7fcb7b0e7ec61c549892f65fcb88751fa1e4658c310e214148f935618c3d0145cd0520640b96a448a107e2a47c98d03a89d0e97b38a60ca68db12e2143a8670aa1142080b0026983d3d669c8b89f1261e43182d0363c4128d51c58b09332e06c6b98310a1ac2f80918f61cf597f1de1dc19a0f40eb46156c585d16a35c5c88508e0a45f45a8291ae2e44287508ec79a70be5fc6d9976ac168fd17d12214c3d87109233c5a87909e32c2f8291aa2f4319a12fe2143bace0ab0ea1041e8350660c40986162c5d8830ee18c2f82d19e1526d9eeb6832e6b86b0623bc2283d17227c4487f0ee1cc3884f0720bc0bb3e59cce8b313619c258ed10a0b46697b0c62ac378db432804bf9611fabaa1557ccc981))))))))))))
(br 107
(br 124
(br 153
(k 6 34 0x54c4d8438570aa07c2884d08e1041d81702201caeaea5e4b58b95dca99b7352234be9712d25846a83911e0dd5b3923dcaa8d1)
(br 156
(br 98
(k 8 41 0xddac680cf09d939a694ca91f1a627c4a86f08e09711e0e4138230d613c9aada37e5d9832c280cae8d314224d5716e26ceb9b73a665c5e87d11f15e27ccb3421633321f42282300e2c4b085308e0f4c78270de07d5731239c2b84d09631e30c078bd09a1144a84b0b60e43782159cc38f316e1cc4faee1b6255ab06d96522e264698bd12a1cc2082d042b38d113e24d8b03187f0be14c1c82d04e0840d8155b42eda336c659612aa02c319832ca30c5e87f1a61f43d8730be09d57406764d09171321040e838b567a4eb9d3362254c58c795d2d22743e85712a1cc1aac66d45b8a157cd3862408aee574f19cb392714b487b1b634c5488f00a97e34c5b87b13a1641a8231962c43e85b08a0630fadc89d0b20e40a9a52d26747906b0fe1741582700e0044e9cf35662cb08e71961ec3b9570b2114118b1332468ae9750d2114108bbb722740aaceb6ab615d5dd53)
(k 9 47 0xaf99512623c2884f0860dc108170118c315e1842e84309607cbb017e178b12350d93a8141e8290ba0ccaa815002754b296107205c57ab6157274db5b4db8b736a0c688d555772a65d4ad8d11b62bc4b89111e0dc058aa82c4790ca1841780d1f46880312e2442a84d0720d47248d06d7d41b41e8af0de32c5b8970c20e41a82d03200c46afa8156d36a2c69e8b68932ee244b389f0fa14c2680918e14630c698b71525fc528910c216cb38550121a426ab66f50ca033c2764e99b73422844c89a88f5f45b58d0520d2ba9d71a112e0843681918e5f4298290faae95322e2ce58ce0a7a4e9822b60545082a4a35f4eb9d536a69c8b8af072c085f58106e0aa976bb83d0a254c698af0be1741bb1a7b4e499130a5047987b0920d355c3e8790de18c2eac62cc9e8690b24a9ad2d21fc089523044c85f08a0e40981100e4f4e59c938a6dcd788d35261cbe9170fa0ccb38e71a22544783d05e0343d8630b227a2fcc08c33961b4248970ce32cba8c715e23c22b4a2c4a9a272ca55c7b8b30d612c1a85741281f2ea04c0197632c0b9672b6584109a90990322d2b19af3465848f8d104205d8b11e09d56cba8a52fa58c8b8f716625c2981f6055f05901e1242fc970b609c0d80b3062b6c09af0c630223c2782102e4f5cb3fe61c5b95d412784ce84b34c4f4598593c60942ec26cb08b714a09c4185913e18c6387d4f42f83d0f6012b4a9e9967ecf686a4248450720840885d4f55d1a2af8658192c4bb9c530a39c23d67045504d19811cb02342507a04c8732d5717e1cf0fa1ec229772c608c108cb574af9570b707a12c1a81d04a00c0089d3ee2ecaf8450461ec658c11ce62d9f02597e7d4f19d1302594a08231962ec3d81108a57c8719f27a16c22823022618591815d42ba5dd8f28260cb286359c5a465887086584194c32c55b5b4bd))
(br 104
(k 0 0 0x0)
(br 180
(k 8 53 0x11963c2c8011725843b8c30be13c1d81316e1745d87303e06c598632c68656d37a6e4db9b5362674c896b2822543f8212ca9e85c86083302e04d5b0ca0a410b1e5848c897176074b19b936639c31997326644be8531962c4ba8f71862cc3f81f2fe2c22e45b85902a5fcae9c11aa31c0987b0c600c2a56357d6d36a5c40682bc7b81501a5ac5081f00e30c5d8b911a2dc3185b0ceb1a82874ce9650cbac6bb91f2ae2eaa98952f46299530255451881)
(br 160
(k 5 19 0x950d60142f557346634c598730a3cc5b8a30ee16c2a91f13e23c40879)
(k 9 57 0x2fc3da488155b50c9f93ba764ea97d2c2464738453ca34c5989910e084de8810fe1ec2e85509a2aa56c7388f1a632c0a8a10ea1941682100a2346940e81b1aa23cc798d0de034f69192d6044028412aa0c20543e8770de14c1e81b234ff9cd2ca34c65837066ae9c904687d0da10c16821232194228b102e584ae8e718e1d45c8cd9b656cc11961640aada204268e287b04a054be86f0b20e41081d026104c5010c1eb02b6a2b44e86504a034027fcfd9e13be774ec9d339a6dcd89a51460dcc786312e32c4a83918a1acc195b23e2cc508990e210410815002234aa952ab9b535254cd39851e60b6b520c40a80557cb884f0461b113c4385f01220c198250fa1b4318110d60e4b182f16eb68690820341bc1a83305e04c5f81101a165190ba23c914527a4e29b52d63dc2582904207c0d82e89f0360340498e5847386500943a86501a468b70ee61c1e81d31a5ac518c313223c3986d0d210c2a9221f40c81338a084de96722e31c2e86c4b689911e19c910c207c0487d0e61b4b58690b21541e81d4649d2e236c664a13124d47985b49d40a30c3098944287410a033da784ee9b535a57ca986302231c6d8993525c4b29351961041c83706605c509721e42743584909e58c32a2d432815019ed3b275ce99c537a6d4c29672ca5846d8b305231cd88c30fa1142183d0720d4108170262844c8250326aaba6e4db99d32a2053d32204985b1761ec318590920540699117a639653161ccbe8952b65fc5b82bc5095232c248b112a1e43985509e1040b8151fc2898d1e6b19a133a624408275190c61342484106e05c08834220c8f9a532e60c3497d18e28c5096116b1a62c4388a311e02d5b274c1422594e681109700a2e8590f634a25c4787f0561ec1280d302ae84132232c4084d0a901a4643a8a145285cfa9ed3d672ce49b932e36c6989705a23c3d85906e04cc555c9e9a930a3cc578154d4d69792aa45d75))))))
(br 120
(br 182
(br 158
(k 9 43 0x5886f31a714d09992825d42199530e43c7b85b07e4d4ae83d15220c3f8610be10e1341586b0963044d81d02e0540086513902e01c0189d0025885134a0a432c438430222a41991b02631c4b8f726a56c4f82911e05c589226e45180c48d2fa3dc5180713e12c8d975182274329351f4c083681348d1021cca915e684ae8b309627c5183e83d0fe16c1c8071ee14c2180f002574a994121e1441f8b30ca1b41281b15e13c0b8a316446c3e8af13e1941581d1eedc82db1a5d45753533c58cbe93926a28c2784b11e106ad95d174c186105b0b10860c4148170260048c86d0cab394110e14c1c80f16631a31d6332e5fcd98f70fe7996a18c2ba4691b15e0844d8730ce0cc149650a2694c097121e304268472b6724dc9751a610c0983cd8f27c2441481b0fe5886795d1a60844e8610a632c4f97f1361ec6096e57c28d5318e1e4cd0b10ba16456cc793502e26cc296540277ce49af31a5fcb894110e1cc2980f2a65a9cf366654c88b329a4643c86308a73863c608b511e1942b81f00a1843520ecd583304204c068c763d5b2fe13c3dc0d8070c234246aceae9b909a0c35751b32246463d532ca534a08b118d167574b4941052b1813e3e831012754e681318e0345b825575ad3ca6546858156c188c10c217c1684d02e034b2a1b42e7e4f09df3866545b8733726ccfd87708e6b4c997f1666bcc898d0264646187f0a606c58d536640b35747f1860e41494d114684cc9814d4d5)
(br 102
(k 4 12 0x3464e8c116a17c488630da5341b8152ae1a553)
(br 160
(k 7 39 0x46c148235d46791712e3cc7384318e61cd48313ea5aca990f1862942f96a0e43c86708a0fc1482101e1a55b39a5c47b8b30b60721e61842a82f03a0444884086f2d2469532d4e68290b517421d0f58ce294d1a611c0f6b183c94646cea8f72ea534e29a1274344d5)
(k 9 54 0x26a3045489701a2040a867192ad87934a63cbc853022ba9f938e5f4688910da0e4c298316e46d099df38a2ae999692ca5c4c986259f0f61bc3184908e06c0b81306d18600dd518e8650aa073ca10cab8d30fa044d693340a78cef9d138a6ccd799131a5fcbe8c116614c0384e8c304a34c0e8b71961bc3380f18e3043f8590f647c31843097092114108a302a30228cbbb3e32270c318830f6144f3b7686c6288117f092054d4aea56c9caae01393ecf88f09a054378630ae10c0d80f01619d3335a60d350d699e8d8adad264cb107e08f8310b20cc0c81502210d751ce1dd3511f0c20840ab3628cf39a53265e43c839e5893a5d4ca9932f25c4b28170ba1241f82102ac8873cb14ccf19692363441c90e1a32661246981d1621cc378610a21340f8c76ec09618adca0518e518738f260ce1a0b3ce084b4ab66448d85359c13a174408630fa588c708e314388610be16c1f83d0720a4038792fa34429ac605ad574d4be9a53125a4169ad2c51490f0e217c1f8612ce684c9985306604bf9631a20e55f17f0420440680815d4c296926660c6394646ce795756d0b9df0860fcd79a73266342297f2c657c598550460844385301a9c9c51aa0755d19b2be1ac258470c60933041fc078092d42f8cb84530e0b41182102e0240085f0bb33d0d9770a231c0f9aa0e614c4e87b0d211c2f84b06205ce09866556b14617703ecd8c315223c1b86f0c663c99a1141a804ef9c92e22cc518870e61ac338610a611c1e95f26c6993934a5a48d8d10f27b91702e9870e21943185f0720bce5805294e49fd12e73ce284f0426acc598304e3cc738b710e1cc21b029a9a132a0545190f07a3441f8c0b0a32cc79ad34e624b39652c657c8d91922e34c57a9a0773862a44f84506e10e1a42384502a10c0687355c174b15d5099e338e7141f8e732e1b41c9333f25c4a69692b63546881d035a1eb396323645d53))))
(br 177
(k 9 48 0x688c681e6478c715e8c8951061242ce1259706205c2ea82814dc9874f4bb97d3022cc169892d4594138210226a4c19711422542e9691a631c548930f21842480b08a0c55f32218c0d26a55d594f29e33c2724dc9b334e65cc883730e5ac588a10ba1442696957c6398936e45c579a5336604389792ee3cc229191921b4689aa1220a40f8130161aaae9bb3726dcd299b2ea664ca9812ce31c5784f08a46c8c8d30763cc4199a0f334c5a8830ee1bc30817065d3d67d16a053a62bc3886f02e5f515a0b4126043b8bb3966acae8d31861ec2197f2f245c688312dd139892ee3255b0d51921f4109692ca33c638630920e41b83302e0540886d2be0914646980b19631c598630be16c2484707e0f41c8370660840b81502257d149ff3d220c679dd36a5f4b291b1520947bb0a6b46695d5341369e96732e4646497722e34c68aa618f07e054a98c70c20e42e845076c48d531a83d059f73ea7b4b28c90f20b4a519755c8f80869e83505a03c059530661f4b510645ca0a2d452844fa9c932259c7b8d114224c2c85d08e1041c80737a02dd3d2355d1021741485106a0340599713a8a4e49bd32247c7b87d244339950f2114188a50c655c699694e456cab8531960c4168230022c4c5)
(k 9 59 0xab91918a2843695d1ee3cc608b315e05288d06a0cc0b813002ad815674c69650b382b0221741882304204c34ab6ae97d16655c7b83040f957022618f709a09c07abe9c8cd36a66cc0aee85cf69eb3ce72ce28cf12e0dc18370d570beb865d93919e0dd0b9d737a6b4399ab34e6245b8af0ae23e1140a97d1aa31c548650ae05c0885d4a30ba19c318610ae0fc078d50aa10c108c91061b4118115749983956cd78870be9190723dc648c715e2a43a85b0a605c59aeec29b922e3cd353fa7244786b09aad655c3e85f2be33c3d83f2ba46c8b8cd15ea68d30d319a24c878772ba05cd298d1ee2cc4384b2320b756cfb9ab3365f4878b113e14c22aca534da9b33224d53d15d06448c84b08e0fc0f8c54d57f41a6bc218c731e18cc198d0a677cbca1d3723446095f55cfb9bd32e64c8d91710e6b408aae97118208c4397926647c6a8d11322443685154cc082942484708a10c1a83305e0b41482704a0840c817026044068094e5413fa7b4ed9c919e3344786b42e4f4e28d36a42ea4e97d1325c4b58d518e2cc5486502e044c687504659ca083eafe63cc396b01e54c02899072074469391061bc1982f0260343185309205421a6a47ca08911aa344658c70ca1741188755cda8f730285cfe9eb3ce724b29191a633c6689711e1ac1b848a7a7b4e294d65409d02a04c08ab65acc68f715e27c4384b4f4d28d3456845009ff3f677cee9d918a234168c91026ccd19950c2644c49792be47c688a50e208d2ce16c3786708a04d5b2be3dc598870fe1742990f4e4da8c485314a1f438a9a7148b821eba97d1225948f9171ee354598a90b6bb9c938a70cdc9b52e24f4698cf15e25c79a6a5058b)))
(br 123
(br 153
(k 7 46 0x1262bc1187f03eb68b359c2fa033fe7ecfb9e33be76cec9d539e72ce39b53625e4b08c71422544388310211c218410b89365d4298c71060cc0c1704caada584098a11321dc2c9d31c35fc19a0339e64463a6a77cb486705eab9d736e6ac4d54d35a69c5191130a4e45c897)
(br 156
(k 9 47 0x4f1462fc598730de14c2883d0720dc1981702a00417c1682b02e13c138050066d91b18e1845942b85308e09c0b81902a0144f85710e1e40a81357cdd8d3032344518730ce6ac2883304e13c1181718e36cfe82d27a618afaee6dc5991b2ce18659cb08b30a604c8d8970c61841588f09a20c11ac613e20c4b86301615c2784d05a0acb117e6080db30ca5304248972827dcd39a130a18c9e95d1a62fc598690b24a825c4886707a0a40d81702a6188f10618c0c846c518931020640b986689722bc2e86d8a10c20640993527a2cc578810de678f335a5a43f84302216d0c20b41180967cb4967096344b093d43a80cf69e33b275cdb9b134e6144a85904a0345c85d81334ce99b335268cd098126a2c44f8990631b6844fb9d739a584638930be72ce39a934a6848f84732e5d44f89b10e20409ab22d20242344f89900e17c1a83305e04c0685a51f13e584fd85f564eb8113625e45c83f2aac58233566bc6880da4b9b63d8cf16d30259c3285b0be5d8bf57c2362ec588a50fa12c1581f0ba10c118a11322544082502e03567136316af9b73025845c8195dc46c5f89d1261bc2f84f03e04cb38db346684ce9991a26148f8c71422640b80d1a627c4a881096a08dd85983f05e06400abe59cb0941061abe6d81f55cbd)
(br 160
(k 7 63 0x2bc136c78af2c20b43486708e0cd6d2f25dc4096b2ae17c0f8132e224c5084f1762da26cd2a272fa2ed753c63445982f11a16c32ec79221524e8b58336650e9d93965944a8110bb0fe59c0f81b02203cd32f50499531a154288f31061cc0b863d6d3556339e714d499d0726148f91913e2643c829)
(br 104
(k 0 0 0x0)
(br 166
(k 6 37 0x9b102b4b1e5a42997f1b62bc0d88105a04cb2a173f27d4be95912e1cc2683758cfd9d139e734d689f13224c3b8751861742f53530a554588a3)
(br 170
(k 6 25 0x17f2d626c319b1082094118152ee5acc141a714b087b0be134168812fe85cfb9ed3beab9e93866dccb9912b23cc57989)
(br 188
(k 0 0 0x0)
(br 158
(k 9 62 0x791760543d8630be0fc5f8c383d0260345280b6e4abac587902e30c39851142254319361f41c87737620c129af3560fc1a83305e044068bb42e78cec9b3026294cb8bf17208c3a8cf304dc8450c7aba5f42a85107a4e8634c12a4c88f30b2aba7c4f19d33722a4cd58ce189106d86146a9361f43985f03e575019e336a6442096519e0fc4a8812e22e58b57d6906a87b0ba1641281913206c6789508a2043c86708204c5cb1e5943489d0fe1dc3985f03e8d82658f60418f58d099f11322fc5b4c48a530a2044c87b08208c9b57c8d98139e6ecd099f336664b89355fc2e209c0e8131a61144884707a07c37ac6274c0a174265f45484b3ea7c4df9bd3422e4578810c2084d78c73723ccb291b3866249aad6069186ae8a9584db99d32a0b6b3e5acb280f1b62cc3386309e0cc5c88f0de31d5d2366e4ca9912fa2bc48851302294cc9611e6ac8a30c58a50ce28cdf899096ac91b35e63cc69890aa614ba96b2ca2542e8b50348590aa07409a321dc2484509d5643c8730c617cba9dd19b3346a8e791a254c481fcb9046c6f3047982501a468c69990c236c5187f03204c3485d0b28ca190f60540f60dc1982d05209c0f81701a6a8f2b688258f0fe1b4d88730ce17c2a85358cb0aba2a567)
(k 8 36 0x33c5897f2d5029f93c674ce79b534a674af9832ee5644986708e0d581142254368730d218c228410262ea2d4f18231221d43986b0a61441f80131a0d319e26c234bb30c4184300916211c1f83906a0bc0183482939e0941f8a50da1542884f05e0848d35451ada6085f4678a33c673ce49c736a6c4d286330631c588050922644a86b0ce1041c82f02a04c019826d88102cc35ada0321ec328215acbea254066c46996a284cba1d3c674c319b534a5dc4c95901a36c4a841038b922543d85904a1742080d17e1fc2f84d1422644382b574c18014b8607c0981101e0340580185c5d5fc358415d4bd32276409b2d44984706a20c3f8630be1141b82b046cd8d540278cef9d535e34c3799532257c678910e619c298510261ad61)))))))))
(br 141
(k 0 0 0x0)
(br 175
(k 0 0 0x0)
(br 115
(br 156
(k 9 44 0x67cc516e1045c853146284248157ac0deb68a31862844383326aab86131275cda9ad2ea4f42f82b3a66c4a081fc3d82b33263c5a89f0661541b98131a5545980b5fc5188710619c2782f2f20870765dada34cf99b728233c0e2306b6a1f3b25da094067cc079d33625d49e98d302504508611833465d4aa98d2ca45c388191861fc159a633c2685db126dcc78a359c288d16ecb08c18990c217c208d372c05790f06a1842d85704a05d592ae10404acedda6671ca99971e66ac2ee608d30ce36c4b9752ca55c0a89b1021fc3c8690c61241b81105941081b0225f9b930e1ec11807199564b0aee34cc53ce63cd6a1727a5a4a08cf0e206b274aa817022004578632ba55ca98cf1721f41880f0ba16c1c837042054018b121910e05e5f95711e3623043483703258a073927146da6a6b4c796727a43c19727448801564b71a6504bd19d27a18cab94119e1941b83302e0459539621e1146196716a8a4698630b126a3cc1b81b02e0544cc7997e11c2d85907e09c0d45541c8154d4d29832ba5a40de0133a06e2d5c167d0d8bb1a611e03c3196926627c1adfb2c25785785533c11eb386316e02c4d85b05a06d0f314c29410b50c61ec1c8db1822e4438670ca1442282f03a0ba698a310602d3324e8d30c6469a20f60fe878c382180765d0595d1b611cf297917e1fc61b3e4d42e54135655c06a21c4f91e43c0e81b02e03d6509f01601c2589b5dc114f298310211c1c80f32ed396101ac8d1360cc6991e5dc8783763cbd5b408704e0440791e5eab265cbc97517216cab8b114209c018c334d139e33766dcbf8bb13e11c1b81d03605ce19772661dc2b8550a207c1820e40b883022024028910fa0042d97a5b9f9126654c48f319e28c3c8416055b)
(k 9 61 0xbb5d55b06342985109e1341b8015d42fc2984f04e05405867d9b604e497d2e21ed6d146804a9a6a80cf39b535e60cbc9672221e43983906aab955326504e39171e63444c88d0478c55d4699af0e66acc698116e5546a88d0b219909e12c0982f01601cac95504eab8a33927142a9af31a5e44b8db1a623c2c8468350025e45c8a32c223c2a8db0d2b69813ae71c5b9ab34e62cc48770e615c564abaa64e8af22e3cc1c8619b10f2017c029aa1fc278b72ce3cccd8d310e07ce886d07a06d6d56cb5402134209590a60d30a61341f83d0720cc0f81d02e04406adaa99d91469e86300759b2fc5a9812ca43c5c8b710e1f43a83906e05c0a8050ce18c2f85b0b213c248350660bc0981101a004274bb35e6acb09171e633c4f8970e614c5998b1461dc3285515e489b522234426aab98b30a2dc3b8573062e4c09111e63444c8390f21cc2c8532a699856535534c9aba16e27a05e80b7bd3d3544888109e07c1696a5d4098870ee03d5b44a0f56d1863450e9d936e6d4d99a33265e4b88950e614cbb95721e3143486308254c698930e228c64856c5d8c301e33c3083501a5e8d10f670cdb9990b6254c68390f2614b89651666941e9571463244b8730a6a099d1065648c9111b611c0086729ab499506317f0c212c0883d0820840986d0c78bb03eb68b72fe594619171422543084d02a59cfa8210da73cd791116609cc68990e614c209191b6ae84b89d0960e41680743cef9d936a6cc0bd7956956415d56d6d54ccaa7a244aa9b93461c41768788d00267cae8c913e1d4398530a2104082d1b2e5548c8cf1a62d40588f0de1ac0f8130b52ba2844b89111a34c0796156cc795355cc98d115b08f16a5a48c8a102a564618b312e1f43784d04eab9812223444c8790e654c29a6660991))
(br 153
(k 8 41 0x62ada85505a0740675cfb9e93ce764e99b735a25cd39a12f2584ae8c71962844c89510e1fc1c87908e10433ab600ac0786f56c21ace32c11eb3b2e77cd997d072b6a033ee764eb9cb38e6acbc96126a2844c89508e1044daaa76cda9b10ada151520bcc508e0e6d59c732262d149df3866ccd79ad34264cc69853065f4b496110e20c328610a219c2b853026bb99b30244415b3358114224c3a8710ba5a4268d11963243b82f18a2043284105a564aa8c714a25c468870ce4d54d)
(br 154
(k 5 30 0x2b29c8b90460446d8cf0720d40e8d510e1d43382f192764eb9d336e6c4d29852fe5f4a68a113225428841)
(br 166
(k 6 49 0x34c4087308e17c1f83906606403b82368950b216c2184103e04c348b758c6d99a32c3f91714625c498830ee1d42e84d0969e9a330e614be9792aa47c648c51522944f871)
(br 181
(k 6 27 0x1ac0299a2358f2fe59c1fab66d4cc84132e644c39792ee2cc8c8c91522642329e8b70ee0bcc39792ea2bc5497722e34563346654be95523e31452871)
(br 170
(k 7 46 0x1670fa16c1a8cb5b4ac9a10c55dc419ad13e1858f12e47c3985704607cc497916e27c578691961f44c85b08a2543c8770c6104ac9412ea1b61a43e86308a0e41181d01edfada5640b89712a1244988709e10c1386f0f26c4d088359cf39d91421fc1a8e68db05633c319752d232c5784714225c4189508a1e43384106a0555d35a7955b4e4cd919166324bf9712223343a8d5)
(k 9 56 0x39e6a97135e634d69a734a33c12995326614be97527231c5987d0ee4645285d4f42345b83d0720b421861c1b61ec4d84507a2943f87706a1ac2d83b0720942e98a1940e80301f8bf3449d0bf1521a4328032e59f436854e88670c50fa114288470720bc0e85b31cd683f8db13e20c348472d2eaa72684cd87519245c6a9753025f4b891119acd9ef3a26f4dc83b30611c3a83f13e1bc2d85701e00ce798145681cf49ad12e36c498630fa0b4638130fe1dc2e83486d09a0f41693a78cba9952fa594a09390722953d56cbf9af232b69d936a6ccc88990d104b8811961f43384908a0943480563596a10c1c83104a0840c80f00e274638770362dc1e9971e101e6541297907e584ae8cf14a274318c716e044658b90ee6942f84708a36cc50fa16d6d4365d431413a3e764a084135a9c8791aa6dcbe8753365c43f91756c354ad8d308a31c4c87b0f218c2d8472ca0a4c93025fc888cd0ae8468b10e615c5b81f0165fcc9975196134529651b6669e105ab68770ea19c318470cd5a4eb9b10866542087934a7e4f39d936a31c508950260b1122468b70e611c2081f02e02c659a64643f9b33225f4a09391329eac601042e82332e594c515221c418690ce1942882f0c50d21942884705e71d6d0269c9632fa45d5b3361d4b49c336a6b4c097f2e2464888d519a6357703ca7245c888971aa1f43a83144b8690ce09d3958c0db1621bc31a0501e6d4c50d2114ea95d27a21c3286109e0c4118d34e428969336654c097f2e2584888b31063344b8750ceb397919246559))))))))))))
(br 172
(br 119
(br 102
(k 9 53 0x32c438690c66047e8a30d60ec798cf15e27c1997118e2c44a86d0a20bc1486b08e0b56738e3f4518330be094cb9b90c613cc981f086694ce9f32fe5c4438f333680437ebd8a31061fc5f8bd15e0a40386b0c616c2183303eb7a0730e33c4589b5a4e681a5a311620c3586500617c268151875a4b38631fa85cde9b73022bd6b39e654b285084643486709a11c218350660bc0f81d0220356f13e0acaf9e11920fcbb8649fa2cc37827cbb87d08e0cc1197317c086b795f2e62bc628870660bc0f8f2b48cc97765d8b37631c3da133da04d3714a196734cc9952fe5945f8af0fe6e4cd8a313e21c199cf43ce58a716943e7ccf69df1aa2041e83121e03cb7a1742682cf19cb3425fcbb9732da59c4186317e554398b714e294348350660bc0981101a5ec688cf2d632c62aa658426c8780d19227c3782b00606485f0de1541c80b00e4db16c3a154166d46a8d10fe2fc628a11960a17440f26096113a2442782511ab7822d6f6f429812d6f71c28d9f36e344349b9056694f79e30deaa9bb346604ae8f700d022c58d517a2042484707eb797b44e85509a0f3e67c4f69c902632cde8830a62fc6387b01e2deb6a113de75cdd8a53726447b89f0de0acb590f3c6774da9a92c25554d3b60468c10d60c40785b1e661cb083926c4184f16e2bc398690a611c218350660bc0f81101a00d6f09b0430dee28af18a1ecfb9ed37a584aa8812ea3f40186b1e623c8b39684cef9dd3b66ec638130b087b0e61ac9b54d370b308a1ecdb9a734667cb98c50ba5bc4e95d1161cc178f72f63cd674cc31c7b8591662c45786904a15c1e8dcb021bcd99a52c25347e88b0a233d1b)
(br 46
(k 0 0 0x0)
(br 82
(k 2 1 0x1e4c1)
(br 77
(k 8 42 0x3049b8bf1261d437859052037a724f4a99f30166ec8c91104e534c30618ce9b8c92f4c39830f232c5987f0ee1cc1689b9864cd089fd3c6744e79ad3526944e8192fe609790e65349a8cb13224c3f87b0ea17c2c8410522fe614c08172ee5a4b29111322ac3a88b0ee1942b93d07b1562dc3b86504207d3736a27c2cc2cc5088f0de1a42981f4dc8898226e579830e6ae9cb322584d51fa7bc40861043d8b2f62f4b69612aa16c5389912a184219927a4d29811aa60c3986313e7bcda9872fa5c4a691111620c3d8770de14ce72363cc51897)
(br 126
(k 7 61 0x628bf04217c0f86734d059f53e66543986f2ee2043e8650aa0cc579792ea1dc288c140e7bcef99f36e66c318471121fcbf9731265ac5b84d19222c598a319633cb891912e1690365fcc34f4d49a513e19617c2a81b1921f4628b716627c269711021bd5f26660c39d3723629c41861)
(br 156
(k 8 41 0x12c118830ca184138370620444c80f00f17e19c2f84f06607c1c45ec7b2662c4d13c22cc2cce70fa5e9f518e22c79ace0d12ad3726a32c5389f0ee1a61a42483305605c1a65fc911465dc3289337a66c0f8a70be11c1981b2f47b9e12ea15c2a8510a712606f22c0671ac1585759caf85b14e54c23af62a629cab344c093a1263dc4798e1672a64e81f2be1dc3784b0720dc1981702a044009964d45989f0fa0a3314cf16e04b59cbf99732a19cb988b3ce4d4678b710e1dc2981327a7385ecd316e2cc0f80b14e0e45187502e4ccaf8f2618dc82b03a03c588a12da1a43dcaf95321e2c44c83133e19c2983314e4cc6384f03a11cbd26a358b103a06c0b8670661a49a81101e0e4508870a612c2382f04e0540980b00e738cb16e2cc5784cc5389915e28c5088d0e61b42b85509611c0783906e0cc0b815026044c3254f78770c60b46289f0fa33cda91b17e1e4c1)
(k 9 52 0x1ce27c478730ae22c3b85504231d335a4c3422744e59a92f25d4d29772221441bc458693da78cef9d139e72cde9a903e66cbc9612a6324638bf13220c3385727a1542985109e0c40ca6e2745d49b8f710632c518cf17e2343c8730a201462a6a7c4c294d1e624c3f87b0be16414819ea9833c358650b2a99aa78c628af30cfb9ef39269cd29a330e604b88f709a39c5988b33e20c3f8630c21441982d052336b78f722cb4a2742a84d079f73da7c4279db30e0a4f79e338e6fcde9bb36a614bb9752e254c648c717a20c3f86f04e0540980f0d30ea06f62cc32ac29a6e5ec7989709b86f0ae5a48c90f14e21c1687f0ee1cc358670c21441982922cbd9ef3b66ecda89f346604b68f712e24c798830a632cb5a6660cb391b2220c759c2587b2d632c538a313e1dc268e704e18e7ac3a81d3c6764da99d2ca134738b719606c5f83308628c4385f0638175ac599ed3d21dc039e73a66b48781b17e1a42683b23232c438730be5bd5f0de1ace79352e27345395326e619831e61453d574c8881)))))))
(br 121
(k 9 52 0x58c0bb6945087706600c4f89903a1d43085307a9b8832e406f4dc6784f17e2bc3f86306e2445996e3243686b1c316306a82b03a06c05ac62c4218374dd9f1371651aa32c3d99b15e18cb397b5bc679a72ea1bd690b1a6e2adcf342584d30cf9a61b42880700228c6d8a106231c4089f1061bc3384d1aa0dd55026ad2b68d097f18e174d69732da5844f95b2aa32c64a9a09b1621844484d0860f41a83305e04c089aa5dcba9672c260533334f291914e1041a631c4f8590a210c1581d026cf86f44686d0c9df3b6734e19611a22ac1b82703605cdb2f618c2999a794d48772f2464538e7126104579a11961c49a96719e3244c98a5f48f809b07a0840e8da578478530961041f83d05a0ac0f81d0366db3e47c5986f19e814f29dd3b26dcd096116e0543e99732a32c558990ba34ce89991a21ac1ca720b910e1342181b16e00c348670a20056301dd19396664209812f24f47b87f0d61a42783b03234c6a8ab12e1bd372fe134408492f60e74dd35222ae96d29a5545880cd0a60fc2f972ae8d30da1ac26a6eba91f04798a31c598a712e224438830fa1d4328610622c4288bf0ce06c4fa721c405fa72628251460c4538970aa21cc59853025848c9111722c44a8890e2194309ce4f47b8cb18e2cc5589f13220c3b8750ce163574c89772e65848f8b113e5b48c89909a104aa9aa004af2743026a91922225c4987d0e22bca5)
(br 115
(br 97
(br 126
(k 8 40 0x172a99a62bc5187d0261ec2682f2b61dc398db02aebe93a06c0a8110160240b83584302224c5388b03602caf3a2628bb21e2341765e99e2c40f4468870f21dc338650be15c189a6144136699729c86981319d55c3b9924645882f03a04c0798a5bcae8b70e62cc0387b26a29c438770ce1941e83906e0cc1881702a0445d8af11a684c598530228c2d85721e9985982f0566082ec0d87b0be05c048b70ae0e40f9951828950a9df37a6e4b681d16f274d49a72fe2fc598a312e1f4398692e45388b1021353d)
(k 9 52 0x57808b0be4682904e0840c813204ba89a8b30a60fc138da0ccaf0e6714479c304a9ca0334666cab95319e2e44d8990ee16c2b83b0720d40284641481701e489a665cb88db09b1460fc4c8890b20244682846d8b114ef289bafa34c9a9820219426083f03a5dc5389b1021ec2c82965ca68b90c510234428c33c138132bc2d85306a11e698b118265c2b17289c2ec4d833a722292200607c5f2f4888c917ecd98506259cfe9ed3ba75ce89bb36e64cd999d1665dcb98971121cc2883f04a04c358234c556c5b86705e18adf9f30b228c28c4b82b0e622cdb0671163787d06b0932fc3eaba62c698bb03d82b0065ec28a722dc588a30fa19c648a712a134128012bc2d801ee1a6e56cf18b32da59c3361acbd8254e4bbaae64c5d826e9c9190e61542898a324588a712a134128012bd7f0478670b611c178250260045da6ea689b97f2da5dcb384f2a645c2d8b705e04c5d8a3036324578730ce5ed6f08c80d5fc698ad967132584a991716e2cc4b89514e1f43384d05e24c8f1620740d98244427217c5785105619c1e9355ec518810fa1e4268934f416e28c1f8133240fcc115e244388291672ea2dc408a30ce1244d8db15e24c3e87902654d3933e07b0960fc0f80b11619c2682903a04cbd0029e94d2222cd0f0314128950ca144189190b643c5d8972f22c44988910e1f450916cd86b0ce15c098c900d4c50624d41582500a23c878b714625c4485b0a204c07a725348c8b10ae3257b3161772ea6545c85b3155b2221a260a6611e27a1b42d8590a20840e8d332e0a40d9b62bc498796049d))
(br 78
(k 9 51 0xbe9b70c2704179772c225c4988d11219c2f85d17f1e45f99732a4cc598b10fa145391a23f4699d537262cbc8c92de4644a80113910619c328610aa324cb99530a2c46086485b3f53522212606c2f839aae1fc99a1d37260c8898140254ce99b7366654b09972b62c428c3985b07e06c699fa2fe224338b31061f43281b4e42243f8730be074bf4dc5745f8b311a2c45189f1061f43c86712e9e82eeb6868ace20c28a7215b32a574398551a29ca053aa70cc8981132224328d3162cf8b721e5e4a689504a464518c914e27c3385da6e09718a29c5189f1061f4338650629c9fa004b791119517a1cc2ca72628b308e73cd999300627c9b8b71767b4ea9c3342614c09792c229c8785513220c33861062354518890ca3244a82529a464588012de0bf2de1c4c53f488a6630e43c688b713e264498271fac595e19234439869045079392649f13d259c9e98327265c588d132a604dc9612220cf91e699820ab992cf95305e0ecfd2e48705c8f64e43898b00215e7e9972a615c5b86f0fa1dc3989900a1670ca579a6444608a310619c1122043385d09e13412a7254ca68a712a1cc0086f34459c0c9aa4888b)
(k 9 38 0x12a36c6a9827b4bc9ad30a43c4c9810ca1841893d01141b9a66a8812fe1f49c9d93061444c81f1b64f4c29712664446886117e06c678b7106045354ff9f73da794ee9812ea54c888d31a21cc2981d16e29c4b8850fa23c28982ae8b114621c05eae8a310262cbb9712c24cc5f8a713e1f40e8cf2f4648ab979082234c28890ee1cc2881f2b64dc4a86d03a0bd03a02c048053245189510a1cc3685f4ccf49812fa59c8b89927a0e44893911e1a42ceae95736665cca96516e18c2983331656c5881503164d89956c5d87f0e60253d402704d39933065f4ba8c917a2dc4886906acf91718a33e9b96134c608bf0b313e1ccbe97933cfd01620bc0980d314348670c214c188d519214410a6eb49fb35a6a4c386530245c678991124f40b914e1f4279222dc4f88705e06c098931732ed3727a61cba96d22233c64aba6442ba25cd305db0e5f84110a1bc268cf0fe1541981902e04caa97f13e794b48a103a654ceab681cda9b32ba45c6987300611e14c0e95d0e612c2381359c09cb314e6283326297700645c6088909a0fc1e83103add8d116628c4f89911e21c418730de19c3085309604c23a6e14539033e9bb3ab48cf00625c5ccbb8d31822dc0089f11e22c3785105e04c01b329b91704e6290f3660c4598176678d36ed670ca19d67d750cf574b79610e63226644f8d30cebd97908b1722c4c29811821b4ae9672c229c8789f10e2644b8830e619c188031660dabd8a311a22432a661b305a2dc338b10c60056f146654c08932fa27c2f9732663044384f06604c0880d19f56cdb9bb05ec585fa6a5c42b65b4058932c24d43986734c9b9f9382664c897f17e2dc538a313e1a4458710de1ac2784d0920653d3f4af)))
(br 89
(k 0 0 0x0)
(br 123
(k 9 48 0x2be5e9992f21cc2299530e5cc3b8553062ec44961236444588ab1061842b82d03a27c428790c6124138cf0421a61bc408458168830fe1542784707a0bc0c8115a45286357cbd96116359c8d99a05eb92af877086ab869aaa6148f860809b1b4c343e644c398330233c5b8ab0c20255f09a5ea720834e44f86712e1c43786b036064008b38bd87314a27d5f38e19c53851813012ab9d532e444c32f22ac3c825d5f4dc9d0d48730222ac588a510a18ccd53447cbc80b11606c438450221f43b8730b21343042583b03204d5714e4645183f01a4dcc294d0f29a8cd302594b59110fe064418b92c236c638ab0e21542082302e04c0885e87330a36c5d8971061542096e05aae9f533a654c989911611473cdf8930ee1d43983d0226b4e29a9346674ca9852c236c4c88b0aa10c208c284107e2e55d34c11a4e94d0f61dc1985b0b21542082502e0456d13e2d25ecb79973222d2b19e53725845284157d3d3065e4b98d10da174aa9a516255c0970322b89305e0dc0391e0c31a62c4418373661742787f19a84c9b02615d0620b40d811012b496313e50a1f42a7ccf8abe6dc258bf18e1ec3181f18105e0440689733e134c28990261364f9e938e6f4a69833522acc38830c223c1f8570750ae1040d8132e4db96517618c259b666cca9611a2554998af14a9b97723e2ae08d2fc398690b20e41981305e044068010608e2508af30e60d5d14a244db9a9322614aa8b1116174268294d4d5)
(k 8 38 0x9a2fc4788b10e1cc3786d0860ec1c837026ce8358d31960ac5d8a510e19c0d81713e2643a80f0163c82302a2f4fc9db3b26b40696119627c338870660bc158173465f8c72be43ce88314e45a4e890f05e32c5188b09a65c3e9c135a5c4638bb16e5d4b119d304bc8b390f1021dc2d82b03282502e045391aced9712da58c6387b54c8c8511712a645c078a506604c0689705e1dc638bb0e60e4089354f48d82150f08634c5589f11628c3982710613e34cb093d22e31c1e80916e28c5584312a0ec0b8070de184528830369b8bf9d93aa724e39a52c20f4529571760dc168151a631c0d98a57c8d8cf0b195723630c5d8a30fe18d7f1061ec1b81b02e044a71651161ec378630760dc1799659ccd))))))
(br 177
(br 102
(br 143
(k 0 0 0x0)
(br 158
(br 118
(k 7 31 0xc7b022042c82f11a22c4284d0326645c8952a4618cb1762e44284b0920a44684d05e1fd693ea75cdb97505a3f459cc78055c49b861b2e08d0a20a5fd584f4b3664caf86705b48f6bc4d8950a20c41682b03a06c0b86d95f26e2f43e86d62c508b781d0321ec5d5915c4b38539e211a2e44887d0121a43284905e0a40b811584a6aa621e1720342e4a115e29cfd2ce6e45e94d1e62cdd10b4983664a693719e3045c86908204c0880116657cd5)
(br 120
(k 9 41 0x2be5744e80b0ae2442081f11e56c7b84d02612c2381d07e6a41482503235e244234b69812ea2bc6388309a12c0c8170260532cc158111827eaba724de9b936e654b384107a07d0d214c2082d05657c8d2ca124419b70aa04c7e82502231c4087309a065532b60a4cf0760de29c0585709a12c2382903605c9b15a14e6dcd99a533e65cc09692ce56c7b9c718e3045d8af0be1041e82902230cb730632c3085782703e0640b81301633cdc9c9366644c68c715a1f4219e6464878cc81ad8b5941c8015ec4dd81452884129f53e67bce89cd32654c658c711620c3482f19e5bc3384503e0cb06a0c40f81b2f60358121e54c6788d0c211414819022b6a2d3b2665029d3574e496919f16e22c3085106a05c4a86308a02c5d81f2ce4dc3384907646c608430222b4348011862f65b55d19ead81dd62d5d59450969452794e489d00232cb691909a1141cabe2c4d50072468191b4cf3b26ecca91b0264643e80d21e31c288ad0c2354658af16e2754d)
(k 9 35 0x2940788309b14a17c2684b05a07c078070812360145488904a6e42d8672a64795d2b4b08cb1a60d4538618a50361fc30565182244b48730a24d98d2d61a4308350660bc0981101a6bc678c714a1ec2683f07a05c078ad004d8b57d149f53e61cc189cd36e66c5299532631c0f9b30c603c5f89d0f60d4cb92a664664319d10d2794dc9b736a6cccb9953222943d83529a36c67825704d53dc2feca8f72362e46a983162604f599f2d64445f8b514e274468790ce14c1b55d19e5bc37629c0688508e08cf734ca68af12250866d5b36a784d998d0fe1b41f865aa67ccf59d139267cbd96f2c25a4888bf17a2d45789d1222343c85309e0ad6354d59c598534588ad14a2240886909a6a83554d2b61cc17af66cccb9f136e694ba97126e31c4388508e2dc5945943986b0ce104068b71690ce044578951121fc3983d0d60d4199bb2f62ec05ab6469c737a6e42598d01fb065946d83b17b2d2594458b909e1040fb1e4dc269aa2ba1acc68730da07cb484908e06d61366644254dd9b134a5b4ad8cb1222143f84704e07c0c8b700e0154d01d8da104b134cf3)))
(k 9 46 0x17130c6a8b489d0f27041caa6764b79651a62dc5a8af14a0bb01e0a44e9a208f30c6a9af0c21741181107f15e1842e85b01a0d41188f2ecf6847b0676c5e8830622ee6395718254c2442486b04a1a41782b11a20c3085d04e04c43abe76805a409cf2ae3546395317a2a43986f14e10c0a8011863042884d06a04c0685d81310e02620dab04a358d59167bc18e0940990229c60b36768b7122214bf3b21362dc5d9db0b60ac0d81301a02c8b9a6157032af96514e2142883b16e5fcdb9611a2324699b6aa9811622b45fcb28bb10a12c1681d1a22d45788f0fa0bc14b1a2442342d4d56b4fb83f17aaaa233662b48886108a1ad60d611722cac09e30f25a4db85d8c303605c578911061fc2283f664b89a730e5cc598a73dc11e1f43c8af0c2154088c48d507e3244287d0f21bc2e81b022798915555d23215336c578913f42ec0d8170222a65cc4eabe5bc798af3c473c1062f5550b71822f44286b05655c8f44e114dd81b15e1fc6a95d2decf9dd1725c4568f135281cd39873025cc8c9111625855b)))
(br 92
(br 156
(k 9 51 0x1870e645c2c85500e36c5889912222c3b8750be1441381923c5b9a27f4db9932e629c0e81b1960b396a6899e47cfa9b5366604bc97502e4f4598af1361f43c86908e0fcf302e8a987f06604c0696127a4dc0d8175a42fd412a4e89a922e12c1481e6a083d02e044a933c7e8990bd2c22640d8590aa114178192740a4510b62b48f91b16624c4887d13d14e5cc0f4bf15a1448d15e1362ae6787505e0b40c8a71226083f8c10aa1141982302602c0285f19430431eb084717633c568a51121ec2a82f0226d906c795711215c2183103a05cb393d0225a4e49bb3524dc8b8c11320643985105a0a40d80509633caf83f80526cf587d05e3f4cb91f16624c578531226380f8790f61942b8170261b65f9860cdad23c8c317660c5297d17a2cc578991262443e85305a05c0298a5dc4b816705e04c8738e6cc5285b0360340393a31c4c81118a2cc3e91b2f41e42b8552a6314218c30a60c4be82d17a2cc4c88904e0147e87d0ea408408b305a054058014f43143d85506e09c0b815022014009b6304cb1d50ea1cc08805060d69755029d139262cc391b132584a98ad14e2044889d0ea16402855234d13b450836cf89d335a65cc293717e2dc448870ca1842882f04e0be0dc0a8870ee1142083303601c009a26dca093d12e22d5b3666bcc095f22e55ca98c318219c5e8b315a1fcd3026cd306657c798b114e1642b8510826d8d13560dc0b8a50da5cc9b99f32e5fc8d98930a5dc4084309b20c8f8c317e2cc578971262444687d0f214cf7)
(k 9 50 0xed11a2142984b55c7e87bad22bcae857416aaea0502a794ec8ad0221dcdd9b33560fcb38bd14a114098db354f736e17ead99516605a8790ca10cc28f91962b45f88b19e1f4b29371b62643b8950820f4029aaae9952fa5d4b891114a204348473cca990f1623f40c705607c0680700a6d8532a418e23c0589b1262242985b0f61cce9855082014a956ce89a92c22548d8b315e2640c8971221944687905e32c18b57c598a103a1444d8270261ec2a8070f20ec1598666c4c87f0c27e8a72a63cc6a9da9e91716714216c1e81b01233c3d88f0fa1e42c85502fd613265b40fb2e60c5d8ad0866e4b59531e625436cc740a7b4be9893b42a4cb43a764b28c91662bc4b8930ee1d4208530960b42dc5e8b30ce2b44b87f08223cd32ee43c2882f0225844d8930fa1ec2c81702a04c418732e22840bac486710cb985f9f232c5a9521e4489ed3ca34c5b8f74527649b8970ee1442582f05a0446a9952ca45c6488500eca91aa2dc3a8690a2094e086d59c9e8773cd0ead26a458899052a091f))
(br 120
(k 9 57 0x58829ccf12e23c3b8750da10c1d82915a1e91662644485304a0640980f2a4d10222dcb29170f626c0c4d30204ed32c699732e2594ab91b0ea1a40f8b31e4e59c73524dc5282da5a8a704a21c0388f0d212c238410526782d43388d1a62944c88f0e61b42a84b0660a4cf0472ccfd3ee6ccbb93719231c5d8b70f21d41d8ad13a1ec4d8971265881bcd116205c5a87d19e7ba825746281b4871a27ace59c734a6544c9850d2574ad8c50960740680b2fe5ecb293718e29c5280706999e1a4628ad14a2744d8971261ec3c8750ca0ecb111b09210c178113dd3902cb9e0fc1982102603c4980331a71cc98f737284cd999f32e604ba95b2a623c328292d4508470820870263dc3687100617c508890ca0840c96a54a113225345d84505a01c5381b41280f23654c098072a4b58bb09623c2882d3b4cf3561e43a83b0379fa5697b26e4645b89d12e1ec614a981f0320440586596f13225c3a86707e02d5d0a10c5029d31da18b6bc3b851132154bd9531ee3b4488750061942f83d086104148071425a456abe2ec2844515b2a63045d8510760a40f8191962b43e8410028c9413542ca7dcfa9e53b2734e491b3726d4d989d04e54ccb995196284c896929a4647684d0522fe32c4c8a10ea1041eb0a2decc9aa7c4dd9a52fa5d4a090f10e11c408a92e24e4368a71fa4d84d8a10e61341982103a06c0b8b335e6ec878cf08259c579192821b4769f134a5f4ba971272204548471fa29cc705384b066044fd166284448234fd2a4a68c7176194b10534ad91926e54c7b8c1112094108012ba5099907e0ec5d9aa1b4b697100a594238191fa5d4a09391521bc2884103e07458a253b218111a4e48c8bb15e07c4c8930520848f08f1b5069eb3b26eccd9531521c42d84b05a06c0b8f70b78de3dcae807096b385b9425681dd6f11e164a734d3d)
(br 109
(k 9 43 0x181062224398470820ac13819016014124439410351b4bf2da53459c9e88906e534a09712a64442a83500eb48388a50ea1cc2c8570aa1341983706205c3d8be548513b4d48d5182764c99652ba0bc8c8d319631c5d8b71622643b85b0362ca1cc3283f0660bc158130766346a99f31246c3c8351a24e45d9730d53b4c08cb18a2c4249692ae0d6a994d57c0c516c368670be1640b89b0f61dc3583b066054a703e02c1823b58b2d246c3d8d10f219c0f8c52aa54cc097909209d3dd3757c5559f3f678ccd96728209cad854801c16801314be8272be9c867056092aa84735e5c4269670cb952a09852362c4328d11a66046a93d3525948c8cb16e5f9f208621d0f22e32431c0c8d30ea134d59a934a634c491b2321cc059a72f61950a21342486b03e05406a8223cd5a2d4526a4d39893025ecb28111a63143a83d0c52f6324cc97302e65c249812ea2642683f32aad97e5745b87708a3121dc2a85108a0ad7f30a16caf81b2a63043e82786737666c9c89518e29c3d85908a07ca0a7a16e07c4782f2ae2f4228c12a63143788743cfd)
(k 9 64 0xd612e1b40985957cb3a7a2bc5d96b2c2604b987b23e44431215c0f8950a20cd392de5f48886d0912a4db83b56c2b4a989311e0fc5d8910e6ab85f8790926555531a2ce2750ba013b65cce89cb3926a4cb96b2f214cd299b0b607cc69612ae554a983f2e22242c85709a0e41b81902a15243c5f96705e01c14a154a922c278569766a42884b05a1421442583705a0940e81300e488cb33c4785f87134a46c2d8bb2ea23c3d8730ae0653919926c4ba8206a2ec4d88f0760b43d897314bd8c70650125392a5049c13665845e86505a57c878a702632c348452fc8d8c709a272054d286917a1941695f14e1341092a304d79a931a614b896f2d6444d10cb0aa0cc088a13245054d05f83b5741825a44c8cf0aa31c198110ee1cc178130f6284dc83503a2fc5d83f06e7b8a508a07c4e88f116af9952ce54cad94d39e6dcd29912f2124bb9892e655caa91f1a232c648c50da6a8b481d0260241427b89d0da0d53d166344d999730255cf99f139e6dccd9912c25f4bb9732b654ca093918a2a44788b10e20439809d0020c49b5ecf71a2204398c515221c459d30265f9992e23245b8a708e5d5370c5a7a2fc3c84907a0d439af6614b78652da584688ad05e2bc4584502601c4e8931121ec2f85909607c0e95d332654bb97313255cd52a62ecb39413e273cc895b3025f4b891f23621c238cb14e3144097513d4e4549f24648b8b1)))))
(br 76
(k 0 0 0x0)
(br 192
(k 9 74 0x6d9852ea224b289f13a0744885955717f0820543697d122b39613565d4b48af0ed16a65cb98b713e1c58927a46d3935e69c888d52ba5c4bc80a2ad9da89d0a9f33da6ccd49a714a65cc999131a5fcbe97313a5848d9171ee15c1a8cf16a2cc4982b21e2455f0cb1aa31c4786d1661645389f13a26c488870f60ac0f9e22ac77815a788bd11e21c3d8770da10c20ace1aa1d4369de814f491107e734c48fd1720f476a0b3ee72ce39b93566a4d299b3225f4b29611962c4548a714a27c1481f5ac9980e233c6581f18e24daf14a2a4268370b13c41b6608f13b45185f0cb1b631c4f877062354354248153e476b3a18e59812cad0d53225d4b588b0a61d49c8f90022c4438a319e0343983506604c5f933674599ee0db1943b43686b06a06c0b8f289cf69a918e34c4b8930be1642a8d5436814f899d32628cb896f2ba2cc5889109a1241dcb52fa45d1f55cf59ad35662cc49852f23bc5b8af1560bd3502ae9a85916e2ac3b80d354af9171da34c088a712e0f41b83515221c678cb16623c36853052788b121e844f49a934e594b08af2b647c8d91117e2f49e8751b6a686242a85102203405ad26ecd49a12f61fcb58c322e2d47989d013a2244183d14a1542985f05202e2311613c4384304e11c01bc25782b17a1bc0e8690b60ec1c82502261cc182114677a253da2d62ac4889b0fe1cc058c364420c248213dc5d8ad0513cc35621c2e85b07a0a41281300a369e29996939e45c6d8d319e19d4d2322d25d445ace5c41da1645889d0d21b45c8bd152ada360cf10e20c3083d03e8d8ef1b62e43e8b51662ac5387f07eb29a73266341673c4658bb0ae30c4180d16e7a4e486117e2f45c96906286d0486b39e304e59c735661c4f84306666ccc90f1360fc0758331236cfc91707f3cc5ec8d8cf1822f4399830a20bcef18b734889aa814d49752e25847e8a71461b55d2ae57c8f99ab69d73a66dcda9b132a2844a819)
(br 87
(br 219
(k 0 0 0x0)
(br 97
(k 9 55 0x15d14a27c2ca7a5d4df99d2f25cc8f849162314368210468b50fa1541f8210f20042c8430661156716717e23c3981f3b4c511a1f42882f03a33c3d93d14622c438651a63044b85f04e23c339ce7b44f865a3e72d3956d039f335e64cc697f22243c158031de2ac7b8c91660bd0b395aa0887196ad8c13323545f8ed40e7ccc998d2fe5dc8f91121e334018f71662ac4f82b1deb486386b0e61b4478711169985747b8cb0da9e8bb0ca6e4d59a934a674548a5052004cc9952fa5e44f81f2ee5cc8f90f1a2324628b10920856b09c9171aa3245289756d350cfa72734e59c52fa5c4b593523e4648b91119a3245e89f09a0946aaca2724f47b8c70da3bc698cd1922cc5582b006b09b332229c0a93b46287b1a61ccbd8c716e3bccaace72ce19af3425c4b796b2323dc6a8cd19229c2682501dc1682303676ae60cd62cbd8c13da77cde95d18e64c648b50fa1e43880b87705a5d43a8bd18e56c878b50e61c437ad639cb8ace02ca72304448b71762a45284518973cbf97159d068b51162fcca811a12c1f84706603403aceb58bb6350f9cd38e6acd281f2e627d9f1673dce597914e5bd3316f0aa324538a51822ec5487d05604535222aa8b7807ac5ace7bcbfa1f4167cce69c734a644b095522e43c738c514e27cb981f356b491f2221d54d5b46bc5289f0560a40e8171769ba2b)
(k 9 52 0x5b8bd22243c638bb15a22c3584f03205c0983c4690622d43584f092054028bd0090b20fc1b8171e4608b7354ea97510213435626c4386504a1cc46a6e2f4539bf31a28c3197304607c5d9f53d6724e29a110e32c1396740223c4598b1e6b48c6ad617a5d416ade13621d0f3b42a4d13da6f4ae91916e2d40fe999ee21432c0795bc4f87f0e604c3597f10e99a2b36a6c4878d11420ad8b0f359d079d700d610c1782b02e02c018f6d589b13e9b9bf232294878232fe3cc478271b109e0a4058071e6884ff9932fe5ccb89191ee3044a8475bce59c317e29cb3af6182344628a702e2143e8bd0f25c44f88110e5d56b3d674c339de664b291b1a633d55005900a00c7b13e11c039de344628ab2e2224378675ec5d8b514e2743e83105e07d55584d48fd16208d4f4789ed3925acae91916e2d45889d0fe0f10b20445c8b716a2c45288b0261fc00a7a6a8d31fa6a4569652221b42dccc8c4bc20050aa05352654b896522232c5289f0fa799cb35a5cc688c918a0840bcae813232314688b716a2944287f0da21d33456834ec9d73a66c4bf8a112a0b55b0354438513b4b08cf17a2dc428b115a19c4686d1ee464698999de3c5692b6444538a513aa691f)))
(br 82
(br 80
(k 0 0 0x0)
(br 219
(k 0 0 0x0)
(br 155
(k 0 0 0x0)
(br 74
(k 0 0 0x0)
(br 216
(k 0 0 0x0)
(br 218
(k 0 0 0x0)
(br 233
(k 0 0 0x0)
(br 235
(k 0 0 0x0)
(br 236
(k 0 0 0x0)
(br 182
(br 166
(k 3 5 0x214cd0fe1c42e967)
(br 97
(k 9 48 0x5e87914e24c4888f11a224408750de17c2c8110c10c68a30f20bc0d81159ccd16a26cb79772e236c0b8f92ca47c3a85305aaa8cf16257cd497d22e2661ec188790d214cf10cd56ce29852223f45c8ad019a3b5068970fa1b4339ef01a4e84f05a0558d6ac1d97f33628c2886d052304568a711612c4b88f0fa1dc3382d5d4179e738e6145c8750ba99a2dc588ab11e22c3e8770ea12c1c8113f5049c90d793e2d8c91261c41341c83705e06c0880d00222c6887102a19cf12f218a07cd526a9991f22e3e45a8549b6a99a708d0ca33c638bd13e25c3a84d3220445a8b389f12e1544888d07a2040babe24d3d0db16a2cc5897d13e24c3691746c3544787b1b63443a8c712e24c0b8a9a1e2cc5389f11aa084b8a711e034589ab34e634c59890be0bc9e8ad18e28c4f85128207528c2c84507e074068a700a1a25f8b3a7a69c628c71760e0aaa28c4b83159c47caf85103a3443982b02a1acca8ad0662fe1442083d06e074029fa834fc9f73e6754e880931a2241caae56ca09b67698526a2dc2744583f06e0cd573a21dcd98153562c4d398d316624ba8b70be0e4178171d1554a093d23631c4486703a26c328aaabe0d6609b665c5e89116614e6898522e24cf915b0e60fc1b82d03e55c068b317e678358a73dc146ad97b2ee5fcbe97526645c5b8ab14e0ac4d90f0f22eca09e22d539)
(k 8 67 0x10e36c5689f0d997700aea96b3d2724e299f31632c5b8650b6134088092e23cd009bd352674bf97317629c3685109e0bc148150c89da2f4b788b54d0ba0f3f67e4fa9bf0b6674ca87f0e6014059774327c4f69eb33e14ccb86d16e3cc598c497b2de2148887300a3242d8b359c53baa885008093520e4fe9ef3062ecbf973182ba8911ee2d46ecb397f2f620c348510720dc19807182214de99f0225c45b9832e63dc5a8a70da1742d84d1e6689e72321da1b4fd1622b46aa6645c0d64789b0068d96534661c0c73b5992aa134179191a23245b8b51623f45687f0da1746dab617a2244888d1021555f0a98bd10a134ed55c7891f)))
(k 0 0 0x0)))))))))))
(br 102
(br 143
(k 0 0 0x0)
(br 182
(br 153
(br 169
(k 9 36 0x2ca9a0c4078731e23f46882b18a2e4468490660a42344785b0a612c2783305609c0b80f0163c97f11210c0898b204b88c90bb9e10fa6a4c696b2c2044278395d44780517a28c12a233d2724e28d131c11e274810ca144b384f07e0f41d8370520840f80b11a0045544a3040a82480d00e5d4278850c603c2881501600c5ac4285706608c0a81317cb89611fa3240d47929a32c3d84b056044aba1b1ac56dcb09f3ce76ce39c32c26bcd69712d62442d83f0420dc0e81302262c3c82a9fa136608150861ec2c8c711e619da4645a8b105b835036054639e22b4b09552324443183b17e2f45c8b511e6a8788810f23143e85108a10aae83f80f18e2ce0446389f10614d0f0661962758f2de72d750ed0fa1e41584f1920f45e8a910214c2a57541e72c3696129a13ac889f3de6a4310a90659191fa1fc258ad18a1cc2197b16227c29829755750f23546886d0722a97106fcc310e1f43184b0660445ba1e5bc019fb13e76cb896718a72c659826acef)
(k 9 51 0x1bd5bcc38c51621bc368650820f4c49dd3b66ecdc86106a5a47b8bdad60bf1121b42483303205c0a81300e2dcd131e5340b97b32260c5a88f0920dc4183d04604c058a92fc6386310e214268190fe1ec2d84b052044f732a5d4b891921e3043e89b1922cc538574ba87b0e61842197b1062040aade3dc638c51861fcb58d6b125c4d999529a2de3dc628f304eb48ba87904a3543055d1830a61041381f0fe1ed690e62d6bd97159cef554888306b399513e1cc0696f29a1f4408c51361e419aaa2eab49e73ba734e59a53565cc8888508a61c17a22cc894d1021340aaaa5d46383281502201c60ace7248888508a61cbd89b4227758f37a30e114689e22e626da309b1021fc3c8516b4b88d53b45cd610c91061a4f79ed3d6794ed9952e65ac588890261fc39851092114128610ed0fe1b55556c31e12cc98d5166aa86f2e62ec4287308a02cd1a1d3da774e59c73822d44186d2ba2b4b8961232444588a70a73c5573525dc7e8b9))
(k 9 55 0x1e42f85b0ae03c0581e21b41e8371de2e4448850a6075a3196d58db0be15c2088c98f3ee64cc68850ae61c698b716a17c588f11aa18d8b43a0853b51742ab49cf3966bcd497122219e11516a193d6734e498930643c638b510632c3c81917a1870c6c59d50f66a4c18c70920d41f4b335e43c658db1066a9e917e21432cef1023f48baba1b601c778a913a26c368631fa17c1e82903a195751690db2f62c4069d563d0da1940a744d497119e0cc088ad0ed16a354678631723ee36c2781d02e32c2984d22e15c7e9e138230c1a8b703628c3f8790e616c05aba70c5e98762cba911079b161a4588a91462043c83d1da7bcf697b352464ba91117a2156f32a17a31c0585b05e06c088cf1a62343f8bb16e2d44187b0f20d45f8ad13a244368491e203d0f42a5355b2ca2ea30cc486d2ca584a68c717e2f44e88346c0f23545f86503a779712220fc1b81b02a61c638ad16a2ac3f8630e617cc59751a62ec40abe32c1af0861041f83301aaf8d2788fd236ae9bd1720ec799f13da6e4cb995322584bd96529a45c588a907a3b56b37629c3c4b89612b62d463c2982f0be3c4638b515a1846a9f12c23f440aba36c888b90c5aea23c329da65ca691716235e26c438b514656d1b17ea9864c5886d0c215426854b1a1da3543083f2ea244d984d16a2245cb12b4a053a26bcb59111e62741880c26a89d0627b9832b645c8885189d3ccba8c4a322d26d90f102015684f11faae8618891021540884d04a2f45d8851b637a56cfcad25d4ea9b36645ad7b32a1c1624cb90f16e0dc5188107a3c46087f0fa044c6a1b42a84d079ed1fa18c7697517a214f49870ce6ccca9a31565ecc18b11521e56f0cb15a28c4283d1021b46d97f17e3bc588a946cb286d8ed196a983cc76a1942a5fd089d530e3c442879022b4a9a5c567))
(k 8 52 0x17eb49da5bc13308e1145e8652ac793326245186f0aa044ed98316200c4f8890d2114c38ba9713d230c5e869166094d8953306114ed18f774d39111722b57b03e0fec583d8c30be0d41281f0262f4029763447045e89f11207c2e81d31a064a997f2e64cc888b900a2ccc88ad35406903e06c0780d00eba8d10a20bcd8aaa3383bd753062c40fac20763bc0f98b3f426cf12cab4a053a273cd68b54dc1daba8d511a214ce99531a5bcb296116a3445b8a30b615c129e66a44e85c4c497f2de3c46882530e768d517a2dc5a8b113a21c18a1e2eaaf99b0ba81d2e2bd9db3ae094dd97f37e7ec449533e627ce98ab1763f4c38ad2e645c408671e229c999a13065acb396522243c658b957431c6196f22e2e4548131fa1ac1e83b0662fc5e8870ce13caa9d936e66ccc9832d659cb295f2324445d8b108ead95734646c7b863)))
(br 153
(k 9 69 0x1462fc2a8132a64645484507202c6081714e6b4d29712d21dc3484b06e0cd5503e0540880715a011567274aba0f41a82cfc9e138e6b4ea9ab4e4d49a532a5ec4f89b2ee5843c8b915a0bba725fab672cd787d2de134b59751394d4c29110d12fe4d43885909e10c1781554cb89da2dc628c70659da2e45b8a70e213c149925340ef0a20dc0aaa65bcbd8c717613c1995b3fa72cae9c33566a4d297d2e66889f29a4d45989b0fa074f11622de2ce5f9e33726ac599fa5e45a8288450262f45c8071662b44989111a03c359621a44e83d0b20b40a98a8650a9fb3b671cd098d30a5c4ae9552223b4088c116e29c4487b0ca0fc1c88705e28ce18588de5cc3385b0ae0dc0e81b2322ce7bced9ad07e5d4b88571da1d4199392c24d47e8b70263044986f08677a1b3766acbb81704587b0ea0c40e85f08a10c1f83d06e0840a8073443383502603d0f32a2ec2c43b9920274c5232444498072f22244386503acd9163bc3c83719208c598730ae05428c5983706608c0e8070f2bd9e73b66ecb394d1722dc5381301e5f9ce033278aa60c45f8b30ae3c96f3125ec8883305e0756726a5ccb094d1a22f45d8b903e27c2189b16a6a8304d5993022aa9a532e134ea8151e25a4b094d2fa464548a71461ec1e82189f0fa1e43a83126a12c1c891182044569611361bc038a73bc9c8c732a614ba9712222e4598b110e1dcf7)
(br 158
(k 9 48 0x7636d5d3e278ced9c134a68c658c717e21ccf9912ca5f4a69412d22ec1981aa1b4588a91461a42d82d03633c4084506a074659e21e25d4408392a63b40d81314645c3d8f917a2dc5d84503a5344e83706a2fce756d0aa133e66ccc998d2ca444878ef15629c15901b5e644bfade0ceb59391ee2cc1aa5a4ad93917a3e4548810ea16c2581b02a32dc14325c4588db30a18225c4988b03e698598c116a2ac488891021f4268450720740dbee88ccb9653262e47b84116907b90f11e0dc1a8b3354698750aeae9e92c22e41640a81336cb295b2722047e82899103a624be9712d6594b08b11120a49c88f2b654c9a8cb17a0d4598150f2244409f21825aca994d26a24c2c8151aa76b16196ba872cf118e1d45e8bf1fa3e45c83d06620469c0589f0da0dcb79de36daf22eaf879cba87b0de1ac2f80718b2cd693e6744d79ad22e1dc0e85a9b90ee6cc879970525d48b8431ce2c4368a914621c1e8810423f476b1209acd86ab325bd0782dc1a80d01601d890e23544989109e12c0a88d2ba73c0e9111822d43e8791e2ad85a8870f61642a90f1ee2cc488ef1562343782b3047b82f17a054638bf1762dc5a88113a1d44b89311e1ec3c8770e6194188291a61b42c83717256c1f868c6536cf991757cd9821d6911a64cd999922e7944887d0ca3dc598f10f23bda70ed16a2342ab369c8658d51b61641081718e0543384b17aa097b0e73761a47b8b31de3b57d0f72321a41f83d1e2204368651f2b59950f722e31c598b102e7551b0db2be134878f705664cbf96b122354a09192223bc598ab5943c46d8bf03a2743d87517aa68b791922e3e4778b71621dc5eaa65c567)
(br 136
(k 0 0 0x0)
(br 166
(k 6 57 0x369160a4098ab0ee03c3d9bb06a324638570fa0543c85919636c5b8530a2b480d1aa3dd16a0f3a26bd6735a0754113a46ce595b39e6fcd497334a644c297f23227cbd96b2ca584af9572aa3143a845)
(br 179
(k 9 48 0x2045f8b90d219c458349b619622c5cafa7cce899355cbaa727acd69a7316624c297716e0bc3142286647e8451825d42db3e854f19d11976fd0da193162dc179ce1b919e234248450425e5393b419cab95f2ea2a4219e25ecbe91756cd09952d63bc5584d0cf54cd78c92de35432c3585303662c3384b13904e0346885b8f102232c778ab21c2a4788fd1aa2d4d306d8650a60f410aa63386590f02e47c468f918e2ac3383d1de0144486d0a6144248931aa2d4793e65d5412ee1a621d5f1823dc59957332644c697f2f6b4843a363123c508a0f3e62dcf79ed3d264cc697f2f63045e87d0f257c8f91b22e43c7b8ef1662ac15aba0bf1661dc0e8730da15c298bb04a0440685133c5f88f0920840682d1de57cae9411160548d8970e61b4238171b30ee1cc1f80d2ae0548d8bb12e505d12ca2ccd118e0ea0940e8130222fa0740b8593b45987b0ee034cb0f236cf683bca30f236c5d8970e2628c59a62dc2f4598ab1262443e8513e48b88784e98a33c3e8351de2ec599ce1465a8599ee9c9af342654b796b2a63546484d554b8919)
(br 154
(k 9 34 0xc98c916a244398b31022ec628bf1ab13e24c4087b0be164248b5042a98f12ea7ecf19a332a6148b8b106d88d1021f42d84902e5dd390ce57cbe97123245c6a8c92a6ad836c8b88d0b21247b8d31762cc5589111eaeaf60bf5556b0ba9992be29cb998d04247c468591a631c5e87b0e25ed531760456f0cdade24caf9772f65acb28d5152244468bf0224e4f19a333e65cbe9711962ec5983343c7b1722240b87d0ee1642684106e054088aa81e87d03a1e45989311e0a5753d279ced3da714e09a93265dcb896523245c4085f07e67500aea1ec058a30a366513a033d279cf19c538264cb89650d20443242984106e0d41882503604c089b6644aa85f0b27397d1222342fc0545489f03a26c3988902e194aa89707a04c5fc1b83303605c088010ce01c0294e56c27c1f83d03605409a3e6d8c7166124122054088053b45699633c6987d4e42aa739712b6464cf91f22e2cc4888d0be19228c4f8970e25f8cf2d61655d1aa18239208a60a1941a824f29c332e5841f873026044069aa5ac678bf3ee644269752320d4598a914e21c519953dc2045189f0ee1c4338490722a41b83302e054088cf0cb88f0d2124229a107e0dc1081d01aba9da0fa6a8c53c557)
(k 9 75 0x6642a99d3c2704638511820cc0b8011525e4399a3012cc9f73b6754e89c5072634b48b91622243a81d2be6d8d30be33c5a8931221990d66d8cf11e1d4398690be04ce741a65c598ccb2232e2245987116228c138b90f61dc2a845022594bfaf617d2d222c2d84704e47c518890e61441c8091626d8cf1722d44885f2ca67c638b313e24d170a33c43e82a45e83f06e04da311a3e43585f0921f4f755c23e22c4387d0ce1942f82903a02d57584ba91b4e4f59af35a6acd39a1316624c296f1de354648b71561341788d8f916236c6a8d113e25c4988d23e1775d56954c18228c4482ec4e87711a1ac2f83718eaf9da884f19d13326ec3e85faee6145a8d312218a738f14e4bd91b3425f46a8c909a45c33c688bd1722a44e83f0720840e8071da3546387b0e61bc3385f0b60f56f05f8b116a33c5489711e1f43685b01ecfaae54d5b06d8fd0be15c2483757c738cf16a2442c8270fa06297ebbab67acb091b21e3bc598ab14eae80bf1360fc119730ea09c2a81155c55cdb08a6ac0995d3125a429835066054698c10ee0bce72ea5045b89f0f22a48f8cb18e2cc5045f55705e7687d31646c5595f1de0bd57c3c8730a20bc5f8b716628c4f87d0ee2ac678553dd3935e5bc2695334235464aaa5acb8919)))))))))))))))))))))
(vacT 131)))
(vacT 129))

end OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H1_R1_H3

open OMA.P_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H1_R1_H3 in
theorem OMA.solution : OMA.R_Green14_W_3_17_R1_H2_R2_H4_R1_H4_R1_H1_R1.H3 := by
  intro c hl hr h0 h1 h2 h3 hne hav
  exact useF (by decide) closedF6 (by simp [h1, h2, h3]) hl (hl.trans hr.symm) h0 hne (not_goal hav)
