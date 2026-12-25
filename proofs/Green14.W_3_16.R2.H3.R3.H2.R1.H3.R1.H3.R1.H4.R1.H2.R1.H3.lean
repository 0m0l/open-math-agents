import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H3.R1.H4.R1.H2.R1.H3` (i=4, w=3, extras=[(128, False), (129, False), (130, False), (131, False), (132, False), (133, True)]).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3

variable {e : Nat}

/-- Colourings (true = red) on the cells below 238 whose cells below `e` agree with their mirrors. -/
def Sym (e N : Nat) (c : Nat → Bool) : Prop :=
  N = 238 ∧ e ≤ 119 ∧ ∀ x, x < e → c x = c (237 - x)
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
/-- The cells below `e` and their mirrors. -/
def maskE (e : Nat) : Nat :=
  Nat.lor (Nat.land (low e) (low 238)) (Nat.land (Nat.shiftLeft (low e) (238 - e)) (low 238))
lemma maskE_lt : maskE e < 2 ^ 560 :=
  Nat.or_lt_two_pow (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
    (lt_of_le_of_lt Nat.and_le_right (low_lt_512 (by decide)))
lemma maskE_bit {x : Nat} (h : Bit (maskE e) x) : x < e ∨ (238 - e ≤ x ∧ x < 238) := by
  rcases bit_or.mp h with h | h
  · exact Or.inl (bit_low.mp (bit_and.mp h).1)
  · obtain ⟨h1, h2⟩ := bit_and.mp h
    exact Or.inr ⟨(bit_up.mp h1).1, bit_low.mp h2⟩
/-- Add the mirror images of all marked cells selected by `F`. -/
def foldM (g F m : Nat) : Nat :=
  Nat.lor m (Nat.land (Nat.shiftRight (rev g m) 18) F)
lemma foldM_fact {N g j m : Nat} {c : Nat → Bool} {v : Bool} (hj : j < 2 ^ g)
    (hs : Sym e N c) (hf : Fact N c v j m) :
    Fact N c v j (foldM g (tiles g (maskE e)) m) := by
  obtain ⟨rfl, he, hs⟩ := hs
  intro x hx h
  rcases bit_or.mp h with h | h
  · exact hf x hx h
  · obtain ⟨hr, hF⟩ := bit_and.mp h
    have hr' : AtBit j (rev g m) (x + 18) := by
      simpa [AtBit, Nat.add_assoc] using bit_down.mp hr
    have h1 := rev_at hj (by omega) hr'
    rw [show 255 - (x + 18) = 237 - x by omega] at h1
    have hc := hf (237 - x) (by omega) h1
    rcases maskE_bit ((tile_bit g maskE_lt hj (by omega)).mp hF) with h2 | ⟨h2, _⟩
    · rw [hs x h2]
      exact hc
    · have h3 := hs (237 - x) (by omega)
      rw [show 237 - (237 - x) = x by omega] at h3
      rw [← h3]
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



private lemma bool_ne_eq_not {x y : Bool} (h : x ≠ y) : y = !x := by
  cases x <;> cases y <;> simp_all

private theorem use_word {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (havoid : ∀ (b : Bool) (a d : Fin 238), 0 < d.val →
      a.val + (if b then 2 else 15) * d.val < 238 →
      ¬ ∀ t ≤ (if b then 2 else 15), c (a.val + t * d.val) = b)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · have ha : a < 238 := by
        cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at hbd <;> omega
      have hd238 : d < 238 := by
        cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at hbd <;> omega
      exact havoid b ⟨a, ha⟩ ⟨d, hd238⟩ hd hbd fun t ht =>
        hap ⟨t, by cases b <;> simp only [if_true, Bool.false_eq_true, if_false] at ht <;> omega⟩ ht
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)

private lemma k_H3_0 : ClosedState 0 238 (0x203100c100100000000000000000000000, 0x1fc8070000000000000000000000000000) := k 7 12 0x25e9d93303597a9382a8a8851a964fd1f0a390e95aaa0a32b4ac8214a3037ab64c56307f06b13aad8518ab47cad00babaa924c4a527d271492b24c523127098946564874ad2d00f32ad6725e43a3e022c872ac244a347c3f02646b49c264aca3e0995452d16c264878248b521c978d29a8938a6aae03aa62939232f410aa8842ab2083215314b50d
private lemma k_H3_1 : ClosedState 0 238 (0x203100c000100000000000000000000000, 0x1fc8070100000000000000000000000000) := k 9 15 0x97028c8b53429d551d42ec4cd2b02d946939114d40b11244294e0b6242bb9462424b816c8707f0652c4970438b1124a702388f3cca318c25ca929428c1ac4d455d2d25c4c424e3186d4b4a74ac25d1126451c4455501a535242939113ccb70a8a1e47c47d210b752c2221554856114c4442aa4b87513127d2112d4349b0b111125a5381549b04910a5388892d0b11048759c16a14ebf8538f62c826952aba56ac8998286d590e167445512669581323e94144407e16d514d51f1110a9a3e445551554d52153c176978869350d32ce564874ac4bd0f0c09422aa4fcaba5a90a8a096896ab22e81bc3d89f1743cc6b4842249a9624b89684788516aac88788fa7e23c54c0a912c2c88a2d49711e2685b4d4874eccf04ad0f0764296510f14924e25e958d609e25e5194ea280ab1ac5395a8f88784b89fa8e2952f4ad550b989fa562b413e2dccf162a7aaa0ba2dc14c5e5610614ac6b03091653a8a90847c9594b28c90820d492e60ab5e4594a695156c31e51a625682aca316295a4e12b1940ca4f92b1ac484cf514282cf895a8e9da5a25a0a312f1ac67a8a16905d544a349d2b0438eaa7a1a12b4b414c21e2084b47d1ed2b5544842ac25c4c99e0aa58aaa0ea86a9e8897a06327c06327d272224d8444a18c64580da9694304d0d654ca19163188f809c4d88b1d45d94a16a4f8b756447c43493936b390e13e13e9684389f8090c60ea678b750c4b55526c09daf2ba8aa3d806111d536345e4244294488a626c750c24382dc2f5c750c6b22d2107517a2dc2f450ac60fa1ec4448faa21885e85e84c8bd07c7505b08951c9f04394a5da5a04c45321c2b82f53109f4ec3523e3a89091f24e5148907529c8b28cc7
private lemma k_H3_2 : ClosedState 0 238 (0x200000203100c000000400000000000000000000, 0x1fc8070000100000000000000000000000) := k 7 12 0x4a49a93e2ac0930f4a335421c4889485fd2124e969552b40e64396a13614611626d872b4142569566c825a9482d90251894952146558484872d48931c22c4f84b43916a5184a8ad2ac17c5a84456728e4f88892934c5592611f21eba899a52444444146798146c3b2287a4210e25d295742aa9492711124eb98a0a56968ea5e8b1
private lemma k_H3_3 : ClosedState 0 238 (0x203100c000000400000000000000000000, 0x2000001fc8070000100000000000000000000000) := k 9 15 0x9480ee41a52252484d32dc0ba0aba924a8a14d52300d467146ba821c21cf350caaaee030a7e21aae90808b184a1175290552424ac4bd2934c25696812f18c45b52448438e2949aa5d8a08bc94948c4bc22c22c952ba0984fd5517350c93028c5d2541064287d2a40fab08d26c8a748425c53d2104983e8ba28d9d1494b52f053c832561ea869485052f05183b883126388a95e4a4a5a0612ed2b434bd12308691227d2d0aca1a21a9692921c15721e5da8625250c9faaa9098e04fd8721c9f14627e29c43ca335410f21c558fe27447c9490d3444bc4bd2921a6996e25a43495897a520ee0b61249508312a5484fca5a3e524911026a8125550949360c641aee13e05d4bc21eaf8909e6ba853d21246b0aee3b815a8f9e6a39b25d828e918a4a3e96843c8351447c0a0aaa12eb18c295a8a15a3bc5552b0ad9b28fa5a4a82acd914553c8f83c8a193f29e4b85d96eb5850d8710f27e4cd5528aaf809f6555d53d2348450c56c959294fc28eaaa1e05e58961c6712134c1614acaeb0e15d4a53f12934d9d292a2a5e14627c1e416e21d4f2c24182dd5d25a568952ec2b447c9094627cd903b8872ec504189463aa965e89984d8a115a6c814eca8ea2864ccbd0b0953286298458c39361f46352c0a715aca8eaac8f212d2ea8f92314327e90858cb0aa61761fc6352c87051c792b44f84b44b4810531e4ad07d2ac750438912b4bb28cc74c40b7254a71b20a72f463a421e6948a48225455cc14928e798fe688d50a59465041e4256c48ad28c28cab3645397a17f292146ad93e2b252c28251a3e146ad95a638b14b40438ea2443493e2e8274a71466a85483c94e2acc70a70184d118e3f89d0f4b71629a813558c910a727cc70a72f427cb743527
private lemma k_H3_4 : ClosedState 0 238 (0x203100c000000020000000000000000000, 0x1fc8070000100400000000000000000000) := k 8 15 0x1d4490ee94a6a25e10e559aa0953cc2182984ad3f29eb398725c0aaaa84ad55254772c44840a94d57f4a4c70ab04eca314e959aa09d33c6a84a4d925ac384a4d925a054a4213a9490d33c6aaee3b8a72ec040976274772842929490d344284389aa5b829a5fd0f27e3bd4b06c94213e2ad3b48427e90a5a63a621310539e6245352d426a6c8948091524958d61fc5d075535350959b28693e28c0428b558cb39e628c6b2dcd10a101d46b048b6ae48d24f8ad21e02846c8d621d6327c2969693d2b41424f8b743d3108914226a48a9208727d0d31d27
private lemma k_H3_5 : ClosedState 0 238 (0x203100c000000000000000000000000000, 0x1fc8070000100420000000000000000000) := k 9 17 0x478854f4a693e2acbd09f31c14e6a80d6b19560aa548b531c58a6a13e0a727c5598e28a0d6a497a8682844b9560ea2640d63d8a32a428c9095619d2ac4c95a63827c5d12719f22ca30308ce07d55475145255210a688f90f24c9724e9780918baba89715551c9f1563a85dd6b33d4f03a834849c5563c9d8d61e53d13d08f13e2b467049a7a2a8754844b04f8a3214992f443c4ac87a9e2664ac8f88e2ea43c14239a4217a918ee0750ca9098e0cb27c31cab29cbb04fa4e029c610ea338555d43549d039ae648c4f09f11f25c938ba9780155d46909799e408bd184950ba8aa17918431c478ea1552f23087561c9f8ce9096a988558d50479066782ea43ca59aa13a13abb99e8f88f923364246bba925d88f8106cea4243c9314548c0bab3a10f2ed4f5f45d041a8a91b0e21e08fb0e65d7d1749704b12321ea7a8e5e85554b0395d417a478ad4849198e0b51542a65589a95927a24d7547c0b55544fb0e17a63a42658292534494d48680ee0685d4550959e6398a31743066c8929a8349831428693e0e62520770f53528c559aa12a1e620ca904d44a9e63b94208b3cc0b193245b4e2ac6b112688d52dc27a5684c8f62465585686a8652242420a69895a3a94663828c285230e403e4196e08327c27c63a8e1060b520c4593e0490e4ab48c2b42d4832dc6b02a8ee28a91851851a96a39b225a16328d3109792d4349ea463a97a1232f4b149c87
private lemma k_H3_6 : ClosedState 0 238 (0x1a03000c000000000000000000000000000, 0x1fc9070000000000000000000000000000) := k 9 18 0x4842426396a2c44844f48f92118c1871e59123e4846900eadab229080cd5515d1552d26a5a865853aa60c92924b55d5bcb1022c9529c4789083d31cbd29413e06352d7531c1620678ee22cb7162648d1034b6263aba4e8588b5364274274ac94d05196e27d4704e94e9d98e96811eb7aaa0a58f2638d557414605a8a76c5630c71aacc8920b1324638f2ae93a058a7653d5d26a6c818eaa95b05398e14e6aaba4ad3b0638d563d474b4a503514b31c11e31d6f2c6aa9350339aa0f2266a598eae82556316f1a631d4d02a8a79aa5bc6397629213331d4b1d25a83b96f2c55d27427c5d84e9626c9229883552b02c4a71429d8a9a7a4d40a14f4bd162063aee9ea6617a14225cd54ac978f200749929cbd16e42a5a13655447822d534d40a723cbd1629d84b4734ac97a420c7176528484bb192099ade9892d23c121544bb204b1364d714d01151c04129451c994b490a7a47c1654d46109354c1dc10209a3ba6a3e89b04b56f1e495274029a66989366396e26a1334d56104d89694e14e69aa63984c43f9362663e93a58814c9b19647c1625b833a5894e398c754cb533419a2de6784c8bd0ed750908cd5d4750cd090902678484cf27cb5058ac609130a1daea097af2275752d44ec35d2b25ea8835c66a9e90a6a0c5a76a881491ed2b0d74bd512441ae9a92b4855500f655c7329c22ca313e9d86689dab2535470a69354ec26aa98a9a9ac881b53b5b52b14708910e4bc21c09e248ea18e4f96a0b16046d4ec4ec429aeaa85653314d15563cb8a763025c45359951d314b4b9
private lemma k_H3_7 : ClosedState 0 238 (0x40000100a03000c000000000000000000000000000, 0x11fc9070000000000000000000000000000) := k 8 13 0x33c938b91ae16a2f428cb915435c4307b0b73342dcd74b454c949a61272446b8f212235c15a49c910478c72b4d72f40bd544939225a82d48909890a17a48828da31855103090ac697218e05698e5153124423e2f49116a5c82443c9622dcd70ac1512d456a6209110a4484c4850bd24430aa217a1858d2e414e5e9ae0a817aa28e6191544b91057505c8d7037334b70910a135c127214a70ea5c97a16a2dc12240859043a5656d4519a5c8584b928a9899e04d96a438b927c8312f2561b20b56ad311724f817240b0e5885c82544d9b232cb10cb27c24449cb90a735cbd5f428a4ad275ad5f
private lemma k_H3_8 : ClosedState 0 238 (0x4100a03000c000000000000000000000000000, 0x400000011fc9070000000000000000000000000000) := k 8 15 0xaa9450575872ce3984d95b2bacfad610206933c5390619107324cbd16e6b8b98b68ba97122454a7aa2aa616a54415c089294c7574116c2aaeb786b82245bdbb2b461d736442c449b3aa98c781161e4ad5b431cba850cc72da56b0a5280b964487294589ae0b96143cd733355b0b10ba97a2c49309497a30e0f2ba98e1965894a9e8294bd17209e95b1cd75052b1e5c4ad95150cc74c53b0a182d4a74ec7302eca522454ca88a9951224650b7205450ab8224bd5acaca8a2a22daa9a8605bdad1358f0d32953b2e52b12902e59d0b95d5455544ec614aaa8aa1a5e015ab699aa9a6a4c51f
private lemma k_H3_9 : ClosedState 0 238 (0x4000000100a03000c000000000000000000000000000, 0x400040011fc9070000000000000000000000000000) := k 8 16 0x15350c94854cc70bd25231ca51ae9d847c9d98e9882dd2949c15a2dd3506b8a982f4a71122b98e0b8a7a9da8aa1852aaed0831d9513d51431cad0448872f4e957c1532525297a4191608505390a2d4bd09793b2249e8ca0b716a44902a2824cbd0bd2dd2905bcad0d909b0824584f996d0a86638ce05698e98831c5ea4e43893820a764d82dd550b14d4d75444a424e548a10329521b4bd0a7a4e4bcb7514284514a504ec89294b5094a9e4bcb73a44d455c8301945b0f2529760bb2944d46d2c56134c15a08724d4f4f4009da161cb094e52a760692b40f258a6a0539922ecd754c53c2941365683b962648cb4ed6f23c0b7abe5e84f9969891f01084129426c0ef1e44391628c4d94a0890f2364a527c6795a14316f19ca52f45bc3183d9511e426c892d53b09d93d1cd2731d75
private lemma k_H3_10 : ClosedState 0 238 (0x100a03000c000000000000000000000000000, 0x40400040011fc9070000000000000000000000000000) := k 9 16 0x14f2a6564d719a16b4ac0bd2e57353c3ccb08790795ad4b4c42625e8a18b92052f12b4a44a41270cf4c4915ac0ced486baa297895aa65e87485cb0e09361c670b5a5213e29e5ba4e1295acb0a566982256b2b62d698829429cb954d2b0890a55ad292f428698996c082ed6b0b597aad80a52f44d2f229ea8ad698852d790225671cc5caaa2ea2ea2aa86978112a982e56b544bd4ad7315b0890d32e6b586baa695816a2f4730852e5670d32e695a5eab813e108a52525c85296a1536045297a16a175684948ca30e5bc57d751750519722e8ba849235852243121722a65aab2baae61522e56156c564af8268685852f24491614a2d45e804d1cc852e45e9161595e4555d4a8a869da8a19205b5892ec5e89214a05d49cbd08908b2ec54992b9a8a0294196529ae5eaea5a5432966385d4c90adaea50cc70a503399254815f62575294bd5153b0a298e0610d9aea5f5895cc16d29cbd17531d3b294021c7311eb9a9e49809314522d732f42f463a76ba8c7987545430bbae6b0852852cbd192478a18e6ab9ae3355305289b3a4b0a529e854d8716b2d2a882e9a61220a79225a821c3c8912d41944894ac48ba1221225a8cd2b438b420ad61c2e5511a60a905b4612441cc952d45d02dd4331c204b56242d46695ad08820ce04fa9e698ba0b11762285885889db8a0285c9921a8408398bc969204b10856103248105da4ecc8f20c97348b2b46d0a8a7605cb1e4bd990978cfb0eb996758422c35c2e4555e4c1aa61ae2e55750c16a5147317205b9ae29553172b9865b5e11e2e59153c2a6638b947c0d75848f02a6a194a2b45bb0e63a7aba81160d349c79294bb0309021429496e098a8a4a45d2d416ea788b2ae47cb920d35
private lemma k_H3_11 : ClosedState 0 238 (0x1000a03000c000000000000000000000000000, 0x1011fc9070000000000000000000000000000) := k 9 15 0x27c2daa493d34416ea498e0ee09d2dc1dcbb33c25e6c9a213e18c3c8a327a63a620cf2c4584c74ec31c31c18eb18b1abec38d189d98ebba6205d27c1442d4639022f458afa15a14d27c31cd52d423e6a976176132c39629a862ca307734c16ad18c758c089176639463cd4b29e5ba4e43858c4e8d926a2b696a920b697f3ccb083cd892fea49335754f12f0b0aba4e8ad8f34b53d0b10b10604a13a46852f2d41a25893aae849c9f18e6c85fc2ba24d774bd5b1771e69ea5a9d80c752d8d55434c0f2638d11241a65d8622964f4a914b0b1a96bf8a4a5e5a89d827d6352cd95753118102ea5e60485018e42882c090205e9d2b58a4a5e3cd31514a504b89e9762dd2f2fe27617a2ed2f1e41964c4a5962162196aa89ead21421332c4cb5756108309e2ec2946a8492f42b420c4913d194cb4bc13564432d832c45754b5fca90499620aa4d431a5a4ae8f24b4a52ec106b594d02aaaa2aa529765e826c2aa5fca514d4b31cd90b08f23545880b112535053d772fa9a86a25a52a922b64f5652dc14cc7274d714b069c5b5855511f06a90a31e0d516c5ea762968f952aa94d544276978f30bd13102534c4bd515249d90a1492144ec4acd3284b502152f0cf3a549275450545454bc4bd3b05192f4ec2d693a8aad85fd271451ae97a9226a5251f4b4b9
private lemma k_H3_12 : ClosedState 0 238 (0x4000a03000c000000400000000000000000000, 0x11011fc9070000000000000000000000000000) := k 8 13 0x2243cd5503c8d95b415a3065b5d71e53d09d9271e4174d96444ac1e591604a10b902dca30c48903495a6c9a20b50733346baa62e4b10870b918413b274b917a68832c8f03999a35d531725882c4790b136418d21d9d0f21626cb3650ad202c4d910a509ae25e2fe63a4e08710a50a8aa4835ac58b7a66ba85b49eb1eb18684a4aeaad82e6c3b2a3423cd77051d7531c2e6aa95b62c1a150d5d5bd8f1554ad3b0a1a8a5540c713abaa8e4f58f069c791e69e85199150d5d5940f225632ea1947292518b15d43164c99ab584f4638b962c4ed6f56531
private lemma k_H3_13 : ClosedState 0 238 (0x4000a03000c000000000000000000000000000, 0x11011fc9070000000400000000000000000000) := k 9 16 0x332a3851c9d05389d27cb517a1165b9a61a61ec2b6a893128c59ca39762f458c458369a65b9aa13b28c1462ecd15d41ec1e42b49d28d4d31c04aa563d92e1451cc284d50989aa342a294e1522c4d324c25428423cad24c5442864ac870932f4a9050ca913aa88f26a824c12a95ab2a99625d82a4bd09516225650d5313d25ea293a1592a425e5655122424c419426a96e0b597aa29960a71761ecd517a639ae16e0872dc49ab216a03d9ae4b82c8d312653962398b884c4b7162b793a26628c25c2a4538f614e519321314cccf31c1ec548112c09025a8438448e202293a4c8814c4b7514cd1550a8a8a9a8a695723e4ec14d2045094e13b33c9711e6a8368852dc5349f56428e2f25c53b344354132ad9553440ba1895a98856c95a9a1435ac9aa8a02daaad69354ed8313517112b5454559c34c6882b45b03f2d44ac851526a89f564a30cf0831a6538bb07b0518d3554a19aa1a66784e146155354bb0bd04e9a235d8b028c89132aa9aac789e0ad8f62eccf1a24fa5e10e53410e3985b8a720c10e428a734c0f41d45b179262429464c825d790958f634d3133ccd09904c8b63d83162c8d116ca301121fd812b5551312b20d764498aaa0ad665351d4328da274b12e42aaa38428b53440a916ccd1a2cc84accd05692e12a2d4b109999a2866b96e1764993a1622ec5c91eb784accf0959632c4564b714e6681622e58733d3b04ac631cc568ac97625650cb735d530b504b8e21029896e0a14c425650caa90e4bcb9176678274b735d450690cd0b44cca182eca319aa68a21275248705a8f616a44825825a8e538549b24c85c84f53133426266a8627a9d99e0634c42b4a1a7a21c9f31c9b
private lemma k_H3_14 : ClosedState 0 238 (0x10000a03000c000000000000000000000000000, 0x51011fc9070000000000000000000000000000) := k 9 16 0x51c05d2444d8cd2d46ca9a0b51b2a683caaaa58ac827cb9554274b0a9a0913553d5440f2588b70cb2765485685ab3207988752ca6ae64985a8a552419529a3a8855d450ca494ab78a185d493142b982b5754ed612740bb5cc5e92213b21ca53555d052cb79260539265a8c60b91cc4d93eb983b89f0770a193a678d726d4951452453c35d5f5349e84284d5a719a5a8d958c2e42744882d8bd2e5870d904e8b161c97a9a0d52446caaa1222753d35d510cb870cb734d6b16b13ab18b994f27a16b29e5d97a2858714d0cf8bd544b0ad697a8a081544a485d8baa92284292aa9614bc12a0cf2149b5d5655156f4ac2d4274a11b21b22f5510baabe5654f1590ac90abf82ec8718e4ea921aa5f42845e8d957420cb18669e6bd86cb3202f5752d46cafaa4a9a1422f41d24bd5f099595490b2a660bd704d1ad69584bd7303b92229cbd665450b51451dc4bc28ab9965574a109d0398c6639b29a8ae8ae86695d594850911525ea7a93851d752d62b24ec31ccd1b2b182d5495bc28c5485d4a5ad64ec915444ac17413aba9813644ad512442d4b904089d18ecc99aa68a7853c53d995d4332ba96a18e6cac62c61aa31c91172a8a6a1495fc2b54d09d0a590e176519aa0c917a5198e4889d879ac61a20c723c418a72d42ecd95d4a50a30a314f5f46393a66aba2ea0c3a9a48aa200e60aac6ba8c7274cd4f51f
private lemma k_H3_15 : ClosedState 0 238 (0xa03000c000000000000000000000000000, 0x151011fc9070000000000000000000000000000) := k 8 14 0x5cab2196a28514b909d1b26ba920ac8d5204d7172aa80a4ace2e6abaee4e9ae9e8b3819ad093d54d5726651410eb283b85084a4e85145b0ba94555c7733425c2b419e4d89f2c5630d74ccd95841424e850864a765482c5630b91629d99a0b1176408588bb54cd95a425ea28d95241362ec0d355c9d2dcd70ba9225caa2958b38b70acaba50827c5dac26c8a281a64385193a335450a7b326cac205856b2ce50a8ab480d321c6baae3b8d95452b05c879976a28169694276588a76f47d5842854527409f1ac539362ec514d31a25a8588b53654907705b8ae10eb0951274354142a389daba545610d54bca90b493a66a7a93814e63ad204eaa26a816aa89aa1aa324c72442d4b49592952716318e13a14663ad209354d59334274b18539e6011d270fca31fc334692e51f
private lemma k_H3_16 : ClosedState 0 238 (0x100203000c000000000080000000000200000, 0x9fc9070000000000000000000000000000) := k 9 17 0x2845a811e589b25d85584ad4517428a9893d48cbd05b2a21845a98e11e0c223c254a9036a865695603ca464bc9d962658514a0a461534b511054a8652c2a523222af8328889564a52f2f41945596e152152ab811208b09d7555c2255f50c9d9562962a49f31cd708b03999e2f4a70b118e2f4a303988b35c7994212d28c1948b04ba5a22ccf05e55725e969ae2960389ae969621765385e946698da0bd17445830831cb70a133d350d423e36835cbd0894ed450891169288a5481062ed2d33c0ba538a134cb52e42e45681124187b2d41533cc732b49718e0638a61351c4ad36401d9164095a3f8a72ac11635cad08101346d2b4ab0ab18b5649a8ea0d5551532d4b11110ee0c20d21a6c086e0b601b22477554832dccd02b47520418e2dcad14e4482bea98e65884485b9620b608b1d4bd07f2842e4479629882e5b7065a5ac58a2abe4081dccd3bc610aba5a2f41729682e52d13431c771832f4890b72c4176268fe548184224a967c55c5e8c715425e0b6b326386dd7354d430d71e6ad891aaaab8ef4b450c79824e408a92ec5e9061452ed534fc1842ec5156d57c29e55d430c752da122cd90cb02ed2518e448750890c71fd8719c112a28554812e4949a601a9255149daae12519a2e55517697a5a5a84acbd16a16a9889884c4cb16eb09021a52f46581969e92f13d1259f2966b84f4bd49d291e4a508b15528a2e5230cf19a7981cc25c4f96a2ad4507331c670ab28a2885a86397208f96aa98538ad33444434c5b1425c99e16a16a2ed530ad1766394a07516c2684d5cd092a764fd8b0aea764fd7554cb103fa6216a24a554a5262638d705395a66956ac85e82f4894ec34c14a4797a0a323c5098e9882acbd18e6b85599a11626a1a8b52e4a9028d5f31c5c8448bb097b3e55cd70c714f25ec393f4c419ccd32c172a28cea625e8c3957045b0e07361c5ddd3306ab95f54d3b50c91
private lemma k_H3_17 : ClosedState 0 238 (0x100203000c000000000080000000100000000, 0x9fc9070000000000000000000000200000) := k 9 22 0x19617624c2b449825c932f47303a9772f4ab54c0e65e81ccbd5cc17a30b02a285698e054d5527aa797a32c62caf851a3e638269022b21574b52f2464fc4bc4f53f08352d8d0950489565e84498e34d5504497a95824c6c97679a8a0bf844a56558a2a525e8c70bf95a65a76528214a104284e2944f95a036b2a228554928e25681b2328815149483187720c4acbd8acaae152afaa6529761755145144a5a12948880e2558ad6844f4a50552a691844a560a9b4201948b2ad5325252a8612b2ac1549f48c2a62a6ba9569db0e5ec28a94a96a782786514533e5ecab0a54a52f0a28e612b62c342528b0a46a2897aee4ecab55cbd0930b395b674bd2220a50f25e814cab0ca498204249521e4890fea781065e8852a450865089205570851167796e0378568a96854327655850c43246528568891870bb1e41b21fcad22da10549561cc294bb48c10d3b07b52d5f048c9dabe559de639ae1434fc08b14c2fab24eca516e25a0431167985049aa3e4fd53286ac83988b4ec11620d43025c8122d5353ccf015a558eaaa825e548488c295a8a4ecbd052c06a5e041956a8aae9683a8a195357c5d44ec2f49d8c2d0aae459ae1020ba25c5d99e2dc2a4bd34cb905b0772dc4f8a08549762b411c12b604abb06418a32942ac53d4527a9197a13e09f17aa893f2ecd9022c51b1a568448b92ecc749c0810caa29312944f84fcaf850c431e60f854c4362cb916e67810c3a8634fc364276acabea181122e94a5198e0a792f294bb0d0a863bcc735c9b
private lemma k_H3_18 : ClosedState 0 238 (0x100203000c000000000080000080000000000, 0x9fc9070000000000000000000100200000) := k 9 18 0x6b98e5684ec3a8c71769396a12235cb900e2298328d90ea4598e0f21426c8a732cad14b1232f652d5f0949029781dc61031d2d1dc812baa289f92f2be989272ec27c0c71dc44a8a10a66aaa14534d2b2d42142145a98e0c6184d32e4a505a99a0b5364530b922412465a460670b5364530ca9a82844506ca7e17261418e0c8e94fc430d919c5903a95a1948b0bb254a5032ca535c0da5a8c73344d44bcd72e5112ac0690e2568cb3345d81566695a1555146b9760bb18cb52942b45d9e649855850d7d0adb66a79ae0106a1a8a5c827c6749c0ceaf9aebe8ba2522ba3c97b0aaada56d3f1830d70cd2f24e0f21c415b4c45ca7e47d5325e504830d312913d4fc6992613b2d52d62c0f23a4710d925c49d815d416a448b90d71763081e4bb0c722471093245a114f2ee654306568d72ac35c3314f2ae13d4ec4f53f23e55c93026239aee5a5b94b5530a795606128438b6613b53c8faa629e49d834a44ac5b4ba8830cd2f7141b2af92f02829f94b12c4bd835542daaa9534ad4506749c0bb19c3eabe6bafa52852857d3b0a0af6979ae8897a2a631c27653c250ad0a124410c6996a12b3cc855642ec4fc43116a1821559222969720339061ec970b929c20cad334cf
private lemma k_H3_19 : ClosedState 0 238 (0x100203000c000000000080040000000000000, 0x9fc9070000000000000000080100200000) := k 8 14 0x2ec14e2a6589961451cc5597a4884985125a0e256827a9594b34c969620f2093112558812a4126409625b8558408ab2c4cb1530755745eca5aaa2464a545096a8a24a5b42254554c88849a76ab825c65049aea559294bc05159f2f61385d5d523222af97a6b81460faaa1252b48b08fb3e9684681cc4d9e60f8a994527696853c6522ccf0afa8a494494ad044aae01a97a5a6b8678b70b102c0d26785497a06b2a43496e4484aca312e0b125c51a5a329a65c82d53b14117f15a9484f57d1745149ea465e84fcbb36527056a6a162318205a155415a0ab2b44d4d44a85581fcab2e45b8b16842c55f61c2c25589a972d581cc25c4d9722d4cf14526a04d0b22e47506c8e21e61fa6a5684ad5528a5a80e65683e659560c58ad1545aaaa4d4b14fc135584256a98e65884096e2e4d30b09022aa0860ad16abda7e22d7d0b5514ab19ccd
private lemma k_H3_20 : ClosedState 0 238 (0x100203000c000000000080000000000000000, 0x9fc9070000000000000040080100200000) := k 9 17 0x928aa8aa92533c5d08113b1535d44f59931c4f42f5874a431c5755710a04da865d8cd3641842b43b97629cbd22c25219b35c61d555154319c12527c891966994a0955342622384896aaa9250cd18e1ae6c8568b92844fccb2ac16a508d927c4c4cf14515d09292f08555256a1860412d31145335554fc35cbfa965285c81a435a86c08a294219449cb51551314f42d45d8a19aea294a098a8634d81093a8a2e57327c28a668c0a62678ba1961729289514515528a9f86588550ca505089f996365a51275a4ab098a7e4accf1bd7d0ab19a29a26212b334989562e57d15558417632eb886caaa44a8aa184284f98e17615a669b214a334cb28c2d429a58ac2053284b934d59063ab20a51369295d4ec50417269a7613b34d2f35c1629e95d3351114f25e26254d430bd94f4c43340bb196ba9aec9a8619a9faaa05cafa6b8bb02a8508ce6b8ab8a9244bd0bb04c497aea339ae52808453c912f45085d4bd196c082a8893649f5142ec5d467d4314232d730b697735d114f523017630b0214333c49aa617a5592204b8bb1cc29c8f54c27a194bd1965582244996a126055c4366c21364bb032b3627e0e23981221c8a647aaa1129597a336077089604911b2aa996a294a032808e65b3e318ab8ee5297630e30ea795704fb0e2f667d5f12d55d2317b092a8aaba5e0caa597a01d956204a91291e4b735c2d4079204559b25d8568cd8ca0b714ac19561ccbd49c20420429425ccf514b5007c7792f4b4224184b508925d53077222b09025b80a6aaa7e08a029911084552045496a06b0ea4095a2dcab334296978b3aae2861225e85599a9f82dc5b0612f43345e86baae9680725a8cd0b26785497a9f88615205916c4b8a133c1844897a294d32e483
private lemma k_H3_21 : ClosedState 0 238 (0x100203000c000000001800000000000000000, 0x9fc9070000000000080000000000000000) := k 9 16 0x328519121fc28c2ba6d4bd1563a8558568ba3a4a70c92c53b05ac2599e28cbd0398a32f4b107316a27e53cbd5dc0dec586786989d87333c4baa614b2f5455dc7702ec2b28c3c84f83d8d614227818946af91f1de63827a9d8cb57c2b51f29d310559922ec2864587328a1231ac5895613e0d62c4ab3242f44cc1ed532c406b07c33aea5599617a14e4587b31c2f455976af809e3a8b12ac514075154b12ac4b97a17a2ac54cb79621fccb0189565da9e07d2f4196588c91bc06b2f45d8a620cab55cd70c914d03e5d8284c908915a5eafa0449562ecc906b1125e85e96aa285d8630f60794c4409921424f81545d294c749c07b1542785d35c22cc91a603d13413cab1420bc862af9271ac27cbb04443d8aa6b962b982ed270b505e8d75bca9aaa2b254d3507f5154f0bc644222ac834c5553d550a7aea0a886242b3a555450678aa34d252241022c4cf18e0359791555524a5e95a5c84583253f0f2c081943eb2a0b55145d13d1d418e2a57713f62c4fd6f4cc36a760ab4ec31cb94449b
private lemma k_H3_22 : ClosedState 0 238 (0x100203000c000002001000000000000000000, 0x9fc9070000000000880000000000000000) := k 9 16 0x192535751273329a8a6853c98ababa86ba6a31832807aae94d214224755d417a318752d4bb029e4497a2c4d719a0c3a9e4ad2f0bd145262d2a461aea090a13118c262428ea5aaaa05ea562a21d5b51625a864842a9e03f5b425d4f3341d5315546ec196328b52b42e54f4d453c1722f465b3a4ed5104d9271ac4b912a28669310cd26249a7a9f8a68bb01f47135c66aaa18e9a8a68a6976514262bb97d0d74bcaf853cd75055521455431c938c60630ae428ea5a84c466aaa07154c2aa269729a8112634959923cc5da8a17a196564a799a25e98aaa428062668bd4ac286448298eada8b103995929e66849a62aa8298aa8f32154502b8e624e334658a60fd352d417c4486693155414517d4f4d419a3cd430832a53d2953f07c14a266075134312f46792e17a9389989e8891045198e05c97a33c970134ad4c40c69d9366380f6648b94bc5bd5f0269121d42b0bb93157c15c4ba9e29e5dd2f4cc2942a41065e8cb24c4d5ecd713310617a2882f46b16254864ab293aea0bcababa855d7d4d41315757526a3185fc3cd792629a94d27a9f84282f49753c1bc0b96e4bc90a0de56aea1de53d1135c5fcbaa62aaaa22a85e824a9d92f1cd8706d12529a9dace12a17aba83aabe0eaa79ae29a08fb0e5dca72ceb68bb89f84fccb23ec3864aee53a6217a5445d432ca757cd70c917a93afa1263cc334284c90ce8d65e82bea193f59ccb1cc0d6b99815ed4513303e87f32c88826d7509ea86c38820e62220d8d606b26c4f57c8f98e338568b10490a2a76af86845f47cc90b933c07e668cf0bd0a79922f4b90c915a668aeab8324412222842942ec539421531049350c0a6ab81d449a86b783181049355c04f1358753d534ecd708f84f4892f57d02ba2f857224bd5152715f01cd1f2b4187224bd1234455f11f05291288b42208a331c8b
private lemma k_H3_23 : ClosedState 0 238 (0x100203000c000000001000000000000000000, 0x9fc9070000002000880000000000000000) := k 9 15 0x528698af93f29c16a5892e988678cb3344942b42ec669623255f064aaaa79ae0cb29429c1bccf06994a194b105553f07cb53340836ecbb0bb26c0b11f55f0aa8669f94e2ee30ea786782c4cf5ddbb25d310790b11425e8c90508de16214237ada13550c91aeeab818c18cbb136588bd57cd71cc0d72a41263194a5d8126698cb2944f96a12732452834c4a84a24e35c9f0bb0ba528189465e83cd7909f54433c658ce09a14ea888934cb51cc157126548c92ec1745e4390cd184b52054512708b1360a322c5d8ae0a34ec888c65382845d2a415c2ec6683b8a30f665abe0ee5d40ec22cd72625d8b51d41ae4587501a46322ca74eca502b406769583224a504b2848b12e0a11cc3186b0ea5197a1362e61929d8175104a74f5310a111607322cbd1526b86b82d4634ec9b57c48cb98538b54ec0c64497a9393e0e64fc1eccd08b07317a2855f23e9899e63817d2b0458ea204a70538b64449b1420cd0551a62e82ce9f91f1746f095aa226c549021362a48d25c2f21888b03990a40810acc98b5647529c0a70c47311118cc733c0c69293509784ecd31ae2a86525c0849283983f1463e94e8884d4a319214e67a3e5885082842b5551544292e0358b117d2b28cbd0c90ba8f626c5511608b35c29cc909aaaa6386226a0735655513435cac822cd719e9d8b609f98eaa8a288b02ba5635814d551f45524a5e81369a9454fca127cb9
private lemma k_H3_24 : ClosedState 0 238 (0x100203000c000000020020000000000000000, 0x9fc9070000000001080000000000000000) := k 6 11 0xc904b97267810254811c33a4e26649cd72acc91270491120891046f126528cf2ec334b53640b933c5dc568b93353f1450a2aaa668d74bd2d0ab1761562d4cd0102368cd33d592e511
private lemma k_H3_25 : ClosedState 0 238 (0x100203000c000000020000000000000000000, 0x9fc90700000000010a0000000000000000) := k 9 18 0x13127a16ac389d816a6caaa256a6a5e0d927d2754405ca8aaaa5e9686485d8b51dc0325b71cc19e31976bbb76a98318c928d3f0730b92141724282b4731e44d07329e308678328558c21e4c913f24e638b74f44ac88849c56a76638d75440e62acc90a1a7e638b536575018e2e5592a29d94b5bc0b719c96ade0c919c19233b3a0a52ed2d276a285ba522e52f02eaca9b2a193b06ca864ec95b3e25e0c95749aa760ab3245a9b2c383654352d4f0f31461454941925ca569da4ed080b7534a0ab24ed6f0b90d727692815159d7735d434bc33c2ec5b9ae0d70d73246791e1110b5365910caaceb98aa2e6554b08b711e33aea0d719ac18b08645614a5350d95549eaa2a7810a678c95640c736488ab26689685fd2d27aa9a6213553d3b4fc2c29e82ec8509aa9e4ad513642c2ac94293a6614535645852824a2993e2acc71453244c4cf60435c98849c6f0a310a3b8a28ce5284a52727c03cada564d750ca784c4d724e9280a55847908f2b45481ac852acd75541271cc850a524e5d8a9514c904fcc915a49c67012a399562a4c90812c4d708128ccd093992041146318208965280c4348c60311271cc633240d61346327cad07307330e3389886baea999270854fcab01453327ca931c0de5d8b10ad1526389f854aee15a2a4c7334cf3644aca780a70a29eaee53d3325e6b831c6694e5ca220d25b4bc8dbade0d71d2b798b4c4a7858801a4631e4a735ca531c19350d7501e4695d454aa662cc94f40c918e9e8c9a8214331c31cd75bc565615d40b92955361d2516d0b6b42ba833818e33b4214ac6aea928294c94f5454ed5f12704952f29e4b8a703990a22c1544ad3f04b53c9716e5c99e0b12dcd70b116e15626a9d89aa229f85b82b4712ac673346d
private lemma k_H3_26 : ClosedState 0 238 (0x500203000c000000400000000000000000000, 0x9fc9070000000021080000000000000000) := k 9 16 0xea095af63a84b4bd05d4cc175435dcd7153286296504bd51411623cc717213d1b220814c14da91ec49b4e0ea16224ccb1723782eaee6b812d63cca8ae5e8b54ac1466383657515461c66d7522cc94ec4c40adb36448821754526a0798d3192448d95142e652cbd029d732d2ba992b08192448755d4c74ec4ec10a5f55902248b2ec56b360826baae2fea5a8293817a2b48516a53818e428825584eca194e18b262639463c85c8a5ac2146b786840131c112558730a28ca08228cab32435cb913b19b50cc761c8b06b97a1766c832463a7a55d3b01d90a1ae54a4e0570e6156648b94ec93a560448820de1dca30b927cc90548f614322c4109d81b614a331c08536444a76658aa13b514176a193331c22c214ab13b14550cc710410a2a4bd192748ce06ba8637e0a33244fb0e1166ba76638f2ba89884ed450a754cb50891625487934d5f09a9871e42ec0c4bd0a903b926224d90a318465032cbb4b481514112184549a61ae2f52d2e415415415559c634b4411d255a5e0c6224509310811566b84f945045882559920d7262a1898a660a722c55a766383ccd72dcef131141296938082428792b429cf34ed1f
private lemma k_H3_27 : ClosedState 0 238 (0x4100203000c000000400000000000000000000, 0x4009fc9070000000021080000000000000000) := k 8 16 0x9d98e1332ec5c8418ab2dcd719a1432965d8ad0a09592ec104b916e6b8ac929040976276568a931cd90c73356f0d08c4aa6b680ae668b95bcd5a764cc2b41059f13502b106b69ae15a15ac89830449ae2da504ad05aada95ade9d80ab16ad0a7648d852f2a2a860514734ecbd19a1560336dcc70a185ea76ba8ba86dd4367d6d54c0bd5d5b7504d70a297a27633eb6aa61895156b4ad3d01bc9195616f0cd3b35c79ab619a3324f52b2461ae9aaaaab84f819aca8ea4a5bb0bb1554ac5f054cbd1a64b89998e2aa31cab8a9955089156acb7628ab3b163985645c945554176a2a7a16f54caca62bb810a3643cdcd2b55b2569da7e2960ad1ae5592956c2864d4d719a2eaa2aaa9785e40592b4d9162b699a2a62b21955b4aaaa69f94b4c51f
private lemma k_H3_28 : ClosedState 0 238 (0x4000000100203000c000000400000000000000000000, 0x44009fc9070000000021080000000000000000) := k 8 15 0x24cbd1920978c6db85590618e14f214ab57ccd0a7a4650c0ca2ac930a73cda109f03f90a55abe0ab102b085ea5241882055ca71cc15a5198e4a53b08108f99663a6217a205271e42de55874a52143554c68ae16f2ac4c4c714369419aa1aaaaf8a1850d2358435d2920c286aa98d0b704ed4f54c9497a013a76564ab32447cc710415a3986c8a92ac19c4a49f07929c5197a0592ac067164569562a4c91626689e8bf95a444c757c0691b2214ab0432a4c913d0a79552ad310d914ea297a1ae145224bd2dc8361c8b0c181dd5725ead831d5f0ab0ef0ad5b29ed48f33240c91047495614357c8f98e9889996708557c22d57006922441a86459b2558b38b78cfaa6af822c4b0f6ab8f22c4d705e8412ac4f4c749d75058953204176508d72769482c4cb02dda9514948ca23ca91292d4102588b7334d3
private lemma k_H3_29 : ClosedState 0 238 (0x40100203000c000000400000000000000000000, 0x40000044009fc9070000000021080000000000000000) := k 8 14 0xc9156056956648c73644442aa54c630d33cca70cb36449b4208129c6c81571d4d736455d3b0ad01b13b364c904592a1a69d9ae0fe79ab614558427e4ed61565310670d9123276d49ae172bfa9e0209922c4610f29eaea1580d95ccbeada15aa09695fc0acb06c38c64a5550ab0ea24e2aeb68abad2bf8bb94f1724c55506735db70b9053cd96a4c917903c95a254d95fd7515c192558bb0fe15a07f1042c22094655851419cab2545197614335c989966c81b22b465a7e2222dc569165599a05d53c2ec772d41cc4a5271e4830b0ab217f246055a7e1e5bd66d6109197335c17748d610a954d7f5d54f034da935c79a7a0b099a2e54f55533
private lemma k_H3_30 : ClosedState 0 238 (0x400100203000c000000400000000000000000000, 0x40000444009fc9070000000021080000000000000000) := k 8 16 0x77634bb0585735155503895631c1672d69598d5842ec3f83895631d75044ac2aab2a504410389562245d842092192479620712ec3f85b8a90104ab152cf85585592a1757304c11636e3522098e2dcd73bc890b0a222224a817a1aebc969625a50d727ea28ba5085d8b72c40c707719441162458638639ae089105453bcc91840cb2ac830ee17a1112dc658bd2ac17714cd731c890c698e5085b85e829c3f9ae6388f2240e65d99208931c209522e827c558152b9a8aaa820c478e2c697a0a28e62ac31324e913124e0c75d4550c722ca321414e2c47305681846322c9f9920fe549560a735c06322ca7053916559922a4c733429c4981762b926988af850c8b5dc05eaea554850feaf91f4c40c91ec4594e2253b18d49cc70695694ec155274a479
private lemma k_H3_31 : ClosedState 0 238 (0x100203000c000000400000000000000000000, 0x40004444009fc9070000000021080000000000000000) := k 9 20 0xa098e888224bd1a6a782a65e8634bd1b2c585e8b0aa615325d7b5dd3f04bca9b0e13ecb92e2dd4f17752d310918548948f224609417458af2baa660a90f2d58156ba99960cbbaae97a9e1235d42a64a58715f4ccaba9e04cc6312319cd957c97ab215ab6a862be4bc2e41835d5435bcbda9e5b54112f0d304bd4f26220906b08ad52cd70cb15a2d42dc16ebcac2408af85a8ea63815a6c8a74fc2822085690657c8b2accd0ef050c6558495a7e22c55417720d23064aeeafac20690ca41aea208192558b520ccd0492540c29885508907d1842ec810306ba9564a483112042906559292f411624c65324584214890bd1f4c710410a9f9750194835b49888217909f0c29897a108ba0212ac5a99a6c8948c38988ba8ceafa461751312ec64b169f99617a0bb4a56b03390a16d4a56b0ab584410853a4a16045d45d4d905d90216a6cb06296039aea0a8a08aea785041cd4f2c2baa5e28613148c938348ce155751a6af97a17612757cbd12679810474aea0649263657515449ca18208955d48b2ad7302a645b429592727e0a336448c9384acd912312ebcaea61c8b1792b69f8549a65e84284a8e95e43640de208a32147482086844121474aea12b48d8722c20c7995b4fcab55c2a6c39731852c24481ae2f9562f45a9b204984b624bd17208518e30a54c8b0d9155751614fcc905c9a66bab612b55c57c6712f1de0d736a4482ac7310a6c8aa19b57c8b5d5434ed45
private lemma k_H3_32 : ClosedState 0 238 (0x500203000c000100000000000000000000000, 0x9fc9070000000421080000000000000000) := k 7 14 0x4b89f0ab91f25c5dcb733c16e3d98e3242842848512b1a70798635d59f0c70c6c3a76538209ae26a2aaa28a28225451ae39a860895152b0518a1aea47a76ab8798224853241845b97a0e6214c749c06d1d4ad0a9a7644a3e458444508da25e276ab99e1425b85b82ae4b876368112be8ba5497a69833d59143276bc86b8aa8da588266ac93b33c5e8d74bc15333d5947d2d
private lemma k_H3_33 : ClosedState 0 238 (0x100203000c000100000000000000000000000, 0x4009fc9070000000421080000000000000000) := k 9 18 0xd353c2569fa8608ab0b02176ab858431d3f604192604b706f1021122faa8992334ab0a7a7e4bc5f52b33d5721432414225d4f2bec08258a112eab8a1865032a622f2a1ac22ae958d62e213f2ac4f89793f50c1a95d4b09aea7b3a28635c27ea194f195792242a4184104a91942c2958f3214a72f43245d48b07791ea88564f30b091208523d513255b0b0ab214e35cc94ad3b0d704586d35c9f1920d727c27c6b96208b1b4669922d817b665592b42ed4f47c4fc6982c4d305d88b27ecea9e02c4d31d46d152b08a601aa76b0882508668a9a760da2d54f14f47d114d416e2a2ca8cab1625e4fd7751406e4b8a9039b2a5587553c12f50d7702a44b88213c8900e25bb1e12eab99e2a86b8eaa781886107100a96dc710fac7aa2358b1154146308ea9884682e8678e2084a908918455c1ecce973544192ce9574fc850ab83d9835cc6b155452f43cc146369a631c22c2b89f0bd25d4f09aa5e214d744427eac84ba6213f06788a9895abb839825645b0641a9e8faaa222514a185e95a088aceaca5605599e2f4ad1594aca706795a6389d89d92335c11620cd70d72ed4316d13b6452b09a96d35c15691a8aaaaae066b0aa88568429aead82c497025d3f5640150e45e90a2d54522435cac95aaaa5e0f60d610a3a8692ac5b8cd18e7784b88b02b59d2aaa9833c5b906668c75641469f94b4c51f4b40a30971552d16c1164185baa211a58a6a0b6a282e80551ac7d1124197a3343a825622c892f43a9353cc31cbb01552b4c417a4589592ea7aaa308a2822c23c63072ac829c4f19abe9ae12d30a554cd18e5b89885d4aaa6611279ab2276a199e0c21a41842b54f1aeaa825630a621aeb0a8a5e90a05d1120aba564a4810812249712b284cf0bb016d5120429c7533c9f2d54d
private lemma k_H3_34 : ClosedState 0 238 (0x100203000c040000000000000000000000000, 0x9fc9070000100421080000000000000000) := k 9 15 0x24cad0224970678d725c5555424cb52c55304b8932d429c498108112109261dd5705b01a437224954b4b703b92d2dc24c3d9e65aa8a32858825cb10932dc550a90d72c42665888a1d5350ad2142dc22cad16225c2545484995a049ac22a962aa80dc9504188933c6592e24cb554c0fa10a4a83295228cb71570174831124b99e1e64996aa290216a2b414f23e3195a2a4930b72342b4b494f2b20735bca2aaa4a820d570429432b4d7049d7b302568b118c162204ad1342aa4a84f48508f8c69a8a192b554ad1552c42aa3096ec385555728612718c4289a923555610ad12ab7b564583984d55555c18c4ed8b28a97a5a10226a4ac9711616a2c29a8c62620812dc588e206c8ae3a825c4a8eac589896d5f4ad01b955c9309311a65a9e15a988aa0d70ea5690ab084a87115274aaaa883387d00fc5f0cea78aba7a4a81c47309753c5b493855cd958429c14c53b76a9a6a5681f4102214d9254254a34ac1b2348812b4b507d04595a124a72c4204419969f9560f60289351c48b11a08b2b4469022a4ab15503655557c8b018c8b1465391a0ea0ea53912648224c92dcc7
private lemma k_H3_35 : ClosedState 0 238 (0x100203000c008000000000000000000000000, 0x9fc9070040100421080000000000000000) := k 7 13 0x3081848908f1425691603994229c89077a5a2040a10c23994e2a489007532543364ad1424585692e2082a4891acab04ec8b1962e86917727613b22c510d2558558f603d87329c509120888f25d87b23c03c94e1422b8ab3254329645abe26608f5d52349cbd0214a88aa5588b05e8a88aa20848c230c66580ba4281d8631e54322c2f47b57c9f
private lemma k_H3_36 : ClosedState 0 238 (0x100203000c000080000000000000000000000, 0x9fc9070048100421080000000000000000) := k 7 13 0xa4490a5e8224bd29c12604124cbd2eca907902a54555c939e64081161090a04f0846102f44a906204930408820932a44092a2a24490a04282b926a7a8645aaa0ad15245849842912a88042aae548a110c8308119c2b92a0a922c4f2ecab02ba9e26a2a8284ef4b420c53c931430a9224652f529
private lemma k_H3_37 : ClosedState 0 238 (0x100203000c000200000000000000000000000, 0x9fc9070048180421080000000000000000) := k 8 13 0xde19c409260c61bc8917d0218e622c5711e2244092a09988b1126c8ca0da12622c8310410c1c45f0450d23392a5482a54301587150c93b320218da0da28a1346f14e2089555c97a5a508508ba8961163181271cc4194e448478448821b2284952ac2141d42e91e25a461564a403a9422ac7306e9881cc630a115c2a4771054f0a10ba14517c4155c932225e84085592a0c62a647839956ac8408950950ab24c3643c91eac83206d1fc1fc950398ee4bc77926049d6112c2f8f24b48f4c4b1
private lemma k_H3_38 : ClosedState 0 238 (0x100203000c000000000000000000000000000, 0x9fc9070048380421080000000000000000) := k 9 15 0x1290891590453644090a2461352ea2a92d4ec495590145751542deac9454b52f08f08115413c4786736449a9e0beaa235abe5484b485284ab09313105557c04312647a76ab85549f01c5751548f53ca902aa9e57c55423d5f2ae998a884aabe55d231fc1244982e91e27611eaf92f494792c427c22ca708105106f126a891e2c224c0c2b0945204a70b090223c9f2a41024984982a43caa2479960fe539620aa04a906204d9126338a884788914227833831a8a06708440aaa4a90a0aa19455489044935095a9ee19ad18c36455c256c3953365435544114f24e4ec4f22cab3242564b89193d04e4789589591655829c79097126478a1899a4655aee03a8855d44a91e9d82ada114b69c4ac16f4ac92b0223da709c1522849309199227649956bba8a07900448c6312a284112328cf8325312dab7844a8a4792927c1e40ce659520949122841cc47992a184c4734ac8b29c1f420ca2a462ea224306aa92a0a1aeaaa9111048500634c5432766488245956af88893d0548aa15a2ac4cc8f54c15625cd911212613e2c48f08512e558eaae888a9aba81dc930972b44c426691891a62b082b4190568aa26aa6478a18534934cc26642a465581331f4931552955427c2141c8ab32415645923224020a52d0a8615291926a2a9e0850972a453b2e10a27c508e61261f4448e18152ca93154496aaa4288892e55815649aaa94a5e02ea8a42894857d453248b1250224850d32a4650d31cd452524f8224850610cd89e428a9324ab49cbd
private lemma k_H3_39 : ClosedState 0 238 (0x800603000c000040000000000000000000000, 0x1009fc9070000000000000000000000000000) := k 8 14 0x69a922f531034d491dc50a6a4cc06114a439460d90b90e45290e1fcab18529c8301ec7934c5583a8a70c19b2284d117a31c87063a920d321c51ad227e9694a2e44b42847514e03ca9a010a6aa690e6c9a2122294bd0439362acc704d98e5cac64f8a68a694f3444d451b02028d6b5149fa9a0ee9a85fc60d6b4d52d5445d53114513f2a2968c694219a6cab295819827d6318c16e99818ea6a662982449f18c7b043848c87136688b927c5449196e41810e9f8335a34ac8304cd2b4c4265511d42e49f28d4709f00fd2f27c6a9221aa1a63555d1815a4a50214d52e45294614a1aa31d490a50f21a631d492142626a823cd50d5214d11290d10a2ac94b31d2d17529659c3452f2f41e41dc47b0611223cab17a6c90e13e0509224f9a60c2244bd254bb
private lemma k_H3_40 : ClosedState 0 238 (0x800603000c000000000000000000000000000, 0x1009fc9070000040000000000000000000000) := k 9 16 0x5142c2a58b4866852946b0a8a09b04328cd94c55f05fd3109f832a8a5489d584929b2051244529425581ac6689604f9b24b56318c12212318c870f24f8c91ec27c0c42189913e6c84f8d65183192303306b8f64c8c93340ea4c8c928ca706486baa24fccd04d49fac64890e5598e019c51214a90d90d128c91025e449526c90e098959284549b20ab3644ea920d118e4e82e8698c71b4a921c364689364f820c4490a2841125183f8f26384b47912a6b94a077254262429520870c190e40952131204a54b4d502c62a8793643b9220960a2b066c8c64d9925d8a5806b514a91b2b0a5e06756b0d636531302a2801e958ba0955ac1761a62e92a28d7527c55aa20d649406b28db932aa295248827c95063146a592f04943453175d4b25e1b22a57d174214514ba94631a1b2a3a5e9190e09f0225772a4bb14ea28508851529694a5e89492501acbd24452429ab4959604a108514f29a9794b4c5450d30c728421c51a620bb51ca59a203a90a518a70d12ac18e3a8d726431c9f1b4296c08811594c4a904d03090a1a25194a2649d4b409a54825a519a235c28c28c4cafe55c488969b12a4d51564282d6968a92140ba21ca58d629a3a9225eaa2132156988a28106b290a063544752652d334b90d10a4b06518565472a2918a594912351c6d02b2c697635d4b0b39572ec6ba9213148d47020cb91325e8529ae13e63a8a4282ad330534d71444ac8734c1425d98e3249d0bd13e10634c26634d4b1e45852f131254d7029ea293134d810c703b91220808608c7734c832ec25e5e8d551c87135145252c683558120406b906254bb13ac6a625295205452b26535014452ac2b28134ab055aa25152b0cf9a7265474c48513109a9315452b12351d2d334b7
private lemma k_H3_41 : ClosedState 0 238 (0xc00203000c000000000000000000000000000, 0x100dfc9070000000000000000000000000000) := k 9 17 0x9f04288b29d470419521164f8589566481ec03297a548b152c6b6040f64e8d51e4b712f06aac23c82346cac2274b12ec0d61e56331c020cbb1cc6aa8a978224a907d184364564c716e0478ee6a84f98ec09020d92142ae67c890bb2052d05b055a5ac8952a08a398f0a2b2e3b8ad4c4a3035d3b1494c45098e16e2760a44ec5eaba548296524812ec569b2b08f20224672f5453a409f2ecd903e8c607d1dd61274b12940c65280aa588295991e48128a6c830240a5a6a8508ab0588ab5749d050a965641629daba514a90a30559022964e96207d2c4568f26c99204f95a0a927d3d1ac0cc89627d3335c7903254518ca331c058498a66509495749d0c74b4b70509aa0c61e4c72d49b0a714151408532ebe89a28cab00fabeaba4e962069354548648428a117451a8a1566c9760ab2a41125d49f06b22c28cd3514bd0ab0a3b3614e04d2627493ea29a625e0d61363caba514d52d426628a9e8d614b36434ea596a3c81554513a29a0f2998564c964d9909d1b2b1946639220549aa1121452252b274d309f16e050a924c57d2744ac24549034d5d25ada94556415aae9454c4d52d419429c4193a23c4b458d7d098ac613e1121351561e906528b120447ac21524b5453642d447c1dc58d1f2d452425e1e4811dc9d5741dd450c0902969aa5d851c364650bb1cd4505157d1741466996e6a84181f4a301dac64194a5597a0b3b365d85089895ab1815a1f47f58c630ce9120b64f8ad8112ca88257c5307d17c4dac605295a27cd928ac99466390e2b2584266c0a960bd29c2dc58c431161fa823022841acbd0528b62f4509521ae0e91848b08934c850d30a516e428a12754508103194a075112c59452f4638d75045253102dcbd504664a4a622c46d06a90219959435c390d322541051b1e989520b134c6393a968514176c0a5a6a8c72d4b9
private lemma k_H3_42 : ClosedState 0 238 (0x1800203000c000000000000000000000000000, 0x500dfc9070000000000000000000000000000) := k 9 17 0xa58524bb1a26c85d8b1042946638698f30d11aa31d7f0d317a0d3524f34bc52d6b2d41021fca59760851642f47d28c589b205e9061f54b05854b4c42fe4fab65185d96254aba16b4fc59cbfa9617f58c03f946bfac668a92027c29842906689462c57f56d2d0b1aba0b0ac63cd5d2741415756325e16279a5a9e81a67489ead614f083634798ba3a52f2ed4513f11625a5e80c62d9a211e5e9460ee1466c818ca714d344b51230272b65297a0a659cc758c0a5574a697a0d92943a45e827e4fa9a6896a0a71dcb758c830d113b13b32a2a89ab263068f8c9a62518968bd48c14a518b08bd18e91b1a14612d1836c57f2c26884b49eb0a5e8519aab195a010aa0acebea9a29234d2f09893d58414e17a41b069780d4b514b2dd4d63416a2a22d49696e0ab20d35534020935294831a26c89d585631350890836ac59c9f8b6a480c6a58e95742c54d53c2961e84d5bf366b1a3ebf97609f5240835248f95607f5249f34414e9a9aa05295a6c89a9aa26a6897604f58b59cd32dc1a25b8a52c4f321c2922625696a0711e45483c8c6843a9e4c4a504914f262329626c97609f1625d827c5d9b226aa49312d414b5252d2dcd10548ad36404e8d957496afe534bb5242d6535634f4c726c11606520c459520f26c93e13d5845288b2ac514574a2a92026235a96ae93d2f4a90a5b0a25ead82c56b25e9ea5a5b81fc410da53497853ca5096a924c54b0a925a9e8f20ee26c163584b58ee11a31a6a5897629216b29ab1a7a639ae10a2a25a85491f063a3ea8a6a2a210a262518a734c53c6a8c72ec274d751406a89a9025db0652d671351850d12057f58c0688b65185195a06b0b668906bf811626869274549aead89a82b4b19462c56b0a30c5946568835fd1f4b4b9
private lemma k_H3_43 : ClosedState 0 238 (0x4004800203000c000000000000000000000000000, 0x1500dfc9070000000000000000000000000000) := k 7 13 0x2ae2852f2ea5d8409e60449e6b98a898359c28c35469ace1a60e64aae65d8a896a1671e651d41026ca319ab5866aaea8ada065d675aca3a8214d2ed51614a4a5619525623c0278a26b90a33489095ad612b225572a5514f425654427d4b5ac5b45ac1a6b98714265b15cc2a5c15ac9faea95aca98821c5c93e2624184a82656b29aa882556b29a5253135d5b
private lemma k_H3_44 : ClosedState 0 238 (0x4800203000c000000000000000000000000000, 0x4001500dfc9070000000000000000000000000000) := k 9 16 0x594cd1ae0cd2e61a8698cd1d452b225b436e4586b8ad29c1d42f46695a5185e8d127d5b0ad05b946668a396d2f51f017a308ea14652aea98829c850850851d45894608327c0a52147f0a5274589462ecd10a5016c8914e4187528c589a6021c835946503190614e26c7516a4c831962668b3858a56524d762c2566684f97a35c55c9d8950448d213e2696a0b11349d16529a0b529455cad9322ba4d8294652744d05b93207f1048121407f2b45ca823499a16a1061fc20c5347f10e568b13345d9b20b13342744496e2ecd70830f60bb28c4a94a04f49f5d56327e9197ac59560e607b06326c791410a921c51c688f2ba8b9aae9e83d82ad6318ccd0b917a10e1a223ea0931294294294532acad08f1830a391e6157508f5aca51724f84f56705b87a14a55ac668cbb28c176b185249f56c8f856c27d4934426c27c3b93a1d5315d458c4c49f947574ad82a44104d8d70b2ac63caba988d15d428d574f42e428c47d410b1aba4fd312b418cd733427c27c27e989497246915b28d4b69c5449e851d5b0688a689aafe56ab64f58328c28ead93d48d9931c6441762dd2b2b668827e51c6d34440ab22da12f6dc570c71724caa20b7091aee5adc30570dad894610e63a6229a4f4ad825e6b92b28425e5d85e9e668a9216728c9e897a920c19465b94721c1e44a9ae016ca3754b51525caa22d60d1147594a327abaa62c582853d016e36a5609b11e5a85b92a438b69752e4d1142ac8368344408ae28e3690e35c5ca6212f21c5c818e4085d21c2d4b915d516d435c3453d02d44eb22604a100825187321c5c97616a2f4f3345490256b2a8e534a49460d0adab594d52c0315d4c74f53169cd5
private lemma k_H3_45 : ClosedState 0 238 (0x40800203000c000000000000000000000000000, 0x5500dfc9070000000000000000000000000000) := k 9 16 0x17231c3386485d8ee2625cca49422929daf228a0bb51435428d4555c3553b1dc18ecc864863b22bea3ea8832495a92040aae5b843895aae5d8ee1762d227ec084a5082ac63b2225e1422ba7a47c16b1a49119129420ca14c430250841ab64c41dc509aab08284675055d06390e1625c80765b8c755c9d81021e4d52ec5885698e43856828aab949354bb16248895858d6125ea49363baa24e8325410b94ec28413a63a769e85081a716d7528d3b56c0ab28cc747c13147cd51ae11f2ac26c52ac213d28c3c9aa6480ee6990e35cb70a304fa769e9310b19468f98eae85045da9e56c082a38ab956508518354b94ad3b5142e4638648106698c72dc5d8264b71766b863922ab8ee2fa10e2e4d51928faa2548ac82aeb382459b3529795615615628c9b026ca92c4d758412a4181c49509128cab514c90a88438b153c9590214f2b42b52f30610618353ca490e35d612ac0832a55127ea29762960a2518ad91f2a423e5281d4a3324bb091ab215a51956639b21332ac538062514b94ac9e8b613a146ad863a7a05152b2b6b096e12b1f4568a896907d15ab08a7a8a5b8a727463aae3b84c4c709b15a0994c4c72a428a13ab090625410698819c8310eb095a0ad56cc72ac1461362b4ab584b136428c5b83e8364c91622984182cab194f18c3cd3f144ad2ac4c467d510e95a414625653c350eaba969664b90cc91630614ecc8568c95f4a331d1f33447c18d4b0d10275495d5310559220f352c1763b8a1275495a4d5027c5ba9a4e85d5310c0942b49513542964398e0268692ad1f3340ce1fccd3657d14f13117903baa2285490d54c59b2ec29a53d310698cd1dc6caa295834c810d9544f3514b5
private lemma k_H3_46 : ClosedState 0 238 (0x800203000c000000000000000000000000000, 0x45500dfc9070000000000000000000000000000) := k 9 18 0x2c643891634d90c7030b5a3658d334214488688bd10a23e10e5eaea5a80fac697562c5d413a518ab62d1f3346ca5606aa3e488a78558ea15a4a99a36599016ec5851d8b66cbeaea5aa922822c4594a0aea5342b419ca506c8102568b55948533458afe03109a54842817a1c90abfaa22c5750b55357d17529a0548e95d4850a491f5d4a50d32d57d27433458ca893f0a552c5f5595fc14b58cb55343345a815a5197a47ca92b2ba98e0d12ec10a146564a6a3e0965eaa24882ed3f02ec912f48faa25482882c8ee0d6142af850a9aa5816a5582d4915f5494bc9d3541ae294bd02a54b654d95855d0ab2ba29e56c29c31661d4f147396b992a2d651a5604a94e4c8a95ed751a115b5d4798312af95d2ec2dc21cbb27415f21cbb2d4771510955942455d2b642a9214b2a44381846501e8ca549722d65343b9220458ca2ac83097832a5d44157d4f2449501461c82f5d4911ae4797617216111c9903297235ca90692d4a72f42a45a85cc4a9560fa27c5597a079ada4a89b2ec087254bb2d52f2966c84d96b06c8256056116b0d32ec15cc9819d7b27ec399235d2f2854517310e0999aac792203552b5acac9228f8ac86a97a1aa0c93546382ec5398e354bd23eba85ccbd5849795216528414ab5a3e4eaba05e16148c254630a9047862488871ac2a4a72f41326c4850a70438bad489997b27e4289593f5840d6294bd5aca95954504d0f307e5583198e28e5d40ceba945594853353d
private lemma k_H3_47 : ClosedState 0 238 (0xc000203000c000000020000000000000000000, 0x9009fc9070000000000000000000000000000) := k 6 11 0x1623540ea9d8d7554167266ac93b2e4111564b90b54ecd51b20d52b2514bb35d2502e23892a294d704199a1452244c9ae5b8344cd2d416cac867a8a5ca1a17216a2e53b06d0ee1430b74cd771935b4bb35d29
private lemma k_H3_48 : ClosedState 0 238 (0x804000203000c000000020000000000000000000, 0x89009fc9070000000000000000000000000000) := k 8 16 0xab0638cf6ed3b06a86a8cd28c63a8e2a62c57703c80894e2acc700659d0a50c5592965d85648719a146c786687e5c867962cb85d89989931da90bfa8e5dc5dd750d50835fcaaa9668a6200623c94e2ecc716298a7a18b2ac1122ac07515a438634ec989466a8514ab334b50344409aa067952baa8a9897605594e668c98d39b358ca190e5c8525472860cd62cab02699a344b92c52b05293e19a538ab0565670a3344cd069c9951c95a625a8065594950c3b2a3cd592969897619552c4c410e368b5444b5ab218ea281d44199e2accd2e50d13d1724ed29
private lemma k_H3_49 : ClosedState 0 238 (0x4000203000c000000020000000000000000000, 0x8089009fc9070000000000000000000000000000) := k 9 16 0x16e24a4a54519a0389ae929294cc294558b5035c7531c5ca224a53b02f87b2dc0b519a3c98e13eb18c618e11158c630f651854d75031cbb1aa9885647935d252529985d5410a4aea2a2c7828cb760d63065d5925466aa69581e4c72624ad3b5bc14e63879829cc758cd70a74ec1e64c84c8264b713ed396f58cac818c5198e1654cc13e638b958d8b01f85bb8a3dadeb88528c581c5630755bccd2b2b28d554c2e25055309f16e3cd5903169996aaca9acca622a60d3aa6988b95b41ae76d31054d312656d5bd550cd0cd5949d8baa8a1751460b8a28ba9aab285c8d55542ca0f313d71645534c45144d56d5a42242e499162a882b4470e6a76a18354a31ae7982dcd754d6f066962062c8714e519aa334b50d50a3334b967c2dc668b90b92a216e2e5730b29555c56f058afea9a6213107e14e4a8b3946baa8a99a5626214509d3b0138a64f809f1ac5da62294532dc2b25c8518b502731d3b153026952aca626a81623693a22c16eb8845a9a5d89d81c4791426a80963c8c64f98e6b85281e4a52b44c46b9766ca4a15103e146b59753341734ccb1a6218e03188e5c83198e3d85b886b58b18a58a5053aeab29414c46ba22d38444a1b3e1634c458c668b19534c51114b495a721c444cf98709d06213a2d4790d75445104496e19a5a80c6668ea5c93214531c296638d14c46b93e0b52e4989aab88334a305148106b26450c893346896e2ecf343547
private lemma k_H3_50 : ClosedState 0 238 (0xc000203000c800000000000000000000000000, 0x9009fc9070000000020000000000000000000) := k 7 12 0x172354133544d55dc55d6d0b5aa21775ac99aaa55d450a50932f44cccb0509513542c4a55dc2946a84ec750bb2d2528d564c1b252b3eb68224a88e2185225432924f5454a432c0b7654c882d8b95c4a105cb1658aee1562e5590d094215230a3ba82a2a4a0852f45d89a89eab23264cd3b2ac27642832ab6494b9444033aaa44a8a16d2aaa58b3955515730a912555c26655cacacea296d5042e62e6bb95951c565414450d
private lemma k_H3_51 : ClosedState 0 238 (0x8004000203000c800000000000000000000000000, 0x89009fc9070000000020000000000000000000) := k 9 15 0x5882624e96e07f52c1262090e1725897619f09643814c7990e2623ca96458439965682f2d08a2ae2508564a95053d0b103c88b13d162bb9312f45daa603c94a3180448f25283cac631a7a5e85e9766384b8214a712e4483c9426a82c46d19a5ca2209d5b49d81aa5e8b925c5baa606a8ca0964b97a2dcf305b93a04e10e1326692e10e5b9726982ea4a96f2ae458194630d355c870b91fcbb09716205397a2dc8b54c7b4ac29c5b84c5750864985385897207931c5899620c49b72086106b182e45d056a7a254a509d1725b858c8893154cb169c871810665532745c8a216e0ea6685692a4c818b6ac3d98e9e89527c1762745caa658ae207919406431c14263b0ac38548c767d3d08f2c4bd48c58c106a0a963340f24f80e23c92a5b8bb03c87d0fca95cc52c0a21c4ba99a0e2a5aee56414a10cbb0b59772c6c290616b0b75dc6524d6705159d5042e51156ca49120b91572dc7b0872ed2b08707b1262623c8b988921d4b14d0d
private lemma k_H3_52 : ClosedState 0 238 (0x4000203000c800000000000000000000000000, 0x80089009fc9070000000020000000000000000000) := k 9 16 0x24a508b70b7564790a592b2225b810a1e52b21aba97a4a85b899a1a66814a3a8a5952a08a114b05588321c3ca8614550d4d4a4112a98a2a66868b1a22b382c57705c8ea135590b1087162568498478ab32c63a7a9d82eea996228258d3d50c292c68276514872945ba8215954cb152c59c6685c8bd0b59a61ecb71552ac5142ad592ec510b717a21c2dccd0ab16eac8b195312551456533276b88e210e5a42dc5cab20976853d28453421c25c17a4b8e63d8399a60bb4d4ab54c31e4f44f54954c9aada1760952ec73172ac84b834c9714e668bd4ecb14ac162a98594baaa615154d771735653d09ea665344d453499b161656145653d1675349aaa6b18644c4aa60731e466a7ab6a5609eaa612e214ab1aa5e8558aa92e5c8c74ed110a08e254c6a863865c4d2aa5589596e294cd12b04cca154d495642a22b2634a8a9250c11e275254cd532c5230510952b210eb88e22229a84d47115126a504cd11132a5c55948c0e259c1725599ab1a6613225c2ce265455054b43557
private lemma k_H3_53 : ClosedState 0 238 (0x4001203000c040000000000000000000000000, 0x9009fc9070800000020000000000000000000) := k 7 12 0x266054d6d52cb716a7981cca71a21852b2a69352765c8998c88a99514cc5a53558c6453b2d4099902c5ab258cb74ac0d12d45c8f320c0a5564534ab2d4564ab97295a7e03a8f34c42dd0d5cc564b685b85b8b920c204589e69882dc5c90619d5b34413b28c0ea3194e5c8194a72c42e2102b2858ab215155d6d62cb74ac0339325398e9ea8e0b95b52f
private lemma k_H3_54 : ClosedState 0 238 (0x4000203000c040000000000000000000000000, 0x9019fc9070800000020000000000000000000) := k 9 17 0x97a8a5b829d7531c29c5882862c4a74f49904105582948b31d7314c14aac912aa8ea13f2aeaa84c8a98652dc264b951c8314715756c3bd550abaa627ac589eaa227aa0ada26a14762cb7aaa4f5590498a75c421d7f2869895a0930f65b8538b89320b98ef58d5155475018468aae3bcb51720a292f614891a2aa816ca316a0aa985514890a3344b751c831511a216d15952c99aae2e614a6888951cb73cd0d04b8ac94d62cab08116f2ac8696a04292e28c99041aca55972159286268772c42d45b862cb7a760a71333423daa6b196209a0ab1cc40aa62e40ae558a693d2dcd15640ea16c15558c7f2149919e12e2ac28c559325a84d46895633cad0b3906133564096b5a8ac585fc9932a2a651485026a8a3bac65b89d8a996a4d4b15442dc10e5b8e214533e4393b16c16a2dd511623b85a8b13657155c2c403a8c65c9320ca134b129c0318b65c93207530e2d962518b888308361c39aa8822483146c381852145928c0315148920c5f01fc5f20c3d896c596ea382e4990164b9264a30418f608362d8715108b58d57051ac6b796e77a561621355fc27a62d2b1e658ad2056932a393d5442ca4d4ad0f30568e6b786b26415a559b22561062ac6904c8cf2b45b2e541048cc751c958cf05059f296568a8a562560bedc8b295b0b2aa60c663b4e43a8ebf828e5545f13f2562d4aab7233c995ac0a3b4651b320835ad2b2a6a68a99e698832cad02b2c41165b8cb2040a91b241b3e33eab80854fd7f2b467c1cd574ad8b0364571cd6f2ac28c25c48c48c5b22c2c45b946ba810aab94b2dc116a999e419720ea07514a2ae18d535fca395a63ab203f87e5182c53f19d2622dd4d2ac26412e4c89195628cad31c2c40acd10b38c22563ccb11a2b4805355cad256689815441b92648313f0ad33d7f29a3cd3154c3cc2dc2314d1cd6f58d1f
private lemma k_H3_55 : ClosedState 0 238 (0x4000203000c000100000000000000000000000, 0x9009fc9070840000020000000000000000000) := k 9 17 0x58c27c50833c698e63585089e97820d512d223e4ac3162b84f9069f81d4834d4a48e60bb0f6068539a63f86392e4381ac7d1120921d418c0873068f92515d4d204d5031089354d328c25c5080c64b8a11ac27a5e1aa14a638d128c30628e6a8ab62c28e29455b162b94921c85027c4d20413eaa91228420c102449460cf1a22a9620b14fc2c54908fac65c54b6c42242e2e4851aca3589a962cc86204133c6981d420c4fb2e44843a56888154cf2c449016cb10b133c6aa56345691b422420cb71510bcaa2388a13544bc0c63690e6780a5224872ec3d98e5484f84bc2d416ac2892448eaaa84f8ad1110c727c3025195aa386c4ad55d2515717112e1ec6349f956b3834c6896a0d6274354698ea2b55717151ca305bca9aae4fc6d2c52b05895a3bc97897aaa15514697a8694a762e614e5480f628d25246a398e25e6780ca2b8ba19e14a48d7302a45d11e2d8308d24490e0a531ca32ec1ac678d307102a40134c67a8212f214434949a633d850a0a4a1412f46787ecb9124186a8ab99e15155c1a69293f51d671650b21571472ed513541b455c9f9060da2146b2f4a34ad45019e568d1564870c71a229a50575296518369620ad1a2b199f05305da2247cd111f2b54b031c9f09f34456a96358cc92504ea2247cd10d5018a2247cd1099aca5552b5d41aa5692b564a305d85197a3446d2c54717f0b5946ba8a38bb13e0852ec13a43906888518194a32b51f3440872d4ac9462c52b4fc67c6a85184b13e2ecd13bd31
private lemma k_H3_56 : ClosedState 0 238 (0x4000203000c000000000000000000000000000, 0x9009fc9070840100020000000000000000000) := k 8 15 0x6c8a0975296518958f21aa18e1762f48513a0f22742f463b2e3b821c831e6688aca56888688ca9655650d4fc2b42d4639aa1762d458cad95613d27e5698ec583989eb2e5dc2eeac94b5fc5052507f3cd530565752fe9f94116352d6f47c02f94e2dc7931c2dc568638bed3888814e9e8b14442d448cc75d4282a5a4ad390e0d92ec5b9e612a54c1234f4791466390d2f547147061c3b8ea27cc70398364892ac751e6c59535543453102498e0ef18c18e3997a2c47913a9e8798355472ae69815656aae51ccb0b791e04295a439565e81b2a095a146146c5831b4ea38ef31d250bd068aaa3cd2f0f34fd29029cd504f90e6896a0ef29c3120b2b4aae4fcab2f52b4ec24a24aa3931214085435414bc59c495590a3a4a25ed094215759c2ae5d8165a751d250a3a4aad85ea56a082569ea8e9890e2562a41524488217a18e4489290d32c47a8212b51c1f486a7e989460ab2ee988184bd13148cd925545
private lemma k_H3_57 : ClosedState 0 238 (0x21000203000c000000000000000000000000000, 0x49009fc9070000000000000000000000000000) := k 8 12 0x53cafa963a415a31eb399e1a25a8c74ec49453c2fe5a9d2ae84948105e8c727ca906393e25e5a89d57453c28c58aba18ec09b29d8204a0946062262428d308532ce9514a504f8a796a9d8a793b5442763484b8a7284146b18698d53cc5d851a564282569f9461254ed2f2a404a1193aa29720ee0a51e45881e54f25e5b8c7574a280a124c5e8bb53caf8f21610555542c2aea6aa78beabe58820c469a615553c0b159cd3674cb0699962e53b4bca90294bd15a3c8158a8a9e1e41e4e99760aa494bd2c42a2658515512ed2f364d7
private lemma k_H3_58 : ClosedState 0 238 (0x20400203000c000000000000000000000000000, 0x59009fc9070000000000000000000000000000) := k 9 16 0x17a4f8c74ec16a31d3b26c09b2c563058c793655928a6b80c931c31c2896e989360772f4a293b2942b23c84e89b176589aeb7807f52d5d4c44f53b14503246caee6b86ca8ab48a59451b2989116f426c1762d5455dc1ac3644eca28ca5198e1622c26c835a8a6b851531023cc929c4f44f4a331d3b0b135c9d0a29521ae1922f54b1ac136a29d2338a1826d714ec159574a9047962564d935c795d428c3244c4cf26c17a988b904ecc919e4e84d8f2bb89d84c4e9515a729c1455d4a30a54f4c70549454f4156ae81924daa66c85c93a589aeb1834eb194e15d2a4a29ae69abe05323c6389b08f1222224da622e42ea52856815a29aea146cc94a0bb18e2993698815a4c561096a5812247aea589ae6c82a45699231c3762982c2d98f23494a0651e408156479162548324b1274d75741aec093b02eadc9595849894a17115f296c2a762f4b90529b24d9461361962f58126274a8aa384e81225557305e9e61a6aaace16a077325755dd3b2942a414a4e99232c574156ba9b204d9b2648bb275770d9564292b08a489dac22844f09d9222845d514d709d96a05b2442144eac2285452e52f0ba96a16a9d82a41221264488f5d44e9b215d244b54eca503c97f5dc2c25c53b2b20912c40c42c497b0a4f53b03f156ac83caeeb49520ad196ba81222a89d2c497aee15a1622957556412e1e46f58cd935d57
private lemma k_H3_59 : ClosedState 0 238 (0x20001203000c000000000000000000000000000, 0x5d009fc9070000000000000000000000000000) := k 9 14 0x10d16aa7859c9705892e558b097509d5345f40f26789d435512dc172a883e8afb0aa685b8bf98516130abe97355d351854f5630316ab9561611ecb9535593340398aa668449b2558d306ca9a0954357327aaf8b0866afa64419aa8a1a17a32258ccd5354f02c4cd1b2a6ab26b819ad4aea04fb36b09670d71613355d54416a35cb90a51aeaea921ae14f2b25599a9e82c2ba94953d0d4bc0d75454f0a7aa25050d0bcabe53c13f0e2639562c45749796e66a7a918ba814e644bcb325ed752d4664136c89792f64ad75364256ba804d26c9f2de0c727cb95d4b505c56f5d4d951c2c42ec0e4bd35c0ab19c952b248826d752d43162fa95aea66a9e02449f2f41ae4a956ba84fc12226d4d57c2554f5d4b50504cf8ca03a528b95940b75945aa8ec68a394f1790b896e2e5470b7172a7aca16e1d42dc32875275615d4cd4341d24d82944d96a08666af21ae0a594a2d59726d91034ad5866b62ba965534335415cc32c5b85fca5097244550749362449d1750ba96215323d591e4d90b717b5d420cb53354f09db3657c3a45893a36431c192748b12742c4d926c0cbab2cd95f2d4162ba9b24885a82ea4888358c7995606393a558b55c4cd4fd5d0aca7e2eaa780755c59704d98ec882c5a7362a78b885c59757d3f5749d4f531
private lemma k_H3_60 : ClosedState 0 238 (0x20000203000c000000000000000000000000000, 0x5d019fc9070000000000000000000000000000) := k 9 15 0x2e4544d702d2a99566b816e28c810e63b99ab1aae2ce1632dc6c94558463c334d95441626ba92a782d4d91612a2a7a8e0b79a73346cac216a2f427eac8b08bd57cab012a5ea8ea89aaba86b8334b51b2a781362e5752d42dccd1b2a3a9a16304c936b7829e4fda75942a23289d51c2a2a3a9a4a864851d65214cd5d40428d65c97a524e9514514ac9632be9ea6204da8e98851cbd04b9b24d8ab8548bb09f2f455cb75d4d7091294950972c605d4c42ea98898a9e5b9572141024d8ab0a319e5a9b266a1a060c853355506c8a7a5e6ba920712a22e4054aca32ac2554cd5d43642a40ce3889e3356102dc5d926365612924e93f4bd45086a8a05c93e04e9922e49f2ac54cbb35c1265596ea785455529e32a14f24c1fc832641bc435532acd7172ab82ac29ccb0a724ccd1729fa6a0a88f251486a8e13d2b26babe1d25654f007f2a44e98eae835cb1ae60a935d555145755157c05cae265cef2dc2be1af33eb98afac6eb93e6ba9e1220b724c5399a28c1340a62fb1633263d4f55412a3a5992f6a2a8eba835cd918d0b0a8eba99a0912f4658cd1b2aa82c22dd750b73354f5757f4c523
private lemma k_H3_61 : ClosedState 0 238 (0x200203000c000000000000000000000000000, 0x249009fc9070000000000000000000000000000) := k 7 11 0xab5841124398e122648ab843ac2978b094329e9a832ce94a410d5455905e8c743494a8a5c85485c90a1566584ac990a704e95632ac2156ac8b0a5ea28aa8a7aae29c2ac1c4c704395a20ccb0ab0a2b4ebb926b08a98c90b19552ac64b2aac8554c95453500d6caa1aa08ac8639562c53d444cd
private lemma k_H3_62 : ClosedState 0 238 (0x1000203000c000000000000000000000000000, 0x24b009fc9070000000000000000000000000000) := k 7 12 0x1a25a8c706c90e19e355770979a25a8c70344bb2d4b14c45a41d2a48ad0a59262c4f357404d97624ca3031cbb1625193a1765fc9796a0b552cd95753112f04c83d4f4124e94c42044382f46997674b02a294a10d53c14f47d3529aa885454329a13613a9594614a1c9214cf17a74866cbea924ed2f514b9
private lemma k_H3_63 : ClosedState 0 238 (0x80203000c000000000000000000000000000, 0x25b009fc9070000000000000000000000000000) := k 9 15 0xaea92058c9596a31cab0b52c453a9a0c72ac58a7a66853c5e4c8aea0688cf2ac4caea5a951534b90b4aa63542c453c0a095a43a9ebd8bcac65582b49509332c32e14d5557721c1e6ba9bb25cab15715a53aa62a627a54c5a4beaeab198e6680cd2644e8ab2453b2b22b21596044ed51334ad08f0cd1511d4589562ed4f2e535058d752d424c0f32b48718e2ea3a56b2b2a88b5807ead96b5f575364910beb5a15a6442b256b3254d51028e5686ad6b0215a0b127410ead956be8c75d4cd0d699a32a0ad56ca7b4eba94a28e31a06331d7536463414b2b4d95fc24c6c89daa2ba92214609daea3cca3544b90518a70b919e5049d95627628cc75d452c21c6382ac8718ecb8a59a256afe66aaa0830772ecb50a318e13ab19813642ea53c772a420c282c59554447983a58b2b619652c74afe0bfb26519635d47995a0a65d43c82757528ca59a21e60b136454cb54454f24432c39829cad1524e8ce858d7d2deba81635f4a995a43afe5585196331ccd5742745ac2d6c894b2741536357718ea89220ac9552958d1355442ac28cc75d4cd4f531
private lemma k_H3_64 : ClosedState 0 238 (0x203000c000000000000000000000000000, 0x25b809fc9070000000000000000000000000000) := k 9 16 0xcd56c544a0aaa172ac8ad8b11630d351da72fa15925e13b58c69b7e61d8d03189324447962aa82445c8ea14b58d352928681963a55321c196a984985389a2c5971dc21c31a17628d6302f44d6055565c77055aa6a794a1635646a8d126d5d0ad94f4d421c34cb50a731c1d231a3a47714e14e1aa33d9731cbb1923cc9b04185d8678589a65aaee3b819c5d8b565ca714b27a63922ae93a191594b0851d9b0ab24d751650648c72ac564b297215628e9a96aba8324ab0852e451cb56350d06395604eb865196205587729eb19225aaba0cb18e558b14f4cd09b0b556419a55aca04e93609b2ac192558bd07c1564d8ea48aea1762d416a4185aaee43826cab31c1d0489562f41562f4911d4b28e2ae827c9114a18e10d53c31ccd146ba92f2ac5a85d4932c535010a2c87904a82d1643c8aa5e94a2a62ac26cc724555365310af85caa25053b028c53d7d2d4cd074aea19714762cccaea5a9512e54d27a0a72ae2d2b397a29a16a2a28894156433c5ecc09422a25ea8a5c8558594a08156acaa28890a5c8ab8a7a225a99a8684d82f587326172699220a34bc25c51867972355752d45d428c79aca1dccd16f0cd61cd90594852e45d4b696a1721225eaa20ba89b2d4973650d14702f4872ec2149d6ec2f453c286cb92e2c653aca16330e53ad60bd34d475d45bc2f43658754413612ece9b2b0a5ea282f4c3a8a5453d4c52b
private theorem closed_H3 : ClosedState 0 238 (0x203000c000000000000000000000000000, 0x1fc8070000000000000000000000000000) :=
  (br 120 (br 92 (br 104 k_H3_0 k_H3_1) (br 82 (br 157 k_H3_2 k_H3_3) (br 77 k_H3_4 k_H3_5))) (br 135 (br 136 k_H3_6 (br 144 (br 166 k_H3_7 (br 150 k_H3_8 (br 174 k_H3_9 k_H3_10))) (br 148 k_H3_11 (br 150 (br 82 k_H3_12 k_H3_13) (br 152 k_H3_14 k_H3_15))))) (br 144 (br 67 (br 21 k_H3_16 (br 32 k_H3_17 (br 43 k_H3_18 (br 54 k_H3_19 k_H3_20)))) (br 72 (br 71 k_H3_21 (br 85 k_H3_22 k_H3_23)) (br 77 (br 65 k_H3_24 k_H3_25) (br 82 (br 146 k_H3_26 (br 150 k_H3_27 (br 174 k_H3_28 (br 154 k_H3_29 (br 158 k_H3_30 k_H3_31))))) (br 92 (br 146 k_H3_32 k_H3_33) (br 102 k_H3_34 (br 99 k_H3_35 (br 91 k_H3_36 (br 93 k_H3_37 k_H3_38))))))))) (br 147 (br 134 (br 90 k_H3_39 k_H3_40) (br 146 k_H3_41 (br 148 k_H3_42 (br 150 (br 162 k_H3_43 k_H3_44) (br 154 k_H3_45 k_H3_46))))) (br 150 (br 77 (br 151 k_H3_47 (br 159 k_H3_48 k_H3_49)) (br 107 (br 151 k_H3_50 (br 163 k_H3_51 k_H3_52)) (br 102 (br 136 k_H3_53 k_H3_54) (br 92 k_H3_55 k_H3_56)))) (br 153 (br 148 k_H3_57 (br 146 k_H3_58 (br 136 k_H3_59 k_H3_60))) (br 145 k_H3_61 (br 148 k_H3_62 (br 143 k_H3_63 k_H3_64)))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
  intro c hcent he0 he1 he2 he3 he4 he5 havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  refine use_word [(114, false), (123, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (113, false), (124, true), (128, false), (129, false), (130, false), (131, false), (132, false), (133, true)] closed_H3 (by decide +kernel) (by decide +kernel) havoid ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), he0, he1, he2, he3, he4, he5]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H4_R1_H2_R1_H3.result
