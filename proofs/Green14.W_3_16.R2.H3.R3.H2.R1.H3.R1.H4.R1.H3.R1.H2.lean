import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H3.R1.H2` (i=3, w=3, fixed=[(94, True), (100, False), (103, False), (106, False)], or3=(115,121,130)).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H3_R1_H2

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

private lemma k_a_0 : ClosedState 0 238 (0x1000000200cc000400000000000000000000000, 0xd0030490000000000000000000000000) := k 7 13 0x1420b71e4c1051a3e1352b23c8518652e414624e598c626a4a47149482a26226415030a492949c1532522a8358c6aca6a8a80ea1ac4b23c43a365882a48b14a23a828588a145414610220a6395320cb70ad09ba5248ca32a5092ec2065c80ca4b972305430b10b94d455109146204424b907d304b71050ba92f28c04bc632055d28d294240354a4589ea4251b2a4a7
private lemma k_a_1 : ClosedState 0 238 (0x10200cc000400000000000000000000000, 0x1000000d0030490000000000000000000000000) := k 9 15 0x10e28c4b84748d24431c1469194124e47828c4fac23e80835842dd4f14c14c8f28c10248827c438a623ca32ac2422994a5c85184854d0ac23e0870ad41534210b7029ac249c9eafa929428589289104593e1065b81dd2909da8a399460cb31c0e6639161215842047328ca104f8ab25c6384f89713f0ab96e51c410cab08ad28cb916102584c902b088212550cad01f4a3204918ee48a16358475510829561472ac9191311c31c8d49c31c31d510a915615a21cc72040c60495648d2ac18c18c468d64fa4294811c8b12309110a238a90488d225224423ca511c5491620c9f044d2327c2b40338b69098e4f87211e549960ba27a27a8e9294140945f45d0a8a764fc81484ab42c25c1161ed0b11a63a3e44851c970970810ca2b4a342c1065196e07311c5b88d151021c5d0caa08820a1a5247d0b16e4094610627647c94a162349715e4c81588d0104810ac468104b92dca30908564b94210608318c1cc1cc6322c0e62390a8588d224019a7626e3189b8ba519020b630857808388251902b08421021448547404a31823c631511740fabb8028a88c69d8ca51a3e0a3a8a12a365494e1212944f828854d054850b09f88114e0464fa161c82f81cd0b29c0d221643a424f8c604faf62d8948092d28e6184ab03f29d212341028f84148b1029380ce4088342c2b0242b08920615f5251f410b14c0947712418e419123980c2c8a8a216908d2468338a3033b5e54c0981854546c1a49190531c8301b9464096e50823481021c41a361d8650509022ac3708116d4501743701daa2438a520418c1f5292aca32a4bb
private lemma k_a_2 : ClosedState 0 238 (0x10000200cc000400000000000000000000000, 0x1000010d0030490000000000000000000000000) := k 9 17 0x2ac859052442245382ac8914e0ab2254f04488d5652745422462a0e5784d49191e2242522764a55f23493a2a08f112558bb46cf508f02b83323c8b04488f22c9f04684ed791cc970938d24896607a8aa9482a89a9235e40b0959674f512414a52479468985a8b101ed2323c4193e08a96e2cc0ce46846c8d11e7b85b8825582050b16e53a3a3e8638b306b1124f8259560239128a844a1611213308e19c890ea8a90b27c144859052c52703588927c27cb144c91092af211a0b5490b995104b57c8d1891c48909fa6654c1cc47afe94823c5dab2159585290f308f1c42664ed5901a5592ac390de46912828a881385993e245271232351308d41caf03c9ee23e4483e85251d282938714548d85da0e7a98207331c246638b542c828a4815c6288956515089414910890ab42c29c448be9050755341e53542d3b0524bb1a5452944d427a16eac8d21e515038a6a2251b3d411a7b853c315434d431c16231449155591e409711a9d80e58942ccb06b0d223c9f225132841065791f014c11edda863182467a91e21c7128c12e478912ccb109f0af01793ea790613e1061f4972ccc512912d12d246b885d544246a18c60e2474919667b840821cab29421c2c295a3a538a282e8f31cc256a28f611327e4187b27c23e4acc50f65b80535bd731cc0e6b394f4ac9f83689d802a19564b80a63e8f61254ec93814d7d12724ac79020d607553c20a869a9564881cc9f12e6389f803d1c51d20475025c5350cb100f063c3d28a4081c8752dc6509a89f8c72047513f1ac4b44096229812d66406a3a4083c84fc4282b92ec7935205291056128d0b09a8c607ba8a3d49729c25cb705090663a361ea48c24401e4788114e51a6a0a34d4256558a347412e53a8a8591f41cb9
private lemma k_a_3 : ClosedState 0 238 (0x200cc000400000000000000000000000, 0x1010010d0030490000000000000000000000000) := k 8 16 0x2163184793e2cc4541ee8aa921624ca4e20a16e1c51520e5789e87b89949c389073d421c57844c44c226b087a215a1204ac85b82868591358481022cbb20405b2050b226b08e23e8185052bd1d0af09f2240458fa21cc0ac2308538892051b3d408b44c8db021760569469aa2609a88b2cc23ca344c73159029c5711e458bb5fcaf45411608d564a344d2501a4b5266558234459125d84dc8b0336478b3544f728d1303b05b0a357c8d16149d153d4b106101ec55ad2b0a5650c2244b8c73d40c620c3d92e92828d43050cf728c478e231409f4cc8301712f631aa24cc8128cf700d53328cb13d428c13e419123151d44c08f4cc93ac212d1333dca363c14559ca31ee5b82ce3dca318e99821c25c07a569462e9021f5454950b2e407958428a18cf725e8d82c2999ee85840a268e8858588598b5264162598359064fa263988e84f4161114895645ba3a82889961454af30529
private lemma k_a_4 : ClosedState 0 238 (0x42018c000400000000000000000000000, 0xd0070490000000000000000000000000) := k 8 14 0x4a8ad21c27e938d25d8a711d028d1f2161762c53504497627d5d49c8e90e00eca751493a3641c8e95e1060e4574c508993b50408ea362081e902a0ad24494a54824a49d5d27e85851c2ac4951d11d47d4927e858d613e041aa656a3e06e25e47cad46c204a0a3a5389b90b0ab0a08d25d54514529218e438a52a42923e96e8f824a409415251d0129528d818e9e93723ea0925063a7a27a989254fd272ed0903d95616652846d27133127252b089291289830a99a262162c25453527e9384f52742563041d415144950951c8308d94a0419462248702fa8252a4e08924a8f846d4318c28c4a8144a512a9fa4e849761031629d843925028aba84a4e24e9493e6c827c8323a14e0c6234d923e10224aa993f42d0909f09f125098a3e28e92aa64fd0b08d88fa8e9e91d23427a4949f0a14fd27424690d912755414e458952ec49c9f093a3649483a7e25e44c4948d0e2a99032bcc1
private lemma k_a_5 : ClosedState 0 238 (0x1000002018c000400000000000000000000000, 0x4d0070490000000000000000000000000) := k 8 15 0x28a9096e022d2327c5d8c4808c4c43927c4c8d213ead8fa29e02093e6cac61da4e4384ad7d07506158453c8e92e15629c854842421271ac831e41024b95601c90e91841902519b25c8468a708105d95a2852721c0852b48318e081214ab2e451423d2704bb1e3782d55f28a49d352bd1b0509060508ba4583689720c9f040a9e0ea9a95d1270b10aa9695a121364831425184f91d32c11620d2d2362c60b31249f04488256aba0ad3645aa6a0890891949f484af0970af14608daa64cd670a147d6320c57424e85a4210a2c52d0a13dc9f028c814851d1cc3646289a86b029e3a902515213dc204102aa9060c2569b226a589460d629e6281d4a33647b04c8ae8b22854f0588ae8b2a785e106474652ccb9028d851944b44b42d46928abf836ae24f890a3a3ea262422423e818c1e48329c23a4089f92150c9a9460a7214ab2e44d40faa2a420891bd1d2bd07
private lemma k_a_6 : ClosedState 0 238 (0x102018d000400000000000000000000000, 0x100004d0070490000000000000000000000000) := k 7 13 0x5d94aa692d13d24a25a4a8a384aa5eae848d854fc9088e12a49411b254a70c727c24e91825c5389f1a45ca8e418176a492148c2e54728c1122052524255a863181455756320c4fcad1212c654c4849391e0621d44947912e5c93e1312825281a4a551408728c164a55146507708fa8a494a5204bb01a4a5121624484485890a55d55d022c470aa529475351f05ca864c44ec215315f42254d494ab42c095575490854f48d
private lemma k_a_7 : ClosedState 0 238 (0x102018c000400000000000000000000000, 0x100004d0071490000000000000000000000000) := k 9 16 0xa79252e2123282a193d47447c0e66089092ea6857ca393e92aa6141242a6a7e0d227ca380fa518c112e8e851a8ea4813ea2a4649d3f17113d475211ac24e2a4c706086d1a417f1248b294b719606327c11d5a449242558a983046914a5596e8591224e25e1461ed2324e3a83285152324ab8848d6151c28e9e92d1d406323c8b1564493e28a4b4ad14509396628d4f12726e9e8558b314616148412a25da12f21e84b896164610a309f09f28d231ad49474f7051d2320e4f84094605504488b594651652147d0f708b07921c4290605b51409a40aca3e847431aa0a7a9091252820e32a4212120d1b2bca900fa63a8e8e8528418a351c31d1d47c08147c9507715644a5e11f1f40123e8a29212948148cb704494a2841a448ca15142425280c23e9522f234a8a32824a14a90abaa985189894a14a27e4aaf20690652a4a511f23a2a89a03e8ee2dca311630a8a40824ab484fc9ea8a128a347c012b3e2f84196ea994327e90849490a928e956858ad84f8ee29a5292508313e14a2554125e28285aba09198e46d8524a9f848d3711d31d2149cbb08912a0491cc4a89f13d21cbb09928c1a4558a325c51451d5329209eac69f892820a8a17625c630082a2ac6418e6a984f4bb5251f0a1a824c447c2b553131082a4a8a49523029a5f43908ea98a290215347ca19565da42052ace57d4307727aa4a3a85823aba90a2424a8a391d4948d08101f95615c690f71f42042b82fe514612ac2b8d20b6529761020612ac7d3041023e9465b82a29190e2e423c438419722bc852a4a7
private lemma k_a_8 : ClosedState 0 238 (0x40002018c000400000000000000000000000, 0x100014d0070490000000000000000000000000) := k 9 13 0xcaa19370c529450c9190e0408faa3860a3e968b3854a6a0690ec3989790e2953d0b1a92a384a857cb3a864484585388921c121224a92953d0448faa3976091aaa54854a9215e2a52b12d2429a9ee18d14b29c50caf48413525c2045c94e908c2043902538af2140b293320561282a2860c831674cd69043a7a09699a425498a8d8a289f16e0bb2a5490a29769a80ab13eb090aa28514c0982a49353dc1521523d826ab09311f4214b92ac294bb4ad3309f0812ec4485148f0a7b66714ab0752048508318a3c8184c5052ac24784c5331355842058b2ac152c3859d2b1612be93b1aa28fa14618a0750f53520427c518529021a454a8a0408c29d92b2ac8701ea66133276b094604fa86524830a528c792e52142c12d504c500f2b09ee96a6a07b53cb981cc529661025b85285e53528c12d1cd352cc5b87a0b316e528172598cb53c9712c2829d8a0a6e4f9ee08b25c184a90c50f723c152478b91ec4193e05c87a7b80f4f70810792e475584a309715723c3154532d0b48513
private lemma k_a_9 : ClosedState 0 238 (0x2018c000400000000000000000000000, 0x104014d0070490000000000000000000000000) := k 9 16 0xa2ad22e41466c89894a99814d5a4ae9492945ca8a93812e62a82282a380239766ca82528a149c1d45ccbb4c51b013e0814d46318a6c92d2e52340c25c1dc448ea1035cc2a24c4655fcb893e89802f9664b89544c7308710a113364811125280ab2954f5040e240815436902478a090a518c72e425c172518ab1d444c890839462cc44d411134d426252807521c410eeb090728d0b3645148998a23642c21440a8a539061354dc5142a4469729185281c4a911a5ca1614126a7b82248f17285a2641c2140caa09353dc1b23dd3540c009c651d44491e8984794a14629a3c972859075fc1ec50caaac21462ad4f0a7a4650c9d9310d91ee5c80d69d9ee57a062be2a20651e4608ea224f70f70f72a4c544c4d42bc52a8a83ae24f84b83d8832940c51cd4507310e0f25c90622c9f0971450085c53654d09d8eabe94a5584f86c8a28ab3dcb904ec4b3dcaf40c27c55a0e15e15e31d4146d2b0870951c413554d1f27aa282549ea6a2821ee9aa8a57819413e4a81da4639a8a15f13d4fd7d0558d2a682821061f59b1a4d90418ca2629f95210e5aa8a26a2ba20422c4fd231cd4549ca542c4d40b5afa5350b0d92169182a50b4d545295072ed21
private lemma k_a_10 : ClosedState 0 238 (0x4002408c000400000000000000000000000, 0xd0170490000000000000000000000000) := k 9 16 0x5647913b1129084fda5092ab2b2895afa555292c412b2eaa39410558af2442444796ac491208f146bf91b4a4d10b10705531cd210b111d504590a791f276a08a38798398914ec9ba4217f2e29091d50589224c103097d48430a34a5223a13b2a2338122c4a92c2a822829898204ed49282b29293dc13e458c11d42ac89344112b28518a3931594a0aba09f3dd3f4240c25f52106913f5852909f1293dc22c488ea1632ac4f912688a3890a3a0254812c6c4a92265413042540e87baca26227649498afa157615415741462b4f74fd0911c5f4137615415740ab2c42c47b9222054152413e4fc90962028449584b19162bcd14a4551290b5aa20f35048ead215557c4cd614a5210475511513448911d5a52b1c5270a7097020c8b54c638c2282369120102bf840a8ea09591555d06154c176ac8368b5224174b0a529094209392a3dd470a390291863812a4498e8f92724a08fb522e810663912898f71a412323e8492a0830ee849422a8af50425c142205591a402795627c690fa45867022d1331c972252106912129c254754c4c1098a122429484f814c570d21f48b0608d22bc83022c834844a9564482488983a892bf822c672042844a84b9168d9ee6896e1592e29d9231250a357c938c297d0a357c938aa09604929c518ea2b4614a458430834929484a102257157c1515c4ad47c938255510914948d92751c0874fc22d5328454c994a42dd234248d
private lemma k_a_11 : ClosedState 0 238 (0x2002408c000400000000000000000000000, 0x400d0170490000000000000000000000000) := k 8 15 0x4742a656d4125e0c72943e9161ecb70a90286504831165689f54c68a120a95541528eb1290a5207d484848d11091a25780761882d23c3446b068a123a93e0449528e855448c4f2442a51d2bc0e623c7516b0ca3593e3d85c411d10e3a90213e489720fa548a1484242489a2518242309522b42a42a47710e5181dc4495223497009e8ea425490923ccb11d0849222b4611090b0a42948ea599ee02a53524603b9527b91f5c49102a4914d49183dc9113528257ae209aabe7bafe4f849413e2cd6f4eca0aa21468f9e69089a84b8b097f27d214a40b33cd21344b1
private lemma k_a_12 : ClosedState 0 238 (0x82408c000400000000000000000000000, 0x600d0170490000000000000000000000000) := k 8 14 0x8d8e254822d531a28482bc55a8609eb623895290a521165a41163b8948fa0ca0e25590608e94a389129084882ba6a0ce27c8d04588d9569495250824489033a8e48c8d12328e54a122464240ce2bc830ab27d43304bb08d9523041842aa54d7d2829193509a90566c0811f447952225552569982eca312e0bb50cb69351e42eca902ed431c4b54a40a611e999561222eca347d2109491f484d12c457c28cb6a42246081514b4a5220a1532ba9e93309b92b4f499af691830483205212a4236b485c81550f529266b09522c5214d4a7
private lemma k_a_13 : ClosedState 0 238 (0x102408c000400000000000000000000000, 0x608d0170490000000000000000000000000) := k 9 14 0x51ca08485271525582d29e94151c002a095a5b818e5b8ab51c05d50c928da2a49f0a9a0a534ad4a424649cb31272a6558254239160f622cb7011659a4eae9563385052723e1321661dc8d152b8849cb351c910479160c65584a492a7611a2dd23010e10a824955d09b91e90a4e3a891824a51a760632ee4fca30f691ae23593e022d532351f05b9162a413e468a94fd2904f91a575252b4f70b706315354505012252d472345ba0a92813f2a62a942468208908a61cc894a416e508a909ea4a1422a52926e8285092508b4dd4746c0a9194f70a103e8ca54a520652a55b48c09250828444a0a0e622529544051c1daa6418c228ca10459566096e09490621d4526225227aba86a20a098876509062424498254a3e24615294848a3625205d154488a9414c70afa0a06316ea3a4a4c447c2c26387ba6ea1a82ae8122a697d51c225415244a4286a09231054a57f129246c6a429397615e08b0c2508895440da508995b42a65085b04189f1b4106a98c26084a80c68d8960461296945d5eca89124585d9465b89483c823e25aa682a8e0829028f811b4fc9790622d1f51428a414810ad93120c65aa69495a2764a451d2327c07a9085ed23194bb2a4a7
private lemma k_a_14 : ClosedState 0 238 (0x2408c000400000000000000000000000, 0x618d0170490000000000000000000000000) := k 9 16 0x1a216211224e2dd411274c4c104787d2c41060d25da7e1355a4f725e949528f83e85d879a3a5748906397611623ca70d407a2aa0415d51d3dc12f554be9568f912388252468a92ec1540c29b91f0d4a70ae8924494223a1ac18c348a92ec081544a929c152266008aeada9554dd512ec23c48893aaa2a69b9433dc2a62a254cf3122ba848aaa8f9126088f854aaa14147c9b8a980d58f4a46f1614d4bb03c8e209aa6e49c8f0e63793e2aa54c4ed510a4aa247c813ccb1094826e504f32ad1f22427c3096268a420f303909a2349103184a30a4204491a1c52128431c0b7224bb1229089084897629d3130525050848a0a475510ab0ab0b7655531350a90a94d5330a10832a53d29c2a64d48b0e60e61354f48b2bc5c41d4b8ada13d2e2a99e609154d050914d4ab15132cb10458712bc53821c951565884d56928412211d22569089625770474894f40deb4a665789f853aa226a8f90e549761492ec17654ae2149554b8a5e1562ed05024654a6e4f5552928e850ca98d20c215554c91976474a94d4f74840f308e9069e9332a4c10f327a26a0d260827ad49891c4609529097614d3cc918484910458e254a6a58a620f60d603189612aa24483885daa2588298588c608f2d41550f48911ed8811d5c4893ac171224eb69423c55674710a707b8aa2bcbb162b0814eea8aa56807aa8898aa6c7818e9e90523a3488e8fa2e5470b08fa06915eb18308c48e2de87a1b53501c4633dcb75a41844384144f0832464394ea295215213d5dc890611d40224675dc7d08b11a57850d352464395228647ca12ec2a42e8224a916d145624a11c52b08d2c216750c102a8a66548d1475214a51b
private lemma k_a_15 : ClosedState 0 238 (0x42008c000400100000000000000000000, 0xd4170490000000000000000000000000) := k 9 20 0xc29390e0a7514226a884fabac49d614e0bb3ac2ec44922a081332b241c8d2ec1075655d224eb4a4c113f05b8ce2b5470910a52b46104f91a2dc27e56814c7d51d0b1ac22c4181275856320c1d6b182a8398912345bac220812525049634b180e69b91b23485ac225eb98a62c227a6084dc9ea4e05a9491b58c7757420ca189491f0146398a5634770a34f5271540acac63994312c1cc2b847c835ac6f03b8924091a10254a7e2362169291f5243122f85ad1f2522a8398129631dc252b688d9290eb544a1b4a3782c2248e64091a21608b14d1f23654aa65d849c139562ec27c03b094ad1415d45d1825483ac52aba5b91208f51c0c204b1a475a7a0d244a8e4181cc234251d6a289e9465d94e848759310539d629412231d0b0859522dc8914e3157f27c18d49c79028a3bb365fd270a94c4910468c54fc0d21248d106608488b5844afe0eec6a4e112585375442a441d71107635330a9a6e4cd153ac4dca88530a90832dc890530b72257f1311315840c2b993701a8c2988ee28627e5e51f2258d424bb05d8971e40299529897614a4492279a4210928c5b82cc91051a7e24ea3a1216e528ae08b49c30411e8492213e45a163585b88d224d109f10e04fa5213e909d609f4a513454b1
private lemma k_a_16 : ClosedState 0 238 (0x42008c001401000000000000000000000, 0xd4170490000100000000000000000000) := k 7 13 0x318834a40caa3a7a5384589f2ec06f234bb07981c8496752103da522ed0907b07b8f61b4ab5648909484a2be2ac8d06f0ab0ca9491241807b5f45d194a7081844ab22591e5782b48d0205334848e85d8484ab5648e88981964f8c620d4308346c4b06f1064745f4a4890308891324089082b48346c6529c0ca2ac9f2c4eb
private lemma k_a_17 : ClosedState 0 238 (0x42008c000401000000000000000000000, 0xd4170491000100000000000000000000) := k 9 16 0x3e9228f889aa20c727c1594dc8911b5cc83976065102758af29c1c4b10b710210249c8706a55529e9391d2440fa3088e92722414cc52950b022d55276578156aa9220ee50cbb49c4ec5653301cae651a3a7b8224af05895e3ac7108d98d28a8e89392235208f19421ac6912b98628b153caf04898a079174bb3ad89051a4e07a214435272624888e88eb520a718a3288e93b225730c5162a795e0770f6468488ba1222c4713ad755441620859415d4bfaaa3cd272440c25d8156bca4e448c52951f484504544a095e15604fd4729c55a66419d603d9124f80bc858fa20d4509f12f10725eb795151427d3b2bc26a1d82184395e5d80ec419564f9d690826a26a52891555410a8a8a86828cbb106159224a795e0495e45e48529475a4209ea7e4d55146d271630a32ec112a092215628c10a418208811f54509d90a236a0a4e52a3e10622c23e1229991e1f4a307d0552820392455120cc744cd9028cd920c04904588242b3a9094547448450d1b135044906bf821a4489f2ed4314693828c4fa4e8990e13e0a721c1982246f14cbb0610a72140ab5648911e389061061072249f1ec08514e4191346c8b2bc15918c8914e0a713e6c8c5028c4c886083916b88c26c8891c43644490a4182bc8b08b18e4c82864dd97484a4912121214a7474057d7d4fd2123a8393d2eceb4a42b45945cc6508511611b2d6b191d1f47705749fa7a429060949064684585198e2053f041a3e11b5448d116a995a5d85b83caa248403190e1a4470ee569021532b48f063c6920423e988811293ac3ea8e3294e1650f405aa0814ca197690aea0450665752b29b8a2245410cca824a591028a42bc93d21413d4a5530a74fcad22509
private lemma k_a_18 : ClosedState 0 238 (0x42008c000410000000000000000000000, 0xd4170490001100000000000000000000) := k 7 13 0x7d1b203c8caa189f4844fc11e255413642ac23c12c92b1244a420a653c242478ab14318c2c227c164ab23c4aa16b484546f2653124410249c5382445552426e9a9274c423441c9f4a51517109106324e2868390e146379760e608b4a53527d212367582a21f4d9244132488939e6598488122bfa2a3793e022c872b51532d130f317613715c14694875afa4f8bb1bc11e6c9310948ab1ac0ec939ee4f8bb4d4af
private lemma k_a_19 : ClosedState 0 238 (0x42008c100400000000000000000000000, 0xd4170490011100000000000000000000) := k 9 15 0xa32b4081424a324442429428e938a528c579221462bc1464881bc3ca2a57aa211508fb1a438a528c0da235295c4a9a12568ae0a32442c2518518b72b44fa1208495a5184f8f657821a23c8b08f2449f04187713e3e82047715123c9128c14723a84869244ab42c6b05151f08311ea089a93f5449109109392247842c45803a3498240a52484834241222e84391e1224194a14a2264a493ac651c4248a8ac9152822b25455506f51d2711509989aa88a8ae2899221590514848594a0ee899e6518244a3113294226528489561220390ae4787728c244ab15412251820c39922558c693826aac9223896612a0ca0e23e89558c22aaa80d44cd632aa9a8aa06711321aa2aa2389225781c5450af10e938939714241a41f57f051d455444347308592255a4e0e68a83e8994a44d27cd9042897052a162163187122c0c6858f621a4193e23a2120963e8be27c18b47c6ca4e42c0d631808e168ba4580daa384a2791e0ba4f82381f21c9105645f11e9384884743487349c5f09127d0930418c2351d25cab07b12122c242458851f4b704a46b20c20c2fe4f88a92222a8eaa21b21b255a863885580d64b8994742145847b1164fa523dcb72bc89
private lemma k_a_20 : ClosedState 0 238 (0x42008c001400000000000000000000000, 0xd4170590011100000000000000000000) := k 9 18 0x5641866c185a520c8d12e12a4f8205592165382ed272cd09000c0972140312c14e478892055905388d9b2558bb51c13e5d820cab36427c0426c8bb2ad430226ac8964fabe46847811ea387227651cc7902558204630e65384a57f12523aa393e8584684491610a2249f05591a1312c2b194327c1124f9329f8166258851124fa4293a12348046a7e379165d835814d093642ec2c2849b24188495a01f2428483487112c0ba31810406d11d5909402a7e575271034745f12e4495603624e07b12c6b23c22c1b2a1884927564242938ba559124f82344a8e61212127b8ae04a88e0661024189f4fd27364b324425448824aac8963023783cc8906cab2a7a4208908527c0ce2e92a244bb4fc470ab0819564542ac5549b8a793754515484242286a993e23d29224093a420ae9fab2448ac9226c8e203d84a848d911d08917690807b4cc252245da5211e6cab22123640952ec730259b22ec8312eac8722424244a5270a1a123656b03d9122cc095122299034dc5704a8a6224735646f2342124a89490922404aaaa9393b04b9562544fa3a2863dd09225212dcaf02f90622c57c418368998c62a618c490ca258a18485a91946927c4c85581124195693819c399562b48d11d044a42495270469128393e1372a29092a5d820c73048aa21064695e09388e4f82fa259120894949104b084b4a2791a2064590655892825521226939666c812a11225abe4dd2129ceb
private lemma k_a_21 : ClosedState 0 238 (0x2042008d000400000000000000000000000, 0xd4170591011100000000000000000000) := k 7 14 0xaa5184a95e46c4cc0a88aa3987d28c578a553c2956716c18c9702990207315121c8112a9a893a1a0552043e88193218a4b8952cc10c9995e11b504a558c29e389613221462cc57a820de0ee14c4789528c59aa213509912e2682f98a59824e4cc4d544a308f2bd6314105048da2a4bd610d421a9a8518af564715c49113524e23626a9395e27647c50411aa89414d52728cf3
private lemma k_a_22 : ClosedState 0 238 (0x42008d000400400000000000000000000, 0x200d4170591011100000000000000000000) := k 7 12 0x2db0241a7e049d935051b03c881105214d40539d6a4a364842ba928b08915642369a95d50429e684c9af23dd2149c47020c23a829f82baaa94f5052715529e093b365d82ec9518440a8a09a1454fc939768484fa769084d4a0a4214923c44a7627650d094950b09d92749440810275a4a47d4906396b2169391b0489d692a820439d65d89f484c5
private lemma k_a_23 : ClosedState 0 238 (0x42008d000400000000000000000000000, 0x200d4170591011500000000000000000000) := k 9 14 0x4a9761020ee3465d81dc810c2b19065184d4096a1a4220831c4d0d63893e0ee09a8669f82093543492ac214621a156b08821dc1e41734d55b27c096449569284ca8aa880ee1789f156b082cd611129f818c855754124405346c9107d2364342fa8d90d54422a48a6a3883789091556458411eb98a69a91a1321e62ec6508687109111e92ab226e37824279a4a4dc5d22426a8d9254f5270a2a4e05749c29248a668a90709992716c0892aa99ab24fa42a788388a90755441c484928e6071224ab27c48423d253cd3b2bc15c13325d1524a59846d0d04294e28c570819463982543d2ac21a4c8950650aa10a4694e1165581bc5528d4709922a1472ad1b58c8300fc8d1125388387d0174552048704853f49c85151234a3127057834b122e885484952ec0c69288693221a4a810633a361060ba44a4a0a649d152ac0c69283ba4e518998a482ba828d862a4a57922133040d531e438a424947305447122409383e3191248814f5644b2252122a55890943038ab21120f23889154428635a42939034349f3ac2ec244538a36841229292951c09b95648aa613e90929564242454a30912bc4f8122a9a5e1468f84bc9f976908b0a52a8808329c51ac2408915b44bc205530bb48429ca3a36a191a1251f424a3e87320c47c9105d88f9224084ed2551cab13b17d1749f42c214488488a32ac1152444b27c4a8584a1ac6125564bb0810ab2443ea8e2384084ec289025189f42c4549e91a046956066519061291f42ac5792227a4a8a891a5d820cb3146a382822095631c9f4fc22450c8f8234895fc2259b2ed2149d09
private lemma k_a_24 : ClosedState 0 238 (0x42008c000400000000000000000000000, 0xd4171591011100000000000000000000) := k 9 15 0x3e8ad20423a8581cc6711cab15e11e2162985248191e11f4549295a51825ea7aa226e4fd272cc234af15c15a4681bc4f8ab4fd27008e8fa3b88f2056128c28c2b4810ba5589f42c6b18f26e46c47c14c3b8a896623a46cad4dc15aa8a5e0830052b5514948d01f53f4842a2af8baa3e07d15a9fa2a988545314950b09b89bac63b8634a895a131634774fc1dd2149cbb05ba9213e0659468e91f524455031150ce04891a2dd4947454cad15c0ce4a8ad184f702345b1843688190a11d20ca315e53932094af630aa8a862a2ae82ed4348412a2441844a88b1222f82991e558909130f602714cab2524f822c8329d0b02f87310a2bcab0399225d823ca504b90255825c8329d0b0e44ec1f52909091f276558ad20447c92a8e02b52925c479561295643dc4a54712c12c3e8de4f84b94ea184880da0e44553f242488be55815625aba04b0dea1a424fa4e3188e81ad6710c318830815740a514e5d89f50d212dc2064851d15a0242558ad584251840944a827c92a4229877124bb02486d2ac9723489
private lemma k_a_25 : ClosedState 0 238 (0x102008c000401000000000000000000000, 0x4d4170490000000000000000000000000) := k 9 15 0xee2e4a501f52122c27c4184191a6384a47d1065581dd4f083102508419222a206108118d61084a308303b2b48708711600de8fb1abe8c2488ba2a841822c351823e800ac2522c4fa42279820771a4408baa28ca0458a319428a28c412ac8308b0458ca043614815741953f2b425e518c108b4a47d21410a5189f0c689a0f748c438c23e8428204770de51803b9462d8408ceb0842439065297612f13c4842b45dafa5045d14604597612c4f8fa2e457aca11e21c22cbb189176081474a0ac21084695a0813acc1154051886408c14a43ac2891d4f40ee1280eeac97d5e43902043b116438978811729f826251882ae9214a44a432c8b4f5451590af11d0625caa211b51c236a3afa4753d5d40ca4f5470651025d91d04b0fa4faca4294e07e25a2e82baa092d5fc2ba9492d58c0913dd0d474091145511211d69e80958501bd5d6644109103b3ac5101e89e3285d50414422c8f0630ba55ab224227a2e8655f5750eb02286702264189eae90d3ac57a822084b45d305652140861e42503c84a07e0871847902f81d21d0b010c3f16e308673dd6108410a5d808442a829e8289214b45d29489
private lemma k_a_26 : ClosedState 0 238 (0x102008c000400004400000000000000000, 0x4d4170490001000000000000000000000) := k 8 14 0x11248428a8f95a1155240e41429b93f2ec53a8a485230a89d61f42a2a291548c1a52751c2420775149eb1a5d84f51f24ea3a5e0485752b29e8909595145b5493043dc4481ee29d45025454615449910b3451d12123a09792321aa8a3a5257515123a23e4753b27e8a8364d1047d790975246104b8ae40841304184114209824ca8ab8805b8361470fc208461561ec27225495740bb14e508d94f4550ad147624206638d1474147624c0a7a5244f44bcc14859909e9213042a8ca13286aea050b1a565510d136451c0d175d370d4aa2c383288f70d2323a44d790391473656d05089286a8aa683a85090604bd9953449d1521aa484ed2309197697897a36a284ca3a3e82ad1d05098e1dcbb1270c11a29193e3980e65d83293e6095e04ca463084921d65
private lemma k_a_27 : ClosedState 0 238 (0x4102008c000400000400000000000000000, 0x4d4170490001004000000000000000000) := k 8 13 0x1454a444d3711d4f448c5152904c9469b85152926e28e9e8d20c7284449d6bd820cc16240358aa5d9d62fe4389f93716f13f2a6568a13dc0e4508ea4882f848d4921a7b93212e06731c578c20a23c912a88122b89474ec27e0478fa51a8e8393713728a89a5202259140ca4a762929ba3a46d5f006b1f412922b882e6ae9495c4b2a764f5251454a48ea160a3474664122a3ac2ac8929650a398eac8b0a52ae8b58949515649ea7e161159524a8a8e1615f52943527
private lemma k_a_28 : ClosedState 0 238 (0x400102008c000400000400000000000000000, 0x404d4170490001004000000000000000000) := k 8 13 0x1290ad31c1022481562b429c55b4ab084a309760612ac970ab06112e5b81569789e2ba35a5201ac8327c558d20ab25c7d42c24215e4187d2ac569761032ac49cb311d1ecf73042bc0a74a48518e40885a425c81461a850ca351c918d610728c5781dc390638ab5e4252b413ea89660a1b423a8fa5d81452cc3eae6298408518d610a9f95a7b92204498222d291ee10b3dc4495a0359829490b0a30b72fa1370b5594bc14e248614a450d0b66cbb091048a5e52c6b03d9667b80092ec6f244a351ca1
private lemma k_a_29 : ClosedState 0 238 (0x102008c000400000400000000000000000, 0x40404d4170490001004000000000000000000) := k 9 15 0x2464bc4dc5857129aae848d4312710b176a191f544206b6a9a8e84ec8595a0ad1a4b0a8e58c21621656947634b1a9a0bb1430390decca42624c110b3451d4f446c9081f448d512f2a6921244474364142138558a70e5475342143442c23e34a8e06951d4d12325e8689d8cd976908a880832dd994f412f3dcb32445ca4213d2644f4f740d1d21457419c9785593f25e108364611a2a6a1a0d158d3d04ca1a8e89192f05846118212860aba0bb3642c230aea86a9210a2f2ae84fd235352901d6a3ac23086942244caea3084c90aa880d1634610da12a9225e94a3a23a3053d194236a380d12154325ea693d4a40b3982449a21123dd0347404bd4709c215340ab3645ca9a474854347559408f28c15a8e94715c06714c3595a309ee15a11b51c47c9495a5589093e6c815e2095628c11b4fcae922304ad00a21caa2489665d8248569022426c89929c27c56847cab0f67b81a4ad13e5d84285698254420c478c10612b57109f87d14e919135941842ca526c802481053a3a90972013ca70d6c3a4614e057a4653aa23084f8af304990972421232424194613e7b9a2328ce8568a15442b53d00ee1ec91544b302fb5e5b8a315c51c16e4187b304214b9091aa24884f85094611d5ccab3dc6b0ab13e0e60e63ad8d15929a8f8a8a520690e635a3650850c8589a03bb661c86388718551244bb04197606386f544830912b4479462161632a6a890b47c8d9212ac2766882b4a31ee91828c39068a7648d7f4849f36422c184bb08708122c518309766c8b929c550a102e52923e5684c8c147457028972304508558a33dc6b023e51ac64186883098256860821c4d0c11ad2303587d5fd2127cd90830b215a27cc103b8aa01bc53124148ce28c7d284bb11545
private lemma k_a_30 : ClosedState 0 238 (0x102008c000480000000000000000000000, 0x4d4170490001000400000000000000000) := k 9 19 0x82348810fa041976908ea0831a44847d1025383e8a70750de46caf2540ea3dc7d15e4b89f03592e29c1b451c0c2a8a2a4b89f14e258108ab115042d214942503d121104358ea458670bb0ab22c1564b88a00685d075411024a8c203ac4329d1b0908c620cab018ceb51c106a995a2b90a08b304127104830e46d1a40a89065d8559ee4a80ec41aa6474970252908828693e5781748b03487b5d4175a51842ac12d10cbf89f4845d21431c09231cbb13e908f25282425289f48c05d2944b89f6941c8a606d29c4f8c63e9120971d40a7544891025d822a5d8ee1232ec8112e2a83045d9122583d825cc10aa3a8124a3091828d2325ec68ee4a8299125d8338970532249f06083a8a60488a819c1912331cbb53c831f427c1563686720c27c27d472c64b81474547520c5598e11515424820455092ae92105710225479066d2120c31c95184bb1a4034906204551590eb59479089184bb12e529420da31c20c5592e19720c214a547c20c40827d211255246b07b13e11320c972250b011f4746125cb302c92e0ea429467b828c4490a539720ae226254690951f41f41f4529162150b09e8d21f42144a4558fa2e50b1ac04927c8515e12e4741249f22c1b48e9560d210a8592920c8908a92e11625c6709712a16622c7508b2249f08b2b4f7344116a98598a315c2145194e0611a43dc0c2418d20da0ecaf22c890a70830458ce20d1d0b927d491ac99
private lemma k_a_31 : ClosedState 0 238 (0x302008c000400000000002000000000000, 0x4d4170490081000400000000000000000) := k 8 13 0x1130a30a710515129176b2817c850a314e8a81f4bb5957f16550c4752511d28a26242893a2a23a12728c53a2abf88994511d2144849550c1225185d94e15d57c28d672b52568424a5d88a89d929495ad5f41f49692512925a0a74557f0a9a5292b4212958c2c63e844d630aa48a8a2a6048a3ec697658d750a30c290aa6afe04fa764a57f4957d1742861432623a890912a789884a463abab1a4e2429f93e04193e32d132b40953643645da92131364d158ca185d8951ee9f9461430bb5dcf723e53a460a728c4f8ab022c8f18e4f84494e0192e25f4392ac6901442391e25ca305187b23c9f0951253dcab2440973dc0a6ac68fae2b39460d128d4b2e547
private lemma k_a_32 : ClosedState 0 238 (0x302008c000400000000000000000200000, 0x4d4170490081000400002000000000000) := k 8 14 0xa303445c95a51825cad32c570529160e615a4586082854325c8327c13e2e844c9129444d2332c15a4387313f09f484b902985749f8a6d5852a76b09225182b52522a27e4845d0ad23a5282449527a3dd472ac75011cad22c0968ee22d6320c0ee918b08b958c34547244294079534a510e968184750f2a195a518146b19062b423e4957551cab08f02e85b56c299460a0a92b19471ec1cc8314b1272464a55b12950c12d5857f49475048c731e46081cc8313f14c1f47728c0eaa39561c93e6c83388118e12322c204831a420c106b08a6081634771f41744584388b29421c0224394627c7d0638ee0ba3292a14a21cad3642b409522d2314663814d21146559220be0d21422f90627cc12ec0439965698e0ba0ba50c2451331c1cc2447d1dc4794628614727e9389f8e69193e3584f89e88720c4fc1f43994217d204b928ca7
private lemma k_a_33 : ClosedState 0 238 (0x302008c000400000000000000010000000, 0x4d4170490081000400002000000200000) := k 9 13 0x4283998209e1cc0e66c8892141b22653125c10a3282083a8a72144c8e66093e0d209931c8700a61cc8931c8709125ca505b10618e23c890bf8ba122918d64f842803d2253b4847329ccb0910204be94d3644890e528124428ce04a90e1dd2308c048d21262a2a9e4a8e64f84a84a4730212048929cbb09f014c6b1064889191d265611a20d11dc3a8104991b2398a493f24427c1d5611a25cb62091a9a494b9048d1d5d42e28e9135956114d06b18440820d6115a5c8205710bb4749111d2264ca8a27e14f5149290294a8602a90204090e23c752956114b02ec83205611312b4d904189f3641cc6b34431c994b4246a280a6c5a9a0870929f9315142426c8994a54f04188f1d44f8104790418ea3085d9026c81dc1dc3f2040d69193e4889958405d0b24f89136427c6b3447d28c524908a4a3e2429393f07301acc760ca31251452ed21204049174671636e42c62ec336842624fcbb051a3eb1afa594a508f92720c0ea4794328c7b93d51cab
private lemma k_a_34 : ClosedState 0 238 (0x302008c000400000000000000800000000, 0x4d4170490081000400002000010200000) := k 9 19 0x1725185380e64fca311e1993207728c538f629e51c51c2d07d1721f8450951a49f03d86c848976439460a32e46393e0b92143e865147224a709490e244ad0541763a87b03681e11322c4a846176348b927c06b1f49f28c5684e91817634859121624d909122455c196b0aea2fec2a5a246041a46b18ad634a3a8a1632253d053a3e48c47c57527246bf819c49c8f172bf93e25a089a5a4c55d08952527041aba12aa493f48c2ea98a3eb183b8ae8e62ac22c123514830fa3980cec4b42559b21564497629249c8f92351d4d09081dc9115a19819c8511e0b9ee0211f4870624091f4a35f414331c68ace03b8ea48a428e84c4511a205c8995846113123a68b1205584268b4ab294a0568ae09120cd90a292205128a489ee364770419b2479460733040cc8509f9212e4a329c22c03f0f6488d65198e18e0e603e8c2439467b82951d484ab20427c5c89d94331c48c29e47ca190e11514d3b2b415631c8b02612514aaf94f27c31cbb5fc1322f8c98a648c27d1358c47c1ee3e8b9594bea8ea98949432b614a1a53d0b594645494ace23e4a54b4fc16924443a2a12767d3d1151315149eaca08f927294929b24c54d019cab0ca5d89ea8ebea922ce12a12336575534928a286c9121822458d2fe5da422e809122cc70449165d94a0298f620c8907b1ac194bb27c0e6458bb0690e6608b929c4b
private lemma k_a_35 : ClosedState 0 238 (0x302008c000400000000000000000000000, 0x4d4170490081000400002000810200000) := k 8 16 0x14cab0a315c28c1443c98e0d2559760ba13e2b48f15635828c408ee2ba54c8f1751f47507d12a17529459c95504948614851891215d4c292a23e18e919212954d02b48b11f2eca500747710e3080848320444c9128c0b21a5232424f85d51f24255a8a17627c2e2a4896a7e518519568a9b211e2540830952ec732144893e0733dc9e95605590a27a418d2569820ea0ce9e84856b51424634a2a30a25418d654a54f41135acabb1aa289f828dc348c98a2aa0817408b2a13d2544884f59530a3a8a729406b50461061053255515154d0a30c7146bf80695f45d535454a4a1010a54c73073106478ea11e3593e098a2abf80f28a9b20f635ac25183a84a45d1acab3440409460831d440b1a52885504948ba826290aea3a810ada8ea106214d92954d04185d07309a4f8184d9294a31212ac51c484d912129c7b514b9
private lemma k_a_36 : ClosedState 0 238 (0x102008c000400000000002000000000000, 0x24d4170490081000400000000000000000) := k 9 15 0x12e07d27c7509f09f6148509f89f8d24fa4a0d20690e6449560e64a4112204690fa55816c6920cc109b886a525c9465384a851c51c94a464dc9f07317b16c21c9e929484a7224236ba92504bc872b425e2f95608948c9f544912ec14e5d82ed29276d0821a4f58508551529068afe0a74bc839769089797f49559090a7e27e5184849f3ac2442544394e15121c6394626e41c9f2ed2301e52327c2b23c89520c1744a95624607d07d0ec9f3aca351cd901da461020410923989f224a70b902c89191e255712c64880f21c8753645c448c2e5714ec6b27c5d94625e122519967b84fc9118207b0651a2bf93e09128d1d028e1c96622c9f0979225184782e93e558ea0ee246598ab12f11524aa492147419d4718413210e5190208f2cc51a8e2b9ee0a31ac1461e46b3443dc21a3a84d27c41ac611e12a5984a93e13e3e8928a69a248827d652e5470a092947c2445ca8e15927c21ca30948d25985ed472ad5d2b4d90730954841562b41cca32542549f36412a2ea8a855ac22082044349528c4742469b8e64f8ee24a45422aac943574ad244bb02391612f244159174912545f007cc79eeb191e1151b2bf83e83d8ab36494a8e09e0ec44c918f60961ac8b3dc0ec9094927e0438920ec65aeeb1810e8692a919764f822c1b54921a4f93215613e3484f90e2e425447830aa8a82494910bb21c20cb9574ad22527
private lemma k_a_37 : ClosedState 0 238 (0x102008c000400000000000000000000000, 0x24d4170490081000400002000000000000) := k 9 15 0x1474c4a8889941091226beaba4fc2a2ba809148c8b27c518ab4542d69b92a17f454528558bf93e252534ad57453c245611a28688ea423a80ee518b36346355d017c2446091ebd96617224437946a38292434b32451d15c524bd82f6b18ee0ee43946484613dc10203b0496345d1cc77083041a8248c9515d204c718515945428e47d411314555d0a194d22aa89314340ee5289f94123a8aa924888a9825d89194112d6544f40ee48a9a528585594544b49e89e92d2940ab3dca5a9a4f585051ac24f5154fc13e948252b094928c55a2a2550d2426c8ab93f10d34427c4a92209f12f43420d3f5940f620c9f048906578072ae90d60c399568a82f858c5f20c15a4588f31d1f2244540674fd1550491817c19c8b11e598a351c28c28d4726e2761322ac0d64894640851a8ea4825eb596629e51a428e82522b86b3446081222e46f10e518ab0772cd3f2b4f7031d590d128c6b05341b1ee9194115b00cc8528d29282418ac81b27d63023d5920c12a4195609114aac83ca5a598344418de1220de1c93e51a8e0f70874ec559460de1dcb31292b24181bc1ac8503b8b2328a69291e4a30348af23c4a83b922598ac93d20d5d2b4d90105231f41565189f21428c8303094a15928c90a460ce17d472541ee47d4d149454544ad82548d8e62a263a9a137505150d90d9564bea1a91821a7b9154dca1a3a04a8be20a8e4882ac9113e09f4dc9530425412a4840127c0ad156ac9221564a81d4ab2948308e94a11d58cab1cc0c2484a510c892ec47
private lemma k_a_38 : ClosedState 0 238 (0x40002008c100400000000000000000000000, 0x14d4170490000000000000000000000000) := k 7 13 0x15a10e9484f9291728582dc93a5207905ca42454910870e65a8c127c12a398910b92524f85bc9123ca3012561172a49292ac1150f34b4a31822d47d2dd0b1ac0422f8730ab2bc4f84f8ab18c08f5e52114109e93b5aca3b12265511c41565796e12a08f0f6488c127c12a5a8c1122558122c595665a1613211e9092f051c3292e3084547530423cb51ac2d4874a42d642c83956226454b747c89
private lemma k_a_39 : ClosedState 0 238 (0x40002008c001400000000000000000000000, 0x14d4170590000000000000000000000000) := k 8 16 0x21622a42d73115216958594a90ea8182ec0859071ad4923c6393e12712cab1272cc911272be41c22a8d9075240a93dc7140caf0538d675a8206b0972247d1071270f75fc12c41a362968588aa0e3e88d9d6a48b0837a3641c2364547904cd6346c859ee3e82251b3ad2b4a416a4b89f0548952ec2244a9ee0d2538254254a891a49c7308d08949c8f1568a8234890890549123d8b33dc53a0603988f454891ee8982ec53a7a455072bc2545382584ac4b0ea8d9033dc2243aa1612b24e2ae2d6af967624aaa92133262a7893a8aaca2a2da06911eb6b6a1121772dd1b20eaa8a782664b8ab53c9db1a292aaa2a083ab2ce8ac955525454a47d10711b0468e2899ee2a2040b125554916156527044ab238a2a12e06748c9f1568592213e21412922c44952538bb3ad21
private lemma k_a_40 : ClosedState 0 238 (0x40002008c000500000000000000000000000, 0x14d4170591000000000000000000000000) := k 9 16 0x10759d85041a36a8a5610a0892140e24198aa8853a8a54822646c8129263a5a0579062a44790a11b554146a192b04287b1564487346d3329c53c2045bd4326a8191b12b04f8d613d0323611289aa225650c12e27d4f44c8da5229a071584aba0646c29a9592702059d214b0a0614d2065789f44c14e40a36a883c84b8a9215291ec5449484ad612ae08121438aa2818256a29b55450d2ccc5028c851223585586505190a3587510c03594663ac209620c55a5627614320d9704192e0a2a26d390a11254ac215612e214834ad670519022864ba0e96853c69035844d3b26a138531ec13ea193520c29c35946c3851825c7b314085355c47942c2164089b8a781ac615550b4cc12c09dad625aa238818c892a50313317314c25c2345ac734bd4f0a29333142b2c591a9582e63984292ea784b89f0c514eac89b8fa95a1a16e02dc4b1944792e2954f44cb30ce87640c44c868a60a88d608114a5d43d19429a262aa81ac20971221e83883288f0f4570a505baaa408eaa79467ba4224207907953d2125a3a842c8da5a0654cd2129d31
private lemma k_a_41 : ClosedState 0 238 (0x40002008c000400000000000000000000000, 0x14d4170591100000000000000000000000) := k 9 18 0x10725616112b226a8a9686820e40a920794ac10aa5a1ab48519710e2a28fa18e2824348385d829d2b43551113292968224558a32d41042698ad090203ad435450d0eb41d5921c23641d2b2925785381dc5247d29d4508591223ca502097603db0e4487d44c11229c7b40cc5094a8a2261ec4598a2a81f4bb03d87d51427c798aa0c22294e1221760b83302187b1f41f48b07d12e408911042444f31421c3288684086104618c4f08262912b080fa4098a1a52244794a0cb1dc034a0e4cc8594a4197608b48c0b421c810970af22c7920c0cb25c10c8b4b4105451f4c51290490154410f4154610518c217c3f0924088391e4388684f5451240be2a902758af29c1047b8b8aea0511751843d08996e3e8452d420e40d8d065aaa9698a44ac21085188b0790a51222086520c3e8175104654f4948918810470be2081c852438194512bc3e94e0b60af10c17c1ec6529c8b019c7d1049f0c70ee20c913142940fc2112f24420e578898f72164882bcb70844f05f0720b62282583f1447904a43ca662581f8a5a363e80188697642ca509f156488824490a14622c2d4948fa082155104a510e0438522982369eb0e4cc9187e0b50ca3d88b5dcf702bc85555292240aba864482ad4328a939235447b8438a509120c6582ac612523ea162ee0de20caf08308b1f48746c46c21a0a88142c94a0e5d8112244870a2a464597608389e378870258831bc3d916045224a50278924895e0a507b9222944903d0aa16a1a04f2bc6527cc51c521
private lemma k_a_42 : ClosedState 0 238 (0x402008c100400000000000000000000000, 0x4014d4170490000000000000000000000000) := k 9 16 0x5c927022c9116a4f8488b52ad2104dd2928290807327d7f4a51345426290913057d2124425290851972245270484a592705d57d7f27c79a26858d626e504a3811e5782e93e4285096a948908a113210a11322c9127c55a164482bc9696a1bd1f41556f47d5fd1512725a0911ac2442b248a26159244af1e5350b522a94804ca9a4d43d49c9151d5100ea2257f27c95a520755552f4840ae116448752142e4226518af15c3a889245413dc2b24884888321c9088a92712721c1063c8972e41ac4d52706b07910eaca4641ceb27c58cb8893ab202aa6a42d27246a8844c60d2902455b4d426a91a8a2683b89393507742c44d2356cc1886b189190307720e40ceb24eaa804085766c550fa7585453f2e46f12ea390617220e75893898a2a20e08e938858fa2e441afe12320e758b951c4d27ca308f12b25ea38f7079079122518ab154156ac84592b2061565c851a26a88e210a244106a883c8b50e42447527c20c0cc9128c55a4e5980d5590790dcab6372a88ba8898baac9229a83c80baacaa24881e4564914d410635a464bd2711c26428c27c19c99122a88418b349d2305a8f215b154123564551bd1d551245350a34bc712bcd9
private lemma k_a_43 : ClosedState 0 238 (0x8000000402008d000400000000000000000000000, 0x4014d4170590000000000000000000000000) := k 8 13 0xbe9351150ab17c28d2556449417c2cd2b112a697d0f74d5510ac820a5e93891a062162faaca2a98849cb309713eac848c56527206a790728c18c4789702591e25cab14f28cf7029c5f5c424440c974c52f2e418c18c9f0f602f90625c990910761122e4711064f820cc529d59167096ae2ac8c485a8e20920ae388aa027d757340d2455106324e0c628638aea0974ad4b4c4950418b088241c4d17608a85720c4a8aa2e448c969155d411c082a8a4e41d831bc40c9701546520ca728ceb
private lemma k_a_44 : ClosedState 0 238 (0x8000402008d000400000000000000000000000, 0x800004014d4170590000000000000000000000000) := k 6 10 0xb082552748406b28c59889584a488991b5c491055a62121048ac24858d07d242aaa4e438234731490535654516149c0e24a8914c4af2ec0ce4b889098aca2b29495e2452b
private lemma k_a_45 : ClosedState 0 238 (0x602008d000400000000000000000000000, 0x800804014d4170590000000000000000000000000) := k 7 13 0x4fd151451455844d4beaa24c527020c41051848d4d53caba4252cbb094a4252d5507b94613e2ec51a96b1a4e43812e908938268a28e2105211ec9f04fca29027b9212ac16349c27d2103a93e91a9e519721350438ee094a4e9a943554831151275449128d13
private lemma k_a_46 : ClosedState 0 238 (0x200402008d000400000000000000000000000, 0x800804034d4170590000000000000000000000000) := k 9 15 0x15e23606b171514713ad510eb05452b1c557013e7597638a9e9884fc0991454520675aa205da9e4dc969d640d3101ad6149c24aa293725aa882ec4fa4e4552960ca30134378204551dc8314e7580fa3593e5780e2ad85e172358154831665d92213e13228c0bc9f92727ceb12705a93e264712bc454083166518af4d45518a488f21461c414e4087158c08d49c5795229cbb09f86289f9125d8e24f8555270710a3152418892ec05a9f95b1321810b4af1ac9121c1765a827c2ea4f8a32ec710a7204eb022ab885a124712bc0b402d11c9f1662bcbb05d42d27c578d64892aac804328c832ec36aa88584710b082d0e638869564a6a8a13e14d254bb49c04397627c518e239a625789484a483112a884a98a09494e54943050c95976acaa29f829c579764ad370254bb28c095524bb27d273ac1c4bf84f853ca31d55509f2529597290810e3ea864dc4a8a893526204c8a321c57a864d55520c5547591524513
private lemma k_a_47 : ClosedState 0 238 (0x402008d000400000000000000000000000, 0x800824034d4170590000000000000000000000000) := k 9 15 0x4c41c4b193e10a5d844d370b08ee9389f949262c78de25624e106518a7176a18759134dc20e41a9225624e20e20ca314e08d3acbb50c3ac20d2720e9f82ed275258f143044d2150cb190609393728ceb2ed7d204484988b91d610725c2bc8d12c1274854325a04c8829389fa0eb1890a5641810a20e43946234eb08b11a5797626e0fa45462a420a795e2e52b08d08d2bd3717f17d585271c49f5640f20a7154216040a94b4c0ac23883485d92b604b890208311e1e43d0b91292344ac955c43ac25aaa92b20c24e4aceb2ec8117904fdb11c51502a8354549292b584226515155c4915640419462552721c44c5d859a56758b90948aa24e0a9154b55144ac9684f8899272564a88f0f559006c9f0aea792b2e4710819d60a7a9675b62179694a2a4e15601cac2578ab6c51b02d2614eb6f43d08d9d65657549491091049c412444ac8314e314eb03ca565c8a2a888a8a790323605555ca7a564a8818a30318454af1462a9222d4790544b549c2d2da9754549512712721ca956446c928bf8c0a56a89790b54a54b09144d3116701dcbb564244f749c0aa22a4a8c52ed3752535
private lemma k_a_48 : ClosedState 0 238 (0x402008c000400000000000000000000000, 0x4014d4171590000000000000000000000000) := k 9 15 0x14e2bc4ad410baa5618a0915147595ea08f32ec2442ecaca4e1122440558e21948911ea795ea09ee1232624ad27044a26a0a160106b081f462ac23b85a9125da4e43811215555484af0a31314fc2ec1ed2b26ea58bf8564bb18a938d88ceafe5854b544555213ad2905a9d616118a75aa20949235fc9f04fd0b1ac1e4bb025afa2162ed2325e93922022c4f0963c89114f0f70a93143a8a6087504a1912bf93e21679a2600e2baab2534c522aa8818a54aa2a081e56d22a949d6131149112a694142ca5484a101c4831469f92702252720c5183154f1b14ad7f5441c42aa3a8a090642808331430a9e49d892a52d00f5b15d424571091029b6a0855b4c6a8a95a8212b1ec1222ce55da94ac6b0174428a96a52b29c21428c534851d427cc553c28644853483282a7a260fa5f52742c152c69790578e60c5244972cc5182a5590308b71c5450850c5244b3075089ae629946a08488959272ad0b3dc0855352b053c890ea15e11aa78eb4ac855552948451c4ac332256be971484968ea29d0b4c4b9
private lemma k_a_49 : ClosedState 0 238 (0x2008c001400000000000000000000000, 0x4054d4170490000000000000000000000000) := k 8 15 0xb10ba962485710ba962bea161894846c8ab93f0554775240eea495d614510f70b0855a7e7b92107c675040cc2929993f4842c4156588793654706391223e58cd499531e64d3f2ba0b307a0aa7bac2a4a821122c42543c9b21250c6448b14853b565270d92822165f4a084a24e24e47849c8931d59083141276488598950831e6358948ea4f84598e09dab248996398938909292dc638cb1f513099ac21569d810604ab88478e619d295644b0254478f2225215441569d825694ab22584f88f13113d2767b8b11e40e69192913744c252ac8909232453b22412550559165511c45640be23c2ac710aabea423445745ac4845d11b1bd890690753645502ac894847150458c04b1c4358991cc47afe46d290d1106282ae844a420b31c4418a291b2544c88f1cd2349c08b2544c8ae08925c04a9084f22cab2dcaf
private lemma k_a_50 : ClosedState 0 238 (0x2008c100400000000000000000000000, 0x4054d4170491000000000000000000000000) := k 8 17 0x2a8ea0d60d92ad7542c3dc3654509509f9ee485c719c2d250428c28c6b0aea49ee4853549c0239611248b0399161352444291e658364524f7584a29460baac63981c4399b2519569390e2520d94a42b65157f27c7d0142bfa522525880aabfa523593e3986c9211350949144c1224fc909b209f17723d234a40d27b814127a348b11745692a1d4489b20391f5294d413f6ac236cb8ae6c94912303493f242b592350448d29039afe58d3549c4705fd214a408b58454cde8fa515292829a826a3c9293dc24e079121d5511c40d2558949130ab0ae3491204cafe46c573dcb72bc1f427c1f5292c41610d4910cea62568488a0949252ad8a4a3eb184f97527aa3848a566c88d97509f0690f22d56907d4a4b10910910910f2e88220ae042488815848d9b231822658a524842765c4a09121123aaa238827c8b09f2d42cc092b0824afe4f808eae9354b4a336416a5589093e3a828e2f95627c8949ceb
private lemma k_a_51 : ClosedState 0 238 (0x2008d000400000000000000000000000, 0x4054d4170591000000000000000000000000) := k 9 19 0x8f13f0961610961cae25f57502e8ce1751546d4ba8e2aca6a2821561e428c28d610672ac2fe5198e9f811e2acb1146b0ac6aca4e0c72062a69dab242c5049889189d8949232ec8fa920ad5fc176b0ac69a863848d8d0ad976b1ac21232ec11ca35fd3f564162ac9410c49760495842c409291ac24955927d4960c041a469faaa27e5da429390e1594ec1211f441a0e9484885190227a00c5ab02d752b29892125441854c1504f95615d312b408f9464181042594e459021062b2162989761e420c8b2544c4ac8588b39022acb30ab20c9102b88d956ba8488755041c49d91f564ad1541212be4dc951cc55812e2453326e598ad5842551b18c13b23e55848902ac813ca391b20d2923535020a92252588a0a7a0c615f18d4926a4b420479564254468794852701bd351cc418a98909024a49704a8f24c847c770810795840c2908961652b08711a5d94e629d6048ac631921095047ab24c4910911cd35026e4a89917d4f3144a448d270a29292050b13b00823cc83204154915842453750414529e4080e8e6b0ab22fe94a6a11620c1ccf34844d50328c0aa9a955020c45b0a4c57f02a94622c711351060514aeab2bfa6a459225698e8989d84ed5912c0e6268a4834ac21a8ad0489310441a423c915844c411e4888d5842100e6418871845892a0832ac479222e8252d38ae26e174a791e568aa27a11eb088d84ad4f12b55c9faea256ac8122cbabe89a62137089ac64b54f27eb0889a36948798174952ed211c5350330fa1221081f42f09aa56c48ba2b42b4565612362c646d41094ab29d8108c48ba2b5352462382ad59058a42565351352429482552148c711491592929a92924646a4e04125414ea08244b34dc25d2915c11a3e89084d5211c49503dace53c9709529c73314af
private lemma k_a_52 : ClosedState 0 238 (0x2008c000400000000000000000000000, 0x4054d4171591000000000000000000000000) := k 9 16 0xe6ac838a824d41b514c8b146156448694ec1125587991e0a210b224ab1230fab092211e2ac8749c5240f23997d5d42456b055a4e3154107348c2ed353ac53c999250a7933584791412660359225789f6248944c08b2b58529209f132918a35848d88389592520e458a3012e368e623c8b1462660d29a80421a4551cd2358423d0753c22427c5dac246d272bc1c4ac99104596618a958ac912248174a714640829c3ea6a3150702244929c28cbb01144b4551247916a4fac20a74ad1b3ac28c0a60e22488f53c1c41c4691352663c8b55849293e09f1469a8aea8256a269488d8108571023c86913704fa56b091b3ac4a51311309f8ba04086a34ac24a5590ca975175491541cc2b29d9293ac0ea4795e09f1162547d11e0615a4949d613e89a6a3885653f2922c211e2055b07d08f564a48d232a26ec48b29a817cab02fafa2b2b0922a38585594a52707d07908f5d42ad9124489a1698839816a38ab28984ec938e275856854d6116115d12455b06644eb0598369162d49f44d29022c5aafe4f83986b2c20754d46906926a29224a9d834a6aac8aca8293922092a56ac8ac89f0892457115926e1495652748c27c5da8229e17483857549266b0a527584ec91ab20198d6ac92900d6349162447305531d7127c1cc225593cd13484a1
private theorem closed_a : ClosedState 0 238 (0x2008c000400000000000000000000000, 0xd0030490000000000000000000000000) :=
  (br 114 (br 152 k_a_0 (br 132 k_a_1 (br 144 k_a_2 k_a_3))) (br 116 (br 130 k_a_4 (br 148 k_a_5 (br 132 (br 108 k_a_6 k_a_7) (br 142 k_a_8 k_a_9)))) (br 122 (br 138 k_a_10 (br 137 k_a_11 (br 131 k_a_12 (br 132 k_a_13 k_a_14)))) (br 130 (br 80 k_a_15 (br 84 (br 96 k_a_16 k_a_17) (br 88 k_a_18 (br 104 k_a_19 (br 96 k_a_20 (br 108 (br 137 k_a_21 (br 82 k_a_22 k_a_23)) k_a_24)))))) (br 132 (br 84 k_a_25 (br 70 (br 74 k_a_26 (br 138 k_a_27 (br 146 k_a_28 k_a_29))) (br 91 k_a_30 (br 133 (br 49 k_a_31 (br 21 k_a_32 (br 28 k_a_33 (br 35 k_a_34 k_a_35)))) (br 49 k_a_36 k_a_37))))) (br 142 (br 104 k_a_38 (br 96 k_a_39 (br 92 k_a_40 k_a_41))) (br 134 (br 104 k_a_42 (br 108 (br 163 k_a_43 (br 151 k_a_44 (br 133 k_a_45 (br 145 k_a_46 k_a_47)))) k_a_48)) (br 96 k_a_49 (br 104 k_a_50 (br 108 k_a_51 k_a_52))))))))))

private lemma k_b_0 : ClosedState 0 238 (0x4000002300d000400000000000000000000000, 0xd00b0490000000000000000000000000) := k 7 12 0xad09e8ee2764bda328c111574909460c5564b89663e83280ca4b95212662aae49c07d23c4aa4e09511e20d2711c16b49d592623881c495315150958c694b25447a4e8d83149daae0572ee3ba9e8895e14949c988b092109789daae90927534b2a1615e25c4582a4af1669f80cd3f2ba9882eca924eac82bc5d9523157144c31442c12a3098a9d913444a5
private lemma k_b_1 : ClosedState 0 238 (0x2300d000400000000000000000000000, 0x400000d00b0490000000000000000000000000) := k 9 15 0x13b04712e0ae4f8a72e424e4f8ab06712b0724f8a30ad15b5345853551426a4fa7652a161162e211a20d3f08d152a083ba4608d25d3b2bc2544982a455d454fc9e8ee0ee2e2919414dcbb0af24659a2646c2424bc9f14e28e4d429c24cbb4bc9083da3e52827d2f24e488a08154154af172539274d44d54d0254ab49c1543895e9ea3627e05d2551f12b09aac257d2723e9794b039b2e0730e5270908ba254ab0790790e4a30772eca504ba5e0ba0861c94632e11e2452727cb942c0e65684594a020c4125ca924e5782b2504a907742d5d28c24649c712cd134c405d25418c38a7a0e225d594d42562164a956a183c84d5631ec23c1ec0713d13f5645709a8f28f96613515a4a86c41d15a9e95603d4d4a349c09eabe468c551448453a4e2424c431493ab224eb283148d5c53b08dabe2424fd2708d05d254c550423412a29d1f23662aa62624f42ea9e8ba03d31427c7128c1841557504ec555d43513127a3892a090ac2108712340198ee9388e077254478e24c83a84a8e25aa6a57827c538d61592b4410530af12727c26a1394eac8f225604152495a4e42c09a48a6a5184b81d436a7e5754102591a11ab29595244ed212c4b90858c557447c242938c55041dd2327657848d272cc12690804b4855f234772ed1345442c2449f047d35314b312b1262be48424d3f19c23c9709f806662a7e8f84fca8a3e48d5708f866b38ee23e11f2543cace33a9e57829890ac22422c52b00f22ba56574a3015cab234b153c14662ab25c812ea8a3e48423e25caf11b05798a9f9229e8484a8a3e48d5d44d11
private lemma k_b_2 : ClosedState 0 238 (0x2042200d000400000000000000000000000, 0xd10b0490000000000000000000000000) := k 8 15 0xae8a282bc5db1234a6a1452c29a824447ac2aeaa20598488deb3aba0a795ea29614d54104dcb8a6a8f92304b96624611ea292528c1f45481dc4b90223cb305849b90223c7728c9105b545194af04795e6baa205983b9464088f2442bcd7504282b293d02b85d8d2478598a32051f246aca7e08d1dc544a914a24e1bc02b88f26458922a89411dcb309aa4e1271ae9a86baa6a889aa2257a3608124411c49c710a984d1c4732bc4fc9a946035d3524e3991b2bc04b90220922598a350515
private lemma k_b_3 : ClosedState 0 238 (0x42200d000400000000000000000000000, 0x200d10b0490000000000000000000000000) := k 9 15 0xdc82647d5853f0104ab27e9191f4f41569e9854d4082aea4a11f216ae89289bad69f82c8e088223e42cd14d5410aea7a53c13367545099b4e9ba3e020a6e9aa4a13f5dd2356447c2cc8109f0a18c653857c552cd2109f11e9984cd1f0551528d809f14eb7a863189a826a5d89f59c6712e858b99529089f850d3b05bc8f27d374844d51f5654515d17748c8f89b823e20b0e3393f485272940e24a83888311f2928d8ce11e06613347c2225051f2469faee8d8ee14b11c565150694841940ae9f91220c13d4fd5917311290afa0830caaeb16558161105934d417647d3f5451b49c25e3b93f039ab29385254f0891062823283b91e9f89a853d355052747c49c998238448951351cc478e2ac846a928a805d2ce3b85da4e9f93554409123454acea4a361492aa979270938e21f4574c683288f5e40c423c5d5b4c8a3e1122a28d88f55417446a92b9829d270348af8e62ad230a74bd43292b0a42a289096127a23e2be99844a42a98524234585434848fa8a3282869092557c9388f92e47a765782a89289a9236048313d1270604574fd1b20c4103122448c27e93a7a29e478485272164a811e218e24490a07111a8d8a4890a868591624246c22a4952724621822c3da360ab1ed2f11b25eb783d91b07b4bd8315c4842be47a7648c932bc07952488a460c60895447b15626aa38b69354dd1b03d8762464955d49c0369122554304aa863c84ed5f22c63023d6119455484a709109eaa22a29290b5740938c6478ab49491a7e1160319124587923c22c2164490a55822c7d1cd2112713514549c8f13f24e42cab4549f1250b0a8613b5842ad2f42d21027d0b4d51525cd7
private lemma k_b_4 : ClosedState 0 238 (0x1002200d000400400000000000000000000, 0x4d10b0490000000000000000000000000) := k 8 14 0x8d90f0e60a7166c2aa60b500554caab1ecd829c5daa61984cd3b2624f88d8b9099ac246d9b06f15e11e53aa62761335848db360af35c2544794ea98661314dc21e9892123c5c93e2a817639a5a46c878538af0398772bc5d92a0e64785590a198a58558662563a88985bca394e0d729e8d95e3c84ecbbade4b8a34b40f22624294e878f624a14613d16425c9b8f239a5a4f9de0af14e458bb06b92a0de898660a34cc29d1b1ec24643c968e64f98a2ce12125a6b92e0ee2c24784b9725182424a9ae4c4ab1312ed0b
private lemma k_b_5 : ClosedState 0 238 (0x1002200d000400000000000000000000000, 0x4d10b0490000400000000000000000000) := k 9 19 0x8a811b605415d4ab13e08f0ae598a318c3882ad1f00ea4f4532cc5191e2ad3f21e46cef055aea858069d5954d1547c27e29c7746c919de12a23e17754c73062846aa60968ae4a8913bd7746c7704a89ea36b38cea78154af8ef29c53c29d6f0950ab9de314a70b79de4baa639a7657811c27e9591515cb105727e14715d1528c47c9f9150859354fc8aaea22a08fa16adaea2b6b396214d22a4688784b946858584674d5210242c38a692a969d80faba88a94629a0a61455552cef0454a31e5354c424299890a560794c40b15d4754fc11e9f847a62505153bc10606b07a20922214a3315592e42be4ec6b090a765ac93053c953bc9084857713153d33002e3c8e29692100661d47916a77a5a4849518a9b8e608d1531dc4c54f1cc4183c82d8f622d3b02d52d2423988b4dc2be99a164784ec234730858e2418f20790712252122cb909eade4841e53302a86605515312d5f1cc4984fd6f1151ec45a764784a84cc8d54c16f15d4f2ce0a98ae4a88f4f411e9e8f620cef12108f20d3f46c0f69d853c734cc4845893e16248972578106428893bc244244469062246b0488590c29221853d11559c5508aafa27e959370d984a8d9de42c2bc8d2540be13e17c6b2442bc0f6779224a82bc550ef2448f2c408112a4584a95eb6a425582d44592a1163184f498a560734ac91a5a25a59d1b3bc07951c77a362768a91a08e020a364548515e9e98a5389f84aa8e08f2c402e4212c44cada9595b55d0b05bd2b01f47327d374b49f9de26a1221cc9da564692e6b8094518b325c1c412aa98eeaf89d93d55c11aaa82cd9b4d53704847d2cc5041f49aa420fa92ac216225c6b83e84947d1ae9093158423e494975bc8f042c779461de5992e35cb902cc7d1aeaa84892111f4c5354dd3f09504d4832041622ba6e5184a89b946137544b31f46b86b812eab94f54c732bd2d0b103b86f4dcb308fa6a0b38f6ad93f35caf46d13
private lemma k_b_6 : ClosedState 0 238 (0x100002200d000400000000000000000000000, 0x104d10b0490000000000000000000000000) := k 8 12 0x5842cc810790ad0a3584a297639826a4cc85abe49c8f020447a8631957060a8a9394e27e2462828590a12b42c8b2ac26aab92e6b8448ad0af8c60f228d2756458411625d610a1ac23c882013cdc8424584f8f2a18bc8aea62ac95a9a813e9f91613e25d7306b2257d2e41cc2b49190623c0b91d427c4588f1e4ad0a98e617954c690f24aa6a08b11e568348792540ba27c8912a27e50c8f49c471232765640955f52349c0e623c950a98e656a6a38847847c730f65c8398ab09fa7647c4f146a284b89a8e623d1302e523282be847c674d527234af
private lemma k_b_7 : ClosedState 0 238 (0x10000000002200d000400000000000000000000000, 0x10104d10b0490000000000000000000000000) := k 8 11 0x54c23655aea168518558558b146d4104a8ce276608a0892a8e4d5615652709ea464d43bc4c51f2764ad5302e89924454cb123c244174950778ba4495609aa4e5153d1412c51b2bc12e4083184d545156b385384895623d752541244952327628242c23c8d8f624c29cab6840a65589e588559330ab48c28a558a746c23c1123988b29c2b29388da6a5589f13d3d35c04a4893108b0631e40941a91a0962464881a902a0807b584353bc93ab258820c2a80d45524456c7958420415c93a9e1782b2488812ad2b28cb9
private lemma k_b_8 : ClosedState 0 238 (0x2200d000400000000000000000000000, 0x1000010104d10b0490000000000000000000000000) := k 9 18 0x2ac2fa55a7a11213d255895142041229395625cd70afa560a34ac0aa3c9deaa893a8a5c824457a4e2e44085c89e8e249c62aba2ee0b3584810489ae09535caf2ac5c9de11227c12277956286286aa9452e457a569183985bd2528a5c82e463033881182a2a4e189514c55749fa76077aaa58827a2e8b914529e9992b3bc6295e1de24a3151f25a89aa607904f89320c4595a26561049c9f11361c28a27cb9156cdac2226172c0aa648854d7904b89344c51ac240a6a28a08b11e568a29465d819f0b4772b40971048111e5981dc81039acea294611b27a53d63063455584514c08174ab102bd82c4ab102b398246cef15f0a214f44c8fab207758455ace9f84f561156aea4e4889381dc3da4e29c570ab96344ca781852b44103bdbb2b42b441182b392a24e89a8a04a913614b89de54d1b1cc2340a3515271440ae93849cef03c2a92247893956578aa92718a11b244246558a71ac28a564731260af2ac8da4e0492aca2a464b495023d2524e3a8939251ec1ec932c411e46caf44cef040ac22ac28a2ac9508d2c53307308d2ad230478ea96aba05589f1ac911452364a823c8d95e89a6a6b82b49704888f0cc08b1bc91104af025aa657417c24a2995627c9111f25c12caf2c42040018351543a922205611040de054910ea569465ca8227e075154ef08f03689f1543895a23e46ca292a9a80ccef0e21de1712fa39a664ad5954c9d81f49f28a077a3e4ed590ef15949c85ac25148f0ad0ad56412b54cc5ab24a89396226a51c8f8a093549c505334f4ab09aa4e8d92209a8d22444cc859625148f0075272569e89381d43891e29d612c4ab01622e9222544fc9395629d4146cd70af0a995e28d4514109a95f286938bd82cdb90cd3f58425d5323c5041ccad01453549caf1668da261560ad10a55ab21990ef1bc25c4b564791471475d4116a1927564b104d4a32b5132e531
private lemma k_b_9 : ClosedState 0 238 (0x2300c001400000000000000000000000, 0xd00b1490000000000000000000000000) := k 7 12 0x24c1ac49d590f24f81dcbb0588a766429c4cc1d458a56395152264455905daa22c4a94747d11d25a0833940932ed574b40dc5da62898538538468b716c2343755c1c4b545408d1492555b22a5da1a041aa25b5570124bb254b7444af
private lemma k_b_10 : ClosedState 0 238 (0x2200c101400000000000000000000000, 0xd10b1490000000000000000000000000) := k 8 13 0x12aac93e2b4bb05b8bb44412a11f24c972dc12b4846b2ac59a3a3e824c2cd514fc09f224224b1844ba65da7a0592ec2161bcab13e44a8209f2ea44a429381a411f544590d2ac97624249a6205f49c0ab13282a6649826615159d2741489ab2236a497613e85a3a13324c5da1a4882651b0a1166908285050ab46d3304fa0a44424e2382224994269835841489a422f88e8d25ba3e44811b444d324c4448b04a86515c122829111cc9f02422dc4722505222558b32ecf5
private lemma k_b_11 : ClosedState 0 238 (0x1002200c001400000000000000000000000, 0xd10b1590000000000000000000000000) := k 8 14 0x1f4ab2c427c43c558b3164bb1230868f2265310aba5a9d95e11529c46c8a8f60a746c8335c0af2241cc8f9769f83ba5a89846d1f0a493b4544551f0a9921565334740970da44a4211f4742242244112a44d531f421e2c8aa7a811624c95049ad21eaa491212641a360969125da1a57846c8a84112112ca7091877a36539061214cc12a99a1a499ae5b84989903ea3a48811f13d4849328413d2844fa424ac894dc02b9262dc772840ae5092e8d9ea046c6313e4492e0f515c868b124c8a9ae698448a882ad1f2569991517716e8da9e1155244c89080e63ca2aa48992bc2e254442a9248a3a01292e24cb122a6b890817690912c4a264689982628a8d75247d122095ad23a84b4779ae27c970999ae538bb1cc1321124f86b94eba84ad1d096a428996a12125ada8308895d423a44b2a4aa1a162089474912ad0b
private lemma k_b_12 : ClosedState 0 238 (0x100002200c001401000000000000000000000, 0x100d10b1590000000000000000000000000) := k 6 11 0x4ccd728210d42c588514236229762c5512663e84bc8990d544af4745142c4810448a154c91858953246be8224b12668ea3617647d133d409313e538a115410d2245397621a998054c4b54545224ab0f546d1f2bd05
private lemma k_b_13 : ClosedState 0 238 (0x100002200c001400000100000000000000000, 0x100d10b1590001000000000000000000000) := k 9 19 0x2bc9139410221ac6aa222a4f44548d962205612aa8e815e2e9220ca46cf521abe82fe6b83aa085585789714ea18434971429683290d19c25c04722ca71568e88a8b88ab9531a48b0ce7a81164b8ab47c0ca14cab13e5d95e10a19c29c8b1a66b96e21650c010b426cc410d6a28e622a5581c410b04c7110b1d44511f1354127e0578724dc734ed9d08990d15c4148a956c184744509a0ee29c730532bc48a364984747d14523a21a8a9ae171026a8aa0853aa68a91d3d481025ea1a0a43c1f50d544091514f556c11a43cbb09165c4ec2a2585432929390f67449c87b068a8414ab055a2a46caf0ab9532dc43d7508a90f5c451505544f547c6f62423626686a3a02dd5724e859052368e9ae0ab5d449d1d1ca10b4750d2444ec4eca98ae1332ad0502ecb747482a367aad209f09f42d13042b2a1564882bc3990d6a409a1c4af1aeb9a8a8a8a285584f12a0ab1742dc4f545153d435c2ed130a8a8a0e68984a8868ba6ba2a0af44ce509e8ca081175150b744cf55c404d1565785a39428a9e855a2a1ae8692208e2c409514ea290208e55a2a0be879eabe84548fa8a10b514d70470bb514a99ea82af21260a7514f511d11d0f6a29ae0ae11d2469388e1ea09e5796e558b0812229d2711c24c488e21ae6989639850c8f9560a74cc0af2b45da8a5551f3d40715059d2440975148135d050b101f4b725c8104b1cd1311f09d92f3d48143d59
private lemma k_b_14 : ClosedState 0 238 (0x100002200c001400000000000000000000000, 0x100d10b1590001000100000000000000000) := k 8 13 0x25c0e64f92a28406b9024b8af254599620f525422a458459022564aaaa0fa1dd6b29c24e488af1271152ac1dc3e92a236489ea5d88d855d454542be13d2ed2745561033a7ab6823a3d4579568a91b21aa0858a9a12e20c2365d850a16488538b135c434af5a447c2ed130b103d1224585392e16b2dc9395610629c123585271a6258e68a81228a97682ab234810f46c86aa20731f50b0b09028aa3a2162368e84990b4342364151d1ca0b55450d24423a8d8498bb434af1331531cc41434d1b474f55a455412854c8121a8a82447339443421a5750b22a6b8409ea82af204ba2a16218d1354c45418d130ba91d3d47285da0a23e89a6e2b88a8d316e13141489a6e1950b5555155848156479
private lemma k_b_15 : ClosedState 0 238 (0x2200c001400000000000000000000000, 0x10100d10b1590000000000000000000000000) := k 9 15 0x49c9795e35d1b01bc892ac2c4b3049a7e49c68420c39ab22dd450a28e69d95e8f85752702bd1f5653f44c22c5149f059a3e46c1165d84182591223e1129e8de19cab050877949224ab27d272440ef4b45b05b5141de44949013312145624892922b87346c0292d888e48a4e24e4cd45224ab2bc22619c9f9120ac9de448938a4a66b090224e08914e9ea928d9ae8a8254bb1510934cc8aa8a12a0b742c8912322a49846c8104a61409bb863188a9850654522425aa2a56539ae11209122551015ebc91291a2a42d1343427c2ec2249f042c470e24495610549c38966099ab2a995a4888d88daa604a9028aa9212a46d0d35c27a8d90d06f1ca2ae86a0a0ab4541aea792746cb122657a3a13f13354c24eb084cd532548990208959c2845d1272c4ab4540399a69f92747c8ea0a7a828a398ab0930810692ad6913248a3e0bb0b126454a7e0458e62bcbb16293a261453952311302c47292282a6627a8d83ea1e8e8ac8aca3e26e2ec58a7e23e23e4cca713d2ec2a4939628d81a57111d0b116e266538954dca2a92879ea13f4b42ea4a88ea0a9983b89fa1635807727c5992a5a42442454f524791525d823605826561194d7054abe2ecaf29d0d046d912c424407d25c4889639812262d571c493956ac8122a98102778d354c7305d1270e2589052ad591a413b44cb2839a0abc88e95302444b54c7356479016d1d1f4094af0b313e4882dc5792629c58b12057a7e498b10e49945531
private lemma k_b_16 : ClosedState 0 238 (0x2200c100400000000000000000000000, 0xd00b1491000000000000000000000000) := k 9 19 0x10510d222236444d316e4c85185651d1f446c911e423a214aba6612d1e2518b744c8881e2518b744c0999462cd51245052224c83c4aca2616a7a889859a364885084dd13222518e63ca3e0fa20a444f50d3156528508828444a11112d4f524c3d43b82264747d06b2e49714a45818544c7a92e2647d24cb701dea2815d27544914142d5112ad1f224414485670214a520c14a909165b812748496a3a2e48b16a5580ae1b89391d17c474672443c44884882455715c022d753021aa6a7890549c5f03f0fa2447728c3bc254488ee25a23a172244f14d52727c4744340ca8e92121a789725b8d618f09114a458851414848e9e201cc23883484f149c3bace0850f24185c89387894a2b52122cb7093a420909727891d244474b52ac75013b475791e47713e090a928e8fa0f147c48478a3a44c9109f11d19ca524d0b05b804127c5196e1c50d20aa891f56427c44413e28d0f20a9981c4795455909392d42c0892c25a892a8a928e828c23c4cc9f12aac8f22240854f49f01747124c59024c7728c12a2147727c0812422ba22414a109509527c12a879160e249ab23c88944c73043d5929a2b2524690351653109fa3e4844c41590147909f14244aa21121a52149c137039aea9fab2a8a268282253d26609f1f43488949c30a5653d08f20a46c85a4e2383e895041533564691570789214f5371e4570348d31212a23c93e082ab23c95a0f11e4a31dd1d028d791e45440ee4f8a35e51300aa544908ae2e8f298a1a488a090526220a20a5581c8f220a44aa20d208b2ac890415691a420a558a1224910a31841168785dc5744407756d3711e4f89b9462cc7948454c146879134741f469a225a9ea5d81f42267a87d5451d0b90ac8fa0ca5ca3a038a1e1591c51d2223c8518b3184f50444793d50548413e28c222ac8991f51d4b4b1
private lemma k_b_17 : ClosedState 0 238 (0x2300c000400000000200000000000000, 0xd00b1591000000000000000000000000) := k 9 17 0x59ca3049946a88538b1664204388454bb0bb28c674a71623c818ca71624cab20994d458d8703189f1dc454a104c8b25692608f1a44a9152ec3a820c435591a415a3187104a93e2c4484ad5e4790a30358fa4f9328e8859150b103598a8a8b580490fc2b8b38eec98d61d53542c9f058a2a08a9311ad4942cab49c91012d1d115564b1049c858ea908b112700590b49c298ae19c910978b11ac9727c42c21a12b1f52142c6b08b12e5895613518c2428e94542c04b4548896222208f095ab24744957c246a193563d1523e9091602aa4245899214a7098a162ba8883152b43418c4d490b4209110a858c561c12e958ad47c1d44f9063c80ba4ba16729465c85893d062a9e097474a7aa24851f11d48c2c462a760afa7a0eea7ab608d0e29a8c5027e3c8b14842534d1f044417c08eeb82e8faae2b82a94e95857c23419aae3b83145529d2309a88e0791d458a3e04b11c6294e93a2a04caee3b89794f47445496a4e4c51b0b904aa9e3c8da83f05653515d2b2368a82544748d1e4bb434af07509309346c2650b21e97824eb2a1e4444b425aa48b946c4c50b04b94e2ed0f4bc2aa858204a712630886842d615e42144f9723aa423c8256408916242ec1d50f222216445792923c806a988715a4315491a424c992542424b5350628f28785d8c54341763147912e49d0b28ca50c5062820c2f08aa163baf23c8b957442c12d2650b1dc9b9ca05ca162347948448424e3a89345423a2647902e44cb2e9f92e49d0b11526e6293e08d2c403c92aab8ae628932bc4dc50c544628b238808ea18c51c428c31424d5715c0ca858bb91e02e8721550b284775e4792ed13
private lemma k_b_18 : ClosedState 0 238 (0x2300c000400000004000000000000000, 0xd00b1591000000000200000000000000) := k 9 17 0x18a23a588a8816226a424357d2e208594e21a5daa28eb1206a2159900623a8951c41c458a3a0af50c62a268a88e82c51d4550f075434544262a993b0850e28e82d8989614845195e0e21749145426a3b8294bb14d0f044d15045544bb11d29d0d049829a3a69a223c8988a788f93b07109f1e458b3629ebba2a22a8695e14e0921c5152224351d09b92753c3ba262c829d1d2420ad9511dcbb1273151305d5512ed0d2a55903583b8b15651502ed59455311210ac96209190aac9351e515048846962a7a2222a8695e0810bb1263c8c22226294aa488a8519153142b218a8891d22c2844791a588508a30a703687e58817c5794e5186b22c1e45891a06b28c5290a0f21ac974ac13f49d1502722a62828c5f13e0938be3582147b28ca71153140a34548d916234b14ac0b10b1620d6236538b147412ec384dd4d26aada220d614d23a8590f29d311944540ab25d0b1ac04891a8891315cb1111314532e40be0ee17c7b28c5449f03191d15e5181984a86b1ec598160f20cc5784b8af14a3d8b31dc26647d1d15e3294e33207918c698ee4982cc7718912a1952b0aaa2a4b53f2c499
private lemma k_b_19 : ClosedState 0 238 (0x2300c000400001000000000000000000, 0xd00b1591000000004200000000000000) := k 9 19 0x14509a9262ec1ca5883b83b88b54cbb56409f394b1176b8a1e1795149e93514526a1329eac229a4d49ead216752c26a5189f49c2564fa66a0a160d34cd1b0b117616214554c1dd5b27a5da2615224c11e0c64b8ba0d62394630e0529422e53b59c1d458a4e4f88e81749a8d62c5272ac2263b97685809699a3a8da4217619c4d51f2562be12b15c3baae47d3b0256ac98a2ce9a8ee19d4f0255355240955253527c51848d491320f61a44ec570691dc27e9e84aa922929088e1472cc518c6ac97d2c42541ec5993e13b15caf0a0a925198a13505783aac8d23aa4e13d4d404aace3ba6a09f23c75162ac82c5591642e29e826a5d8b30a5591e42c4994740725182ad2105728c7505144128cc505054711c18a598ab12c1c9625c8132af91a085a4247d5715c27c15e9fa8242d2712e89a2a10f4d4ae8164c526a05931447a7657808354d791e44ca3a0ab02c0f45644ad1d58428c6282f962a78820ea08e89f42d152c4628a65c84850b13d315134445148e84d515045b1a5d85183889511c5998aa7851c5712e0a551425d1358431423c4f976a78a624212f42d1315728a15753ca2976246485152bc10699a3a3b85c8750b915e62a568683d8ab1460ab072ac8299721e51509393e0c651806e2e897b0e25628a8fa8e4b811ca3022c150729a93e93a16358698af08aab210d34c791525086981c952264ad10f0710c68a966498548d310d23e246a388e0815640d6ab88aa8e3c8455471a457054d1521e9a8d301a51d2fa858a95dc21ead91f4dc772ed31
private lemma k_b_20 : ClosedState 0 238 (0x2300c000400400000000000000000000, 0xd00b1591000001004200000000000000) := k 8 13 0xb6239165b82389389720c9f1463c828c4fa4e061c7911c8b2dcb90630f234c23ca916708315a4b8254479463ba160d31463c83c88f2a53324c1663b8508b322c08b1d40ee22c6109f1d5792923c80c2154b71163b89f1a495044c771e4932ec29eac90b2362ca0b287128ca9102a2853c7902f2564197212308eb284b565565134341165ca22628216458852e443405525c42a6642d1d02fa422161b80b747d5958d0f4c40f64282624743d22d0f236938f20be10f1e48b12e0491e4af254a7
private lemma k_b_21 : ClosedState 0 238 (0x2300c000408000000000000000000000, 0xd00b1591000401004200000000000000) := k 8 15 0x3ca7a2c4176a894b3944fc214a91320f20ae49897132ab8ae946968588969410b756c9e9769085b82dd1f24d3103a92a0752555901d424dc52141dcad5645902a8751a4b103d86f0c4246588484ac8aa568ea091a4228c75046a425390a04790a234751c4b91630951262d8418474751626988991f2ec126ab92716c23e4fcd30dd21159292095564175714ec4f495a3a11a9a9463c81dc3c96229c9945454455d1d11553c16e1541555102aaa23153f53c0f24b89aa2a8ea3e09a92a23d1504a8a79728a8ea0750934548d2c43121498a9d8276a8a3e16228d2d05d96e90a2612113f242da8aa11323415f1e4951725baba91a2223a0b118ab48b612644c4c51f27a9083896a8d81c40b753c988f24a8a956c226968b9a4646c0b744d2d14548c23489a36ad848c8514f1e489aa26289892d131242a0853c18aa7b6a2a855c775cd230aca8651409929d5729e9a9234ac2551b4550d
private lemma k_b_22 : ClosedState 0 238 (0x2300c000400000000000000000000000, 0xd00b1591008401004200000000000000) := k 9 15 0x418a12340a649c5727c2d2a782854f0bc08241811e4187627c5756ca304182b4431c4a32ac12706449c5f28c0ab234519165b80ae0ac7920c11a5b9164fa160b70412b44693e2b65185195600bc574ac1ec04e3c88518c9711e51844c41a7e08b1529aa4e4f84182ce4fa4e51c8b161045ac2209465b84285f163042aa2188e528c97956858d6013a3a3c80ec4b8f22a48312705ba4e3c8a922c4744848b1524682628e92142c88845890a3e51d7330a3289091d12142c12722c4ba4228d1500860e4833952743cad02143189742c216c8851a1acf8be49d2b29c216a682263c92e22d5505252703d86b17c53a8e45822c6d04b1ec971270ad54414d4905241991623d6102991623cad5647945422a44c8b0790792b24b8960e51d00ae3c87b4549704ed1525c53a1614e053ade07a2a46a225881ac5089a91a458850a1051942028451ac224ab23c9161621e48d0a321515085079023a4646c8b11a24646c2a48302f9464288d0bc27c5353c53d2b434c5
private lemma k_b_23 : ClosedState 0 238 (0x1002200c000500000000000000000000000, 0xd10b1591000000000000000000000000) := k 9 16 0xd30af95e5389a81a64b8412dc8908d2c51f11d2920208eab0b328582dc9714a0468aa25c51a6653824a69a6612e11638823c53235512c413e06bb360792e15f584a35bc095916bfb723ea163c811a9994e053aa2958b982f2ab916d488ea9244a1642834c24a69a665881f49715f35d0b06b91d02515d0b35d4750ab3d48d02662e92e28d2534cb101ac2c4734fc8793e2cc26e10d4fc8787a209466282646b0a31d44ad2504f85514c4fd9b06bb363aa6a85aa24889581bc5712223caf0aa88a53c9f05b93e3a822cb729c12e2855727e057cd72449f0478aa13e23d5d2bc13cab1d411f52499a56067234f529c10435857813e1c92e29c41097156358da13e23e9d93313b27eac81e82349713e208215247909f057aa23892244a4205391a5782b85594e4582de0791a4b80e629c8d0a7264af0a38ae0c65391613f4ac9884ed3f1de05f20415c39824899b4a229121ed5904a6984482542c971b427c04a858ef25c234234778f622caf029816f14c1f8aeac88a05914c18c890949734c7900f2b78be0af5bc0f0570a63eaa22564c42462984ba56558b33bc0e64f8af31417c4ac9d93e0ab0949742c912c4104104471210da4ec105332dc1043592e09f8ae3a80ae4187353c4106b14113f266418911d4589eaad80f41c4858aa1b4b105514f55c554b71d4ab28d15
private lemma k_b_24 : ClosedState 0 238 (0x1002200c000400010000000000000000000, 0xd10b1591100000000000000000000000) := k 8 12 0x932261663145887a1134fc414b115e6b89191f0589ae2bd3304b848926cca3643c11e4dd1f24623e1ae3d46b28e99852844a3a8782e249a7a162a4a36ba84d51f020c47aa24d51d4cc24c2bc4b9628dad25a852844c7314a518498b122c29c5895e0a51de5382f89f15123a3e81cc4f8b7124d73141cc1cc528d74350b2140b729c8590a4d46d06b8a542c35c579625aa5a09334c2f83c828c7911b2151d1f42dc415690498f2cc853882ad2524570a70a766425453a9208912a588a754c730250931b45a91e5782cc9318a0830519263ba623d55b24515
private lemma k_b_25 : ClosedState 0 238 (0x1002200c000400001000000000000000000, 0xd10b1591100010000000000000000000) := k 9 17 0x559ae2bcb121629e26e8985087103895b6d4ce9791e4f547c0414c55653744c314d748c1622ee8f92b3d42f23ca269284ac8fa9e0f20a9ad23c949494959ea13e2ac0b25881ccb11263ca4a09f34c55a566b81ac8901dc8f1121e8f28ea662ea0f52c41ea99a0a25613d47c8e95e0ef4dc959420e255b124482ec589ea0972c4d723aa4a361350f423a2c852c519762c4791127aa1e0958fa2a8a30f559c828312a88ba9892d277825c5542cb118a2363585a01dc8f102588bb3bc62ab21ae1620e64b823cb12ac4ac11b3158525423cab4747aa922481dc9f059ac24083d4204772ec3a81c523216b083a8b15bc8f0711de04baa23bcb1176a4a363c817c27a7792e5580627792b266559ae2a64fc27a48d1d0a4a36a79de0ae6295e3d4894540d742c469622ec07724c859a609334c2844189dabe4fd0b5840774dc529260953d4bb1c426a15e2ec12e9f93766c284935841cc47a7a2985d8a893b0ec4dc86926126338ee0b310654c8111e7aaf214a13323e4983e9622ecd305309309aa882cc124af14c7d2354903e835c7724c5d9a6ac8f20bb22a4f815d951ae474ab0899762ad0b05890b5dc29457a760ae15e5f51f0370ee5d9ea699129086b87a97606ba164796207b14c4788309314a35ca107a97638856c930498af1f4b102ba3a5da920d723c12659844c8f2ec531eabc85d89e93f11d43cef1131c5591e41151769095606b9562ecb11151152ac5da3a77835cab1768580c40e95e2ecd3224b5
private lemma k_b_26 : ClosedState 0 238 (0x1002200c000400000000000000000000000, 0xd10b1591100011000000000000000000) := k 9 14 0x3121752544097622c14e0a71cc97022ca71cd211e40811cc790825aa760f21de42d152420894540aa538894848b05647945424c45489484d301de3987b1e4a708303d94e3c9125a9ae2b21515a46104ec8d88da6649806c570ce5d9a62662ec711e41211b4890931331460a323c40af211e2055934c794541ac0572b6499a63c96a7a83c91b0bc8f21120bc8ae3c86d1cc529763152d0184b72ec2d4bca1616e1262251f0a5112858f290a260d74941f50b01e59135c22413e4498aac8da1a611ab7834c469123684f49d9533d415e4989714c1462bd5b57c0f54dc23c8d95e0531dc8b03b9ea5daa23881d44755127a6b9a60e612e6ba163ca4221e4cc4ac98a920ab1542542542d5241f42347791e3c83b91d0734ec234a793b1b4892bc099ade1ec1c4731e48f0308b255851d0b0124ab4ac859de4b84b849902699ae0a35244ec13b24c4ac7d1e430a92a8813d23c8d8f2185511c4f545415935c81057824c6d0139ae4b9562ecef05592e15335ca742c6991213724c1ea9b8d70bb3bc54d0b23c1ec4988f204792d4b1
private lemma k_b_27 : ClosedState 0 238 (0x100002200c000401000000000000000000000, 0x100d10b1591000000000000000000000000) := k 9 15 0x4dc9a854d512c410416e69a6e11e08eae96d4ec49d3547c12554415e20a3e2c55324604f2bc12c224408b713d5313113f4cd235f4047544af4d51b08d84f84fc7709ab123e819922a9aa25d89b82ed375c49d81a4bb4d51f44c162a889b8d3176408ab0a3022cbb1469b91e2ad27092a3e01c88ea897615123ed49892c451416ea8959494890999262365d83e9624889983b84f91e29cb10ba86a498aa0392ec2f2ae899a92588d27a82248f23628a2fa262a2a4e4bc5151b2ec14125ebd9532ec2c43d48908920cab015312d3f27644aee4784d4979535151b47c0baa98339562d28da6657824c5d53b2aa2162a68f84bd1f216b9a8a0931ed59224a5414077246505132441dc48d572bc2bc2bc52a6227e5651356c1ae0851ac53abe4fd310d713f44d410771452950542c5e441426e5daa648d7d10b06b24ca09ae99a1a14946c35c938e20ee584490b69715cc7a82484c51324e5b9056241c446d5521ad4824825841215491570a2a4649d0502784957d1b21a578828428f51dc912ec1e45848314605aaae0f2cbaf24980d6cbaf25d82955521a1972bc7aaf208f1565d8a75650502bd5f26eb4a3699812b12d5520435c24dc5294b58112b08922b404b2248b12608908128c6b02724c37020c8935c3f0224610bc972dc4342242586b35c5c94e0892042d29992b4347755c0faa889d8a558426a4ad6119d51555069a8a5854949c1124c53b1452aa93855c8b50d0f42d1d
private lemma k_b_28 : ClosedState 0 238 (0x100402200c000500000000000000000000000, 0x100d10b1591001000000000000000000000) := k 6 10 0x35d7314c13eac84fd5954c44c99a824485b88e9314ac0ba9794314509735c25ea291d6e435c98ad2958d61161e4474ab13e2948942c6a46e43723ea1626255d154aca7
private lemma k_b_29 : ClosedState 0 238 (0x104002200c000500000000000000000000000, 0x140d10b1591001000000000000000000000) := k 9 17 0x15a12c4d4238558a31cd5708e8245452b43e8769395f04ad514c43325e443d915542aabb96b0c7aea4cd5f1b955d6150c5453b027d6150c998306b0a868e8b7a7616ea9ab209f35c0d6918a9a16b08a18ce9254ec13d533d427635a918d695afa04893e6b8082458a3096aa8458416742864688f14642827c411b43095a11a16924440b3a0b765454d7d4940b760d55143674ad3d5410be9ae27e142abac215912744cadac2208d299d03988b1a6a195158408b27cb754cad4d47509a9534cc11614640a4642d5f09a91628d2706b1232be49d1d01ac4191628cb75652b12b2822ae6741532048b15e9a8ab9275054307910a09a916b095510408e2aa2084b22c51902ac95a08122c0e52048308122cb701509719c8d3d4a70729162c25246915f00c56150ca2a4e4cc21e9293f10f12560c4fd5b30e20892825c6f56c7954c11e10456c7954c16e4593e9d818818aea65405e4f84294e20855849c8b27c6b48d590670676a4ac813e388da11630b3231a60d6f05b92e1ea234234711b408e4584184b88e5390a0458e2579222080e25783890a0de48ab227a8214104c1c815ea0b3e1f88104b9560975649f1ad7d224133664a49022aa1995d4ce933256b0a4628611257c22c9891354c9d9021ae11293a46be815625d432042deab93f48d41048c4fabe39871022c8966411291ac29382768f92e28cd3564b1
private lemma k_b_30 : ClosedState 0 238 (0x100002200c000500000000000000000000000, 0x540d10b1591001000000000000000000000) := k 8 16 0x9791f26a15329c0974bca9aa258a1e15e048a824ed512c5130534aaaa258853849c69aa258a1e05589f174970224d49491742592e2dc6b08b04f095949174971463e94e2c25241495f46b053afa44a8a07607650d69292a6847c6b1611d5354ec0813725246b09ebe83725246b09ebe84584ac9110a558b766c3b49c0ba3588f09dace49c9f44d0b05b8891628fa367284b99d02aa4084b43c57d1b544b10a1a6208952498a7609aac2238a189aac21022952b1cc2aa5252b0970a52dd3b08b5048955c0529024584c58f1f4a70aeaf80821d48b122558155515a94ac515491f52742d1d
private lemma k_b_31 : ClosedState 0 238 (0x100002200c000400000000000000000000000, 0x100d10b1591101000000000000000000000) := k 9 15 0x11e3d41342c243d270d742c8f1664882bc8f0f52cc8d040b124a86849104085d24449cf55ac23a2160f55850529ac78488f55ac8108ea4e91a92226031aa6a18d3455591a415e4792d0ba0e246c9b92611e0a30ec4992240835c2bc14cd75cc2ea469ea82823c1ea5388f20445482a465ad614754909893d24423455d5115327a8786ba168e80aa1cc8d24e7a84cc8f891a4e4795e82af2023d511c4f51ca022c47aa2389ea3951308b1220aaa46b090212349c8f455591e41f41f50b04b16a5651323604bab225839825c5382ab090215e35cab12501ccab254712d423c14124655a4e2390b24412c0e2ac91e3ca2a023c99a86524af0fa8e835c08453092a48da0af584ba849ad2096c492282856811a1283145450c34a0a57849c9f1a608e57922728a48b4849aa252505023d511c5590af0469568a90f2367284f42ac8f1c4b508a9560bb50c63244f522429c2ec9110535c20a1c823cf51228a80d6105950915d4bca2a3a83385529c44cb1098855853abe55cd745454c0e2a0a2a26a8d9ea435690bb10535c2eca5524690e5024cd32367a9154d4a68b08294a71269a8a889f16608f4548697624a44c23d152c47101162baa65d8e50d7454869a621a35c5296eac85d8a304f8bb23c911ae0858bb13e898e6226529ca0e635d0509a8aa7aaf21ca1251dc95a6220a5282dd0535d491e41742267290d294b58294899ca092b12b0949414868720ad1e44887a8d724c4b8728a09ea5d9a60558612ec4ecb53d40da40a2a0f28696e0f52ec8d224a1
private lemma k_b_32 : ClosedState 0 238 (0x2200c000400000000000000000000000, 0x10100d10b1591000000000000000000000000) := k 9 15 0xb715c49c5b95605695693802190655a9e1796eba811e13e28c512b442ab23c82bc50ac208b27c5195a89a2a0b095a15aba9460792b513099a1a15a0a689a2a858d611b4341e51510d0794540b006211e40ab23ca2a5683088daa211d43ce5194a71430ea0ca02aa9e8d90f544a9085aa65252d0b909146c2b2a8a260911728791b474e515d13314e28ce50910a591d2464787d14e54a367a872826ea89223951f0a949405523c53aa209b82f956478ad544910913953317b0a94fc72a4e82823aac8f21591e4244779324784f89703693224434d5912c15e245592262e847c99ab244c0ef2ec579221de9989609104b13e3b9762cc3923c1223d5590b344c8154c49ca984acef00e922505275640ba778710ef62c49c24436ad2b08d2558cc98918b2b429e138a78a1ad625aea14f0f23955105304795ab4828cad53c8107109112b25cef03692e6989603e8aaa882cc810e648872ac827cad44cb903946b8eea785c844d9b3bc93a8254d1b454b1
private theorem closed_b : ClosedState 0 238 (0x2200c000400000000000000000000000, 0xd00b0490000000000000000000000000) :=
  (br 108 (br 120 (br 150 k_b_0 k_b_1) (br 130 (br 137 k_b_2 k_b_3) (br 136 (br 82 k_b_4 k_b_5) (br 144 k_b_6 (br 164 k_b_7 k_b_8))))) (br 96 (br 120 k_b_9 (br 104 k_b_10 (br 136 k_b_11 (br 144 (br 84 k_b_12 (br 68 k_b_13 k_b_14)) k_b_15)))) (br 104 k_b_16 (br 120 (br 57 k_b_17 (br 62 k_b_18 (br 72 k_b_19 (br 82 k_b_20 (br 87 k_b_21 k_b_22))))) (br 136 (br 92 k_b_23 (br 76 k_b_24 (br 72 k_b_25 k_b_26))) (br 144 (br 84 k_b_27 (br 92 (br 134 k_b_28 (br 138 k_b_29 k_b_30)) k_b_31)) k_b_32))))))

private lemma k_c_0 : ClosedState 0 238 (0x42000c000400101000000000000000000, 0xd20b0490000000000000000000000000) := k 9 16 0x225412620ae2627784fc2ac4fa4e5d89a9453dc590ef224a4aa245409f29493a1609302a92638819893276628f214a44ab200797627c8918a05d8fa154449ea0aa17624d514c475b120c524c5d82acbb15a93931564a90a90498720ac0de24889314d706b98a529315252106b98a4cc8f827e2c8909766b822635c93029a26628b2ac88954435c05db0a5752335c490919333ac98ab28aa2207b33a0a6338872ac25c49c858aa13e468ae08b27c07e5185d08d48cab07309f15601863822cc7156be80acad5145d096858d608b0b6468a90834bc0829f84189781e154ef07d2a418e2b91a5582482ad8f1ea9f9671210770fc1a414c3b84a2491a02491a398b33bc494a927c1cc0aa0ac5d15c1cc0a62e8fa5581dc9287322c1cc8f12d0b2ec3bc0614bc0fa1ed3715c13e2c8e67781e06b19c1b43385f03686a2b40d6cd87d0a466c594dc8d8ae1cc8d0728bb2aca924c28c4bc2c86b4f427c5d8821dc12135c3d89327c13e248532ed5308b12f2ec4b893828c4b8be1ad3d022c4927c4b8821dd3715c12448c8704856124a458a342c24a13d125611cc1044845322c9f31c31c5da3662845815803c5d14a3d91e09f14c0373bc0f1cc8d97610e54402d694832067785441bc2f8e624a499de07824a0841bc610940a8ba5495623627c972250915f121322029515612fa858889de13765442d5d2362c20de1dc555040d2418774c51501dc37a4e2a817624d412222a8282148aa1a56d02ad272e65d82882b85249ac246a7a1272ac2ac5705748f092aa651cef0690051cc8d27c1bc23e419de04b1a48d2acbb05104f855aa22a2a08b238926ac8908695090ac2ac25c8312500222a13e5dab223ec48560e4ef224c1
private lemma k_c_1 : ClosedState 0 238 (0x42000c000401100000000000000000000, 0xd20b0490000001000000000000000000) := k 9 16 0x892a20a347c0a7112c484203d912a2a825652721c07b14627c8329c49483891907514a897675875875ac60114258530846b1f49f0710638899d6bf885ae24f8156249ea5db12079094ad044c7d31a2e844c9f04487d1ea24976c480d69390e56a8a038a4e4382a292a8e0118924489327c234086ada4a5d9d6aea521232ec4f820c891130ab48cbb0c729c628960408ba114bb17c1562e8478c71e40ce2e85520414e2c91a072872b86a09563090e15d2ca9281742ec5915ab18e54f446c91a9210e0538baa291e0771745698e13d2ec30956c882ea108ba2b54105d0aa15a1162044b2ec1dca74c46908917608729e298309125583b8890224085d8a731c7d04f42764fd651474f59104108aa884208a2ca4a03c882114870d2569ea8483dcf50498893d44a4eb05d4257f020c450638815c47d0d212632e448967585583686a137236a995f00a929ea5d80815446b04196e4490e1454a4692b5210330bb11420647c84a624845509f97648442c2a64848f1565d83b8094831b42e94e185091a41454a48491a1564983d43d86120c0a7afe4949f4a489077027c491dc892ec498960ab2240ba06f2ac452241562a9065d8be04b0f61548308d2ec693acc1
private lemma k_c_2 : ClosedState 0 238 (0x42000c001400100000000000000000000, 0xd20b0490001001000000000000000000) := k 9 17 0x15a27c2628881ac8304f2243d81e16327c568567782ec5989a1b402b2c6b225e4195144d0831b40512a46811ebf93e11a0b991f5148d124bb15427c658077254550848924693e5d81291c53727c5d92611a216659128984f8c704688b27cbb0bb2241dc29c830358a720d0b025c9f18e15644827c7b3dc224bb42c2b04c57f28ea28c705390634a448a38f60780d44b0418895145d0741a241877154ef17909f0d604b514bb0842ec02906579014ad235091a404848b1063687927c12c7792e0898923d96e4484183983b4bc10623c5742c0ec11a948ee5b9761314545d83dc9f16e2123dc2127baa62129fa8a084b1e8584f96e90a520894844a45504497627c8d03c93e388e607209f8da949252340aa1cc6d042d211c47927c6591e49842494a162dc06d0f2ae8e542c5b85e084a524c50b0e52dc2424a4790011b4604848aab088210b1de2b842c4d1cc8929cd704193e0490ce4f91a0ee03b19c308f62acb70ab03095627cb70d721a2cc03b8676a5291249f03593e398ab23448c19cab20c4a9760bb0690690f2c793e4182ec168208e64f842440c8920cab3bc06710c891325b94e0aa22411a338bb07112c08319c8d154ab13303b8cb2ec17159db34cc8d1cc933ac27c20c30a1208d86115c9301b490a122a8d720c0c2848f6090b4a369125b8164931c4f5
private lemma k_c_3 : ClosedState 0 238 (0x42004c000400100000000000000000000, 0xd20b0491001001000000000000000000) := k 8 17 0x538d64582a89e834a820d208b0670cc691540811548b11224a8a5d88d92e5282343eaa256424e8582ec638498fa224388e621643aa25654544c0e64585250b0550e2458c712e6b80490e4795e428a5d91252a4208110e1cc9308f9211dca70225371cc24c8102d8be8e69781585ccad2345ba4603bce9094248e602e30a3e0248fa35c308732351b5140ac8e6b0a8a14128a04ab68e65683488fa16158234612dd210810ef11a399465d828d1f2421462ac15656877234246558b720c2341bc4f8d20b0a16259ae479760962ac1cc9f29cc7044a3e0358561551f2428581023e9265b92e0523a4584749761273a40d693ac28583a4a713b13d22693874a3e48d0b0ac31c5189b89198e092909762460e65692629c8d22d0900e4bb35c1ae21ca48f298844c733a4b1
private lemma k_c_4 : ClosedState 0 238 (0x142000c000400300000000000000000000, 0xd20f0491001001000000000000000000) := k 6 11 0x31cc500e86f31c5387d1d6a381022aceb15406f1342891a1260a240815c49234550931e40138954fc90b3ac68c23986880288d12a2920d64692f1544a4796a4102234b70847d2ec0a1a7e7b8499de09a1848d1ccad
private lemma k_c_5 : ClosedState 0 238 (0x142000c000400100200000000000000000, 0xd20f0491001201000000000000000000) := k 8 14 0xa38042aea8e5383782488f5847483789f574b39761ae024b1a14ac48baa18988b1a522be1482985d96328e348369490a42101ad9957c495842ece942c51c538bb02989f12e2b817c479562420ceb092527c8909284a24227e3dd431d2a281f43bac2639760ae2c651c9f1ac35c3994e8585602924a49835c5f09312c0251043f0ae34a8e58c0d2418638192ec05f0a434a8e12a094bb1ae3385d8a62a819cab0ab0bb1cca7b1a3080a64949f1662b842cd711b5142bec6a425d8924682c20de1ac490da6393e0ae31c010ac2638d221c9f51c18e57ca384fd252520ae0bc14c1f296af893a8e368938938da2a93e12928e2ea162424a41536352124a399266b8c68125a91752bac68e635c039896b0a1627cc72ecc5
private lemma k_c_6 : ClosedState 0 238 (0x142000c000400100000000000000000000, 0xd20f0491001201200000000000000000) := k 9 15 0x4f8159960928094690bc6d20c10612a1a4551cc32c4a4a39063c90e2dcc502346701645d1cc339ae55835c7308308335c4a420afe3687927ca707302b8920811746d32c41827c1ae2594e4189315424c0b641835c0f24d0b024c53a523dcd74bc2523dc9f4ecef031d4720c053092226398371ec1cc874bc0e6438398f620d0b06d216499ae04187b1cc6d27cc506288901f4b357421c52acea390625216615c4918e4f85295a5b92e0de1dc17c8f04f88f14c0ee2acb748c598ce1453444483b88f0740ce15cab00ad5ac2542c4b23c07d03389ac6891842b084a4f91a0c6ac24698a3983488d08f091ac24684f88f42c490a99232ac2349f010840892b096b42cc707702be2089294923234629d616e2341a44684a12a07304ab091a22a40892252252979233ac11f58c7305b8ee9198e33806423c492344bc8892a20426e8a911137089ac285a52216938598d11ea91afe093234418498fa08240a8e0e620c23c0c8095611248d0730570ce1dc2dc6f62c816345b15402dc268ba19c934dc5702b8931062a84198a3984189320413e4a806f12c4fabe2a91e20cc7024d1309309f544a5a5e7786396e758928948892dc124c54847900cc2b88d20c4a98e0aa759450770b70a20cb154228de0ce2ce3b8758aa1cc5d20c2162a83b8792dc9302f84a0ef18a9781e4482b80ae24c378830956d2ea8891ac682b83b91211a28a349063020e6468b724cad184bb
private lemma k_c_7 : ClosedState 0 238 (0x42000c000400100000000000000000000, 0x10d20f0491001001000000000000000000) := k 9 15 0x4c8071585130713ac9f0eb06d35c9707300e6bd8da8983789f3ad612ec1d65d9469482044487d12409191acc8325244cc5889209991a2c4494a45502496e3bc7908318431a4989aa8e0988da4fabe092049252a48aa1e4bb05518a13e5398e0628aaa392e6ba220aa28c07213e778948aa398185291f51334409491a9f9762b44d40e64f8a73143882acf701492642cc511b2dcbb03dcc6943085aa639903124c525cd705d4a2ab24681ac8b0292dc11a1c5616942ec5b8715b4a2a527a84fd2708304b2ec639ae0972942ba529ae1585284dd27052902124d712f3acbb06b31c5196e0b122c638e212f3ac54c0a60e55d012ab22e8a483a5284dc02a4a209ae628f20e616e314a503991a7a8988468c53ac7aae22c20b094a858b74a4448a882e83908b1c424cb74a428a2e912b89ae12e0975141565d8975e4890388b735c5040e2bc96d514a54a4ad18420c33820c5d0d63c87592e0eb14a458368528f24bae22760615b4ba81856d2eaa993b3142864eccb14310249a162761269b9270309ee13e0ab15c2924c0522094e94846da91a942d4922c104087216b69751e4c531cd715521
private lemma k_c_8 : ClosedState 0 238 (0x42400c001401000000000000000000000, 0xd20b0490000100000000000000000000) := k 8 15 0x24629c4fc97a3e12f04f72571044af21c8176a1912ac817d710c215e36823c650823480965390640aca928ac88f95951c1475e46911232824abc98151c6d4f42040d25d91e0328ad5e4790810f705b564931c551001acbb2ad591243c88a156494266298998967b91f1b413e5d8ca5781e8498479ee8e81e836953114bb17c8903d0aa1690f41c411e388791bc9f176a887b80f257b529b93300f724c711548f0388691bcab27d5d2c52108e8ce0da418ad08f041ab255a660790729089ba3a28a48481a46092af6a993f51c08354c908f62dd1f06d0ca9e94e09612123c3d03c89e8d24793e5881dc41ae208492154c9f91e3480be9093f23c792ed31
private lemma k_c_9 : ClosedState 0 238 (0x42000c001409000000000000000000000, 0xd60b0490000100000000000000000000) := k 9 19 0x288412149084a01dc250823296e13d694ab234252a7825c978b746c3b01b553246838b72ac9309785cda9544bb0e50242b5b3a4ecab0e5125550cf9561253d4a446c46d513a45541d85588201ac452ec4f9562e81565d9291ac2ec13e2d86f4a45d06f1b44900a5412ec1ac47cb2b6223e5957933a948ca0282dd290651264f8352bf8bc93d5c46f0558da194832ec2d0b4aaa51424c4ec08acea4205f5ad532ac24c1882ec3d1240ab24c3d1850d5046742f649804a13db324cab0218de24aa618f13325eb487a2350d0128c22a2249ca948a29693a51d17123a02e86d5fd290610151b51d06b2ecab00657f4a42ac1ac3793e5d8ca84804663cce93e5d81bc9f22c28abf9251ec21427c8ea525f4124114248de0931ac418da278248a993b1210f75042829993f0f4491bc020a661284f1bc498831b42524f8a9a3a388a61330941f8395291762487117c12314d29054c9f8de1b4452ec4ec839ca2e956ac9120891ac11208d195232ec6f021214c8910a3787154c932b4121129394b10e52252308d16b12c162d381b42586963c0f0835dd232ac4fc3387b82703c13b4dc3757c9323c1949780b51d48c07954c20c20d2f46c3b11d0078d60d52300f54c8f24ca7
private lemma k_c_10 : ClosedState 0 238 (0x42000c001401000000000000000000000, 0xd60b0490008100000000000000000000) := k 8 17 0x24223a13e4784b90612120c4095a858d610204948f1328589612312c9f20c27c8b009d3d4747b29c04faa63bc7708f13e1b84f8b6a281ca425d80ac0de1ac45042a281bcab5648909304a46f06d24cab19606d0631bcab2ec24c5922424ca74741472ac102559764483b9264183d8930948de2525b8cb0b28b70a194f18d7f06327e92a5224c9f019486a4e318086939231bcab1262d60924f8931dcbb2241122652308124c5b81dd0d0ca4f8bb29c0472ac499120931ec2be99863a464f94e41810636865126538bb2b44b03b94e0da0548303b90213341c8308129c930998bb20c8d154156156bc91a1321474a40964198e0834a50d27ca704588132cb11a4eb
private lemma k_c_11 : ClosedState 0 238 (0x42000c000411000000000000000000000, 0xd20b0491000100000000000000000000) := k 9 18 0x1251ea0f765cef1651eaa488981949950c42d2f0454949f0249ea5d853c92a660a72652708d86593237829c6d12c2bc11223caf1963887aa989a84bcef47415e0478fa1153327ed284a9290b27c1ea92976b484944930a0498891c57f0af4949f5741328e88e95e7284695d04391e09f44c46caf1d6aea8202ec55a368e90e11d2ac2a68ea365782051d23675ad211308b4d47d0ab07d23c9f11315e72aa27489384081e91e1d25da3e0539de99821c7140d1d07d0da9282a84f89105503d0aa8e89140c3d448a660554d46353f49c8f0e9081891a6e47827d4f1ea55aea3e8194990498ca4f94ea881c449c87122479ca9885192512712708f0d57555410e2247109392205510e389ea47810ed882d1c44908907b02a92625cf54dc03302aa06a88e226a13c2da4a7a81547b2448f06f02a91e224712ac122938449d624afe2524c41512244ba6e7a87a8438279123895613f1233dca89ea47ae24f83d48f0379435748907d12723c350af0ab49c1942ac4dc9354cf5494bb02eabca4601d8ca2a9260a1a9e50450c99aaa2a818aa09311559d14f02aa6e4c5a902d5a57512c0be658c508b1022aa0beca91e0278492ac5f224f509f09f23c6290e1e8e28ea421274949085d81dc4f90e2452713b1765791e29cd9
private lemma k_c_12 : ClosedState 0 238 (0x42000d000401000000000000000000000, 0xd20b0491010100000000000000000000) := k 9 17 0x9f09e8d6388c7831912091aaa9f95d4f49a84ca8aa8808318c47a7e44a8208310442c810448ba1640ce2185591238892844a1640aa2031ca33a53f0aaa1647d5d0b18ee9aa8227e0960e2358a700b4891c41ec41882bf93e01e8ee2183b8ce9129f9769090e0aca4a4d4810558bd9763148311e27e44a820a327c41a4212610c1561948108f1492442ac41041074851324181749109f8de19c21c2108142cbb028a424f91230213e085105754847d51412523c2243ea424f828d2512507b2ac892453b2942ac4841ec715542ac0978a616a824351b0ab48c9106cd3348c04954c2f10d22449a424f85592321a061d512b2baa4605448754cab47d3f05447155423e112aaa825d82e84c897aee4dd5105d5049146c0f60a6434891064f883853053126015af6458a48c20d219419d6f23ee18b795116d7508f9121f59d174bb48545123019a1a4f84495606615648c432ec27c9190693847c358f623e2aa4495618a2ac9f4ecaf07d08d8765781d83d88e25cab08714521a1264fc99a4a08606d2ac8695e9082a248c4321d272241231bca303ba461029790e3e89194e5d812ca7034842021902a08764380f6518bb2040d2408769184382248748c11c21a4944717c2248751cab20c1ac2245384d4999275449087603d0549081c4411f4494340a380daa3a7e488c605d51d0311c096a3906449564f9d610e12728c57a4607b0939029194612721cc755421a23d5128203b11ea89412bc06b544ac9466392200ee43a3e9f92742c9781714fc93a4637885840a464383b86524d5104d53f24e91ab2123615292ed13
private lemma k_c_13 : ClosedState 0 238 (0x42010c000401000000000000000000000, 0xd20b1491010100000000000000000000) := k 9 17 0x3151d04981846f2ac5048122410a329465d8658b707b12606b2b54705147b31d3d29c0410ca558812241dc932ec24c106a8a466289614e4240f653906106246474932ec550112248a718e8d844956a085048904c941314c70504bb46c4918428a494411251740da155792ca1c8c50a711d01f236a2836aba005a7e574bb16e0a9122ba62a822d214e3146160429c0ad10430aca1ca624084981ac8f055a8a44a1613e628e24380824382ec891bc3b0ad1762821c55324c20c23a8f85b89301151f20ea08a25d91208d24c070c6f0d628976a0844d45544891092a262a6e0064bb2244987b4bd1b1940512b414e288998e2a992647849825e47c7111a4990623647406f0d6a08c25d80c2a29762128ea3e4495657804a10a1209291222cbb106c488e88494524a30809ec788228a448c55c4810ab0c704787218465041102082205971dcbb14e9882a29a91d314711f410b1c41569990b20c47420e7291d4cc8591e9e8194156328514654c4834f4bb0bb08fad23888981bc4f51b10418d0f441204bb099a3a49c92a160ce082082409760493bd1d47d41224024c44a829b8ca08b2ec8157419509314a5
private lemma k_c_14 : ClosedState 0 238 (0x142000c008401000000000000000000000, 0xd21b1491010100000000000000000000) := k 7 12 0x2ac7d15a32d6318c28d131311812920ee1947d1962e84389102341b21c48906039137262baaa24a47d08332d250a890e12321c8d01bc4b1a40b42e90e478a32b4bb08312e2642884384ec8707b10e858c2145410a7a9226e27ac895149404ec7b21c3d1dc3e932488a7848ae69098a17319427c27c8e8f62465d8919063482064193e75809c9f3d4a7
private lemma k_c_15 : ClosedState 0 238 (0x142000c000403000000000000000000000, 0xd21b1499010100000000000000000000) := k 8 16 0x8f83712f05a5c4910ab95147c93a625040d60ca5d8fa23c23e5646343d504a297d05da82b291206b1763e81291e013723c0a85ab8aa24885d82e29793747c8d922a282451f24ea08a490b1712445ccbb484895d41763e88f6245d01491a4329ea4f4bb08716e49906122102244f70912ec4991e0b98ca1633d4f71ac2e6328489ea5d8fa1293ac3ac25242c83176b89022a207a27ee49b55c49104fd712444bcac976909129280bc8f09108d5bd7303388f1969ea1606720c9308f0189069e9760bb2bc0bb2dd450d497f2ec8e8429084dcbb15106f15e8f88e28240c5d55101ba06485253dc9122485
private lemma k_c_16 : ClosedState 0 238 (0x142000c000401000000004000000000000, 0xd21b1499012100000000000000000000) := k 8 14 0x4a49288d81cadad4949544628378634ad17649826e4297631446c61529704a49d60468975ac27d47704695045ec11627c49af62d85387d3ac08524c5d9061763e81ea8fa8e2529194ea283b9250ad14707748ca7545374c41d64281746915d2ea42b8207b0a39711a42a93e5383c8a524c4a4479769886211d48436827c8ea421b56f044ceb2249e875aa217f3dc28223e0faea5d91d48498a6e12107b0d6ba91208314e5d847d1d2bc29c692141264788f91d29c995141bc15e2952f28e498a8a468d8a21d63d41b420c5da6226e1b456856a6217690af20bb3ac7aaa21c81b47594e2ec14f485452cabc83945694e2ed314a40523e8474cb01f44f574bb4948920414e17c2a813c2252f20c474792bc1a6a39ea11d1dca524c2242641faa6146a3862825c89106928ad4bc2bc51844a4a181094ad48c6f00eb17c57a52538830eb3149909490619d251ec61
private lemma k_c_17 : ClosedState 0 238 (0x142000c000401000000000000000000000, 0xd21b1499012100000004000000000000) := k 9 16 0xeb05b1d628e07d2244ca5e24d5302540c6107296e0872dc21c578b629e226b29290694dd450a718a758820892dc498a2a0828aa0b222a228a5741a4ae94509412625826b89762825451d4842bc48c1123143d1064389188e5d92219f4a42465389351429d5710b01144b27c8e9120858969194e0292218969190e27cbb0841ee9189302288d17c2a9ea1411741bc06e3390a2649329407428a98a7a348a204c4595454515104faa2b79ee06f0870e49eaa25d8378339270928f634cf708e8a634cbb27c23e3d95e25c892448f0871b13420929450f421c852b47ab8207a215491042885511d0a9a8615d565374945b40d21e52324e568a4a4a9887b8bb4842140faae97932a9281324385d9222095aa88362a99454c4352aeae2b28721514944bcb880d4ad5b49286982b51f216538bb54c0a4568995153100e93200d4a70f5534954918414e2ec8705045d9d6c28ee3d404196e28c871d64987281b411d3f1ca4395a538286dd90e5da6210a1ea1a82ec8f0168854842864ed21302ac8538e54c4872b5794a40a2a160a90e3ac0961e82dc6d0bb3acabae207a90a4a0670bb14e2086d21cad22481
private lemma k_c_18 : ClosedState 0 238 (0x100042000c000401001000000000000000000, 0x10d21b1491010100000000000000000000) := k 8 14 0x5503d5a4204ad01e8e223a3dc0543184b2ec7d15ad081691f03887a698209561ac0ee20976155175474f70525553dc610c71971dc27cf52ec7d03b10210b2ecc72b4156b983d49286a2b4f70312248fa1c97647aa20578bb7252f02e90e0c4aa29795e34c3b08380f47b1a67b8bb27c1ecaf12e47822c06e428f55440dd332ec10a578f524a1552928e8b89eabd84990362426e31a4e7b853caf1ea2a6aa8bb47c0462e8a50999ee8ea1655824c2b29b8c68de1f4bb1743dc3783d89327c474759760de1745d45d8fa5790a025214a54348904b8f60714743b08e8fa1a95547591d1545298e13e2b23ac5051d0f452a1a204c5
private lemma k_c_19 : ClosedState 0 238 (0x100042000c000405000000000000000000000, 0x10d21b1491010101000000000000000000) := k 8 13 0x2463d5510931769982ec8b0bb1242ec1292ec492244ba5e08950410611d4a4492244b8de0378c208e209760de21449234b7083aa60896f52f0851790440de468c204a1c403b1c56d105291942248f24c22c0458e2949263293e5782084087bab262411030ebc90203b20c4129c0478921e579084076e08825d820c6d0af1c4409269481242aaa281e421102a18860978414a44906f204632ec0e22081e90223c930368794a40821c43d05a409064490e0538bb3d429c1025388f2ec874a469
private lemma k_c_20 : ClosedState 0 238 (0x140042000c000401000000000000000000000, 0x10d21b1491014101000000000000000000) := k 9 17 0x49c979761ea29e28aa48a2aa2448c54a424e868a3044a9e819ee09396e3e8a542c3144c43d0f502f6a79515e5410c5564988aa097a1a4386d4f73d43d63429e94ada14f42d451590af1ea49822817c4b10e1e8564f514b15515552d974bc34c5545510e0f257a9e4985041ea9e62a5229e26618aa0894aaa2a8a093b0b4a52564f50f4f714f01e92603d2244196e146b590e85b3a02a8fa2aa7b8d626602aa9e5ba520aa04cc4b53cf73d47599606d0aa85a0745507a9491e4980934342d21c53c5e453d512b2a18418814cc204555d550455315b10890870a09125e423d594cc9309313701506d0a55509f0652bc52a8207aa891216955410e44a82309eeba8e226603a524ac9ee16955423d590278510bb8e20ca2889604a084bb2bc266208fa7b80960e575084514ba94a8591208329c63c1691f441674891431490870fa20b3a6c5070478e220c07b12c3895e19d5a47d2254f4a40f64483dc998ca288418891c41dc44829c9f00ed0d5d489104388fa0a30a60e87d03b29c8754485
private lemma k_c_21 : ClosedState 0 238 (0x100042000c000401000000000000000000000, 0x4010d21b1491014101000000000000000000) := k 9 17 0x1745591252422559034c051241547d024e0c8112bc7591229c854a41ee3148908688f2254102f0490eb71c32d4f2247a8248ab4bc07aab2a19936c5074a47108904786c48921543049da948c57d415d5a103588910a38a521080f722ca54341548f14429c1ac7a805d50c636252909394a858a7224224c50a70a70940fa358a74a40238f632d291242769490b2ac8902253b29413b14c7b1a65798a2082523dc528aa252658c524c41c6b09304902dab25145308e5782e92321c2aa1681242d1041094a448e210a11e29c11023c93196528af224628a2bf81ee448a28c50fa3295e0aa23c07ad891213f06506514a9b843a7e3891212323ca73dcf51d6b880a505b8f2578ca498891c4315250eb08f24c14e2089184cc2f41c448e29482948742c49cc55fc0f529c7d03b1b40af1849304387a1563691218e6280f441c28a57ace9486124c02a0825285a03382a4387a44848ceb15e62b62044a4e3ac8708715e2283b816ea795e3ac930d62a87d6747108da521561569489794f2620764c475a66082949261265395e12941c00a8e21443b1048929485031487089295271d692aaa4181bc8903e87722406f1f43b912c48ba27e46c85041af213e20c890208ee28a0de55912b985150b0a32ac2249f41d270774c409f41c0766245d22441a8a09faea9192f03e88f43463ae61a612f24686b2e0a29a6ceae64482180be1122941f59c929a628d0b13e48d0749c87034dbd4bc2255304dd4915312f55d9722410a9191f5cd512520a8a1a2bebc8422a23dda915911f5142f24490d4bd8d086820c892ac410a2aa85cc4a48fa8a449075fd2701847d11eb9a62578838195751e452431c32aea21a2acaf4cc0c75d58f05154931ed491205f49c49d235cd5113f13e949d60d322404b4a4212ac11aa88198c21a8234bb96e0212ac1049354d253d4bb
private lemma k_c_22 : ClosedState 0 238 (0x4000000000042000c000401000000000000000000000, 0x10010d21b1491010100000000000000000000) := k 7 12 0xce52819ca52ec89046d5514a448a48758418a770444b3a8389385db129e90a10e32c538614065604a8a8e4bc833ac30a41a26929020a658c06527c459062042f0a515e1132941045c54f226578eb20c13e32881314067504a532c9316b2da1261813122088a2aa01ac48aab88578eb41c6b11f06251b2bc83aaa0825289994b28a05a52ae234a5955122471
private lemma k_c_23 : ClosedState 0 238 (0x42000c000401000000000000000000000, 0x400000010010d21b1491010100000000000000000000) := k 9 16 0x11b056a668e851dc10a3a4e52d7960424c6284748588a04d5bd46cf5057a668e87a23623e02290e4988946cf523a36ae238886892a3627e9384348904cd5321a8e8358d2388568c50628e2b688257820841c1c5891056d13d474eb0869120340d40de184890959d08eb3a0830475854948910408eb0a9291230b7a1e814f6749e882448bb214a55040a708ab5897a4a43424d0b4fc1768f829c8742d27020d0d216bf81ac568ee27e3bc6d495334c42364389387d15b2925385688b24c08b59cada0e5db020871d649832c23a418cb6c4083194af2b4930f511f2caa98ef225711c446c4ccef27e18e1168d824caf4fc870710850e24188391e24e020d4f2aacea36a993f2245d94a20e75a822d64d4528578538bb3ac3bd2748c49c99a2647d31514051b024093151446c2e2389415151d123053a625054549c0811dc389960e247807471224a511f0224655c47104292629d312bc29c2262e9021c47d3941ec4582d2928c244844a9e1126141c444a9e8981e85694624a52463a363940792b5310890699237048105d8d629d311041ac434891c414e1f4771452246149c176bf824a5e0ad5fc4356523e9389a8c746d1321c24c5d8e083bd1323ea298150423444820c93112998495330dc0948681e4930f63282d16c1f40868e852589514891246102482485b594c791209214124c628b60394b720c9309f9555148903d315b1132a7827c27c8b1240b71046524c24cf72b47108e9120aaa8a6148905949309f12c24c448f617471132a7b621895e14303d4951d0ef20c2aa5b51d0ef25e4f8ee28e0ca4c8bb13ec281c4890930931c48353ceb07906f0f2112248448614125a52243d49461025ede90e929021351ac24a4f856aa623e9f92611f0f464413e595250f553224713d551
private lemma k_c_24 : ClosedState 0 238 (0x42000d000410000000000000000000000, 0xd20b0490001100000000000000000000) := k 9 14 0x8f0fa5182221d84702a84d4d4a8a7649c710ab2544ec458388e63e95e08757ca783c81e4458ae3e82394e94825c3d92a559d61d62220de409461152341d95e10e08593e1794149c01aa6a2aa765791e13e15108d9156a43b155112540c663424623abaa885846301ed5128231a260470aaa8a4e9a9664884981249511e4380fa3b88d91e4988723427e4cc7742c2544783c847a861463e90e03b90e5188f44c304282ae9355449149c24c204a304089230495040a6a599d65d84b853d211cc11153c4111115e2ec652ac07153c410af06f05a468811953704695e8d81021bc5324457849c3c87327c0a6489562bc7b10b2ec0e21e5210a989f156908aa4991e10e2444783dd0b02451b4bcaf0478924f8f6016aa6b69131132ec4440f22aa9e4f9263b88883581f8228e2498f2048a5e4ec7b1110410a7a521cc5711e389265780ca1892612621c8f2ec7d0810fa24607d18d2503d95e11118c97182b0846c91a86b98ca0c12544442a91a2653d29cd7
private lemma k_c_25 : ClosedState 0 238 (0x42000c000410001000000000000000000, 0xd20b1490001100000000000000000000) := k 9 16 0x5711e016ac6a4a9e04f85f3bd230154398c624a6a6b8c287d054d4f1f446c9518c7788d3ac12613561040c9291f2acef07d34c07a2487d1253bc23e8d9a6c49121334ec1d14dc9da4624a9f84bc9bada53d1b35c4cc1548d3d41f49788da6a75a9211e08d9ae082b0aea3e84d025d1b35c1f4eb52407a06b324caa204f497b12448993bc4680f44b06b86b8764080c61e91e2cd475b407a2a6ba8b211d0f4491111131ea8f847cd346c07a37a4ec49120772cc0f48f265413040b32b4051150ad0156100e463216a98e602542c7791e06a0771b4ba98223a728d208f9250d459088a9e8a8e552427607d27d531cc27c5791e22a44c26e3e8e60f60af1448b23d5102b9661163bc1658d07a479824ca620de5741d61da6a08a8c642d5306308f42cab4c406a09f42c4d23c3dc8a95a16f0ec775845540f5350b30d723a9790b2060770146290224a2a297a3604d0fa8591eb082cc0503b80ab081f5531cc00a8591e988f21255d41ae3ad9d1eaae818cf55442ba1e87d026926445d10391272ba1e84d6556104fcd725c2864388b2ec151266a18c642cab034d5324c55a3614318c8591eb491207b4ec9b8318629d15d52301e98a8887aa4a27609335caab1e0811a500a5b96a40a26bb5aba88e829605235842115115e0f51f48d444790bb01dc29154468de0892764fc6f097976b592310b08f166148ae98a2a8ae8811341663b91ab0835cc511a88826a4a24824848cd723a8582059b34c6952521
private lemma k_c_26 : ClosedState 0 238 (0x42004c000410000000000000000000000, 0xd20b1490001101000000000000000000) := k 8 12 0x11d04b8da1354548d8ad11ec0826e8aad68ea52093a5256823827ca31c48f4c41e44480dc771031cc930a4a2a44c1322965684c88a95ab48da9480f6329020f256835484970ab126234bb09903991e2249f0a711e4b83983992e036a863194e498234932ecc135c0f65381ec6523c02f9563d87723c2423d94e4680294a40291545754c9323c71115036a52485a90a8969584655490430f60975ac6f06511a1ee389269489e9d28e9125783c8448920ee2249908f15ac08690a59154a410b5ad1523615e90847c89a2a485311033a59b0ec0b22ce099524a0b362824f429d3b0a74bd8f08f51d1d4a422a948390f2988e924c87
private lemma k_c_27 : ClosedState 0 238 (0x42000c001410000000000000000000000, 0xd20f1490001101000000000000000000) := k 9 15 0x2da2a15a6048aa7e13e8181c44a93eae84a420e8d93354c81a3a0a986922459a521cc9f0999290570f64841c53354d1d17c48c2524fa4e539d612324a778a99a606f2f212e22438ad234854c348924ca8212e13d40c9384988105b23d691e45440f6398da4ca620972040143281964f8ad23c06354409f23d4f42c5524c4baf23c853d2f282179312b09411a489484604494474f72360838d2b68094f747449053932204448dab4854ccb02249f49ca73ac12eae81e88107104524c4b91e0f21c4ad0bc8b083a0a47902a2658d31e4931c45504f8ad23c4b8d2b6831823c9f1bc20412f15479112c79268ea42949ae2060498ab2355320613b4a450c0494a42523553206448a712c12911123d3b2463d844801d4fd3b12154c8f12a389266b83c86d0de090a3a449565d81c448c692244a93e5784c41e4204ab26e9088e2620a29088e85d5032baa081cc25912093176449ee4cd2150c630ce9ee1372bad4aa215e22d4105780f4931cc8901e4933dc08f27c5792622c1342a62682a05a3c83d2255109d95693a4204f8af23c794c5691c4f5
private lemma k_c_28 : ClosedState 0 238 (0x4042000c000410000000000000000000000, 0xd20f1491001101000000000000000000) := k 9 15 0x1a48711209294827c568920af28c15a318ef3ad31028c4b89923c494743d08f0a2176165110310964c8fa2ca4743441cc0b2858ef23d310d21e86b811e1097635c390d23e80a390eb0a528e91a1280571c53b24c4b8d311107311e388888b20931163984591e3e80e8d24f8688146c0a521ae888fa5d88a23a0590990f446a3a9498a09301e83954c734c48884d561034ac223a204730532ad310d744421cd15a44d45a59500f2498a735c7d23a908a981ca9e9882cab0a3a68a9210e3ac908057484af1464f8299763e825c4689208b27c14cbb1f414e035265a9584568d2c085a54134a2923442b8109561281503883886a0158f292aa84dc1c58f5858d0b589624c15a248690d4694055951d03c859aa63bc710b086a2c2daa6a98a5236829c498952bc12a9892e1335a4133102398ab5a4a4a6208b12638814e1e94625c3504a9480d4b0a5268a3a00da12a524b9ae3acad18426e4f51d09d92335c14318ccaa6e8ea420478926b846cd71d63c86b847810b2a3c8fa8882ea624794453100318fa518f210851892b0875a2208712430a554450740871cc57b020cb115311c428c1162b88f1e47d27c13f6047709300e23ca9e4995e25d210498972bc24cbb3acd715500a57150408b0a5715559d007450c711e427c51892c798109314f28e52468ade28690b3a1211215bd9d5542163c83c881125855851d4a455
private lemma k_c_29 : ClosedState 0 238 (0x42000c000410000000000000000000000, 0x400d20f1491001101000000000000000000) := k 9 16 0x2541282044aad234828c8b03d2044681c44092607a15a3887d22c22c5d8ad2342907d1a52901ac81012eb0ada1682b56b4752912429c1eeb094906a3e843843ad2568d209f14c2bc3f0af03dc2d2bd410f70c7b1a94ac22b51d0af15a349123680de4687a83d48f5848728c2463ad1124c03eac291a5220e48c1cc2b6a8abe4bca312e06f08757c1c52328d7f0632ecf507100ae38876498871f44a4892bc1f417907a399ea24eb6857c91aaa5c5354a4eb27c2242520b0a52b684484787d0b426e39832ba82a85703916d5d5447124c2224992e0650764b88883f00b56d19410b20600aa6398e2499a60770fc479766b850ca48de12e28d6b05182a93ec694948c10b25c21c16611e5185194ec6ad640829c10e23c3d28d7948d6108415e498518939ea4791b0870af24c2bc0965788b1548f0314af2aa7ba6ebc811ec78de0d72bc3780aab8aaa2864ed611432d225eaab3ac782bc4b5ac934a47147425c1dc28c50c49d7948c6f13e3984b9ae1ea35c07348c8f09f14e4589709aaf202987a2be249ea4756128d4321c0519024bc2052321c4faa24cceb2b479
private lemma k_c_30 : ClosedState 0 238 (0x42000c001480000000000000000000000, 0xd20b0490011100000000000000000000) := k 9 18 0x106085a869090d22c3ca5221604843d22c3c89208b124254a4410830f22143722442c4bc8a92915c930791de19427a2b865214022d210f4931062b810c0ca4246c652240670c21b9124094e09214e2585f2640ec0491dd1b03b8ae0d64f8f23a49504291655805b4dc8d8ae0d61d92a08490a1d906498484bb04927c0821d84bac6091913123226028ca15d2922a4f820c5d0919165584a4490242028d6118ca4f846cab0ce499760934a44851535d45025d292ac07a1e44587b15c0e2498972ad7111505d8c6a52b0853cab6454301258f4a55509da524cd374842ec03d10ab4a66485294351d10909748448447c27c930f69b8ae16b07a68824c468da1acbb04588d094832ad592240a087a868bb07b10d24c9f22412143493254f72bc09f15452c9d8965984f84748d13209f484868aa17cb34cc132258af05706d025104266445770c624c4b09784624caf27c0c6779322ad2922407a8e81dc3d24c4ec266a38ce21a8e90a03593323642a1a4c88e88e9261292149f15457449c86a3a2f84c889045aba3bd4715d4f4d729c26644c8901e46b086aa24f4772544995e02b8ce1dc9504b27ca7037912559767581ae4988b42400be2082d20c20c555753d0c28492a02fa4e8f8a2812a16a8a495a50979262543942427a8da22055865092a895b2ec8fa420458939375449e9763dcaf34489111264f5
private lemma k_c_31 : ClosedState 0 238 (0x42000c001400800000000000000000000, 0xd20b0490091100000000000000000000) := k 9 15 0x458bb896112558042bba4600c9f0ab08b48c224408af89b95f5dc8b09359db30ad1154753b1cc1e41510847322423c8319626e26e12515c8ea5e08a918e61064788124c24c24d2f2065dc0b63687348c9f35c15c1c8559020f209e174364153ac3650927c0a20362429d92f2047b2540831aeae86ba1a918a3839810d47246758f52241a48f2ac21419c5d06b1660d6a3821ac1abe4bc5d20c03290a1b4eb12c20c3d9ae1a52327c47091afe18e8e80948913f2646912515d27ea093101cc2ab6233a427a82862e93e07a88ed283083a08215426e3d8e619c30aa24ed2335c6349c09916c3693e1ec0ad176448972ac1474ec4b11524e2e93e34819b51c6748c4941948683a03c22410a225291942250d12c20c2144a49912a0e80f29493220c2b1cc0440f29490a2a93e07b01d1cc85048c6920c15a1085688239912559d6125022472aa6418a98e69782244ca5211e11e9ea62918f602500e9e83c86d2244c836844a8a3d886839a7a0ca225293ac9f35c1b557cd7276579de1021432055314720c22411224a318555dc4b24e918b8824c810591b40ce0e8ad9536cc11240aeeb88a1afe5688f82246308e9085b2ec04953b23ec792624a91aa64851d1cc24e4489906d0398da1e4ad06d26412f4f41ca2da86a291294891850ca2a525055b08e95d24ca3a7a10a097194814950907309624c5dc0669193b0aeaa6a0abe1024a452d714bc2464ec4b55d4321a49521057d534242048683c90957d2110d49d3135d0b
private lemma k_c_32 : ClosedState 0 238 (0x42000c001420000000000000000000000, 0xd20b0490091900000000000000000000) := k 8 15 0x690aca465795a468de0a3a4e328848d21290762395e2221131cc75abe48c2f0a3a4e0d80d41089a2a60d82883989a0694a42512424220818c3784a948ca1091cc8f051d094dc532341e43b8109164299ee02e1e47713412c978363990d2444a93e18f2bc14c2b2478f224e3b81cd3704887357c4452f1dc3288f2341e49527c0be4a840932067127206ac8960712443b8ba4f81ec91014d594248d2acf715c244204eb22603d81a483344ab2440ee4893e1060669f90d2541bc0ee5d85727c1a24895623821a204399a24886890d2641dc4c85045911e4893e0912ba9e92a3182eeac92211524aac85449115c9f1c5273642b40ae4f81d90a1065695e14524a6c8792440de1dc5512917c26e0711e44bce954c9d80da298f22a64dc715b41b4082378714dd5f15c3dc8f2bc1b40714dc571e49123493
private lemma k_c_33 : ClosedState 0 238 (0x42080c001408000000000000000000000, 0xd20b04900b1900000000000000000000) := k 6 13 0x15c1dc478f60a98ca4548304789148c12314c6505311105b0ce0787119486a524549f1ec24aa09150a29153952903d2c620d1f2ac890851332263b82222ea6e44d5f04690627a4dd532acbb
private lemma k_c_34 : ClosedState 0 238 (0x42000c001408000400000000000000000, 0xd28b04900b1900000000000000000000) := k 8 16 0x23c7b049c69094ab03293e1cc1c44b88389750c0965644104a9395616715154c869322ac7b4a41ec1291ca4c8f62ad5147c122918978f61065584cc4d07715c9f36413d286c78ac86ba5209284a465680a63681990a47849c83b4a4195609b8ee2b812c771371bc8927cbb0252485232b44f8de09a0be4481ae25a76478f615914c0714744b0532ec8f2acf7015c530be4a85590605217616c4ed1d14c0b47123c2764bd6f047cf714c41aa659c0474891068685a23d5305f4bc63cab6cc14c35c17c71079246299122b441af60790c203a06415c4785a0ae0570748f0dc1a8e20ae37aa64bd9754420ec78839374848d83652109091223d294ec0891b58f0de0de0ad1122b88f56429e3986d63d5300c16c6fc570deb5844815adb8e66b8834bd4303787113b13e448544710de4a8ae12915c25248c2f2241449535c35c2b53b02b84485114c6d0e6a991e25223c8357c93
private lemma k_c_35 : ClosedState 0 238 (0x42000c001408000000000000000000000, 0xd28b04900b1900400000000000000000) := k 9 17 0x27c2ec23cd924413e378bb25413291804b50c11235a6e9197620c9f02ec8324427e23d6b08e89f2ec4755948c892ac4709f0ab48428a5649f11e948565210a29791555652122411b1b41742082a3948901bc6b0f29090a94897a664980f24f9261d202d8ae23c93156ac912246489b224610a05713e2d80c8f2448449b29080048513b2252901483108608a1e87a8d71bc89504f707b00990a08f1a21b88a86b8674840ae4f9a24a8911e40830dc853a4930570ce11e05d16c07427d5d1e49302492227cab3dc24caca3e276584bc95945415648815c33a66498488489267b84849123a5e51534405a9091b03d49111e559ee05592223d6b47c0f41bc0dc6b87a2284282d03b07e05f0dc450f49505705c43b244f7174935040570a62283dc451ca3584f4741d6a9ab294812620a8a7491204f41e8820aab212651417124d2127c950aa89a2e22a89e88d91f4fc2e22a8953454503d494913655109e83dab24883784f9061291b2a1810694a464ed592ac2d62e82282684f88a90ab23d912047a420ec89008f11521564891ecf749c71
private lemma k_c_36 : ClosedState 0 238 (0x42000c001402000000000000000000000, 0xd20b04900b9900000000000000000000) := k 9 17 0x20420b864689f20c1231944091a09f0dc850da568458498be15a0612b44125c890830128c61b20e86d2242240574744f0ef0dc3bcbb2140722ec850392046723c2b42862b885882174891024b82f83693e05da3a428890da47819844a762429295a06d0ce2f8938c7694832340ce10204a03ad291a6c9060c64491634899889019c7124c3481c43d0a18c612912a0810aa882a28a8269415654318c8591290806311c2522409a5d8358bb5a42ecac8b204717411c6f01342d06f1758918c0ec3781291e4281580a44a82023a4ed1550d9d031876b488f8ce9611bc4783782ed9d27d23276ac9129084955d08f9069f84485553f0388aa234d15149eaa22ba10b20c4fc0291268a826ca4e0811541ac6d040a1624a778a608542c2f11f02f0c69e89292736483049c8eb12a089191f1616cd450590d206f2ec130164151b4164496641ac5d88e9e95a14523a9d81e829e31a4e05f1642e88e3dc25005a9e9453bc2b015a511b13b644236bbb3a05f276a39634f42ed2103bd1f1ee9ba4a1c91284884813d0d40aad22f83583323c08e3795a5d842c8306315a0c6ac8b249a62488b0841ca392f17c91040812313d5519c2f9221c319c8d09290a4fa8e0128ce46ad66c8048b4ab68ce4692604b246418d91271764889300f5534746c851c4701288e5d92201b42506d0e6e19069491a0e2498be08e0374a45d90a22c3640908c60ac2549447006d11c1784a5d8d918c4190a24607611d2922c4b0238c60918a18c649d4711cd92449f2242ecad3ac07b83dc3d5a4910e644aa21213dc017c910839d64f88e44976a18c611e1ac0d24897624205f2440ec9f020aba08f5ad2111cbb04747c8949cf5
private lemma k_c_37 : ClosedState 0 238 (0x42000c001400080100000000000000000, 0xd20b04900bb900000000000000000000) := k 9 15 0x4bd214740f622c368698379161e42508b0f202a522483786581c5594a4868f200546c92638a6e428ae1ee0208e2498ae23c08a9483184452915c47ab23d47901745711134c65a761246d08685a194970dc2ca1082d88d07a0ee2280507108a0792340515c14f286ce965514654a402db72919b248424ca08af8a8a8e94a3a868908f701c53b56434c6d0790de4580f43791606f0d61292e0458c634d591e44902e92350c22c4ba1232a521260c606f18c2522c05b4ec710063c91e1294750d35c4b02da8248408f57c5f48ea5242d211b2458364251211949709b8ba06f0948f1b422c22c3680f45b02087a175a52152904703a0bb2341e80a05b03aa188a02c88a2586987a1bc4684a1ac8f02ed295ec44d4524232a120908c62d80c6a390a04b0ba13c8506322c65121435291b27583287b01bc2508e479767a8d209a026b06a88e222c07b094470f20130a63d812c532ec094d30f43dc458379763686990a4780f423a28e93aa21284445d2556943491
private lemma k_c_38 : ClosedState 0 238 (0x42000c001400080000000000000000000, 0xd20b04900bb900100000000000000000) := k 9 15 0x9397512924e6b8ee1ae0654248d12e56848804a348469cd0b53b16c8f03b92a02583a348938950a1a4e494850e66b842841d2924eaf9d64184fc9492520c8b36409963c6f08f51c0ba0560f46920c1a48f0730909064591a0ee04b1ec8f244d913422c4889509120e0a26ba4613135c0ce3d922a380563482d8ba4188f0830833ac8d04f4d71e43992a24607712a9392f1ec759226c800607c8f244244953dc6b00d91e495122909ae0ce0961166b91a2442d0889ae06ca7e4c4d71223c81040e23c92a32cd703b8e248a6e0259964681b48d35d2915c12548c898350793448d00b21a922214d11c4364364710209ae3d407a154229ae1dd5321a3c80dc364199ae208b24a80714cc8aab22c8e92b47301448d0368a21c48505512a2347935c0594256f12109516440cd935c15125471079235371cc8f24c32c09405c06d131cc8f0a18554343786d09790732c770bf81255f4247323c8d06f1611cc8689982a81984748ca3a4e0de6990b23c9103650d3ac1e491046aa6025e2a91a888ee2b81dc790b2498155231ac73254bb
private lemma k_c_39 : ClosedState 0 238 (0x42000c001400000000000000000000000, 0xd20b04900bb980000000000000000000) := k 8 15 0xce419760731024882120ae2486b3dcd325c2440a2a12469764785d823cbb1cc8b48c6f023aa392e35846976048c7306720435c848d25d91e033a12348234cb1166b92e12e18e8492225809112a6b976458398489a631c970244810d712234976478ae8581348d0484670370962b9ae0c608a4a49091a399961ca24412335c6700821e85115c379aea18c609a0c2a08448450258d119c378c2105090309ae9491a5d811e909120612542680da1b85b54c4f50316419c4291284833890848492aa60309eeaf9474ec52d0b4a45702e91225e15c3b9020818f71b53b27e4786e1090894844853f4bc818e60de1c42121129093f4bc818e6209ae11d0971ae23e3baa646c731092049134c93
private lemma k_c_40 : ClosedState 0 238 (0x42010d000400000000000000000000000, 0xd20b0491011100000000000000000000) := k 8 13 0x1d607d14a848eb1eca709511e11e29c8509531cab10927e1c4102528eb1e44b96606b21ca984d42128f90e518a895607b1dcb348c07721c559468582468594a2ae8982ad233ac93aaa10b24e5282048712529c5985195675847d4102fa46b08494a72250951c83047d0b1411234fc18d1b204a5051a160a348c438b082b94685a7e14a26a49a3689827e54d4548c92824c511111f4184950931112948931404921c4590212324a43956032a8a9f91f24a51a16848438a312a2464453508982c2a290291a6a2a89790909344c28d23314eb0b090210e2049506f12321c1232048308728d0b4fc0632043152f21c058c6710a438a3204a542d5d18e939761d613d4dc63a4e1123ac2bc8490b49c1490a639a1291aa21092169385285591292842d270eb10949c91aa2288820792940fa979292340e648c92a1262a2226a42c92804d11d4f1062cd29012d3f444919567584fd2924a41caf1c49f
private lemma k_c_41 : ClosedState 0 238 (0x42014c000400000000000000000000000, 0xd20b1491011100000000000000000000) := k 8 14 0x7d51447a4e4f91611f23a44c7d28c1563092e0a50c430844d510af184990a513e0fa01894aa290323ca3019c171469983e88f47c8995e166458e208492e5b84744d1454a4a30ab14646c1468fa1213b28d1321c156c38e6409260e62940fa398a51440848fa4588727c410c208f214104a505b4ac90a2b53d2ca988d208b11e8e84984391e56803159437474246a293f21c0cc7328c20cb082a84388b5e44d02dac2041af60d8732b529294812ec21c4f42951f23a9889e884857a4ea8810a31c5905b17428a82208398871849908e92742c0c28e8fa11b4249390e10a10a25c372948129c2bc1b412e188be4080e54505b4a446c132938538ab4f51d09394e11d29c56a16a28c2b0847d0907d0af2642ec23e7795e288715141852954489
private lemma k_c_42 : ClosedState 0 238 (0x42010c000400000000000000000000000, 0xd20f1491011100000000000000000000) := k 9 17 0x2380ea621443097627e27e5752711f28e474ef29c3ac58c03a24acab0815a5d8924c421c538474672d677814e52a0e85b02948518ab09892a29c499d6309020eb0e6d489f889889b527790b11c15ea88a21613ac5442395e309120aea663ac819261061cc27c2664991f2bc52a82448e213324e538a30a704fa7e8588e0d63193213f29c18c930a314e08328c568e60a7146629d62bc611450a316e146859260a227a1784995a538da0850e4474990216c384e4bd1d24e9e815a2351f236c6846da152414e10a4aa8848d7518d4f41dc4bc276baa4647c92a924f55114404119c49c9293e24e5694e2f65c431c9ba7e1de42d532925d8544aba6e1de4792698805e0855844151ca709291f25e77976888f201163794a0e89208b4941cc4f8af2140fa1765793e24aa211b24a3c829c7300ef1cc0525c46a3e2ec49011c730748550441099077a3a49d3d16302ed615954524aa882a68e89608f9de54cbb08f9de8e95e0ab25c5d90e156156b5825d6b12c18c474ef206498e6a08c227e56447d4104bcef2ec124c502acbb1251f544314215471769ea224484f85759505a9e823a575614f48509211a21429c628aa1245108723a156b59470859562922ce24e2f815c854ed4729c57ac23088f851ca707d12a5daca988d20b722c21c399261575040011b442a8216e9895a0971341a41848514528cad112a394e2920e6474a7156125156448a725c0ad164930d6518474bcac20d621c612150b0418a72ac498524a510e5b92713f1532baa184bcab1267784482f8c20be3c96e0ca31ab98aaa3823a55ad2131514370b9a8a16128a438832945b093ac22aca342c15624cef56cbb20509
private lemma k_c_43 : ClosedState 0 238 (0x42000c100480000000020000000000000, 0xd21b0491011100000000000000000000) := k 7 14 0x3bd290851504b8c21e41461e50b08b22413b25c45a2649a2a8e84683dc610f24b8124106234612acbb28c4fa1211a0448923092e0952ecab0428da4c90e12a46c1168e89f4a48f82423688501f5211b442abe3bd2902babe55d1523e49846c5592a013da50f2249122549f2ec0f24f81248912a5d9ee5783e84b91203e926254af14630825c579120c25d893424f5
private lemma k_c_44 : ClosedState 0 238 (0x42000c100400000000020000000000000, 0xd21b0491091100000000000000000000) := k 9 19 0x10c4184246104f20c670490be14521c610154870fa308ce4a88f07d03d03e2128a8bb2246c82b926084a2a06307d0b176b181c424ac251527058d0918c27a2485d49c3711506e0bb4548faee24205d20c39aeeab8b081cd734352715c838be08910b0dc23651c832ec5720e4781984186e01b56121a93a7e0f82256128a8490e1230a88e2aaa4e0a3a7e848d942c1ea38926339220f50778928e91236497023c46a422f824d091ea39817c2146f2ec7d02e82c22ec474247d0b78ba4a86c8e25581e47d0b6955174834340bb1f5610bb126558388834346f00921d90a1761f4076268268611f551276b09020d942c97a1a3b809a14c7d24c7b92e01bc552ecab11d11d0e6a1a16479225180aa5d820cbb126308712541a408349c55364499220a09224747114323e40cef2242ec1769f95d5941a423a34a4e2a8ac8499062a28e8e20478ab454429123dcef48c1b25188323a1221b21f42ec1dcd92453515411d4cc949262ecd30a881ea8daa24855524412249a3a38a5e11506d0ab126d489644825c7b048d553641c4932ac914ecaf00848d0fa8482bc176a1821011c25156d29121447d12a848921ee24c02a2a85d07104b02ab0891ade1e8246198a30f67b8bb1bc8f14714348c031ac293a8e1491242ea465d81550909182ab0833ade8595601ea4e4c40d42aae66055143491073042d512825582e9764882a88d123126a182ad2313f455491634f50904aa4e090a1a4a52711c2ac4180fa2a248ac22652325ea28a8a763895e6c8488930e60552447aac20fa2446ca1a3c93e08495634c910949061323895e0af1563890e057a463788383188d48c21231a5e438122b881848d4fd092acbb05d89f21c0438de5d89f23469a120de1163895e7b809d8929482ad3f276a893127a848e621c28c19c439562649142cad
private lemma k_c_45 : ClosedState 0 238 (0x42000c100400000100000000000000000, 0xd21b0491011100000020000000000000) := k 9 18 0x10b4247a8be23d1d017c7d1240fc2223645f12a248e60458934245f08d21c610871273d46d2ec08e1de2787a0c63d4938ba02382a4a81d8151ea2e8e210b22c1cc20c20d510c442c11d5110b5048b49c08b106a388e04747cef03f0ba93a1206323e939ea2f81e83780f4690fa1242109449c5d23c05405a4a81511c8585f45d12a8490e48804a8a8204ef1251d25c08415c0c6478252cfa8a3283a428f50790175a51241290841288e1bc28e0542532252551214242699371e50923a2127a8fa0364671245b12e11d1b2868f24380f74250b08b18c3d4939a64781c447077a123d45301086e12413c8b01289a188c65589091314523a44c254349127c2424a51512136411d4ec3b11e498038f722c1231568380e19c8306711613d2426c88527c26690847d892d2aa803b174151ec4fac604543d0545d12ab892208b484454791228eaa203b2ac10c8349c1214549495605e41805347c6c922558835441225584f82860ceb08464f91d48cbb0bb20d2711c47417c6d0f212624e4f810a3a8484989188e96347c5d95615614c8f2441ec853bc26610693abe090a6620e9491f54c9309f07910a21a48aaa129425714bc155215291229d9a65784b88e8790338054a4514046238574248505721a3c93e04588d2ec252ac4c8fa25213c12e1288fa6e46c2ec4a449a3a30820c9312e36827c7d21521013c3380f46f6344a8922acbb23a8481e41ed1d15c47425c6d2ad152bc25c2ac474971323687904a95e15e1b4ab48412e55a124396e03d92f1568f8935040924f84fa825248510b15e07a5840f734c49afe4f849a3a4880a65549f1748548400f9de558af2448e847d630e4a46a492108b4750b00de129161cc490a28092bc99d5749eb4a1290a94804a4293e13e2bc913dd0904848b0a093d174912ac23c9f364a5
private lemma k_c_46 : ClosedState 0 238 (0x42000c100400002000000000000000000, 0xd21b0491011100100020000000000000) := k 9 16 0x870e223a3ea5208e8fa234394840234390b23e89528c579760ee0cb0ee0c8e612a5795a07758413d064730952bcad4750902b9321452064c8408604192648709da525247d4744c4514614b293b4745da5289821c3e88d51c13400ca30e611d34c20c3995e3080ccd310e2c95a84810e2342901c8fa0e6568c294a423680e2a88fa0e64683e8a88a9a222624eca48fa03e87298951264af0992a289a2a0a31f424651d150a32425da22848f21022623987d0870faa281c44c85209f1763c899454052a18b7484af04f8c634c164ef24252847c1cc510c2128439460a29084b80c634d6d1647d14aa3a1242815a40d1d13f15a89aa202356b4f51f24615122a5688a8bab881dc4395a4082ac7d1660ef4541dc5989a1856107713715c1841648711a5583682b8590c23b867204ad0559061f42ac03b0d5751f456afa2e87202683084d584b6a8a07710e1ca7a484ad1661481a99b06988d216c695a07d5f4d082b46712e4095951c0942401689a9755447d16612822a3e8830b4051747913d044c7d0e25181c4572bc1c4b354444c3883e87128c15caf4549924408daa23e9221512441f44a93ea7815c9f4ec2ac08527c55a863184449f2350901c81dc5447128c076a895eb892289828c1cc9f039a7644d350ab42c63294d9
private lemma k_c_47 : ClosedState 0 238 (0x42000c100600004000000000000000000, 0xd21b0491011102100020000000000000) := k 7 15 0x2460a21131dc5710e5b849c8585f18c5b94607d0271cd351090848fa48849c84a2a3482bcd4a2a1490418d21cc570368a9222120670e68a836408848c2ce8ba109185112ac5a4092438124731841dc3992214521c21d931a5090338c62dc792b40b709c852220770c623c398f207d454511350491746915c9f
private lemma k_c_48 : ClosedState 0 238 (0x42000c100608000000000000000000000, 0xd21b0491011106100020000000000000) := k 6 9 0x16e1232dd211840920e63c8ee05d1443483490a21c7d27c00aa6e2b8ee09221a1552f0128a61dc9f1bc438524490778ba419564881063487d2441f41552321c8f
private lemma k_c_49 : ClosedState 0 238 (0x42000c100600000000000000000000000, 0xd21b0491019106100020000000000000) := k 9 17 0x1930cc088842848aa1e4771662a20b221614c6912324204e06663c2557c73424092398ee04122a2a6848e65990a21214c1eebf8570a63182486c87943409ab08e63b83487907906f0940229391515c5502eaa88223c86f0350940e6088378736ac2f1742428481cd5149c8523c910650c60f23984247aac20e619537031822868428694a5ab04289145412758d093647702155f2c254c8f26e1224240de848ac8f221a42459544110694a4286849b22b81a63290a08491e8a8d91e419c4a49890a094a122491e2c823c378794549109422c488468e61b28689a3e849c8a85fd7b4242123643b1dc11d10c2b8aa4790e09f1dc59857c9f2168482122c85549c5647721c8505f02906a1d84fab221236411c858ef04449c290939155d424e4fb122c91e10d17415c4382210e269060aa03ba4e4f8c6599220be24410b11c4906d0660b465042a5207719441a5e2c8109154430c22d81c8ca408868f2438918085664490ca938428c610677a5e37810a2c83b9021e487011d7b0ec832dc21414502a8490a21c5912201dc0a8b2145091224280baba8491dc8f0bc0ba4889a4f8fa01cc9f4dc43a1213e7a8409750488815842103988350c855441f4b7234a308e90e22c069102102e1ac21091a04d17c1235645f049c918222a90e2e92205521c053124550938ae2e8454470d28662a83d1a45d46d24419c06ac98664691e0490d201291624a3a3083481552721d1509084a010b369091610621ca308f0484a284a3091606a4089209208754444459102518aa84804a184470ae0550ba2f86f0e426e778475152429389284817509164911f4ab03dd9323c0a285e4686308f42c204ab42473084a1609a8c64087928c458057514591211e4852348703786949c0e6858164470614493bc319562a2978de026883584a2a86438106b78763ba1208d08d21c0ee398c69184240d5511bc11c8f2ad59244ad
private lemma k_c_50 : ClosedState 0 238 (0x42000c100400000000000000000000000, 0xd21b0491211102100020000000000000) := k 9 16 0x2dc97042a52045abe5286942422caf2b40a488aa8a40a12518af2441091f4b70852940af5451f2160a314a4392f216aa812a939462cd4724410a26e34a1210d544116435452140d294a1293810a84a522fe08723d4749d1503ca4e3d406514ca305ba4e4ccb35fd2127c2bc11b29457a8a42828c870389462ccaf09489252a4209f10b2424d4a321c1c4458b32bd5113f12727c5b821d1f079484087124814a58d063d2f26e9492751c23e11a30a52b8a12568ae1560ab21651828d272942acaf01ec4694612a5781dc4d2cd2309491308749ca342d63049c87127294a30690a528cab51c8313b11f2462aa1610e451c574d40e4a3a8aa894149c48c23ea3893872478954241c44d50b25e12f44c08f1562f93b49d470a895949d5515c0bea4647d4927a848c212720c38821c4b9061dc38ac62694612f55455415c3081c86158caaa6a2a8a284184d0ae9a82b84d01557115c26a8a17115c26a7aa88e257848c7b1272ac17c4ba8e25e24e424ab15c2645181a4a8a4e424ab0e4b32442bc02b124299463e84549112e5980747320c1511c4af2122120d252a5215e8a811a3984928c07a5982c9564887949d63021d5149c84a8e0631444453b0851151592a25188696648828d3b295270318694a44fd270858b22169089491549d7f1295c5090aa84aa6a2a89d84c9662ac712bc5727cd9
private lemma k_c_51 : ClosedState 0 238 (0x42000d000420000000008000000000000, 0xd21b0591011100000000000000000000) := k 7 13 0x4d12609f4fc1f5215149d89784893e7582423c8c605d244174555142d646c911760a60a51e441a7a1dc6309505584d12a88959244458e275808e0e4771064884a815c9f244712bd350544a081c86ab092206929c8509f2ec09a3d81284d27c08642956238488245611041229182682527c7718c12a4f827c793ac096269612a2488e2938102a3812a238792452f1ec0ae758484eb0574252f0408ae51d3b24c1f42443b8e61269490d27cc5
private lemma k_c_52 : ClosedState 0 238 (0x42000d000402000000008000000000000, 0xd21b0591031100000000000000000000) := k 8 14 0x1d86112604204321c4587617c710710862384b88510e0e210a238388be3084443b15c49a7a04587617c7108e1892223084f8e29e83a02b9222eceb08d42452842c46a1228e7584895eb9834857052b3aa389f53c5303088142425ceb14a222282444610e2204d706102eae6409763282ec14a2086550cc1a4e13f24eb1a3e23e8181940744cc911432151b20675846a1228221c356c0af693a8e27a49c15449c04ab08c61c4690a887246aee28649d6548c059174bb021d094fc0a0b564888293ac203b35c52813558527246208532440aa2b916a7a164182350924e10a22c6b818c4cd1523e179222124fa76145045902485091ae29821d3f1950b02148d4241c41221c53d0bc204388ca9fad6478214069234850746109510a0318d252849c5503911620c63205611040aa468410938aa08351c066b09ae468c20428bb15547049d61154239ae29481194a7
private lemma k_c_53 : ClosedState 0 238 (0x42000d000400000000008000000000000, 0xd21b0591033100000000000000000000) := k 9 15 0x3153b0a1a428582c69f8328514250b02545742c8307d03e8c6a184486508c2242128585720442c210ec0561552317c48c24a40a164190e01ea5e2f818a94a163284a842c5920c5724cbb04a8ca1f442c1295147d48c8b03e882242458f663808523c6308b1a5210378a6081a4a4848f0fa4580b23e8890ec7b4ec48c4a46b050c5349491a8e047a4244ae224a2164bd4307d11291976057294399260c70e6858f68481255450d2444281e521028aba4850901d8824397693849d2104b0250b41da4604940748c9388ea381d8198922fa0770b41da460c60269161ec0711d47434104731f407948422449a468692a7593e0eb59c9b92701d84394a0d21e49f2ec02a38835c2eb7a4448d92a10922427c7108891b15c913149306b89f314468f697827cbb0f623608d0252249f0bb2540e2449268685a041af6278771cc1261bcd70952ec6548c0a6092abe9f9ae2449303ea523da765783c812727e97a864486b91a5d81cc46a12458a381d6a391a49d231091ae978f6046a7e1ad2355f07584088922c31abe9d83c8424b68f22864b8854fd2f35c18a8494503c98a11622a2f82144f12c8d3ad4724c48422c314398f69d92700aa39a465d87b126848168348aa11ceb27ca7
private lemma k_c_54 : ClosedState 0 238 (0x242000d000400000020000000000000000, 0xd21b0591011100000008000000000000) := k 7 13 0x1430318be11328a2f8d715c28a3287317415c852ec44c84814c81017c5358c084bb1953f0ee1471943c82e83b902292869222864383b8e62b87b28c49c2541ae0c61f87b5844fd4f24415750cd70c2a862e82387e4582c9462f8455470428d21ed4f04854324e6b84594a3288485e47839817448d611044248924406109e848ca5190e5581c4791290e202e8aec1883a8648d2124e6b81cc510498f2069214894850905106b8d21e5212949f
private lemma k_c_55 : ClosedState 0 238 (0x200042000d000400000020000000000000000, 0x20d21b0591011100000008000000000000) := k 9 15 0x116214a716610e1ae5382144a8aa4f8b34341765383b88b0da5980423b8a71eca32041340a6cd8898fa01a8470bc6f1091ec9128c35ca731c15ea892502994629c52b3611f4f4448de0e20e24455f02f1331354f27c7308a91b18c0aa3986b0d71c420446c531332248f8c6a88a791f11f5dd350a888209118c8949cab0224d729c1a4a5029c57aa619807e1994e3490e11b29c4d4215290af46c6510231c7b10d05d95e2cc2ed292363288124c04d57ca78aa0a8a4e8687609a6393e3c82664881347327c43aee2a26b85f4650a713e63a7e09f23409f5dc632123acc511b50d4709f04f8911b91b9555452b6b0848b62a885187b17d2709092750d0716c35c11c31cd715e3881882520b2a78fa215511c493b5a14e28c166b18ca0aa18cab12731c0711bc439560ee5786294e3485381c55f29e398348428e25593ebb813eaf91f4d427c2243e95e126898e21294240cc29c4faa20ee929ae1092bc59a26628a193509e9493149a86604faee514d721244d51155530ab049cab18c29cc520424eb08a18c54a450c998a79615141266ba4aa88e2b283e0ba07b1ae90a4e0ca628710a716605398a1c5531142929482ad772a69a81dc9115e998f629e0e2b091127d510acaa226a50c630584772440ec89315250244632ca348166cd8ca31c7b17c3d
private lemma k_c_56 : ClosedState 0 238 (0x42000d000400000020000000000000000, 0x20020d21b0591011100000008000000000000) := k 8 14 0x573ac25c4294e092a822b94a1ae212244b3099a1a1ae3288f2bc24444c1dd1b31435c63295530970452bc53846c83a8603292515c812223c8758212308711952728c24a18a03631aee0c6a08ae1463d94aa390e1074a4928288146869155847149c10d1e4eb15e05710444863a4a18e52c35c38ab6b0a4e14149c4340ae9f9414854341c4cc4d499a4213f35d2540d5f08689f941485431150a7a424554340c29e57a66a993e2424fc21253cb088210221465010ac20de428c614609aa1aac922388286b3b8646a4e163176938af47c47d030a18c627e31d2906142535c75a6a2a204158411248aa23182088aa6a4fd8149c122214eb14a9990315114a28293a3ea380e2a295e13d5b5090234d714a948094d74d408d18d0902502b88f18ccda866ba7e2128f808b4a422dc35b48d53d1b0632128193354cab
private lemma k_c_57 : ClosedState 0 238 (0x42000d000420001000000000000000000, 0xd21b0591011100020008000000000000) := k 7 10 0x3baa207753d4906d0f71ec16c775843503d8795245d14509f1567589189344c630498772bc51ceb03d8932bc2463ba26ac84bd1123604d1ec154932bc12618c7744d511c408495e3b8f60be1d63b81f45725c9302b93b2bc2460ee9b8e68493e628b089184787327d4f03e82b2aa8ae3145f1ec18c212a88e64f88204d1414bc7b0afac24bc9f1dd27
private lemma k_c_58 : ClosedState 0 238 (0x42000d000400001000000000000000000, 0xd21b0591031100020008000000000000) := k 9 18 0x27e858ee23c42c298918ee11b174951ecc703187e0534250b0771124383187724cbb0868ae0c5424998e608b23c216a884dc839169f84789b93b5850335c54404d5853b25e85815c458bb0fc31c7b31509006aa9a1a389d69288184d4a485a75835849429e209266b8eb1f435c628ee254730585091f43898e91850c9d89e93b57c35d371cc07715404d0bc8f22cd74d499a2a03c89a1ac7108a9234d4246dfa1ab0892892a1a48d511352baa0909083947246ac89290b246a8823d5d18e849763ad2727c11315c8188d04d4d49285e1d624689ab21330bd1102348385e2b89391331c14d0d1ac42c9b8928c708395f27d3749c758ee08d13f206a292554448d5912f01cac2023aa29191f5245c5034dc4943d8770de40828a9f93b48c9298e848918848814bceb09f9595148aa4e3e8544ac8e209ba5e84837a263ac531271d68392a0534ec2948a85650713d0ee41d5f28e9393e22623e44c93a8206347d491254250b23ca30a484aa6a07b1c46ad35292a8a5e24a13e4992f4340954d411354c3f5452f08dae22deac892a2212513e498a2949062a6a445b124a91aa28685a1262229787b8458629464f838892897a9e3e86291249a6e0532fa1131ec5d8935452f46c5702a8f64795e1551cc1c41c47315c3089a8318e61ec2a2a28e29e84d46313b1513ac711452120e25782a9d6b980c4710550e230846c8712e1ca9e2983883582953518c38a7a04a29424a45485116a181ae8a91b4d4550b9a4a47d0b14c8f0348a614a3982460d6a18a61cd0b11c2920baa8a1235c07e9b852959212348255371ac36a860594249f90d49c6311521a022c6327c1510aa191100b55d444a28aa80c53f5140312555d4f40e675a4a0a88554471224ab
private lemma k_c_59 : ClosedState 0 238 (0x42000d000400080000100000000000000, 0xd21b0591011101020008000000000000) := k 8 15 0x1ec11a26946077126252544f72669185587b8e612333aaa8921431f45548448494a2a25248c24c4bc5709301dd834dc575541257f4840ee1789b90754d3f02b9261663b9074cd4f05bcc38ae0dd2110e41c5844551155422411291841c7d4a4490919ee39ac69d81ec518d612a59826a26ab20871ec91828a5e9084bca1a464d55155456448d5158d272bc0894ec978f22bc1541f4448ae1cc041484570b2252012c1f15c7d53c24a2b80f8e6ac88a2a2000882a88fa2a8f202258948492aa2039a8690850c7d4955903ca420ae9f88d4448524c0208a7aa69b93b1f44dc479129082ca22831d151ee4686385311c7d1329480f2b08fa9291601144f2bc2a6319164488f2acd708709a1261dc598ae1334849284a499a421331e442a4eaf810ab0a4ea38268208d602f1f44a85a0208fa2244d0d61da4686809354c792540f20bcd71f4598e602464fc6350c8b15e448b32aceb
private lemma k_c_60 : ClosedState 0 238 (0x42000d000400080000000000000000000, 0xd21b0591011101020108000000000000) := k 9 14 0x2bc42c8191a4cc17f57d3718e938164851752252510921a28621210a26444a8a4d57548c0530c416444aba3e811231a1242a4aa8826535143055aba31d0921641d270564ab22525085132948428891354542252508913d286212216a29355d523085495511444106b8a888d6a47d0425230a4210092b08fa295070c40923e82945725442c49c552144106288d24c1163e842c7d35c126a28318c516f48ca9ab2208938168d61dc214341242123e84594a2882e8424781ac84a460d718c410625591228a0c693823485ac2848282859351ec224ab044882112294210890f59b039a4e14a9ab526b808e234af13529475b52047852225a907a288254530a52464490708467c49c4704918c415fc08d0d4224468421448b5c4694840f25289093b0979151e4951540521345507d0838fa08801e2a85210ac21d60314a491a122c87588b2640fa3c82b8da1094841562ba5ea891246809a9492f4241694a44953d0ee848d71644dc4844349315c8931511
private lemma k_c_61 : ClosedState 0 238 (0x42000d000600000000000000000000000, 0xd21b0591011181020008000000000000) := k 9 15 0x164650630770de4983080dc2d8ee4090e10e468fa0eb0735e4810c21261745f18e4a84248707909390e40a16478424238448de2c644c11f194c70ee8481f44aa8a094a0e15d4335d2142c8b09390715c2a62e8a309aaa612503d4318c2aa5e01f40f18c3361f8a33152f48c4a44a4a0a7e0890fab084a9028480924489550c6a47d4850b21c0ca215410d71d6444790951210c63e8c218a449265284481e43b0610d24a84aa4643808d14c7d12a05131446aa648c790076228ba14cc5224932bc13c1a4570528318ba12115c855cc65039835a82308308d29e846810c4918408e248e606942c2544585604a88b1247308b1b46317c0490a639869234af0de4480848908701c8da6b90213735d1123cab19d11222c234184771161f8a30212a6093a3641d4310c0572052720e518424810a31f405d18c46a420c692857a1aa1a5e102021194330462a607a109084228c61552f0d22e83e88d28c11a9390a9190e06121c2246308b15421c4248b0fc1843282462190e1cd272144795653848c6f05503c8b2204c524cb3
private lemma k_c_62 : ClosedState 0 238 (0x42000d000400000000000000000000000, 0xd21b0591211181020008000000000000) := k 9 15 0x2169091b22c13b05314f18f14c4b0c6a1a428587b848492a764bcc509da42858f60ee03c87a175293149325c032a762e9160c61ee2421ee92a069d80f262aa608488d54c7918d2f04c8e62a2082194c50c749c7910a918f60da1149a8444991026281f91a0ba264144c50892347912108151c2223286157c28ea1815d534dc1553b1748b1232149329c2269788b05304c8a754c25c5304d4712644ba26978112af84c9eea9a463d89081ac8b4a44946515f23c23c4fcbc8f74dc83800f114791c44fc1e471234184a513294820e388fa92aa61110e60575447d1123880ae1947d12a3c81b439a224498a2260890c284a2246a5e0ca02f1941cc1354d2324caf05254118449c444730428e61ec590d20ae1ec1c42301c9021a40847105c1843487316348c4753c41088926126b38428484712bd432b60d208642805ccbb526744109f8e257a9e0b21a53d13724649d8519414306308c3592a2945700423986125471093234af0208a0a169092e0710378e2a9829e24d9b4ed0b4848b22403da5e4ec6325c1ee8d80daa18c62e9161260d61cd27214a7055038a86218a393f10b54c4ec09a1748151c9fa8631827685a422868d9272141c43495e09a94318d3b08142c9723cab
private lemma k_c_63 : ClosedState 0 238 (0x142000c000480000100000000000000000, 0xd21b1591011100000000000000000000) := k 9 16 0x1f42f8821064392e13e57801e9162bc9f12ebba522ac06322c5d95602261eaee88a524f89486725d6112409f12425244d6127a8d82c8d717655a22144850510923c8ba8c695d2ea97871c5acaeb3a94a8a05d48524d1d2ba9d894810ab09414a59d10b6542043dd232761ea030a9e52d7967529514176558858f75855d2eaa18a193b49413e2b824d112ec085296296aca86ce89d8935f44ed5d4a5370579a61062bc4395a8fa4208aa3a45835c4fb2650c9308aa3a0933ad470371d608b08b474eb242308318da1d835c2313211f0f42885d88e5283392e24a3611625c06b484210096bd8765d8824283185142110a4951d05d11a2e621421ca51f43797620c6105397b18c6d2ac20c21c630338fa2948b03394a0ab14a1e8c25d902a4824c24d2915c23e8e9560ae0ae4983680d614c248c21b5852928e95610e4192e0ce08e91f514ab09511a248c21e4bb1130358498835ec51d5d4a4571510210ad1aec797b18423ea393b444ab214ef
private lemma k_c_64 : ClosedState 0 238 (0x142000c000400080100000000000000000, 0xd21b1591091100000000000000000000) := k 9 15 0x690740826351d28a28aad84bd4550d21035caf0d315e3c8854bc4ed1344418c6284843f02787e1746d05448524aa18c518c469260bb916319969b823a6291631e0af63c6f0631792fa47561048d6157415912d4314314d1d1042c2574a2a4610a420f62768989d822caf5ec9098a13d4bc899a60128820c4bb235114a4491290da0a522210b1ee458bb12c1ae85a9e1081ae08488a5242c8b17608b11c850c52107d1514740960f23eaa2908a211506351523031a2a08e08e31a160ef45416f24e238c6858f60ef14cbb02ed43494939a6d2893831a2a0238fa29a1622a0928a6a4a163d82997613d494939a6a89224789b8a293d51c4bca3a5249c40c9d82b4490128c642a4614318c6f1030f74ec2c25d48b127215230631bc410a9a1609e2c24582e8632152308521123123276276ce8ba15928a9191d024aa18c62383189388e7797605853b3bc633dc1f43489180685b4a08e008d0b1f43d88e2e8778de049023976090ab20a8255a45d1bc0a4842104370562e8fa2161747b18d512442520a75a481a5e77a22558246ae91d24a2483190a0791291ee22c1e4bb58411c8548c5284210a14754418d1e457485544ef0af235290908c2a523698a888116a884a0d617633808e3e8af5448b12418c0dc3e8af5148514465
private lemma k_c_65 : ClosedState 0 238 (0x142000c000400400100000000000000000, 0xd21b1591091180000000000000000000) := k 8 16 0x1edc10046108501d8ab184109760d234a3095a908514ba8f6023c7b0d2238632ada50418d218c39244694252d29de0570ec2498a8882ec19c2586f2b5210674440f67781410850b11c0c4634842890a01dc8b1063997623657849cbb0378ba01f2163d82f8e60e44911c2bcf72ac91048829c4b2b454c11c3d22c73011c2e916539560af14e07a11c8b069a222f8e604729c57822c6f15e9d85f2ac15ab084746f0fa2383d8af19c4969415e3998a3085144a410ac22b521055a16489ca1280421e84082221088e398408ce2481282385f124928c25d808449011d2f156138c257808588e248e65d8af02e8f60298490f4128e61bc592ac9121c2ec0f624caf14e2b832d3b1212ae9785c434c28ab29080b4bb24423e074ef445531cc48447d4905d8a751d610628a75853d46c20c06734d110c42c2d28c2948f203151f216d285a4b8b1aa091d6140042b2908922b21562bcad2454511f57495
private lemma k_c_66 : ClosedState 0 238 (0x142000c000400800100000000000000000, 0xd21b1591091580000000000000000000) := k 8 12 0x17461051c17ce550c411b411a19c4c8821de2e926036a863186b87320c35c19c7324c0e4cb42c16c2047303983988148c631560ba0fc87184151485230651234848890e3c9761ca0c23948d00c23291a9181ca778f69d90e23e11d03d3b11101e5530fc3d8ae0790c48f234932bc2421ec1f41ec408e68588e11d1235256111d2524f525055842242246a2a1615c42cd70254611ca9086d1cc07e308d2a1823a30879484484728da938c64582b8289261234850b12306727607b1848895642cef0742524ecef097a420c2176889de5584181f5211cd0b11c85
private lemma k_c_67 : ClosedState 0 238 (0x142000c000402000100000000000000000, 0xd21b1591091d80000000000000000000) := k 9 18 0xe616124a138be15c4dc1b86f0ae488b191e2541042e849c810410de15c613324588e8612140de4588e92925c25c2361c8ae488459028a8244d7051c8b1226b8de5da861472764dd1d02293722d2300bd3728e4581b4410d64ba522461bcbb0491634ec4752309fa2a27e7b841a3e4885053f2424a89084587b91f2446323d2711c04a20c2441f55151c5d04889517c05d2445323d2302985f11e459020490da4588e811c5d12aa892202094750c979ae0da0da0fc5f1cc3492e03697722d21067d470da2e92247854c5bc9fa86498ae31808e0ba6b8be0c22b9160731243692e1755a4094a8afa001b4a2f88748c910ac25c1cc4baa20515751745f09214725e92849c92a460c69db426e55124425c810e50b02f97621401e5783acd72ec9309790b4a401bc40ad60eac22480d6258931848547411f504412b41510dc613949711e24e0760441e87d05d092ae2444590490c404c3b0944a8e5026eba84a9280420954963c2bb2225e8896118c2d64ed1f03785f20c4797642c2b0584ad0b41043222c84a2543d1911f40f6940767b85ac6b04c1bc1bc30aa62983d90604bd8b54ca1a7e398082125b703586f25c7bad212d1f1372ba2ea1288549424aa389747417437a4e31804a2553b47c5d90b0ac2541bc36a1287a254590164250f42d28f92a248054410258b218c251f40f54442c0975dd9113b14754c5704ed695450b47c2eab88b8a3e4452f12512f585270e4913bc036892308961114a47b9ae22a728021194168a60822543f184104254731022482984a5430e514c24882092438da4b8094124af1cc4941cc4903487e1211cc492bc612ec8d
private lemma k_c_68 : ClosedState 0 238 (0x142000c000400000100000000000000000, 0xd21b1591093d80000000000000000000) := k 8 15 0x4b22c4941d8e505d4841691852923e379a6089846318949150ba9251844c88f10a39819c73244d324c04721c458c60d20484471044921c8d0310670ee3088524c0c6438a987623a106d28418ee02d0923190e3992221654c778235430de11f12d0b12690857ce52048f2ec03b1bc145484bb1164a89918c22c08220c6f0276858c29089910a498e612e349a665894820c4a91a264730ca12a2442648884c8a992e948c534c0924697618a75a5e01e98a9780a226e1e98a978ae23e1111bc8d0289ca9d8a990348c99093a46478f608f222095222398821848d18a01cc490ae2084a8c24684898a17669a5e091a3a3d8d34ec8704b8bea8a8f8ae9214a41e415c91314184888444530be2b82f8e64682ed251135bc47c9487205d8ca15d2920615715d1f01d92e8d9a61761ae8883995a4683c82b92262aa60731844880510e4469ee4a4ef18a8e88a830a5272a760730395750c48f2352324caf
private lemma k_c_69 : ClosedState 0 238 (0x142000c004400001000000000000000000, 0xd21b1591011100100000000000000000) := k 8 13 0x9f05f13e3e88e85196604a0c65184bc492ec9f0d1946498ee0f607d1245ec5927c4100d21f8ee5d8125610094178925d8931dc4a93e0b19323b81047718f3dc9f09184717c7b2cd530899762c21dc4a93e2261ecb307b13e07327c578d607d5840578be2558d1ecb313d06f024a423eac24f88209214958490a3a1461ed711dd3715c0492ec1347b5840da92849493ac6b08d60f64a8a7844437a7e504531232163b9462221631ec23eb189ea3a859231dca531c24c24c7712e24621c15c932bc56c8f82bc83166254532951b
private lemma k_c_70 : ClosedState 0 238 (0x142000c000600001000000000000000000, 0xd21b1595011100100000000000000000) := k 9 16 0x27e50d5b08fa7e22647d2f0950ee9ba8a0ee1060e65841bc8591f0ccad64c2c29f92122d4117d00922c5845f4c424657ca5a420fa14c0ee3e89528c3dcaf14aa4851cab21677b420ad14a858a4a4608f2eaa18aca7e121644286ca8148184ad11e24b3ab0a8a0770d6b084bd611242ca820ad02f872b09695f43bd754c420d1d6344d02b48102a93e88ac20555841f4a315ea4888824c5709f61424d5d014444f51e424c4949893e14627c7701dea0aea0a8352b45912310e24c0fa14942d6958442c771ea5180aa3e88f13f10b4c57314c524a99113d4ab023ea987ad284bd5318eba846cf5514134c89614740c634d534c4ad02f83b91a499661c8342428fa07e4188e892828d7f2054904fc9895628c7d166b98a601256d48403512485475430908c69880dea18c6047a16a99a6127494ef5cc4c44995947cad0989a603e93eaf94149cf504418e10b15c7d0410570be3eac22980aa174390d42680858a21c8c63b8fa254a306b07724c5181bc3b92620c4fca30e431c31cab1162495a1261268d829956578c2a882a647abe07309518cdaad655823c5142c574a8827c410d62b24181791e2e89391b12726212849d1b5cc04ab591b47cad039a5e31e3d5270248e68dac210612659a22c6827c8f16616631846d6102684a929ea10627c598822e647cad51c3222ceb998f3bc14a8592f0bba1646d730044856451f54c0f75ac23d6138a42812485495494740c604457b1646320c4795624e46c49c49d1b5ccad35d3d0ad26e1232a656a3613f48c16c156b089213e8889b93d0d406b61c3521551056a46a191a025b1e0626940e5b1544584a8a82141584a8a629f8a081dc6f4f55d49c15ea989e93119d23e4c53716b49cab12727cef08e8a60b08eece94606212650d8f127674ad04d0fa2549f42d15
private lemma k_c_71 : ClosedState 0 238 (0x142000c000400001000000000000000000, 0xd21b1595211100100000000000000000) := k 9 16 0x8587b1dc7d15a518568216318fa2b4a31cc524778378820398de2c8532b41cc0c612814d3f42c938ce2bc7d2ac0ee4744593e2cc1bc9d85985ad510c2248694848a82952f47d4502c29d9464381a68ea762769393e02f1a64f8b09468591e11d54c5184f4ad13d1030e69da3a2062cd250a993f47d153bc2c2a885982aae69f8599de9381649fab20438b2b5896469560f611f16b12d6d08f11d54c819de2769395608d1543193e9b808eb093f0b0a164789528c134b3204570d318e2c21022881448f0298fa638c61023d9460047204090570e5611f46445191e2985456103927a4188215b27a728073645b70c53f2b4ab01561dc47806b0a4612c9f0318479021232763788f0e6a2848c6f07d1ed3728c1540f81543191e1f4a308f22c9f0778aa2ee1c8859271642162985212149c584531ea3e82992a0574fc8195a5582ac519de579ee3583d87793f4dc13d4bcef2ac544494ad0810a296d53c928fa14f24aa895a9782141f5573bd3747415a1f48d1a69082045591a9182b53d05f05f0c65982b95e03115c2064b85f2ac1f4a31644f5495440a6408164ad0a65589287d28c15caf3bc0e611b1dc812b428c7d34d1f0a308d8ae5685590623627a2c2292644b8a7e4ed2314746c2462c8794755115107d5241f51d236a191a26e0ab15e2b881913545310b31060af54ca3aa28f9de8a85145302f28a3b8474d32b408f9a61a628d45164ad14513e3e8e606354c1741642bb6e0760409163386d14c41a9e0408a620c61674ad06b8ae14353c971f4ab42c93
private lemma k_c_72 : ClosedState 0 238 (0x142000c000400000000000000000000000, 0xd21b1591011101100000000000000000) := k 9 18 0x12e12322c9f00ee69892728459025b827c49051194399460a7a361de54d370d31431ca5ba768e826e2b8c215315c4dd5151d3107296e918056c611cc6d2b4579a616e504898b69850ad184474855440d70eb1842b46d25c428a34bd693bc12f15d910568a5165410568dab0829e5b83e946b09027282bc25c51a5e15a9b9de9fa520fa2040971ca6b9161a63995a11d34ca502047d394a342c184474850ad0308815b5412223684745928d1f24c11d4ec0e636a5e7784ec8f9de3d845425ea2a523080ba398d724c6d42c11a9f823a498cb42c196328105272169e88e0ae5b88d16c0f62c82529d872234650ee3684dd1d05156123411a3bd611054708d454eb21412319c4b807a095611043bc651e41cce5001c650946d1ec0e522a09494a9daa63992342ccb12320cc703090e09eac2a8a3a063af652481a3a2c8174455511cc0f23b9027294609191a3d807847c3954c932bca7073053a8a1281669b859a522b8920411cc4680941d08d15c490591b4093ac28a8b613704b0723994e0fa2b90a26e23c27e1942ea8a35892a88a209507329d1d0a735c0d314e568e6011474af0af057a8a129aea8835c770650ee27e40c8b0f2568858ef05b15e28c7329d61184294051acab0a7603d5852f0a3010ace98d0e5612a22b86153c5051f0ef4dd1d0598b758422c22c7334cad09314e6b9027b8398a309184b92312958c7327c25e31c9f35d1108b03998e53803998e77a828e94a106518c23b21042868e820c1d8d283a3b86552450d3d5840775d5490a3544511e4c5
private lemma k_c_73 : ClosedState 0 238 (0x42000c000400000000000000000000000, 0x10d21b1591011100000000000000000000) := k 8 17 0x4a40daac810751c572347794e0ce499d623e3bc4cc919d61352acd70d709e84a3c833828d6b0b4106a48f2265350aa8518b22f9de498918af3140ec4f80f6aca7a47cef2244cc106469d635c1de758f552415626a758f55244908dac21d60fa6ba9209f12a12aec8b2ac8f20b30c420ceb1ae0551de75848c8313e6ba920590147a83e803d4d4633acb308305d1f4af146a481dc730774dc86ab23c835c3b08aaaa598a32649302469f91527cd715904949f166ac8b28998a24a52c4585d91e12344d0d0f512f2ec3d447a3e13f2368f891a2a3884551f3bc24a1852aa48c7b1268d827c490c28687a13715c7d314af06b8eb4fc8188a83d4af47c712ac8954427c758d70528e2029966468d35643d41f48d524930af06f0550fa4f8a535c1d6a4976248378150ba22a47cab11527c1764988f95e27cd3026e2b9ae4f83e915047c575d48aa9e4ecaf3148948491
private theorem closed_c : ClosedState 0 238 (0x42000c000400000000000000000000000, 0xd20b0490000000000000000000000000) :=
  (br 80 (br 72 k_c_0 (br 84 k_c_1 (br 96 k_c_2 (br 114 k_c_3 (br 132 (br 81 k_c_4 (br 69 k_c_5 k_c_6)) k_c_7))))) (br 84 (br 96 (br 122 k_c_8 (br 87 k_c_9 k_c_10)) (br 88 k_c_11 (br 108 k_c_12 (br 116 k_c_13 (br 132 (br 99 k_c_14 (br 85 k_c_15 (br 50 k_c_16 k_c_17))) (br 144 (br 72 k_c_18 (br 86 k_c_19 (br 142 k_c_20 k_c_21))) (br 174 k_c_22 k_c_23))))))) (br 88 (br 108 k_c_24 (br 72 k_c_25 (br 114 k_c_26 (br 96 k_c_27 (br 138 k_c_28 k_c_29))))) (br 96 (br 91 k_c_30 (br 83 k_c_31 (br 89 k_c_32 (br 87 (br 119 k_c_33 (br 70 k_c_34 k_c_35)) (br 85 k_c_36 (br 79 (br 68 k_c_37 k_c_38) k_c_39)))))) (br 116 (br 108 k_c_40 (br 114 k_c_41 k_c_42)) (br 104 (br 53 (br 91 k_c_43 k_c_44) (br 68 k_c_45 (br 73 k_c_46 (br 93 (br 74 k_c_47 (br 87 k_c_48 k_c_49)) k_c_50)))) (br 108 (br 51 (br 89 k_c_51 (br 85 k_c_52 k_c_53)) (br 65 (br 133 k_c_54 (br 145 k_c_55 k_c_56)) (br 72 (br 89 k_c_57 k_c_58) (br 79 (br 56 k_c_59 k_c_60) (br 93 k_c_61 k_c_62))))) (br 132 (br 68 (br 91 k_c_63 (br 79 k_c_64 (br 82 k_c_65 (br 83 k_c_66 (br 85 k_c_67 k_c_68))))) (br 72 (br 98 k_c_69 (br 93 k_c_70 k_c_71)) k_c_72)) k_c_73))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H3_R1.H2 := by
  intro c hcent he0 he1 he2 he3 hdisj havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  rcases hdisj with hA | ⟨hA, hB⟩ | ⟨hA, hB, hC⟩
  · refine use_word [(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (94, true), (100, false), (103, false), (106, false), (115, true)] closed_a (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), he0, he1, he2, he3, hA]
  · refine use_word [(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (94, true), (100, false), (103, false), (106, false), (115, false), (121, true)] closed_b (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), he0, he1, he2, he3, hA, hB]
  · refine use_word [(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (94, true), (100, false), (103, false), (106, false), (115, false), (121, false), (130, true)] closed_c (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), he0, he1, he2, he3, hA, hB, hC]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H3_R1.H2 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H3_R1_H2.result
