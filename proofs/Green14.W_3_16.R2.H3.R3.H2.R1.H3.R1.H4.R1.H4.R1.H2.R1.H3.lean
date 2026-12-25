import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H4.R1.H2.R1.H3` (i=3, w=3, fixed=[(94, False), (100, False), (103, True), (116, False), (120, False), (122, False), (128, False)], or=(130,132)).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3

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

private lemma k_a_0 : ClosedState 0 238 (0x42000d080000000100000000000000000, 0x1d5130010400000000000000000000000) := k 8 15 0x42885a1212a2741d44f49113aa888986888d8965089113a4d844c3b94227e05042353c849429093e03f1cc3387b8a4a86a289f2548d01740f2447984fc5d03288b1569fb124e52308693e3cc27c79af21e6a8a421e68f89f879a361e68f80472722ea1a4fa42a780ca49a7e43513024c4da7e484f3334a92bc04f8ee4694214146c23432a420248469184355146c20e66d4923e9085246a5214bc48c9f5d427e90b3a2e88da725482054904905d19422d57079a168fa4227ca50439362bc12614aa0840ab24e53f2a44bc5149c89e1372725654524a548954351309b0d11f4292514d12440fe0943c91627ca5424bb
private lemma k_a_1 : ClosedState 0 238 (0x1042000c080000000100000000000000000, 0x1d5131010400000000000000000000000) := k 7 14 0x16e2060b11e4a14e40bb4fc9f2441429c89789d13e48840c46d2131405b1249f11602d061122c294d4844e98a2dca109f025484b11a2a795e0922dc508578bb85d9550943c94a2848b0a509b94a6285784e84e95e62a7e4f85781281296115546caf315030af09b0bb2dca134509
private lemma k_a_2 : ClosedState 0 238 (0x42000c180000000100000000000000000, 0x101d5131010400000000000000000000000) := k 8 14 0x1091751d071294a908494202ea124588481084a4294a12611d1ec558fa11d22ca52a4b703e95226c2a4245510a14a5330ac952122a8a7e0999212ac4d9220d55144a4091175755453304389b175212a51d0490248fa0aa3489e067c7f1747d10e5484989191d06f1262845d1a527a34a9213f065087544858ba54a3e48a125d81792668e92a0c6ade8e9229083223129eb72049a3604753c485092ac231d491544133474a2a42084976908852842ac9126c226424bb007550d6f2668ea424a80c28e91620ca52dc1560928e89f0944388389302ad55484910bc90d4cc46d890949336752147446c4f55144c2440488be73af62dcab0ba8395ec1714bd75544948ca848ba07a2ec4742942ea522481ec67090a520f6a293e08527cbb194510908714744f810e24a8a090a8a9191327c46c5252147589114a92bc29209b5846d4742828985d4aa8e25451d2a4b1
private lemma k_a_3 : ClosedState 0 238 (0x142000c080000000100000000000000000, 0x101d5131110400000000000000000000000) := k 9 17 0x932440913543292626cc50851420af5ec5b06307724c912ec2bc478438af19a4995a0fa08e8de4b81943b06d354931366281851d02f65586524c5d244af12303e8c614d9f02bd1f23abd8b60d347c54485a462a28d810e4f5534bc57d3912f5059f0e71260c60936a51f23a42af64888d88e84e58721c235376a42153d514bb055a3a11d5ed4500ba438af5ec931a63687f2dd49048a6e42c05154575029aa25152f0b1a6e0a2d4a729182ec47857b6248a4a034831ac691a9239c28a0ca5489b57c15248aa2578594a91372bcc54fc9f02b91d0650490d31cc2513f1e4bb01296e558af29409355453039aaa474a516e6285285289366ca10078a08cea9e5251d2bc1262f2236a4945174510c25d8244af0288ba5d82e29b95128a0af34228a922e854caf114524a546c3b043976478126bd95e04b2bc4da3a011aa22e86a45d2ec912aca909321605d0174511949b10e548a552415314c14ce74dc2a2a4a465782522b95a2ac051194a92bccb0cb1494dcc527c2dc12623c24d573346595a14a11f294508920e71741748714a5497640a4214e11f0810e649a5e4fccd0338831dc2964187b57c2741dc2964187b57c8d1c427a8e84bc9e8ba09545006f5dc738ba115510935ed1b0ec1ec9d2a408d1b4730a90ee8d9a657804b8aa9c92f3549119a0da09354c73236578126a98e646ca5314039c9117446aa25481f427caf544cb2ad03
private lemma k_a_4 : ClosedState 0 238 (0x42000c080000000100000000000000000, 0x111d5131110400000000000000000000000) := k 9 21 0x15e08e91363caf4cc50462823a9991363caf4e429e57857804a2e9250c514458aa28ea36063474f75243224f4a4879a3e48c0ad46c869a617746c86a82a795e9f95220620c0962dd0d1b423441c298c505d2355927c3148b06d09f094a0e41a921031b48d16ea281243b9160349764584590a245452942bc5699a1260922ac16f2a24fa1a03b1ecab17428ab20ca1752aaca8ba4889792310d55c2364bc48d376a4a7a92029a922444f8ba23440cce84bc9f8a2a48ca092041524818ba86ade25e54c5551b1568f82b479a3e20ea4a52a28488b792927c09211e2e841214093575a104f9762bd0713953d49514a50628af4e434cad0524f32bc24cad51420447ab26685a53900fea795750d39614aa83d84385512c2b455c651bc54c1c43ca8619a07657ade0ca949260af5bc85815eb7a6e4bc4e4aca663884d8821971714cc21a57ade9c9550c78cb2bd2918402487657a72266ac84d82b29993753ca186e15e2b45b1c424ca9897843a72ab8c2bc84a466aaa252a2b2a2e85d8b700545d24c7980ec25092388498a25785d8948f72bc9b1140931572dc612bc6691ace830ab7a6e14559caca520ac926b786156f2a297817631abe918514a896750d296242523181ac3395e18c2bcf320613757d2362449036b0612628a5794f5bd39524236288a489326c5282e84505647b1bc2382e8a52ac490ba94103792a514515515e457c5f4c4976a48a23295e059c5119412cab2bccb01095e5b90a8e95213e1391243d92205a1391d44885e16e2bcd30f60ea4d99a06322c4a841c9c92950c99b1e13907915257af29184889c95208f14e45827c1e8623c8a95e4a502983d952254af2dd1d2c521
private lemma k_a_5 : ClosedState 0 238 (0x42000c080010001000000000000000000, 0x1d5130010400000100000000000000000) := k 9 15 0x11b3144d8294f304789b3cd490472a414a9c83495aa799a20e50ca0933137266be840c5908d99a42d492942721dc8191e2b52347409512456a4211e1891255313503285290ac23c85c4b68ca2ea3e80811dc7d03f11e32a4a355690899a126a06f4fc23d036241aa24b32c0aa224a0ca09b1dd256a411e3b83b9692a224b12909521134fc2a6a1854d1d246cc81c8a8869a9a3092a15654a060b32b40151dc950ea2b4611370a554d25485390a88cd4948e8818634542a49981fd575442bc2a48f09d2a6598a749419a12a3a4547710b2660a74cd2505aca91952110b1332169281246512a9091d6ec0f74bd2523ab993626609f5d49aa2a13751d1d13923a9089992148d4f52531103242089a6a4856111f09aa0666a623c88987504a93d1b4390c29d944c591034c5390c514f2c60f328e1b82043497351d6d03e8eeb19661335b5213342d25983f89b45404b0e41d96640d394c5494442ee5989707d1330ee16d29e8d9ee5999a2bc0cc49426a2f87f09b0fea784d51b22a4456d2cc29d0333426a54cb309740d130fc1361fc46c8fada0fea796603ea728d81944b0310fe23a4a548929410b3206888a79374e51323cd9
private lemma k_a_6 : ClosedState 0 238 (0x42000c180000001000000000000000000, 0x1d5130010410000100000000000000000) := k 9 16 0xa88c67388d07913d4248302f91a22a216348594c447c2924844748c0fa2851f1361fd3102855147d3d05f07d047d8b1c4508be0ed511369ba1204cc5d5445908a9371745286952426c26c41a7a84a3a5589b847821c3918c4cd03474988358a1047d3727e848e20475374245d1f4ab00bc550d95d49f0908c63d93654811a9191f4f40078820cd4146c2a51f36407b544a904d9ce1ce5253709a0492b23c8ea9087b8499529188f881818c5d5fcbaa928aa6215245445454a6227e40c20418840d3d26aac8f20c7234a954447c4d5330de93f2669a94554446c2156307514a1984f504d944c1263c854d750a69565150312326e90ab206d4250ca2eaa254a3a0930e4474908ea11d2429b8a3a3644c0a3a628a9214dc51d1b226b69360738ae0571ccab1361c83292627a07b09624cab13e3886c93612f082498fe3a846c8988a8fe234411312923c902a886385246509404a8f847c6346c97a7a54a1259854c2154928a7b80e68594502cc2c896bd9529fa3e024a9203355c9309b2848f8ba1a521085aa621634845826ac4a6e4cc8f8923120baa98f2a4a2a16623649827ab69514dc28442d5148c42c8d9234545452152408f4dd1b02854923523364149544d50d20a293d104355495448d021ca915631898a4685a3e848454438ee18e01bd3f31ca9604a10730a921c0ca549268f80d4770564afa664bc9b0ac8d25483a94242813d545352a45d365130a688d8a913e6aa920a3923455491a41aa1f8438ba12f1dc83ae60ad4848aaae4981752a52f4248aa3e8e976059a820b5a824251b4f4a913606ca6a2a89a8544252a46504595212648c9091553c10326654aa24551d00fa1188354471136849560fa22c40c849131bc21238839c710fa5586524c212bb8f68d8ba055ab21c45513709346c03b24c712aca92943641ec3283d84589319424a360d606b0be84846558e20ab1249b1d4af
private lemma k_a_7 : ClosedState 0 238 (0x42000d080000001000000000000000000, 0x1d5130110410000100000000000000000) := k 9 17 0x2348b13610a0468ce9aa4646c13d0bc5d0591232163387b27452a1205d1040baa882391a4184694e2b24d99a5581028d91326c08f0c56303b91e26d1b1eca913f03ba6a2a5590510529c82a5412928d82a82042f2a51f0288f60034d48882080f5551c5bd0979250934d551222d48ea1ce1114d4672040ec5041d9260a090a2090254803331c4e8ee26c7503b24ca109e8338ae08f5049c8aa1fd3500cd9150404786a338ee9c95252a2607e1b40cc3d8ee0ba0ee175351c444c92832a4606548c2263ba4aaf84948a86624620a6a3f80fa9ca3647c4d42954510220811b23c332943e8ee007a92a2941194a9017c368823d88d92f11b226455351d408406e07c630da3d9024d99a13a03d9021d49d545092cc29e9a82e89f2540aa2b96604aa6a2a826c9504b0d2598e203aa6a524b31ec9d04f81dcb313e3385d11a2a94a23e0a992f0ed390355051b008d5253f19523052575544a08838762ad1b514195132a4af0a28312a49395145d25402aa261fa6a59811b0fc770de52848cc71668482142e8418411369f84184147cc744ca100d6a493946c5d05d13314146c8f96652821c24aa880da822aa7e46c1bc4091e099aa24e53d175132a4bb
private lemma k_a_8 : ClosedState 0 238 (0x142000c080008001000000000000000000, 0x1d5131110410000100000000000000000) := k 7 12 0x3140d650813a2ec6524c18a8888748d3f27c09d1943d85687b1ac77025e46c7b1264e98a15a698da08d284629168184681ec773142345284743884931456a6e328508a511124209331452a929b80ea1f43f3145094e8d80cebd98a18a18a18a26c490cea48124e9661551dc29e314615bc2b428aa24f42423153f12112f47d4127a11f24c47c73a7e23e5982e885525370c6ade09313e2e88d5449ea8a32840c5d1032841c49b2aca9
private lemma k_a_9 : ClosedState 0 238 (0x142000c080000001000000000000000000, 0x1d5131110418000100000000000000000) := k 9 16 0x39c1f408e318de12622c7710403b95a284931ceb9abe2720fa1dc2728d92526d5103793623d3d5242049e84545852352488a7e4f82a2a4936152508a504390256a420e720c08e8d86926c1c446d030251611052328452842c4d89204106289942294bb085916274234a129c2343f8278591020a148c9b8b88812344847154447c91a1655839c8310e0e721c1bcab42c39c7f2ec284468236494d539c8126cad081a6224644d391492429b8438ab0f62164db1a081a9e3e83183ba265d81021dce718c9b03e89b18c7b54447c819134f4a931c25e24c0308d027c4b1257b26c1d424c8d5440b21c81dc6524c1b411a1fc0883954441018aa23c90208d454692b417b194930ab06524c6909323404a3287b01c98e02524c652340652b42143910481544a90388855ec28a1288f13d08f07f46c3319440cad34ca501b53925e8d93105083f8ca288468b20671040ce208ee40aa24e9660aa0c7155250638aa194691252261494fc1263b87b4e5911495042a25049ca7e027c414e47740c5506f18e27ea491d194d503b8ca1cc40c490ce111624445511ec1ec339260e20da0ee288248ca1281712f27a13e3b89b1ec0cc3d86724c6902a290a6e4f89b83b24c75051c9d0e427493234b3111058d030cd2508584a17d1d0474736cd2f0124730be598a1106a788d89d01fc4196624c330f21f824d6127a3882cc4f8661164847912465092ade12e8d840c8f96663839823e199666380650ae198790f41c8b22a589063896cb87e09f52c13aa58472cc418e23b94a12631c2cc26c6511d0498be1d85746c2cc4d98e0772a4639aa1f8859031470128ee1046314772d1b01dc3988b1065288d1649d09f3546729cc5
private lemma k_a_10 : ClosedState 0 238 (0x42000c080000001000000000000000000, 0x11d5131110410000100000000000000000) := k 9 16 0x5784d07b9ce1c82acaf45404fa8626cab0a546caf01998e22a5999aa7857c7f15716108f57d3725e4da6204d9561365d829c3788714423e148ea294c74c417131c1065298a2b4590c715a3499a07b53ca2809ab08b0a9e4c5392acaf5645141453119a1363340ab5148d2bd150af3154904cc2b0578ba11e52ae29884788150447424c2b4578a55b545056ae215e23c5d14a98b1209517b4ccaf18e9c81362aa47a9205246f19451102988a52ec5142b51b0952acaf052a3663b4201d8f60f646c611740928d8a20760f65588d8c22f61945591a2fa1845ecbaa3628a8a0722bc5d82b4c7015e42b12128ca2882ee5fcbb166929029889182a85991e989550578c71845d0a79662aa5691a8e847589017425624b305d3725699aa8852812622c772943299a16d62428a3a629520e226c1d43493a2940b315c32a6e06ac0b4546914a4e98a14a0770fc1fc0baa890626cab0a528e564a731c0651a4a0a920ee9c83481655104d89205701479204314a5024c373146952409b0dad48a16141a5494e54f0908d208103f0925298a1891ed155256d00c52123e14a284c72c23b89b564b333414723e9f881a66598055af6a4a664d8a4a6a8a80068d22949d2cc26cc752481a729883e82c9420598c70f2ae93a0930c71e4b3335690410545374fc9a89989e8ea6396626e5d85ad2f13a09d27c81a7e29e545352bd3944d11
private lemma k_a_11 : ClosedState 0 238 (0x42000c080000120000000000000000000, 0x1d5130010400001100000000000000000) := k 9 18 0xd146c0be1bcd9077185210d10839061062b20e497a5224a420a1a6ea8a1a08512402a5350cc358fa22c6f16e5da3609093e20d390a93cc1523442fe4f8ad48488a5246c49046d0d4449d00da1b8a64f84848aa664bc830be55a9e5782cc2ca9483c89f524d145492805d5f539292a993503f8f21527394954450cf74841292cd154440b2afe949a243455c272c08af57c2da5d557292ac85655753521054dbb48458a4a21a2f62e2688a081741d594ac96d525154453300f22a481545212229784f83ca422be0f35dc77039d2150cf72ec25e3b96e0ad1529985fc534fcc742d310689520599a2a79b20d92229b95f2ec0a0952a2a5256820413ab8a6a434771670212c60ee17db509f5e4b8827d5f574d121a9b81a25493e2b54f09f171344205354bd330a8854425504a90390772ec2ec79a82564d94fc0ee31cbb0574f31240ea3f98e5983687988a21a4d44bc53c9bb020da0ba3eab2d7831d3707b53dbd4a4a904349a96631c5115912f13c3d8f28889a93f13e58a7209a9669484084fcbb31cd9053c431ce9485d85da826c9a28aa2602f07f2b45d8ab31c1bcaf11504d1632a61415eca8892214bb0a98c7604ad4a43dc0fe16d7f27c56a420561530ad89494b30a982d8a92044eb1624a1211043c90215a559662dc629261492cc6886889f9532cd290548b354ca5a4a18d20456a4297857d3f00147d0b7204d104e5670ad4554f26e63a5213f2cc68a5e13f2be27a4a8980b31454131c24d4712513f0494c754c5308124c5d0a484531c1bca94e4bb09c96624c1662bd2906386e494d18ba2be9caa60af4a5212b51b02dcd118e898124909762dc8342d0910d04920e5581146d1165780da298de2341fc05e04cd92223b9660098ee59962314f30a895208a04a6381fc4388a5481f902848b12b4cd
private lemma k_a_12 : ClosedState 0 238 (0x42000c080000500000000000000000000, 0x1d5130010400021100000000000000000) := k 9 17 0x5b01641655314cc5012a825d88595663862a0618e598176858b72922c85b57914e1752dabc8723c84585707f0e29c949184116308850ad01ca7227c7902493e42a9e57815a1bc2fa522483b86909204a8929c8ce18e568c2a285982cc710d29c8124bcab25699a0a0a9e298a0891898a1657d7f2b428ac683ba825da12908124288ce15c2043aa6a030a720c18c29ca36a29092ec28a9a9560898810ea338852cca189091f14d0a78538eebc88db3a4a8338c2a28598c73342824a808c770395841d440a825984a95e89a6a2a831cab033861063ac61ba8a06118e4aa265d83b8a2837a6a4a84a45727caf2340638be0bec6894ac6a29132ed0b3644c453812e22c593145ba1207f2ec2dc0c29ca9e57a4204d4d40af1a4409160d24998a66a2215a15e0b71254521411a6383f811319c2babe3fa8a598af3644bc20c484ad55d093442263347f0908f22bc1667999a458578579166580ae908f20b3365132ecb1
private lemma k_a_13 : ClosedState 0 238 (0x42000c080008100000000000000000000, 0x1d5130010400421100000000000000000) := k 9 20 0x2a55100b35ec6d4e42b5332a427cb14a410603aa89660de4341dc438b39069a8aa12e0fa1ec6f10e5482b827a1dc494d4a90ae9352523ba1a469b213762c3b85746d2751107984cc5b5442663da7254886886aa2012a2b8ab17421c515642d4d443427c4a50d54413e41847c8321c48c8f9169a8aa1560ab0ab4d51527c26a9c89992327d0d2340ee3d83d90e097a2646d3919c4f9526c832c598ae1b205e15d5924655811857156206ac841a46bf84cc4cc9f8ce27d810249062ac4a433655b3a9980770f6118ba4fa6e0ab50d035653908508732c4195a9080f299a2a1591e402aa66de8fa4ea720571e4352248ab5fc31434a7290a221b21b21e49f1522dcd153c0ab15c5e5292343881764a85d916468b71842fe3681346d0ab455391540368b3116468829490a1561072ad6f09f0249768d82ea1aa884388b04582f27c08b235072ec32c5995a2485d93a13e20e5d9569495211b07608b106918e221a13919c711524a81f455274450298338ee4a813e458971f41763392a54855859891a1a0aa5593e388ba0f62ac43422c124954e48307d0531163780b68682a87d1bc49027e2a88616c490a62b8ee5d81547712f022c168a63887748c27090a1a0a62b8ab1749f234d9037821c429521065ba52248214b715c043a52248ab2a45b88a13e0ee568d268a8a103049042a6e2b89c956909111c411411655a8a1510c4aa2248ba2ad210998b6266a2a525483dc7d10613c0f314cc892a1152662b90a1ec21a249063b96e9883783791b055a72339522721c40e2418ba8688f84cca9434234438559063cd3915a9089c81e5511c420c20c458f621cc54445899a0468de5983782744920c65b1a08d1241c459808323523226948921060ce46956bf93e0da27e54846811a979254f48a8da818274a92cd3905590a15645844d590a89662a46f0634774dd23234344b72ed09
private lemma k_a_14 : ClosedState 0 238 (0x42000c0c0000100000000000000000000, 0x1d5130010408421100000000000000000) := k 8 15 0x54404140d4719c47ca381088f820a8ed2aa2051c55082a79b29a906558a88228a94e408d5453916411a0de3faa241844c7b0898f649844c7f0530ee3784e82d24c0a919c6d0e25588a091a9e2083b88b13546c8a9e60aa419022725440815449ca6a2a838893067204a9174d901521fc810aeb69311dc5ec1ec4984b57c365354e52107984e8eea8819c214450a24e87d0a7a921dc3cc5357c00f4e4451029a8fe889661212129c838833a125498a03488b1fc4696612e0591fc469667996210631c0d2408b3564081544932a421c4782be3fa060abb1a819212a493009d114c724240aa25581a11043882295240aa259a122c4ad
private lemma k_a_15 : ClosedState 0 238 (0x42000c080000100000000000000000000, 0x1d5130050408421100000000000000000) := k 9 16 0x1393142229c9152dc5683f8cb2c40a95d53902cc7b2a46ca524444a41661b47f36488ac216e0b136488ae6162a78a600cc2daf6364f313e5981fcd909d44436488ac216e27d732ec01ca723ca22498ee11b4a411a5d89f2a415f2ec4fa528a823645529124853447d0524a907f3442a420c4f89f9a21062984a10600148d490a754c4950310440c6b31cab07f003c4503388a145a90ea3f871544549660672cc08119cb309493153c8331c4a425e4dd5d12f59d47344b702044916e6383f9660672341fc5b98e0fe59863849966b98a60831744084689f1371fc4f07f4541744089f84fd296a44447513c1fd1566c12c2a45f51c13e9b8145494c4046468a94fd63344027aba6389f114174a9020a5231c16633902275631dcbb09c95205313126ebfaa6152818a7a425685383f8810948368bab691a42cab042c8d2ac8b31c44c18e3445508b18420c1b91357c8d089a7e4bc44c2fafe0d127c154c758d0b019855846b180845f14c17406760d8b12c930c744ca92ec0fc2486d09495a04987f27446c8b4e407f1164e88d4e4590352ec0da3f80dd631dcad5ec02500a5d539105892a4b308b13a00dab3a720028ee22d391649d24ca93146904581a49d24cc50248e203f9024f89332cad0242228a6638548d124c3d96e09d314a721d09
private lemma k_a_16 : ClosedState 0 238 (0x42000d080001000000000000000000000, 0x1d5130010400101100000000000000000) := k 9 13 0x10d10759d212361a20e21dd212464f84cd1f2367980eebda425042422e8438d20951dc8d0611f4bb11b11b53c504918a0a36b99e624206b13d2327d450458ee21c40c60d2104e51b24659846c8f96663a8e13f1355e51b21606522c6a49b08d92a26d07484104812ec2042ea23e9f890a36688812cc579e62420af08290a824fa8a5281969a90d2bc6381f4b318e2c858d290109362bd5104d90aa08495352a61351dcbb8c75441dc2951f25e94a3610209e90a01e92b32a882388f93312f06c8524aa0a7e0c721a9b8a89c14fd392ec12a5782b652ce74a42ce9492554cb301957134410e5d8b34d51b07715126c5289c9b708f5d45655f2ec24aaf96223657a7e79a26041151282329660978ee2364854f2cd39046c46d631ec07d1ec5591e29cb107d08da9e44c8f11659a722c81ce2893607b23c24a8d88d9254fc909365884d49d1450ce11e22d1f08991f58d252469f832807a9f9354dc7708f11d1b08107726eb6945484b33cccd
private lemma k_a_17 : ClosedState 0 238 (0x42000c180001000000000000000000000, 0x1d5131010400101100000000000000000) := k 9 17 0x8aa2846ccb4d55109f23694815619d291c423c1fc9f1741748d4242522e86240cb6a53325eba8ba125510252ce8e222a8a8e84a51301262ea3a55867c7f07707719455856ada06a1fc1babe625450a491f5e5212ec25c23c3f91f2ec5598e07f0e41941980ee329764745f24c46c8b01c8de1ec2ea328ba9130cc2145f24c2ec59cad23446c8b5b40ac116c582b2ec126388d5475892cd091a428218ea897640c24611e31d510e74a5214744c42da6a97606747c11a8f97663a124388983e80baac87a3d88590e8e8544250478850bc35afe4f839ca484dd092662588d9e68e81dc1b44291e4995a5988e83c869174252b290a23a48448450d1d42c8990e23a0f21b549017436a6e42d491a46f08e884a3605f5951335423ac5933236479265d88591d2265893602f4cc3282e94f0b144c84a520d62c5230558ba0531c44dafe908a88215294cc8d84cc7b8ba226b48328ab485310851790328954fc9089206f124851a4087624491154504589319455a125d88d9570390615bc94a420871f42363c8956255112f27a2660da19509282a28564504650da94a42048c97a424cc9f0310f45d04ab6258aa238846d8904308b0f6b793348407d10e22b12a88928e80de3b843a522481bc951312421a4850f23295a57823e94a8a16e8489e8ab8651741fc4381c85b412a92565891745d4a09591c5210af16e0871543e89493d19c715151d09485e13622cb118e4f89084847704111b11d485494a4b302493622cb13cca5
private lemma k_a_18 : ClosedState 0 238 (0x142000c080001000000000000000000000, 0x1d5131110400101100000000000000000) := k 9 16 0xbb47c11b26c5139c1762ad1f07d11b26c559cea9842d290870f68f89c83b97689ace26e4741371dc8d47c0ce8faba08203f5c4a08e212f32c0faa894b47c2f63485ec6914a658e74e45904781c56d03f866bd8d20e226cd524c08f1a44d8da4083491a56822c1a4930214068d24983491aa088208f882c880ca49936a8844d8b4c451041204bb54cb305cc933146383145327a156089a823692639d3919c0e7204c715e0da03889d0ec8710a579261020694a56d0770e724d8b08511a579665681163283e9565788598e4f81ce9491f62c22647d8b514116a2810a4d8ad5154109447cc72ed3f010466a3e28a9196631413a978a0863aa28d9250390af1dd234e429e13d53d1f246598c505ec6914a59808f57c7b1568d91331c2e23898a9c8b208501d90e2154514109d4c4cd24c20406d5ec9d27a348af2cc274cb2b404eb1a98a4610e1fc63a4a4f89c89c866b120af094628ba354334510126bca9e97897a4a30aa211b4f54147503059a7e17330a5d89f5c40a78ce28a5d8fa2e84e492ae64682151d24a0c726c2a63c88d5c40b746d396848703b13a578a225e1361f4bb13e40aa225e206b984f82cc7700e4534e4671392be09d1f4478ca5dae69191f4c417b17633a5e2f62ed1f08da7a8ea82a48ba85782e99604a1c5750c54957105d043aa2a7862894a6e4dafe252094b2e3ba6e2822529b8a8a5ea7816d1c43caa2a782bc930c53dd37032d4f5149ba522e894859cb31940ac99694a9e5590a8e81962e8658428252cd971dc0ba9b931042aa242d4908b2bc9b2ec2e23881048719a4080876e4711744684a02054f24c4d99a2bc514691841a42823295e32d292b521
private lemma k_a_19 : ClosedState 0 238 (0x100042000c0c0001000000000000000000000, 0x11d5131110400101100000000000000000) := k 6 10 0x713156f04b86d11e2cd4f2622c815e4d89616429e8d8308c519c11646d891656f0e742c36238aa28e83d8162c28ee598588b326cf300fe2e84a3880cabc847ad24989b184ad
private lemma k_a_20 : ClosedState 0 238 (0x100042000c080001000000000000000000000, 0x11d5131150400101100000000000000000) := k 9 18 0x4ccbb18e0d5aa29b82ec58abe859ce01caa22a64bc859336ecbb0b127d490bb07906f2ec588c71dc42825e605835ec0d200a08234b3a2e8854a44a442aa242d4902081a48b1bc194932ec29e52c5f0499ee52d372cc639ce8e8a88b10f329e39d0b123053d415e51b0a49261432068da820bb48d3103887697aa214b50491a1617631c0ba4d885a9e16283a9294a3a43819c26c511025d8f3022c77077236839763cc6102ed0752465a522361941545d5390d35654f1362ae0d3634baa9e0bca9e8d8a7a6ea08478b6956aa81cab27b8ba94110d1571ceaa9594cd0b03b8aba0e2f82c49503b846c32b12288b10e4b30933154f5bc2da18514430abe59d890971813567b88b32d2947423c12cb30a1a6e2ae9990b26c164162ba9554744fa9e9894a0afa1a46d330cb16e9480a6178e21330bc1949326c1dc1247106742ea52b88ca6293e0082c6ada4d52912403c8e2b6a523295a0422c410a248ab0950764a4628ba03a18f075291a4528538ab929155252dc810b022e81362541d15a9c9411a4194a518429e9c8ad09cabe133564a0a5224808d50d1b26ea08ca28825462a7258af20962b40ad4e4a08c22c56f01dd392b2a78ad4cc4cc0f2a19362cc53c1e442a6623683b1e14b2820f6aca6e46d8108b32d29004aa18a7a662e8456e442aa2388624108ba1b410701c6500e84dada2484242a928e812a2897611653c1d8798ca2ac610538a212a29c0f6338ad194558c2b78174bb15a00e4770f62083d8c2dc91a0434aa84a2eb723882e91b028af611d2922883e328ab2155102e9160772b4598e210e36814c7710726c598c091f2b4490568f31c4604a589791f1c59d0296b395d47c24ce71440f61dc5d1c579045a0ea48ca13655a52a284a94f0a51245bc01f1448512aa881624d97627c544ad4dc0822e8694346503887b53cab4c4af
private lemma k_a_21 : ClosedState 0 238 (0x42000c080001000000000000000000000, 0x10011d5131110400101100000000000000000) := k 9 15 0x5242bc9191d3dc136929134fc23c1f49f40c40c0ca978249134fc998274a51024f8f349427499818b624494fcbb47c07d2da47a068ead208f0f23287102cd1f2269f9e6668136a4a6640c1364bd4908f40d1d0ab827599055b321c95714d49052a8e55d0348c4bc9fa269c84d4a4a8a0bb1e6a294a0af0af2b41e62ed5347d3511f31d13032c57ad2544b303e83cb1209b15e4287914458aa2a4a3a13e10d53d1d02cc9304950d4dd31226b29360932b41370ab4955117446a1a15d53ca2a6a11b515492bc13e89865ad217642c9182cccb292a7a8a52a6619610d39c9b0c721c07b059926a09ce4d81dccb1f51309d089a8224853d1317951535016c71174a0a1a578999410b30fac784354132ca54e41335441394cd410af54cb32928e899853c7d1351662ec9b15ea8a627b85254500ad514a89762c50b1652d292a624d8a98f30a193d2b479a3648c184588214490a8aee8d923104153624b59e64340851dc56aee8d843a46388514f35254f097ad20458ad166c49e65ad1f047d975a5254c4af4fd29
private lemma k_a_22 : ClosedState 0 238 (0x42000c180000000000000000000000000, 0x1d5130010401101100000000000000000) := k 9 15 0x612624d98e22605526e10a85a2a0e69084548500f4812144bc8da226ca261494851d26c55976044d11184d904dc1bd43126348378248d20010fc248ea3c8e60d91a4ab26c05a5581ee4844536424d4f2264f91d1c4af02424295e1151751d1844082ec8d95e0af0f426d790af46d151e4b70185134c404f893104712bc44c9b4a40c29880729ea3a5a426c57857af2988f20498ba3884d91303988324c4b95e3689f812e21ace8983495e42a528a83c81e53126c26e4cc73079030e138529486953c23e94a8a38846c792dcaf48408527c4b9961265d840c8331c10b2351f0831766384999608d13ea89663982cc5dada0bb59c32d5f1fc23c1fc6393e858d21762dc1372626a89b929564c739c31d5726c048c831664f80c46124d511c42363993657a12568388164754c40a24a44903515e4c40af5256d4a469514252568af0af0b0a3a5152900fe249562bd1d525211842b40fa18c8b2dc5784d85691f2225b822cc715a2dd0b12431c4448f96e2cc550570b715eab90a84863810412157c7f26a288242af8fe34a8a424b30512bcd92941d44a421c998cb14d5246109729a06f26c43af23ca3a03512a5a46909a821c8f092bc8ea2b4794c40ea9886d047d3144c79038a3a11327c2bc0923287d27c711022a84b88983e8d24d8da9484c49b04d89f1e41840fa1953727a3cac28ea928a826c731560731c44d93e0f21368d80f51104a8920fc9b2ed13364b1
private lemma k_a_23 : ClosedState 0 238 (0x42000c080010000000000000000000000, 0x1d5130110401101100000000000000000) := k 9 17 0x645335f5354e41035e55d08da069c8f21032741154fc9f09f40d4f2bc53c4e40a523c3223e93a9c8b2292799666680ee3f99a2ec0cd1f4790aa4d829c3fa6e1ee9191623e2a60cd165494cc5249a8fe4e821c4588f1cc0fa08b1646f47457a2a0b212f4e51315e4e85e45691d1e4cd40c4440fe5993f044d0326ab4832a928a8f2115272898a52749f08889fa269c82bd0309b04f8d25793a13e40c55454954c414a9c83687927c1169184a8512a28d88f18f00c22492a29c8d0791c52308d92a5b95e20612322c08b14442d435e5531cc0ee458b34dc08da724dc7706923c8b03d254612940a2a483dc859161411bd491a422c3795e4da3a1531d40ea248ad03aa6e0572ae3b8cb25481a720b492a8e825440a8653c9b52461023d391d410e3994a0cb2945787604f88b1cc40aa614a15e4f8814dd4301dc8b12e52ade3ca620493cc1e65281bd1d5a46908e846c3142d53c988b245a7266a4213612353caf0998f2024ac613353c1fd515fca1a2a11553d3944c0fa8aa629a84549b0454792ec46c9d00ca3eab64e81f4cb4553544c46c2360e665a2aa9a3a5985281363c8daa484389723a0e21ee286839374748b2bd214a42541c49081162a99607b1549b4d49f07f079ada4d83a8288a1aaa4d8478f35b48b07709c8ee4fc095351d41363b9e613a28226e3dd3928e3a846c9b3cd4f09b03f83f94a4789b1d56d2cc29e4e8a540ccd0cb17650c0408d23b9360fe11557c9b54c1391d44dcbb615352cc23c4b8478971650344cd9
private lemma k_a_24 : ClosedState 0 238 (0x42000c080000000000000000000000000, 0x1d5130110411101100000000000000000) := k 9 17 0x8618451c51d3513508f9590bc18902e19061065385395e1452124584b82c89c92a19a4d98e55820c2044f9369081855f057c494dc8d93663820c1281dc5d12abc8d499110710709bb52e681ab08821452103e84da4245823e8d84387765d212546104da420a64f82164189b4844f90e2424a902a285046110209521c2369b93663a265d890890a8a44c21446d452264087911112111144c848d208e28224827c5121406a2a80d22a86350559044d595044911eaf8335595b48126c0832da06a260c626c4781548b1366684856151481031a262ca6a59812151579254242a78cd1e428a14308314e10ade1e6bc91627d210f2041d45484951848d2bca501448d42420c8480e22464955120c4d99a294c72ac46c23e2090207f40c9c88882047526d1b01d50360d2323e1e64cc8183d83a9360810e23da6a8d81ee9b8fe4d52323eb181a4f309c8e21a52323ea299a03ea72a881391d41dc8133439aa2388418750a883887f53c4114f2e23b99a0b22824094a9a81c43caaa0694e425e3ba7e799368983343984bd8312f334398fe28e4daa28496609f9e65988d01d4530f68888d1e426c3684989a8f624a222495510834d4750d259860c4f21a0f6a7859a124f84e469254712bc9d
private theorem closed_a : ClosedState 0 238 (0x42000c080000000000000000000000000, 0x1d5130010400000000000000000000000) :=
  (br 68 (br 108 k_a_0 (br 136 k_a_1 (br 104 k_a_2 (br 132 k_a_3 k_a_4)))) (br 72 (br 88 k_a_5 (br 104 k_a_6 (br 108 k_a_7 (br 132 (br 87 k_a_8 k_a_9) k_a_10)))) (br 80 (br 77 k_a_11 (br 82 k_a_12 (br 87 k_a_13 (br 102 k_a_14 k_a_15)))) (br 84 (br 108 k_a_16 (br 104 k_a_17 (br 132 k_a_18 (br 144 (br 102 k_a_19 k_a_20) k_a_21)))) (br 104 k_a_22 (br 88 k_a_23 k_a_24))))))

private lemma k_b_0 : ClosedState 0 238 (0x302008c080000000000100000000000000, 0x5d5130010400000000000000000000000) := k 7 13 0x4f48f92312315613157cbb1724f824a89a7615615622d1f24609f4a51354c47c2ac7312954c91a7e6384945284f5532a4bb04d8a109f9062ec2ec3d84a11320c3d8764f85083a84b9062ec0f2056f0a99361eca92e42f628a4f53f276a99569082d84fd3d2ac2ac5698e2e4d1
private lemma k_b_1 : ClosedState 0 238 (0x100000000102008c080000000000100000000000000, 0x25d5130010400000000000000000000000) := k 8 16 0x1148a89191f5557103aa720ca91a1a1660a9172668154b909d264750a9215550284850444ea8a33a0ab334994548150410e8683c97209e1e49d1450795c4ad064c932c65d8b30850689215f4a3a8a434929720852e4214ad15f2a48701362a8ba214b91cc8108d0a113a8a813e9fa8a434652652905142d9529f898828e9788734481a8a2069290d2e40ad176ac90e6383c9666a82b459a3e01f53c9ea5e0b335423e978eab885c82b49ca4a5e4310ad1722c82e42bcad1741ec599aa5484bc9c9720ea579a28182a5450b919a4682364ec97972ba8ea90855c92a4646d0d4742cc40cb913a18e2644eaaa4540ba2744caaa455ad092972132494aaa7e02bd4f4752f27281ae212f26e0755049baaa25e8e97209f494a148511
private lemma k_b_2 : ClosedState 0 238 (0x102008c080001000000100000000000000, 0x10000000025d5130010400000000000000000000000) := k 9 15 0x4bc4c52322652b1a03d4c5652ea2960af21c2ea5e11f54ccca260a094ab78a7a5290a8a09d1549488f848c8fb1aa096529441c8980acb93dcd5033891294995540cab3821cd109193913494a82868594610b3135030850250ba14a166bc89ab79294851d048442a3a34827d412b224240d1d29451416c3394a4ca7a28251c5c411b2bc9343428e558af15a81a3a23a1592948eade4f5210a98c631e1212ec65b2649a521362bc344ad44d5f08711617281831c56936898132378a50378824089a14148c13c1dc6d18e9491f2740f22286f184b30b29454a49e827ac1a3a9085d82c89791f2ec578ad59c4e5810128d265a8200cc3d0b612d2f47491aae28a1a22de90a3a4892628a0cb195290ba032a822ec5985202cd5959c072b4d5017c85554a290231af609f2643165d9aa12310758cd511b11b1211548111b1664caaa05d14c2b4431211fc49831c5507f272107644ceb8a2282bc875f46908735431c9f932a288d963475290252b193f5049caaa0f644d4527420628e4e5291a4194994f56d
private lemma k_b_3 : ClosedState 0 238 (0x102008c080000000000100000000000000, 0x10000000025d5130010401000000000000000000000) := k 9 15 0x9182e44c8da121514aa90a21a0b934490a8a328166b89320ad44c439428aa5209ca06484b904897268a3a0428b917697a8a16634417cb94a4d509d92915a55823c8308519a5597211323a4ec9f11657828452a4223663976af82745099613e1071634dc9f04ca06478f604b40c46c978e6559720ab2e4252659a231cad1212ec7f031d4128eaa9611114e406cad69b93d55427a9b91b50521022a9cb3663d4f29627a0b95549e93e15e5da6e26e8391b4a4252a7868a261292ed0d27a9782bd2f0b35c40da5c8b343405217649a6e46d21474326688599534a4909110ad0ad64c4542827b8578f2bd890a9659894868a3ab186052922aa9a6e2524740772ec57a1a4f52f0774fc32649a6e8d84f84847512f244b30598a795331d2913d4bcad44c1372bc5ca1a83ada0270d123c44c9f09f0732264781e13727c4783f88f66c31c474d16c451027d0d1fc489aa5c827e6885e03744c14d3b27caf04746a97268818d372366395a18e13d28420cb9484bb57c9b
private lemma k_b_4 : ClosedState 0 238 (0x102008c080000000008000000000000000, 0x5d5130010400000000100000000000000) := k 8 15 0x6323c1294dd1326c0fa2520990fa66ac639a6e42c27a485370b892215212d9f4bccb2ac20e9191301a28594a48d1328e4f88990b25c23644d0318e21c28a68889ade04b52159c9ba26a594727c076b38a391e4b8f60a390227c7500ea6388e9eeb1a6e0811b52f1cc04c27236852d5520475068afe07342c5052959c50494a6e01504c082b38334854b27d1305288592959d1325e4193625a10365c14718c81a924c406552498aa228e54b1626c5f4bc12954c734dc20626d2f46cab2e407a14d6d10e484638246a9a424f8ab10d07511a909420f221c0d90cac1936246106458c71742164489b21d2121a52846c870a10a56244757b4bc0a54bca0a3614712631a3a0a994717d2f48d4907910e6389b92f14154c91a425497606754557c858d22e28e82521ca2604a56754d1323a418ab2e454c42c9292926e113216a98a64d8899062acc707b844d4528e6a889a8241848c93156668c740cad
private lemma k_b_5 : ClosedState 0 238 (0x102008c080000000400000000000000000, 0x5d5130010400000008100000000000000) := k 9 19 0x23a46c46d5303ca5246d130871224182e818499142668398832069095602eb4211d4ed031eca931c124458610611f44d81846908b18e4881744926d4d12112f57c2429f844a7a8594a1122449d07d069284a905648727a6395a5d818c2986b27c18ea691f23a0f70a6355234fc27e3dd2323e9492f12525e08f12114e078675bc28a520e619d4d0bb3555109490229444c83b0e20ed2abe0bb4fc92a1641848881a4a21a94846d0309134454a5e252908cd2ac46c4ec4181c8d188195229d4717437a3a0d118eb1a525347b03294a474073205290a54759b08306523a5281e4814a428ea691d1472269481e28e0b18c6a3a3a294255bc2526889f3549b2e4142908508cd40c0a1126605534dc8982980ca9490611d5148c8e84d88b02647326c45aa29d93e08b5ec5142151d07d2945301ed1d194a70430a62ac472a417210d4e4a14a409b1225c8cd4851d1b4af01257f5142a44f59f47447c50a9a14d1aa9b89b84189f6242145495a948a283a8d54e52f07b08aa52535514ed1316f05b0562f806c8312657845492a52475370af02f9222bd5111d2a52302de91ada94a2615a0bebd894894a6e44c9b01a4d117f27250a521224c848a3ab68132418ad4a44bd1d29aa884a029248ada919215345445144dc2a5235fc3454d5ec90a521522b51d104f702951d2523491305f15e978354b905126423a3a922a882e44e9a223a488995b42bc2c8ad2a4790428ad24c1dc498de22c4e42151d1320d26ab121392c29485852f5340a113aa6a46091a727b92f4a48e9a20a4a4647d4d12f4749112929a90ada0329528e82b43907b24d4d08e9520de5095e09d264488e603da5e3dd472e55113cb3
private lemma k_b_6 : ClosedState 0 238 (0x102008c080000020000000000000000000, 0x5d5130010400000408100000000000000) := k 9 15 0x344c28f605d58c8585306312d53c2422eace8993e0d544c9104187b1741d44184088317c4b99a10224441a425580e4790c710748488843abe42c8904547910a4082998e5084a46a8ba18e3c84a48110d35421c42cc7122b18c602d8ba10d17c851944a4a490d354932a421a2488690a4e97614120421cd50b887a3dc07a6893f42c52d1b10d41d63042d293dc102908408d51d41b49f54c5302045f4bc688c704a49d93f5bd2125ea988e82168890d1d4c71eeb18e624209f4456305b0869021215ecd154d2f20e41812e318f60de4888584f8a924a4a55315d08e2524fa6e53cc71371372a6a092f434252a78368ea1524f891485132e408a248a913a1728e89f83aa1a27c990245211264f88b444af09b95e2821722bd292a407726e4ed2924a898949060a11524089157418d3f10b0b891e46c858a604ec814a56726e89894906a998e1451a4252899aa2ce8e8a511323a2c6949722bcd12b41423a8a0886828e0b902336b094d5eca5a52047a425257b2968e9ee21a0b6ac628e5c57b0951d12d23a8880a68d232b0a429154a479019411544096548474851b23a8574969025d8911e40bb4a57b2e6242b59ee11d11d5ecb984b50d5acf70568354655c481032af65282643524c791dc1e42d8264f70751e45f07e57a5e04b49cace4dd5308131cad020aa62424a53712109f25a4844153d410969a21a229690a6e53d11016d7117b36ea990d1dc2fa5e8982082951d1e425e344908821492646a8811e5514ecb3
private lemma k_b_7 : ClosedState 0 238 (0x102008c080000000000000000000000000, 0x5d5130010400020408100000000000000) := k 9 17 0xa502ac52aaa5c848c08720c55ab21c94a1062aca12ec81059ca7a2603a83b53d232ec3d9722ac25248cad0910a992e10e4e9065c831694ac6102919769f93e27627a2465281122a94a2748b12327cbb0564632441d95a2a60570e625d532b68f93b2acc7022413a44a7a639560f706c93a4f9062acb9344067214569721f4021c67274550cab0819c478872e44890aa082ec3d9721f4040c7b31c568bb554550d128a3282bd0302448960c2bc5ca460b92bd03484854745d07d0a0922a281f5451141225983e956429321262cc0ee2149309321d2f0a2ade47d390d14f431c18eb08c20514f4515614841f41945d345890578ab24d5f2160ee2143123b84749105c1bc253dc2244790e15e66a820ee1e41223b8102598c71dc3eb1a26828a7a0774bc0b318e3b87d6344d0578ab24c890d14f57b0639762ad0b03c8ba093474898ceafab20638caa38a284e98e5d83dd2327c0ca2e812c33ac230a3ab294a0da10e15f27d131ec21c5249106f2e45697615921c15a439762acc70790c48f2529666a814f4853d4742f2908990598a74852913ac280a21049d5041564f81dc5d0b34e4bb07710e214ad4a410a07b0ee498994bc4f0c721c29c5d47409097631c5d0b32b5292054503dc332cc1dc1663b8790e40441342cc7d684610b34f51d03b8853442ac2144fd7b2cc18ec18eebcab252823a2b4790478932b5132cc1e4244ad2ecd51a4a9
private lemma k_b_8 : ClosedState 0 238 (0x302000c080000000010000000000000000, 0x5d51b0010400000000000000000000000) := k 9 17 0x29454814e9488714a4f99603dc4d10656891484106529a208e1fc3c8a92420834a56708355c2c69484a4d11ccf726c0e6b3815f0855314c2764fd1326c22c833dc9f12f1132a69f87b00fc929ee3352b22c43c0f62989b4ac9f9520d95544682dab596154c28a41a2694847d5516b4ad4102842852d60c831a688a424b80fc10e959a65488881ec8b05d0f24b8854b41a6949529094e5c83c850852a424182be898d34846884a4969a22a69093625e14a909060e62824a4410a11749f59c0894848303b9a613a142909060d31a47f116b38ce0830a7a9a4a5452942924fc632a40c60449d3445149586cabe0d126c8304493a0ad2144e952a08365212560d348426c33952a486986c8915148329413a0c64d9a213f18ca93556704882749b13e9484ea2268b0e43828a508921a60e609229a7e4f852818442a5a5c84944915d1e4a148409226c569aa17b16d2934455419652a42549ee5d821c3f9761760f20a516c2990e29c4b9a695887843816cb954c07d19c4b8a50f70ec53a7614e439a61313340b90fc5b0de4d906959160ad23422c4394a07920c2149b087094b4a3c94a079294154891a4a104ac91906888a104443f25c1fca104b8a544450b0a2a6b78760aa079534a514b444a0a5a5c810c8506715aa08a52a52100fc298852e49b08a976214a1087294d12dc19c4794903b90e23d1f07700d82b21c47a7e4ad5f043a3e878ab84c4ad12129d3b155029c6344495ac69f84f854854a5a4ca264d821c7924200f00f54d2112b334b914e0a65b9161522e48f93b1ecc702a639932284c715205303c27e5c93e0bb4ac2ed3f2a4f711112b0be8f8ab829e5354155452a7e2829584ac56b2613e39a76a9815ac58e608b2dd4f48d210358be05da4227d8320c484734bcab
private lemma k_b_9 : ClosedState 0 238 (0x302000c080000000200000000000000000, 0x5d51b0010400000010000000000000000) := k 9 15 0xba09d4ac694a4484911112521ee1124d8a7028483264974ac1e444891484a51212c209b55cbaa8a1366a81293a5481a69d93f3dc1d46aafa2420495a118c69ace12d54d2121c1412a6418d34aca593f3dca513f03133434c1063c94a908d10b390e4fa2213f08f14eaba42014d3f21c9f1567ba465c818c5f04694a34434ca91dc4a49081bc790650e6908ee0b1936318d321d671292421a617514aa7aa69589f95f48c4754b3dcbb030a3a43c1564189b06a814c252aca50d53140a67b93a44855c4ec5b09b156429ee2824c4cd2e42ae4382747d1721185155729e0fa09a5caa6298178a50a7354d32a52b00f20ba2a94a2a5292241362d91105b10a5282a425234b948403f20c9b06a8ba07516c26241a567b94a055aa6299526896e14e2c652813d4b43353144494ac69f847d3f08eac605098a2e45594a0232245c96e958314a54fd5314c14925adf82aca554c252df98f56d630264c51722aca50de04498a528b9156b182456312557c14a9ea1eb9a7612123e5286f12d0a69222ed1f09893e94ac69f8e62ca0bb2945b90e2ba0a52c69fa562828e99a055a5611d38e5290eab8d98734fd2148cc7
private lemma k_b_10 : ClosedState 0 238 (0x302000c088000000000000000000000000, 0x5d51b0010400000210000000000000000) := k 8 12 0x1a40be3f94aab95f0295b754cb98295532e6af8b382952554d574ec13d2be52a424a429c27d2d03493e4c529256b1a7e0d517f22ab396f088b1e66d632a69692144c2924852301d91223430e3b865c7754c9590e22607323443aa647a3e1212564f88f09eac613118cd9142af85644f43b89b21c2eac6a4a7e09590e8fa1e5d83185947311f18c5d04d91a1f4cd0730a5011cad19a3991a14a474910fea9a425586688915f2ae5c82655f2ac0b2548ab0ab1cc2c62e8c68f82dd1f05ca3a355634ac7b
private lemma k_b_11 : ClosedState 0 238 (0x302000c080000000000000000000000000, 0x5d51b0018400000210000000000000000) := k 9 17 0x1230461d44541c4b197f4a469038865124a52b42441412942e92e2464e9060f7244ab2e448c12d44ca513d4a4f7115226b3976122123244a704bc9720cb93140d22245095a09b0ca488398659225298a07b1ee3f82224745d20c5592e2de4897203caba528b90a51427b9769084881329490a274a70910a602b94a264971211ee3f85293a4185bd632ac106438a71ecb90a5021c890fa528b918c0631dd631367b9769582e44948f976a590f11d0870f28f90f54c11d47c87aa629823e4797614a5c85c96e698988b704496e5d8cb48c16c21c7b9761760d526c5d8ad172d0830b0ab187b81f42f96e0508265b8b905096e2e5631ec11a5b97614a25c9b54c531290970870438a6448ad2dc5d9aa0298b61acb706b0a64b821c1acb7174a72e4d31570590760d62996e16e5da46958194c50ad08992b354b926c25c6595616125e3b85254516c354469225da7e12f5141962dd454740ca4bd451490479a648d5713d276baa3a2e816e2b5574ac9d82b545151215412524681a8558aa19638861010ea293d6445d5551c442a8204f53b5d4b0aa616e2aa3a0b754c47ab252a425485289581f9225584e8a9835ace3d82e81194a12f18c41ace106ab9362424790e12b13a1e4d90428d94fca591e12b242aa8378a54b43551526cf708313e0ba1424184e844c6f26c1743a8fe08d4a48e93eb38ee12d3541062ea521134fca48568a917425afa0e6ac82389106c91a5685c93612f1dc43c85274354a961c11a0ee8f92d2b418ca95dc87027454a924b4d506905b595293dcbb0098528528922e529010c5908a529aa418508f6042a525081122345503108a42906528fe042a52509761aa2ec0fc469565496e0fe1944e815a34a520870a24ea225d8ab32cd1
private lemma k_b_12 : ClosedState 0 238 (0x1102000c280000000000000000000000000, 0x25d51b0010400000000000000000000000) := k 8 13 0x9b51ca504a45521c25e4294e62825d2f05b12e9b95e08929428421c6694a6285943689d87f4e4cd0368621363fa965c85c89f05cb66199764582144d1761321022968d94223a2ba979723c820452942668878d9af60feb982369e89e91d264a50564815741253d28412c4758f04d8915752f2e47904d91622a1025294266a565980aa4f8812940ee0cc07e538209669b8ea0c51663f82bc4f4794dc2051b56c24a9ba3e529221760ae2ec05b4dc573149f09f2cc2ec8128413656c136ae8e63a816c891360f25291612f5742a829c4d8aa29555204b948423a978a50629322365096608129450821c979572645292e1470ea2641223a8a518c4b4814bc3129daae28e8394e2a24ac132a8a5e0f2335472ccb902846d4bc10e2ca979071b4b92bd03
private lemma k_b_13 : ClosedState 0 238 (0x1102000c080000020000000000000000000, 0x25d51b0210400000000000000000000000) := k 9 17 0x21e4dca10429425b81b22de07b06419720b918a3185786289b976b19134fc16f15f5549ea6e89a424f8244631760121721e98f11d15d27a9784752f46d7b01958d4bd511e41025099a26e1323b83d85c90a5b83b84e96e4740a10cc7d0ae91d69c2100c4852dd7352c091274514f40813649905d90250ab23c82049d02896e5c89e83b8965099a958205670a11b21722389d86e9b84296e9080634ac8da8e23826e3c811e3c8d29e94d5acc78ee016d8b6cc9b88e0915c4978eea8827c3a92209e214993153f2cc2629d8294a70c54f41564c82897266ac600d2538b751d0f23641d6318c1041420ea52ab214a16e96a7a3c82a22893a081144b91426696615d0048812238531255f71c1763c890b22a7ade14153d934ac09933423aac93d1242e423a24abe19aa7b0609d2ec5cad6958af94743d6320c5ac2c696ace19f2c69688d9295744f42e45293e1a52153c0913158f4fd1331c185124511022ea2ac4785bca3aea0ab4ac97acaae94d1d421d1501d4268fe31c6d0aa01555f0875ec5110f2046d0732261b22bc45444c5311ebd8b714402e09c7f35475051d5529a3a8ba3c84b8af0288ea3555f0288ea02a89e3f9aabd91204a55d22abd83aaae6a90a5c83c8bb1560931e4898ea1762acd50639760961d4af156af81e52b03c8ea2265d8ab3541aaaea5ebd93a0248616244282897b16e5c90e039abe5c8ba529a210f31c21e27ed9abe14e2e53b58c02dd4743c8d90731c13a5d8b714b2e412d5c4b903a9125b8bb63c0b70fd3729ec1a5617268ac63185c8a109914a02f88f5fd5927a6384c96e3c854462a769096618e41c0bd82312c278661ab1e42e8c6958356d98f287abe0f20ee638aeace18e27252c79242a782964f47919ab797b51d8320c8b
private lemma k_b_14 : ClosedState 0 238 (0x1102000c080080000000000000000000000, 0x25d51b0210400020000000000000000000) := k 8 15 0x8308321c3489583c94a25624220c408d203a9023c94a3f80f2958d24e9660b32040ba8f21ac7518a4188112e348154670ea4398e0b7a463a80d60a26692160c8303a99a91a5608992e4187b060c830c6959164084742092f1e46681fc978f213a66a5623e1562948b1429096618a010eb28f23a86d20ca108a99a4b81fcb3294c72e401582f20c4f55f294790b914a9082e452a4240850821d5d142314691720f25298e4482c6418439024b820cc48a2044aea3488702a8638f2ba8855741312763caba4854d1d48a94206244925c4590e529a22920a51e425e3ca564282e4ac8359062cd2b22c0b1a8e8f90614a04d20ccd02690643a5610e1e54931c99
private lemma k_b_15 : ClosedState 0 238 (0x1102000c084000000000000000000000000, 0x25d51b0210480020000000000000000000) := k 8 14 0x18e19c2be3686b0f6458931a422c8708b01f89d1940ca2846b22c9f09f93e25e819261164392209e27e8d81ec851224f84198e4c845823a308ee6382b8c70378ba1211c4348aa0931a43899a9e84382b99a9694208b0fe2e91204f92122c0f4c721c9129424c2b89d01d46d46d0301ea3645848d210651134a41ad3f2564f825d1b40c8904bc8aa368182493e5095e2420af2be36844c471471ac5393e818264cd24263857c7b0c605d0921aa3692e0da5782bc232749f09911327c2848714e639060910fa538246909221f49f03593e31c9904ac6b27cd514a45972090a6e9e92501949313e9084f4aaa423a88223649413a4f87b4bc11d1944e9260b251c4e93e28897829c49a36908ea2780de27c7d1064e84f92202794e4884893e3a88188b354529722362362089e8428914bc4f264b3
private lemma k_b_16 : ClosedState 0 238 (0x1102000c080000000000000000000000000, 0x25d51b0214480020000000000000000000) := k 9 16 0x24441d3d09d20c0d624899284c70990cd2424589191309d1423d81e44b22c8f097a062ce898639062424593e137484979565c80fa17444c4d123364b927c0c70ce32c691223a84f88a9a23e94216318c21c8b050a6e9082462e8792245098e5297604e906284c703a91e12f226818c70754849f063897a0644c9f1420478515741d2747b01d49d1326382c695a960ea9093e458132958a7a5e8184f8978ea205212acb902c824a9599a408409224e84888f0790791023a8818fa4f82ba2c8ea4e9720cd2141f45749e90a28817cb912f44c75284b301e42987d1d42a93e01f88f48425e9092b2e475028a563e9425daa209ba42334c70898639062424593e0f622c8f12f137484ab2e405d12b1346c9724f83a87d28424663881294bb0ab1322742cc13e208bf8b7b2a13ec0a5641cb913a92866a2a0ab2e44c812f1549f14225e55972929156b40af52c8983353f26e928a593b09119a81a3a5c85c8899b24c82aa128ea18e2cc5d9024eae20e618e0e65985995e6c849448c4789d5ec7f12f36428e4bc4393e25c0ae3344f09283a2893a958408754fc1b22888993e25cc72e42ca9291503f8115895952522a28813e16c832e45584390a2747528427c4e809e21cb9019d2f13c9d074752455d013ecaa4a08b11e5582765055d02f5545c5252441061f8d92049f1d427c55826e4ad5513b5d49f0972bd6f174b90a08ea0871d53d15903a88557c4fd2f27d252852154471
private lemma k_b_17 : ClosedState 0 238 (0x100000040102000c080000000100000000000000000, 0x125d51b0010400000000000000000000000) := k 9 19 0x552a426c2442a84890a548ad2ec1563f82d8a3a063284583283888a0e4a921440c1695a5c84f84b88188724c52495936548b731406f59c8731c14727c63892042097a8a4e5710c7145252a412e6383d9526685b98a0c20398c2125451141cc552b48d007a25c930611f40b4cd2dc0ce05b08c3b90e1f47b13663823e3b8c1926438499365d824a22a36125114144852ac24c4857101306e288d11945142d2bca90410870921c5b90c71a215e07e0c213caf2ac5d89b2a43c8cd5c403d89b5d45b2a405b1ec4d95207b95691a4a128548ca2881f847d7f08359d534a4b904989b22c4f83d88195e10d0f4cd07b05b0ec12543493206ce84d9aa2883d88718425249a425482bca91060318a6548c726cb901f52b22c4d83b9265b98a02ec63a3e156658c61562aa578c740c2422aa579562925d9265481265d8c7354d12440c22289589319654810ea28aa9095a2e84948b09daaa5e50313b31c08d862a095a06321431cad5d462a42028a065052b08d1729ca1a25e21ab28491b912b1ac2e8354ab246156498ba8c638922688ea2aa0c75546105052b11e668f74341243146152499
private lemma k_b_18 : ClosedState 0 238 (0x8000000040102000c080000000100000000000000000, 0x10000000125d51b0010400000000000000000000000) := k 9 18 0x5390e4ec09198a2ed492a40e25489196e869260ab31c13e118312e4584c540c40c116b099a1e48504db8e0bb92627ca5039aae578528932dc7701b86324cb1a6e09b2945ca0e1361723a8818d20bb5c468846c8529a908ba20643440c911a213615a2e89b8c510a3a8214ad1a521046d83206a4881ac2a58d614d4bc2e248ab23c8958638731044ec106ab91b5846103988f24c9185043107a41a4266b920538bb0dc39a920cd22d3b0909521525b8bb24c294334c71728183c89099a1371744c8d6141335732bd8d149027c911a2a494d4bc1211ad234dc0517152f4e5795bc094172489aa23429215e0af315454952305695213e62a7615e24c584c2971494a4a5e8189b8584714bd0d05b9563142925d48512f282cf8d6137276bc95a909ee0c52945685485286d1a43aac220638811a81a7618e9b8a5a56a082ea3a92215e0af7444e591174a53441269d90f0c992640dcb0a902ad752c29d90f67c5513b1031a4ad4853d0c089348402ac5694a2aaa62985852124d3b08daa657a5220614a28e5b8af43452c48cc7a0643571091895b1e8190d0c70c68ce548c5046c1d2e42dcc526415e668d20a94bc31c8712b334a55846105d0a90752bcb910f27a21ca534565
private lemma k_b_19 : ClosedState 0 238 (0x40102000c080000000100000000000000000, 0x810000000125d51b0010400000000000000000000000) := k 9 16 0x528af5250303c83f29427c32c3f0f67b807e528b93556f5c407b27c5785145d093294172cf87b8154f76cd450c422a0615e86ae238824c4a43095e2e45d02085cb8a2e90a9084b89b04927c01e638870731220911dc8b24c1162a89127c4d94a03aa564dc8f91610626c242248914bc9b93e5784589301c50d2424982993632ca519d0498cb5c471174a965c0772152101dc3795223414a25caf22c1ee458572ac0de96936a98344176a9a429680ee439522ac45a3e31887815c9728e48d2b01851f25a3484d31c08b154a53448300e4b09411c490a1a3449365cb70990c710e0e6244459260aa4f94a0298c22444991627caf12331e1729084c82ac7101094a2e52122c1062f9292ca3ba1a01fd2b174a53441321a28f8d21dcc72dc2ec4584bc6b0a5976314f724416e4990e0428c65d8628af24c03918cbb1261260be819ee1280530ecc515e4990e01d98a4999a5282bc5b91608fa5e4f4d108515a90aa604589a32cd101dd2f2725d82f9962ad5309089cb8a5d8ab48c6310d0a4ade2de9b93d2529082725d9aa194d124c15e2b49313d32d0317414c2bc930af2ac8d2a414a3086d0458a92e45b8264b918a2dd492ca4281bd530a620caf0d109790f2a4bb18a2dc9326d7b
private lemma k_b_20 : ClosedState 0 238 (0x40102000c088000001000000000000000000, 0x125d51b0010400000100000000000000000) := k 7 9 0x1cd3d10e24225621d4702e94a9e9155244f49b890a4627a2361ad9f0a525d4906b035ade5452110e9d8ee047a7a484a903f95a29c8309dade07f2b42b4834f4ab14f12309914aa79471e4b340c2b415625cd1172a885d82e8874f4a90a4ab21322a4873151f
private lemma k_b_21 : ClosedState 0 238 (0x40102000c080000001000000000000000000, 0x125d51b0018400000100000000000000000) := k 9 16 0x2586320c40c9313e01252358521069a924849f054523484124b99451cc0c6498839168da065382949309925c12b65c6914a32869825cd355c8f8554850caa4827d4b03b93e7ba066a9521a234c3dc116908d124c2a4d3026afa041a7a908870c53dca51a2a28ca18a05d14924c3b2a40548e21d9266882e852d072be458b885f14e06b09ecb829e9eaa652d070ec93092aee3da068d812f08c751363883dc7d1365483894a5595e06d336818418a584b89f4ac9c84fa5e819aa1d409793e818f612f276819a620c3910306312b0479a62ad032a5511a223e2426985580c5452b40f6698ab2a41ec6988d1b50312b0a8a065589b27c0b640cd50ca68afa2e829c57a06092aa21d45d023c398c62a25483593e819ee2a2909562de13203b11e5589f40c17caf3dc8b48c15e958909520b6544439a237972057a565c82e43ea3e03b8ca4982e8852e41747d0d323d490378b911ea4a42548106558a91a426c4f57324c0931c4ad0568c62ce0c695b120ba2566aaa254a3e04d8e21945d0711d4af3440172cfabe918d609c90f2a495b32a3a924f9761160fe2462bcc514a8182ac7504bc5d5447f34405d8ba294934f424cf70bb18a156315530ab24c91a920ca15123e30846c2f0d620e12a7a5583298a0de56a060554f4a89a25499601cac2628b9024c651dc2b84ed230370ca49ade0ca9e91a21e2ae9e8548b898a1720ee29c8d132a88258934f40d112c6708ea3a5e27824c1ec9b1d44683284983487615d1b04ca463998a0ae0ca4c95a14d4dc1cd1b1491211c43398a52812c752e4790aaa824940ab40c6355353c54d3d03d5252f0771260a9584ad1530154a55ec91aae909494dc16d054772922ae03b94a1fa8a328548a52ac1a10e48504291a265232e52b3dcb3
private lemma k_b_22 : ClosedState 0 238 (0x40102000c080000010000000000000000000, 0x125d51b0010400001100000000000000000) := k 9 19 0x4f4152628b951c0fe9593b01248b2e462a8e12b21ac487e7b848cb90651562bca909235814a2a4c515eb08b9334156538b31720792cc1e431ca73145ca920c726c578214c50cab080d66290e2bc592a431415ea495212b63c795c5510314639365485cd553342a42a4a39663c8434c5021c7b8b6459720628d63482692b16e31c872a42e44903483b8ea268288638eaaa99aa088213911428a9592955411a20831c411159d0819454ac4e5294341941814ac94aaa08d4ac334796a4412a411e1074ad55675490b91030e625883015212abe5442e467106a485955529a5453b04b12b554a6a6e1162a52d33441c2a5370a2a564dc2a52302ccb492322c3b8b60ea368497042106d0a485c8da9590d22c0d63f9523789590d03b89218a3f8ce0f256ae67b82bd0d12b21a09a819520ad16c10a2d809d0d1344f0a916e0d551c568b63c96610d59451d291b52f049a920a99a6959161a716c2e418ae601e4752b5372aaa983ca925981d94740d4b58440c40c1068f93b041a563585fd1f20ea3ace438528aa8c29555bc152aba3e6281162a523276aaaa215a2bc1569198e8a99a083a8e9184dd890b318aa389704ac819162cc5b0a91b40943b86d125c10840a2ac241d2b2064587715237851d0709698a5452b276b99eea08c205ca460ee419160651aa6995215202f87e579ee0d50c409b2b5711b4790b8a5204a1b4549ee06d5840b656ae23caa65984bc1f83143f12c0fc2ac5784e4f8ad2a40da3f8369a62a5410d30770f26289c95967423d610a0a560cd4553b5557105b0cd0378ba959235541fca9545030acaae4bc25e7b9294e4a2848c7b947031597135454bc514152a298a9c82a46d4a56114525236a1d53954459c2ae9b92b3dc1163a8c53354143471
private lemma k_b_23 : ClosedState 0 238 (0x40102000c180000000000000000000000000, 0x125d51b0010400011100000000000000000) := k 8 14 0x4b88f13922a13e6a85d1243683884d82693e6a821c0a65b95e4d88f1d47909b08195626c6d23410e0b721c1fc4989ea28d20872dc2dc598fe0b2639aa04196e1663f8bb3544a426c4fa8a12e2a8d23881bd6f0aa4b40b608823d3d4545d02e8438832dc3793623c4f9aa3c84985c832c9313eaf8fe2762bc082309264d80315d46906aa5e309265b8ea12e1cc3485641ac43a8a3485915440c0fe598bb5d4564aa8aa3c91a5680fa38823cad1541c4655141440fa21da908c0c721c166568d2a28aa0d23291a08d1269782ec2ec7721c4d8aa2e84bc9b07b18e2dc870359720932dc24cbb21c71024cb71764382dc5992612625c7f0b721d2f1a452c1722b44d09c8c28f8168a98ba2b55121c09ab7817456b56a893612d15713716d4b439565791a479354a903f8af98e2bc5bade16e0c49811a446aea4a4a90751253d0770fe2bd2f04196e26c26c22cb715e30818e3a88d2dc5508b0e2234a921ca5
private lemma k_b_24 : ClosedState 0 238 (0x40102000c080001000000000400000000000, 0x125d51b0110400011100000000000000000) := k 8 13 0x2e43d15a3084bcd50ca62855cc50aba7652d65125514355594ac21c12c25041154256148c50479726a8f20ad23c1f4ab23429c194b9026c49b1262826cb9354790bb0650932ec9b0652bc8514434c5582bcc522c1dc14caf26c28a5793e23e23e12623d570dc5b42e5391fc2e424d7716d03049a8e12541d3943471544153564aaa6e179215492762921494ac9693b14c4ec8d89793b54c15e31465156c19261454ac256a494b4bc9da0612f4b411e498bb66cc0a46b7832ea2a9e0699550dc81a8a172a59494ac9daa21534ac878af9530bb967624afa760c719455a5643d57026ca50af2153b0a715a95aea1072a253d6f2aa8da7a04109bafe4bc7115a29846d9324c0a2ae29da5e46cd34a521
private lemma k_b_25 : ClosedState 0 238 (0x40102000c080001000000000000000000000, 0x125d51b0110400011100000400000000000) := k 9 17 0xa2885066966176478b954428e5c82ce438429ee5c8cd50441031d070af4ad2515a013c6505a978fa21c19ccd58410ea2a8230840c870208612b5450871290425c90a908ac8334315792daa9966125095030931760974bc9d87b96549483825c3f4f5030087594b7b2ea2a5e04d3153925286825827cc505b1f48b13625d2b5842342284985d91e28a55a4a11621cc51841ac1361952b5d403f89a8687610a328c73140cb98aa3863a5243a8aa0819447a7a11623c4ecd9832b264989486511e9eb0a13b5e4208276c48a491b5ec930472dd3d12d4a545484690215511440371e4b31c40f62dc6b055a06116104853dc1fc42a5e5c82a861024c0a94e0f734c4d97231d411b431418a4a541104850930458ee13642a5640c7121c1291555905157913494ac212d08f5e411ebc89a2a84795a314611a4d5125022c3b96623c690ca3789584b0a23f8498338908b24787f1c40429a65c89b11e3888d161016cb911e51c94ac2308fa4384a4022a593b5552b20613943416c3fa56b0813695aaa4e45242924b421272b28468a494b2ed6f0a99474bca5a52b08c21663142ec12625db91c442ade0af1c529484790930690ee1bd410428591c423c3e8de21c4b07a18a2c23084f8e23f81bc690930438b21261b8aa25c71055215213dca5
private lemma k_b_26 : ClosedState 0 238 (0x40102000c080000000000000000000000000, 0x125d51b0110401011100000000000000000) := k 9 15 0x81827cf719a12805b644595040b71b43c91607e4acb304799a81ae212e48c22c4946d0f2578a890a868e20852067b929057842b4e5b86f5bd210368ce0924f89b055a0647c2705588f3dc29ccd48c510276288f24d88d0428c21457d04788554411ea88e20b7a42b6821a428e21455123412122c4194e62a4603187d2ac8b12102acb31161290a2b49b042ade09b22c710824696e1034ac1553321046d3124281046d2b5410850c2b0a8e3a829c558c212413621c6d0ab0b329c6100a64588f3dcab13b26c712140e24d816c7127c791032b4d5020c7f12e4f81085122c02e1d43e91603291623d2d2cc6102dc4d866094b30c48c24590a04f8c60844d0b60650fa458c71840c24590a4384e4949611c45c405ba5a40c5b5c56f05853b16d29484792943342e2818c613e18431c4f8f20868924f8c72345103c9030528ab40c6308d0f24fae23882143ca1a0a70a74ac96a063189d82d9035bc9498e0f21249f4845d
private lemma k_b_27 : ClosedState 0 238 (0x200102000c480000000000000000000000000, 0x4125d51b0010400000000000000000000000) := k 8 16 0x16616613a2cc62b5a2aecf8be1cc0a25f44ad952ac5d854852b3e28a4b54f2dc628ba07f0b72ac4c8be3585992d086a924b56505d91a2dd4d1150a92042b4d10a515a48ab23c827c34473234554a908b0230a287f40c276a88b64593e095aaa4b4a902455f2a23f850420aaa41c9590a14922a488a887f152be813228aa2b28620a292227c3fb2e1fa065582a4852ecb902f94a0fe5488b2dc1721520ec2e47122c9f314f705d4a94b41dd1f02a47747c0d2548469a26380cc772dcb30d103ba3e9b8b724c14a5b849aca09931d1f20d13
private lemma k_b_28 : ClosedState 0 238 (0x1200102000c080000000000000000000000000, 0x4125d51b0410400000000000000000000000) := k 9 15 0x11a115264528e20594833146912b294a105490a15d4aca50e64082c8bb05320c15e2c8830a52ed9b031ca3abe3f83898a15e0661048b176468810af18a18a2bc8b17632d9b27c4e431c53d874fc5453b5941630b64589351c18ea39392644b49fa9ea990e2620acaba508d94dc276aa93126e08d5549b9315744c49baa66885485fc9c95e14527257ad6034545594a10b936563276b781fc6c9424ed471470204d92e40b64695ea889d9529ba561634ac92851415246afe9586ca6e5c8a29769f9ee02d8730ae20aa62c606d2dccfaa60a6a8a05158d4154d4f20c61c9b8a6a9e07f20c5140cd4131c554f702bca11728a8d94dc28abf81dc63a8ab1a3ea996609dafe5ad4525a07120418ec48a91a45b48d5740892dc690a929446aa6688161163284c75054f0574b1afe5da6e86a2605d8b74b4a905ba8a5083f8c292d276a29552e4398548c507b9454b453d3f05855d6053754c16b53c9f90e0852a4f7504a50ca8a0b1e578a08b5a8a1553029b93f57cd916128a9d91a050537276ae895a1a5482285b95a01157f53cada5a54a8a12b62419418e2c9452343fabe15a26e4ed2b2dca51a521
private lemma k_b_29 : ClosedState 0 238 (0x40000200102000c080000400000000000000000000, 0x104125d51b0410400000000000000000000000) := k 7 12 0x20ccd2b4142458ab2e431cbb0cd10210d4fca2ac21726892123418e4083b81197608114e3c9662aca108b15e10e1ee45892083166ab90a6880f70cc3c966435532642a69781214c55726e57ade13721450a8e141214f75ec1132cc63aa628a55d0d16f485970638af1bc3f83b88120c0832143b8462bc8b0284c7224bb57cb7
private lemma k_b_30 : ClosedState 0 238 (0x200102000c080000400000000000000000000, 0x4000104125d51b0410400000000000000000000000) := k 9 15 0xa391b4c41522dd3109f2854524a4b42bc5c43647d1725d82490632c870a391b4c427257d315743152d1e42621632cc10a5c9a29596e13e0c24585c9666281944ad391fca93dc22c3f85384686551c16e458274a92cd2b19c102224b718a4185b84ca624e47533431c27631c9f17632a260a21c49c8838af0bb15ec68584711393456513405b085610658ee0210acb35e43903347b89a03319a5e44d0e4b30711120ee5997606f2acaf5ec20ca79130908ea1454bc2bb1a5e5531732ae47c8d0a70814ac25a4ca1ab28338a290a28a4e420d530bb13410ecd84382f154428ea5083b86895e5484ad61015d612052d2724cb1228e0f710ea28aaa92958574aa98e9caf65b84848b0912cc4841d899029d2b13e458772844ad9712b5ed0d08905383a0136442cc1d242a98aea6e488e611a24412b1644f9422448b31cc5086a8e0958c6aa90d4840cd4dc9d8029293909da8a0871353924ac480084e5470635e55d21a0fe145272c898a5e5891a42c27b89caaa4948684dc2453b514574a2a4a31a9cb1205d90ea3886a42256256b1a4a155635396b49f0525212729b8b7a8a43492a5eafab21960988990acb315e2681fcf719a4e821c8506708f21c7baaa10e868438f704d053112aa8224875143d00b8ca2240166c1720ac1529231af618e08321d2b24216619a3dd2b242968a9aaa14525ab296f43410e4482f8872645c833866887224214b90b318e50aba08321c7ba8a095a5eb2843a8e86af621a07f0871d4550c225643499152c685c93ac496e0c7011649b86cdab601c4554355951c870578b722c599ee1321d4cd09090e3dc2cc9f92b242968908871eea2824c870753350d65c19a4589300e6438a62dc8b1660931c45b80209916ea2821c535743d66c31c388b718d7b31541
private lemma k_b_31 : ClosedState 0 238 (0x200102000c080000010000000000000000000, 0x104125d51b0410400400000000000000000000) := k 8 14 0x29c7518a6381066396e0923a8852ac6c418e23cb915e2a59b04198e2158122c28e868a924c2a41fcc50959162620ce1352b27e599035148a9ee1654fcab8172b296121c0ab10646a564356b0b2a569fa8a10d2dd2d4bc17b5ad1f0368a8af68f8b1a9e598598a909f039882598934dc115584b331d3f0b913e20d0d44c1fc031234c70174712b46caa6b88af87f5242bc0814ad492846c8ad0d4056a7e4e56d2be468568fe0a82a4b301f91a578508a92dc8507d1122ac2dc578e206d2a2505150b321a9694206698e8a92d2b46c8ea09f0ee4189306912d16422a02491524b3083085164b706f04593e8695262ab215a0b92ac56abe15a2ac2e4579160ad20c2e48b1592cd6d0ceae2a891a085116a9820d132926389b82cd2f51d0d2dd4d
private lemma k_b_32 : ClosedState 0 238 (0x200102000c080000000010000000000000000, 0x104125d51b0410400410000000000000000000) := k 8 13 0x4f972083a1a6756528463422a5688510416624cad09f1165cb161420bb1269095a83826e2d6d08821968393e29e44c570b31143d04e84541c2b8023f84982a93a10d0ad5ec2b5451a4a101b47f0ab214a114e5c96e0ad0fc1b419ab0aaa2a81a5451941722dc870720371a49d214a9020ac213aaa80d620a8a316aa90d5ec2cc284448d2334b701ca261ac554cd5b41421222e4ad5445b831866aaa594a916c1723582ec5b95a2784e99a0082a83706340151490a26142345891375ec0f72ca399134fc21aaa9254dc97abe0488e69f93709d09d0412cc13cc72443e80fec39562cc2cc365b304cb95142ecb0acaa88488851632e621a09147d7105f51d2f242a28508615956d5348d
private lemma k_b_33 : ClosedState 0 238 (0x200102000c080000000000000000000000000, 0x104125d51b0410400410010000000000000000) := k 9 15 0x1721ee57819cad14e6385c85952b033892019428685c84882a17214e0aaa2818508c71550aa882b78aaab6908284a71526684f85c9427b9160af27c31ca10872b421ac08238c65497613e2b42dca10f706d28a435b10a113e0272844fade079720911341c95259815e568184ad18a3357128e3288f0ad1cc9302ac8331c275510af31413a09c71003cf7115334af0710116138e2b2ada81ade0ab13a5b84198a2897209d15ab68164150a70f766c3f3149102e457a8a229522aa6c802103015a268de1a4410d6cda8a2145545556520605510aaa96166c0aaaab02bd8454048d22aa434a90429162acb90932242cc1263680823f8d2598c728416127463b3654849912bd819a4582c9665c88685149d18ecd952c496e0a717207e489160af1441261cc318824896662822c558e210ab780d22e44110e86866aba50827caa88228a308429452aab295210323eaa821c30a06a2922b6b861134bc0ee448a15049b80751fc429665089793934597010d1a45c8fe214b308731ca10a117268b121714fc122b8a5e11f2b424525044d3f674bc9a243490a8a5d42265d83dcbb5cd65544272a292512f2721086c8470509a2358430ad89fb8e338638fa4186692122c2bc93048a4a28a6890d2421086888195720c5d82dcd124c3962451c4dd7f27234831c2dc3a9a25682a92505790e4858728466ab2af81a1185212b40caa2818434a8a568478399662ac9d3440bb15448aea1415d48513f16543451c0fa229a297921514a112f08554421a485752ca3a82ec67274b95b54d
private lemma k_b_34 : ClosedState 0 238 (0x1000102000c480000000000000000000000000, 0x24125d51b0010400000000000000000000000) := k 9 14 0x458a912f3442742cc4d95f2a4bb06d0d11a44e96e21a1523898a06334419c28a98a1e5489d044cd127428aaf9525d8554d10a91165d84184586d34c3dd634acb90379410a91c420a561729f98a21e25e8984fd511e4b32142a428a21ca914a68854825d0f3440f722cd31513449f8b65c84f821e5488b34d2b314234a88152c4aa6898aa827c5b2e4574a91e4b3068aba4541e477059a262d98e9d829a4e8d32640e2348b90a50298f64389784c50f0da38887862ae81a452a5e0f643a8a958498794fca9059a1e1452aa5d8b35ec4ac5158912b5ecb702a456b42438a2a5ea89a207103d88358d6721c11a0f23b88f2cc41a2663a3e0a927e5990d0629320a210a209520d32e45b831c8913214f1ee8991f20ec8821ca9024510264333142ce1995220b2e13210e54804f8dac8ace18e439520da214b91056d5041a413a5d8c704398e226598da41ca90568da02125c5490a10a224214072418770770fec795a06924c4b9523685765cb73452d
private lemma k_b_35 : ClosedState 0 238 (0x1000102000d080000000000010000000000000, 0x24125d51b0410400000000000000000000000) := k 7 11 0x15a8a98e0ca5789e856aa60ad294bb09f21a57abe04e8aa63813e6595a0fa08d344ad2ed5f1fc2b44e82484695a5d89e95331c2b2568ab024cad1042564e87b95ac5816c2390a18f12c8b264b30958f207110a688b32b4bb027545114af5ec04b13e598af43422659d152b412b12c5696631c9d5b49b
private lemma k_b_36 : ClosedState 0 238 (0x1000102000c180000000000010000000000000, 0x24125d51b1410400000000000000000000000) := k 7 11 0x41c5c5651941942e2c486510a38a8a1365fc24daf022a5ab68650a90479528f815ed789e08f2a45bb129d8548b74b5451070b73dc276a994544d152b40af3dc4393626e276a79472dc021daf44c4f2da56826c490da06f2a44d95a22915514a103903f8650e4958548598af4ac3282e166129ee0578534f52b174a5
private lemma k_b_37 : ClosedState 0 238 (0x1000102000c080000000100010000000000000, 0x24125d51b1510400000000000000000000000) := k 6 9 0x5b98e0579361fd5f08b2dc9d0458c26940ba1b5910b7196908aa15e2564f8b28af435252840d34ac9f06d4340da22d0d06d31cb731422cd289082eca10e22a885174a5
private lemma k_b_38 : ClosedState 0 238 (0x1000102000c080000010000010000000000000, 0x24125d51b1510400000100000000000000000) := k 7 13 0x31416e3154534c0f23dd3d0f74542dc4989b82a4432dc15e3b82a4432dc331370772dc4f44c0a916c508c24c4790d3056a264bd7b28a7baa659898843d692dc2c6a098a0a207f284c5166968628ab32c57a1a056aa60a11e47b9662d857827966a2809e5998ab4a7e050a7a3c88714f21e03c95aa990d2cc2b48344cc7
private lemma k_b_39 : ClosedState 0 238 (0x1000102000c080000000000010000000000000, 0x24125d51b1510400010100000000000000000) := k 9 18 0x3fa5623618ab18822360feb182741098a295611c42bc0281e90a27e52a6216643d2119d02f038af69593f1610a204290b0a42809b214810351447901c5a5484f729419c6742153d09fb3ab8835887584713155d02caf613e18f4ad7b60443ccb12f095abaa0895a7eb2a1a0c765c0874e4c71041370fec290a2948102cd6d16e2948548430a5a020b122e88f85d028e2ed536251f12b5959109791347d6d1c466c9789f88da9e1792b42ec56a3641d53021d712ec29d2b4bd1f15f13d21e4fd6b069a5697a760826242ec8790a0335b408a208ba56a5a9082b422ada16ec28b69470b293a428c56440c9a3edeafa17d47cb2b2216625669913674715040e25782dc052142a68d92f47c65a62a2843418c9ea568784ed7151525010e56a3e5944ac10e8f8cb2b49cada2260fe2824ac8111e568898fa275890c757ca913d0a995a15e2eada09d50498aca1529d9360ba12b174598af0ecd306991327a5b8b305496e0b7152a993b31c13cb347c2da1759105995a0ba87a429684787f32c550d309f0f249816451d0f097ac24ac3b0152750d0934fc6395213e13e86812cd34acaf04f4b291f21ea991320c0fe2bc6d18e8696e6282cc34c1704a7b89085ba1a2e85984ad5d12151410720c4fa820b826cb30ccf703dc909164187d174490378ba2427b8c2121022c4faa64185b966ae84c44fd6520c9ca1a9585985685988b4ac90aba0250150d34c7929405bb129789e069892578bb0c515e458a90f72cd2b0c50b343cb4a1a0afb22a2a7e928bf85b8a7124016d3927ec09069593b59c1069593b0128da175591e410d2cc65af61662ec102598b76042dcaf4ac8393b3dc15a2ed4f05854f1eea99660ce26e598af43513454a1
private lemma k_b_40 : ClosedState 0 238 (0x1000102000c0a0000000010000000000000000, 0x24125d51b0410400000000010000000000000) := k 5 6 0x891a25684c84e899544730498e60e61f5511c41f4a9
private lemma k_b_41 : ClosedState 0 238 (0x1000102000c080020000010000000000000000, 0x24125d51b0430400000000010000000000000) := k 8 13 0x30aa990d2621b20995ec5085ec4b3649b0a11f52b03ba2a152968d94dc2844f8990991523e85ac4687f544698e60852640de2289b8f7455a126d13019d6b155154342878bb214b90ad1cd210368852e420c6889793622a3ea260a0ace5dd5305dad60faa9a6e2ca3652f09b052aca42a567b82e08d584152c590a0b93dc4dc5acf72b28a85952f0868109422a5591650a62d86510485054b162a9361721364c8e604ca565b805915422aba434a1132698a929479
private lemma k_b_42 : ClosedState 0 238 (0x1000102000c080000000010000000000000000, 0x24125d51b0430420000000010000000000000) := k 9 17 0x4ec415042ac419ee08b1a231a9612e15221a4ad0f15a4d8ab04394a5552101c49f22cf701793629c242344d927c568e615a3181e48b04b56d26c9720d5301daa210d2a49f08504f0a927c4b4ad4840fe4fa1a4d81c49720d1304d8a75841ac45825e3caba5549b0508964b952079152ae92d11f0ca0652b4a90aaa282691f555210958a0937604a10834b50d34c2e421e8395214a1452b455972054da1514b914a54a3e10613654cb936426c1e4a52842621416352f1410f70535fd37604a102a450ada4d89b94134d2d09b08d2a25c9b286809b13ecd8360ca10eb6aa60ab365632e408526c468ee24c9d02be89a2a4d9426882be468c60d94dc7b84283ba3e3182849b20d530a98b5853604a108347cd34ac54447d7b23613ab899b02a4792429b890a364bd530d958d3f2ec23e214b913a05d8ad54c530438a5514d32a42141044392e2ac10a4d88728413610e4990a56821c17294d10350f725e504850a883dd2b53d312820f74c41e537604a10898d35ac25e4189ba1ea9a5a86823e1f97200fc5d11a4b87f2e42e4a95142265c887942428214b915214b15c44cb91523c887295212dc294282b390e043c8f90618d6721c0a95145d14511406e1142b90e52a42a984b44b5b753c22a0a11dc2faa663da11042f6a9856a7601045b504b90282cf98754cb1a5a4ecad176a789b96d13b26e27a1e4d8968105410568775ad4553c0552dd5347c8344cc7
private lemma k_b_43 : ClosedState 0 238 (0x1000102000c080000000400000000000000000, 0x24125d51b0410400000010010000000000000) := k 9 18 0x1764e9a22a41163882ec9d0412e4d113218a16c4ac2e45b9a2a284c8a943c21068a7a21aa0aaa42821a95906043c5510a90a7a29a86b4a22634ab68caaba2c22c2165a54f4c515d14708757d2b13743431d3f49410d4e426c5ca6e8982e45b8fe7ba2a16e2a40ee274429762cc5593613a2a4b90251523e82a457d9d4944556112b27ea0836b029c8085024448c22754512f4340621511bc450a50122890a059a1a4f4251255d0b190627c5749b1b5a905aca9a567b85155344c2cc54a5ec6aca508484a91a22422a4688548a9aa205ba56549a62d813629a5628a5489f284b905c8820b22b4b703caa6484d3020a1e25690aa259817269a561724f80fa2d9725998a15a29c2b54502c8f2152315891590b344d5116c5098e9d897822d9b19c0552dc25e35a8ea29252aa54829e638d144c12ea2a5e1e47d089191242688e6166284688548d1174152908f25282ec6314720c1ec2a4bb106a984187b44c8747c1122a4a5050892628226418b30d34ad5d016e9caa695829966c68da25e10e194a90830bb2a40bab293ea98278278f754cb30978ba21d3f5140493145693e09206712430b4a0558ba4f88b23ea289598a50847c528ca2aca911f12b23ea280ba368795bcc52e5212bc12647c710214451c42caaa22a04f1249b2842be9081f55f27ca504d9a243426c419ee52c27c2b87b85d8ba07808a3893e13e688fa10d1745154c0976bcd144cb902ed6721c256af96d4f40ae5d8ab0ac95a2944e8c612117443906a9827a4195a1065da266382e4bb25643410e114684a554c9f2bcd9
private lemma k_b_44 : ClosedState 0 238 (0x1000102000c080000010000000000000000000, 0x24125d51b0410400000410010000000000000) := k 8 16 0x175531cc2bc15e56aa6548b893d2622b61d75b52f1e44bcf70548ee2dc0b22383e87116726c770830565b86621e04e9b89c830ab3931655450a14b4a6a5e2780c22850f0bc1148313e3c896854a260ad13ec0a6e7baa659827cf702d2b2906a093953c51c4b5394bc1655352f0d951d0f06c92d27c0b75aca9a264bd0f4dc1ee9ba0e8682dd5f05398a2dd53016ca12bc2aa25cb909c9725b9160af194a934c13b2149b0b7514868978b28258713650d0ab454595453dc22a434270a99474f52f1e4b34ac18a4f47901655320c8703b8fa23c09c8a5042a995aa78a984f43c9b064d6b0a154c86a9e47c8344cc7
private lemma k_b_45 : ClosedState 0 238 (0x1000102000c080000000000000000000000000, 0x24125d51b0410400010410010000000000000) := k 9 16 0x2cd7b26c1a2285532f603cb707705488a27c850a91c42424355f16e44a8207f12638869428454af6959132142252d2766980ce508599361765483882b1fc450329722cc5793e08b08b3445096e06522c1c43f942698ae0b81c82caa6067176b291f2a44ac6985481fd5f18a958345211940e2549a6a981722bc610ca4582d85c83b4ac2ed212a407154d5f31d410959212a42bcd14bc450578922a45c823c7103babe15ebd9122e46c8a202687f14c338e21dca109b1526893e18a13e698ae4389c8958e207d12c12c390498960961cbae144b3063c9d96695820e458a94acd303f054b123889090d6bc5845c5550b34f42ec4d87f57c14241814d89164c54ac07e2844491604b972aa93d2a4d354c142364b30908675712c23881c4650c55d25a54a5e22810f12469a42458c708b1665c822c418b34ac4bc8f8a997722cd32846c8ae0189b228414263abe4d8658af06518ca901d942106214b3056a42106508a92bcd327c7907f0878ca4aca91c505d8c6958549a60d16bc14c17231c9b0feaf8458833152b09595269aa612b242548d14bc4502984d87f57c1c4c554c21a0ee01a388d1714959521246514e01063c892508a92bc1c43298a6993e053c8314e5b8af88910632cc554c18a3c8890790e22249f34c57174030ace438f74ac03554c6148416c54c86a263dcb307913a6382d93e13e10d21492abe0f2214077214554790caafa620ce1dc32a8228832d5f0bb2bc6106292607d31483a76282658e25485947f0b60b61fc5503ba2613614c872142cc8988718413ea982141fc4290e21a3caa6298b34ac314a70b90c21763c8388578f24f8b334ca10870fa1c418ea9823e5b8c754c5d0b317b2149d9ee9582f67b85d2a46534431ca988308b08f2e463abe08b09f1a25c8c757c7f36433
private lemma k_b_46 : ClosedState 0 238 (0x102000c480000000000000000000000000, 0x124125d51b0010400000000000000000000000) := k 9 16 0x8694a4f84984d93a68824c438ee0ba09317c1d8698ba1c4872242268680cd25236a2889824c7759c7f26c24c4389b2b4a90a482d8ab51416cb8a4a448499362625240498ab5eca947d4511f534d113e4884282046706b21ca90326a8a8a0c61ad1f151495031411ee19d0d25c04ca066992e089a063f93e41821ca90204a534d2d23e5d807bad6b6a5a2d846c5052b4348990a4d81fc4b88f90d0c423451d510fd03081a362364ac98a1a429565c8b284d13207f20c9f03dc9125c0891fd0d1dc2244893e5281229290d27ca706303888918c3592e10a53810ea08e212552c9124c21c4342893e24a44c9126ca931425c5284ac8506990a4097228a04b86e448a747c92844c03c8da4990eb091229d0d08715608921c1349734d2b2a4086a564293612621e4b8498fe5684485e4ad0e223e44c8724c559520bda1a44c83156529a25b8272818d119c9b8b296e13a14521a3495213e4e454d0f2645342dd971a65c8820fe2740ce1f44d90a1cc9901fc6308d51c2351f1a4a908d05f136a39722788d90f0b29a21322ae68a9a4353914d2364354904dada3152d1e4b3
private lemma k_b_47 : ClosedState 0 238 (0x1000000102000c080000400000000000000000000, 0x124125d51b0410400000000000000000000000) := k 7 13 0x1dc176b2a1a2ca9f80a64b89b2e45d84849f04d8665498a0699125496e12d23686881a3e113434a6ab64f589165012a1a40d1b10d13d40d130499528f82e4256c2a8a8fa42bd844c44dc55949eabe4382a48111f236598c50b493f59415e698c505495ebd8b7abeae80b6bda369ea5616640cad07f0ee0868e2339529c99a17553c29e5752b2e2c2858426259b2e0770fe59ae640d2b0b590353c314176b995b5842ed4f65d2d434f7
private lemma k_b_48 : ClosedState 0 238 (0x102000c080000400000000000000000000, 0x100124125d51b0410400000000000000000000000) := k 9 16 0x308cd145264126a393b0631122640bac49912a42261993aa28236bcaba9c8e2095a1e44c29621edea564fd2512b514a9147077152225454342641264c8d92cc43c43caba4a1664fd2d28a548c20f227e8d84385999a92843c869664fd2d0875148158404e96e59a1a4f413e2888112504296627d5d21a388a281029590a86b125c812ec4b8a0c627c1fc21a3c8fa599034ac0188fa2e816d1b22643a8a0b31f50f34c2cc0b31f52b12d572a412b2cc9b365310bb08321e168571890875242dc55ac20b7135312040d318a248794349f07b84c49e8f23dd2b02567b892a2a1a34a1e54934c1ee4284187f0335cc792dcb32840831ee1061367b857885175314ac96a1a47c27c11a266881ee69a421222dc2b4488fe1a64f9663442dc27cd305d93e03f8a669966508429a22640c52bca113206616e448599a22a820c77142264cd0b3089ac2388574bb484a90ec1fc5d8199390b7344235212a41c49099a1e42d02ed2127c2dc292b284a1651656ccc49a657c9f2844c892868434770772640ee44a42054d5d1e4b3206488e603c8a644c18c2d9a60a11324b9065b84fd2124a11a2846c99a2ba524968f25989282262888358426c69a424388694925a3c976408958548af82e15212a421661522dc17494142598ad15e6682bcd11032a45d2ad590b917609f2bc27cbb23413e5d8b90214771ee5981c9762e57b26c0570623cade2f6172225530794348108790a0fe5c8429425981d5390af184429a25b82ec04e176d2ab63dd2120640821a508912bc9f04844915a3c8f7019c9d8961134dca586666c79081334a104d8850c23c9722a611b5ed49264b334d4d
private lemma k_b_49 : ClosedState 0 238 (0x102000c080000010000000000000000000, 0x124125d51b0410400400000000000000000000) := k 8 13 0x56886903684000826c3105ab08da50a1a9c857821e969391b4a11b2b28508a902049b2845496610d2cc57a5604d881434b351c85039a3e0a72850d3145ec1a681b2e0ad40c59ad61660af4ac98a06a2814f2b6cb96d51c9ca5a09f82844e8927b966b282bca940d2b4342cc2cc2125a1472928d82cca905784f34d035149689a8f808f95a22a06a28a2a1a25a4353944d4105ba1a00fe275652dd0f4348104d8d313415a2e57121e1222a68783aa722082b45cae243c4f44c21a11a2846caca3a8435650274210d95cd6543c851e47b96604eae289811a869492cd0f27d4d
private lemma k_b_50 : ClosedState 0 238 (0x102000c080000000000000000000000000, 0x124125d51b0410400410000000000000000000) := k 9 15 0x10a292508508959131b57d01d57b46c89aca16d2ce1c8d908f88fa56599031d415e2845ca1a01c89e489666284282748f91b24c5cca496e2885b9672b638acaae8284b31030b35f51b23e1520b3244c511b23ea38720ad2a42a4bb0509220ee5496615e2ccc524c2ca50823644d7319c6d033a56548b32dd451512ba12b2cc81a3644d3d0488a12cc4f8568434d1166cd97617b46c87a8e13b1a2598a0ada07934451ca14343453d1d415ab8889a1a1662dd210890448c25680bb17589024a094213e344b91143648f82cc4fb365d89ba1e4286883901f8ad13a488245732ec57926174655145445688909f10d2cca105b9665ca4a1665d43185d0a10a12ec5792613a04f284b31a25bacaa6843c8506543448468868b4251c08268834d1b21e8686ca425d82845ca1a344b704dd131ee20966a285c82b847d2156d510869422e4b74943346990d10d0aeb32cd97617221a0d4a904349b14e5c84d8872847510d12d47c142316bda1a9590ab2829a0a8820f71045344f23428e655611b444c9090d0a89a6121104b34ac0a91668d84ea1a20a8e4285d81934ad1f2deb699d046ad623ea38825c804420aa2568ca15204bad68184b9a65c85acad1765b8cb0bb0851662ed2b16f07b9722ec8d2cab584356711f21a5c8b351c0b926c8d2dc411154550481
private theorem closed_b : ClosedState 0 238 (0x102000c080000000000000000000000000, 0x5d5130010400000000000000000000000) :=
  (br 115 (br 56 (br 133 k_b_0 (br 168 k_b_1 (br 84 k_b_2 k_b_3))) (br 63 k_b_4 (br 70 k_b_5 (br 77 k_b_6 k_b_7)))) (br 133 (br 64 k_b_8 (br 69 k_b_9 (br 99 k_b_10 k_b_11))) (br 136 (br 105 k_b_12 (br 77 k_b_13 (br 91 k_b_14 (br 98 k_b_15 k_b_16)))) (br 142 (br 68 (br 168 k_b_17 (br 175 k_b_18 k_b_19)) (br 72 (br 99 k_b_20 k_b_21) (br 76 k_b_22 (br 104 k_b_23 (br 84 (br 46 k_b_24 k_b_25) k_b_26))))) (br 145 (br 106 k_b_27 (br 148 k_b_28 (br 82 (br 166 k_b_29 k_b_30) (br 76 k_b_31 (br 64 k_b_32 k_b_33))))) (br 148 (br 106 k_b_34 (br 52 (br 108 k_b_35 (br 104 k_b_36 (br 68 k_b_37 (br 76 k_b_38 k_b_39)))) (br 64 (br 101 k_b_40 (br 89 k_b_41 k_b_42)) (br 70 k_b_43 (br 76 k_b_44 k_b_45))))) (br 106 k_b_46 (br 82 (br 160 k_b_47 k_b_48) (br 76 k_b_49 k_b_50)))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro c hcent he0 he1 he2 he3 he4 he5 he6 hdisj havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  rcases hdisj with hA | ⟨hA, hB⟩
  · refine use_word [(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (94, false), (100, false), (103, true), (116, false), (120, false), (122, false), (128, false), (130, true)] closed_a (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), he0, he1, he2, he3, he4, he5, he6, hA]
  · refine use_word [(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (94, false), (100, false), (103, true), (116, false), (120, false), (122, false), (128, false), (130, false), (132, true)] closed_b (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), he0, he1, he2, he3, he4, he5, he6, hA, hB]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H3.result
