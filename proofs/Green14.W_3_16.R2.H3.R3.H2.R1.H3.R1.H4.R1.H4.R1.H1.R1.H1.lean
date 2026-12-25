import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H4.R1.H4.R1.H1.R1.H1` (i=3, w=3, fixed=[(94, False), (100, True)], or=(114,116)).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1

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

private lemma k_a_0 : ClosedState 0 238 (0x10200cc010008000000000000000000000, 0xd0030000400000000000000000000000) := k 6 11 0x929272742340ca468a94ec2a52f09193223493011c4d9a2ae93a948949271270a348c24a49c9b0e29d84ca523a891926129234a74544a40d6bd8b604e85354407120c874f52f1234dd4505088e91aa8929484bb
private lemma k_a_1 : ClosedState 0 238 (0x10200cc010001000000000000000000000, 0xd0030000408000000000000000000000) := k 8 15 0x4a449c8114314647822ccb1468f81061a545132918294cb16e8f92924c4bc4f43353925ea384c89508d886a0e6846508d08d1ec3c99a0a3204910faa389ea168e8216408791941462e90e10e07f184791f52907d0408821649901948b0f6b18489462ea3e53821d290710278e22159f07105327aa284a020ab643a1a1d8a0846cc494126c658ba23421c7d204236049d7b21ac1a3a46c63024d3d1e442ca34a49b0fa3297622603390e44d395144e446c21c89a722654509420411f17c3294e32c1e49f4e427c851fc9d
private lemma k_a_2 : ClosedState 0 238 (0x10200cc010080000000000000000000000, 0xd0030000409000000000000000000000) := k 8 13 0xba2162f8468824c8104831260750fe8a90b28c1049d25446c858858ee12a1464ea7a5381161dc8d4a4063254509760f2242b794e8d83a88512109345416c3c8ea4a83589d8ce9614a40923450902276252a18a192501291619d151d4242a28236a090b1d495075284bb31c049902318668c2af82b2749b014c411365d85089914e8f81848113a85822c63808cbb1264f8a71324689d4a47d05d88525421620c3f063a7a1268a90b2549b03a87d024c250aa4a853d2313c672ec1ac7f2842541ac4a9420c64093a3480d6284810a70fe4c88528c1672aea194542c5390614618e14e1ec418f20d642a160631ec9d26cb9
private lemma k_a_3 : ClosedState 0 238 (0x10200cc010000000000000000000000000, 0xd0030000489000000000000000000000) := k 9 19 0x204a18e61024f81256ed5f0534dc93a5212950c2a240a7e858358a351c9b04905190212142c8da8a4d89090e538838a8a460b89535d4b38e201ea824755f151534490a8876198e607259c690388723e8236348714f49b89b93104917b2ce38a7a24ea8a8205f13e3189351c27a9092742c9b0408ba14d09c11b5354123a3f90b124049504908820731fc249023194e2824542051d15115127a90826e24abe8e84755f4547328c9510b12307151c85b062161611c426c85a42c18460871c418e1cd3d12142c9b0988ba087164228e24189884347510e3892aa0841811b125894f47329ca50730328691242c88204b0be1a49b007a1e56912451a963189491a4082481b83589232d451849d09511b4bc4850b09ea4249c1021a49514aa08b3a5e51c3f1252b654424e3888550449d0b09551c494908498d2121504859360fe52b062824542a2585894940e65190aca8ea0d22941274f4348a51fc4f49b50420c3983994a97847c6914a91a9a509760f610647849c554a1a4214311d1342c9b02863f8209369493a07931c3f8378b3a8a23e9f84756129ecd84ed4527ec28a208e1911ac4e8de2962ae51cc723c09c7f50d0b28c15f50ca0a42008e4088328c3fa5249407328c41a868eace51c6b12324a0fe07f1943e846151144070438ca1b4a31069493a4f89083fa5247c4dca381041952f4a48f8fe09d6140ea205611050b28c19414694820465544858fe3d83f81293f16f51c948c60910242948e62e86528d432049b29c41c4184e49ba3a13e9184dd2502054342d2923eb3813747492a864d88760ca30519021f411b4a4a08c643a960c61d408528c11d18d4326c4f9022855100fea19371e4429360fa4f81d48107651a522528fa420509022be278fe08728c14ca11c52f2ecb9
private lemma k_a_4 : ClosedState 0 238 (0x10040200cc010000000000000000000000000, 0x10d0030000400000000000000000000000) := k 8 16 0x9391312604dcaf57c8904f90662b0608d4dc98ade26e4c58d062a9a0a995e2953906ab883babe0a195e6280ea418872bc52a9e18a8e92760c1426292716ec6854caf5bd2f0af0ba1429c813e4898aa6a8213f24e05a4ab912aca8612250d4107514e95a4a06d0ea4887d11d2b22e8a2a4aba9720959274749b00849f102318752e4bb16e0a7624a542c1272544693605d48ca095e1362e25797629d150b09361468e81d818926004432ace9ca260534e53726c9395e29c0fa44d6715912b12b25e10ac20492bc0864d8a70fc35a72cf829c29c49584812345643c82ec2aab2408c2821c9b13e0aaace5c5b515416701d592aa3591217d6047d4e459d4d2e529
private lemma k_a_5 : ClosedState 0 238 (0x40200cc010000000000000000000000000, 0x10010d0030000400000000000000000000000) := k 9 15 0x12b2851554c22646cc501ed834ac939ee978514b920e0cd5151b06349c8aa8e20e4bc388d111b24e0af6f55f0939135e449da11c4f74742ec3152b24a18a0833dd2b22aa789185387ba5648d452941393152b24a07625e33851c9b4949181b4c50f7216c2a56a289f90302dc833dc314874ad4f2e412526c3ccb7152a289585c8b751ca70106548af29c53cb74acf70a715e8a99a04d29c26cbb01dd634dc28a52cc54acf70245255150b4754101527b8a1a8e97a3a0f72ec4bcaf49c2bd2511d04f8af2a452a4e25e2bd250295610af1524da4e494152b0a5ec8846cb91152bc52ae213f23a939236049102ed2f28e9385780d0c08620c2069762652303cc3bae66294721692866a2a50856466a464bc92a82a48474a90959365c88d850a4a2469381c93903f895535270754fd472ec0b7284528a946c0a958468a364ad2f12751c32a5b4226bcabe548b7474f70a70a39365b82dca39e6504a10a7245154c42742645c8578a75ec5b057bb21432bc43b3a3682dd4f07995353caf14f0c1ac2bda3a14629e5c82e4d1475370d1035a86314af1528980fd69068a9e5ca569c89b867c711430fe40ac213627c548b705b2bcd12629384c4af08308713e274bb1465c8938938216b08d152cb3b3a1e9369f84d826e51abe49caf12715e5b8a745529
private lemma k_a_6 : ClosedState 0 238 (0x400200cc010000000000000000000000000, 0x50d0030000400000000000000000000000) := k 9 17 0x8d01245d12a4c8fe244234254a99222753b26c0ba8e81ec7f33431c54427d27262488cd284c10afa060551b40d6488a74848b07111a51822648c8924c538994a41811544e51d23429e9c8ca91d154891320991ec51862812936b784584898ac2862848a6a13e2647b14604a4db8612923a448990f53719433418a428890f323521024a5089f14d210942244c8b617331408d14ca14d46d08d0650a12244c88d1ec5d41c5690a74848b004d13146909369b810448c9307128c5391213609b67c552ba4685443f265291cc048a7649c7b10a6284d5492524680dc4526c9d0799254a45441331d49310646889936a980d65bc511c40863a9364591e578b192700bd3b1cc095370310921748f244122272899271544844a42043885a0e2319360c98a64d8892445d08998a2246d13a45811e3989b44c930478ae14211e90857c5311e274f31cc26626689b662a611e9990357c9313901121d4131cc30a4216c450488ca4f8479164d95e06694226d6f019a9caa223ea0866a8e42d6f23c3345788f85bd4129266857d6f4c4251351453704e4d14ec91847868ae23981dd3b2264d86048d02a8e20e24daa24d4af4a4a307300f0ac8baa992926c08b1fc9101253b0a357cb6ade24c9b4c40e63187702e88f1cc8b1260b193109428a6e5199a5396212927c4e851a3a12b2545082048912123431c9b92a8e80fc4f48331c13a7988319d2726c2744a426c4ad5326e398498ae2754f0a14c44dd1d2bcbb046a3613b5049d031a3614122c990908ea0168ea9da6e5189d25402d1c4a09492645190608e1d4408930a0a6e4ac951422561469b91b33422c04aa98c60909169489d3cc1714c494ade0b38d614d6f03cac9469d831831c9528c49a3a1e60f34a55949c9b06b0a11329b84d80c2418c52341d4b1132948ca14226c9d2bcb7
private lemma k_a_7 : ClosedState 0 238 (0x10008200cc010000000000000000000000000, 0x450d0030000400000000000000000000000) := k 7 10 0x1396649b97628d3504cca08c6858a8a6a246a6ab209ba7a48c18a9993d4d54f2bc0fe858438b6af629e56535018d612050b2c42569296d0519629a94e16248caf3342e42c24097617609b46cc54f40fc5049e8504b960c6342d1d
private lemma k_a_8 : ClosedState 0 238 (0x12000200cc010000000000000000000000000, 0x458d0030000400000000000000000000000) := k 6 11 0x1ee309760a1184204314833dc9497214e668c494d11f0a11629ea6a48c5145b85c9ee97a62044a9a4dcbb0bb16e040a8652cbb16eafa522e60bbacea1a52098aeea69414cc2824aa7a53826e9e8f72ec5c94a8e913
private lemma k_a_9 : ClosedState 0 238 (0x10020200cc010000000000000000000000000, 0x2458d0030000400000000000000000000000) := k 9 18 0xa71e657c0a240aae1694cc95853826c62db50a094ecf8aa05d694be902318959410fd5f2ae5c8182af957584a082a64096229c9b0b8ad22be0a718c3984d8f359c5bd57225590abae2b09492e53b09d9021762824ec9f2e42e63998e938408a193e0122af93eaca760551024495150cb90a194260a26052432afa468b926c52805d494b891a2e49b0af87e144a1029d7304ca56345f41222a97d2340924a832afa1592e413e5c8a32444a8ba0bb5f4b891a088564550595f4172488ba12823448936284615441725d89131411a3045d05c8c1175434a54501fd614cc9584acbb13e28c20ca70fc146a782e49f49c2565d8584b927c4cca7146af8c60e60a7146b090213e29416f14c9f16e4d8a19465c8b382864d8a19465c91263a762b215167415963d9d17460ace57c30a26cb904ec136048f71acb90b918a3dca76745d09f3057f0bb0bb1724f807ab3a865381cc8d0652e4a35852947453c4cc3cc2ae4fd711e6d5879a664a5430b944d6103cd4312953d6108432e6ad6d07564413f6ac9992950c1ac58a26b0892113276b38ab96149c8fa4a9a8564a2972026ac25ca2608304494627c630a73ccb905c90a94828c4d972638aa0850c60a707b27c631e61486f2e407d2e45b93e294c70199722660a718c010a48f5cc16e7989102e8b88c603e8aab0a5214679ab20a34a431a9e0ac9296745d514b90318b72e40d60fe44972518224224b928cb13342444f831ca303f27cb944c8155427c284c109514225218e5cd1d2ec53844c23d6d0b4b126c182398c73340a24ec732953d
private lemma k_a_10 : ClosedState 0 238 (0x10000200cc010000000000000000000000000, 0x2478d0030000400000000000000000000000) := k 8 15 0x1944793649c11a94926052a6a2a8398a282845553c44b3e08b4ed73234f709b08503d88248c26e3da765081786b26c498e600a59d30a46853529215a91123282524488d24c488ae6295e13e2764a4a309194618726c5455529a9491f2241ac5447b01893e2440fa2249f1423d84483592927c9b2bcc52e40e611824d3508b48c91054c2b942224479162860f314d512524d8479265784488f03a89123c09cb94d41421225ca6a2a84483291e4682bc2f0d64d94658832c6391a1ee1260f67b91a578224af2c4c1
private lemma k_a_11 : ClosedState 0 238 (0x4000200cc010000000000000000000000000, 0x10450d0030000400000000000000000000000) := k 9 17 0x1843895e2ce18cb90af152498c54a49882f65782bc638d65ca5202ce5bc892bc548aa949263153900652a53318a9c8264af15294926a285497f29a1512c2b39354e4989ee0524a18fa334831165b81166296e27212aa381122fa969481049892a0c244a7a5d9360f712623c9102545d2d24d81263f87628a2490e5d82927b8fa5b9520fe1722dd8d0a1ac240822445a56494c105ba7a256152949471f42242644499a0c6ac63f846a8ab08c20c63dc915242242644499a03f8f221c1f443b3e0bb1f45cb66b08c29c809318d476dc32c58caf840ac23188b5ec0c6a3a56a089a92b4c4a702be30a720610e21fa824c4bb07b9262be0f721c492eca92951b08f063504948a485ca52a884f54155c1cca384ac3153c0b38450543f2e429c914948f81744682646b5846105842b8465c8a914a4883e982a482e4609021f42ee0f56715153d434a54505b8c1ab20c091632c995ec9aa820c10a93dd612ae13e92a9217b5852949c2e45489e8b1a86a081136356109f4947d03face1062ecb0925204b94a53342c262408b914a1412968d82651b51c9984883d89b1fcb901227b84daa2a2848a36a498a1526094e043a6240844c4387f1c4143265471ee539725184c88d05049111a7b87b9393146508710629c6297257a0605da569e89e89e94ea48548c104d8fe07d1fca9182a388d8614bda6e46d472a25d8a084397230a9b98a0a32e51f4e4026c51972a494151ca740d07
private lemma k_a_12 : ClosedState 0 238 (0x200cc010000000000000000000000000, 0x14450d0030000400000000000000000000000) := k 8 17 0x43826cb714729ccd147079a8ea4826c675052709314e26c27e4d89305d29c5b9623353104695e13a5c824c5182c49f126cf8aa1624081463dae21456e40bdab65cb0ace1260e251a5e9991b02748331c224a3030a5548913a9484498ab39272bc0b9808ac2b3927114af13e5881264495e2c4c14e413e58a628985181fc812e42a2062b8972b3828d6704887d5c55952414e4d85197209b146102a8972b383ea3e16e03282a519721c505a4e85d335410b702e9465ca92a2851cde97b26aac82c49b122a4a4e8589c84fcaf0af098aa2589469191b40c1629c88590303f8aa0fe21c791472243ea725c809122409d2a6ca9221f5354cc9fa9215e3341ec4d9721cd394ed07
private lemma k_a_13 : ClosedState 0 238 (0x42204c010000000000000000000000000, 0xd00b0000400000000000000000000000) := k 9 18 0x4a4ab8a290b1fc4984e51508f136908cd9292c29882c298a7e1429ca2608e1364385081c4cd1a22255b1dd3b2c4274979231234548684555126a11553ca2aee026c3eaca22838a5eb38ce23e05324c47c8f03d9de44b0e23ebb90e28a15c286c1a460f68f836a2a93a521122c41cc15c45116a182a8534ab91224cef47c86a422520f607727a3d8733bc4d93a16123c4d9621220fa11ec390e49a620d2065136b38ce15c12121a948a2a3e7791206691e7789b2c5492bc14919c93090a6613348c8a92212652a6207f4cc2c419d0b4844cc85a2a0a2926a492146ccd13113155c24698813658a864dd2109d4e4a149c49c9984f450c2a8ae4cd272ae9182865ad2949d15129434af2ac10b23e4492948447c9090d2bc47c4cc4cd2123eab83bc7d0a923caf086a664da622ca09d55c770a69628f84556508aaae3b88d90b2849b04d826c4512922d430854c52112947c13aa2a4657847c3913110b2ad5729527135015cef136ab88fa6e0ef0a9136abaa247c26d3d4fc5149e95149c155154c43bc15e4d826d573bd3d04c49d55d5122a9c83bc2f6b298149caf02245d5148da3e94a265d80c23b9761492428f90d2bc1cc2a4771331491291952109b454af14a9d80ca588194d493699a422ae51c55c94a768a8909450674f51f4c44541371425d8b11dc5791f4842a42869095e13d2251f4a40a195e94a429ca4e5382a48b06513a14f4a50b24215529e858b149c071454b14c49b09308fa624e8a904cd1b2c4859361322a48333412323eb28fa0fa09308f8fa2149d4c4a4aca228b12bcb7
private lemma k_a_14 : ClosedState 0 238 (0x402204c010000000000000000000000000, 0x4d00b0000400000000000000000000000) := k 9 14 0x1212ec1365d8a74c4668628a5098821d2f4e51302d294bb0cd2dc294a755c2724c51514f4a414350421c9fa528a844a420c52ed4548c594242ad97627e485294bc24697931048d312824e99a2caa2a662522523385d862898976c390e0772ec9888aa42aba26578918b919a08da2a4cd5305da264cd2f08a972a3a720ac98a5182bcc511528c24a9c915564b903f83093a558af335410aca2a09b0da8a90b19a5c842cbb44d2116512104a8ae13944c90ada5055b28e5d81c565066aca565532828a84bd970a3a664552b29d312840998caa0a46484176135491334a48aa9e042cbb485452942ac5485d94a25e5789991b26d310a093f48c87813215d4709b12aa096e16e3ba660b74850b3340ee548b28368ee12f4e494ace1214e498aae5d84a4978ce0aeab95e8992609d4542665499a2e40573345292611b26c25448c958fe668b94540672845ca825250b2ac2726686692609c9314ac99aa65051504951328424a97a82524c52bc69
private lemma k_a_15 : ClosedState 0 238 (0x4002204c010000000000000000000000000, 0x44d00b0000400000000000000000000000) := k 9 16 0x1cc498438348852e49d02c54f22c093605131cca111b14f27e21c3ba2625246d270b294921408a22d27284b926c13a13a6291620c266a991b04288b5641322d84686530442a5224a4e494898aea4f49d4ec1212143ba5246d2726c1164e85884e49893a4987726c07546c9920ccd03345b13a4580651e53b042d292a69d8b64589d12110e429365c96e08910a10a106214450da123042588bb22ca10458a64883a9325c81481b84949b172588875049893a12126c4c8b3811299936274b1226a793f4a409aa9e948ee02988911c4d9722752723caf013c1d1fc4a4ac8aba6646c9b04845d12a428a1044837aae428a1244362c584a89d214504be91b2848749c0d61d4a1048d591d40d613d592629090a5c862c998a7a3614f5050b24c1fc14f19c2ba828581844526ca13344d41065ba6616e91862d4904dafa62d4102ea8664d2926a9395e5585789d96e0cd2dd410af05a0af335415f402dae25ba7626210e0713144196ea795e0b38eea7a269486685b95e558588af10a262c484a498a9e2524daca013c6554428e3688789e6290e10630a3296ead8858284752dcab2e410f4a49190e12323e23e9c835a92588ac9724c54723ca307702747357c8f95e1622ac2443b9362bd310831421dc0fc2ac4e9421dc8712926c0f44e95e9384ec9887e2421276743d2b6578a12e4a7
private lemma k_a_16 : ClosedState 0 238 (0x2204c010000000000000000000000000, 0x444d00b0000400000000000000000000000) := k 9 17 0x2760ab245490b9a3e0315553b047922a492951414e0a73bc1e4aea4e4d8276bea8e5ca929989e80448ca1748f1a4b10cd24c116588932dc26c5c97629d4906690e13a2a4650939222e4a701fd2721cbb47d1b151272093152948105734c51f04fca2b0e43854d6724e9c821cef043a3ea2a52578b38a280ca2258747d3921ca344c2924d844cb92620a923c334b9262a494617323e9892929d0f003c8d2c411e8f8234ef07b13b3bc93a3e4484783d9121263683991f2520478ea1cd512524587753411e8fa4a4f4b12bc2c4142ab89f95756c0a35149fa9a4d51f2524685784785c9422940ee578a52c54d26a7789395715326a9e92926cbb0cd0cd19c6241252e644a92428929429381895241955749c9b055d5f26c52a2609b0a115626c6f11e939725d82ee2f9722ec155584b11dca30469764ec2c42c5272442aca50a12e4a70ab16211f28c5097215624ec89365ba1609b93644842d3d0978735454d2c412648898927127262a684dd27494b117253810e5c94605e292858c994e4d8669265ba1e23e0932ec5594a33426a21cbb0104a51725091f29c26cb74c43bd1346d21
private lemma k_a_17 : ClosedState 0 238 (0x800042004c010000800000000000000000000, 0xd20b0000400000000000000000000000) := k 7 13 0x2a50b091084a162ed572ca5088489e9822dd1f15e0f62c43a427d551163b89f8424ab09cb4a458bb56c15531074a169e942156304cb02a92f21caf1cc2dc8588390b54432e6089ba3a41d39097aaa0670c56d097aaa5350d4842dc55a62057912bf80fad491297a529985ec6303b08920e2a8209de5080e650a5e4ec9f05b2dd43
private lemma k_a_18 : ClosedState 0 238 (0x20042004c010000800000000000000000000, 0x80000d20b0000400000000000000000000000) := k 6 9 0x9b2ac63847d492426682dc0f049abe3d85b8ae848558614838be1824d81323c99a22cb706512a549260b15ec7b92f40d1d
private lemma k_a_19 : ClosedState 0 238 (0x4042004c010000800000000000000000000, 0x82000d20b0000400000000000000000000000) := k 8 13 0x1561d2608748245491944ea6a2924dd210175951541022eab202eb2a2a82045d565851376a52926c13d50c630831fc18e12a2445b1269d8122608b154d030cba069b9360209369d95e98813b41c818615492d2909129c852494aa24c80b64d8af2241dc8188715e4c84c4ab18e2bc9117422c28db1019cc71dc8189326c4392a10b244578da8e816d4fc9baa2554c10891350ba1a84e86d2654909903ca3a4cc9aa760af22450ab29c83f8770b113a4da6266848850cab1034ec26d374c49482dd5747d09
private lemma k_a_20 : ClosedState 0 238 (0x42004c010000800000000000000000000, 0x82400d20b0000400000000000000000000000) := k 9 16 0x2665153b26c1740da5446103bac21093a026caf18eb08c219640932097a7252c612950921a0b99ee0671965d8c742c9b94a0a1112558b102ad3f0518eeafa924dc9b0891622924dc732bd3b0f701622ac293dc9115e978398156488af584f74ec1dc2bcd497326d334c45b427e39a76262112284c1089023cb125e54d6d2b2bea9a998a894513b0c716e2c435042b085d42ccd02847f2a2978a1831d5b4ec1220d5614fd0b25284a4203d98e52806214260ada0ca9da420931953133415231c5d12961448425ea29215cc770548b721c52a7a8480ca54a5e21c04481d23c4c9de2a55325e4995e8f89e89797d10b2ca0ca4c89e99d295611841322c2e29bd4f48f9221494ec0dab0a7a4dce90c14a42a69e828c9351c51c162438a54f4988a3a1a9780338864995631d472529d8949474dd391510824ec8583085492215118448a76099122b0a169e8a889147c0f226448ac29ba120894bc1495ad2f0814ecb105155f50c07f584a2a862c2a4a5e0cb15eb0811210ac2a4a6e94857c55d434ed0b48425e4e44b08f9622bc549260ef4ec14951427ab39072ad3b1492629791f24d73060a7603d95e2ad3b0b147cef04886e548658fea985481322a53b03b87697b46438af28cf7055a8e0868ab55c2ad5151c8fa621560a8922559de03e8f627c652a52f0a38558b13bd61022cab1622a4f728ea4827255a8ea1a768184849491220436847d690a198226e58a721512440f22d24885a588a54c42ae4dc9b10d1dd2113b4a5b90770792c45341369e90d26e9c9291d2448a684ec5580b24c4fa622ce749221212245d47d2944d08fad227a9c84d93d4c415e2e87d4a5654cd1d
private lemma k_a_21 : ClosedState 0 238 (0x42004c110001000000000000000000000, 0xd20b0000400800000000000000000000) := k 8 14 0x514af48c8d91d024ec4a464748f0bb23a5582e84d85d0935e43943531011310c495a47d05147b2945545a42eaca3e86509f09b1ac1ee3587f0241ee3d94a17424c656747110b23644c56449d5d2fae2844d330654fdb12143dc0a318d1f1ee3f8518251d91644286524c994a411d5bc12291aa647851481a4649cab07d1312141314a424d452bc0fea292232832d2704910a9880611f44290e24d232bc8f04892723a248992adb1024465474126a2a26baaa225213d13d4a50b1fc0e28f80ec3290a9492628a31232c578ba2524f4852ed09
private lemma k_a_22 : ClosedState 0 238 (0x42004c010001000000000000000000000, 0xd20b0100400800000000000000000000) := k 9 17 0xbe93a9d801055d0e47d0d24e94286827a5095613749ca295e0509562dd57051ab64dd3316266819a4796252a460a149c06b0d25095666a3625e0349429e93a2a22a2979532ec26c4a9628983dc71006b0267421c342a38c0a7a4d81291ebc9620ab5e55147413d3dca39262dc4fc93ad62a224c5185a5572a27b84ea8a9784789d8a6bf82a65789123c4a824c4ea660af156a99ee13523cb114c40c0924ea8a09f24452b2e3b82ee97a8a15724c4ea662c54f01942ea8a16caf0254291eca5028429624914f52304795e28c0ca4f84790e5d83222782bc8755c1a47b4e410354d651376b4852745141062ed5312f0bb5bc7755c9344c4bcbf8bd85449eae6a9aae13d54d4b050cba956bd85644daaea9a660f708f59422647a7aa9855cab5ed3909f0f70a99365895681a3a0c12ca1c8ba9130924e813aabae60394753307756cbb0b28720a11fc5da4e7ba1a9881564d850d0723cb104c491162ab8b28b14e428e55aa27b81f42ad2f3dd0309da16a28b982c48707b9452ac23c9f2451d01b97628a9e84c49d04285b20c9316299854d3107d4ecf72bc2745d89109b91e5894a099aa610754c4cd8b2ac5b9ee0690f29c96266a4626e27a2162e8579324784c4852751f04cc4e4b12accd05585b2c51d46d4902e88513c09e0e855893194af09f27a52826632809e96e12926328e22624e95e294830498e20d62745d95e65820413a1847b116cb8ee0871fd4f1f460421627485126b282bc930af146898a1a169d858a924da5208728c65848d4511d24e9e852a5285828d631670a313e3b83e96e858d614325e918a8a3a26206706247a7a0b720c578e227a4ca3e07121432a524982880d21891e15e24c654c41f44c4852840444a45d204bb08981453d215570285395142505babe2364a5390512647f27509
private lemma k_a_23 : ClosedState 0 238 (0x1000042004c010002000000000000000000000, 0xd20b0000401800000000000000000000) := k 7 12 0x4c8ea2749b0650fa1bc8908107d2742163f9820fa44aca0c24c406b1f4894742763094aa484c4a507f08a01890a22d7b46c85a3a07d474265095940b25289913310a3049b1129d926044a3a3e827c7f13a4381210c4632145194a6582240f6012328418da4493e2952703e8b39232d6cc85e5434552711c2242a67ba460b2a863dd23276938a184488f1b5373bc11212447484afe4e53b004e21a4e4dd3b2a62284493e4d84c89d2dcaf
private lemma k_a_24 : ClosedState 0 238 (0x4042004c010002000000000000000000000, 0x100000d20b0000401800000000000000000000) := k 8 15 0xfe0532469093149c13750c631331fc05d10a4488f50c06891223d4726ea18c60168baa48a490a11249a168e82ae428a893528521262939220338611948518e0ac0c60e6204652444ea6a18b3a4908a484fd494850b09113a9aa6607f09f244408d2023244638ca254564909492151d0c5a8e54c27ec59534ec08711d5340c2728180e46304090a1ea869ba620ab90a10a50a4203aab242a629393602e8164a89f89553c3441f050c7f24443aa24e450c09540d474dc0ac40c9f8ea24d3b4c42142169e82544d90aaaaf627a50d3f49c04fc9307d2326eaa826c7f16e9ca3613d3444889947509055cb2a9e49832a061322865d53121209919c439264d82649323c30430404a9a8554e44d015539242838da04d4e49d284cd1230b5a424489190617d284748508ac8d12252715409319c93a7611d41c27299a76242b588a1124f9360c22ce508832dcaf
private lemma k_a_25 : ClosedState 0 238 (0x42004c010002000000000000000000000, 0x100400d20b0000401800000000000000000000) := k 9 16 0xf71629c82e69796b3dc2bcbb0b714725e7b81ee579425da6286825e4189b50c1cc17b20ca11fcbb4244d484a1614527a57824468a8a1ee4f413a5b85551427458a9e5782653521a66a922aa4f413d285452bc1427b85096266822c7f2953907d08f0912558709302296e7b824e508aa588a60b70833bcaf09d89d1eca503691e284254292453d093933274254b153c12a5d84396268a6212f53c131284d12ed090418622844ecac899a62489d291807e3089503424411e248ea334af0668d213657a6601a10754c15ea7a5e999261230a149c9894a42416e1de939452bc0832dcaf12a84aa224e2bd332ec10a31d3b13f18e10a0ea224a149c9106713b26a93817461514a508503990a4d8428fa16d214609426682858d09390a0b0822b680456d14329e3e8925080892aa8828551049584754250b0285235cc224429371370535ccc094227627654d4f07f5cd312441620755641da4e2a89d89da46778214a12dcaf04110b2244ec630428c22c84492a529ee908122a38ce0632644a96e04886e9d815d2124e4282e8a532c0735253b133214658d6049d091d2ab9492141f4cb1fc2422f8ac95153c4853b1470e9212a2a7a1d24853324d0b0cd1452a244825e308a2a7a544ef1451234f50b24430402e9dea49452446109d9373bc32c9da4e4482252f093ad623d4f20ea8a4224e0544ef2bc3f912294611829c812320c3e9221534f4953bc254b74c4f708127a04f8ba938a884291610b14c8f0228a6498fa21c890d08fa2164cd210494c4a5085304bb06503987f1949b06507f19a4d9020af4e4187545391d23291204c4351d2349222ec952c51d09a9760f743424c7ba8a668588f747412a508998b133424c1954316e8e87b83e943285274e41ee5d8a68f747466a4212a046508a284d83f84396e508914f49d4242840839269c94950d1d3a51b
private lemma k_a_26 : ClosedState 0 238 (0x42004c010008000000080000000000000, 0xd20b0000403800000000000000000000) := k 7 12 0x418194890ae3881b90726c11620c2c5271541334a4454f7224588e20892ec9b57c22a8382524493628d3308b3dc0511947103bb0625220e4e8b14cc9b1ec154122688a122c1c4a321d3b02455103e8f6938aa1220850824f82b94a948989271274342624a55147cf716238a5e0198fa2153303b9420f64d94610a4196e05f0a881d83f2444ca8a328898b2a52868e2039a2a9d808aaf9074ec6726c93
private lemma k_a_27 : ClosedState 0 238 (0x42004c010008000002000000000000000, 0xd20b0000403800000080000000000000) := k 8 15 0x14a24415c1dca503dc652249f49c14449894a461454c494a3e0d154c9ea2a0ca1f41a24a46502e94624c5508a89e22ccd22414627c8911e5882687d2840294dc5724551057094a8a13e575512241169b84ca6a132b384784f89959c2844ca6ad88a21f5271c44cc21a99a5244c40c0652251d2429991357c0949a24f5453dc2727b83dd4d5bc28a218335acbba6e09ea8a244f754c262bf80856557c534c582bade19f306b2abe9b9274cd2300797327414d48c8f9ee68816d2914a07b8a64f8ca2a24e9122461751dc4493a50a7613334e8f91d0252a61121492251d4ec54c0236bcdd8a6afa460a68999a755c14d7f54c5747cf708319c933bc1291c45096210e0cb8ee23eb9a660a2498fa4e96e02664559b19c9d06724d3b0272dc13a09d126338e69d8266b393a5b89e13300862084e9c8ce4e8b109d1625b8ee13b4a4498b127c9b
private lemma k_a_28 : ClosedState 0 238 (0x42004c010008000000000000000000000, 0xd20b0000403800002080000000000000) := k 9 18 0x4e88a02315c4d8ee13a13a1c43b94626c8509b13245883014a128fa4583688307d26424645922358a283b05710d05e0f46522c51850c2423dc5310677820cf749c2765fca1a664d8ca1511c449c8b1462ba520cb1c424e61d1d015d432724586b4dc654548901b43e9424580ce1dc398ae5090a15324e2a64d8ca449760da08b1b432912057224912c419c418288bb3bc144b72749f07b88a844b621881f4991122c4450448911943e93e22c54c1cc671311731a29190d3dc48d0750c15c9d92f12948c122a9a2a44d351c41943689f11304f48f0caeba3e2b820d1d24240c2628e813375d570535fc5747d531730a2922a9810c6506513a29abe0bf8aea9a3e9181944e8fa0299454a4652253b3dcef04e4510510b3a8a689323e8832dc4740d241c674ec5b88e8214838ce9d89996e2283e8448869223293e4d9260e64a41943a42949f4a413e7ba1a93848827d1301384ea8a434bb48d2711c2c44a5231312528f915047cd13dc3980aa51912265290a29071ee2789323d5104b0e620c3dc8b49c7103dda548c081b0e23eb3aa603b2253b13c08fb361d88354c0fa23e7b8769d8da498688a122cef04e8a14bc284b12dc87
private lemma k_a_29 : ClosedState 0 238 (0x42004c011000000000000000000000000, 0xd20b000040b800000000000000000000) := k 7 12 0x3d8409364a844c9d9363280f6226499222623a4850732549f08b32ca107493928458826224e8e9075948502585093e1a48542c15419c8524c9b2ec0c74cc094aca1948514293859485474bb1620949312144ec952049326cb7
private lemma k_a_30 : ClosedState 0 238 (0x42004c010010000000000000000000000, 0xd20b000140b800000000000000000000) := k 8 13 0x3994a0ca0732944aa864d88e89b24c2064081a481a8632806c0a855254368f6112499220a622407615c2848f1a4488792948b14902620a9223d92a4e819452a520e2038a26438ca2947702a92f4741c40fe918c627d3705f11d21c52a5244842c4d052875144770651020cd194094a51c42947f24c8f03689d1cc13a3f826a422260a698820531154710811b44499a508252c284a4d946027e36b022a94213e2548992721c0251a48b12609314c1f92a0e64494a02846927d4301e51d22632809f2269c8f22246512a1f85324c9b2ec0e20e24983292a8e82854306513a4993608d8f249877334b7
private lemma k_a_31 : ClosedState 0 238 (0x42004c010000000000000000000000000, 0xd20b000141b800000000000000000000) := k 9 15 0x358ce2140ea359164d822a11d22a6394355d0b1aca30858fe10a8e80d10ed1d1fc9310908b07d3dc0e21a2458851940cc9d851a52409268e90e11b0ee1789c94920ccd08a83d42c11d5150b1ac05b2048524c9b26406319a07748d091ec4c423e1da5242c28a43523236669263e83d8948fa2140dc0dc6124c9b27413a4bd09006ea292147d091f41de3589309993a2151524e2128d9365081943e892204212398874541a26587310e9e83448504104f98e688f214d24c24c05d5944987a8a90a408438438398a1902b290a249360772dc0fe8489b1cca301b495106318b70830514cb0ac428c62dc7d0470378933bc28a74a163e88744c08599624d4518e3e8518e61af4c46942444c9389392958405310a1b9264083b8824d93a068a161c8688b0b0208527c49ae62a810a989a201127c498aa1612b2a2a163e81f53322a10d42c1f49f49c27c4544cce942d1326c10a2a80c42492a0550b2b690a3f827c490931d44e8d21272740523a8812149b06103aa424c448c226a89474e490b06118ba89091b0a5a5e4fd8912448d3913c7d424a110b10b09c8a6214931f41dc9b0898e624e46d6108d92351493a72012a7a9191f52446d0928414710487091a1a4982263c8ae1242522b88991f2744107712a189d23260871d44109313e50ada9886643909393342c21408b0d5452858d18447c26ad89a155c2166855749c848ea2c208ea92c184694a4252818c9f022c13a165093628a4f454442cac83083e942a8969514e9013a3e90ab291f4a41de979234e513032c7f0908d122c0f5511f49f09c926042429368e80e51b0e6274a5224bb
private lemma k_a_32 : ClosedState 0 238 (0x602004c010000000000000000000000000, 0x4d20b0000400000000000000000000000) := k 8 16 0xa11250a1ae65088e8558c265b1a1366285cd57049ae6a781365c8cd55c778125572ea9192f50c0ea6ad571429f82ae9294295ab21233125c58d029d5f0fc3198a15f14418aab9260ab5cc6094244a8a19a0933345cae2044ae649ab2aa8558950339522ae55a4648425e48c99024932495590d88ea1244549953cb90b71520b71215144854f55c48d6524c29c09a609252ac0615952b22a4c9426685489902695626409a558995cc930bb0929522ac6092265a3aa0890817521057d211a4564a126c5dc4a92f2be0268fe05d1a4892ac548b194eac9229380c1175414842c2a2a4e4951d08aa4212722a4c9425ca9200ca97d59d614cd654749301ee999434747d041893154a532d29
private lemma k_a_33 : ClosedState 0 238 (0x4202014c010000000000000000000000000, 0x44d20b0000400000000000000000000000) := k 8 15 0x4ea761464f81d5530cb4a4bb1593042c414ea981535f4b68c2908428955642ae50d532dea49352ad1d24e4883c92b26a27a4d42ac230e24983048380e8ce558a32143b853822cb714e40806618c6914248818c3a86b19c852ac2ac5b8a4a664949d014e608a316c42afe495294ec1dd1302d96b4a52726c5240992043d81d4b10b714ea98485672ca9491617d27c27c532453b16c4d407b28c56420d2b24e27aa22a2909251d45949d2840ea5089d032a76474142ac91d1fc0dc8f2ac244494a10ab023a9e4747f07f17d4328c852e41ec04d926a99025b806319c9b14e2aa4a92604f0f72044d0814fca12ac0992dc538b604d2ac24e4855b29ca12e4cd
private lemma k_a_34 : ClosedState 0 238 (0x40202014c010000000000000000000000000, 0x444d20b0000400000000000000000000000) := k 9 17 0x4f4658c68328c2a49692ac112558b96441574aca18ab14e156448916048108112209d94e0fa5591215648b0224a4ad9130415f2ae49a8651c126a19134d41de57d431674f489a760a51dd2b5844ec608c0932254104a55041612eeb38ce0409364996e0a559c0bb2ac52ace33813447ac249459d4329d5f05c9416140a1b9655ab25154f09349495a8e126276538b73bc04895660ab208a23c54c57d992eaac824cab4d56105a4a99569ea82aba6628614359d49027655ace33825249a765ba9e14a02ed4327655ace33824c4d0bb926a189da9253abe14e29429c3f029c9b146408539729d84982f8d0a9e2b8b72ad5709e83f0852ad570959232ac23cc6abea4a0e9084885184f48b07f26c4894e58812551c4728c47c2694e5c823ca73042042047904948126c5ca520458c2b09325ba1e28e16e4994909dad212325648a92505891595d42264f53b0774ad610b901ba7a06f2152b14948cab2be13d584a0a76ab82ad490a30a353c18ab0a920932453d4ec54cafa4617214a51814a9da8a4fa26908448558a324423c0994a07f11e5583f87728c24cb753c14a51a2603795642a56998a493d1630810a55153b27c4d4bb14927a5ba967b82ec2914f20426c2241ccc51825384096e295450a505b29c1a49f16e5c82945514927ab096b4a527
private lemma k_a_35 : ClosedState 0 238 (0x202014c010000000000000000000000000, 0x4444d20b0000400000000000000000000000) := k 9 16 0xcd0aa93d4ec89ad2524053922284ab33426cb9226ac8899534d41565055508114205d13a4d8655c4a897212623ee188f8b89412b2cb86e0baaa99a0a119caba26a28514b943c016d51175492822925057d3325c8266418b395144d5f0734ed4549c276a481364aaa21026284085d8c51443143158318c2dd3b0cd050c95b06da94a55b122462ac175b509d844b0a495955441725d85cb2a62ae214209397357cbb2241564883099130a276ce8488b95247d0ab11e4a84acb9b3a0a32444aa9232aa2bea8a10218c558af8a2956be82accd172b8aaa1422dc4ecb91560cd0cd244ab04eca123e3e97204d9423e976a884882d97262a6a0398319569d936053922284ab16e6682767795652a7a9084e85d8b11cc4cc93843c9faca55443c1f4c1053967304518b607a3b8855842bea2a4a15f485434ec9b02253b28c5382e92108faba939132ec4bc4853b2aca509d8558a3594f7013e5b9021ec09f14c43ca32dc539162153b16c4bc1fc5189d4ad1f2e529
private lemma k_a_36 : ClosedState 0 238 (0x302004c010100000000000000000000000, 0x44d21b0000400000000000000000000000) := k 8 16 0x8f02dc5718e51855d2b29c3f04bd4f5149f8538fa12220450c8991604122c0d640831c6b14ed88a215523ab094550ca303a9160949322948b05151d1ac81122a19369d8b60278eac883684db2214f4ad85264b0848c992c212b051a46ab897a3ec8b12183041973282b09914bd2b24644d6508984a27638afaa280c7334715451509dac212b0ac8f96128ac4a4a5085283f88f2ac5b833251aae146146a388e058d6528c91a56344b750c2be93818c3ea4e5581184590610cb70ec85
private lemma k_a_37 : ClosedState 0 238 (0x302004c010000400000000000000000000, 0x44d21b0000500000000000000000000000) := k 6 12 0x2d91f03b89b0f69d8e628a1426382b8851961211251f4a44e97607209e8d2b28a709d8d23a89226412b2853d091942a080a6b98269099a0bb214658ba12a10a4194655849cab0cd274a9
private lemma k_a_38 : ClosedState 0 238 (0x302004c010000000000000000000000000, 0x44d21b0000500400000000000000000000) := k 9 17 0xf61360b645a760ae03715c08d4ec5b1eccd06326ca302545b1429d8e60951424a473016c490fa468a122c14723ee18c624247d3f0cb1321260ca4ca8a399220d614620c770508e61f47b11a0ee4f93a6281211cc3389232c6904090a32c6b14e10a498a28750638d64d81ac14c3591e1fd572144844844952f1ac5192612f0950fa3aa4e13d1044fc65090abe0e6938c624ca732c9100e6278954bc519961611022886121412555c5724c9d15711519c5385381fca71cc4a44a8fa6581f43581ac6f13e238675848526422a9592704c8ea0e6538a29151544849393624277a7e04a8563bc9113647890890ac26894255832c9f033832c571244bc9289e1055f284284ab046aca0494a413c4aa8a4e82e84b196538279210a250824cb292a274ab1f4096b39270ce13d57c27a0a60bc3d57cab08a8899431275843f0eaaf83f956b285055f604a10a713a06f57ca132c1652e69793f04e89528d771dc931cc0ceb9849d6521408d12110451abe1f9424d97603fac63191303f93e0851fcab1761b84f497af64fc0fa5d80652446b50c2044bd452528993eb38142919432ac504bb51c6707d0408ca02d5144e8d24983e81b8d25d80993146512aa280d637aae4d8cd28c106bd95d1291292044eace4f8ee05d1944e8468a983193f5146513d23c9100563d8951ac3c8c63e83199a539520f629e514a3855a5e1182ad4528e12128426aa650c5312f09d10a3589793b2543c92610a0995945708b20414224d4328a5590611a2140a34753b0a310a4c8950852848103f25208a91a2845b50c1462845b0ee3a8bb31c1ec339560824e9360a607d55c61082038a9e4c89b08d5845048a93a4082d847c5b0ee4a87d31c0fa4c851c6b25412a2989b24cab33426c50824c4292a07d124a12ac4e824c2d09d2ac811a4b7
private lemma k_a_39 : ClosedState 0 238 (0x40100202004c010000000000000000000000000, 0x54d21b0000400000000000000000000000) := k 7 13 0x395cda93620b12443eb3a4f53b0668ea1629d807d2e4529160a72e4914ec5b028c912c45292617104794308311ec1972ab8ea1714cc62a7650ac2034aba9890a527e49db956c315454ec56c65a52b084204746532cab14205584d3bd3d294314559620b14ec11628c14ca2a3a4cd3b16c122558c532c0da5449e95650ac2248838932ae0731d4ab9720a11969987349c23e5d8b944c29c588aba6608b09b24ee1863584c54ed25
private lemma k_a_40 : ClosedState 0 238 (0x400100202004c010000000000000000000000000, 0x4000054d21b0000400000000000000000000000) := k 8 15 0x19652589514948b984cc912ac31c55a7629e1331cd3b2d6a4aea093b125f55f282928334ab41c029599224ab4748984885ccaba1e53c9b0c70a71aca301224489531cab09b2dc5290a156156448ab863aa65149b1a53b05d8b144c10abe99a294a108e922294cb50c0a28e6070cc118c6d00e912429568e92217d2446081564884216e42834879254194c54741dc4fa264d83047315f0a14fcab3342ac2ac589de5292613e2c45240a72244a956ab831c94860a8aa180a316c5d2240a58b5d492a7614689936014b1623abe956053982bea8a6682ae55b1209a06909ac48ba02245d474ab214ef29585
private lemma k_a_41 : ClosedState 0 238 (0x400000100202004c010000000000000000000000000, 0x44000054d21b0000400000000000000000000000) := k 7 10 0x19a44c4a4246b88d4a82ab8559962a88981f8ab15f2d6b88a2a82ab9493bc19a5185c94e07710aaf8668b95c46654155c2ac89996408156294b921413e6299611357c930a724a4cc1623185c8498c61485d8b11455f1431434bca9956be82e42905891a60c63033485196058d385255a82162126668b95c573
private lemma k_a_42 : ClosedState 0 238 (0x104202004c010000000000000000000000000, 0x40044000054d21b0000400000000000000000000000) := k 8 13 0x12219a2e55717d0aba468ea8623a5c40352d25c5750ac2e4244449a28eb3a18b31cbe855ae2c2a7610f2bea18ab9274ec53c6649982ae5c90a95a8609119a2e5574fc53c53d7f2861135bc0a58b5d53b5b44ec276c599a13b23a4d89299a6389d84cc4ac92afaab8bea7642972c2ab20c153c41d271431434ec2accd0a7862d5955c56d3b214b96140e69393b49541012519d8962cab0ab05586b1959d06521460a3a3b616d5bcc9a5609110a5582dd0f27e63a761569393613b6540e28152ac856555908395628d1d2e5490029cc116c42b0a0aaa4afe9d93603dca3136c2a861cb1ad492e529
private lemma k_a_43 : ClosedState 0 238 (0x140202004c010000000000000000000000000, 0x40044000454d21b0000400000000000000000000000) := k 8 15 0x99899a8205ba86919332ac0fa1082454125260857c53c1163eaa255a5605cb063182bec68c255a821ee0608891f4ab14acf8a190f3bd292142dc528959291744ac94ac241c770558ba10a256256bf956d08d2a484cd5f1331f409527c7d14a5d805d1fc42aa244895127246488244428aa5295613e1225398a658a584ac89b3aa89410ab33a028cc72243595625485024c7d4a4c1524129169215854cc4cd53129032ae65582ac2ac655cc73010b1251809852d9f1555352449c54c5190a1dd2b02d972305135845b4b09510b98e628d2b07b97289aea16159c12661ca704291263abe3266bd0f0a896ea7a869d84ad6112b5240a32249b05d8ee538b10fc0dc2868992b614169204b112b0f262ac20b144d512829d8a193b0cd3042565053b010693b422ea923483084cd6113323c50c4ac998fa5daa242854c27122294cb2ad57
private lemma k_a_44 : ClosedState 0 238 (0x100202004c010000000000000000000000000, 0x40044004454d21b0000400000000000000000000000) := k 9 16 0x2045589a13324c16255942b981fc5d0890a309b15644aae4285ccab9765097215f524156a092b20c5245842ad492a2aca66938a98c4ac209b55c93ab20939362e559292ec8a488f92770c634ec2aeac821463ab2a885885cac29d81de44ab2a1a2616e03f2345c94e05d244ab14a23e15f495c909d83557db90910ab2958901275d45d5cd490538a15cc57c9b4957d015525285416340de508cb11f18c2ec284cd14414e1365ca7e9d84ed9d2da0a3156488559490248fa25595285891255c4a087212214219426c950a109583ea4826c1f644915f414e508b72342505089211e136488ba16e2845391a30aa21362262955f016c1f8c628cc729c26c26c6694e284c105392726c1491a45d294ab1491490c10732ec5c87e0bb29c5157c13e18e518b614a0c627cc729c60a76136149174a517255ab215613c14e188558bb6246511a13b326278af8ca17646b920a34ec8f8ce8cea92156c485d91ad08645890ab67551174312538ab095b3a525513057d18900ab12c288f82d8c729c5d8ab494142898cd305712240b916e2a89505425428cb917426c5d8b7234c50a193602248f8b65c89b6745d4a545
private lemma k_a_45 : ClosedState 0 238 (0x400202004c010000000000000000000000000, 0x10054d21b0000400000000000000000000000) := k 8 13 0x28c7510a4ec2aa9d936276246ab94733429c5189d93605d4bc284a32e40fc28ee18c60ba14e2dc31554cd51417413b70c91172b98b18c611f60c8349c21e3c807d22c8f5140565c318d3d1740f64f8479565887949c910a592b5141dc2a4b10f293828ee1a6618e608638a382c5474cc1e52728ae18c6162505554ec9b0999154ec5645654724e1628a94518c21424e4555f0fc214ab2ec04d8ba1f53b16c2824890aaa82145d13a07d5654723cb952416e9d802a98516c9b3053b59c14e09b17218ae22ad3b57c0b65a53b2269783b827a9d8b6b3807d29d3b1dc65abe2269781f84e8a71f51f51401f59f5254b2668ea1e09b1729d90f45529
private lemma k_a_46 : ClosedState 0 238 (0x4202004c010000000000000000000000000, 0x50054d21b0000400000000000000000000000) := k 8 17 0x338abafa5584a98e013311d672be49d3d08353cab5e424d91474156b3850d3d26aab82ae9eb0209fa0e1562c491555334ec2542fa4a841cbaafa55ab2939360c716c2c44ecb705553326abc9562749307118250825424e9e95b29cc71dccd127036af24c89991d4ec17d5e52723a11d246ac946429720658d624d1d0358770692551d24e4d84753b2e40aa0b627659c9592a8e93609aaea24d1d095142939220ca12b50c852e55134402eb1255d8b2ac20e558b10ca9561952acc10ab1464c85a16f09955ca19562c46547455c87831c690ee9593505650f0c14fc594aca8eba90704fca3aea4f58902d5652b14320e8e8a9a6a9d855a4e4d82ac2ad59048ab2518792140b627c8b0a12ac21401636885284a3264b95242865d8b113b08557c9f85180b1564550b128640a762d89d91324d7f1495ac9b07bad20a32657f16b0f70c70408d128c4e9eeb294950c852e529
private lemma k_a_47 : ClosedState 0 238 (0x202004c010000000000000000000000000, 0x50454d21b0000400000000000000000000000) := k 9 15 0x47d3b05d4f40d64c8ab99109e8932ac5cb1654d75044d793723287d5853313d2564d52701a4ab4ac9a80dc398774ac9d810a2b95623c9102da565caa213523d4b1231234f49587b8a591f4f49aaae123256ab8ef50c27aab81f42ac5bdc318d3b2567b812b13c2119f0d49128d615141cc2c4cc9722c66384ac4a8c08d22763dccb2ac5cafe04295611e548559451f45c9ee2c5611830a292a2c52355d27032893ac29e831c5c9461e428eb0a7a0e6939321820a331c16c93ac2a5a7687a9217d12b54c479222e44f44f452a7648d5713552c2c44082fac0a9202ea923f8bb2140fe29c9132cab1592e458cc749c24c65813b2ad613dc2d2b39530cb276ba94357c10a136279532ac174c755c1512c2306ab956b9a4e9e92b4cc5845e424449aea1232ad5753c8fa8aa08194116398958fab4a76102a58a894b27a09b33ad3a76878608595670559ee0934ecb284ec680a632a76b4a9e4ad3314b1330b3a665258d53c9ea4e05454b47c026ca36754b1ac77a9287803384e659eea792b4cc2922aa4ebf88f829ece87acf8505513dc14b5949310f32d4524eb5857c77aca2be53d4550d29
private lemma k_a_48 : ClosedState 0 238 (0x40022004c010000080000000000000000000, 0x24d20b0000400000000000000000000000) := k 8 15 0x6a53b2461650254ec9a84626a0672ac39aca22ace87a17d4bc9a8aeb5828c54a8e28e538a88791451169d819d54435585353dc54d1524425eb981122453b2462e9252e405d5ad51123454ab2c405d0da55a7660883812a58a9e435230baa2a01957729c4aa927ba7604da8ea1a6624692a8212321a7b8af93b17329291a0e0ab4ec2ac0fe5cac283828cb950c86a8e1623048990d4bc22a4ec9783c8a509d47018a31afaa3851a7683a9e9c88989c88aa1e44da704d9622bc04d87d134a90a914e58ac24085884594e5ca7612217426c26c5e553204b115ea680652444d89551cb109993b51c5452f29c12f276b08ca7b9569881f89c93b2a45c82645489151c50c29c7307116b071134910fa5caa26282bd4f45509
private lemma k_a_49 : ClosedState 0 238 (0x40022004c030000000000000000000000000, 0x24d20b0000400080000000000000000000) := k 6 11 0xa318c08fa724c4f72bc264089932a28ca07e8695e3da5e04881f4578de19c6b2a4316488fe7b84c82047f0c6488c129cab009e119223f88a89c9311567b8a72bc87
private lemma k_a_50 : ClosedState 0 238 (0x40022004c010000800000000000000000000, 0x24d20b0020400080000000000000000000) := k 9 15 0x7e0c1524545092643dc548c502895e12520e2a93154c730af07791518a3c87d22c19a319362924497213612a98854a1240a7600ad9b55cf723e0a4a567b85ca3e3d8548a984c9522e4f720c13155c5dc302cdaae518398f67b9154ec2624080fa2d8231241e40fa779161a73bca88fe3d83f9461de262ac9365c81ec3b0988920ed0d0268ba40952a390e26602d26c329522724c4c102862da728d9620a68c610841d392664c84e4999323daa60af132535611250c5182869451dc44a5e1ee2a462857850caf01295e3147b182a98e60e64c4849029d9260fe0ca4d86082b8a54c431a6145d0ce09209e2e82e9021b5691431dee1a824883d8c105d1223054922450c2ae8a84581848b3bcf76045289589d92b59c03faf29c912141174912c406d22c43922294cd050cef2441b4779164aa8e2ee1634ac870529223053b5ac2767787f4bc3f01ac5d2444a84884ca0e0fe2449b01847f1829c912a381b49da8606b0fe4da8e272162a1a0e8a83bd3b25e7b84608104ec6519abb84d86e19c3f03ea92424992446080da1fa921948b24cab
private lemma k_a_51 : ClosedState 0 238 (0x40022004c010000000000000000000000000, 0x24d20b0020400880000000000000000000) := k 9 14 0x4898a3b87b84898a8684190254818a4489905454748c6317c1350651232159951c076102d6aa27b91f1fc17423ea3a7208a9a23fa924490e5c84bc1c40e25281d8cacc8388cd8ca07636ac2a393121c21c3345c810e32aa26887b843a8ea0ac2409621123440fa7b9161532be262979ee4185884e4988fa224f718a046a924e4890990e67b82898a918264f70518993dc26c4caa639821cb118a5ca763d84581eea98e63d8089514650e63d8628269ee41a5e3784bd6716719c4e44bc9c91220cf703e8da0893dc62a8a398266a99ee3150d24caf1470ce0de11213b50c6f15e8383980fc930a23284099a4381221b9720a19a22393612b22455c0c6a483fa7283936378488124a92541223f9121022a49b21d4703b026c7f51c474ccb101bc9b2444a84a843936498256a493926c8909900a8ca2040f465c0244d21c850344a31b4992e40b14ad4905188b19421c6d4e489017491334831fd1502a53b236b089992f0459722947f03296211c4190e10633a9e09918230a1a0c692224c4d07f14f46c14d53cb089a9792320c2564381bcb12a49504d32e0fa22c529de5ca6213b28e3781d8731fc2624882e93208b2444c8fa25609c84a329de4485892ac08264488fe0612444c8fa0993bc890ab86e1bc3392ab5a920e6116438458458ca1de358fe09aa36a992320c21c2c4a9255413dcab
private lemma k_a_52 : ClosedState 0 238 (0x60002004c030000000000000000000000000, 0x26d20b0000400000000000000000000000) := k 7 11 0xd67b92623c910fa03b24c20c2422f86724c16151c918c622c872eca5049d6351c67c4f56325e6283e80caa2922628a924ca703e820a123f81fc548fa21c1263e88757c0e60fa448c11fc54aa61383283dc87212af852490922b389e04883a7b87b814e2fac657c91048afa52a8e1ee14e2ee7b92210a2a4a5212a984f5471533dda318cab
private lemma k_a_53 : ClosedState 0 238 (0x60002004c010000000000000000000000000, 0x26d20b0020400000000000000000000000) := k 9 15 0xb21c5289b0584e94f45840670756118460a5214f3dd312ac1564a89b0a908b1064c88d0bb26d29161424b7050c9e956948294bb4c4c70b902825c90626c612645484a46f1470874547f05b8ef5ec2247f1272de1de152c09155ec49c77b1a4884397b2de909ee558b484d854818d632de52b3e5a47f12916f2d25589b484bb01564c89b4547f03e8892942dc9b2ecc7524097a565da6209e94a2a4630a91364382c45d93603b21ca92dc2a42245e4046bdb025a4910318be36a8e09a90e9e97615202bb964387d2540d6548c09064881bd7323c449ee04291623d7b0665912247f04db2a6142f62dec39d221465245152ac106214449560952ac2dc9b2ecc75246914f31e1622952f03dc7111e43aa60872ec282afa2a0af97f21c548a61acf70674ccab0b3a6606d57c43d3d1073dd530a6a7a9794e03b026c628f2588caa6843c09e3187b57c9b4cc25413127a4392a1f4653dcb709ca860c575caf844b3e1024daa60c14f52f02246d21c07f57ce90612622541c48315c3994a28e4d8a92ec0c21289a8539362a53304190a0993a47d1fc2123187f1b4ab13103b21c1066688491553c2f0949092049b2dd6504487e09551ca515326c13621c7f2a425421c990314850b6329362a4b70bda8e4bc41c0a67b84a47babea984f57b51c6ed2f21c2547367c2be3f84a96e2a54f147013c6121c5ba5202290a3fa2a4d9560f74bc0ca7b81958b59c5ec0ce2f9221b547296c184a41c89b17cafa861821ec10e0e822c6d0f60ab57c7302c43b1b422c2721c650c12259f54ca752493
private lemma k_a_54 : ClosedState 0 238 (0x40082004c010000000000000000000000000, 0x2026d20b0000400000000000000000000000) := k 9 17 0xa50a51fc0c558d090c74e4909460409722c4a323c0d62c48aa860b11a40b92446518e9d88518c2869d9531cc1527b81129b8ee58815e9b90d134c528c2a413d4249c9522bcc522a658518046a4b063186583e8d60c766486a9a91826c07f0fcb926e3487752465abe5d84f45258349c919064f85a414c6f0ce7b82254717613b49c909573dc1d20fe169221362e48945549089020d271541bc419527b8479232ecaf04d9275240c69e9d21221b420c51aae5947f1150a48fe9082952112a9397626e504242959415442e6a4a4e27a24ea49527b90a02e9223f85193b039aa69b9273dc2a63194e659560a713b61c878538af14a14809d511ee2aae628e2129d826cb10c115253aa640851818d2148c0b12944da8eb083049f03893257aa64787b96b12122aa193b0a1a8e22a9d84e13551c4d448d4950c272c29354ec630098a193570c4309b0b784ea19231cd532ac50405594a1f45f14926d474e50d24c5042a29d8aa17b4e48aa8e13e2d64ed2b09351c1cd275f413e40816ca351c2142ac13295a461f815928d2b2148fa8ecc826d3b11f51d8b2e413525640a8e02a4532053b08113923d4767451c1ee39a4e55ac213b256da84ad510af19ada8e611f4d42ad3b08514e9590214e32c14c21956a3aa61ee03148d2ec558a99261a539256a3a1a4380ab67d830fc35814424d39212548ab51c19a2d89f04f91229cb9049a765784d80765c89b214658fe29cab4541cc4dd232a60994d448d272ac14423c5592218926aab8b3aa212293a820c209baae30941584a8a72549ee027c439ee49d41065424a917214d48c5ad3b2bcc502247f122a484a89119a2461cd492ac48c1945ca761222a4ab2bc1029d827c51a6e918ee2762044792658847829cc74ec26a9c90948c23c9347c7b
private lemma k_a_55 : ClosedState 0 238 (0x40102004c010000000000000000000000000, 0x202ed20b0000400000000000000000000000) := k 9 16 0xa190a47ca305c93604926c4f9160790058e24297226ca32dc1c41c4949372141c415c8511a4f81291248d4849b09792321c0ca4fa764895e0760f60f65784f4978d64f828ab5922518ca548468b99461cc6142a447c5b09aa982d8af1cc1021452b30a484a34ec1522bc8fb0603f314469461cc2a42e5630248b90fc40946185314578e69d88fa8e4381f4b9040a763b81463b9028f96e10f31418a16c3b8c69d93e27a5594e0a394b4ac16d435441835452f09383ea5ebd8b6b0848441a5e1a210a9e82e6ceaa20a52153d4845d0732464380de2297208b2e47d0b2a8a548d657827c2545290e978a891548ccb02347d2dc18c5ba9a2d654c13d52c6351c9792321d1f2ec15f2a2b09394a4628578a528e1025b828eb0859194a750c14a578244af1523281cca722a55a7a18a92825446aa22865cd4706891a0f252820d61265290214488ca578268652a4434b731400f2929523144d584650245613147729d2f04aaa20ca544b298a09cb0a54d43455230af0af0fa0c697959d51282a28ca19609954ca296e2ec8109495247a3e065c635149104f4a714b4a56108109f26c28c87544a910d066a3e4096e879261460b94541842dc54aa20a7a5e322a1aa224eb097625650d155948505b98a4542ce2dd2914702ac7d106b084a9a2b29769782a4c543c930418932dc5485d94a10e2e4529460268c64bc8715325e5b94e8f810d0c64392a4f8a712f11f14e488978d25481748a9222a4ab32c7f
private lemma k_a_56 : ClosedState 0 238 (0x40402004c010000000000000000000000000, 0x203ed20b0000400000000000000000000000) := k 9 18 0x55c90aa65585ad450572c2ab83b89303b28c53c2249318d2de51ae633e09f14c224935cc40aa61261cd6b48457cb682a8b0ae6cb817c6108d0be908c160d3909b9212acb2a629786585ccaf4845cca584dc9f57c5ba929382de9089093154caf4ac0f6a9852d3124d133dc50c332a1ae655c0921690c4b731444a9a26e03f59c08d0fcaf2dc31a26956af92304dcb0b2eabaa6a08be84493211aa68664a2b6a05a4712dc4f92629d7908d0fe2a4c557c1791555754d3904a9a55942ee5b9232ac1522bc9314e0ab1751a532a329522949308129c4d0255752d2498a75955f4c5330a71460c157c9f16e24225e52d0f05852f2628784c8a5052ac24c479044b1a12a66b292626649c10e3087791224c4c4c3815489304224d127c31e498c52dd5f0f702246d4dc958a6913256c794915431e9c9dea982865346b4cc93867c5513908972c2caa5b6a3593163c1592c2cfa4249d494bcaf11306289357c9f0c28ee12167c154295215ec0a91f452a960d78fab2a66c68548ceaa6535695841525d9a297825eb09ee29cab32d290319ee2624a455c584315732ae9c853931252879454bc3dc3dc0cd72c0b06726d3909b50573009e3587b29c9b55d33098a6691926133246a0826a6211a1765480ccf72ac538fa1222a414cbb2941232344a9762ac8732d47
private lemma k_a_57 : ClosedState 0 238 (0x40802004c010000000000000000000000000, 0x207ed20b0000400000000000000000000000) := k 9 15 0x5288f8528a924c870b10650a50a518d7724c22c51d290bfa52c385ca8a43a7608e18a08911c8559c18a588a91dd2f051a3e08b2e41163487726c548952c40ee2424a48526c19413cb90128ca43946628136a7a5210e31423431e608f2252429361323e90219a2b9265b810eb59461ec2c462818cb118a4d828e454632c47b1a41462247f18a0125292a4c5112b290a1492525c85486093622c0f69986b16c04886d07c7b146358ee58807e588a92444282d87728c4598a9d82a45891557c0b753ca99361f52908f1d20b7abe47a6215f1dc1f4b74a56507709b2dd7303ea5201541f2c45b9361f4810a51cd3b24c9f05c90e1823d854c28d4721c22a4f49899a3041e407363daf27c4393606518c8b07906d21c22c7b28d3b16c2a49985b806eb18c61cd3b26c12952461d3b21c1362e96e51828d3b22c7705146724421ca30a30a323cb109b30414622c810ae5b8a48328874a4a924ca704992218a0f653823e32a923449114a5481f4a7304cb054c5b0ee27c7b028c5b0ee27c7b047d3b1ec26c9f2e41ecc1224c7
private lemma k_a_58 : ClosedState 0 238 (0x42002004c010000000000000000000000000, 0x20fed20b0000400000000000000000000000) := k 9 16 0x1ec6508b0c51ed6f3dc9b95e02a4a1a525da6e6582528a9332ec2a4a50448f61dc5d83d8262299161123daa64ccf708a88b605372bc092a52b3a8a04b2ec484c54cccb57c26c296a283449484e99899aee3b82523295e252999ee08f2bc52805557c514ef09d8708f55c26c0ec7110a5d8cb21c152b981ccb114a2a4bb0468ca20c2a42a4530ca47815716cef4e43bd3d224af1967baa64980fcbb9ee1ee378770278651724483b96209224402f22c42ac230828c73224194c53dcaf0c514a0990ca0ca1cc610d67b8c52bccb14522a0c56dcf705881f462abe7bb6e23e36e7b8f628caf0244c505182445557db73dcaf32c6390e1161ee2d83e822c519ee3295e3040ca08b3bc8912a7b83ba6658808710a3295e2a414d5a4e9272458514a8876519ee1ee9998a2de1d2484485676cc4d4a1a6e1672bc588458b3a8a07b3dd515a4ef1ac9f06284e4893dc59c672bc12110e338584893dcaf1529483dc3bc7b912234af14a06709c8a8b6e449ee578b101f4e92bca54a41127baa63982524f9521525190249a760931352ecd102a6ab94d545313dc50c26a32895345150a28a6ac68f84382da262459a2146b990ebd868b0aab8c29534dd390c6962314146588bb4f41729d8528b928c29a9d8398b957c2355707b4dcaf09a91a5d9ee1760c52e4a313913e2ecb10c891a0a66295e8aa429180871945c976688688448449a20da8d6578ce0a92ec448eeb3a5225209487257894976338948b902245b092578bd807d8359c2522aaa65d894946c390e0572e5570224af146378594af27d374e41d2378748498ca204196bd853c7491a1c5674a47704997611224c24c24c392bc09f14ac897d4a4bb59c674cd2f
private lemma k_a_59 : ClosedState 0 238 (0x40002004c010000000080000000000000000, 0x22fed20b0000400000000000000000000000) := k 8 13 0x1510b94d426434432d472ae9c8a79632aea0a9218e54d3d04995f1eea983b83a59f32649848d9f2c6a387485ad8557ca39eea48156519533dc64c2dc57aa611255926a781244d95631d3d4ec0baa49290a3a761635ad4927a15f0af54490ad62a6bab361d83dd6b05f56b544baabe1564ed57090a924d409e22caf0eea8b362764f43fb0a288024551214ab4c44d490a92d8ab2958a38588a7204122cd829c48b361d8672e42dc5198e8f84d494a9e4ec09557c1fa92288504a3ad65d44d45fc74a92288a491f19d9b17f2ae0c748d4f1b14ac31d3d56527
private lemma k_a_60 : ClosedState 0 238 (0x40002004c010000000000000000000000000, 0x22fed20b0000400000080000000000000000) := k 9 17 0x13e29c8b1462282048b0792764f808927c1e4a722c16e1e9469d8b614607e4ca3e3682644187e03dcb706b27c539161430f4a34ec5b018c7903c9169d93e348ca0de2dc1fc0646323c18c17601a2c61e8fe1b8732042dc7128c0a330aa09024c90a024c951725b93211e2dc07f2dd1f2e4a3137028cc707316d3b1ec1cc9329c03489d93350c632544c9265599a0b922c4781642ac3b3dc23cc109093e28cc52144e44e44ad295441492b24f8a715438a4e06501c551194b927c4998a4481a21a2ce87a389320368a99062a8a609f14d3702687e01c59f0fd3b4a448423aa63984a45515c1263d91e4695e09ca8ea18499392f69885b82248515e55aae08f24c05319cab57d7307496f2c6a49310c74f4484b3824c29d6f326908c750c29d3102ad7525448463ad69eabe112061224429564c42725b89350d570215291725b811a205291725b8ab2c431c14c9f22434a52450d674a448450d8d54c9353d3b051abe4d40ee9093d0af8d21dcb11292ec5396e1430fc2c53b0a4976428215212bc3b93e1290fe42850c892bcab4dc2524dcbaa6620c5cc2243f851d752d64f8b753c31d3d56405d90a94853a765b80451213045d224850892bcab50d2700f05ca4220415e1dd5f0a34ecb1018242a869497629cb71490c108e2ae27aac8fe42804e9391257956959361620a357c4c8578a34ec7b01a5432d69b927011634a6e588a31729d87b8276298ca2e5372bc194cb27c54c1d80947f6244d4136c09894ac9b9d209592720c4d8fe2c42d09b14304da429e9129d80529e84daae12750d4904da7a749121235aca185644f102ab8fe4284dc939ee0be09b86ea18c644850ce9091a4e2e8be84f13e428fe658458939123dcaf2ac14e40851c65aea0aeab850c630a726d3b06b48cab24c91
private lemma k_a_61 : ClosedState 0 238 (0x200002014c010000000000000000000000000, 0x4024d20b0000400000000000000000000000) := k 8 14 0x9f2e45d9ee07d1262e49f3140a127d2719a83818d451720a52ec7b9560106529567ba8a50a361312e42accd01624394627cb90a333503043aae0b88e25d8c15140b121c4faa29fa2692843827c7309316f28cb10a990e5da262ea4e42f26459b5440ea50a420d60d60d6cb85e23c28c558a89550bc4d44153c17526a3a8c52c40ea55aa695ab20fe4e4308790b126a045a9e178508a6a88ea2920631fc38aa242aca27601f8855bd3b24ea882763a8854ad59624b909d1420a11ec2444c8ea274a30a10c601022694220d2b5947f2ac26419f53c531654ac950692e4b70509566099a8a8514514939762c4a51652e42945d8850448a5172518c74ec21c514a318e8f8529968982ec2744ca4e4384389913e07128620565214b945529
private lemma k_a_62 : ClosedState 0 238 (0x1200102004c010000000000000000000000000, 0x4024d21b0000400000000000000000000000) := k 6 11 0x428be5c84ecb715228a4ed4f14557c14d4721c23e57d5d1371acaf1511851dc2742744f9762bc434a934414567c5504f89d2ec54902a7a261960442a48105492668ab201ac3f2bcbb008d67d9d27c5d31521
private lemma k_a_63 : ClosedState 0 238 (0x280102004c010000000000000000000000000, 0x104024d21b0000400000000000000000000000) := k 8 13 0x3d8932bc141514871725b82b91a2a414a2f83149d2bc09218a3d8cb27428ea29532ec12b55ca3a8a5190e13a1fc102438959725183f9060ee28c5c4812ecb70a90a32ec0c208821ca1132a99021572a298828c2790355c33e4389554c2654f51415e358795bc9d24d2f0a914a018ea2aa2468a92ec3a8c521c05114a2b8272b2b0e43a8a10ea99262e20775c44dd532bc658f689818cc70872bc548274950a8a824554f04eaba07620c2e4a35952b2dccd
private lemma k_a_64 : ClosedState 0 238 (0x200102004c010000000000000000000000000, 0x10c024d21b0000400000000000000000000000) := k 9 16 0x8d24ebc890893a9a1f84843f85549c28a1289d09aaf97114411a49caf19643893810623d4f2847f2ac2868392614f12557c8d07d13a0b74bc8995e25e4fcb8926b284399614224c2bac482547f13f256a2825e4a95698aca5c47d1452bc5cade10e06390e0bdaf57c16eb2a5ea9827c7d0a6a724c5814dd5100ed2f20e04290e2dc950fa0950545f11eb99262ca0d227859531025025564978d20765292a28ca151c21c4f84344e93e03885a43946548a084ec215141725192155415721d8909d8e6aca2657865850d0724c1dc5784e996439760b913aa08a0a7227250c26e519135c41cd5949407e21caf1762aa2f2d89250578a9194264b9624a09591740b765c7715727e95b2aa285084bccfaea3889b93f4941c53957551010a2858966ca30a32a410e274284b95cc9d96e05f24cbb51c0b95447103da5644c30a5e55b226d09420492b29793f0b5a5653da117907d05ba5e868735c47114306244927439b3a0e2b6aa2a28398ac92a306322a2838959434a308d0cb104434710498ae2e5834bd41594c509512527c4e84f8931cc2745190e18a24e8982e6468ea14121a5198a3d887011eaf8aeab9265785049509914610d18e50ab24380a6869465784689d92a6696e1372546683349504e90e5096e0959426685090e3f8a88aaa829395613212213b51cabb0644ca3032aa2668408604a14e41d44e83a84d334614a35456509119926ea181d5852aaba821a4c8811d42847f335412e515
private lemma k_a_65 : ClosedState 0 238 (0x200402004c010000000000000000000000000, 0x4034d21b0000400000000000000000000000) := k 8 14 0x315714cc24e2bc5cab28a85d8ae98a14f4cc0d11518a4c85c907494a10af0558b7454cd3041525d8818314bb266a295e12f28c17697a8a176315592e414f50d15335410308a681a5c88995e14a1275349f15609318421cc522c5047504695e5b9762921432562e8122a192b17575564a0a2a14d53c93a669081f468828c16e77a42bf94353caf0810f20ef2bc65a429386384549387b2bd3744d2905b99a4849489493a016522c8716e2b82bc1cada4fa4e46c12a1fc238ea90ab62ea999292ed31
private lemma k_a_66 : ClosedState 0 238 (0x206002004c010000000000000000000000000, 0x4074d21b0000400000000000000000000000) := k 7 11 0xbb02bc5cade4dcf728c2bc2e6578cb1ec43aae0508e25c8c131c2a6a18388398aa09f14c2143ab124d4b909f09a8ca174a32c44e4a1976a89a22da18ea89391390c72a6b698556415526e4ecc116d4e48d5c40912bc674b90d49ca6a9085d89d8e60a61ee1820c515c8911a4f88f4841043d8a19553dca32bc09d132b290a0f728caf2e529
private lemma k_a_67 : ClosedState 0 238 (0x204002004c010000000000000000000000000, 0x4274d21b0000400000000000000000000000) := k 9 18 0xf607f1ee2e9352b20ba2367ba8226e9089e9a2558559620ab3dc4a4236a49ee1562852114427412a6396e23658b360449562ecc7564870ca8aa04a1044c81dc2f0d64f8b74dc14c3449f049912345291cc2843b89e98a2dc9d1560ca2ac4a455873051a822a24cd29089485b515452494aba156b9a9e2d64dc1212ba4f8aa94a4e5785d8a0aea1516c41065b8a18be0a243b0626a07e032cc9495057528c15e14328d412152109490e10eba850a421573dc2452122c08a40c3d01c48b12921cb714c0ca9b829ade35813e1781f1ac2bc4704396e3153909f50c21d573dc26a625490818a6a0aea143292a084e59d4d52128c18c1463dc752dcab4ec292d88574a49162ad431430458a6a48bd9a2224f71351292152149c0b427c5089911412206b27d7314c518bb13407f5cc530870b102708a50a5622539049058a565d56d4840a31329d95e948ea24250422c3f843a560a32c4894e416e518872646d0310a310e5082ad530895dd210e284227640a520ba96521c28c508915cc5350485564b90ab05b8a25785558347c4fc4f5711432aa4ad650c74d56d023c8d0832dcaf0558d215631c7f0b1234a1564256388ab04a96e19d6f04731d3b02a8f624c11e17c63054c4d1062e49104d2844e8fe26a254552ac0b1664b903f9569b9460b12e44a96e03d93a224b916e63a9217209d11e2543d5cc23e1422543f11f21d7314c5c48181c48f1721785b88209d18c5d4ab10314c20b220a885e4cb0a15949d4953c11f23c418ea4d53d5041ec102478a12ac5b8c28468369422556d15f4ed390478a32245d16d16d28449484cd
private lemma k_a_68 : ClosedState 0 238 (0x200002004c010000000000000000000000000, 0x4474d21b0000400000000000000000000000) := k 9 17 0x2a20bb6544395949c6689989980a50ea508851fc31ae6ac97215628640a4e0a315e9999aa684dc16229ab6ac80a6adb3a2ae33a2665d5a956ca8a9e5783225097231d2719a9a8579274f404387e46aa230a15ec48508c495e2e55131427e4f85c827d3b2aea8b3a26e544a9ae215e3042bc528ceae6604730bb205893dc4ec1deb795f50ca7a5210e12750c8d043a7249cc5018eb9a7e50c8d1272c427649d57315510b913e2ae5d81de2349f1311ed6f2ae28a9395e7b857a52a6855c5317615e60cad85bc8f2a6a6824eb995eac9ee1574fca1aa216b33a49ccb4a555049c49d7321cc5014c8729e628a6962a8929049c9b95e689ee9a813e588c609493e2e6a995e05a5898a162252514af3bd3d44c2c4142a69721421ee13d18c469762e4a55142ec0b7a7a489ee2ecab14a0b92ac5d96298a362a22e25cd1f0874a41452b631c8747c5c5574e45449ea7e0314891425893b28a5c85c82c4872bd490578b947d4108fae698a0629209da6a5ca660174b1089315592e41565891f3353941c09d16255851d492dccd46d25
private lemma k_a_69 : ClosedState 0 238 (0x402004c010000000000000000000000000, 0x24024d20b0000400000000000000000000000) := k 8 14 0x9b05da5e0612c64190e0b75849b49c07943c9b0389522ec4d81523c853c2754b2dc558fa14b2d2c195321c39a5e84814a4f95221254cbb44d6524c1313dc93a664dc05760d2b14f4cc93860433a8622a146485812929b890a4e09a2b63dc51aca9993e0e61469b89b8a790628c13ea793163d3309d11295956af8262139ee1432627b9260f72424f8b74dc12114cb74ac1262acf714f1655fca6a6299aa61ee14d14352c9fa1244c6b07b8529a224ed88e23055d0a907127e5750924e9883e8b9021c2754c95af609f8b64cd7b2a41723d8389215ecd298a1212665ba862b2266ae8bba6293b1e15d262a78ae927585494bcaf12f01c93e2423d94a21c09f2ec7d0650753442a4810d4a5e3593a09313a5494329407728697a820578ee9790f5849942413757c9f04397624c62a5e8981092045d8af27449ca50a182d1f41c4a52a5614c4cb
private lemma k_a_70 : ClosedState 0 238 (0x102004c010000000000000000000000000, 0x24064d20b0000400000000000000000000000) := k 9 17 0x870a19312dc750ab16e2e49d0b70ba28c27416ea1a5e28db705d1691244bc89946af819c558de2dc832ec2dc5485b8a31523898a09896e2954f015353cb714e2786b1f40fa4e8a502ec212742b8ee1462dc5321c19c3b8e69780629e8e616e2ac9b0a68d827ca903887710e979532ed1324c1325c81595309f50ca70b7049172538538b928c5498a04f48727431c9b18c152a8825e4387b29d5f28c898ee14604fa1e28d5f27413a5b8a93148503e93a2641e457c7d07d2340fa50421264b7013d5849f28a4dabe548548b7314934ec25e4185b93a11a2dca904bc3196e9594e0629320fe5480a6498fa4e96e1474ac9e84e877a5613a9e96e12b24228841314a70a909d11a4183289d314bb21c5045042f04e8824389784c84c8b6a289caaa4c52b02693a68972146176779272951f00a74f42f50ca50518e607f27a3983f90e4e8a52ac10e5189d032841264a73142741164bc7b1131135143f93e2ac7d2a4cb047c6b4ec52cad85b8a71ac28a1286d21d2f0d101c4c51724288d14aae85c84d93a1364c8d614a9894609d10410a628a226eac85acb702b6ce93d5744acad8d6b2a5e3029385ba3e41824a77a7613a31e4ec650a697926c18a687d12b28a3bc49c9da7a262978ba0a561495852a625183bd3b05a4a0acabd824c7d1064f93f4bc106978a74ac6b50c21c4dcaa9451ecb283d9670276339deb392757c9f0628d64c52f44c07b1569d92b21c89821c8993a1453bca501ba3e16ca94c40b72740a74bd7b16c5954521d5d54caf
private lemma k_a_71 : ClosedState 0 238 (0x4002004c010000000000000000000000000, 0x24074d20b0000400000000000000000000000) := k 9 15 0x18a9d946588bb02acb5b36b1807134462a76518bb44c8713103a49d4c4851430ab1543b82c47910a98a9224a2dc182b5820a72ac84586088b29c18a29c8d08104922cb12dc2c45390e2d86092610e4840894854324a558a32153b26c17f4dc2a25895b1671d2398ab4ec0e69da265183288908d185524854841c41443898a01953b674712c467c1945582de9dafe5ad215445ad5d22409b15d1953b2242c91aca81c4b111208b57c2241543056b0f74e47b0a32ba43a7609d3144196ec08820552ac54c2dd434cc1122a83584cd6714eaf81dd6753c2721dc8d3dc734ec1212244295d1552704f8429350d6398aa89ab205908f1c4b10510b24ea625782242246d0530c66293e0c653850d6905896e2bace8a608b1325b88714ead9460f61123698e0a79596541502644da5649d6b06746c2d6518750a33dc4e96eb28518338872ac0755947b2dd3b21426a314a3009ca70ceaf8b5a4e3d844ca30448aa4c55b30e11628c06b50c8913a2982647b116ad822c890e6c3a7607b4dc7baa64f808251826c1bc3d946458871c4b10852744c96e0329364485184487550c9290a264ab2bcb9
private lemma k_a_72 : ClosedState 0 238 (0x2004c010000000000000000000000000, 0x24474d20b0000400000000000000000000000) := k 9 15 0xb905f25e0510929885c4711330c622d3124e5d8b129425e43831a1997631c852e411255854d3124c9b3a42dc26d4f14d02ac9325e4488d514a54840550a65c8f610a4d85349a972294a3126027d5d18c7b042a9205187ab284c92b5140a35dd652bab082d62d8855957f4ec0ee05b2dd335252726c0e24f8a329414e47c5b05b23eae94d2e4e90b72662964cdbb0852e52543c196af82bc65aa649865803d65d6747d4521e97813e1dd2f4cc2aa0c5715153b04182791e11e29847d45046b0a2a912578cb0f705751415e0dc7110a5d8cb21c16710e7795e32c162498a29272bc51493996af93e1ee5143dca309995e65844851a721853dd4521e4f83b85143e95e2c4f724c10f28c27cb915ea88544af14aa290e9d82e49f06292614a274cb0a547cbb1452662ce9395e979d207bb6a578c789a8a991624ec795eaf832c15e468633dd5324c0624496b33a21e2becdb0a2e26742c45cac29a8295614f53b48513
private theorem closed_a : ClosedState 0 238 (0x2004c010000000000000000000000000, 0xd0030000400000000000000000000000) :=
  (br 115 (br 132 (br 87 k_a_0 (br 84 k_a_1 (br 91 k_a_2 k_a_3))) (br 134 (br 144 k_a_4 k_a_5) (br 138 k_a_6 (br 144 (br 131 k_a_7 (br 141 k_a_8 (br 133 k_a_9 k_a_10))) (br 142 k_a_11 k_a_12))))) (br 121 (br 130 k_a_13 (br 134 k_a_14 (br 138 k_a_15 k_a_16))) (br 130 (br 83 (br 147 k_a_17 (br 141 k_a_18 (br 138 k_a_19 k_a_20))) (br 84 (br 104 k_a_21 k_a_22) (br 85 (br 148 k_a_23 (br 138 k_a_24 k_a_25)) (br 87 (br 55 k_a_26 (br 61 k_a_27 k_a_28)) (br 96 k_a_29 (br 88 k_a_30 k_a_31)))))) (br 133 (br 134 k_a_32 (br 116 (br 138 k_a_33 (br 142 k_a_34 k_a_35)) (br 132 (br 92 k_a_36 (br 82 k_a_37 k_a_38)) (br 144 (br 154 k_a_39 (br 158 k_a_40 (br 170 k_a_41 (br 138 k_a_42 (br 142 k_a_43 k_a_44))))) (br 146 k_a_45 (br 138 k_a_46 k_a_47)))))) (br 142 (br 129 (br 79 k_a_48 (br 101 k_a_49 (br 83 k_a_50 k_a_51))) (br 141 (br 101 k_a_52 k_a_53) (br 131 k_a_54 (br 132 k_a_55 (br 134 k_a_56 (br 135 k_a_57 (br 137 k_a_58 (br 67 k_a_59 k_a_60)))))))) (br 145 (br 116 k_a_61 (br 132 (br 148 k_a_62 (br 143 k_a_63 k_a_64)) (br 134 k_a_65 (br 138 (br 137 k_a_66 k_a_67) k_a_68)))) (br 134 k_a_69 (br 132 k_a_70 (br 138 k_a_71 k_a_72)))))))))

private lemma k_b_0 : ClosedState 0 238 (0x22018c010000000000000000000000000, 0xd0070000400000000000000000000000) := k 8 15 0x51412526a8a9074ec9b04d4cd18c24466a420c6929720fe12509b4c5152224896213526c8095a12660807b484889225281fc53049515262898a522c0314547326cb1062a4a07b245212e41368a95a113244c127c29c0c67ba424941514949d09113a8a9620cd13526d152b4a315d26a18a7b84ed37038a8a4d513404202aea2208d4442344389307320c1269b9469aa2a1211251949106b1e4224244448711ac5184543c8d64da7612b53c98a225049f090a3611a3153715f011c6d0a8a6e32ea2ae22a2a68aa1c4510124a10ca2be4fd1b1543890e9a8404f7162a081545109592545490a8a049545095151372a6908e69d916578106262236a381d4670fe9a9368a95a2e4c7
private lemma k_b_1 : ClosedState 0 238 (0x62010c010000000000000000000000000, 0xd00f0000400000000000000000000000) := k 8 16 0x13f2661594fc13ea9a86a3a2a266928169705bb0a992aa88a9a860a71ec304ab4cc22c63a6a8a807d5749d18299a4a9d8a48aa93545427460a4a11112610628e4da2a29e8f9561511f44d82721f8fa26cab146588146588c71dc27e0d224d574549293653a6248813c47c9311527d5311f4bc12297815648a6a4cd1523e1151b51b53c13e8a824d5347d4501dd514bc14f1cc55a6a07b1b5334540ee99a4a9d95e032c9554429a48a720fa9a96231406f4dca30a3aa64f84dc4a8e214726c9d9374c49984189b4d4ab04fa6218e9a82acb113e3f89b2b41b44dd3526257a2a04d5332468a956039a9297808e9d9232ad1505252f5448a93a58a22037a5ea885580f64e8ee57a66929d613e08728c13aa887712f4dc9f2c425e3382c4448e229e62a6e30e4395e0c70c21e53508da2a4cc9b12f3bcad44c03ba4a99a2224646c18c1dc4aa4644d3328e9c848c11277a3e558ad514a5
private lemma k_b_2 : ClosedState 0 238 (0x1022010c010000000000000000000000000, 0x4d00f0000400000000000000000000000) := k 9 16 0x1569591b14e092abe5ec9b075a4a4ac8d4cc4c48da020758952c499a561d69782bc5398a25e80aaa02aa76959235342e289a4aa8814a46a660579d62549d0eb29a27644c0af65d4f2269791b4d49296222626a26e8993b2bc0be5189293e5c98a24653aa248846c369260914d49f1232562460aeaa2d69654ac99a92256aa820e4fc9f156c2a6a5c8a4848aa214e9a89aa6618a9284f8a706307118a2749f28c14e4682457d26e9a8711ec4d4ab2e453c15e289014ac156a4a6618557d2526d3b018c5f28c0a48ca958fe4f825483a6a1255d5332ac4ac2563fa920952ac5ca6a58826a999254ec4ed2b2bceb05ca8e28e18e156aba7617287ada0489562bc9b1892e42443c8ea0a751c29d3b1b42c4244ab255354c5150137524a9a2a51d3b1ec04d13c1394204d4549905444d1fc9d0a7049a6a1368a9320490c23d8505511fc9d09b29463095a2a25613b25e4ad330af8f680aba1b10dd1526c2624d88a8ea24d3525426a1fd1522cab02753b1dc26a468da5789284bd351254cca70ab04e94609a244ab18c09b4ec7b09d21cc703da6a36a2a5c99a2760ba8c6559260eb27c31c751370cd1d63f89589daea4d9561125789989ba7653a2a09b9224f84981f93e5781dc9b8e60ca9222151524a5ca7615e2951331521
private lemma k_b_3 : ClosedState 0 238 (0x22010c010000000000000000000000000, 0x104d00f0000400000000000000000000000) := k 8 14 0x9a94629c29c4d43693e07f1e4a556c24c3342ac9305197262ae21560e6538c553429c1463c98a9aa661352ac1e4244ab095853b2aa298a52805d54436ae2a29727b84c4910b10608a50ee3d94e16249831c652ad3304494e089514ab0b90329565c59704e9d69faa20558b927e488cd5453547c08fae248a8a13e14cb90b93acc54940fe5189f0a795527c21cc72b41162a861000a6e03b4dd5f1fc2b441a6a5580eb28a3fa92a88ab82aec29751b462a9227e14e3185398e0f24faa21992a25fd4f26e90a6a13f4ac55ceb0915140ae95811a6e2ca1229aa8a0874ac56a76a8b1209f0bc1644d4a318e0a88e22383b0bc27cab8a6a783a80aa214571fc0fe3688521ca313e31d2b564b902f8991065c84e8ad28c24a5955f025465256a88e20a1256178ad4d4ab12108d224a733515
private lemma k_b_4 : ClosedState 0 238 (0x2090c010000000010000000000000000, 0x2d0070000400000000000000000000000) := k 8 15 0xb643c2aa48836847c7727447ce089a98a0a08990b23e98a0ac080455c53342c3044884d8216ccac25245510b09147da527423e332ac961304894145242b51313608229c44c8594d604525311dc10415424b2207d13622844cc289219c55604a109b15615626cb901560a8aa0c58161423602855842cbb15602b02cc90a10516e4e8ab0828ee4d89da2660a5207729c0ee538ab1842b416130a5595a308c52151d51413e7b822c2146093e31d3b4a40ad16e9d93e2852309111328400bc5b22cb91427b93e1221762b49b0692e4a70910732e4136308c129cab04a489053c9f14e3681f8f25c89b22c6096e85829c24cab3dc23a55a520ad90e1fcf711d29c63a468d8262a292542c514534934a50f484024c4a95a26d1d44c12626d2109b4950b2dccd
private lemma k_b_5 : ClosedState 0 238 (0x2010c018000000010000000000000000, 0x2d0870000400000000000000000000000) := k 9 17 0x568b702ac150ab12b2368a90f594851450b7525271450214515fc2854319d28692a2a09d455074ec9b0a1029a920aa274a123e5584484e942404b73ac112274cf08704f88753c939365683ad5306148413a50a2a5b8c144c10e8d91308f8c219e42a42008aa19362b4cf10e428a4813eac9490cf16e008da19e42b0250a2a5c80ab2154345400f587514aaa768a843cb747c8908f89f21c14626ccd077484b708f8c212a429568082548504f8ab22c26d1b454122a4a425d826c3e8d213622a41d3b1ec4f94e8e82ed2124a47428aa18c10a193b22d2b27e2ae30e0a7245a7143665914d419414223c530eb1dd7305c845b02ab93f4ac2da4d55753d49099ae226e56c1814753b10aab8a15145ac5cc95b12a488eaaa90808d604b9214156758a79725087593f182b58758b949529454286a984ea9209513a29d491a422c2b48715650a3615714290a0e9189092700448c6a18be1fc9b1425d810a94824231a8667936264b909b23a56a3609f13a43811695841a362893608318c21c02ab495922c18ca33342622895926cad01ac4713e45804db569d9121fc8b04aa924e99a5b8c145412144c30621a4e4d813e9390e23a0894848aa4e4d976041a4e31847428d2711d44d1526cad404e716909b05b89275a521010d2cc8bb1560999d69191f0096508ad48c8d9d626c1d091aee226a98aa4e84e922a287585fc8d8c64382629f90a1849b05509f2443aca1127274bb13104a4850f57b09d9d69a95603392a2a84593621cb703b92253a2a09b29c558b730505
private lemma k_b_6 : ClosedState 0 238 (0x100002010c090000000010000000000000000, 0x2d0870008400000000000000000000000) := k 7 13 0x558ad33416e508ad44c5149aa3641c0a72ac899220448a722c42a7644c9b069581226be836a821135f4b88a097d66c22d850ec08b1b4a117d215432e42b42ce339562dccd42c4c40a71ccab1360691cc419723350b0790932a6b790b43c1562dccd4052f027659d4307942c9b2e41532449b08383ca164d89f2e4bb39c22c22c1d88d90b48c21673a8613606d06d10ac094220e738a61cd4f050d1521e45a765c826cbb44d29
private lemma k_b_7 : ClosedState 0 238 (0x100002018c010000000010000000000000000, 0x2d0870088400000000000000000000000) := k 7 14 0x7e2243c839844a022528a8398948f246d1d11510b0d646c954c41e423a8da525c976039a2a42c4a41cc8747445480a625d805a4887f42c839724f81dcbb09116e16e9d93609524444807d22c3f10b32c910caa924548d31442c1dc913042163e96e8e826d0b20e5c94e05522413b2248b26c0c6ac285907244449760aa0f75549284d4928f24fd4342c4749aa0e5c9460551294d428c8519a5c81f46d2dca1
private lemma k_b_8 : ClosedState 0 238 (0x100202010c010000000010000000000000000, 0x2d08f0088400000000000000000000000) := k 8 15 0x508304a713e8e8254a713e13b07713e5195a2ed131cc18aa28af8a202b1f40775151d3146094e089ae29f86328c1d48a8a70478691961ea3a559220abb1e8e84a54949c2dd870ad0584048692345b2dc539160ee1bc4f8899312ec15a3b94e2ad3f039a7609da924c43d24e8a88e842a76949824d8555610b714ea18928fa04a4b716c34a7605707e36942215870285610ec285436640da9481844894e1131f5275140655f54515f11aa4a2a5553f013b2843085190aa192f4a462a8a1296146141941941d5f5451315a515149554f705b05b4a4b889d80b387e4596e9d8b6215430a706927c3b1e4b9024c8b2b413f59c671552dcab0558de24e1bc0fc4488d2dc8b28ccd
private lemma k_b_9 : ClosedState 0 238 (0x100002010c010000000010000000000000000, 0x22d08f0088400000000000000000000000) := k 9 16 0x1262ac5684ec9f15a8982ad832de83804bd7326cc5214449760aa1e46689509b04da8a309125b825e4c57324c28ac284284394629d833429d95a13b2b44a95680826e54c930852ad57060d6b0b7b0a306caabe95827c53abe03f90a1e9569b8afa4ea482aea19535b45a5350539160afb12136a1ada6156f17f5a493a920b722c54d831132ae2ae16711357ca9916c3b02daa8a9da2a05c9463053b0931ee80854c322b6a6260a2a1268da6609b13e6082361761fd152e4ab051a3a4f90a05586d0fa6088d474930b712628c2b4850326439ee51814ec08c0adaa485c48b4d57f07bb0230aa493550d150ad0a327c11628c932dd130ae816e32916a2b0e15a60a1e9d8518ab47c0fa538a31566585b8ab09a85158103fb0203160591525152e4514eb1b41725251507f0aaa290a50a5217615728c18a9d93e284f706d1354ec65a522263342e2af853aaec4850a522520b5a9e94b0212922c3dd855c595053cab9264ac4ac50d5f4ed854742ec156af9d61466680b773d5f0bc30a5c9460d21724595612253a3a0876640a15fd4f6042b65cb0a94a9226644c0a3156a490a26609150c99abe49a3a4a55505ccbfabe55d91312153624285995b40ad4ed131d6b8a6a8a89a866aaa14960cb7a3a8388e8b90514aaabe4d47f2ac568a146d23
private lemma k_b_10 : ClosedState 0 238 (0x2010c010000000010000000000000000, 0x10002d0870008400000000000000000000000) := k 9 17 0x56426c75b625d8564989760989762ad4528c4908e8248ee07a4d83181247711ea29465d80526c5532365d8a72c447410b4c58f1a4ab2442b41322b4eb1229b848aa63ca2a0cf04c50b23a3981a46b244ab079146146b896e8a99a0cd0cd5150b23628a0cd5150b1ce9893500c64d8ad1568090a16b1411241560ead28099a3051d028c55a9298828c1ea7649c9b050d4526aac93133426c1fcb714528c0de428428a31c4ab4742b423a0e22f87f26c1369a90e5d84e83c99a5b9ce0ab3347583dc870b71826680f4b73ad4948d154ac0ab51485066a3a39d1f029eb09575151d014241b065d82dc5728d271014fd0b07396209892739c9b13a04d4948623697250976042c94a86298690bf8927393603a99a208872641123493a5b8104a111210e5681fd452e416cb728c20c194b92b21220d22155706950d1d0f742c949568a823a739762ad1b0a317210e4d82ed15016f14d3b1822d96e4d89142d0f22c01cd0142c829762ac8510b10b5149d042d3b41419d1cc9b4a4c102aa575bb5654510b5242a64d842a862924ed0b048a164ece74c42e42142e555292aca461ce9285147304718a26c87022ca11b4b94a515042c879762ac85083aba4e811d49c9b42c879821312544ec9393605b5940a620d591b44897227616e75808a508da5ca520bb26c0a1976458d206642a92093916a18358c51cc224a34ed1d0369723ac33217f22d8158c3021f8994fd490b79453ad2948c1768e8429361592ec9139d154ac1ee8581725d8a1916cc85682b5131cc7589210e2e56907386d51432211e859054ec2c4e75a42161584d8b919439c954c458c29c32895514a9a924884a84393b2b45b8b91e5154d49f
private lemma k_b_11 : ClosedState 0 238 (0x2090c010000004200000000000000000, 0x2d0070000400000010000000000000000) := k 6 9 0x18a8d826c538b7514069294912ad0b10b0538c52c485a4626249d1f4141768990511b3dc3dc90a1614e62a3a0210b21362aaa20ab22626d512442841369a94d4ec8e8eb48511
private lemma k_b_12 : ClosedState 0 238 (0x2010c018000004200000000000000000, 0x2d0870000400000010000000000000000) := k 8 14 0x3d21c668eb0ab15a0a71144699a44c2924fd8949d8104e90e16e759271251505b8ad11348c11f334b71829da2a02ec5b8aa8aa6a809ce0c108da3e33d452724e81dc5519b1a447d6509b54c3ac042488716041229aacec48a99230914d53911346d150b715680a0a066aa23888f866a2a123454eb21e5b808daa64da2a9897613653a22222112b7844a3e1112629d94526e0691325b88d54c18751491182a481a45509b1561889148406910e4d9761fc538923021891541cc8985290853a22305671350ab05196e2b45510a908559223059b45422a484e700d221cbb4ac9b132678ab4051d
private lemma k_b_13 : ClosedState 0 238 (0x2010c010000004200000000000000000, 0x2d0870008400000010000000000000000) := k 9 15 0x2ac26cb103d3155128a82889945474910569d60991941951b21c0abaa65151d050a8a9390e0ad28c194568c67580692ec28cad514650b115a399362a8a49131360ee1ce48cbb19e58815c690318ae0afa9e988ea299560ee5392209b15a3982b4eb1229b829c9b15a8d8f28a8444510a62224544454f2ac01d56554451454ad33414549c2ca50d454c49aa160989762dd35051a62156668306c494313a3287326d0b02a8692dc2dc2a6c095666a468a87b81462dd4549c2dceb4042ec4d4a28ca1cc0a28bb6c46924415ccd2ad15026d1509b39cbb0428d255a368e813126c75aba4e81493ac9d2dc1444884d4491628e97602b90b474912ad1504fc912accd4452b05298a2dc23e5284d86d22a2628d9760ae5ba6a04d96e2951350419a0cf14d352ac628bb444314334a08175515142b4a28eb4d51b062a9a88814610a6a14615a2aceb135334625270a415675818cab1826688a8aa4618a0a316e44a260a514e14129a8890f2256f33c10aaa8af875893abe5cd8309b83ab7a8a09b215690b710e1762dc9b1462ad950a714a2ac7d093aaa31a1855fc60d7d514aaabe13b256a29555bc1a5756c50106695629c4d80de50c630492dcab0870ee5383993614829c5d00c53104d8f7605450ab5545d1242ac608a225629c2dc9b1a5b14551d0a719e0348c65385d99ea9828c2ec5b8a213667a8a3285691e0690694749113f2aa6683a8cd294ab42d21
private lemma k_b_14 : ClosedState 0 238 (0x40000002010c010000080200000000000000000, 0x2d0070000400004010000000000000000) := k 8 15 0x23a1291043e8a14ec0b61f4949728589b87d0210fa01e508ad4a513023845092568a14040b714c2397232c26228840451162cc8b9024c51194216988b10557f02895ea1890a7256829c4055d1043891a13b019eb9b329192964453d112e41c4af284142288888578b76c431042c314c488ad24ca2a011d4f4441a4652e42e48d0439ce0d65795a07d1365d826cb7024c571f4af2342262d80fd291374551115e5c803529d3b16cad4842425c82895a126899054e479014a62a469091d02ad3b1ce90890a4a8582ac3ac578a11f5511275150503687d56c2bc2e2ba95d4ec85a7a05c8ca0ca46a424ad514444ecaf82e47101297647a9e0d62852b05d85e511286188515f53d0c50c5196a285141c4150d2628124250fe4d88f2ec1440a85b15e5c85c956328348c50888b60da509722bc8d45491
private lemma k_b_15 : ClosedState 0 238 (0x2010c018000080200000000000000000, 0x4000002d0070000400004010000000000000000) := k 7 17 0x891769482dc6b03694226242808a988a11b40ba4487f0e66089d5fc2144ea4a1371ad394a421429c3998214e524739228e8448b91275cc2243129395f5cc1303f90e2e43995a91a2a085089a2a49ce747412726e90913215294041a40ba6086d284274854142be53c54c51a562a2292af93f48c26248a6e8a81362e88d24442a4288822453a2a14e2e4cf08aa720da50823ac2ac242a521722a65d8a74450f
private lemma k_b_16 : ClosedState 0 238 (0x2090c010000080200000000000000000, 0x4000002d0070008400004010000000000000000) := k 7 13 0x127514aa9ee9089c87b96515f276bf830ab3a769ca8a5343ad254a416f4ec4ed294844ed3947427447447489a7614e1d6af83ea6e91a7249d050528bb10a0853145da424e53d13b13b44d2943c4a42c2076a1a520a194b4ed6714b43ca70b92dd2108990a1452ba9d824442a8a5556f067d4527a9dace9081263d92b24690a3a7ba160ae93a8782ec5794a49414e3153b0bb4dc9592227a1946d091a6e21c8548511
private lemma k_b_17 : ClosedState 0 238 (0x2010c010000080200000000000000000, 0x4000002d0870008400004010000000000000000) := k 9 18 0x5292713b24e4dd250579054dc24e7381cd7f08728d294ec4dc4385097291a2a05d90a528b9023c1749b2445ca628a804c470b968c4545fd2958d271150914152342c0ad5545c5510f74e51512324a49d0512324e85a2603148c42c2263ad23252a893a10b4c424a48c519229da2a8881d6a290a28a0d63989d1310368b65c89d839c250a19390c46d182a295e3ad2913b10e57c9383dc6b01e448b4aa4a62bf84d8215491141e4608b2c48578262579724dc6d5d51d02d8a12e453ceb48d1501d89b05691d2624d9ce8a80a6ba8da2441b4328735140fa3193a9384285882d8a12e51513b4a4f742c49c21450a528789f8eb0b90eb5749d05c842942c384ed5d0650b91b43ac9d57c29ed3a1e5b88e9ce02bcb74ec6b4dd154452b02b0578ae0c6328ad2241743291a0eb4f418aaf93f4ec9589e82343fa7a8e81fa9e9b8234251270c489d95f5f551112a28ca2941f43298a8581531942e9763053d09d94e0e693a160bb12b2e5734450f05d8c162410b514655441f41ac0c4528c63298a89811157d7d14315329ea28a2a920b99895155f0eb5446b01791e2e53165415628d0b0af4455d1942ec578208890859762bc650a19762bc356545d45491018892182284124c52ec11e294509760652bcc50bc11c18cf719e314571270eb18c0312bc6526c2bcc522407d194530764990a0c614947415e1fa222b81646305d8af4c456aa63988a8578ad2941762b4a510a248528ae90a2b8a88ca9488886506b12b10e468ad454115512e41762b45123c790224530923184887d13b292122af953604252a19395f40900a1605292b43e885816e3e8eb2251308e90b22450a02d2a8a228248911420a1654d886a1140342e49486a11d0246501ac2868e9110c4b91e45088ad281110fc24882244b901f8825b91a8a828c6311a42815e29c41044c57aaa574412e48d145174c51b521
private lemma k_b_18 : ClosedState 0 238 (0x2010c018000000200000000000000000, 0x2d0070000400084010000000000000000) := k 9 17 0x8aa923b8274449395149e8274870f68a8274ad0772dd134ec08557d1b22a5581ac4dc85137256a98a283d86353d1b05343cb933c0be0ca48826234861214b926c0d24694e026501226ab8ee19e8f96e1d623e8a818c8546cab08907333c0b74848907333d152269da3a04e8a71ecb908909129c256418a357c1222853554cab0990328624e8959130791321885da9e4d811c1543f26c8904d8ab484832dc43cb980895749aa3643d6318c11560d2b20ccf4444d415a4e83d94e9d8106309321de28c1893a5b82453133d050668eb5441d4224518a75552104894e2e43322448d028d2160c891721f82ec9d091112558a70ab0a73345c8876d45504494e1422ca21c3d8760630bc8f14e5c811ea48c626a19b525891ed270ab3ad730b70630412dceb09d21c1849097256a2a13f1840612e49d156a4827a53a9234855853cb933ca10a70fe1721723ad1527aa8829d3d3bd1146c0b749c8703fa3a26a939220fe1562dc46c262c491b514285514f452515274eb4142b45d81d6a993a22a49c9912128cb70a312904795a28d151d41722b51f2746344d2309904e8994548915712101ac470ee8aa7649c4326c4044d8fa0750fe8a83a93a0750fe8a84d515404870288439424c515334ad04544052149c22a328888ea4889d26c1a4a12ec226508ad304e7
private lemma k_b_19 : ClosedState 0 238 (0x2090c010000000200000000000000000, 0x2d0070008400084010000000000000000) := k 9 14 0x485270f624d1d11f414242628b14444f457c568b124c104a112741418a90a22918949110911421365685298a07318c4fd232e52105ca422468e9ee27618c49a1e8585749d09d94e47d2111d04289321c7ba5209d14e9e8172af93f21d29098a4226e8e9ee91a3627e4e428a7589fa7291a0a105252538a2824c5f53c02f50cab891a7e3994e90824c246ca885294514b94840d24889d9234851d3dd0b2ac2c29d890a3a1722429183b85687d1d649a5289808d2e4ad1360b91f4ab48424d0f42c2741364e8c14e505013631aba878448a715690a225b847494a3608957c2c42c5771f4b709d0c4a3e8292915705c90a244a50a292544c5c94202fa9e2dc572ac4c48e94e9081bca114527428a528ab14e9091d3dc23aa1a1e8597613702390e948589214451b09320a07b8085290ae3354f24d1357cb702142fe908f76154151409161545066b0a9c80f6179ee90a3a24a47c4e51341418a0ca44c93485114ecaf
private lemma k_b_20 : ClosedState 0 238 (0x100002018c010000000200000000000000000, 0x2d0870008400084010000000000000000) := k 7 15 0x10e8e92211b32c538474cf11d29c792942240ca028892328de24e3a92223a449362364442928d88d90b4c4938f2214a50a5284bb09589ba524ed830850851cd73028c5304d8a754c7311e9d811a329362452b17349d15041b060853141a49b51498a3614f23a9b91b4440ca1a43d8a209da9ee587e17109ca282a89b14443afe06f54c8344caf0cb050a16538af30414629d3702a9460092bc62a523281d4570af04926d29234b7
private lemma k_b_21 : ClosedState 0 238 (0x100202010c010000000200000000000000000, 0x2d08f0008400084010000000000000000) := k 8 14 0x2ae25804e0cc8f172258d21123789885146313642818c398ca4894a0da05d1bc528560448ba379365084ec51056a760ad4ec6313119a3aaa60bb29418c9b4a43045691e0b603dc3f15aa1ac2208319365c94e14a0c608f214a519a56807e15c6f0378b63aa865c94608d0e65381427b91e0825397214a0e64d9766784fc5f05f1540fe0780ad8917d4f042a8a1066691d19c0fa1ed77014324ca985e044926a1b0eaf93f18d3b0a10a104915423aae3994e027e1557729c14ccf48c958e60478d20d28e92213565453c852944540c242a3a5ca767b9560ea3341363e8cd2240924d91a1361430fc0c41a43aa9e4d89389b29c7908f8b65687d2e4b7
private lemma k_b_22 : ClosedState 0 238 (0x100002010c010000000200000000000000000, 0x22d08f0008400084010000000000000000) := k 9 18 0xa50a5aee4eca309b0eb51418a3c94aa984dc4ecad2342b553043c4690e1ed3b05195e5b857926bf8468155452aaa9a728a8136a995e01d95e15e32c5554c930b69775fc9c85182bc658aaa9a6a03dcaf2b5535153b44c50c155530578528318aa3148714ea992603b1ee578142a995e2954533d1b0a3014a9aa76cd91a02b45588d18c85294284eb05b8a708ac3936a9a0226a0c98cabdabe292a980ae5299e15e55a560931b431485015ac38e63c84990a5289e82989ea6e328578ad1cc8d0a289b18c0c23296e44a76056a8a15e1cc7b16e9da4e1430ab54cb709b1566782acad0cf5ec2724493115aa992b4dc59c13559d871eea9815651a922fea9812656b0e1722ad9105b95644a86af8b784e49eaea5a4ad1754c54f039ada5a41352bc56b8630419455b021088f55d3b05cd4908755d3b49d1505b8a53145d810e24ca70a332d3b0571725ba2a0a31969d89d96e9480f24998a2e42345b8b929c0b91a54326ccf43c2bc568568b900bcf71ec4395e07b8f6579969d80ca569260af8ae4488d28c4d96e898af821414a628ca2b4538f754c930f70f76040a73144daa626ea1a9215e6599e8da3a0a31fc0c42aaa605504395e29cc511aa992614e0891ec1cc932bc29c5785190e5c80523a86524429ca509314e2a9569d826c538f226e0934dc6508a8aa5591213629c26d4f234b705784495611d29466b264999e8882ed7305dae649829e3f9561374f4a75240912ec2f94e658104890852e41229e86691253811223a3ad891a49110a5585580daa290e2e5570a313914357ca7a3a9d95a04799a49d350eb4a4a14540a34dca080a54f51d57cab11d2ec7f01d45388d1e4449462acb711d042972518a531511011c872ec0824483dc5f29421cb928c5080510c23688d1949308728cad44d23
private lemma k_b_23 : ClosedState 0 238 (0x2010c010000000200000000000000000, 0x10002d0870008400084010000000000000000) := k 9 17 0x13a5fd2904ca7610a7b8a2a4e8e810a5ca8a05c830ac242855922a2a3a04e9362b29291d2ec404474808ae51a4e0a3514136ae81271a4bb15a4d8a5515014fd0b01b4732bc0c63296e1451940a23689b0911425d8e69a8be945091202b482ae5d5530af57cab0e6ac8518678a326c3b826cc89223058952419e13228cb72e42e49a95698a3a13a28c474ab0b71566688e94505d8a315aa28ca2749b003f14cb74ec5b02f8cf5448504e976509728581569d8cf21c53c53caf95e5b84ec85b6216e3dc18c5456739c9fa8a13610a5caf60a32629d9d6bf84ec4d8ab1540f759cafa6a56a721370e726c558aa17d2e4a2aba92a520c21d62e49d016cb9544990b10594ab90e1ed452e40ee2a82e5512b2c496e5185082c8438a60ae4185f2e42e421559474ab09104890e5c97691a2a07587a2e609215651aba4e8558af3353f0eb2ae554055ae2a8a762a29a8aa2aa2c655d4902388928c2da7615f2dc579d6c489a93f1352e42dc0ca1dc89142578b94ec0632745196e75aba07596e4e87309d20c0298ca26d4f2dc439729888e826c9d2c421cb9156b9a2a8887b95f054cf71cc54c3590600ea18a2a4d8b12445088e9111f459c4d49f91f515852ece7053053047c5f0d63e8892ec4d8c667a3624e13b24e4d82ed593125ca2a0ad09d1824da7a8081725d814c5b2dd530bf9614ec859469485d83ad4d24a0652dc5daba4e828cb104ed2926c5c96e2ed154450f
private lemma k_b_24 : ClosedState 0 238 (0x42010c010000004000000000000000000, 0x2d0070000400000210000000000000000) := k 8 13 0x16744c1220a742c899368a9114c40569469ba262721e4a548c4ed27097a264cc4cc9c926024cb148c8ea7249c9f088aa61364e88f29c30422275939274b70275112469f88ea72559de05257b1a40ce9993b2149b1de0939364f84f89993926ccf1565d80a30aea88aa8a8021574491dc08a3b9424e96e0cf1440ee4d81454523ab3953404ad04d96e2b4c109100d29d8f62ad331464d94e6382c449c8702b58719c8d9d614e06726c26c7708392620c730b114e2ac872ec162758fe02ba8a75805b8ca288eea2936518aa09b2ec3f8f28a87599111b4cca385d8ab11b6f402429dbd1622a89389b5755109b93e11157c6790b2ec3ac9895612726c9894e08d962284519760a49591a4eb0654c4ab13129c290559d61762c5275751500aa989132ec1dca74554524535
private lemma k_b_25 : ClosedState 0 238 (0x12010c010000004000000000000000000, 0x6d0070000400000210000000000000000) := k 9 16 0x26d310a548428a9881fd451562dd2133409b5141272eca50da9a85ba769080c7155350638aa0c760d4749c2153b26d15052a4216e28d3544ce704da4e4dc4543f93324eb3822698936a984384d8a32dc5588d8a095a1d5644c2821c9b13e5d8a1956a290a0a29592ec9b0852ac0873dd81262525b10ab265150c723660a5622a276c297d0790a9a6649d1510aaa84ed8508560457c15642b063025256f0745f4395141362dd554c44dc1dd4d04d96e2a8126538b726cc108705f0924d8a31564281362ad8719c2ad1b33595039c3988f1e54d049d752fac8981514262156c19a1655491f4051b06ca8b215632a18b0212b605850558368428ba05401604c2851829431182298651642ac53c1105517d30a15401604306c0a9234a8a0e753c39c490f2aab62908266cc889a62ba81ced897636828a5d8c721c19ceb04914f17557c5d5576c4228aa04c8ad3ad371e5154d51d09385599a0b5ac69f93351413a3049b073936295454c44cd1d4ac53ca4866899927474beaaa0ab1cc2accd574131305131953340ab544cd09b3057d12b2768ea8a9093542c13e1554d08796e0230555d5314ac13146cab16e0f610e2b84ccb75d52b13e75aba26a0d22660ab57c07908c9d0aa5ba560f24f9354c44c460c525314ac155354749b0558b74c40aea625249d2dc01dc63275532dcbb4ac1543ca6a75a2a15d2662ea8a93a146031275332ac06757c4915d1c407f4ac8f847c89b2a25644d755348ea6606e8a96e29cc733511
private lemma k_b_26 : ClosedState 0 238 (0x1002010c010000004000000000000000000, 0x7d0070000400000210000000000000000) := k 9 16 0xca8ca85a2a80552ca31da94aceb0919761d65ba26a6843d2b10f02dc770852b07b19e63a620ef2ec3bcab0c70a89760c69990f4ac9796e75aba075a564d81686957d5d4162958ef65531095936a682ad2b09d17513a0714fc27d5d224bb05589f0c44d4cb2c4eb08f12327c0751dc4da6a246a697689aa24885582ac52a9e0ab5752b26c27e4dc19e4886d4d404f98e4d8f2a69760fa1b4b744c1351d40b42ea3a922a897675842842ccf05590aa094d2251d48425685864ca9b620bb156cd87619d350909352ac5388d84dc552369a81ec3f8aa63b62027c532ec53a6abca3a0a4867145351310638da15646c339229a805551c53d35292c287695a3a4383989098e2564cc075144914d4ab09d2dc244b109d91b4d44cc1245115f0baa66558b75bcc70248b70912ac514ad3103380ab14e2898e46d751543ca6a0baa8e9593b5541441e48d87aa4a3a4d84c49182ba248794c42aa564e80e69593554c1425b89f31cbb00ce3d89b4cc9d98e0691d4020c531a4c72ec554d4ab03d80f9365b8bb021c552443fa6a589d68a81362a826c5509b29241d914ec918f62ba20e0750c49110a4d83a84d93a06b2ba4882790a678874ac4540371ec4ad4d23a1888526cc7024d1503386224ccf13f0a754d0b1cc1c41ac1ec5106b1c5150730531a4752441ac499469a95603c8998eb0855d0a89d68a93a133274ab02751f03ac312754d23a9980aa95aa25251531c18e0ce55a2a15699a6a0a703a83d8831541e9461fc51545212dccd
private lemma k_b_27 : ClosedState 0 238 (0x40002010c010000004000000000000000000, 0x107d0070000400000210000000000000000) := k 9 16 0x9b1792244e42ad79060cbb156bc912c09221362dc539820850cf1129d93623553026c939224c515072a48505450c14cc938a28c146c17660a0e02acf72455500c4552ec0b126c55b020b11a42acf76c4910b13054906098e163244ab564276ce854c1365588a0a4491435f565147554564aab5a0ca2c654d9d05585aaaa9298a2a9580dad89625142365d80c4eb10e9888d8a49593225d81360e655b6218a622a83585589f2ec564a706b1592ec564a71441ac13e2989b2ec53af20558aa46db12c41592ac53b125241ac2b2524510ab1a4bb14ed8a6248a2a014db11a4ab02ad9b169125154c4a099a0569328a8989223ca6a11f11f5a49102c50f23648a7216e2b4cd3bc42c8d829c73a360a26640b581072da9a155413e89a9a1c90c4334c15040c43acc11391e44503381e4670c431cc126c0ab61c673341e4eb0bb0c10871dc4d94e0f61cc42850ca7aea338246859227b95603485155c9313928a9d95a1484f81545d19c2be3384f9ee348334ab1644d415629d8719c2acf714415a2a8510b260b628a87b8294490623981e4a509129d1b31521
private lemma k_b_28 : ClosedState 0 238 (0x100002010c010000004000000000000000000, 0x4107d0070000400000210000000000000000) := k 8 14 0x26e39aba5144c51b04d8a74d4136335515140c74d4b714a8982be4d96e29c09b4c4bb14e9aa2a41ce70eb2820a70baa8a8a0ad4c475a6a0ad05a298a895b22424819a5b9461222eca50cf2b57115305daa6398c75341376a4aa9ee33c16e7b8bb54462a8a2b616e19e56aa29aa261225d43ac66a920538522ea8a16d2a21081d6a2b0a1736656d0a41543ac29ada544454d41229b8ba97f53c0aa5b4a10a32b51302a9d60a314c3299a22ae28a86792741d231b92e60930c412629c56aa2608c54ec1225d8ad33c2625d44ed1528a5383dc9fa620ea8997614e33cad0124a7244c554c0a54c4bb15a16e176305b509116e09f1265d9361765185b82482256aa20a98b727c51afa1762dd354554519414e49c28451a265d833c528e65691e01d4671a4214658a74c491151018aae47d3f33426a18951489244a52ad0b
private lemma k_b_29 : ClosedState 0 238 (0x2010c010000004000000000000000000, 0x14107d0070000400000210000000000000000) := k 9 16 0x63831c4ad5d57d270a48564514ac4ad5f49c9b04196e0a88a21c4b731ccd0334b71826382dc9b4ad3b04d8519b1079544512b40e606523c53996489620e60ac8a24883190eaf84f849c5526c0baaa21d55f06333c51245312ec0a318e328aa113092af8c7334b74d427e63866a562260cd4fcc7256aa827ecc848a8ab8a6a18e4d427e639351cc1752ed3503a89f2ed792440ab614a285184533261565015d8155c2ac995c52b07106396e29d9b4d4cd02dc568ee0aa2c45d9429584888f8c8aae26eba91b0c4b2a6a7584dc1dc50b06276cd9634d527544029346b89654ac2ae9591f4d430a554144ce955594b8a56063544b683db229a99a046a7e63831d1f4d5134e431c2dd2b09102d8ca58818cbb034aa658a5616e639d626a18931c545355cd27525231450850a78b11dc910a1a8a4da621132452309d1491ce9882dc6910a39c1cc5589d4ec939360652dc558c13352b06913612228ccd0a78ca2263980aa349762ac910164731465599aa280399629d9360b12ec50cab4c4910ab335534d50b
private lemma k_b_30 : ClosedState 0 238 (0x40000002010c010000080000000000000000000, 0x2d0070000400004210000000000000000) := k 9 16 0x20c4995e1fc0cf1041095e15e5191a1f415e1fc452840b928c1f02b4eb10e3f8bb19c11a948949451940e2628e60aeb1e90858a3a444b92bc28c2ec870508e61068e856a52579ee8a832caf11a0418d633caf0fe5685789b92903f8b685a6215e03f88f094510d23688d444b900d63f8fa26cb70398fa26caf18708356c082b0822ae23289f86a0af41c208b48ca23515020c2d0c5512e41f44dc44465a525d8889725284697304d0a306a4688f4ecad48410722a5c8578a5172b88e212717b332898b6a2a94a429c8f205c89dac2a3a0e0b156d0509c8e71a56755321609ca4615e9382bd7344c7d00c4b115e2ad752ba32a0a1254fd115441ee2680bb15ecd89a1a8fa15e1722bc2508591166c4d19427642d1120e9e85d8a705295344489a6e02d194ae888ab642cb93152105d87b2e426e358398ee28869111051d1d20a9d90b2ac09b5dcb109b08f2ec7309b2ac2bcb954c2a22ac578e20c63588e91307f2c40e7544712bcc51720631448f4dc2e41a4bb31c6507303281cc510cc5097607b314b102129d37026ebc93144491ab65c828d3f31c6d0b90b92bc8d4540223291311306549d05052a464743dc6a4cb9834850b3142ec578a70738479ee5d8314658e21dcaf04d8af16cb91951551491
private lemma k_b_31 : ClosedState 0 238 (0x2010c018000080000000000000000000, 0x4000002d0070000400004210000000000000000) := k 8 16 0x4b0e6568242338d22855f034876a383689d2e41769f93744c13d5258949d1520e03f8bb3ac89a462723ad250ae94293a0a07b29c6783acae88a0eb2ac51a9215628d3b2140339212ec7d2141cc1fc9b304a14a448c27eae93a0388f602a2b7aeaa3a460da94a9e4c4b902752b48c11d533ac0a61cc9126d15013f0d49b174469220eb2ec854851104889b45413ab389390616e4da26172889ce0854844549c848891a2a122a2a9222a0ad5d4850f2908ce09b0fe42826c7f1125681a4892dc26ca73051d
private lemma k_b_32 : ClosedState 0 238 (0x2090c010000080000000000000000000, 0x4000002d0070008400004210000000000000000) := k 8 16 0x12918a4dd3909d49c09d514eb18f49d2300121b53d2453947408507b304f7484282909390af83dc4554caf12109c8f67ba765954503ca42a68b38eb4952914512f12f59d3912349d050851d64e403c96e1895e05b8f69d9ee90a3a89848844c2ec49a864bd450b95452906511e23a2945ca920499ee4887b90a9d8214214a5514295252852142c4c457c9da420b13ac136a793764c27426cc154c27613ab594d51492a269482b452a42122214674750f0b10958c612924a318835449d0928b908f0eb2ec1f4b7172ae93a8785780b9174beaa2188af2440ca314671b42be42cbb16e2bc7948511
private lemma k_b_33 : ClosedState 0 238 (0x100002010c010000080000000000000000000, 0x4000002d0870008400004210000000000000000) := k 9 18 0x418ad01fc4f2ac39c8a82bd3b24642d4519456912044cad1cc4a4af4549291a15e15e4741a812aba26839815855a461563182a2e82685785c8af0942e43517410b094bb1f52506253d051a4e24e39d7d2e2a8a160af161035a50cf05e42c42c31a46a8a2615e2ac5d80c428d5f39c93a16928312af95342c888a1853da551454d4914911a2922e2a888d67c51426d51292c487e14557c15e9d8eb5446b0559362e53165414685857a22aea2a3281cc3e81ac4990b44c8e8ca5d8928898499134dc652bc20e2bc1cc9b01d8e6518ca09a2ec7d2e4c50f7009a3b8a239844d4505187e9b8ca62839c1dd37194af2949117d0455141cc44c8e8a210e2c80e6beb122a2188474c53dc9102444723c047abe859295249b30449c0e5132845742ba658e7194892ec20c5d8222329ce17419422a44d450898769b87e05043b59c650a51d3140ee9b9292340bb0e725289901514650738cf5140fd291cc9b2bc26c0511347d1364882bd071ee448578339365095600dc630194731360b8d2164931129d82344da3a08d1368ea525783f9425684c4948ae0fa398092c094208f24c44a7656833c4991a5794a4289191d03f44429406b11248a2a33d8903b80b515224910faa88ca0ad18c2bc136214529762bd3115aa98e615a2142bca506091a1762b4a502b4a533c8512408a2151514a2b8694a510a32a5203f84534a3282bd292b51507391154525111294b90448329225d8488452e45691e3c823a404312242bc1f5850890ad18c112108910241cafad28124348579421f42524485ca162760fe568a140487b4a0eb15e44872a288a1220910aca100d23f8823c82d9220fe509720128fe5c96e00c465224b70449730fc306949115748d2bc15e1fd1d2b515023cc10652245097610e5685d85091a5790a0bb21c224428b744c1450846510a0772da2091a19e444912bc1f4b93146d
private lemma k_b_34 : ClosedState 0 238 (0x2010c010000080000000000000000000, 0x4010002d0870008400004210000000000000000) := k 9 16 0x136ae82d89390a17610626c5d90a528b95152909782b4852952913b24e4dd2513b1d649d234144ec524244a342c56505127018ccb276488b942c42c28a4d883194e74c402bc5128d7f286938326578b928d3b05195e9ba5203993628d3b1374a52513714903d5b4a290e1425ca468a8a28cf24e4c402cb1250d510f74e52345448c98850a4e82849c6095141454523495130a4a464940b12950b08998a42d512744c41236c4914ed1544427a8285c82c49d1433052706d09d95e2e4a34542bc9d87593a88a5283824e3dd452140852954516f28e8e82745ca4a47527010a528b9515294fd0b03287b4ec1cc50d311721512869d89f89bb3eaf828d4f16b1ce9f80fc710b75bcf7514af13b2be17226d473ad290870c52442920b2b3a0211226e809311b40da51922578a48265494c4524911e40455149b12260a3a2860ab544310938b7514c10f21312ec58826d472ac9109d8d20da509728584e94f09151c1fc1a45b03dd591b4a12e406b58d494752345412726c524b942c0413ac564b945491a5204d8448f71b4b1127305154750709384283c8e624e488b94541369ea028582755d03f9363ad6304e94a2e4a34a50f0b913b4fc758758878494653ac6b02dd5f28e3182dc7d17287885a7eae93a09f8ca28e2989b2e40872445197206b28caf4ec53c48c54494b02a384e84e9122853b0578832753d3ac03c891524651552ba369721221223288526d3106d0c52442e479475154452b
private lemma k_b_35 : ClosedState 0 238 (0x2018c018000000000000000000000000, 0x2d0070000400084210000000000000000) := k 8 16 0xea0ca0623aa564d821d290ac9220349222245126d152029380851a48926d1d04507f26413a51826e9094627515224022946b581215c489027234a34ec95a2a11212760c4344c44d1126c26c898fa5b820c8717627427428ccd4cc2844da421450fe5d84948890e23c9d08726428a0850d52915f24e3a8692ec0be3182fa86043aa629824ab2a86286238b191e31abe26221d3f33c9b46c222b38272b393667a265c822403b1547513a43a2a0c680828c550da04ca628a99a067a52899724188e82752946c44d0115306207f0ce3a83391a9aa2a4d95a0a123cc1
private lemma k_b_36 : ClosedState 0 238 (0x42010c018000000000000000000000000, 0x2d00f0000400084210000000000000000) := k 7 13 0x3790626c19e4392327426c3486f284146142a383aa764381149b33cad02a618a7a418b98450114694d45449d4ec9b0911472462a64d4751768a81428a8c280850841d7b26c08348d3f3bc9d3ac0912149b474ab0831422b43c83e81392847d5944502284926c7b274b703bc9d0eb07590a22936244ab0a12dcc103f82080fe99a46318cf4c4939220d20d233c4c8f60911a4ab26ca7
private lemma k_b_37 : ClosedState 0 238 (0x1002010c018000000000000000000000000, 0x6d00f0000400084210000000000000000) := k 9 16 0x8a9320210315c47b13211328c4c90e44819c0ce33d754848900f2b88f6188959151a49d033c753349926c2264d821c9d089226359d650833c3f99a0d204d47515019535474cf2444fc2ca2b8fe4e8058668854540c228823a678750c427a2a4881d463004718c1112418549074850454668c21a5490c49d26c0731223d8a222a22a03aae93a13b4544e922264eb121474891351413ac0ea7586b44d3344f0a08213ac4fccd09ca12ac08f3ac4c89b45407b13509c2293628d151d41d6b28668a8a4a16eaea66092a9218843aba9489183f96e21d152741331fc9d0a113a4184e83c88a2761380ea3c899334488a24d99e5c82b826c9f94b3ac5c51309b14b3ac5caba4e833c7509d21c16e5089d08726ceb01a49b2741d62892298851a3a8a813675833c9b146898ea19e2ac85484bb115046a2a8e82e83980792245513ab88f6122224ab4ec0824ea624d82348309903f23409b18c990272353b1ec2442a812d332423f81ec488624d956022882062559366799a0234cd10411a8384e82423cb22b89369d8f605126ccf2e4a7
private lemma k_b_38 : ClosedState 0 238 (0x2010c018000000000000000000000000, 0x106d00f0000400084210000000000000000) := k 9 18 0x202454b717616e046cab594854c45149e850cab14607a11a9c96b1dc0ad1822091a114a10a306154c5b4540852ac29c7b45493a0e9d936020c1ea821985051b22a04b274839155949d88a1122364549d14108a5085151b2648508347cab050a2a5b9d6033d7f21418521514928276438a484da766790a0fe1362eccf09b146439428a84549ca4e23ea2807f53c235432149b17667a3622a11526c22a4849b176a7854515564cf41cb903a8a32b420c21c0e6a7936568bb33c1214540424da76594a10939062ed1f2dd1302281748911a8a90729c08f9121fcad0a32ed4721c122028631a928d90a5c93614520c2443c936538478a70ab90a0871553b26cad33c033912524690ee4d80553347722446946115334992dc4540958ae4189b4554902b8621f42ec225152369088a93b01828a9012240aa6795ac288a5249b1490cd0835251b2645190a22a41d1f2ad1d0772e61064e89f94613226e9c9274a405ba8a55c830e65085d9469091d04795a14e132182508a751c47c0e6c799e039942274550c64384c88d2dc5395a418122679420911a4a72ec09088d2244e8aa568b907515a11a53843976318438b92dca309d0891725182d8b929c7b03f08310e274690550fe5082249103f88a50820d49274eb04d0418892446910a8e9568a84d53908f066a6633ca70ab2ed211354a50706694e0454350c6419225582ec610309722643ac24a4e8fa55a924285680450048310e759562eca146d23
private lemma k_b_39 : ClosedState 0 238 (0x2010c010002000000000000000000000, 0x2d0070008400084210000000000000000) := k 8 13 0x24204294a7ba522864dc1264889090a7b842a528e830521012324c852945ca42149214214959234851d3dd0b11d052a4621428a52a3e9f8a38934e505010624aba0aa9352e44daa248a7e122215214441228e85382143a926488b94849f808513aa995e056a8a4289d21c53a5216209a8ca488853dc24242a528ea3613b0eb4dc8591f2469f89191d4e505053d5124414715cc093b29e274914fc0ea4884892923e42a428889e05c8fa295211214fc48429c14a1fc24cf7514850af1d64ea52024c47a427b90a8ea3604290eae821c20c495753f01f4578a524c854851109d020d3d2748e8929114fceb41459
private lemma k_b_40 : ClosedState 0 238 (0x2010c010008000000000000000000000, 0x2d0070008402084210000000000000000) := k 8 15 0x6707311f23cf7013a165a74cc908ce1854e4b09ee948538330a644c44c6d039a5223e44c9d16227a0a1d6888f60194891b42ca8a017a661452de32a4233828a4d5216dcf74a45d44748f8da828224328328dac1a2226a514272514f71d68e8514f72661ee28a21c9d0f294a3623a47d0522228a21c514759394745142740253dd452152946c2ea9c81ec8f94515d334142451113c3dc8e913028a7ba36445292745954c9304848924c5c80551ec2fb3e62d3b050c9cb02b58514934ec6d12116418169d330570931ec4dad603d8da1dd3954d4f1671d651424c9a82787715423a4488d142368628f29084d982af89c89da428fa520a285151357c9d4cc2763b8b5a264753941409b8ca2c88910644d21444b7
private lemma k_b_41 : ClosedState 0 238 (0x2010c010000000000000000000000000, 0x2d007000840a084210000000000000000) := k 9 15 0x932b43c88583c877032aca9d80ee0f8a298319c933ac5c80aa50a8a058ae218aa28984d81f47b0930ee4da663dd0b4a413c3d82ba0ea524d81f409e3e92626d134e44cc4cc52d5144c2523e81f4770f60fa49a8a919d682812b24a32aba4d8949251255740448f6a98c604491318c7b5454b3ad112741d63e81148911a13b0c6758115251f4129225252347b27444c43d0b02263ac7b0fa4e8ee949366085c8438b9484444628b727466842d253042164151f0cd30409142c888ee628b720c2dc4384750b20a122a480fa859054ec5b2223180363393a1cc7726c031a368e98a0114611b446c42c73484ad3349329c44c274274eb15c474898318428b22b8be10f11f26e82911274047d6f55d052224e8a62221e4711dc13606d1ee33a528d8898aba6604f2ae89a72829114bc1429489289291f19d0502f93a88a8e12511d19d0509144414c0764e91e075a522228293a294508ae23a0a54a5133dd53027aca47413c07d5246d0b294a3627e49c13c2a6ab90605755c9344c8f91d41411320d3f23688a5e3783b898a4a4448e805e4988351429298a4a06759d2923a9984c49108307726d130a51729484ea229f80a551485182949ee06f11e24d1302154520c3f94a09e0a55dc7726c1745287529d2142c18c3480aa1d4a12745892610f0c64e811143d4f274509260a124c0063b93a8991d1f413a3e889021e75913274931063b88e824d2943c43d1118c9b2dcbb
private theorem closed_b : ClosedState 0 238 (0x2010c010000000000000000000000000, 0xd0070000400000000000000000000000) :=
  (br 129 (br 115 k_b_0 (br 130 k_b_1 (br 136 k_b_2 k_b_3))) (br 64 (br 119 k_b_4 (br 99 k_b_5 (br 144 (br 103 k_b_6 (br 115 k_b_7 (br 133 k_b_8 k_b_9))) k_b_10))) (br 69 (br 74 (br 119 k_b_11 (br 99 k_b_12 k_b_13)) (br 79 (br 154 k_b_14 (br 99 k_b_15 (br 119 k_b_16 k_b_17))) (br 99 k_b_18 (br 119 k_b_19 (br 144 (br 115 k_b_20 (br 133 k_b_21 k_b_22)) k_b_23))))) (br 74 (br 130 k_b_24 (br 128 k_b_25 (br 136 k_b_26 (br 142 k_b_27 (br 144 k_b_28 k_b_29))))) (br 79 (br 154 k_b_30 (br 99 k_b_31 (br 119 k_b_32 (br 144 k_b_33 k_b_34)))) (br 99 (br 115 k_b_35 (br 130 k_b_36 (br 136 k_b_37 k_b_38))) (br 85 k_b_39 (br 87 k_b_40 k_b_41))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro c hcent he0 he1 hdisj havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  rcases hdisj with hA | ⟨hA, hB⟩
  · refine use_word [(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (94, false), (100, true), (114, true)] closed_a (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), he0, he1, hA]
  · refine use_word [(113, false), (124, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (94, false), (100, true), (114, false), (116, true)] closed_b (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), he0, he1, hA, hB]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H1.result
