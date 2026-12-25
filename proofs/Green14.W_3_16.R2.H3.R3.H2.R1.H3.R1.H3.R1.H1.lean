import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificate (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H3.R1.H1` (central index `i = 4`, word `w = 6`).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H1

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

private lemma k4_6_0 : ClosedState 0 238 (0x90018100100400000000000000000000, 0x68064000000000000000000000000000) := k 7 13 0x1690a446a1a2f417426c4390a087174e702ea7a4a4808a0a6a7a8bd5442c44a811c7f13d0948ca388a09324e8aa832ad21246113703d274853d4196878ab404282368279612f5250d30d34cc8583089d21c21e4187a9a66da1a8a843c859362cc0c726c9d1254542344ea1627842c81ada206ae82ac9b1a606d40c8359c3554b21c3d43d51536cb5
private lemma k4_6_1 : ClosedState 0 238 (0x90018001100400000000000000000000, 0x68064100000000000000000000000000) := k 7 13 0x49419696a2a15a1232152525a06d9361dd0d0d335d151fc1a63ac34c6da521ae85a1a0c726cf50698db43421cf54549d05b08d043a1a6990a08209e6988d04c89e1ea495210853a47b031a1a1944541b44bc650be9290d34c7390e27ccb08691a0de3d474a6610e2aa08746d2532c1874bc87434d326cbb06ba4205d9ea35d211043d46b87a8d74bc35d6721c04b95a909ea4942ad0d3a4a7
private lemma k4_6_2 : ClosedState 0 238 (0x90018020100400000000000000000000, 0x68064101000000000000000000000000) := k 9 19 0x7b4045885690d0d342c15642c87a023082b4872c4a304f51749415a87a024581655c53d1c428499034d53256a38a093142c42c80a1a16721d1b49410e738146869ce0de8790656804e2e891afe55d3d0434d321c46ace7a976050d6926a8790b4046b82864aca34041471bc8b18e588176438ab59c10c8f46c1624688345c2c5033d4029942b2941404404aa880a8208d2c444a9285858a2e928508d308309793f28c439ce28501028c479ce21655a023082023d89b14c58c318d31ce43843c6f1065197686811e418891d4bd21424a42842a520a3a1e42869a4a0de569621ae2aa4ac4fc20d4f46c555173d4036a7aa99a60d311aa3a360da0da69a1692976908448638ce21e09548c96a4a04f1d50d22c0754345eaaa2029694608d21c518554151421460ae151151302b58c0b0616a1e4184585934c10e639429684a5252f47500622a849494114f523414c7d2c45741062aca3162968bd22485047810a21a1e4184354106f09b1241cad269946042a1e4184385052551cd322c1bcc714f021d2358416716487146a09214944d4246438a350410e91af28688793b23680976097846808b0c56d164a16c5614944b5012c46d1230434a19162552f28c0ea2252521a0a19535cc25292a8e3a88928c10e0de518ea2c48534c214ab1851508d9172ec43c8ba021172365d88b8b2890a7a859014b40831368b976aea4a04b4e74047502787aa1e3ac830b480225e969365da1a09f20c27c21e278414a4892f4a9
private lemma k4_6_3 : ClosedState 0 238 (0x9001a000100400000000000000000000, 0x68064121000000000000000000000000) := k 7 15 0xcc9b021c3f86711c19936a38ea15550c214a39362cc834542743fa3604dca31663a87f45426c4193a86826c51a8e838454869ea4042664682d515133434f5050c851d50126c8398e2e62169595b1010f6216af88088a90d59cad88e0f611a2252b16c43443480a9e56d3314c1254b42e618a9e998c60e94bc9384b4809ea14108513ab5a5a86a5641814f51c474b47491509d434235012ccbb
private lemma k4_6_4 : ClosedState 0 238 (0x90018000100400000000000000000000, 0x68066121000000000000000000000000) := k 9 16 0x11a12d2351721e5d84384dc8528c15417697843c8312e5190a1b52d04184191a5d95286853a0e16605dada978494598fa5196a8088789693a0a114ca708d1424f8958e940c10f42d2d08794b16d371d209f12e859164184686e46d0ea26620c8d06a95244a5a01550d202468959153c52d1340ae42c22e20a4641843492a4610e2c52d23485085827a2a929425d812a2aa2a0268ba4549d05d2a52d02d8a913a91906022d4f20e2da4a78841c0650fc0f4b11fc45a2a2a942598928b3017c47a164582790a4484588a8ce12f13c748de046011a46268854b4872ec25a454851e253956045c850ee9190320c1629192e0368c61ed2d12305b2ec852aca335c12e8584b44ba5e1762cd3309746d1512d024a8591b1742793621653a5e5a8a583aa0605a8a114d1b0a140d5b08a91b4cc15b234458f627646c7f2ec3a96621e539ea0773ac0ba5da460468a142c59a6612d22eb59d64d84e94e868078a661629197628d1505097685a4a11a04285cc428464391a5d8a348c22d0b43443c1425da66809ae21616622cd72028398e02b916a184cd2f094887aa64cd4f2ec10e22450d152155526c04da86b3a2a0518ea225155548f06f10617915430a2a0bb4b4a92cc46c8684188b10f1841368781bc6d10a418fe01fd471b414750c872149b02788b51cb31d51508682791b51c8309b06d14328c5ba2a8793a0f648412117433e12843c8688e5490ead9365d9ea216090a0645c5d4f416e4ec56c7b1568aa6e10a10a5d8908aa9332820788b69da42a7899ac28a82984558b1fc4b49097610e55a169281482a45d0870bac488a89d2f41744cc85a5e2da5a2ce11a21c2dc4f4bc48c4e94642a1a6b8788a31661122164e84585a93617a518ea13633a8e24a434d741cd3
private lemma k4_6_5 : ClosedState 0 238 (0x90018100104000000000000000000000, 0x68064000000400000000000000000000) := k 6 9 0x833ac6d8ea057a7e8c91b1071653320c8315d410f20d19087a3241d8111920eba846d1920eb4a6a05d90626c87354b5
private lemma k4_6_6 : ClosedState 0 238 (0x90018400104000000000000000000000, 0x68064100000400000000000000000000) := k 7 14 0xab8f520c4b85182ec0ee95a168c851cbb3d48305954342c974b411a5d8a30af0539d62ed6900248556553d1dd5942c5da5a8681063a89192d234bb3d48395224a0cf0a726c7590601b52d50c808ea1021f4a728c5da3241cb5
private lemma k4_6_7 : ClosedState 0 238 (0x90018800104000000000000000000000, 0x68064500000400000000000000000000) := k 7 13 0x32aa60f11232ec53a3241d3f2660ab4cc0a32c4cb0958c65da3211a06d534ab022c852ac4ba6204297622c8d0690871624295692821c32d5710c0c123455ac631a32858232468f12ec51a2e11610a21e0d68c8e922c9740d2d085054a469484a5231969f855a660bb0439766591a1164b81129990a55a5a8684b41434b49742c6591621622c06b1622252d42c852acbd
private lemma k4_6_8 : ClosedState 0 238 (0x90018001104000000000000000000000, 0x68064d00000400000000000000000000) := k 8 16 0x11a6790b0299752aa4289b8ea0cf13a9584d82149b33d4346c07543c9194e819173a421c6d8438db10c59414ec9a5251c33c29d692aea18c606b19e5581d4cf23473a068c82345d8cf46c8b833ceb0a714c29c29d4318c91a320468fe1d50b0ab29d0749426c658bb012d4ac92a664d88b04094e1c82989191e0db4cc9b1169490a32cab07f0851965d8216559d26791a055a6610a96a164ba1a0a72ec13610e5da1e37812b26c4fa665384d99e5584e92e7a81025395614e0ab4cc7f26cb5
private lemma k4_6_9 : ClosedState 0 238 (0x90018000104000000000000000000000, 0x68064d01000400000000000000000000) := k 9 16 0x21c8790b20c4cc24a26446a5a25a06746d213d442906036a5a21451cf520c04f1a44290e5191e95808d20c851e28c84652d42c0b227485434a7017540c672ac4b814840cab12ea0823d034646d4845741062ad0315e8c8254ab41c0db5a4aea32081af226929484809ea5a84646d0469b604388db5aa1a3255575075484b51529284cc59156055a5690a0645c29e4d86148523423cab08314e26e99821ade4a50f09b9d68b9d20a61b641827aa994d4ac0b121434a4a4ac87a868582ad4308d085152a19360a616a31a568da0208d1326d8043aca418ea81a4213f25647823d6720c04390626d4b1624ba863681949702d543136439062ec9d4652d0eb1b60fe06f1fc5793625c4c8102808753ac5d813311cab26c282282c2a02469b608091a6d8bb21c8509b05d90e08726c53a1e418972752d09b17654a1a67814655a4a3d448c2ec19e21d1926c0d642d1927c8309f10f087a1a2868ca025184355310d21e518319325d9ce16221c20242c9f13226c7f2ad2d0ba82c48d0bb26c51aaa0cf2ad673d45e8558e70318fe20c1ac18c7f10e558678bb26c42c1366d84345321ccf1765791a13b21a02b8461acb11212050f1063787386f10e559460831bc4d840c949620d609c08ea38868091a45a5a4283f8408bd28c11228c81025696a6a4f8bd43c830bb02e8fe20242c9f06b202458af4b40fe0de4197627d0f23425a0a31d50d40421a40976739520a34644850b0988a69435550b13d09793f4f4bb0752ca0aa10a5189b13eaaa168ca5a236035a7a8c9072c5253c4cb
private lemma k4_6_10 : ClosedState 0 238 (0x90118000140000000000000000000000, 0x68064000004400000000000000000000) := k 7 12 0xca1d47f05452d4ac8346c85853901040c8312920643c7527421e5d88194e98829e4d89913e8da02968a1820c8d43c8b88b9074a420653a427a826c4382b6439365da3645d2531c0871d4a708794303d4c726c59a6629d2d274c1
private lemma k4_6_11 : ClosedState 0 238 (0x890018000140000000000000000000000, 0x68164000004400000000000000000000) := k 7 11 0x31c0c71824fa524cc9d029cdb49c2ca8d842a42a399e28616626615d1ed4b34d274045b411aba9211fc304a712703aa3616699a8e16636d2b33c46c21d5d405250cf0b29a645c0d321d5d4950114d22e46c534b2ad21a613a504db146baa520aea8e67a427a815e26d6734c19e5989b484d5
private lemma k4_6_12 : ClosedState 0 238 (0x90018100140000000000000000000000, 0x868164000004400000000000000000000) := k 7 14 0x29c8d13a0b327c4d89d13c4d47a92504d82749b50cd308542c4c50359c50c1ea7393611a01d42b1843f9364e8af29c26c774bc4d422e949eaa590e057a32ae88791b4d41368ca2a04390a205153d4db04ea5643c7a80874649d174928f55d449445c18442a3240492ace0fe2752f45495
private lemma k4_6_13 : ClosedState 0 238 (0x190018000140000000000000000000000, 0x868164100004400000000000000000000) := k 7 13 0x87ada278870999662eca300f510a368812ed4f23c1ea4648b8da1251562ea5a55b29e36ab24d84648f08726c06d21c4c9363a805d26c6d21c9d12903707750c4b53b46407d1844eb068a8574d51028ba6e25a1aa8a86a88145cb328c1fc4e92a6982fa1a6b3a2a46810b53c8f34c8733c085a861184b51b216a593609b1669683682eca11329690206d26c1d642d2d2644089e14f26c874bcc7
private lemma k4_6_14 : ClosedState 0 238 (0x90018000140000000000000000000000, 0x968164100004400000000000000000000) := k 9 17 0x6d8ae99e11a8582eca719e9f8238958fa2b21371b5655b44bd5d4842ec4ac23430a8e594cf49c1565381dcdb2cc106564a690e059835204419426daca0b29b663859811a9590604189f6342d2ccdb0db31cbb0a19b600e48314e439216a40933d4714318e3041366d8c129c083284db33c21453c9d94b59cbb4a4012a6817630a7eba98f03190e13e5a4b298231d4308307714e67811e1190e60a5685a5a0069a63048707b08151c6094e03691e4382798e05a10ea395b36cbb07b0539424182568190634c5d90e0ee3c4ba92a2ca9099e9a81a4b3040c6d93628d0f10609b2bc26c51ada1b614328c4d8da13626a5a1423e8ea06d23c5997614614323c09646d4d26c87274d30b30469664f88f0b304d26c7f0b327453982176176ac859887ace4a83b8b30670fe1064c850c6729c8d0af254439b60771669d8a7a069099e0a390e1fc5d93600f91a10a4d9b65382796663a2a053b1a8583a8bb13c33c40c5393611e26cd30958a74b4bb21c2ec05d4b52b05946d1d54342c59425a3aa6e0f45347d454a308710229e216ac8a3aaa14714e858cf5947509dad210a1f5655352135408ba524554311b4649d00ceb3a2a6d8b329c1664cc8d91a21c1272cd2d059a8e4a519023ace07f2344e9668a9b65d821c9b03084945451d2920c0ad9368784d88d20d151fc0da43828e3690e478464db2ccbb34c133565150468995b443cbc881a522e82cc9913c2349548412b40c8317643816350d2720c5d84ac830ee29d192066d99e1031564d809d1fc9b43cd304e8a727cb3304f5
private lemma k4_6_15 : ClosedState 0 238 (0x90018100500000000000000000000000, 0x68064000044400000000000000000000) := k 7 11 0x22e43498aa204b9662acb10978b64a85a53d2a22f244855962254f50c484287d5a52f024b120dab4a7a04b8952152f55453414e4282c471275694a51903d02c415215610698cb21519494232a6844aaa0fe1162a83087527444a7a09f0af2752f13c2240974bc854648743515
private lemma k4_6_16 : ClosedState 0 238 (0x90018400500000000000000000000000, 0x68064100044400000000000000000000) := k 7 11 0x246246518b3028c3ad0d1ae538af21441c22ca704ac83214a348434c5440975a41a55128d2d1a686822c9735ca942c27a09f5a4511f4234508aa2d229e07728d694b428d5121408328c53a8e14629d0f0ac9611d413e9b82ca3ea8e598fe2a84185791e36a3220604fa328190607f154b335d15
private lemma k4_6_17 : ClosedState 0 238 (0x90018020500000000000000000000000, 0x68064500044400000000000000000000) := k 9 18 0x738ab09286a19c1acab0830328de1d4d322c4795207a8da22c8d12504fd7314c66414321ae2a5a555832b28c82a648c0334d25214a308c85510621ca3284041af20d46128c950590c2006a978a21646b23446446c5306319c9527c1a692919020c554dc950fa51820d191ae0a34646b8da23643cca9e250819d6304687d58c9f21e558fe003ec0a5e0087f1161849f01b8fe559128a840c8f10e1462a49f08f13e13e549ae04190a09546434c50a4a8a82551920e789460d620c0228ae2f87720ca32a47507490a09515c439420d30f4254a105707e12f4f412a2ba8e3a85d20ca3087846a324184b48328411920ec19067893e0958b2439563f8368ab08793e549128588b91909f146a390b0a891e0d31d411ec28e92568794642827d2500d727c7f116ba8e205988b5d47f25461037857c8f11a55a5a42a4212a1fc25413ecb8249214fc6d04a487116254d3185250624191c434c4a80411d54334c4a8ae42835c3702ada111d3f1b51900e25189511a378ab154f54540518952151527a8c810b28c854b52b3c4b1
private lemma k4_6_18 : ClosedState 0 238 (0x90018000500000000000000000000000, 0x68064520044400000000000000000000) := k 9 18 0x2344b48792e25a4f82741684382d29c3a49714296a060b748c8c84e84b84b917232b58d614325c4f81744394e27d3142d2d04f50b4651511721e035a5a43ca7038a5a4fa164590611a29c44835808714c6b454a708ca2a0018a68aa7e5890a2a44542a8968da11924a8a8b38634b4850850850da449160a6a5a3595285812142d2d214216359529595620e12525c45a2a08c899a1a3f88b45455086a6622e2ea3aa5a27a4642b699a1a8a93a5981acb9a2a09b9462bc12a518c22ea252998aa8a814635a6e06b454b358c830a315687852c09622a3a9462dd4320c022c5710e8a8ea518ab29e050ca31ad474dc8f09d0274a350c12a8aa36419668c808d2c444a2a42811e858d654821463086a2a4a48909291a13b4548504289291a2586f1ac06b4553f2acb110b01ad4f4550d058a2a8c820c4b4dc9d0258da10e8a94224a5492e1162a43f821c4cc771ac21c2b9164e96e20612e07e4aa2a04a8fe22d1515421a40c45445533206b58d622c9d2ccd70a384c54742d211250a590b484162909e2a380892ac54a424b8b335d3d21a83890811e4dc552840422a92a1422547509704ba32369128a82322e95e1191ac4588384645d2cc4ba8e4190f274f534c43409192e27d4343446421e96898a323d54313112d464d740c83029d2d3a42868c84b8a135c83a1645883853a160a720d0328cc7
private lemma k4_6_19 : ClosedState 0 238 (0x90018400101000000000000000000000, 0x68064000444400000000000000000000) := k 7 15 0x9742c23424a46a2e0834c50f2ec15e11a969272cc758989250af0084752844b94626d2d1a68589685d095aa24a88733c55c0e41d43791211212323405d235231a6b996608923441a562d862c29d3323453cd31352d04792d2346995e5da1a0d342c1251d4d333d0708396609b494958468439a68683a84ad2d23517053a9e1230cc1ac6f03d26656c834ad0f2ecf5
private lemma k4_6_20 : ClosedState 0 238 (0x90018401100000000000000000000000, 0x68064000445400000000000000000000) := k 6 12 0x5d93205d85d90ea8a5a43c40c176aa827d8d4b47513b09e2fa31aac94d48426c874551904b48c9764c89535c8391a0a71fc2cc8b1364b828e19c5991e2325d93208110a14f2150d1ea5d93625cd3
private lemma k4_6_21 : ClosedState 0 238 (0x90018400100000000000000000000000, 0x68064001445400000000000000000000) := k 9 15 0x264d7041a5635d47046a560a315e43844a868c85d9ae8582ed19095943464132b3a1a4399e0a35541765190b22e989370204eb28c4ac698a792b4cc235472ec0ea09920ca350c075284a34ac264d742c1a6b399e86869821e4184391a9597629cf5053c6d1165d84bc06d20c7521e51a8614e6b8b383a85d21a51a5685a32428176879174c420c43c8b97629cf50bb08d04c9ae96841a9a85a3241c26212d4c52320c4b815e8582e99e2ec8306ba1633c9708f04ca5a6790b34d190b31a683840c0418ea214bb0b49910f0d316667902969ea308136a390f46415e69a0e12b46c8b810695a8e0d35355b4646b976028d3b10713628d655342352d4646ba1636a4203aca307a418d34342ea1e90100861ea5a13c834349901e90204f20c4f81e90125c9919427607b40c6b10e4b84b9a63e835cbb15e08325c4dab213635c1764f82ec8d1124d84d9323581fc4088d26c1dc9913d2f0419a63ac0fad48751128c89da02040ad296816c8946480a861191021f48335ca300d34ec811412654d11a8ca4236834c2ed2d24e24eac84d81054d0b49591352d1ac0c68588d9a643a5e20648d210a68da2421d6a68fa51a320d317635829d670eb4dc0108eab19060eb1d42323a8990850f50ca3050d2d42c6990e86826c4cc276b3a6e519a625e20d1b40485027c4c8fe1d51905990f2644f8d702cc8d1064f85988504f9992cc7f2852f13c2cc2646104b96635d9f0585011a2598d74cc11a2852d0bb464689d616e01725c0d43391a1f49f143119202599320a0b02598404b30c4a14bc09ea8e4c89f465211ac0ea2248301dc3d1fc3aa6e1631f4b30878ea27c0ae45c7511241810634c6f1d40eb20c698ea2ed732cc27c3ac3d8ea10644a6e8684b84cd73093a769b82051950cd31768084087b123206418a135ca315515
private lemma k4_6_22 : ClosedState 0 238 (0x94018000100004000000000000000000, 0x68064400444400000000000000000000) := k 8 15 0x19e236051a0241c86a4e46c5d34c9d0a11b640c50c3f88f0478da2747509baa661412f564b3286b19060871323084644d0a08c236a9a29a29a2a91a275010286ba9675f4c2a820a34cc21527093b020c82662693628c61534a8a1e69892828e41a4a53581026c7f11928d810045345358104bc8da9a46581004a88aa1192464184c9a6308232be8fe0da1323f8cf5348532c061156a689a0809064f5411b44e9a28a84690f02a86b046a8e3f8b1454cb03695609934c1754f46d2354706d43ccf48404ca1e6984e92e8a826c2644da8e698cb33cc1
private lemma k4_6_23 : ClosedState 0 238 (0x94018000100100000400000000000000, 0x68064400444404000000000000000000) := k 7 13 0x869ce6384d48534c12b266b5a1a08e8d84cd030b493550d1b12f04f48d10eb49554cd0d22e6384688716906d13a8c84da1e8085997669826ac083221a21a6d8478bb3a5691270d3634176b4a1e45c8501b85201ea1a43d693a42ec5040cb3a08485274cf4b411a0c8468551032364280ca4a9680872152d40d0f07b09e28c4bd9902344ca5e10a43b020080d63693221d6934c01fc554b4b31365888733d15
private lemma k4_6_24 : ClosedState 0 238 (0x94018000100000020400000000000000, 0x68064400444504000000000000000000) := k 8 14 0x99a828691905a5271335050d05d2829a9196740bb5050f0438cf10a2e9a6a8813e9291a1434948905391a0a31766981468c91b404cb26411a868264cb43ccf21429e4648685da1e6980bab1818c490a246a1a43c8c99e022eb18c6248512347398e4ea5a09f50c5982a88532c0854dc939b621ccf0db2ec08f36c23c578e24e8154978d611b1243f9b64c84b53712725ea193328c36c43936698438b315e26e5181b48d10a0db0b49932c678bb4640cb60ca302654332d2f43c0874f46b05193265a468a829c51a3220625640d1921e6782ec4b42d1023086d34c43c7398e90821e80880907494429a624204910a9691a39cc708d896a1e808bb32ca9
private lemma k4_6_25 : ClosedState 0 238 (0x94018000100000000400000000000000, 0x68064400444504020000000000000000) := k 9 19 0x9f24665813265a465d82c4264368a94040aa8ae979322c51532ca3022414687a0210231621a2d946264851529699612512143c8c976608599a27384dc8391b23280826c8555409688e0235741584e0a46d12d2a21c8a88923045d08a866000aba36854c6d0a3a2aa1a5a4d865896a02518404771164e90a09b1469291205128641c9b2a4870a3a3243c464a085a52d13450c6d4541b418450c6d10a96a0208a9165990727412111b29696a8e8c90f15d2325a42680f6148111ac12d6e49b1766d8da8a8598bb27421e9686da2a8088e0db51c8780855a44f5414b42d0cb0ee36a2a06d10a96a022d813b1bd4722c448ca4c826e8c92d011d434b48526c0c25989b20e1b60a19b68a90f4b42ec3fa423044711512d4849e8b607b1846526405d1b43b90e21a1434b49390751cdb274cf021421c6d26c07a96aaa1361362652d51d1501ac8f1664c83688526ccf021e46c8554494a5a809026984f85d82bcd31765989e9964c82482661965d88b34c9b13e9282d269a7a4c8b48b4a7a1592824d89f49474a5a08f1366784d82ed3d25a4c9a6908da19e49448c9785388a2640d4978db61430eaa84d89934c8cb1a8a810ccb0cb34c0b43185b029b020a883a034871b6a982ec818a6c38b2155454711b10168356c5511a49b11510f24246555026c4333c5d8d35a4990bb18e53a5a4280d3615412328682ec4c9a69e84348dad205650d36c49016624ad25893221a2d26d9d267826c490af1c42daa0969264d30a794e2ccc74b408690f33c63a5a12d615151240b31252d013e96a523498e74aa24e81ce598db31c2ccd306b176224cb2a48d
private lemma k4_6_26 : ClosedState 0 238 (0x94018000100000040000000000000000, 0x68064400444404000400000000000000) := k 9 20 0x45c10ea0a1a10121aa08020bb34d19045d5d4042350d0328029aaa20a69354052b1270a39335ad2b4341470ce21c6b11e95a3608d90f404449562742ac4e823c8726602123c41a3204d8c251a1e80a86060ccb946a18ab9352baa5a022028784ea1a9b9a604e88946c6d93610f21a50886a9e5398e043ca3156a89292c408918c4193226c26c51aa203620d292ec11e4683395612b23c4bc34d3b5541469792b028c4c8d612b28c4360c14621b2e27a868c829850c959322aca309a94658a1e8099612b59c2ec659d22664dc23450a566d82562191631c12b20ccb3a42ec8743c2ec81a2e67a5a08726c26c6584788b18e11e65a5a34c8d0c71a65086992e097936638cf16704382252f59d4304f1469b93623cd304c8559629685190308950d2f32c08b264559963452343c26c3069b94624a00469b896165432b64d814696a86479a61374b44fc9681ac9b4ccd3234db0a193b5342352509fa9a13259ca3a7654d2d32c32c0ce2a2469969682d24789b21cd346d010234db1a25382c49914665806d46cad9a6439365d8468b708d16e2084d88d1562784c85389b0264cf50c65a5a46840ccf17655857c9b34cdb1530c750c25a4c996519068a896815651a020928a1a5a8da023589b8439362dc9d05591e5d9a621a08728429c8d4b47398e022c46a3645c6b07b2250110d2eccb2a432c21c4e88a85599640ccf04dc9740ca743c00e426a1a7499e558e74ac33c08b0e5511332741acaaab20478cb46c1b54b34d6721c28215696a1e749766082ec16a2a0a712e1e8ba0419762c4cb10f1ce6388799e13713225652cbb1626584d84cd9f2ac4b99e1ce63afa4680de45962083117544949965d853c2352b40c4ac9ba1e6784654f1361462a4cb31c02533c4ccbb544c14b521
private lemma k4_6_27 : ClosedState 0 238 (0x94018000100000000000000000000000, 0x68064400444404040400000000000000) := k 9 17 0x25c95a7a2ec15b33d6d0495a95e5411032f29e91214210648c638ac9694353d0d317612b2ec124077174a112e266d4ad28684ad2140d3d33c0d6a3865a4209227a282b3a42679292242da534cb0832ec0ce958b494334c5a4cb46c87a0296825c4045791214f2ac7f16711e5d9a60414ec22d4304b9a69b99e19e1160d621cab06327c7f09089090e4c89f2ec10e5d8892bccb04499617633c9b14263a2a0bca7a6782ea9e99e027a9a5658d224604a0a0296813316d734b408f20c59a0613223cdb09989993223cb32eccf0af1320994841fc57a6e50c8f101176598418491dcd30bb09186f0fe116358db554b084dc6b534990358aa9b68c90f27c0818d69b8fe5599607e02b15129a1a9964f89731d151541014b51b06b10711721e35a0207f21e48c6b2eccb07381fc878d665976087a064352d29cc70479434b49290f067087a5a809120ab21c404b31965d9a65481750d04ac6d0a724e4ad0d22a9691a14723403d9625991a27c0b1234b313699976083b1a23210619d4321c5b9362ba11a2dd2d2cd1b0468ce09714243d4309b23421ead94327c8314609258cb340c21a4384348da5a469b663821e43906266010e2eafe3a46d0c696a565d812b45c5d4b407b11637976454a113303d11a25686919174832cc041852b48ba0b48356a42564189597686a5a469b66784b88d0a327a3781466d8f602a8de5991a86814686a4e83919043a5212726eb49334548c90751c13350d2d13313d09b5444915d06f5049e9328a84c89693f24e43a320a31ec8da0e80823c8709908716ea19468784cc8704b48a8da2a48723c05d2350d11b36cb32ecd30bb08f1362cc9701ac872ece702888c93326c8721e69982038afab4835a3793206d34d755045a4a08354a405a5274f50d26a2e84353d01750d202cea82368434492255d0328610d44d41070a487011312469a611a2c4e7175513449d
private lemma k4_6_28 : ClosedState 0 238 (0x4090018000100004000000000000000000, 0x6c064400444400000000000000000000) := k 7 14 0x9704589b12e8799e10f33c4eaea11725667845cd311733c5d50b2a41a44d541275510504014042462821b6c093f4cd370812ccaf14112f0871568091960428654c23501232c08025080d32852526a0ab55c25c7701928483136a1811e299191364f4eb0b290a2bcdb4dc34c4ccaf2cccf083043cdb1a69793704c906918fe21e07f23245c834dc2852533c49428ecc8320a328e418d31847532c11a4f865a1e6080ee32d5748c2153335d15
private lemma k4_6_29 : ClosedState 0 238 (0x44090018000100040000000000000000000, 0x6c064400444404000000000000000000) := k 7 15 0xe2638d74b4234234d328423469850ca791a06b90f0f48091a4d5c702891a11a6385989b34c754b41326895e97842c698d74b40a131c8d0d12ec1ae3048d132858136968af234d34bc4f0468a122c23c2465b9ae0a1a5a879366982ca248992145797643822c8710b31c48cd728c1014dc7b10e0a70cf1829b841823a8e405434b48d0304770cf4b53743cdb
private lemma k4_6_30 : ClosedState 0 238 (0x4090018000100040000000000000000000, 0x4006c064400444404000000000000000000) := k 9 18 0x1a60f696805507d18e1e99e969427482e821c5d4f407a1eca105092721e6d899847a8629ceb21667836c26648c8d19e59859c8d106538a78a39596c49b5a406aca9526385cc9b0a31692024da860832343d96669842c7735d2d01ae96b320c8438352a55d027e699ce9486ba46a8aea08334c2561e850a4e1a62ed2d05d9a625d3321c0154db0852d2844b99e11734cb70664310d22648d0264c719e01a83d8723ab621849b0bb23d4f049cdb3ac8584689915f20c5749b31c1363b88b34d4308b35d2d15729a0348992348c84ea4869834c37ad25245d03107a1743491a969822520d34b55d01a54802894891ad21eaa2ba82ed5d1821a63044648d14293850cd318e22e2345d8cf55c50a1e0a30d61087109919e2a833c6306b5512620e81915420c176b4aea108c20c719e41821c8f34c4903f89202a3086d93204e0c40ea638479a635c4906d99e28e438c21710c4995a4024842b49196244dd295744ac1dc4d90e0490541dc192645ba82052c3121cd303133d311742641d404f1c46b4491d4d4b62b484658914f2ce94aba10112450c4ad9f16725ea7ad257415424b02a091a02490e33c750d2b2a5ac290a06a1a649c91aea0de1a65784048718e738ac82a4291740ce43834c5d90e33c610e70d40c24f8e2ba8379323a814f26cd31ae4386d99e2565644cd811521a61a635c870699b6678c21490847d7145259d169264850678a791e1195cca796635d751552d09392911443c0872ed7f4b48508508524641829e9685121c679a604d9523446390e738ea0bb4ac2a6c29910d318ebfa5a80aa217604da5a4287734c26610f1843490a1ae3b9a625d8d30535
private lemma k4_6_31 : ClosedState 0 238 (0x4090018000100000000000000000000000, 0x6c064400444444000000000000000000) := k 9 17 0x302808a0844ab22d214727a65863a86858da99eba8ea1b954428e80b1209ab4819953d016242a2c4a52ae8605412d20a72aa0285fcbb14e268a1823c53afe55d411d55109bb120c4a8e4bdb15a4256b495d504c0a020e2167165511235741a6a79435052961414eae8b482c819159020b724cad2da8eaba810b165815041966744903118957d5528280a4a42834c0b2538559a631d2d08b1422accb1ac216968a78bf925504a1a4649c202658c71ae9781769691942c50c859a6b390e1362ac14c3128c93228231c28e4dccb1a63a88580304714ccf26c0b21343b99e2eca74b44ccaf08f0ab14d5736c136698c70cb041ad238820cd305089b34c63a5a0ab50c2852332d2f1ac1361a631d431ae9681d49b13e2accb1692bc870214cf4dc07f1164193e26455996033d4750d2d050c631d4cb26cdb1b435c10650442cc70879ae31d2d04588550c91996978d604655b286658bb27c54487919264106939566d8aa8a836c36c43aaa8a89681ae4c8960cb4549f42c6b02aa322ac2644385d32c04f8e226d2f1b68aa5a14b1ac4642a638a828a8296999360d655a524297603b9321e81b695956264670872eccf3044a414e1453d3a40629489494d57413729e969295741962481ac2f1012a2574410aea0224a5a3ad4161485080a82087225591590d32b24a52f1d2ae8c1494a9
private lemma k4_6_32 : ClosedState 0 238 (0x90018000100004000000000000000000, 0x406c064400444400000000000000000000) := k 9 15 0x3d58428c5080ea1e95e304f10918788c69e89181446d1a29793d584a0830ab2418a082844dae61811b4b9890a6e468b134c1734bc9b93f58416646a8278a8e08317d4dc918aa0ea12f5ccc48a63eaaa6584f885840a762469e84384f8a1235411fc09f6348d0a34f47506d13b2663f8852c428c2cc214589569183493313f2665081822d88554490a766985584956d29a9d860a866583a82a86d5841f48540d3735c0892644d11e09d11e047184b351c7505994358c2c61eaaa4189084d8ab4ec064a143c20c438991420850fe06a44a9a2684f89292162c2c63f88953450d3d1b42cc1b4751620aa27c1062a9663f825e4f4550da3f8368ea4591a65809a4f8fe09284d10410428b1a468ea13e4e98200d6a68da275990640fe4189f03f89d534aab32604613444842864785989d9035b42653d1d441a8e03bafaa181353526e65a1e67a32232045a868c81fd7d27a9b9d62328d892813aa791e0ce2aa2385926c0c22d9669d8075102235734ccb301716330299a6e5785358105d4aca9a23581004a134c20c5582bc5592e0c626e49c830612ad1921e75826d3b15e69823d3b46cd10c08064a150c11a5454d4ecd335d01
private lemma k4_6_33 : ClosedState 0 238 (0x90018000100000000000000000000000, 0x406c064400444404000000000000000000) := k 9 17 0x5325c5196227c276699031ec1342c4b313e35808b2c44c8aa08735c678638cf1e243c6f03ba1e6989771c270570189622dcd719e18e33c304f121e3783b85b9ae2ecd30870490fa1844520d9300c46d2841063b88da064c8c1036a1e2342ea4390607d1443882c4711b428e1bc2f89e114b3284344af026d4d59c2ec4da5e2686a0ae286136a79161326887708b16e23426c870439ae518b164c0c6438b123c85046d4f2b6818a10bb0a721c2d29a93d2c408b55ca69ae14d35c53a1ed684e1761164c8b710b23614726c42cbb59c2653d21c4d49e962c98cad485082789f0bb2c47107721457428d3513527ab494108b1665882786110a439a60af10a2c42bc9934c2644390668851c879626782ec8730475033c3a99350c8308306128c40cb103588b40c27c63a162ed2d014c8b1a685a5e08a0bb21c46b6e10e3b8d148c27d3735c13e3782dd3d1ac34c639460751c48196259812f31c8d16e3588729c3d4640db0564494f49a9623b8264db1a405ac491dd734f45a45ac36d4d4ec53411a11ad299a6e10e146bf8116438b114c1eb3a2d214d1dc349468ca8610e2c54f4b411a21d4d03b86242942051a7614d1ad334dc36c51966579a60830692be4ba5a10e5098e16631c34c4ba760b14ec8502cd3334caf3441ac1629997625a1061ac50a6609fa5a214b14ecd335d01
private lemma k4_6_34 : ClosedState 0 238 (0x90018020000004400000000000000000, 0x68064000100000000000000000000000) := k 9 16 0x10b0858b1684c4a0e28e0b7b225453d26eaa88390b0264a71b2a286ca9aaaa563a4cd05059d53c1b2ac82eaa2b6836429c6c9524c8184b11754513724610627d0722e9e9ea0a73c429c38a4245c1d442c7f0b122d2b0a735c1d41b2919174f4a6829229c432ac1566ca8a053a0e45d234f52b1d266848c83a7a02d56c22c54a1e146558af364679ea9c8112a685e89f0ea9e80ccb1aea82a3086088d9215e42bc5eaaaa28558bd4f50b3347aa3220e2422844e490a0e1a68da8e0608ab24d390589a690a160af41ca701451924660817d155472c4f12b408b39d4702953d41ca719e7a88380f291a7246d0b01a63084151cc12c4bd4945540bd1542f5031fd850a34fc5542c53d45c50c91a5e1231d414f0bc792cc28c0b26995e2ac0410dcc11664982bc8b29ca502a828982b084e4594841a69c806a368b22256d08da8e2724fd235f5812c413e2080f82ac530ce418a38ae308c12f405b584590931160b20a4b315613733caf15411e3a837893116588ab1b4a14940751e4a30fe14e0b212f554478ea0ea5395e03527c419660793162b83486a1c4bd3342aa3a85e93e0555b95b54703c9260a63f93e59982020982c385854714719c4bd0f6e4b1028b32033a4a10428b322a8918bd0af28a4f43d0da789428c85581263695602987a16525089184b329428c28c5708b053a1e2b87318424c552f443c21ea38d70d71546c8fe2bcb13d515013748caf3654509185694e33ca909b95645c0beac256aea097a56578c15142ac2f2ba95aa4a466ca7e25629c0fe568c103c9563052b04bd752b455a926ca1e14227e8b83045295336c3654304f4bd1428c85cc8734d0b4bc14a2a8d909958c17aaa8ea1826b855a1e918308398b08f25e8c1055285254550d
private lemma k4_6_35 : ClosedState 0 238 (0x90018020004400400000000000000000, 0x68064000100004000000000000000000) := k 7 15 0x19c8b822c859620e60578ce28d6d2928584e56d2d28b8a3a366c8aa90b2152b08d90f2845042d240a1e42c8540403789258a5a0871232c5392442ec22e41c8b0ee589829284a407a248458775a443d552c440a5a2ea49421e2ad5524a909221160c4121272919160bb21c428ce0ce032458de1163e8b22ea48896821eb7a5a4043d224d93d41692924a4854b50d
private lemma k4_6_36 : ClosedState 0 238 (0x90018060000400400000000000000000, 0x68064000104004000000000000000000) := k 6 10 0x1dc53a522254512912d2c244a5611b5040ab50d2b0b305d10aa28d946c2c45a471097a7a9ca2a9680a75148aace3385552d22a58a1e8080f2539562bce9
private lemma k4_6_37 : ClosedState 0 238 (0x4090018020000400400000000000000000, 0x68064040104004000000000000000000) := k 8 14 0x2569682452510a5582165fc978e22cd2d2bc0879d294892a2a6089682e8db454b3001a5210b48c17c11e0be0481548d894a4630670fcab24c24636848c95b120c2388de12b62467036a5a4557f08b90b4b5570419ae10b2969693f1412168a8de2bd2f022ea2a7e25e8a82083084713d06d11c635fc08cb3a5e968e20eb2448321c0a91223787320c086a2818885057057214614b47108726ca305912d06a0b220b1625e16d62c5556909eb1659d294b40c6949823884b4712cc792ec22c57822c578b602c8b66382b9762bd2d1e443c75848d2f0ab36d2d003114d8f584710578e219d47454850e921e05921c87a8a0ee4f515244a7
private lemma k4_6_38 : ClosedState 0 238 (0x40090018020000400400000000000000000, 0x4068064040104004000000000000000000) := k 9 16 0x28c489662ad3d01656d053554611820b1166308c124c0c24594e11624c08719c3998e1665d96207718e589822ea094962918ab5f49119433e598178592ec0f46705590653c302aa83c8b12cc47ac2055906aeaf217d34caaa422a81e434caf14e4f8c24484897d1572e6bc80c5412529785390e052049ada3684dd7d6043125202f16c0640534f4c185e24c3102f83324c411b5392c4a149430ea08bc8209432a6555891796541bc106318b35cc6ca829182c52339c2ecd300e21842d4f492a720558b218767c3f3126053955453c4949eaeaa08124538bb1c42bc611552c5691390c2215514b451c10f4846d91b51c8b859a46c3807a9191b2ec27a91922a9815e2c9b212648906be8598af04488a4945b022d3b2465d8af0518c65587e0b68d8224b315e246588c20712ec6d09c9694b4879b2b68428b482cada5853912313b6240af1766c893165390592155505552325ec48555234e53d04a57d1e45e41e5614f49c8a996f2da96a4ac69ea058b025e53b0598ba27655a821561762e614ed080ae598ba2c5894ece70272399622ad8d43d2f05cc5b2c429e0414f4a7aceb59533ac0c2518b69692c455a861621761685b4a085ab3861cc9aaa2aa9294f6653b058d894e44e56d2829f853cb1156286b3a1e9680b10c2b3a9e50d2d46d01
private lemma k4_6_39 : ClosedState 0 238 (0x90018020000400400000000000000000, 0x44068064040104004000000000000000000) := k 9 15 0x4b40b244a42a3815c9ca460570cc56c9582de30aa6be95f39c524515214b5472c40de09b0cd472c4919414a42429e814234d530aa9c921021c570cea9824c67122738a151cb1031e58a4616295a7224621d1b4a50714124602c4650b146c1f55d5f450a46252a0a7212b5cc0591e430912272366ae8fa69a420fa0ca368851a13220d08b2308a92243044f5a11f5210b107755c4f47d0b128539065032a8e236e4912a0a5a8582cc609262461231ed3923616f4e44e4969ae16648a7a1672da07d19c6b9a6285b951cb11210504a4acea3a5a0f291835c8dabe27a918184448b396d2c5474b465036962509768b82e6a295609c8eb1b56d0afb02a28a29550bb1632ad4113d0a31e45b4a08da9ca169689c9ce8084848513f05485d906918ab4a57524a24641c4a52105251b14f485b94e410720691a720598c2215751d290aaa27292b1a11b2469c925043cbb1034a443d014e479043c8bab65d85d82cd390bb1e454a462ad294842069084847943cd95b44942ec2ea42aaa4dd4b05ad512c46ca5648c24c126558a936448418702d4719cb10b108730eb39768d80b29d8012c42c42423c82e962b79b2162a3a1e28e0625552863c8614a4890c4a1e35c4dc8d90f242a39292c5030b102e9b21b243d6d2a20b336c58ad28da029684a4ab0ab1629b84489096206a5786b9669181562cda548c4ac48d9f28e3652141c40c2ed2124a12151c6b89d976044a06a3a5208a12b6745d3652d45c41d014f4f5
private lemma k4_6_40 : ClosedState 0 238 (0x94018020004000400000000000000000, 0x68064000100404000000000000000000) := k 8 13 0x2ac4084598d2c55524a14906a949010a70934a4808e2024a8e4a48b08b1dcb14b40aa2564bd8d087a8e589295542aa94a8217514d20e40c594a480a7248807ab6a7243415c40c8694e08928c28c9088294825651a1e80a5a39c1ac35c4e496a4213925a9088222e40c8394694a46548579212062b610728c58841ca31620f88d8ae948a795548575007d795250d12326e2d651d2b019c71564a48a1838ab222ea4ade2aa525294342ce50d9716717710e45d975bc5a4b694928694a3627280a5a1554a45bd2120216721d1b21a558458aca4223607722c0b4a71792ad2f053a9e4dd211ac26eaa861d6f4b4b143cd9
private lemma k4_6_41 : ClosedState 0 238 (0x90018020004000400000000000000000, 0x6c064000100404000000000000000000) := k 9 17 0x4a421650842caba0e4ad21554114574b48a21c4564f10ac8ea051ac6a1a5208729e28ea48a794943c504a4a1680b0a4288b840d470588a342cd910b0a4a162290a958a381aa5202cda1115470354a47505d8b11140e23a8229628585d4354a485465554b40eb15ca30b3a5a6c8049952364918d694a1e28e50c2869488a252296b3943574085aba8092959c95a829688c81acc1010651a86b49494b452d0f4a452494843d2948cd95d48502b94e42c50848d694a402aaf24f5234fc16438832e248e2ac850c575a44a420c1bd64429062ac9492844c8aa0388995a4a49160b23f8ca9689684a42644886a978db1ad0f364246ba835848cbb1952d0bca96252438969b66c982aaa1a28e1ce9d92905890e36d810bb016aba05a3f962788a906d848a36434246c6894aae3ad5d021c6b162488eb5d4c112b1571d68c848a3678a7e14606346f42c8d88a09e8baab8caa0842d3d0a30a30d62b8ea02728c5556428280806d43128c0315c75060431535012844085183b8fe5890a0cf162a38c68114b155d0b30408d9762c547464f14b421646d410b119e1761769d8b38cf46d1716710a0d654a1696835833832823b0e18962087634554b101620885104a35b1a9e9220608b1135552151905d8ae93d56c4b52b4642ed1b3c5210e703c4732c453a5648c06b146488a948c96a160912842ed2345c24501059c872ec51c2ad4133c5bc169620d65542cc4d8788a7a5251c2d2c44dc5599e24d07028c9118291828ca94b50b12d122808060de049a7a9192207f4a439c4a5231492b29592224654a0e405894e525
private lemma k4_6_42 : ClosedState 0 238 (0x90018020400800400000000000000000, 0x68064000104404000000000000000000) := k 8 14 0x6b08a206d1819c8b146588c7051cf521a4587a9460311165d42b1fd150250a88879075d4431550ce589ea090a0e43cf5091a0e92a72087a06434e90164e917d5518727a2324e50b21a92a5a0b20c68782467a9191043497603e15c2467a8b0a4a0b68c85a2c48b035c7d10b21cba8563fa2a3c81d296a1a09191224a8a0838d691886a1e7a84b50b20e929522462169089683f8ca1a2a2a56071194162388650458e23aa8a029a9692161db715d1546455440c26e879195552d3a4cd11925a4948a890857d2b434748164a32860ae0ea5189361c68a3213714c4b5191434350f04308b28ce751c48c25a2b8c71d46b811e4389348c738ab0d41075cc39d471d46b8be176218d61193a42aa8c8e933448c859074948aaba4288589ea5618710a968858a19231a515464f1
private lemma k4_6_43 : ClosedState 0 238 (0x90018020410000400000000000000000, 0x68064000104c04000000000000000000) := k 8 18 0x14c0be2b8748de2c8464591d24782c8f51ac0da0514450ea9693d51c85b0e0861aa3204b086aa9290da748e20f51d22c8668f11d47d0e90e903f2aa0da22d790748da164710790b24488f51c6704943500f06614409609963715231a68a827a9db0e07121426ec4aa65b5172162324dc00a2a968478608c748c69a726b811b4ec9bb0e8c81c4853a403e8a9ea8784788909ea2e06386a8a93d1c41e4b31128c82463ca2a7a97649842d251d203fb1e0ca3446b11e928e919c0b610c7f12120e0471fc21a525444b039b1e0e63882181323c674ac3122f8748fa13719c7391e2250f07307906d454c70328d61c48535cab03aa7a13f03292622cd312b1592429ea5a8b82584146c0cc5586142d25035252494f52a401ab1615a2a0591750d477022a2a8515d4351acf501a68b90b11723629aba455251ea3e92209ca2e46451445c8ca4aa390b05658101ac314f41161885914d39495151b410b41d393c4a1
private lemma k4_6_44 : ClosedState 0 238 (0x90018020600000400000000000000000, 0x68064000114c04000000000000000000) := k 8 18 0x2460a635c1bc575642362ba423c8498b311512d25e1582d8104066208de1b4570ce4982b9a64788c8f50851ea208911c41151bc31882448f218e22e1ea4648ba7622e8d9663580320f8e200c2583888f34c8727c0d34948f01ae918eb4f52512325a3ad0d0f546c6b04d11e082448f25482988311e0aa1e434a3208324443ca9087a4245441023d3b454593d42561e52d1232168a8cb8869572d64784ec06a6248510443a5abfa3209ea768a9ea389460e622a3888a88b9194f52521a10d58c1523784781cc6f0fec28ae086a7a3798e96805e639171bd3f28ca1
private lemma k4_6_45 : ClosedState 0 238 (0x2090018020400000400000000000000000, 0x68064000314c04000000000000000000) := k 8 18 0x19ccd04e51b4948a8fa23c11549420e8c8d3554911251d29c831d2f2466b8d606b19c1d233599019c2f82a00d555fc6302f9229f9260d731c890d30d32063e8344cd20c1c4494d312b07107160d2f12b07107160d2f0710715ad476e423c0301e53b25ec18ae3185b01710a1b4831d41fc1fc668da0d322a1282085b1d47922430431c60a4a00da1e57311d6318c25ab9a0620d191193c46b04b56351ca185547921a6990f24c9f08a8e223c164308184871f421c8389692b27a5e5471c451c5fc8723c750ab02f1252ac9f0ae30a838d605a0b21f46906b0fa308fe518868519151b421aa28464c745491041d394f428d153c4a101a8931944354515f01858f4f48da46032b529ca5a928868e9214a9
private lemma k4_6_46 : ClosedState 0 238 (0x40090018020400000400000000000000000, 0x2068064000314c04000000000000000000) := k 8 14 0x165190418d60551ac69040d390b4793d41ae9b83ea1e0fa3d53b0f51668d8869d64f83e87a8d21591646128c08b11d1900a86d494868d63325194224a4340de0f88f48c665191e213d1e4668928699ea1220e2c3a329d81b4668f28d843d0d3ac9f06715966419c2f8d6334ab02b8961040c22c8d612218e7a9191c43d47d28c02f0546d232434464a328493035c7912413d0ce4991e0419162453d1ac24a69c9492f1250eb27235d2f15d8302988d8ae11b15c3360c0321c6693e13d18449414c428911c414c594340fa20c48c6b1391559f1255ccf505905708622c71464a30398c74f431c4790e24a464a32847501ae698f210e638cd0d702d1fc638cd6dc1fc484b99a643c1b41ea35cd31e426ea38fedb8ae0cd1b48327c0171b47906d06d3d4928fe0c26395628489
private lemma k4_6_47 : ClosedState 0 238 (0x90018020400002400000000080000000, 0x42068064000314c04000000000000000000) := k 6 9 0x5f10721a5984346b2a45183a490a361ea0793a466aee9188d9d6cc848848c75a7a334a909128450ca345c1ac4483385f2ac5083587d28d4b
private lemma k4_6_48 : ClosedState 0 238 (0x90018020400002400000000000000000, 0x42068064000314c04000000000080000000) := k 9 20 0xd70d70ea0a88788c90f0a9142e9850ab63783f88f0a10a974cb78de07883823241db32cc69ba6166b7866cd88384653714346c83b6620e0aa244a914228c46c7581e07746c75866cdafa21e20ecf88c9071ac41d5d09f93e2ad1b0359462845984784795611e518b318c1510708690767c21eaab6a2a95d0c746c5710710f6d441c46483b6a35883aba13e1dd1b0cd8301b8fe17c06e3f85f6840f23f88f66c0fa518a11661e224a5483e9462859b02a8912a4518b35f46f07f0be0fe17d9b02c8fe23d83087a9650c7585980dc6ba9650c7593e16445b4220e31c6bb363781e11e2863ac9f07d28c598448a18eb27c1f4a3166d083c8a18eb27c518b35f46308c90d52c69886a1e1074dc69850a1ed080fa4f8a343c83afa2ba8e062164434a902aa5a3c4b304128427e8d88d9d623623243d4b5dc24a8d9431633ad470508ce4648390f4ec0f04487a4e400646520c3890a3d44106515419a3c88b1f49f0710d6518968f12cc508ae21e12d43d3b0ada2e43d4b11921aa1841d3921e8d86623623243d4b04fc9f1528d8eb60c52c52ca193e28c59a8e20e43d3b08f1432a4598a314b1d6c18869071431d64f8a3166a388384795621e518b34ec031390328820ca2a8218fa4f8359462cc5712d1e211e17cab0f521a5484890f28c1518c43441d3b0cd46c13e554e924a75896c4843d4b0cd46c27e46d1921aa1a9a0ce33417ca310d2845980388686222c494a91212cc434a11bc1d24f8a3087a8ed1846c9f146ae82484f9071ea2a84f8a600e2fb3208693e22d63246bf84180dc6985610c9f14630819ca916606383a22ca91462cc6f0540f03d42b60c1172764f8a14b445d2155412d3a48693e28d0f0a121e6b86610f31c1dd1b1d61e21e2c188d9a6548479462cc46c8789f841dd319351c43d834ec0cd60d1921aa58eb27c41ca31992cc0f0838ea43c1a67a9252a419a8d9212cc1518da7
private lemma k4_6_49 : ClosedState 0 238 (0x90018020400000400000000000000000, 0x42068064000314c06000000000000000000) := k 4 8 0x3c8065484611fc4b47927c17c4949f11e548a1
private lemma k4_6_50 : ClosedState 0 238 (0x94018020001000400000000000000000, 0x68064000504404000000000000000000) := k 8 21 0x4ad0f11746c8f048d0d29ea584fd2322e4053d1ac07b104570918d31048f14d2242022094e3c83486d16d1234f4928d60691ae2b87f20c4341171bc368aa4788794b10d252918d6208879125184f40d6a2ada9492100fe7496935c94a460d74f49581ac498a335c37082008a378794f492b1a478478a31f58703a43a5512429e9256341eaa68b83392b1768d849a0296806a9492146c809ce15914513b28ea793761d2d43cb11211034f440c17c3d10d24c46c35d6d2c52906b091a064353710f35cd912d20e02446b0fab38ce8da025580aa9e91e10d236a984dd212368188304353d23d234b411e219560f26995e21a2729e84f5031034e48da5201d4a74f52312115f0d71769d8a2858a8e81a7a1690e9544b14ad170ac92948c95a1a1764a51b2029685d90134c2464ad0d2027396621a00830cd7f51c94a9e4951b09d94b4f517097a9686a5a25a1511b296a9e4350f11b39cc7
private lemma k4_6_51 : ClosedState 0 238 (0x94018020000000400000000000000000, 0x68064000505404000000000000000000) := k 9 16 0x46c558bb1e40e648c504908484711123085551427d2f4b4022461032a28d718c3684aca327d2d04da42879760db1fc27c7912d4dc43cd72acd906b9372ac2acaf13f04951b21e558b31ac6d80d6499174a486aa201a6809562ed1b206c693d4e4d124445423c48816444a8a5d5210919034bc5553b4544bc1640ce908bc9228c923514a4a4ac3890892a2a04954741d211251254ec8da2a73aa63442b2aa91b067507033b3a18442a8a9588a820ec3a8a2ca6e908049a8ea292b46ca19ce15945523494115115754689ce0915148aa461aa5204e0c41662a84d0b204424a3589b6ec9112912926edd9a14547542f248885514aaa4202369296629c9110aa2848c90a7e4dd1561d195f4039922344454dc4949082ea1aa528182a83a8911dc242a99168a895a0e9182429da2a73a7a2020824c821e46d49322208652140c28791b3a414e13851840c731466d88a2aa544146908c209d93f45424d4756433a24aa23c8a294910f544d91641c42381262c83d62caa8fa3a48b008c178fe4989903fa2a3086cc455891552a22a91b4ec29c49a8e4f4792cd8701e44cb0e126264e7296a39510cf00ae6b8f2ac9214f414626d2b05d2ed5109309b4ac8da8e8b82ed890bb0eaac95145445c45426c538ce35d4740c3028aa02a9a5a2321292468d826d5b464bb022c3fa8e3a8d702bd471d40ce9d9ae8c828cd748d15092863a8e12635a2e13f4a44ad55067a7640c6b12b296a3a320715a463a360baab22aa94a3213b20624a3594655c590af1161592862c94638818b0acd71144043924b4590eeac822a7a929128a859c3f09fa3604b28c6b2ed211e406b52c958a4847a8e4ad1b1590715a5154b4d95b4b1
private lemma k4_6_52 : ClosedState 0 238 (0x90118060000000400000000000000000, 0x6c064000504404000000000000000000) := k 6 10 0x42c80956015e418c2524154a4808aa0ea04f96616628c9307529d554a443d014b40c2244ab080966126558aa04650329c29c8b919554b31d53d
private lemma k4_6_53 : ClosedState 0 238 (0x20000090018060000000400000000000000000, 0x6c164000504404000000000000000000) := k 7 14 0x156808674236558af59d014b4286286a3a3203294e15e44a3215668a9a15e2465984b48390b2c40fe2a9563e8d14f55502ca520590daa39622861941d428cb11562ca1600cc7528c48a3243c5048c88c8b21040a718c408e21644510b21e464652ac4b40b23aa3257845c452cd0101fca72ac23c46465042a3243ca7132589a20a92c423c4b48c95e2cc7522545
private lemma k4_6_54 : ClosedState 0 238 (0x90018060000000400000000000000000, 0x2000006c164000504404000000000000000000) := k 9 16 0xa4328194c7166c78e722e28a688345392369482a8328fa9080ca94aea0194ab14687a524855505382ac611823280af125891543a912aa85d4750ab0a71ac614a194d5cc50d5d5550b0a70590ea4a41323a85fd3b216c396217310ec394eaaa8e96816244829c7103ba5a588969663a80913acc729c20cab0290710d4b1195554f40911c41c4650b31d53d0ac9231223a84eca588786a9083a85cc0ce9eb3a9db0e9691b51cb104281a2da2aa428751642ac650558ca344b10750379662ac6524c0e62c4652252905385919416425a4a4af1d429c5ccab1955505586a06b4a48dac643d4342d4501854518527e9682ac7f10f29c5882a1323aada06b2c404920c27c519663f82656d30e538244992c4150af0923aaaa25a0af555c5058ab205a0feda99f55575021c3f95635a9a1a83089108b07f1224f8a72cc43c2cc439220ae5d4a72c42f24f8236bcb864884f88355407e858aa8aa879563282c84f814727c1f05aaa8b223caf093053ac60494f54727c1e4398ea598b122451c50c312b696955c04ac4aaac289d94f66419d3f09104192659853956048ca711ea28ea578620af20c03ab42505b12cd4721e348e28aa3211e2aa8a90b09693e09d93f5552d25e518164a358d19085a5215b23d1b34c28c8d91912908f46c08b1ac44a526988382aa1890a94a32a282728b9a69e887919097ad2045a7643d69155605890a71469ca2a0e2a282290a96962029a8a8d8ab850d3b29c948a2a368c81555cd854ec27c36ca71730772e630a8caaa50c31238a7a9da2a0ee8da5a5989691906725a878a681ad67094ace3390746c4b5190858a719d0f51450c18359c6720e8d896a3212914e33a1e2284bd551190a6a364fd2925ea28438a74b48502765052d59c6707909691936d3b29d152ad01
private lemma k4_6_55 : ClosedState 0 238 (0x90018020000000400000000000000000, 0x6c064040504404000000000000000000) := k 9 17 0xd65d89185184d81490128a2681d6256c4aaa0ae1ac751c5690655252d21e5d827a17a2a0918863c89a18e3295602e9514b4558c603d1150eab4a5a2ac712bcd904292943c27aaaa7e0d60a721d3f51448c95887a8a17904557d32a31a7e3ad230a743cd9264910698104851e4710d602521c063094871c41e44d26c42c4f86c8aa9224ad3f031c3555458c9f45452c091194748d61f45543cab0ab0ee23c17442d151c410e11e969231c4bb19e5784c89312f454759666082bca70918d65d842c4b13f2bc5db6a27e1254fcab0012ed010a7095976808ac85d8af6d425e5d8af4041c53d4fc910518ea0750c448c6b0ba5d8ab05382d2189465da8e14110e8585197629db5029c5728c358338872ac002b495e8085a44d88a9490a968558a700c4591d4538ab56442c35a5e0b206b29c8b28c06b0be24a3a91910408316519604190041664834bc6b10e188aa13f1544582ed235d40aa599062bc91061c9192f4f448c6b0eb28cbb0239232163595636a2a05d48c6d85181acc7146388359151874fc852ac11c2682c89f02d8b2204a31b6388419471692b2a28ba5785cd3f0aca7a8a81c4a313d1595145d4b41ad0f2ecd928448c246c290a0a713d2ed2304acbb48ce75143a42cea08ca4acba82862869ead2565751d44f414b1952f1592a29e8d6256104a351407715d5905152f505014952d12d0488ca12322e9e92931c578ea12357496a4a04d1dc1042ec654f42ec6382ad234bc6b048830e378aa5d8ab284a35153f101117055a02978d6082518202978d60a1104a30ab1760652ec608ae28624635a820771055d6148543ca9
private lemma k4_6_56 : ClosedState 0 238 (0x90018020400004000000000000000000, 0x68064000100000400000000000000000) := k 9 16 0x41c7388b1460191391a4209460631f47f1e40ea7383995666850d2f0c14644643ad0d21e738f1142a3830521121020e1eafa9091939d4710711b11b6acd308714206734d07236a9a4a22e0288fe839093c41ae908126698f1484485092063f83c46722c610512320a2464d3119212789229e9622724641128ca9a0d327e8383c8d10c399f4e44e4baa4283a46047b3e9c83fa620ea2720aaa28fe272424913c52b01a334d4551c55d3f48424466a5e48d194f42aea494505193d20c50a7246c2aa588919474e457c97923424156af92346cd305348516290a3292851523095a8a8ca1a858484d303b1d42323055943c09f1464987534c4f49292124673827d1921e2424645450f24c494751e4154a168427a91848cd304bd7351ce749422c0a534c931e4f55d40fe91943042842d2f22eaa8a9a6e6983f80b59f2ae3c86110a91827c7f0ea73a4a1474dc9184f5250774bc4f53758c07f0ee3cac628e45aae12551422d5748519155050aee45d3d1194dc1fc22c754bc92a1a1a614a2ac9109f1fc498358730c23a9ea41835d652b61373d486a5e081a6e7aa4214624a4dc4841dc9e93e069144a3166db851b163c88184287927c1e4a320d1910d12113746428e3aa4a9d852a3673802d8ea5188b2cc7928457024d3b2460f8bc84896229c7712326e5193d3c515
private lemma k4_6_57 : ClosedState 0 238 (0x90018060000004000000000000000000, 0x68064000500000400000000000000000) := k 8 13 0x21e609ce00fa1ed2119c731190710fa338434330d63c922558e74f40e443c294a3126418236ba93e0ce27c2052320c1551ad2109090e27d1921a6995e11b23248d0709ea724341640b53d06a3390929c2368c90d24cab0698de0c2a690d3050b007d4d21a24c4f4458a348c8315e0aa88595a9f90f48c56c073146c18861b810d6719c1e40aaade9a90d43c26a3c86748d95084a1a9e94e959566c834c83027c7534caf03643590643d2310f4d4ab053a1e6084184487527c0b61d4d32641064986d94e55825e13224d811e4a73044849b8c0b8208315634a7a28cb346515
private lemma k4_6_58 : ClosedState 0 238 (0x94018020000004000000000000000000, 0x68064040500000400000000000000000) := k 8 12 0x14a5588c85692b39d4709924612627c7907913227cb315e21a1ce0791d4d32cc0ea6995e09314e9e9565286982252f09115e9195668a2a08392255820c55a425682068794e15a3798267849810a0f8ce2461dc8b504059504ad0908da0fa434a71e4c10ad84982441f0e6a0a1e5690608dafa1e88789b8a713421a6b8da4c82468aa7a5282150f08dafa1e95a559b212610a1fc51131121232ba867a6a5680c290a0e13d4847d15a7381e80ce91a064553d0cf0cf244ad2acb1
private lemma k4_6_59 : ClosedState 0 238 (0x90018020000004000000000000000000, 0x6c064040500000400000000000000000) := k 9 18 0x12239c2cc15e1fa7a838368122839091953d2c41429c909049a720934856d16d1b42c4224ab4f4d306d5050b12b0ca15e28d390eb2168c8286399372422424253d24433ca32ac41c42483a7a20e1164842424887f41c22c3fa129e962788236a39627395a0af20c0cf1b25095e305450538cf040a466c94234c03592250867952a282844ca566c95608548cad0793053f052c4c8a94ac979b22560fa28eb795129c5298212b22e22e1354ac24d235543029a8ca378429566c95a8785082b69194221e25648c992ac4d415620d3548c17948c8ba924f4652b4609b284a1a2aa12320c2064f89328426a3f8912c448cab4f42c4608788aa9614dc9c8a60f12c4770a10a12cc34c3a8a7166608b15b413914c3b962026e272be8ca1bc9313e3f89c91658828a9d94209f5ccd3068a729195eb68da051afab1828c22ac60a35f5cb1ac0da489a23125282ac1b4d33445141452aedb82eb1820c48ac64e59f09b8dea394257827c530f11942441e4308ea2c611634d472244994a5980a22857d154488338611222e858d710895f40e6328459e2dc806ab89e20af67cb988227228942369629e813d5048492234cab0570851460d624c6d2ac26e678a72bca1182a6a4a1420cf284af09f2c424414742c6b14e5783584d020c3cab2678a72bc599420af134c153424425eaa95e07a0cf0ea37891a6a57835891857ac6269565084f82103256413e4c84895706b5c4908da0a15c4c48badc9629ea32034c532324381e5552644f9420554b0a7a508b99a63a94a0f22469b892827d6321ea1923284529560e706134c7512609320c1041a42daae5d4286a38ea27c79122509660b683e2865385d4a71668c8f234cc143515
private lemma k4_6_60 : ClosedState 0 238 (0x90019020000400020000000000000000, 0x68064000100004400000000000000000) := k 6 10 0x56cf5142202080a7a1e821840535282498da7a825a46d6719ccd2ac03548422aae822a6ba2e9ea467a9760558578924482e942958156988558490d489035244f510f08912295907334ad
private lemma k4_6_61 : ClosedState 0 238 (0x90018020200400020000000000000000, 0x68065000100004400000000000000000) := k 8 18 0x2128691501b53d1742169e92f1e52d10d1161d22e68691517c25a2e675a1a42c0ba13402425a2d89154cd18c60711946d10d20589075a1a0eb0e4384f57f097a5a4850b0791220b34f4f524a8a9ae09e9ea03385a9eaa61eaabafe12952c9eab60eb2729e89ca9695a2e91880853cada4a15b45475a1a21a84a4612d4352b12b017d4725e9586a12d1522f8a38a39d233aa68d9ce0b3832844a42a38af92d4f52512d24a86aa612d54d2f1250870ab8de21c634bd0b02c912096aa644a422427aa366980ca54a1a2b63d48aa4642c48c4ac5d048d553d495a4221a7489581b0ae39ca31bc5cc18cab8ae17a52c13d2335c0a8a464d52b0d4e717d0f
private lemma k4_6_62 : ClosedState 0 238 (0x90018020000400020000000000000000, 0x68065000300004400000000000000000) := k 9 15 0x32c18f50591e4a31162b8388a123c27a3347903ca1a3d48b00a4cb8ae16479003d9f15ca38d71c4a32cc28448c69a1a3d4af06f116434838a1042881132878a12b4504af40407743454a462840e943c5700a49791b494878a115c9f028c712148f2f40a680820e389469184294256a1615619a5682429e9256ac34c87a8e0776ac1466990f51c2f034c7527c55848c69a7a1dd5b04f9a6a388610f28c27c378548518a91dc6ba46284b304281a95221e458b360cbd15d290428f224a4580ea5182b8e71dc37a4a034cd715c4f8f27a81bce7404b301641f48c236698a14948095e08a122ad9568a81dc8794625e20e0ce3788748c16ca12bc10e929152ac1522f86688790a0d734ca927cbd42c8903387228611550d37033a528d802b1bc19a8633a16b3805c6f05f0dc35c670670be2a409e3388f2140828791b3356718c20e8093511b0674dc83a526d81070ac1bace69843c929a62849f0a114734c87aca0484c48c6a39a6a9832847b5a0c60cdb90775f433421421439026a36198158428721d59502b0eadc842a9a4603ad0d3a45480046534c7904f02ab7221aa590907c9106883e5a4854a40918de0f922215152f40868a69689883522485021d0924294807c485ab4a480af24895a0ab06516323691a5254803e948e71dc912cc93
private lemma k4_6_63 : ClosedState 0 238 (0x90018020000500000000000000000000, 0x68064000100004420000000000000000) := k 9 14 0x4583c9ae2520e942c1e50748c12d1e49312b2ed1709490b4ad094f44243329882a62b9621b25785897623642c854ac08b15e6c8126458af51c6d46c28e3688517687a029695a11707c24674a7e08bad29f8eb21413d174bb1550758676959d0931c427a504b4a5e4c8f20978f25d8a72152d03a8458aa2453d12b0854a4a700952f56c34c1745505325e3ca7a5da128689e8558d31223c88504e4b139ca187387589d9435053d4bc17697814111c734bc9fa8614329e588588ab1953b4b409353d2d46d0112d26a0bb024116918d354d2f0bb14e55425a8b80f2e0a5e5fd231a6b8857842cbb09e368278918f202eab691922cead21434bc91ac29ea1a8a80bb31d0b4b45e883816d2d04add74b49ba2e41cb1058a364344e55b2ec4e484816721cc70da588638af36d2d42c504162638bb0ad0b11b40c72c45d8a63ca360ad1b43ca1a96a0217a29c6841871d5550d35141d5615c4bca5e0da0da0da1e47d5c41475b46d584b14555306c4750c40331cc37b6608719c24c7308424c478ea02244a1204e5b10c4b113942c1362085f4bb15e2e21369c96218a2a09c916588b19260699624587398e108294246d02c57145c07acf856d231a68384389b42d391890751761f85d8aa8482ec8b1260892ec459d60369265d88b55d151e44ec20e45d390d9ae22b654d9f455230948bb424d305d055aee0b8c7504914f525
private lemma k4_6_64 : ClosedState 0 238 (0x90019020002400000000000000000000, 0x68064000100104420000000000000000) := k 6 8 0x11526203999a56a56047a1e42ccd036a5e27aa0831c994b51540421c318878e603d2146711509346c87a5a1692b415a23d690246d1010478ca225154f4f5
private lemma k4_6_65 : ClosedState 0 238 (0x90018020002c00000000000000000000, 0x68065000100104420000000000000000) := k 8 14 0xb20590650cc298e243810c248c6498498991e42024983d47b03f05e4d89182182c8909ae1b82085e3187324c334991e408688a3c90f1f40150123189187e07a988f2498ce6381c46709b8e61e848d0321e0ce1c4d12026682ba388838b23c82528a8810fc654341c419a1890921c6d95a4883d443cd0afe0f8206d0afe008b4896b420ad205bb0d42569684bd2d4341852542c24a1cd4114303c98e85a5a10231d0f4043d421c134548508704786a18463048a1a4948118e050d2325a9fa1a0c292a16454c1
private lemma k4_6_66 : ClosedState 0 238 (0x40090018020002402000000000000000000, 0x68065000100904420000000000000000) := k 6 9 0x24236cf52022360cd1c464c795941ea40471132cc8120a18e21f4f51125180fa9c891494244345572868684b48da82808c21210a7a4a4352304dd875cd411853d
private lemma k4_6_67 : ClosedState 0 238 (0x190018020002402000000000000000000, 0x40068065000100904420000000000000000) := k 5 7 0x5954342c4ed0f050d3f4342b4a593b43d2910b21a92896887a5224aa0859c674ed1b
private lemma k4_6_68 : ClosedState 0 238 (0x10000090018020002402000000000080000000, 0x40168065000100904420000000000000000) := k 5 7 0x50d3f25a86834d254244f46d93b41c07119c2ca7243d1b
private lemma k4_6_69 : ClosedState 0 238 (0x10000000000010000090018020002402000000000000000000, 0x40168065000100904420000000080000000) := k 8 13 0x143085a8652c4fd1b66c52c1851b5dc0531f43898e2cd2307a88227a4847903718e518cd10f3a41509ba121669194b10f46c1b02f47115a338244710fa2f81c46710e398398b395b5d41cd4913c3310f0a5a7a27e52ca35dc434a591b60c35c11e30b46112638b348c25a8590921a01e8f23346f11e13c610388de13c4794606f31c1346707c15021eb397f31c434d710d41c6f01242510a3880a9363385f0d723c0908d8a191b5dc9d869a163781bcd717c1bc8f00c63
private lemma k4_6_70 : ClosedState 0 238 (0x10000090018020002402000000000000000000, 0x10000000000000040168065000100904420000000080000000) := k 9 15 0x11b13f48c46d9b086a7e29621aa1b3604f0adb35f443ca191b10d21250c2cea193f46d9b59421eba90714b14346d9b13f28610952ca18a1a36cd81f4c716691843d7520ed9afa24a33449466b369d82a0d14fc8d859a46068a7e8594b236cd84b5431071a29f8838d110952ca18a1a36cd81c43e98e2cd235f4344425432962868daca0788788d9b641c21e2088d9b641c0a61844111b36c83acaa088590f10f05446cdb20ebe87a87a82a18e6d860a9241c25a1a8988c22965196959427e8692d19aa0b360aea1a4254b03ea7243d1b60c17c33817c710fa4782f86707d23d6510920ec1866839885595414ec3312d06ba7e2de58cc70a7b7659a46236d982ba388ce1ae2f88f60c46c21a4254b14346d8359441c3350b0f55bc41c87b069d89685bcb198e14f6ecb30d74fd2311b6cc0e23385f11ec1843484a9627e8d88db66b288390f12519ab2a760485bcb198e2129f8dd96616621231c59b2aa082ae6393f5f427e9190f25a05641c2b466b2aa0b968581c4670be23d8303c630730f20ca28a398790cc17c478c629646c31ca1863a36bb8a189f89fb2aa089faee85841c3350b2de20e19a8596f71474db35953b17520e10952c8db3628610d212a5943236cd8ba9076cd7d1091a642c42485a8607931d1b5dc494668928cd7145d483b6624a3359b4ec15143096a8646c46d9550452c8d843484a9650c8dafa07613d6508da8634d4166c216a1856d0d212a5863a36bb81e27e2c6a588691b50c1b1bc03
private lemma k4_6_71 : ClosedState 0 238 (0x90018020002402000000000000000000, 0x10040168065000100904420000000000000000) := k 9 16 0x928cd12519ad08928cd62446c2766ba5a43d65038838b8a6381c4c75dd2314310d4fc11b31d43086b369faca19a19ab2866b369d81f4c748c2112d24a236cd8a191b5040fa63a460789f90f1251257157712519a24a335c5059d254b487b129d850cb198e4fc2ae6393f6542c66393f62407107d715432c66393f5f5230279432c66393f0279432c66393f5f450c0ac83b9607131d2303985641da714311b242e581c4c748c1c43987969c4b490932caa8224a21ed3aca0789f855cc727ee2855cc727eca858cc727ec4813c21a3887d0868e21f5c550cb198e4fd7d10f1251257157759433449466b8a12d49466b129d81221e20ee5887883b96be89f8969255dd6506b9075941ae968d36253b00c630a28da34c8788d9215043a43a595086b1ea089fafa9182b4335ad66c3344849290f6b40ec63b66b2a7621e21ea089f89fb5a1ae2b487afa10d63d4148c4949090f4eda7027827b42cd827aca09ea08061c8928cd12d21ec4835d2d21eb280795953b4942b51b50433
private lemma k4_6_72 : ClosedState 0 238 (0x90018020002400000000000000000000, 0x68065000100906420000000000000000) := k 7 13 0x14c2193f0671412864bd0b4b45041368591b4b525025a8590e244478e22cccd08dade08510d2f06b8869da2a007918c4328d2d15a87907084a4a2427a8928f504bcbd1e47482c89298e35c5f15eb785e18e35c434a44f42869e892ade1786b8868a80730731141390e23d3d2f41231a684895a4246c8720e9291542c89
private lemma k4_6_73 : ClosedState 0 238 (0x90018220000400000000000000000000, 0x68064000102104420000000000000000) := k 9 15 0x10d1c427c4797a3041731ea518e20871847d073028c979174954722c4c966042a1a3881b83323caf0458873d4c1454174a396319a0ba3d466a520594951503789110a2d87309286ba7a3c83c8ca048a7a9491516c09e428a64f89086124a0d76ac17492a7a949165e830815c9f4940c27a9ae0d715c4f87a9070af5540c62b9ae2d82b88f1940570924589f35c4f4751bd292cc8912501f5213d486a2a4a424646cf512d4343d49289d9230cc3d415c411e47d0a986647862c572240cd48d0d03503d4c448492a0e44848c9d93167c0b22f8570cc1cc651f421a1991e8583a88512d02925a37806d931e4328e207a86f0bad5ab610920e37820ea389232a7a44a525e926015c8491522d2519422c22d2343408a8daa990e0a390ea991613d4ec087485252628d90f3d44a421c8b859c454e717d2f54d0d26c26210e1234855527a8a8aaa1e7a84552f12d08aa5a8baa608735c9ea4612342496a96868e225a09697aa980d4bd030a8e96a424bc39d3d4940a8a6253d2146c17c73a1e7a9125d80ae3e8f2116073054cbb0f23690e2a63d8ca4d80978b6a9a5a2683c82d8a34b49e8ba4481857d03caba0870cea991b4b51704c52154d0709f146858b692d0590be19d5301f28d1505486d4b4093584d70ce3ca7a3ea4a334b1
private lemma k4_6_74 : ClosedState 0 238 (0x90098020000400000080000000000000, 0x68064200102104420000000000000000) := k 8 13 0x43d2d3d449408f10d4312514324ac996324d1b0485693d474a1ea3819a9092541d3d048d5b28e7a84f52d12d26c4ac759662b50d015a1c4919ea49ab612524d4746c2a291848d5b495092ec04488b104790c29d81762243f0c15752355448d37011623c572cc1f4a34ec554ab8ad83a8bb0a4194555c42ed5d33291858a3692828c27a389762f523435150208991b40b115aa192b4b4f504d9760e21b4ad15525659a1a25e0e612528cb104b45522cb34ed1513941d01
private lemma k4_6_75 : ClosedState 0 238 (0x90098020000400000000000000000000, 0x68064200102104420080000000000000) := k 9 19 0x4597a08b2f441cb351c07d41d4704c4594b4a381362ca5a24a24ae6a8e8d89ea0e7a8cd2c41234c4959ea07594b14d2d12286814cf51121c51b10d424bb05d8969628780824d8712ec59a1a8081047d02455d2cc045a9e4f5b32cc3ea7646cf512f03e96227a5ecb34ed011370979762f5234351508b03ac8b08b2f456a1a17a87a8e054a367a807d494668c20388660910cc2b84217493136a9a3643d4727a5887a8e90a90b29712929e9514b50d02f48915a2ca3615148c9689ea4a84976045a7a9080fd2f4b42ae1485987e9191b059a5e0e60892f62b9669d81b4b127a91825ab39752c51b494021c49a7a3897616653a4686a2a01cd2b43424d0f2ec0914ed1520e5883695a808ca03a99a5e854cbd1072cd4712d28e3340c221829aa612d3d55146c849620428a628c0794f52d1c4538b343424686a125d825a58a8604d8a628cbb12b2cd0d20e8089782ed550b34049baa610e23c2ecf50754341d45d822455054d551d45daba9289b85d8b308f1660082b574f56cd232368a8b61662b4122978244f5123434bd1828a84349e96613d03ea4a2468697a305151d461027a9d92f4544ad0d21245843843487a8e4289e8a39151e48b2f41ea8a98221a424ad29c15107351cf519a87815d8b097aaa4f53b16127207d5c490a76928316458854ed0145449419a4848b48d07015c1f53b45525424b104eca722c1014ac8d90e1674ec21a3ca565381e55326c7302c88a8764382dead94922ca708727a56a46084a464ac7b05f0f64881d43cab62129d92b22cb32ec47
private lemma k4_6_76 : ClosedState 0 238 (0x90018020000400000000000000000000, 0x680e4200102104420000000000000000) := k 9 19 0x7d12f50d0108b94646ca59ea33448c36451d033d42868099a5389d83884c55d1741011c44d946969ea13e04988528d2d212388a7434bb05552943410331d21022445a624ad212725d9ea0ee08b28c10d213d5152f425a38915091b16334a714b2ec029454a712d36411b53c9b926015c7d104a740d212967a80db24d29434e93040f428e9693545421403e2bac2081a42c383f126be84281f816c1f02d83ec38ae262afaba2e822c35db72ea2b84488557c0b392f22432b3aa886baaa16826260c8081b28c890f4126a89010236db83e2b95f61c7d4b4f52c419a1dc93146025ecba8696a022aa0e258479054a620e2909155f44d400fb0e2b95f1e41eaba2e800091e26c8b18ec384f17410ac38fa0ae147147124851b2c489a969ea155051b2ea1a5a454cd2c424c09189e13b24d370434ad21031a5a979b2126103126a880a5514545a5474b4b13d429694a1a60890800424c4dafe90813d554bcd920209310236809e8093e4280ea7a92b2c44052f22c4047a946968cd093434ad0454988f2126969ea0e924c2562b94686819314d172140b218cf521a4988b2b411c9b02624eca59ea454935fc892ec15b15752c91a1a4982143d4969263887a9125d820627291aaa50cf50910752a2a1923435152f46f
private lemma k4_6_77 : ClosedState 0 238 (0x94018020004000000000000000000000, 0x68064000100404400000000000000000) := k 9 16 0x21a10e1212644912108b10e24c1f5e4d916910e0a7a0e45c93484204a34a428e2f8245652b667854897a5a80848c56ca393227d213650f14704384d244cf04493e03fb2626c4fa8e36a5a8c8a383699e11212642a5a27213224c24c1f04389307d793641ac2eca30a912690a52918428a19162f44c412628c8509794654a5a4e5010588504150d70a503095af20eeada464c822e15ad211b4d4989621375fd2124c1265892127c4841ccb126cd904ed2124c45ca333c1822c8bd083045c3764c93022d7f56d23484358498cf28cbb43c6f01c4851524981266090e232949472ec0518da968519528790740412612627d47304b1061ca99825886086b08704392629cc1152ad97610a2a529087a5a808a210f20e8084397627e4b4b111c4a40a343d434048339c2424881b4242358c64883592660843ca720eb7860ab62f20da09948c95ade26eb2a420588ceb781123584f0d47f09a90a60835897a6a48a1e21e8682622c80f92d59c8746cd909085fd431995551909f1368d90d4b425a20646c591fc48c46d0321a429b2236236908819410e29c9229484390f14319c06746c8c8fe051a5650d0f23642a5a08746cd9404ab
private lemma k4_6_78 : ClosedState 0 238 (0x90018020404000000000000000000000, 0x6c064000100404400000000000000000) := k 8 15 0x10f25210b21e559820a18a1b0a42a5284819c3904358528c458ea224284194428c10550290f428c5089361cb6aca8c8d72c421a7394e008e589e2aa842aca9581952100ca1e96278aaa8c828d654350b155093246286b282ea3890aaa9494343c452445d89085664b115d04dc7111629c4521460aca8ca529688388390b1c4216558285070b14ad391071212528c9e24880e290a0e0aa0aa38a3225a42c04f155191c41423f88b1b454aca32824828ca12a415d4b5193c44ec4e52306ba4645d310508e72a50d5d41714b49fa32aa8ea9e890824d0b252918378690238832ec4492212927a5893e07f1942894e73828d2906d06d1fc094914f4ab039d3d2c423622e4253d2c42ed0b4b42ae48cbb2525482ec8584a17613d6cc254249128525
private lemma k4_6_79 : ClosedState 0 238 (0x90018060004000000000000000000000, 0x6c064000500404400000000000000000) := k 9 15 0x10a224868214634044a45552d09ba529a89680a63380fe2b8ca1f59352c91a528688d8651194b486a024989184a49312925a58a320fe24c4a49690a80946042d574b475a1a1328381fd2d0a5a5248d0d01a5293640d9112b38ee9582143fa5a8093e01986a21a2b93e51a1e03a90a1fc9309e8ea0931541124f89910c40c87b1aaaa164051920c0fe28c498e227a4341320874f4b11fd2b1f42524b50d11b13f4344b02453f43427695a429e81fc93087a1a0ce9e92227d5519412629d290948ce808aa810234a52b2a7e2528484852b10f11b11b1a54140440c11b21e488c14a5754654d165027cc1435290228631c409359c87205014b48512309110e2281229fa32484b103e93e0854649592210a073214870590288ce304450ed8761a92253803b4dc7d020b8a4283e8aa869269480ce87a6e09f214a7042a525e40a41b43d4244a53f25a869b29a9560264754b50d12d2328780ea96a1a4653d1190c8a3243d35096a329e96227a14626a9ca4646c5344b475064485122a1a6a13b4b5554644d49ea56019a7e4b48715625a4fc021902b395b43c0a2c5a6ea592324d0d4a4e7
private lemma k4_6_80 : ClosedState 0 238 (0x4090018020004000000000000000000000, 0x6c064040500404400000000000000000) := k 9 18 0x43af26c9190d92847380bb1d4811b41268593d48c22e10822e4bc7551c0c4b28654f4bb0a38ae0ce95a020ea032b2a161b61463a80ae5199e25e0ae519760ae1fd2920404584295a021468590e27c8509909580f8de1087d02cb2a22824c711329a8aa0aa90e24c8b07f2ec650870871260e66d9462ec20caf1d4d908512f1464089306b27ca92840e21942569b8da3f83f85199e0871fc519020b38fe948e242824ca192f24694843a1660956040a5e2e848c978ea518958a714326e48d2920214e25e48d2912f404710919465490a132194a3850d2f4046d39d2d021d5b2ec12224c871326c82f82864395b4d426a43a5208709c2bd6f27a9681ac9f1269b9b226e1460a34dd6925a9599e12d09352d172eca112f13713758c96a5605192f4a428d2b3654b013563c4f1644a463365232ac24694828629648d554dc83a524980754bd5b48cbb39d0908306a1dc06f3656926436448c4c9762782b6a49b2096aea80a862460ce116378a103786524c5590ab488c845c94926093424548ca115690245d46c8bb09490124c2a49f0d92656902a52923249afe1aa963586148504089f2156901aac61372047504f13714c248731361d613550c95a024a4710279021022b942428a19232a52d00de9a93724d4b14129695a1251815c6f042a526c81bd2904593208e1dd293655b0418ee041aaa52cd94dd2b36d0f03e9262041011b481048c6905958d292566c894a124282561e89590a21cd92441264bc6b08106d0966c90b21cc104088b28c7581263a8cf27a5d833a0242c6d12f09305190224c7510ab495230e06561d2d26e067214439566c8678919b22469a894a4a849420873520bc3894626259ca49761262ca809290a72024a48121448c13e9492b5a428c2052f4b4a90a71232ed0939d3f
private lemma k4_6_81 : ClosedState 0 238 (0x4000090018020004000000000000000000000, 0x406c064040500404400000000000000000) := k 9 15 0x6b03386b1b4890cf06b42d2101d50b28c2124890e24d2312d05892624420e46cc1212caa5221212d21243a16404a309da420a70ce90848a72a0853a5a13f2e28c895a129b99e0631b41f42246d1fc216909092453d2ac25227648c914e427ea982aa58a460ca9da520d26353d4240a718d2f0a30369463054325696a32041ace4a4bb012626c772452909306554d472c51b39c33c83851a820a324d2301261583789300d0721651824c8b129164872442ec1fd1b2160b22327581cc81116cc832042c67ab20b2a0b6a4047516218836c5704287f6044d0b12ec28eb69490db3020c80ea23b626643146412628cbb05d94658a2e18d2c51b1b42ec31a55c6b8ae19d0b23654a5a12b1fc2769e99e14613d6ad2b1634ed2904fc6d19733c5da7a12f1fc51a169689d824c40ab65d8518aaa8646d2939c2c454d0b02a8a902aa6a0aaaab8651a5291a1250824640a5e14d6ac4ac26eaa9392c4978ee1632ba9d86a53b55ca194d28d290154a12c45586353b153286958261221432443f9622562c4bb11c57a7a25e4ec5552b0b112928e2584384385592223a7a9f810224258a7650ca309d9629ea5a8c828d090a324c5544a5630afa529c93f2c42922a607f1cc474f4485472c4109332bc8fa53a56011c538069ea7291a0e0afa42a38a9824d5351cb101832ce2886f1dcb12452946cf1
private lemma k4_6_82 : ClosedState 0 238 (0x90018020004000000000000000000000, 0x400406c064040500404400000000000000000) := k 9 16 0x2869491720643c2166c8878ea10f2428590a98819e1096214128e6785ad6742d310a30de050d1b5c49cb32508e7139045942b89211940de39c49050850b1a678558a142c854c420632a7ab2885858a1e0e613e3f88b10b27a08b43c11509364788aa14342c2052322e3a85382844487ab28a1a1621640d472156b10b09e8d91c43eb2a0588fe22d9519443c859171d5390204cf43c090aca408892146ca16a6aaa1395541fd6f16533c054d6929250a8e33d6d46c91a6a9584d845a520fe32822822d65194810e71d4284858a7a7a1020cf43c6f0cc832102b494216273aca0a133c9e86b88b1422282919412628d430c1142b78284cf02da2291624ca11ce58a8e9a8da2421950f43124389f1c41fc8107326555022c22c9322442c5d8e22164caaa2a82869e9122c450c1062ba6e46d5d1b50aacc80c4a312f1714fd3d04195728c1021c4a30fe2485542c94aaa17612f5c43105187f0c460a16286155295d4753c42c6a1835835a6e2c6a1aca081946146b1a86ba82865388a13b2041d4931121289d86653b13cb1554156588525434a405762c959461464ed7f029dc328c87b2aaa88d9430a34ed6542c2d220d431ae2421424085085d902028946285872c4452bab2829c4501a0a110b14e408b1114ae9460508e72045888a5757f5554721519059c850a3087594a14ac04e5184bd4329e9a82c42865187f5d47504e4a3116a1873a5608ea4a6a368284731262620ab0f5431314ec959462566d82d2baa869790a08b36cd943c1166d85892f1bc0dc1fc1aca95940a615324d4f286b28ca1761162c4408e620c8528409f04eb3806a4989f59c67214ab46c2d2b884f52f2160a390b28d43142b28ea27651c51c524a350d3500c81b6519020720db6d4712c5690a3605430b128404311c25eb48721ce1884585588308c358e22ca1ce0d637ad240a86285750ae820450a7e43d750312c5434d48546501
private lemma k4_6_83 : ClosedState 0 238 (0x90018020400800000000000000000000, 0x68064000104404400000000000000000) := k 9 19 0xbb004a8e2d828eb48a316c0822d88a9ae908321071045f06505b05b0642f90e23c164389462b816d0327c2769b92324c0660b20c90e08189300d471210336253b022a9dae6198478934ddb709da5aaf8ae41cb112118e24224a63a7a13e3b9121313d442822442b422084988a8458891741522083724d890e9090a767aaba1260b222c44b8210b31c4648691607247ad223251a8e0b7b6a1f48513b2067a90d4c457022a308ae4582081c4b283e1d24346115c3047724c066306b48ae085162b48b68193e027c8b62c7d07a8c2448c68789187aa4225a2463d51530421e8c99a109018a324245b11919487012447104399160733041fc470ca478ea05f0e64783985f22c41c0c85f21c790879d20663882e8ca0259620e634a1e13b10f4ac731d48f0b108a8475547504352b1ccbb21c24a0c805d09c2ba760aea1a8e5445103aa862d94604b1dc9f2144ac19aaea460848e642a860398ea66854c530e64283983f8735546114420e425250459627a862c414547918904f53b2868c90751c1fc3f19489025a9d9d287896a1a12141c3350d2129484e49fa0e083aca4fa129e897923023a7648d2521a8a8fa1433a42c4f509191623c42a1a41c849527383d4c119a07f21c31c669263c82d818cc119c1642c63190327c7f10e0f21cc931f431c42c258988a26b89883385b35c9591e0b212d2128591535c87019c968828193e42848c3187313e3c83080fc611e47f0b124a30e4948aaba429125580931d43ea7a338359160ea3f80bf88aa38ba4e52d13d01f8e296aca039d294253d0639d21d2aa86b8e95d52d1d458c1ac4ac91a0e42d3910b04e43f42450c9fa329ea5a9282320c83312621ca311618b0ac7f4547928448c07159d3121204e4750c438a8a9ea560b20b23a848c28d2f45422a1c4794f4a10a19231c40ca859434b485464f1
private lemma k4_6_84 : ClosedState 0 238 (0x90018060410000000000000000000000, 0x68064000104c04400000000000000000) := k 6 10 0x1295547d4f402a8fa55a7a958a385a429060852a383288542d55024da134c244e7049b3a21460a521a685a8a09f1d40562e92221e21e518ab1c405d0dabf92627c891a28a824c674f519
private lemma k4_6_85 : ClosedState 0 238 (0x94018020410000000000000000000000, 0x68064040104c04400000000000000000) := k 8 13 0xa1a5e25e1265a52355412628c71112908498711529885a547049810e2b93e2458751d21007adb93e24c57455190b4a8e025848afac3a8e90827c498ae8a811e60a8e12f51c2f2b9aa29084789b8a1a4649897838a6e4f83b84ec770a362c2b2451507507a2a251d214c50f1bc0e23c84785fc8b10e91a2a2422368a93e02ec6b3053f051c8f116398918a68d890a1e13f2ea15a2a2528392212346c8795273840c24a420a28a92451b0838e290a522422465d5074f40fe24c71122027a46a182aa7a14327a3787162c2b454ab
private lemma k4_6_86 : ClosedState 0 238 (0x40090018020410000000000000000000000, 0x6c064040104c04400000000000000000) := k 8 17 0x48c9334c0ae3f9421a22240510b446c57077082d08fa08db6e2b9124f80f9460258414ec9f0246038da3e92273814c7d091224ab023aea0ba0322289b9611d45702a03e9a62ca3f92618739c0ed2322c594891b4a149412d246c192f5540b52515906b1742b62280ac6b1b52524408e4f8ea1ce0818ae4288b43c081ad22b90a3a8ca8484a3b8a09e8f24788701a8d734c3c90a08510e698eadb8ae2863693e0d08ae9d8236c986a61cd30c9b0e3c9260351b4ab1c407f116598191e40bb1cc3c92624a458da13d5a42a8ce8f2389420f208da8e05b50c8db6e2b93e116252929422acd104788b03d0ea4f8931e406a6b8a101a9ae285b71b424c0bb12c2f94224c790438020f24942b2458b22519
private lemma k4_6_87 : ClosedState 0 238 (0x90018020410000000000000000000000, 0x4006c064040104c04400000000000000000) := k 9 17 0x21606712236a3227278807d18471484484244b9a463c50b06b8d134d17232aa808f63d0b0911428ba724840a119c8b11e1424482d8ab245451141524789084222e4253901393e10927c7f1192124985491eea8909191b4ba80fe0fe108aa1231fc1fd2b232789420860d72a4d314244871514085b12509211e40fa4f88594278aaa3288c835c8c9a620e50813e2721890e2324794278a8a14208f42cf1122aa89c884a521428baea3a840ca49121091fca102960e955714850932163882161d4551e4a14c40da8b90303c5552841e455a628584c48954445c31285aaa10b22ec4a8a9ea5604f8ca42813e14aca04f89371485182c2860d3b296aab0e2d2145284450eab68c289daaa04fa86296a4b0a2c63329d851a96aa89e0f23056d4a427c15638b06087a86c1a8a05525e3c84f834c9f146c18a4b8a42aaa8583c8a282282907f554066aa8aa93e2a8f238a7a8c88d8428b327c464a3027a2093e8c81f565051413ae640c5707a428c10428e20428964f80486124c65112a38246498a32152943c6f03882789f2152927a5589e94274a5a09309f22521032966326498a34b406a328358f206f0f25d91204120e0f20d53d0328c2859ae3e80c28588ba7a3e846d291c1236858ee1092363f9664f88d80da1a84548416d45224272a3828a7a3e92204b1ac19c890890fa4f84248922ca908b8849074f4858fa519a60b220e4654707912b08775c774a42144ec1dd1907746cd308c9225993e212464a339c50c98861107212518122e086b89f1223e8c202ca4634c7d11e51a162c635c31dcb069849952908c7624b982ca3c91e244244891144249c86a9e9560e74f42728b909044a2e2a68da8e42d2d13d2ca0be08a195750931b539051a3246c276848a1a329e90b4b47928525
private lemma k4_6_88 : ClosedState 0 238 (0x90018020600000000000000000000000, 0x68064000114c04400000000000000000) := k 9 17 0x1b8de2441e434c34d3b1d68b8369ce21268404b1e43d4611bc2887a0f21a69081aa5a368464698f21441a8ea20869028e4fd0b12c2d9a6438059aaa2a8f51c44482391e3c87889d91b2cc6b052c058e223cd321c9115b0494931052d22a12b3041d2435a103c92634d4707942d2d085a1a8a8e20821734647907934c8f2149f0830739ea0b30f51916443c3c47a9154641850ad15434710830349061ac4108a91e0074790d23a85d15c831640aa3a90b01063aa3239d472529682982b885b1603c88a9dae65851945471214a30499473d41ea9882ba1a37827a928ca0da21e3c9ea698f10698214794346506909e0108824983491e3c81a9467a89892b0499ae04124cc748c10f4ac19c2f8ca459ce749060c290a988419654f448c1511e4e94844c51b22e7a874823c6734d2522422e48c8b1172360a58de8ba46418f11aca908c9460710ca1c81c5191d41e48951c0f28ca5204e46f4b52b0e92521470b52b42c01d22a8e2aa8f29686c4713c5192129e83a824d65051d69232748ea9681262e8ea09308caca3a8ba8066c4a7a388e95552d1e4550650ea54854895a8a48a1a2ea0baa727382d9a684823274a8e2a655c4245ccc719c74a7a9682590b0ea39c23674819d174f4083126e986685a5a368b191b0330e74248da8a21221235c1bd2b48c1e4d34e4910418a351c5c44ed0912b45d3d1392524f485a4628a424d32a52506b146146ce84b53b236a6897ac208348c10b62c2b46454c09f1d46b0ba9e8a31b44b44e49689603f08b0943a88e9e8b996728c978f29281889784212f0c47112f28e5349f8f205d12f154832450d454a1
private lemma k4_6_89 : ClosedState 0 238 (0x2090018020400000000000000000000000, 0x68064000314c04400000000000000000) := k 9 17 0x3c87f16c358ae07489e4181946d1223586b9123184f47f1a40d701ddc51846511e9190601e53d494650d724a449a63c493034a7a05d4f44b09103c80cc73594bfa7a1e2b398e438698f11070638ce1fc5512212204d4948a8da212448f20d305c638ba0838ce31d6327e35a7a1527492650843c8c816c510fa2a40f22b942c190614221e41a0609e10e388770aaa4a4347d09790e5088692269828e46c87091464869a61a61e4630a10e22d80348b21c52f1d22b90a28419a3f8fa418ea09691516d0304550346414310c4b11518d0f1e40f20f2668ae92d28642a3228e02d59c7743c8304bc7910eb995502c99a4f490a3210a989a644858d4728608205488602a9d93f4f47919a69813d1943c9301e489091285191e23593e10601aa2a0551c53d4644fd0d0d324692922034a7a4880662a92218e4fc9184e4394202148708ab38ce35c8f02c8d61194547110f1060d623c4187211e3183888f144850d701a8a617c8708723c7d06b0b38c641819ce9214a913f0351631ac0cc794f4749424984985086b2444f825a3c52b59c670698832444988d93e83848c13d1c45086a8c9220c64f98e3f88c92b0638b29526b88308304790e1a5451153d09f024d951849e90e41d2509ea328a9125582ba91841c5f0ee6992227c3a50f0f102d90e20c610871063481a51900866c52d464571a63c4711d24280aa2b9060621540c431c191e4871470791091548723ca102b906214a90d30e218e509223a81e24889331c67d070f102ca7e698ee3582c82c8c211555428e96a1a388184164791dc485071f462c1e21e45f21c839420fa284a91fca3
private lemma k4_6_90 : ClosedState 0 238 (0x40090018020400000000000000000000000, 0x2068064000314c04400000000000000000) := k 9 17 0xf23e810e2589ba7a7a820d631828c841a1a4880f57507a8d74ec35d031370f54ec8db2609c7d12f06b90d1c43e89e4293e0a60a386a9ba321640562980ee308a69284ed8b08f1069b9ea3e9461a61b320c29a460d628c0ceb280c8b311423c151e43ac918e724525091a5e0354bc9e89e89e92243d8b26e2388daca8c827a8c9371e4d72842460f501e9d8e62ae35c868e2286419562cc0e23c46f27c2863b89b84648698e164712ac5989f64c0438711ac6d2ac02a2c6a191b2ac8351404b1e40f8f120c0f524a9d91b34c7893e2460de21d9307f23cab0879ea434a31f42cc5343c8298e22a89e8252441ac518b285181ca2e0a8f22452505710e12251824637afe9ea3228e27a8c891a6e6b9420869195647908c8e21f4ab029a1a0ac93b2461a8e28c9464292601a67a90d19a278871fc24a9e9162ea3c49103ba5e0ee2c88c80d52f13c712149f00891616c1a814cb08e2020d712b2968c21a525061015aaa0a9ea3e85cc5305158313767c551dc4a41059916525a2464a44349da5a20b065651900e21ad7314c184774340f106b1e434b06bfa322c90a5187885646f6c4146ce8ba5841ac24c4e48f28c20d2f027c3b11e3f80ed9922e518f21ce12962c2b1451b49149425e48c210311c416c2cca31251fc7905f05309ba461db1648a1a1614f434c48a321430fd2535ca11d42323c80f20a834c5b14d1bc3506f1375fd3d464534f519d49411b34d2511b11b19cd7843cd30f2a19794641e4d76dc07f4647917b2de4b451c9e943276ae8bfa36698236236c388d89e8c8f210f50c46492a8e0da8d9a6db8ae1a60428da1e5430cd1668da3208b50c8d9ea22e03caba8ca866b9064f847821d432062caae92208524c1e4910429ae0861fc9f03d5711ae3592223db70f5010d432768c8f535dcd1b431c4288d87924424442926419560f24bc1a622c790b2a9a48a3225e25e1b43f88b1e448c21d652452528489
private lemma k4_6_91 : ClosedState 0 238 (0x90018020400000000000000000000000, 0x42068064000314c04400000000000000000) := k 9 17 0x1fc42846c1c5213d492922042554428418d35142061dcb29433a415c208a299a1e5194b40b434841d212323f848435aca3c88c9091d53d01bc71484f5073a129293e1ea424838424d724a6990f0484849ae11720e9ea8e6983e9ce43c8b03093d1bc40c49481a7a25848c6b18cab0850ca4b48f2a41220d320e35a129e81d2554651e52d2841a6232668f21a613c0785709a1d48b0218f23041a630802e3285910c7920c08312ce91193349291208784b3a52d1c4850788f20f2699221d610d594e91e23e83d44d0aa09a0f521c3c8aa358484f51c41cc3f84886a03e1fc398be3047d0638f21ea4891220e09298e8d93758c21ab192219a1374b4e921a8790a5583581a90d1c409c9ea4343d16407a2ac351ac3d4868e24883c47905f04b0d4ab1f4a303a81063344b1d442a1a3284b4d71234948912320e43427291906236434d33d4a903f83f9563c47d08305f2ac912cc3a48c883848a8a0a945c35d092323a88488c8fe3ac654f42cc54887a128681fcb32120871551d5390838eaa29222a52528493
private lemma k4_6_92 : ClosedState 0 238 (0x90018061000000000000000000000000, 0x68064000504404400000000000000000) := k 7 13 0x4549929c2829192d0934a40ca48a2a55824cab16669813e24c7909f2aca703f83892655824ce71565392222a01d90e22c9f057a2a478ea0ba1b49104383b90a4f89491e07f27c27c2469491e42843d2928e48a8a0a723c4381fc9f1d448a2a32823d0f010ec38f253833926a390b1c4b103595629c1ac5381d42e96207f134ab15e8a82ac6b42c59265190428912ac232434790ab0a393e22c854a4a7029cab51429d0d42ce9
private lemma k4_6_93 : ClosedState 0 238 (0x90018060001000000000000000000000, 0x68064001504404400000000000000000) := k 7 12 0x9087d0b28fa95829c12629cc71663a807a6ca6a2a89a01d52d24cc715632a1a0f2156859d228a25a1d40ca498a309314641a8a6381d4810a2a5214522445a5a58821a3a902599a6043411e27d2d21a30885a7ab38ce0ce1fc3d84889320c60c8f514652ad01
private lemma k4_6_94 : ClosedState 0 238 (0x90018060010000000000000000000000, 0x68064001505404400000000000000000) := k 9 15 0x4fa526886d91b2469a81ad5509134c26448ce7085a4248cab1f53d046c91a0e43ce7041c85aaa2a93500d47d0991553528a68956958aa89580f2c19295553b155032ad20931e455aaa27a86858c383c8e72da0ba2144c8eaaaa8e0214651ac38956236242aa9a60652440ca48889174069b32188613444490a948242aa8b334c21e0cac18328ba9d92b39d475142142c81bc9905189339c574555691e4710c716943c9f9a2a3a6a1121e417d0b55543c1c4670a313b2461cce704485728c5c4b4932698448f23a80ea9192f5541e43a842126126968e2328518aa9590a38ea43d2d12d0bd852276a3aaace8f211e06f0e69d923554e708907526419c9334c5d12119d50c6d4541d404c3a84fc914a4978ca0022b4a2a40c753449902b9460518322ea30aaa7380da498a751c671c53d4641d49c91b01e43aaaa97a320ce0948ca4989146c4a443d390931c408a8c90a5581c5392321461751dc5992206a21e3590a13f214894a4d351427c498714850715d48aa321262ea06b5cc0254324c15c24c7728d0f1bc27e4ec7711921e2b82b8d090a0771d53927c22c9334c19411e31c651c4256328fa0a331c5d49f214ab4b44a438842c8c9394a44e4464a311924d2d34c1551950b12f454ab4f501
private lemma k4_6_95 : ClosedState 0 238 (0x90018060000000000000000000000000, 0x68064001515404400000000000000000) := k 9 17 0x23287826818c3689a1231391fd0715405358d184594647490a8582689792334427c21a4f8f20831fc1c4931540fe2c89f1b51945418e2a84193711503c88510d2b29c4d364ab05545907b1d41640924487b1d50b4640751ac53a323c83595657824c4ca1e1231ac4784503d10f1192028a86a0c2228e21352020d68ca2a2c8364a704047f14e8ca8a0818fe8c84a4a71b29a86a10109903e2863387958c8da320352650d4544d048d3d29c06a4c9014547d074a4212924230890a7aa6843d294341840de858a74a443c8ca021035f4404271190fa1084f84f86228a7a1265d4232baa7e86aaa06b57c0933a4958420b57d06b5040fe4384b10b0c729c6c8420de27c2d0748c2408ce094a023588f34c0d629c2109314ebf81d21082d5f422a7a18a8a27207111c87a5e0026a683a3586a0355d4471630db2ea338c28c848c9783a13f14327e9192f5d435435151942ea0d629c594a446c43c0cab2a36948252bab6a028a52ba8ca8ca02252069194195414041340631946b06b42c0ce0c94e94811e8da524ad014654504a50119c4ac42d194fd0d11906b29c6ca6a4295611924c0ba8ea4f88a9268c8f224609348c0d5411340f2538ca558d32cc91
private lemma k4_6_96 : ClosedState 0 238 (0x90018020000000000400000000000000, 0x68064040504404400000000000000000) := k 8 15 0x97a2a21e20cbb045a5e08dad225e46c5b454792ccd105985d9a6176879a2488126869ce34c09a148a30e919409b1b4e70ec246246b4a5a2464b50f14706d52d1b06f45c99087a761d28d93e5d84c51b0a314e06a28c9f12d0b6a36276968da49a1e6384344089934caf2a42a41ac4f85d02652f454e702e97669aba04123c43c454e729c5781e4a716640829c57a5e4c85d9529698222a4c426e9a9190991223659d17433a42810439916164991360a91dc264cf1340d65187a13e146c38fa96845498b3a054803c54b3a13ed88ae429120ae9462e8b29685a40a315c8b13e448262ceaba11e26c2d164116264cf1352d4647904bd2324a8a84ecaf85189914757db908cabe9aaba2e89587492f50c18331627a864ad0128e1435c426d512528d80d69d92b2140b361c6151c09e42a528c862ca785185c4b49322b83360c08215c5d64462d674ec8da2a968aa81236cc615c4a8a7641d3d39cb1
private lemma k4_6_97 : ClosedState 0 238 (0x90018020000000004000000000000000, 0x68064040504404400400000000000000) := k 9 14 0x69833c6b26449922053a5a408539325481ac8391b4040f23f88688d9234e436c3ca2a489a25584a48a95608927c1369683790114e4fa1e059ca34b41222246b0fe8d907404ab2a4c70159260f212b43ce933c26418c6795622a7394e091454b3152608919510aa897b3a6ca620ae0d448a6a1512aa16a4212b46c918a88d94c42564c55118751d2122abe89796902b90a0b260aa21ad4ec98a0213e24609309ebf92f6dc5705d08f15d5f132c3a5a1522a226ece8a94c419962555454262daa4211b5746c851d1b2469a8a89474848aafa27625e58c81aa2286808818a30608f21fc518b208f4c495952126224c761d2d1bc28e9a883854d0721ea3a424542428d8aa92545480aba12f13e8a84ad0f40421ea3887a02c3880aa696824690a0e9e9ce03d04440da111512911b5448ab761234d48abaabe88aa7a26a2429888189793b454808cf5744bc4550119e08098e27c404a92147487a169454714b424683848a2a4053d61c1fcd12acb1
private lemma k4_6_98 : ClosedState 0 238 (0x90018020000000000000000000000000, 0x68064040504404404400000000000000) := k 9 15 0x26a0f43054123222a15e4c8538af304224544c492103a1350f0c38d143c6f04484122c3b84c9a2739622e845483a8246434c06b0de559b24c84a41a8d31ce8d88d88d8ab11b2ed910c71769aa1e54814e97a2a176455193044d0990a715e608baa682ece708c97669816f2644fa561329197612f2a26c95629663a1e0ab1a24c82bd2f3051543423c1e49b11514719e24c91a1e25643c8a9ce5383f881835a1e679560ab1e4af03189306312621ec689a3420268729890d24d512ec0ce87aa8b2a09f1910f595105290ab09a98e2eca306395634d1b404a90891460b79773129889a13157445467ab21ae17551224388ae1311349913b0aeb325a501057503126c3a8e09e94a321262aa07161d472522684991209f1c419eae8452240ae0d64cb8a0ca8aea88cf5f423c45134116498a31750f1bc12c4ec40494b122b81c4575f410410f5f49314e2645709f1c44d0208518ae3b85d9162e8538112a3a3246ce914f18e3587a73880880867b8611821d5f24611b0a928c6b14e9a831c4b10e224450f42b2404678961ec11b12c3dab248d7d0b4ab2c52d
private lemma k4_6_99 : ClosedState 0 238 (0x90018500040000000000000000000000, 0x68064020100000000000000000000000) := k 7 13 0x2361068c9360fe22a4e88d01e95520c3e9425981363fa76214bb08a9032cc4d85e97627817a3a9662ec8580b75c54d2828a90b4642ed2b04dada808102aaa7240426ab6823649c9d5349aad28c842d394955905da561235a5190083594c689ab4a32a687584e9552ed3552c7908794e01850f29cbd4ac14e5e8a592614331c539368588b89385393610626d43464504455194942ec2ed0f22e959d6020ccf4652b40c87
private lemma k4_6_100 : ClosedState 0 238 (0x90018140040000000000000000000000, 0x68064420100000000000000000000000) := k 8 13 0x24e85842d07236a8841c95a1646d290428418b31a42cc9121649808694ac621608d40d294fc4a52729d19074a6625612329d074a414d4aca7046c7511a3089103497a08510c1064295e8184ad3f15e9d94e2c5294640af34c8500e4b345c878698cea768da7222e46c1dc8b91b1454102c8a718e11e244589a642a3280a8a0e62ac41c7703c9564781569191941c8794e01dc47a7e46d29464934d41e42f49307d12f55463413b5a5235559d1740fa59869a6e02120c26e418d205d20c7901e4830ee3e8352440849524c19c1550ce148ba09368c651e40d21092a53a9a23215e0795051b2cc2722547709d8f620c4ec8f24c23c9b95e69853829d3b1dc2e610d3323605d4ed1924ceb40515
private lemma k4_6_101 : ClosedState 0 238 (0x40090018100040000000000000000000000, 0x68064460100000000000000000000000) := k 9 17 0x87843d0313f42d2924e09fa6e1d6939355349504f04f5a4aa8ae853aaa1695549ab3a2e88d90b08304f8ab2cc4dae20bd64d472745d8a75340ea57853a9a2f4854bc50c0d21fc851f44d48184895e2e84a8538f219d59c5902442124c67a860350910842ca249024981c8fe3e82cc4d92217324c8317402554724d43136418771b54d1473120f21640935a4831741f4215356d36c24c368aa9292f428e948979235545d2c424e5344cc49c8334cdb095049c8334cdb05059d1752f274678b1006a55a5e2c50312f34c25e4185388193b4a493ace05b27c4a4979062664bc9b50cdb4dc26e27420ca74bc544b153c2464bda712325ece826d3709b4cc0ce53a5ea6817c37b122464bca50999b62522acb15f40fe9985989b4bd4d1f40fe978b12f5553d4126a18eb093a828589b841891464a082cacc81843c88ec4a325044d02bc6708d90b6648324c3f97a13929a418da4a8858a3826d5d1741a6418122b89d65997a3a88589196626ca7053c4f8ce5389b2ed2f04704993ea18699412323c84654325412612621d551e414440a5215e8c821c4a84988751caa9062ed4d1740ea126534594dc0ee0824e45b45920c930eaa18da6d82ec8c8f2136136478ea27610b24c5591e1265397a0bb034ca551c5dada4d8da58a4a22e2726749d050d3514349ceb21c34c5745d22e1613ac5da6a1369285d80f25d8461a6a983e8124d84d8eec183d84dca19d62ec8f14eb396203ace72cd5b286025c7d2cc4d9d62ed6d4bd01
private lemma k4_6_102 : ClosedState 0 238 (0x4000090018100040000000000000000000000, 0x40068064460100000000000000000000000) := k 9 14 0x15b26c2761dc931892824680cf2ec8d5549aada8c86da0e1532b21769884c4bd11aaf91934c0f233c80ae60f233c94a76a0851cb139d1b0bb28212a2b239c2ca48a82202a1b5a5682c4d32f5270a7101101664b8a8634c17a69a360a12f42ac2ac469a64aa0e9986057102023c94e20d551a6a79270a394336c758a18d31b648d3f46450c1b63c8b15cc2cc26ab99262865ea320a3936589ce48d1b029d3f36d0757450c4ec8d0ba8a209b564871b65686bc29d5b4ec2dead8b19535dd43256aa85394348c6989d88084da761435745d17a504d3085a869189484fc9d94726cb139d1b04ec8d15a8084ac8db0e948cf45c08592634d7525412a11e469560932f4d32c426e538aa94133c0ea5686d4a424d0b36d074e44ac4ec57d812b2ad90112b13b2465d83b9a608d29cdb4fc06d8e91d56d1295346d0db10e469d61756340b2057a8e7385b4314646d26c19e4691e5884a5192826d814a2c493176b689488c9762c4bd3a51b0b111b02acb146cd3166b382c49c91b51c12e36a526da0e25640434c5d90e1012526984ac9b2ecb145d45
private lemma k4_6_103 : ClosedState 0 238 (0x90018100040000000000000000000000, 0x4040068064460100000000000000000000000) := k 9 16 0x5744ad0f22e1332540c27493a12641d4d026655a564bd0f22e1761622ed4546d511330bb0bb5648ba3620e10613624e53ab653d0f282ce8042878c2c6846c97a1e45c22e99a0e5e88da9aba84bd0f0ad9760e920d3346c83aba9882624eab61d21b64cc2550149d07008c871d226650cab0cf40d2b1031a697829c9997691a1e20e5a456443c73aea0be20d5d27411ea792b2ec156254791432b6b481af2eeb695d564791592ea4aa1e15951404123c795b54b4051b4e4126aa82ad39059b5a63436d4d49d0700c2be85da461367393a748699b62be17d50d4b1ceba82756912b39c4e458a46b6834c935351b0bb0bb2c411b24cb3050c9340d753a5174a44a42ac59a6605699e4989f09304e95e959232ac19e6d96609d404d349c1ce4a4589260b1176bf85449d97633cb30cf50d3109d13924c2744ec2523e9ce9c84a95a558b99b625219e6d966838a284e95e15ea58b482ac39274e74ad1b09d1230979372bc4990612b4a430936a584045d029ccf3ac6d95a049ab6568284ad5b44a54d5a433c604af15b1a648d575741d6c689d5153f129017d6951c94a761260b35bccf5cd1b46429e4dd2919e28a4a4246539375444644648dae667a622664649389388c93b14e33c770672ba429d62ed0105d8db0ab13673a725152b43d35
private lemma k4_6_104 : ClosedState 0 238 (0x4001090018100000000000000000000000000, 0x68064020140000000000000000000000) := k 8 13 0xfe2bc2889d87f15e55812e2aca72f4025c9113d14cbd454792cceb0bb08d96e4a836d1503684926c839622dca50a3a2a1665d90b08f1ae12e83abe08a956a189e82849f45494a769b97a69851ca509ca6e49d150285152f40b32f4752c53b05e962a189789e81d4b34545cc1fd3727e5397a31ceb026cad28e5891546ce7015aabaaa948d597114a555150286ad95d16c4a5450d755cbd14a0da56b0606b8bb584aea2a0b153ca1a1697813569421d4556cbb56523
private lemma k4_6_105 : ClosedState 0 238 (0x4000090018100000000000000000000000000, 0x1068064020140000000000000000000000) := k 9 20 0x588b729413329d0d22e10710751c9496269853824d23234699765e811a5089546c8b9ea22e1562cd2b0bb34c21a5088c9072ac232224bd17669a7e12a14a4050d4cc19e4aa364882ac5d4a104b15e1a62362ac59a66838af8a1a46859172c434c2ed174f4bd0a122e42cd50a50ab0d72ec63a461766985d8a50bb1232ccad0919765ea2e0ad25474a3610e255072453914d00bb2457104987ab0a7a508b11d43ac21cab11b07f34c4d96e05d1b6868868a0a7a2820fe22d2f13c2acdb1540a14f45d244b3077014c6b9a6b69421422e96252846485027c7734c5d80d34cd715541253904ba72465bd01769d97d05571033a32ae845a722e8698bb21412e29d7113901d8b21455d584751e46241c43ca720f20d328a42afab88c20232388a134c5d92625cd71b4b115503a8eb54c938f21b421405d8ce44b4aa695d0af3ae0851226b42154d704610739664dd53554073a9ab08f21551e44888e50ae2312574aaa321061c43ac774a52f01b4a11636e40911e4156257d2ea0b202f81f0545906abe819d232442b6918238fe0d70c982a2e87524cb7a66093b924482c97f284eb1e57107910b2446c4a14641426b82ba269662ba9b875875afe1a68b94217626655c750da588f2b0a7a5e825c75a6e13d48c286418919ae6989b2dc18448c30812e1fc6535c4dada3696214e0f214e9192605c4b0a669ea4646cab0190b89614cc03b35c371fc790d7021a669c8c26989e9230af091aee53ae20f2b09d65e92a03ad71244a100b68ea2985d3ac919662dca10b72447902cc5b8f2508919223584880533ac998f25990b2840599125089e52a5e0eb2848735515
private lemma k4_6_106 : ClosedState 0 238 (0x94018100400000000000000000000000, 0x4000068064020140000000000000000000000) := k 9 17 0x2ad0f048c9396541c81a664982ca50a1e5d8b69170d316208ba964bc6b081956588e215146c2cd073a545041cbe9d23c845c4ad0f5f5510bb06110f246329d2a2a6203688d51499a7a2da9485583a5431454ad290b3123514baa668d820c10e958154369421aece94920c12b68c4329cab4cc23c12717c8311a3c84ac938f2439768780ab12d3346c0b35153348d074e41943a4610939171e53d26204ac9385da7e9ead235810f20d232ec599d205d8e214569125454349d1270558d624e45c794f42963589d04cc9fab635976a289e848c46c8394b05d3327414b1e50f2ed39045d0311b22ea592f1ac23487035a3641d3900f55b10e35835a3645d514a491009113c29c8b6ac22d874f435cb148c0d74f427a53a9e91812e9d92611e29cab4dd03057849c934f44f497a864189c89da7a2729185589f15122427c754bc25e43a526b88d96709ca469e88723cd314f27a27215358c0ea2a8912842c29c8f29e825cd72c5230aaab608b0890ec2fab607f1f4834f4d32cc4f44a4aa82f8a70510f20ba508911124184e88934c5849c9569ea461552c50f2ed15
private lemma k4_6_107 : ClosedState 0 238 (0x40090018100400000000000000000000000, 0x400006c064020140000000000000000000000) := k 9 15 0xb10b3094962698760499a65885981a9831234f4979a6ad8b612f34c554c0825497585232ac0323889bace10f1c4cd13710e04996634d271034dccd069a162165d841a3697a9a14729a5154305c55b2ccbb0418539562ed0b0833221fcd34bc35c11e63d7f25ea79430910bfa9e50d9d1c40f2b49aa918126bf837a9a819234dd3d02ec8f21453c0558b647ab638937049ad20c461433a4286d5a471059ad22eace0415a5912c412210a24450ad25e54d10b5752f00aafa5140d40de488591f44ea9a66a5228a2c4244cd008529c8322c5da162d269a5e02c4d75fc1e45088529d9d48d554644a43ac8586a829c711ac27413a48ad23ac5d06b053c6b6747114f2a66aafe07d1d63cac250d2317100bad20d720d795fc1e5611690106b9ac23c9660891e40ba41ae66b9a6998106578a73ac166036b58b4919535730eb55c794dd3d09d1a61a63ad3d2a22864fd29020c4f96669a6609eb3a388554835852302d9a614e2aceb4dccd0538a11610832c2558539769e95548c27c5d82cd530b709d5ad4320c04f8a556d73302999ae69822d3d09f15e1771c4ab1768c84cd3d34d0b4bd0d
private lemma k4_6_108 : ClosedState 0 238 (0x90018100400000000000000000000000, 0x404006c064020140000000000000000000000) := k 9 17 0x23420c9f14e85815694a16425650839194a48490a10b2aa9c90925421e1561ad274b341c74a6621e14e7593929a1232ac2c4449a6838368b286751b21ebe8ca20643d553a529103049d691c4b104992210a2c8b14a5195140bb4ac4ac914e410608d424272ada1e9584e84ea8e8c97627299a8a0bb4654d354010e23c8d1065d8eb48d2b09b96674a722aa06b57c9d0a893a91a621394dc3a43a40861ac9d14e95a7209592f22e9c93a98a468187489180bb57cab35c53a569c84aca1095a723ca628584892f0a2b1e12ab592f2ac48cd321600c483045cb34a498a8e2762623588b35d452740b314e38ad64dc55529335030166a1937274589a609d9664e97693a32127094a9655a5684a7a01a8d60ab2ec2ad0b1e53d00f54b1ad29042a4e1651d2234650b48ca2cae696d18448a524f49893a0d614e758234a713e5d8758938eb0106b48c2438919d2ad848c61544bb0a11271a648c6b0a114d28e958b8a467492f4cc096052464310aa35812b5a4752848c9d20698e2b48929e93a14b1ac156a5824a7a4e848d1902ccd315699895a7e3584f2ec9151422c34c748a8891ac2aa9751d40418e2b48525281f4448615942fe99aaa0328554152158918434ad20a513a14b1a0ea0690b23290a245754a42fe919170194710b252820ceb224a709b92b4cc2cc0eb20c558e2053594511229981d4294f5692754509110a1565553f21e8c99a13a2563a89e824c5da96698b2a5629691a5214e0ab4ac21ca8a465da8a0d34a54d4250d
private lemma k4_6_109 : ClosedState 0 238 (0x90018140010000000000000000000000, 0x4000068064020540000000000000000000000) := k 8 13 0x8ba6e0ee87843cdb057a6e43d330890d34dd175541dc4288791b4e40b63a85cc7712f25c55a6e43d15514027d6b2cc7734c06da5e45c971a69ba2a42d3d10f27e0eb1a6428ad4a415f3ac69a4e10a9b86d88f166a3859809760ceb1b65390a94a8a0ba33a0598ea53a5e0ea94aaa01b4155a4995149aa2a10334c454a29b61ce36c0c448d4f26e558af23c40409f27449c795d43515a59819c268ad11405a034308e22647529d3d4642ac7384e81fd1921e5388185788a5588c88da7273a8a04715e55843c6b14e0d6266879192ace74d52b05553323649cd324615e23673a721292468d880a4e8c84f82668d9ce5583b9a612e34cb34d507
private lemma k4_6_110 : ClosedState 0 238 (0x90018148000000000000000000000000, 0x4000068064020550000000000000000000000) := k 7 11 0x7d0468ca13d22a8c90d2740da3ac914048390613b02453b1a449a465588590d13b15b2769389da6a8c855886a9e919d602ac91085235294650329c2028d90d010649881244469d20468b694a0e91820c9308da0605d4540268a8ca4992210646a3259855824cab2440932068c85149348c912ccb7
private lemma k4_6_111 : ClosedState 0 238 (0x90018140000000000000000000000000, 0x4000068064028550000000000000000000000) := k 9 16 0x11910742c5381d4a724c24e46cab21622a03b9b68a917405370a282ad454650141c0f24988729c9508315712b4a4808748d3156418774dc22a6d94e08b156aaa0e5282484a81b822855124832ac6d809f55d0d34c21248cab2064186986d89247a6e0f61e40815144514a4189a92a28e2b24188c88512908746545404d341c10e4194e4e803f24c971d427c4082eb1a1688c85594e21a2368c9269a81349f02693e29c1945b0651a53b2062c820c4493e106115404052b4a1a6990222e0eb2464b8ab4341228a88a88a91b58ceb2468c84b80d43c8611bd15404930419014548b88a826810680852b49020754049f34c10625ceb0698c211e3c93e8c8ee083464244539562050327411712e80822e8088194e0a64f83c88c83e49aaa3aa7a10327429c25c4e8ee8084f429c9d14103111b256cea32808e22769c8ea20e20e9480d529464655148d13d09315e4181222d94e24c24c81a6e1060ca48a8255822a4489d434d3294b30698b343429d2b202041a52454a707f14324c40c40c9589a194a72ac03294e2952320c40c4d4932ac4b96610f1268683b8b3404d3244116538af0578614ac40ca19260348ce388818f222ca72ac14320d0134c9504982c81fc910f22689529cab1a64c96e0ab4ac4cd2322e10143c10613749cdb24cab055a66424b32169483ad5546440c36d270551032944aa4624621a464eb1b64b85289491940c3495609493746484a0614e40c24653a32759ce9e80fa8c9094a4b2893855a36093922baa324a86d82dd1920c1554a5191d67390aa6886836d0d2329487580e720c55ad29393f4348485581263e95610224cb31442ac914a4156869074cc9d04b8d207158c1fc488d295823273a1a43ceb11936ca74d4ad
private lemma k4_6_112 : ClosedState 0 238 (0x90018500000000000000000000000000, 0x4000068064060540000000000000000000000) := k 8 13 0x5085d08785d2350b08a8434989d640d4128404d92b25545275192bc1194544ac3b99e8196e06b29c56827a2e94e03dafa9888ba564e84c49d2642729590d2b4830d704d52b2756504392211b56446c1bc63a96358262a884796d4e52b21c9d3d44bc11b2967a93a3ca768784ac31aa58af1ac9d0790de12f20c35c7927515464bb02a2839092329a8f527410d504a10bb0155414351548c28406b2044ca9a29aa093a8ca5e22e1012323c84e431020c9ba6648d0d0eb2468c8f25085094a8a831c6f01bd234e480a2e123266404d74542ec9183aa6209393e0754bc9bac67590316348d154649d4f4b3
private lemma k4_6_113 : ClosedState 0 238 (0x40090018100000004000000000000000000, 0x4000068064460540000000000000000000000) := k 7 11 0x404eb4dc54427d3d05f49e9a613d34cab4dcd701432729aaea2893a4f5010a297104293ec48c28c96209ea2e4cd0315612f22e81846d4d50c46c55a9e0d1a4645d0312734d3d3d426e818419a626d1909b05b10635cd3404b7
private lemma k4_6_114 : ClosedState 0 238 (0x40090018100000400000000000000000000, 0x4000068064460540004000000000000000000) := k 7 13 0x3f90303f9a610a4da5e2060772243fa5e27869848d031a67a90121c13a738d30831233d4275010f4508274489ea0248de918309a686875a029782a88087a2840910ae91834d5b4cd0d048ab61f4f50759ce80a5e2784884ea8209d3d4d336cb3097897929505032361424bc1669789e10b1365590e86823802243d4f45d2cce73ac8da0263825c9308193b1fc24c9d17d214d30508fe5980bea8929274429ea04f4db4dc970979273ace7404b1
private lemma k4_6_115 : ClosedState 0 238 (0x40090018100000040000000000000000000, 0x4000068064460540404000000000000000000) := k 9 16 0x21a75a6e09b0d75042b60b57f0d74e52324e9e8498ab0d711e11eb4849d692f224e49ae669813629d5b29e428f543c29c5fc29d2f4f52343413335cd30a790a87a0209d93f4d493a7a04090a6b834c8126d2f464bb1270bb16926eeaa6a45c24c4c92e10d1c44c84040be1ab5a4c9890b45d40e8eaae81bc7aaf20e7202464712723a89992305f0e74647a85a06f57c452ac0544047901246f49c9aa324c873839c713ac5d93e3583b88c93510c0aa248de051c354647907120c1ae465350eb1bca124c678ba14d0a2906168451ac0dec98f209b0a45351914221a037ad29494d464508d62ea1eaa883ad191a6a6880a723c9020d61e42828c8868f516906b515cf06b0f2d1892378244869012bd3526415e3d4790d64fa5e0931564b8d3077026449a6a08699a6e4b8ab40413e20c4cd0134cf536cb301bc9319e598bb04cc9aa8239cab0eb07a9ce998ab24c6b07a9012ac5d8464b31761361ea9981a808465535790f5514ab13e358598a704d43ad4d4647a9662ec811752f06b90628612c1d6a190610642c919ae5590e63860450c18812c7127c9310a6983d84f5172664da06091a7e499561891744ec4f5031d60b851d69007a188515a40c55d17442a5215735ca3a7a10aa28be07a1b15f4b6ad20c286a191674b68ea0f569003d054055a4b2afa30a520a3929675690610c2afa5b56960d4503cb2229e2cc918ea1696c4ce82a9e8e28c856d691ce166a7853d45073ad29e8e20af1568184b9b69b9ea08d91e3286d1372321ea675691c406aae90a0772e649c4cce726e3c85c4794642cc27645cd34cc2cc8ca5e0d3174054c48e29bad29e81175a4ba8be88bad2dca7a675330bb4bc26cb4a369c827ceb14f26ec084cd7d4e535404b1
private lemma k4_6_116 : ClosedState 0 238 (0x40090018100000000000000000000000000, 0x4000068064460540444000000000000000000) := k 7 14 0x1235545ba82244588ba0328872dc5d93202e96e97942a682eca14341b65d89784e45d5540ba18d04ab1822c8312eb4a7a91854c5b14127a2e9a63c96605794e2cc9721e488264b303c8912cc4cc919760171e4a74f4439420f21c44f45d2c47501bc790498f24b89192225253448c69a7a5096600b8aa10e4294204ca5e2e9225b8156949515f431d3d2c47d
private lemma k4_6_117 : ClosedState 0 238 (0x94018100000000000000000000000000, 0x4040068064460540000000000000000000000) := k 9 19 0x6d1d420646cb307514b0ea8d9764c8950cf0358e943c9197621a5788382d25d8ea868434bb234a11622548511727a11b2142ec5991a9485989e9792825d82d25055b13321ebf9572ec638ea05fc755a4b89762dc8543441c16624655cbb1d50d4d41768d81f45d43c22ea093d4040b324c5da3645d291330698ab23413629d0f1d4bb087a565b8c7435510b306996631c91a0e08d2ec16e69a028d83e8c717687a724885d49e88ba520ba9a9620949352ad1b31c20c868869a609aab29588093145c8da1e5d826a8d82be6da4e869a639cb3093a1a45c26a4c52b2461560875fcb5a1e4fc04ca824c47543c99a4614e93a1a0ab4a426d3546c20c1068693143c43c508d68b97605588b9769182ad1b39d2905592346c0e2284bb17d26d0f4d411b24687afa285312c44342c450a2e33a24634d0d0831428ba4e04ace94a52340c4c426a6d9a68d9660a5a524d4ab045d0f4cc8d9760a74c5030a11ce5998ea2815f28e9e834db94c50d20e93810735d332cc27a869769189990703d087a662665d8f298a36ae824e8382d248d331450f214336d69404d346cb30027ab64da1e9985b54b4051b14e2ccc70939a62ac11a4cc20c8715906216d5647929d2b05b52b292ada4608729d2743cbb4e49d
private lemma k4_6_118 : ClosedState 0 238 (0x90018100000000000000000000000000, 0x404006c064460540000000000000000000000) := k 9 17 0x3ac10b554912ac126488428b9a1250976155084aaaa8805c63a4e4cd45244b304ac69922558558a731c09e448a71290ca1a62ad3306d89320299a8a424912cca50eb13306ba664a4930a73ac859560eb0b9ad22991728422e28a509d610655a6e28a8c95e22e1b613d3ace70db2a669894a46051c5f1ac3ac919d236d3d0958d31ad0119ea2834ca286d8d35d47508d2955d49c34c9184a4ab0e948c9309192e34caf04b9060a4a088b9261233a4a15142942ad27246aea662468496609391e26cd31561171240cf20c53aca878aba4642826cd31565786b833c8311934d65049c3f20c22e4d88f21c6d92606b25eb481021f9d68c8d31270d65595e12b0844ac0688a06d0ea0564111d5692044508115417c653a4007a3aad200902358879b642942a2820c26cd31d449c8c92324c24e8c849d6543c4cc3ad8548c855742a215e4bca8a6a4a52304a45157f5948543d092ec9d0bb02ca41a4e59843c832ec7501565d93d25250a5625e4a523424ad
private lemma k4_6_119 : ClosedState 0 238 (0x90018808020000000000000000000000, 0x68064120100000000000000000000000) := k 8 13 0x3d5150a121a484ab05289709d664f50182b58d64680fca92ad0d0524f521a46a2e09d2a462c2ad430aa8aa0296845cd53c44b40aa96a2a041a2e13d24a548a54352d2347889092512507a82b93d4957f4b5870a10a502e871294a1495150454f52340408e229d15274a109d355194ecbb0998224bb4b4a90db99b28460826420cbb2a50d27425a08d03f9421c5751551509e92683a4a05ad3d4b48d434a5086ab6046a1a464bb13a9e850850a4a43515083a9e1261d88a8134a911a86976999aa9185188a84cc9d91a0a523450a2a4852d09b13b2c460a327a81332be46a7a8b91935503
private lemma k4_6_120 : ClosedState 0 238 (0x900188000a0000000000000000000000, 0x68064128100000000000000000000000) := k 8 15 0x4dc8b8f604e8b145484a5e45d4304a8b892129a5053d0b10f11a6ad8ab49425a508d3405150354ad22a9b878808e3993a2449b2842f4d345c0bd152b58d600d6afa7a4bc9d1a6968244bd45434d252ad0d4cc34c1065ea2a1e28b81150b49d12a264d30bd20c78ad604a8699422ae928699ea8a824c8302447f20d154355b16c0a365d5f08907d146d5ac622a4347f0d5a2a22ac394e12502d3d51521aad828478a2abd8f604e8f22b45481e49517a2b493079047244830e69980b4bd14a8a81265ea2a84805a8a97a2b5192ad2305893a2f4024c48b76ad8b6919061151e41aa4552326e3d813c4883609127451a864cc9b2844b40fe2b63da6e8a88a8244274a51823da467a9a68182be8185249d45c232819094a43553328425a869192ad2b
private lemma k4_6_121 : ClosedState 0 238 (0x90018800220800000000000000000000, 0x68064128180000000000000000000000) := k 7 11 0x17a2424a5191094340834b50d2321222b23ca2a17f30e083584f54544244b48343429e8aa32b18af92f10d56ca8af691820c20d6112d49480a2a2460f5006eb5a7abf8c62b61fa4641a1a9984b4164a145414c7a8d50c68f28a9214653b
private lemma k4_6_122 : ClosedState 0 238 (0x90018800220000000080000000000000, 0x68064128180800000000000000000000) := k 8 14 0x13d05091a294f517a9285e81625bcb1ace5286997a9281414952d234f545c24a3f8468bd13a8a849a4213a079274309261261d45e8ad1fc22a4e8f6b384849309d1ed7346409d2844b44694a8a8454b14650110d21213a8a8af820c3fabe117232af92f0fd6b4f409d1268c90d45421241aa2b988a90d15f21a42414a2847913a8a89d87aa2a4353d1ec58c835fc0731942c424d551174f4f545420d0d10d4255b48c242aa83c55715f2aead83a89b0409363cafe92841841a7a52428e1f838893106bf81067ab76ada628b827a4e89691a34d1540420232e26d2f4b44bc15711ca506117f0dc1f8492a48aa464185288910611208a93ab59061fd3d34d0d4cc0bd2245693913d4952d13328415a589e209ea5a5685097a8483a4b79934b49092946425a4cc8d4352b
private lemma k4_6_123 : ClosedState 0 238 (0x90018800220000000000000000000000, 0x68064128180800000080000000000000) := k 9 17 0x294518528a924414a2b53d12b28c8d075034d3311510d53d232244694a4185e890b16034d974c480a2e24a0b11550145434d0d4cc14a3552504b459dc129456a4a0a1234f545c142468469212b46aa320318aa8a850a3280a760b5aa62eab1a2e040a628b91957c455570a511222a45d3d1d2ad84548ca7a3a54f48c46409a9e88b9192c48d1e29587e08b90d34c7894a11a518529423d80c42345b0c641896915232202cda761570fc55c630c3884aee55c5b08b9095dcab87ead82343f084b0e2d886915212dd8118118c216d8353d2324c1c40ca9e94a3542842f650a660935fd233d422aab89792d242126b9869ace9d894a568c84e833654cb99069192b4b413a12217a25eb987e24d2320d3343421a91850a5684814299a2a4350117c42414a4358b18b0fd1711908aa8ad188aa9e0b4ae668d4f2a6d580d34f4a79ea8a90921aad8128831a61261067a8bfa4a8a87a88aafe8b84bd154642a29a83d492a2a4653d084afe9cb5622a4241e51756d631731152e6b1953045486a7ab19536ac17f3d515212adb3e1ea1acb9828d7f25eb1815f494f545486ab65457b48c17c4f41624683c94a7a8d517a9284857f078b0e0458930cd871a6bf98b49425a469ea8b8b48afa5a4842420cd470568d65184bd151ed73115242a7a320a5058a5a468d34548ca029d8bf8af97f55410691a9e0bd9424684994a2f46aa4a12d2f46a80a914adda46418454cf906509ea8b828469a2a80891819f4f4f509d00f8549ea4b57f25e528549aadda464182944e8914f43f9a686a660d525a568bd092a5a2464b4a10a51aa78a2e0e94b4909294642350d4ac57
private lemma k4_6_124 : ClosedState 0 238 (0x90018a00020000000000000000000000, 0x68064128380000000000000000000000) := k 9 15 0x3f86f16d474ed17081a6e1628c891883a7200ec7f45d3b51c99a4a02d94a2845d092046897424610952442540e62b9221e45d1091172069d8a6124b1098a0601fad69893745c40d192753d2f441c8c850857c12d7f4f40772c653c6b4cd072329193a404f509503a89d3d4811372342344087507504591a2c8408f27a828c8090205d204469364e94213b16c1fc27a2a94240d3705b40427250848c9b9422d681a320e226603db3a2e9394eca14049d2c4584112aa92a01f47967496a6640c9da7a0ad89214c7914209d13448c1fc9713e4a88353c1d413430912aa816c458ea0264ea867a825c8d12a01991a20c5b04b9629d88b1d412a91816cb14ec7f494116a1827c4e8ae9d923464bd07f14622e16b1fc1174ed471e44e8fa0a345c954f42c23f94209d9231fc448f20611bc28d4329e4e9ea0831e40c22b916051c6126d3b0cf92a918fe053c9ea763f8a316cb1494a545427a4e909007e9e92f3d4a503f92a12a13ab58d62acbd45413c1fc2da2a22a274f501dc3f13d1249d2025481123c89e8fe8a83788a80c21e46f5ac55a7a4bc6b274bd026d2f274c14cc02e89a4cc468bd4b49d54d0d
private lemma k4_6_125 : ClosedState 0 238 (0x90018800020000000000000000000000, 0x68064328380000000000000000000000) := k 9 17 0x1211aa12d4648d04848aa9e8c84a51950c2429da6e4b810316c15c0ae2d8f207d12a2d8fe4989113a468468cb84b2c412a2095f4ec97024c5b2548c9e28a84e82c4818d656a529183a50d17f0ee0932540fe86ab62d83f87703a49343481ab62069d8d69187a87aac221aa48274f520615a83a7624645423497a1a9684349b4dc9710703ba0e454b13c53300e696962468928d53c52b08b9d215f1ac4a4b5a8603c9156447103c88253a768c82343080f5a125c12d22a355191e4454a115c5843a44546f1fd5f4ed370849420b145c0d0a7a3f94e0a113a58a2e13a8691a2ad2d00fe274b14b42c52151d194ac09713a8a95628424a8a813d274568de4ac6b0a39293a49792e12925e4e9568683f80ae9e874a1a4e89598246a2e96a6612613d0ba4981cc3c956588be04d1ac26655c8d1062583592608c91a2558d08ca2a45cb12122f81120130fc834cc499560792ac41841811a588714cc550960f8156b1a8a21a10d57d6b0930ee468ab4cc371ac6f011a3c8d60d64185a5393a22a02483f5540faaea764ac5b0ad0611221f8184a715a318d64682989d8b60931541d8de12a1f9420550fc13a1f80de1f93a29d6b1ac831fc1620f20b23e8a6122319261bb1e46f058af6206206baa6629c4b0198210fa1bc530ba2d84cc9d0154372746f0c60292744484ea1a0775a40f53312c224631245687a9370f526e8188a92146483a763588a8848258511ac1e49363c0d2538460378b22251520e09220e99849b0ec581262c8894557b14c254274e90fc569564b816c16c9302593a15b1ac931dc1262545b0b11ac7f2341643786309316c0de5887912c3d43d51523241c0b122a2e81d8923784b5ac6b25cc148cbd
private lemma k4_6_126 : ClosedState 0 238 (0x90018801200000000000000000000000, 0x68064120120000000000000000000000) := k 8 13 0x498d51ea1d221a21cd311a5e88b01350f1e2918868f534ca900e2498a94b40e28ca2a5e817a8c8f27a96221e10e264d30435331bc2a645525043aa6252a5a1a698f1294036a924650f1bc34d0d22a4e8498f13542669688c81bd2f4344d08594a10a11e878369554b50d093464712349b10b14b15b15b2f6bf90e15b5a40907aab642c3548c10e26d69024c4390a10a1d2439eab4812006afea4886ab61aa6613929a9582c50b22e07f4248ba4627e8ca4a09297a24d294348d08c89989a969e25681e25289182942943cbd1e4a7
private lemma k4_6_127 : ClosedState 0 238 (0x90018801000000000000000000000000, 0x68064120320000000000000000000000) := k 9 15 0x4f821432b2e4349712d05a52f4b5434641d24b8c743c08f4b48d07f14a274c704940ec5918e9190f2941195952521a5692e015d7f07d190a7a4617a2b5190a53a48692e53926039a5ea481a48714a355250869252945891a15a8c82149595a8793614e1623650f026aa88d92c50f1bc10e9985fd374848c92e2420d943c6f0870b1087a6e5292e0d646a5a5684dc4cca193743cf507d13a8ca2a11a1acd505394943c12e2352d2b41655fc42c8512303c94e9da2a5e8d504ba5a56a3229621412e9695a7488a8bfa7613a3e83e81f8d9294568a926c2c48a82947d0a19372941f4b126c4ec0d69d8c3ab6a7896a6e0c28c94e878f224653c1155eca70a715a588bd8388024a726ebf93953d214ec3644e85495aa592e7a9261151d24b812b4849a9b27a8e943c27c42cad10b22a1f42428a9ea0930fa2092e5385e96e8c9168184a83b85f451254930850351d44e81d87508a8b69990b2542329d8ee4f842c3f92a0531163e83188a8ea4a92e0e221c20e90892a164547d05b02d83e0ed1505511e8592a49812a9d903045d0d52c455214cc1b52924c4e93652821a4da6609a08686a7a93614a1230ed0d254949260fa2940fa99a1a8595204388b275150bd13a3b84349309d14a8a92a5b81392353b4940e23b93a1260838da4981bd3b2864a40b62ca2a41c9b01d94724c95494a511905545b4949508c8e210b4540ec5555b0b0aba9da4a3e8276aa9374949524c1941ac9525cbd2c4d3
private lemma k4_6_128 : ClosedState 0 238 (0x290018808000000000000000000000000, 0x68064121120000000000000000000000) := k 7 11 0x9d20c4ec932353d45c5149688b9b2879ea0285152329d89d8528a122a99a1e7a94e115050d0f22eb594b4b403591a1f53b4a5193d411522e9d8969151314850f12d28e455193d4932c410f17402b14d8921c4f93a12356c5b01c49f45c6b13d05525a35425a48c7109190a53a160a11123884b47929d3b4644849184193b043c7914253a1696a621314ec4544553343cf524cbd
private lemma k4_6_129 : ClosedState 0 238 (0x2090018808000000000000000000000000, 0x268064121120000000000000000000000) := k 9 18 0x48c09e09e3788729454a5a1094f419f05c714b4bd048d5b43515021d0d24a5288690701cd2f2669694b1acbd048a4a41c4e9623e84b407950c9da5a4551909191923525079434bd12505f096a1a3387b1e4a529c22a5284c49290e11503f50c91a3210e988e65e94204b83c8135652461080f1bc1e4631f4a511513a50807e4395625a4f84b808514c3587e4395625a4f8fa09a21c528ee0918b2a5a4253d1e422a8c92521ca12f42022689189192e202878ee24a03c8774b525354a12a414210d29424a4352d2325e8f20ea2325e8d69e8294ab02fe44a5a494bd1aa9889d8994652129c11503c94213d4e48d4b5252942464852d094a5a4551909ea5a05b5fd1949419492a0e5e9624981251e52d21e5284b93a143454484484b1afe0af8f29e8438008f28c88ca62a1a5a04294e10e4ea328797a0a5092a8624cbd1e429413aa194b284872ac8b08d0a508b08b4f49097a3c82acbd0067195734b48a97a3551912304bca50712f4ab025e1190e1e5732352d04e91a8aa1a11943c4a50d4048901894f52d2469294a27a48c24c8a88aa1e8c821e3ca5a495312f4a12ec2524e8a104b48aa6686818c439269294a13243c2944c91a284bb021a3c88d12e9690f294a7003919c309569294a0a725cd52a49b
private lemma k4_6_130 : ClosedState 0 238 (0x90018808000000000000000000000000, 0x2268064121120000000000000000000000) := k 9 16 0x6a93b043cd54eca70a52c42aa9684995204c88520c4484ccba96b20c539b28693a014c870de4984988a90a448a74349294a21a0124f496a8a4541c53a409015b563380e49113a4392603890e869b220e1b228a9993f21286886a2a10f4cd2d22413a1f8839154cc07e01238aee06aab84947919c1e443c8a86222a0e90e499420488e6588b494b0588f21b48712e498fa06ca1a464848f224a464b110d2327494e5e95615645ca984c4909ea1aa8c80a168d2d5541624e8a1464136d1a4a8a827a2e5184545b0de17a2324951505b45c096a2a9fae656c2f01c46d026b663c8ae1fc2328445c1345b117050a2a45c5b19c9b24c1714b42849e84e95d058b32468af836492946cc942969ea0934b413a9695680a2a08910622a4c417524c834b4a13d480a2e16235414f2746aa2a80853c9d0106ba96165cbfa624551704483c852aaa5257528c292b594d5652d3d44c4262548a13d4e943c12f2524e9522f42a2a58a09294b48a91229c1ea4194104ea922964d815228d7f12953daf14f0d61757720c20ca74b48d06309787e558a31260e92a4518548a35cc45c74926418274a90792949b0ad94f08ca743d0d4cc21a9f94911553c2a24556d011c8d0de869195257304e88a95616b2350f43417a869d2ad84345d06ca1a1120fcbd1e414a3d8388510d2399560a3354f129c4c44c424c21c4486523453c2480490a4ea1a5480ce4289124c13c8d007573434434e92324e853c67117214a902d837224224469565397a09a0ca4e821d331334f4d90538a34348c9aa4c9060a35d497824c23515494a50ad90f4c4749192f4a148cbb
private lemma k4_6_131 : ClosedState 0 238 (0x290018800080000000000000000000000, 0x68064129120000000000000000000000) := k 8 15 0x12b29c8b2f422a4e9aa1374546aa1e0913d46a895017f4f4932a42f41e58729d5b09352c5b0950909b27a87aa623a50f09f1328c90609e9311d23c94b16c1e4488f613d1e44553f02ae554554a53d0913d46aa9622e12909d4b51709d46484a962588c82624dd5b274489ea3547b24c09e0ad19c278da04f1c4772743a46a915244274354792149b05384ac554b41ec04b6252922a36877274428953d408b8ee9e93a2328a9aa5194211709608b225294f409e90e919214a4f5027a9193f294509ea0a156c0fe2c55b16d37454d3
private lemma k4_6_132 : ClosedState 0 238 (0x90018a00080000000000000000000000, 0x268064129120000000000000000000000) := k 8 14 0x1433024984cd011434649d10f09b92f2ac0da2057b0ee91a2a7a80d622c0be428f5224246358ee4e8998594a8a66499012550d2a407f4545b07311522e3c83d45d20c3f9760951428a81cd2301c86322529087af621a9fa6649848824c48a4621a999125d9560ca21a43c42487a524984b4848be12f21ea9819493122999060f220ca12eca913d22a10d2323582385722c1162e8691fc246c68a6a964391212d464454ab03c9265d94215b48c50c8b1dc9d03fa2a07922d4301069493d1e44b52c9f2f41060908872ed3126e5ea2e13314b266949120854cc8789185ea664b4879125da1a17613d2f496a1a4dc4942245d8f627a3f8a348c22543454a50285250a127459495454b1
private lemma k4_6_133 : ClosedState 0 238 (0x90018800080000000000000000000000, 0x268064329120000000000000000000000) := k 9 15 0x21a046428a936421417a869152740364380d50d1ea4487a9426c89e0930f6218528f50851521a85e8c2d596b049a1a21a6c82444297a8aaf63184f53706710a0852b42525e94e048538ad133252ca86a031ad65d4910430956349d1529ea1a03543492a120852f44f4ad4653f0d90a68e94ccbd03586a5a4f512d0b49b21b29f86ca5a9184dd4d0caabe4fd3d09d3a53343424a5e836523435092329581b299a1a0a91acf502ac932a42325090d27413a869252941ac45d3d06b454d516b0b597b1ec43d2b2844542a52b2acf548ca311508691529414a28c5535417f146448529360c653a1a4c4791012850f08910d2b45ec630252448ad4340850b58b4552d4fcab0a510f4c4f10b1038a1a87822a11ab60a55ec6302954943474a7e558989e221e033a1a43ca509f90e0631cc892f4ab1193c4a710f0a21d214f32e27496a1a4253f0bd09fa6a4c44ea1a4257b2acad07aa2a2121d88a9094fc11c1d83c83b65c0f23f83d49d1ed5b45c12556d17212a994210d4cc17a5445443ca1e0d54f4a8a5a8690954c1e2c38232b5abe023a7a3cab60ddabe56d3d0a1564230bd24d7f0132b5abe56d3d2b20a12f428c58d752c27a89ea4a4643f0bd24d9745c8348c06a8e24482f452a1a53a1e0b490a5e88694a14a21e7a84243086a4f4bd2244cc2088c9ea04897a438849160486c90912d5a435039a129e95a558164731ea0e65e82c47f0f628d17026c730fe56a12464a14acbb
private lemma k4_6_134 : ClosedState 0 238 (0x90018a00200000000000000000000000, 0x680641291a0000000000000000000000) := k 9 16 0x13a04d21d4f20206b19415c4d00c9011043290622424c48c1948311726c4d1124e82340d4874b4919ea8680fea3aa613b13b1e5254543d50f042a5e04f08e4387f54c4b54b43410b22a4984cc97a1645c7149409a3883c88788ba7a25aa590e4988543443cf520c1521311744d12309e8c612333a9e8ba1e57f079152b09260f242a1a25a48c4ccb5a2a242879ea4494a2320f22450d0348be0f2389ea123276928f501453d1e4439220350e4852ac29627a928ca3d4a908b0c48921748705252326635848497b1222aae8245231ad1909690d1953108a8522fe0f2b58e2534f52ac4b454d8912d27a988869153d4a510d10956c42c4a4bf96d4347a8be5491225a0894b48aa1a4647a8968999150714b50d0af8f22452510d21e7a94a25a03586a3284d43426696a4a3d4a920cbd0454a54942f519052a4a17a14a2667a89987a91a80a2a10115d172129e8ba24a27446427a8a909494bd09984fd33246aca2a464f51e4a109309146452802465853d454859262146d494a5096838a320da92926125232498891fcbd2840a3aa606d4ed15494a526cb1
private lemma k4_6_135 : ClosedState 0 238 (0x2090018800200000000000000000000000, 0x680643291a0000000000000000000000) := k 9 15 0x872a25249b053a4614e2252d2a415696822ca14549d020c9348c4bc4f57f026a5e0de21c8914e558674710832148d4b4029c9b106a391a13d25e3683692f22ca14b425a50825a9eaa641a469284b48d12f2ac0418aab1a8248d25454a514d2aa4ac8c81343f0e20730920fd3d0c22f9560ab152868a2a564689881cc850532751909d11212b1cc871165580c69793d21c8d29c1265889289ca4613a8c896a1e3c80b617c23126919564787480ca2e90e195074a8abeaa631a460891e42c654c57214a712f04485111ac789e10f59c630464978a2c191655891817c1f85763c4b55313c4593a24225a9889192d43427a96a4a54906262464262919332129e84cca3a7a15348c92a620da1263ca3208b07e2e81f96295a5a2461252c519454a12f4246464ab11a14b4f416250a4606a8784385081f962b59394ac1cc5245588d21d194b40911b452a7a10904390a21254a5a4641914a4681b40ca96b129e807f24d2d1b4b1285250d91561120d910a4391a96a1a56821c891191394b4ad04ea323c8968712021211c44b44b48a94a14a53a1a0528f2a9a4a9185382793a8c9061061154cd0d2560ca2b40e2a394908314a2b5571534cd0d09293921c224794ad2d09193a04eac64384f4b519053a324050f234d5
private lemma k4_6_136 : ClosedState 0 238 (0x2100090018800200000000000000000000000, 0x20680643291a0000000000000000000000) := k 6 9 0x3c40bd5149d1e2a7a7e09d1e29f81649917a90a7a0468851e44f44fd4f2e65582793a5e81e4bd0a33d4a10550af97a478892c515
private lemma k4_6_137 : ClosedState 0 238 (0x2000090018800200000000000000000000000, 0x1020680643291a0000000000000000000000) := k 9 17 0x1aa17a26a1332b46f1066aa621492565e9d2014ebaa624d57b074a5a106bfaa6998ae9450508831e42564e9d213a28441a969c92156cf502a42a4292c3912b58a14f52d25216b0715fd330225974cc25a50a7a5e84b4389063c4d54c45140f24489e8adaba36483145285330bb851afe99a52162141644a495565c08f1348d00ba998deb58998515312b2af899ad6bf9069e82d69eabe58d294b425a27a27a504a5146ba906909ea14257c3c43c5635fc15357c418b88b894154c9db269693f4f4ada4a8b83a57f0a78a9b762a652da5312bf831ae69e8ab85ac135cd510148694c4afe5cc8314e9e89e95714b146bfa5246874874b1e163296bf9972569e80d920c4f5fd292ac0511c4d915209d56c13aa48521463891205ec311ac6329c5140d925a43831926bf89eab6a989e854c9695227451afe8b90605513a0a913c8914ebd956998978a314f2665044cd2f1e42f45295605513a4387f05e8be29cab01f0862746f0aa8d54cc792244a452d330948ca152295610a5a62504f556c2a425aa9826b994f20c4ac256a89292745382f55125254828d513548f09d25a13a4b4ab094a5a4695a8781983390e24c4a49e91e07b16121c47a924489e80850c2bd896152488d6cb853c574aca71490b9a922f84e86c89d17c364672b45ac7495917b376cb92b29c12916cbd15a479569fa1a0a785e38805545d3d2845394a14a6a84688305094627e58b2e56c1421451bb5fd5f2b641a2e0135bb65c8d4fd3d05917a32e1643691a041b6227a484591211b58f13c242528c6a78418a70419390635cc5a55d1e4284588aa5eaaa7a821c449b20894bc0d53d2ac056c4f63d3d25e418a729426653c1753d2f49d435150ad9aa25e152296282ad95a3785386c9292b44e9561520e24484552f08928ca715b2525691a06322e448978ca41a1a1421752f40ad2f4870f2ac848a5ead92949509
private lemma k4_6_138 : ClosedState 0 238 (0x90018800200000000000000000000000, 0x20020680643291a0000000000000000000000) := k 9 16 0xfe5fc4745c4050f1010e943c112528264a715a8c91758c6300f2a793d4b41165082f4b123d25036831a7a96a028a81e4a11212b41aa0bd52ca11e406716c5691a1b425a949152f4b14fc26c568c68c807928444b064587a88918d0f1251192a6a582b8c98de16d7f00fcbd82e24252c5364cc1b160f149490ab68b92611908c90168d4b0cc056a32d18be5580d20f2dc8198da2048f0ad18c530224991526a843cab2b46b05491e4dafe0468d516c8f0fe0ad1aa8c8c998345454d0f14c0ad23cab12120245487b0635b1606d27a15a6a82852d3d51912113d4040198da4e94213a58a328a81e57f2a687ae6518284ac82343286d102529e201c4a09292353f4b4f502aca51641712825289d4fd2d4051505fd2d4f41412a254d7f02941f3642946d18b18d492aa9691a16b1aa5684b4ad014641afe969ea50a621ea80a2e22e09791a5289d454053d991e5595ec28280a2e1461460aca2eba8b214631a92162a7a5a7a82b42c41fc06a588decb85d4b15fcf51aa8b9294c403ca9e9d8524f5202a9a5a74a1e02f8ad0a517a0f23194e9fa5a52c50413aa492515305fd6b20d174f40ab62c185734fd2f0aa97f54d4b4b48d0a8ac25d415b5bd1752c1e4a09293a42b6d78a4af697a1e86a6613201fc3f2b45ead627a92a5a26614906ca92148478e2b5816f57d534f5254b48d024aa39334b4ad09290e1a42d9aa78849490a5a30227a45c90a5a2f4ad0f1355091510749122853309c9650a48a35ac74a669695a07954c2e65189687954d510748c61174b44489b5242de53d5929d330cba720b3aa69c9211cd5b3d43d43d42124e8a75cd5b04b48d29d333550f1330a327ab583d4850549255049aa5a07128d4b2ac0e6ad8ad8e210e28ca708715b22425a63d532665383d91e3c8519561331cc6f43d0d0f104b4791e2b484388f2340a111a21d2d1aa5690d28d474652b
private lemma k4_6_139 : ClosedState 0 238 (0x90018a00002000000000000000000000, 0x680641293a0000000000000000000000) := k 8 14 0x1d83c87a8da12e21d0b03c87610a1aa6649823484a6e0511ac4993f13d0524fa4a1260d5192c448c9090d07913a9991503593f0762f8bd8de25c3f08a8c611a21c498d60271cc4b962338929152149505b26610e2547303983b073116388be19c9309f87e2161163888387e2f93a5083c89b8232329154f42106aa688a83c84125c2749990b1ac22a41c3188b17c4a410b1b5454f48a85226642c6b6242464dd3d584491291454541ac4989484cc6b2ba8aad622ac28be1151bc4548b27c1263989121c71017b5ad331c46f08a92a4b90a44812a9e90d52c424438ad8918d69e8232a59234f486a1626e8a91206b59c22a2da7e13f0c6949520724548524c8f
private lemma k4_6_140 : ClosedState 0 238 (0x90018800002000000000000000000000, 0x680643293a0000000000000000000000) := k 9 17 0xe60ce086a5e43d8b1436ac8711e1cc07a1e48711ead8861622322f82884ea96296a78ce3588a84883391a1a46b06704481c46b2345f10ead82f91515956d331cc65c2245f08523c3648aab611af621a10e1acb102948515f21ca704284548f12a359620d60d617c7929c2304c4d9434465150910794ccf524d7b0ec21a4984984492e2451504a89ba5e869b20ca90a2451504a90a2441543c887a5a9992924c086a66468f253812aa4945434d968c631610932441f49719127a4853703062190e0672546b3642541e40f15912c0d45104a8ce25c52d7d2b21f83c8488be23c19cab92560cbe842498364970364968d69981648d4548529c2d6a78b59572246dcc692a4ea1a0a89b24a50d1154950904ea7a0448d62c212ca757c15a2a8ca7e2661512c4071215592be99a5a27a16292a1213d58c13a9489e96136523053a6e53c27a3786c84b46f2249d14eaf9294cc22c11e358953644143406f61d2341c8ca5629250c9c83c8a293a1432c6c285892f59ca58b9a424283285391a4ba320870d421c15529c448e2308ca988274c29d21162a425ce920e908286afa569685493109c92227254a5691828a24a5a8ca7a10628a0c616254860c67245390c19912c42e258a5e84a460b1214548588309652144b88b1952d49414f2444ba4627657c1ac2759120c25e4ec6b08324d2508b0458f22755f29d1945425e4f52314f14517553c0d6b0973056ac657c3b09ebda469980b8ac6a29494bc1954b1ac4bca596721c0e2a593d1e52d4350b
private lemma k4_6_141 : ClosedState 0 238 (0x90018a00000002000000000000000000, 0x680641293a2000000000000000000000) := k 9 15 0x919334a441c84925099a4a8a9621334549193a24a24220eac84fa9a9989484dd214550313316226e3d50348c5b019c8920c1ea418894a440c1e53d086a2e4189527412a9e9621172741c49f0a9040c654b4b1224194438194871620aa2e82f8ce9e88c9ea5084b4b11f44b52c27a8b8c6a2a091a069ea5209a12115c3fa6e4c40f224573085122a1a2e4fc49411940c5d0929e80ae1fd191f5690bc4540cc0544fc5107202c1f0928b8be5880a14f48f40c8786eda108f29450a2a0e224a4647d071284214952c421e26a661d84487d0171032c4c68ba1620ba508770b105d2843bb761d84b41f51521e21e4642111520643c5d2c54312d3b0528a6912908272bfaa6918ad97f10353c53427c3f879255212529e827d2118b2e61b155c2254d52c6fd3b4b425a48d7f2c28aa3213d4b48c811e328a14f427c454a14642320caaaa3855d3d0ba962485554cc18f1dcb114f2aebe89894f2aea9a46928528a111951c1392c53348c18f61d232520c7a4652cb114b2952102a52114f495534cd3d41c12d22a9ea662460835d52d52d0d42c1745482493e27a5084eca91dc2240763088912a5289e94214b1e49f42c1f4528a14542863b8952748b
private lemma k4_6_142 : ClosedState 0 238 (0x90018a00000000000000000000000000, 0x680641293a2002000000000000000000) := k 9 16 0x42d1910b4352d085a1a4651510b0a28ca12a2d9621d52512d14b03688e97815d2f296ada160791252151521a0790570bc8911722a3b82c5151fd3b024aada8e4cc7f0ee858b60378c24480b697a864ed15027a5e4850b22c11951d0b1cc045a8e8a929224631c40c24487307d11208542c4489d4bc4f04544d0418a151c1fc44a964cd2d0fa8588b21c0fa0fa4387f51c9781a8a1112115464928ee2322243b8de9d80763f86f4f54b2c45312510b0998cac483f82752d22a8ca8e448458485190a38fe92a163e89207627612d4954742c1e409a9e8b6296232a3a160f20857346d08551d152244540dc29a964ec4593a4781b44b048d6b1ac4595227c0a69982243d4a58d69ea0606502e8ca9ea5a05d195294341eac492f00ba22912a2a7a8c93a11213e09f12c534ec1ac8b45407f4f44489283fa3240d3b12c2240854b48a9121bd6b1ac399622460be53c909294f44841735146d10a9691546414c28a4cdbb0af88751c979063a8548d61bb18c30a0c90614a27c7f1620ee04b57ca91ad4f1470a78a691813e9e93351c91b3e09d85a0947f6158b4942e69794b09293e2524e8a94cc27c2249d4550d014cb148c4a53d049498a9e919294cc1522c53d4850742c97
private lemma k4_6_143 : ClosedState 0 238 (0x290018800000000000000000000000000, 0x680643293a2000000000000000000000) := k 9 16 0x908c38b606115c42a1e25218716d2d09590a8791a0530042b94210b22a4288c89da5a3d50f03c95222a4284645b22c8d03a8672a4a124c16b0635fd311394dd232321d246443c8b024642a4221d3142d2d0a1022c7910a85a328a82344e84eab64646b1167a90613a24621e9993d03909696afe0a9224508355a10f527a2420b83b1b443d3312c15a90820a3235a6e28621e03e24643c7510a98820a32bf826218d233d48c94e1420f44641903b13d125a10a90d92b43e83c8b12846d4dd3b0988e91b44b474842a3253a1602e93a18d23006c930909094f43f11e548175291125084a42e9260bfa623a5230f527a8c90927426e48c879090fca912c12633812c43a464249d1ad4b09e94213d52c9d14708ca8e43d2d4c474a16418858e90f543c09d174a102a92612d2623693a2b45f09329d1922c9713109092d05cd474b54b08a97f1b54342c8ba320fe13a4f46aa969b88b8859174c422ea581228b83fa2a2d94225202582ebfa4203fa7a3552152c974dc28a94820c9d4f46a89081f4170529b87113f16c2746b4ec48410abf96f4b44a51542d1924c046a8e85a56012c891e4508e2052d4728621a1645c8312d02145b0fe96841a423c89d29d1922c9f
private lemma k4_6_144 : ClosedState 0 238 (0x90018800000000000000000000000000, 0x2680643293a2000000000000000000000) := k 8 17 0x12f12f58d150570c98fa25eb18f227a4680b53d2852d1211313544851543c5ac74890a3212554c9092f043a320ea92a869692e25e14f286979214542963c84bd6f2fe4384253d296b1a5a4f858821e419191e43b08d153171067242a9afe041a623a4415dd230e943ca903ca3243c8b0a90895342deeb94d0ad26612130ea99331954715301946309ea422c5d754d47276c58848b150d25041899aea9ea1a0c78ee18d570b18eea7818c332c78eeab84247753d7d0631311573461d86b1dd7703a429b2e50d5713353c31ea199709e8c221acb849484b26a1aee092b2e99a9e1d89081cd43316bb9570ad5348c61c22c31a5a27a8aa322422424b5311d28792e121454099a8e50d9f494615190794352d27c93
private lemma k4_6_145 : ClosedState 0 238 (0x9011a000000000000000000000000000, 0x68064920100000000000000000000000) := k 9 16 0xb146450c3f875a329282fa5a4d849441d2924cb32d40ab17c485374a423210f1bd372929484dd0f23258826d0f2752d2b423c49cad09b05512259a660ad1365589692e0528e24d8469669993a42d0d08105590e4980e62394249c2940994b52711919c19c6f021e4ca5a2682451921a7a90e5682f8132a98528ae0dc5f0de9394241806740414241a8e9695a0a146c20c94a327a91e9580a14352d4cc49c28c75a321274950b59c4655b29c0471d456a5a03793a96a1a24a099126a3a5a5a8508b515b0d18be23d472b5192ccbb00aa5da564e808a1d4329660bb12caf2752d0bb3041292328792730423c8791903b8998275655a50d2329b843c47524c1011a29a56508972bc03490a1b4834acbb10113a59a5a5682cd2d1270ad04193a59849c832ed2d2840b31d4791220b3244ad1628c8508b141cf533c08c907174931764182324b492a524993613b09f162a38bb09fa8e2ed2516728620650d474b51920e53826cb5042a5a13608356c8194e5a8819628c82852741c04996a2ec832851b3d419e46813aa788312f266538bb4b4a1434c7
private lemma k4_6_146 : ClosedState 0 238 (0x90118080000000000000000000000000, 0x68066920100000000000000000000000) := k 9 16 0xeb00bc9b2ac4b93a2342ac3050f055a1e25c9d0951012bc598c7234a90578b32a40669592702dceb2169380830fcaf16637815ea090f56c9b4ad450418bb2cc31c4a4b71767583a82cc578dea28854ad2d2741d429c13a7595e2cd2d234a10af13724e0b32852b2ba548948970ab11a9f85da1e49cc106716e2c4050a1a45c8513a5783696e040aca559827581b49b15614926c559822bd1b02382991e5080da8790602990a2a4810da508ab4acbb05509aa568691b11a041aca3293a59a5a56825447828c4048310d2968395e16e12a2048320e56810d214a32b48f4acab086859094a1e12a8c8f253829d0f1191060da1523a8994dc03714e3b926a792e02fa6e4783985929cab2b412a29d0f026916558972dc0991528690129cc73ac11a9682744188d46416c4b4692ad2b1170083594652744aa1a41cab4ccb304b8a30692acad04aa3257a1666821a9694215a07f0832752d2852b1070508ad4b44b5190568c12dc58a1e1664dc90a0e9595612d284051d6928241a5a50a5606d2842846093a2b428e968508c127420c28e3694256a568c815a4189b4ad0f2ecf5
private lemma k4_6_147 : ClosedState 0 238 (0x90118001000004000000000000000000, 0x680669a0100000000000000000000000) := k 6 11 0x9ba4226e1851940c26a0bd2cd2551cb10b70931d653813a8da462067380ad0ec5924cb511a59a6610d26c464a28232398a792626cb514a9290d29c24a335192bd0b
private lemma k4_6_148 : ClosedState 0 238 (0x90118001000000800000000000000000, 0x680669a0100004000000000000000000) := k 7 13 0x9d8b649808527c53a064988d840c8c91b4b4bd1ea59843c0faa4a36087956a49372f446cb54b49aaa25881562b54926e96859a4a32629e758969351368182589b90718c214812ac234234408ea0fe5696615a5792612d40c0ad464a4a5a434b327456c598045a9e41d9712cab1d69182d52d40ca74a426c21e4284980090f214bd1e40710965e85e9292b5232acbb12309b1260ab13432a8248cb5046a825289f9274350b
private lemma k4_6_149 : ClosedState 0 238 (0x90118001000020000000000000000000, 0x680669a0100004800000000000000000) := k 7 11 0x10327e94a3225207d464b146c21ea1814e87a864ac5f4b43ac23258a3609f1b446c75a3285917494b502fa5229c1d6538bb10f2560771944ea92998a488da8694a5a56842cab12e0eb12b4cc4ad0b2ac4645992e4e84b42b67590a4989d2345044ac558eb43ca5434096a1e45c8d8b351cb1025696a1e485030c725a8d8568244932d4b34cc10f214792ecf5
private lemma k4_6_150 : ClosedState 0 238 (0x90118001000000000000000000000000, 0x680669a0100024800000000000000000) := k 9 19 0x4349a8858be55846c4cd0b2ac21645821410d5a56518d3316242cab01990e24439c8b2ec57a5635877092a322929682d48d19a24a2d4668ea01d8d61357f2b52308c8ab56c245373ac13e1e44dc754b43345aa6a8183c82344910222e41d5508d4e4750968f51d44683f9025688382b4ab11a2d5231ce0cd0b20ba6e48a6628a2067a82922f95a40c4dca4a2e96848c1bd2b2ac46a1a0ab5141dc15c6511926e3a824c6910256a5a4352927445c8d811a39a362368c9034b411a08baaa468e71d52d2b405f25c7511b22e4649d3d4b102b527242739765983ac850819262ec3e97a28e7a819a2667aa06498214cd14a75852848d4f21a7a9192ed0f10d043c8691691ab61ea09a95a2ccf526e9185d8488ad04e95a2ed4f1554dd2324a86829e86a462461764e8874b50f0434910632b52341d3306690a21a21aed82124a1a82f466b823084d49288a19a2f419c2046b2b48501d8ce21c1162d83e52afe9484654504cc9fa929191943410a918bd4950b04947a8e224a4297a04589f19c3590a244ad2c4ab11924623248c464a1a5a12301d92290a667aa0610f4cc1ea1ea8390f4cc58a462321850b2ac07d1645ea16015c934dd0f01cc791dc63a32969353ac0b225a3a92612140c8c9225996a04b5232427a97605e8ad4ecbb46426e286428b54b448c25266a329aa062462ad0739c3d417aa78cd14f4350b01d50f25258886a164581621852d43c8c80c6bf85fcad21e15a43d8b53c9ba6605440931c7d040afe428a54a523066ad2859562322529180f4ab4ccb325ca7
private lemma k4_6_151 : ClosedState 0 238 (0x90118040000000800000000000000000, 0x680669a1100000000000000000000000) := k 8 17 0x90810f25a1ca762d8568d68c88c88c96615612d4348395a2cd2312d1ce23451c15a2cafe9b84b4ad1669185685e8ea8ca069e81074e47120604b90640c235174b451d191174e4b30752b422e8195e9e93a03c852134b315e13e56824e1b89183c96a2bab621a16a2bc21e9d83a84193e2bd5b2823c8b28d2205030a30832cceb4dc2b44f83ad1921a59a9e4985684b96608b40c5195e4482aa51d3b21e2764fd5b0b54dd1904b49d9475fd374840610a459033922224ad0972f459a4620609f165191192cceb29d290ad0276428d22252d030a5a5aa1e0a321a5685a9660af166869569580c25596a2cc53d2d46d01
private lemma k4_6_152 : ClosedState 0 238 (0x90118040000004000000000000000000, 0x680669a1100000800000000000000000) := k 7 11 0x5a98d4ad0b0c6a569084ac39244a4285a3212b12b2b50f40446c0a3184b543c1d616e4ea1e0af16a80a360d21225a85595e85a720b508315e2d52b42d210bc829d212bc28cbd42d195140ab4ccbd16613348c95aaa16e08310a919174cc2dd0f5043ac1451949d0ab29d235248ca1a11b2cc13b46503091a0e4353329d35
private lemma k4_6_153 : ClosedState 0 238 (0x90118040000000100000000000000000, 0x680669a1100004800000000000000000) := k 8 14 0x4349e95a2dc0e74f4a709993a0ad1d4a74b415a25a1d54729d190e7048c791ce53926095a424653d05ea3243d450498ad0ca2aa9a4180915551920c7391694a0604c891214a70099a5a3a92e868434a1a8e8794e10610d29d2d31cbd025d0d25a3c96e14e12e274274a3042a5a53906569d610314e51443490853a7a09155420ea2893a1a52a52919060914a44e8244630930eb2f448aaa02497a2a52d5947509305489d4b5651549712108094625c2327592b1d424c654b42068ca9a2948d2cc48408522c831268c858c8304190d2151911943ca704090610643c9f0869065395a21a41c514852bd0b
private lemma k4_6_154 : ClosedState 0 238 (0x90118040000800000000000000000000, 0x680669a1100004900000000000000000) := k 9 15 0x2dc10e83886a6e348614a44644ed074f44d42450d0a7a1a8789f84d5332428390f2329485682f53325a869194f4ab090a0e46424283893a329e85589703483c97a91a0e20e80a66598568bd096a6e948558b18b743c9f81d54f02cc771d5371332ac51d0f4b414c12ea7a6607525c41a7a91841a4e86813a598ea1660610291e4b513a96a528c813a9695600b227d8128230a5a5a89695a87a0275824853cab11a9d84f54703ba5a25a514590ab4d57f25e9b84dc4b5335245fc22c9b8eb14f166558569ce9a8bf9374a453d2d4f52300ea969454ec5b08309697a2b4750b31146b05554326e9693514d09b95b2d5350274755b5451a405727c0a4832d44e8c212320c914a42b2b18488c995a9a80918b2aa91a244b317a3aa7a8c84a51924201c9269d8569d60ab50c9ba661552929ba529685b826e94a3250cb55350f40c4f48689e8692524bc1c40fa2c8ea17320c4ba8a16320d0d48c4650f2f42428c85dd2950c3ac484404850ab4fc310244850d25580b92633a8a5a856d192bd0b
private lemma k4_6_155 : ClosedState 0 238 (0x90118040000000000000000000000000, 0x680669a1100804900000000000000000) := k 9 15 0x4b42069b96a11b3ac970156b1a460fe93a1a12d50d1b20c4349e8b526e4880fc5f0ca0292d423479102aa89e840a369c8a1856d232368183f840c15caba5a4d4792d51921a41825a5a89211a8c9490b509b96a8ca060927593e16a07918ed386a194914a42ea3a89191908c8c22048306925d4501d4eb4b50d06520ea68106a2a3209743408351563464eb10713920c31c9148c95a7a1072369c84acab08325d0d0558103714055146520c28e4b88d1d52d4cc9d04ea5a08a5590722e00f24989d11ab98a64aca4a5a8da020b346c2cc26e2cc830ee81841859a6a8d8d21062864dd0323640821e9b9060831568689a94946c8b96699827ceb0499664b80c69690a5584f50d29a4882363b9d60ea599521d612d2528691b2ac8140413e328958fe23249820e8c9060b2244349569e82fe4295686a160d21064f8b30390d227c0d2498832cd75042c9f1660b316e4b8ab1a411b18cab16648aca3288684ac6b20485274ad
private lemma k4_6_156 : ClosedState 0 238 (0x90118000000000000000000000000000, 0x680669e1100000000000000000000000) := k 9 20 0xbb02622ed4b083ab61d9268d820620641a5249a324d81a43ca321262e87d29c10706909a1055d24c5d2cc129028ec9ab6949ce499362cc1b446c9fa5251d190a29368084d8469668ba4a206145051c6340407641a52498808808424ea3611b24d190bb2321762f8082428498429763196b15331e1312825b5252ca0c8559d63c80cc870530ba499422825449946d0153c9b10f02ec3343c176a3a324054f087a06a194e1312024e840479032ae64197604053124a8d9175cc46d4f05522e50c8091917440c3a93a4988095622e12640d432324696696894887929274286878464871074e52910f17d1510ce4e420d4750c83a5249a3603c88521c4fa365d820d291190a0ab659d03091106998034792325d92608189a9988c93a5596604fa325d89684ccaa94f1e5212328194e099a5a01f49313aa1a528c824cb545d031390ab16649828641c9326c274449560834b4b34a51b055a321262cd1b2eca1096853a4222e13126c9d13129d0f40c1069689c84c4834b49d46c0b324a4da365d952252055a9e9691943c0ea07517c9d46c8c96641cb13d40ad82ea929982ac474f5232743ac3684d83a850543292b994f2cc52c2ea4d851d732cc404a3a8699850c9b4fc8b9d628629e9993d48c9d00cab4975274b33d52d12d12514e4981ec498a72ec1365d80aa26d4329e96841a4659a6624e7593a1767a9528685182668189c886a524f43ac5f018ac621a9993d1549d50c8300229251eab1a528d894846d294b49ea060be13a46c81a5275a86419120449ea2ce53d194ec0634ed430b99061434b50f2ac5da4629e4642525590f1650631044cc9e956a78464ab59d2d020d0f4842529da327aa06091a7a9081421a4750a88ea3c8949472152d434eb29cbd
private lemma k4_6_157 : ClosedState 0 238 (0x94018000400004000000000000000000, 0x68164920100000000000000000000000) := k 7 13 0x2dc1191e4a724c26692851d4f4544e40ad07c970592d53348c236a3a3259820e9ca4611b21e9c90d4cc48c10d50c8301dd232969c94741d3324c0d6bb815ea99030d62d84e889126a190608d882498518ea24257c24c4153c2723593b4dc8f1232320210a30a61d88f1e41e4611d4184890418de4e9668a9a61391e434cc10544508d69889ca7a4e848cb329cd5
private lemma k4_6_158 : ClosedState 0 238 (0x94018000000004000000000000000000, 0x68164920500000000000000000000000) := k 9 17 0x12b2cc2465189a91740d3d0838169650c6cea720670b0a7258c8341c48c46cbda628792613e26e4d84f846c5b4db50c8300d8ab59c5189291b18328eac92153c24eb39214dc8f05901e5252323eab60da0794948c9b65654326c9319d0309062e93a8a82b2185254544e423c51a4a023c298f28aa4abe91a07a63424c46c8ab3a2e93a80824646d0721a9989984cc6f11e9382745aa620a293a2d53101fca11672d50724e9cabe8d82d5274650101fc551642344e87f2d41fc2723a87f184a5454b310d0830a303ba6e3f89d28452a2a22a05dc172851508343d430508a92cd1b404b734c2062324d9a60d32ac9284e88c9172454522a5084acab36456822aa691e24e0ee9b841d6b093a0e4654b1374ec8f1463d805923c931a69d8538f68185389c92508343c40d2123295824eb387610722a9c89123cd32ac49c16d2353913718440a4a28a454454819061dd19029a9b9414e45952549d0736cb5133093a2a2868c9b608f2568c8359190a743cab11536d032c40b589aafe57d0f2329590625653810f20cb510d27250a5655852ca19066996e0b545486886840483a4e5a8869aaaf8488dca2a4e41321844e4958b24048d13a5a841c9109097741c8b96a56841c869a66aa820b59434ad4502455b36c12295a8a93834d2745424a958ad485192cccf05381f4a7152878f209f15e4784794e5a843c7905894e4b91623206d0471dd0f27c25cb70878b512e538878878de11922aa196a4f8a18972dd0326c090a46998a0923454b5107092a668a9ce11548c7382c8c24b96616a1365283a8869662d49d0479261262749b01ed3327c4c9662dc1264d94a8a823c23c7b2d4cf34cc1
private lemma k4_6_159 : ClosedState 0 238 (0x94018000200020000000000000000000, 0x68164920100004000000000000000000) := k 8 17 0x3c9290c145428e8d85bd2d19f2f68a91b06f45d3b0b594711c33c9081741742c4cf51c471ce8a9014ec8dae659813d1913115f12604e91a598639260c813a46abe39ab23c843ccf1b25893d08720243c01e4b55346d0b510e9294939c13f1e4b546412698a1e638265213541e4c146c0f24fcc70564c71828b898a3687843ca708788dab23c92131cb54cc08d96a2a5592963c86b03c94a2762768a85a5192928d890a1ea388e20224243480aa616a2024e839c12539d8359c470d6368528c11640cc9f46c1014e51b43c9990e69ab60f22744b44b45911646818c8303190a4695a27e009e2e85920d1711c1b4b74b49c942056819c792d419c8d4b51b14d0d60d6318b743c43d013642642644e90609d51409f51c4710e16b236b494117f2364e8a515a8b90d01b49915aa3a329691a6a821429654c8543c793052b
private lemma k4_6_160 : ClosedState 0 238 (0x94018200000020000000000000000000, 0x68164920300004000000000000000000) := k 8 13 0x4849909691521a9b90728427446c13e3ea2a20e0d619e3aa8a4880ba8a91b4049d284404a904ece70471851513a5296621e56c46d07092a4202c85a4c9462d202f1b42caa61323bab62cd150a6ab62cc11aac80da8da9643821c7d28d0118415d4850721e09d8ce6d836843c6759c8706d14509f59c771cead8514671470671cebf9394853745440c8a9210454674dc485070309b6a1a8e14d1744848d4e52902ba2e8da0ee3e8a156443a0249828ea18174474dc8310720210e3b8b346c21c55a3225a454808468871dd0f274b510f087054d5d41d2110752c9305907713e5a8ab02c85d48416a2959556c598fe2751509d33cc1
private lemma k4_6_161 : ClosedState 0 238 (0x94018000000020000000000000000000, 0x68164b20300004000000000000000000) := k 9 21 0x1172743651b0a12cc14222a5aa8221a28e405734b40fa04f3649d1425583649d2dc1672ac4046724c4042845a9562a5591e426236499a1e39c25a39d2922ab3859c9352c870a114a09a92924c41a9611a0e22dc83079143232b48a65081b459294ab0809060428494c490906878989ce548978266308074218c2368fa202c582023e8c2ca811a3081f952a18a151445480b3e4382329492627246414c2d87f52d011e4b556c25e808b39434b4b30ab0ab4e46ca0e8d84388301e53324c4a5192aa5a8a904994207105fd0f4cc832841128794a5589490f22e548a5821d291e422e879152524e96aa184985a8a92444b4752cc2d49983ca1e1554542ad3b0631494bd0f59ca740c29421a41ca1043881b5a33897907404a52ac09fa5249a3214e12d24d4300c55b554a192228627e8c8c28a9072d4549b663828243c86a6613343cd95a42c4272545374bc2daa19374b44cc29c5b81481484f8b71657f1154bcb51569b8544a5afe1394cc588d92d52b4840d950c4dd151374e52f029d2f055afe58a6e0ab2c5434b456c126bf9394dd2112d03c86f4d41ad3936499a568784cc96a2a04993e9ba428b84b8579621374b44dcbaa428aa328185588792626a0b515695a5a51c4b5332c421c9584e543256a582c52b0b752cb502ac8726a1569ca864ad0f3642b68ca2a8d80f25a926040d2124cb513a8a88c962599820454928be3aae6079504a10264588ad4b48d02662f8f2969392852b035811c592c427a565584c825a86901234ad10d28414e0ea13b1d44e92e2ad374542341d4468f22451920e58808e9696223241ca12cc29cc736ccf
private lemma k4_6_162 : ClosedState 0 238 (0x94018000400100000000000000000000, 0x68164920100024000000000000000000) := k 8 14 0xa590720c46421ea789491511927410f175452243aa8641a060e64ccbb043d4320c2362b8ab41c20c1e48f13d14683a5228a10610f5dc172629c90d09c82e25e21aa59061d52910d4f49d0208391e44dc478fe03e8a51e41463c96a4984193abb80ee2ad371fc4e80e47908326e23c7f08311e11e3c84e483154755840105514611e23831e56d390e22a84f97f1e475046c8f5fc93165150928f209ea4a3c82523ca9abb82e1222961084649117492a8a44846cb38ce22a1e4b32ecd308303a9063c8a90a2a6220e2da5d5394f49d0a329cd5
private lemma k4_6_163 : ClosedState 0 238 (0x94018400000100000000000000000000, 0x68164920500024000000000000000000) := k 6 10 0x34c13d434d9093046c87a6a6c906818419a65b82a50331c16d0869195ac8333d2d081946099a2e5186e19e1020dd7f0c719e418a74b446d392740ea638d32a4b3
private lemma k4_6_164 : ClosedState 0 238 (0x94018008000100000000000000000000, 0x68164d20500024000000000000000000) := k 8 16 0x7c274871270428f26c8808791391ad2952c43c43c43c7908c9152362a83386b144564454a317da308d91ab695609319e3e96e2365aa0612724c0ba4ea3625a434515192ac549b608b0fe8a81622e8a34548ba4a16a14d0398ba28d751542728093d13d50403bad25059d1752d275151414353312d02e85f2741f43a84193a968b54548ca061260552c51528a0a603a8f20be4e8ba588a7a5e96a365984ecdb12d40c15953d3305049d4ccb3025a9ea9e56d3b15514f2aa23a5e81a2a03ca9e56d0343c22a43c2cc87a9e99a1a5384fc14e2d54149c869b646d07
private lemma k4_6_165 : ClosedState 0 238 (0x94018000000100000000000000000000, 0x68164d28500024000000000000000000) := k 9 17 0x49c083166a3a5614e99a5a010ac1ab64a54549c29aa3901092808ec1b424947551d2b29696a32008e59a9e16d54c32223ad25652b4b416a244b311e8ca8e8d824c94a2a28e8d8869b60ab10f5ad0d0878e68d80bd6b45c252bf89382b57f4b50d015cb501522a85f665272ad4b46c1ad0f20c4b42d4106a3a5a8d80db5ad474b50d12743c8f4ac29e9988b08d4348794e6c820e8094603c9061c846c52d4d174106b18da9481dc8790728c43a0206d23c50c834549307b20e01ec3d1dc3f90221ca303688152c932744b449c0912343e9b68d81e51b24e8ca0212210d0db4a48111a41817705cdb46c205194049d09f05bd8d30a2a8ea03591a2a8b5165152cc1124289d2464f440ca584986b50c831011292024e8a52ccb709f11b11b59c670939154f429e49d1b21a6d9665d9a608aa3241c7904b0ee14b20c3b8f24983d82990205f106968b251845c8f0a391e10653ab2011ea590634d1922a4090e12b20c256419021b4a340c13124ab29290830a6498a749c1034a4830ee8c9b60ee1332a69390d41c24e4e50723234cab03593325a869b622a0968f2bf96b4ad032bc08f28c8b08c90f22c55a0603a8b51e51936cb109e8b14b44a496a062624b533051a8a0d3274041ad25154d36cb549c2869389494612b1f4174751e428e4a5031a64ea5a8c81dc1d53b22e969290ac83d906969414cc1d42d45934d150d326616913c57828d3928aa0a4e2528ba0e1a60834b40aa9464ca5a3a8f206d895b6296869a322e93a86966085051a1e4646b2ac1469583b895a5256d1922a1668ba060518ba52ca19062ccd32dc08b4553b020224a2b8da939460414b49c84052d2722c8d605d2662dc2662a823882b5a5a20224a93a320a5a7a968bf8b58da99a2e20208e3688b43c834ac12d4ec5352b49c037a4a93823ace53d3b0bdae699a2a1a61734b5330b593a95a1a0de56c9992b45cb32eccf
private lemma k4_6_166 : ClosedState 0 238 (0x94018400000800000000000000000000, 0x68164920100124000000000000000000) := k 6 11 0x8c9322f48d4ac20e5e93d48cb3028c90a1e958968ad8a343c8ca4612b4b406ca46a783093910a95a4212b544a343c242ada3208743d01234bb
private lemma k4_6_167 : ClosedState 0 238 (0x94018000400800000000000000000000, 0x68164d20100124000000000000000000) := k 7 10 0x3c89d46456d0f4ec4542769092f43c09315d3b4650307907510f2323c8b54ec1ac464878f24582d487a664540872b487a669182743e85949388643a669595608b1f409a2c47927c12325c22c479ce5889d1d4b308708739c2a4792ecc1
private lemma k4_6_168 : ClosedState 0 238 (0x94018000000800000000000000000000, 0x68164d20500124000000000000000000) := k 9 16 0x18d23276aa94a13327ca796a07327c454116a7a464380d1b2e45a9e9184ec9c88695a4287829e4ad2323406b14618d232349909190e56a1a29a04f4634b5674ec87a0208d0ab2944b4428790998ada7e3caaa5aa2a0a525a55a1a0468911e442821c832529595b2d51936c121555471970850faaca1e015c8f104b11024b810a16d7f2729088709683ea9e24210a205595550f14d0a6a7656d154647913b12112116235a9e4b92610d3641414850721a9984ac3b10d087b46998a7a2a3188b48c04644753c9f5a40c616245ad20484084bd3525a87825a4086353d150d5032ac09a3c89109909a80baba90881919103232be962488fa053cada468a90739c29e9184b53b4cc971d426425c6b274b308b0ad4844b40334cc91a1e13f48d1921ce704384347327c5490a242528f25d9820f216a3188b14f02b54f4b53b0319569582c41dcb54ec0a35bd2d24205a2c56b0c15352b4644842c410e5a8c12040b722c2c4a35649dade0b528c58858a62bfa56256b3a1e27643c2320f29d93330458a9e8aa06025c452349908c91a5684b808a468b5a6e8aa5a08b0414ed03464b101f53749c21c3c81512352b5543548424c20d2b2b68c89989fa3281841833ace8a96a6d81b69d8b5a568c89385343ea568c893a0e04120c21a425a96667821a4052d21ea784e8b50104908f2a7a1e4653b0554b509ea2a09d4554f4b5332cc11920e5a8a920c0a324cada2a07d24c5aa329d886880a9e998454b554cdb12d14f4cc25a5584e52d53c2d5554bc1292d5552620beaaa5a82ad4f4b53300b6a3a9e96a7690808ab2a1a956978133104ab02c4ab564794b41ac2a48306ca7660cab4854f04c44c54f27649a42ada1e28e11a12156cb396a25a484c14ed1940cc7
private lemma k4_6_169 : ClosedState 0 238 (0x94018000004000000000000000000000, 0x68164920100924000000000000000000) := k 9 17 0x80843880a5a52d1b06f1560348734b49191a14d49c46c868b21b4ab1ac2dc8d81568d93952c6b12728c834ac0a390643a364fc04519c4cd272ac1b29382344b5734648da8e41843851d2d23419cab23d2b08d1192d4b336c41c023c4b204a32d52b040499a5a58d2b2ac244464809621371a420c2753729693921050d272564184a52d1dd192d412e4689594b4648095e6d825a0be47a9e9d853c2ac5aad696a5608e29e4782524b4b520c59a8616b484146b7a5a9593f4642d459a2e25687a0627610f0ab11a939460439212344e8c624e6d9060ab1b428c5923d2b0155192025a9665d99e13e06796a47926009a4856518c6b035a864789d4ac1fc4d48692210d1b448840c8d8da2456523cd900ce0846d2744fad20a5a6a5652b24683a665582d4104ab24c04892548c971ce9996259821c4e8d60589223588e23243c6f01643192223c6b2acbb3042bc10e35809a1166c8914ac6b16646851c15251a2e9584cd2313a599065d810e6c8489762cc832dcd50b31460911664cc8791920c4697609124299840d3324c1191ace715b2acbb304bd
private lemma k4_6_170 : ClosedState 0 238 (0x9401a000000000000000000000000000, 0x68164920104924000000000000000000) := k 8 15 0x1e44ed550a792b51d1b0485554540b699830a8e26626646c86a8e2388a84194721a95a4e9691a13b28e4684c81fd47234b546411ab3824e8d91927cbb1152b61432628d90720c9d0bb0bb112a382252527a25a50c11e4bc99ae650c5724ea3a2a24e8684e87f41ca5007d50d0113a4b92746c04a5434051b25c2364854723d072a4d305a4a893324e46a2a03b91a1f53b0794ad19029a2e88d56c24d2549c50c0eeb39734ec106a1a4e8a895869a4e495072d4cf
private lemma k4_6_171 : ClosedState 0 238 (0x94018080000000000000000000000000, 0x68166920104924000000000000000000) := k 7 12 0x2f8f22068a881a4246896846a4209291a9d97640d1912b2062664651509892d24c256969412751705705d92b49d190138b21514b52b0834cc81a2e22e8394608a8498f62c84d4cc1151349910728cd32322764ac1262654728234d7d23440c8ba5a9096a0d31194b48d0d312d4647910303528e96801256d3021a9469691a8b907274d5
private lemma k4_6_172 : ClosedState 0 238 (0x94018000000000000000000000000000, 0x681669a0104924000000000000000000) := k 9 17 0x6f0591e40b23c82b627a66a095600baad93a8aa66738236059117054796745d1d445c494bb2345588183785147b07b4ec931452fa4891a0455295d43527519056d6b45403f234091155254553b2ece72c41760b21f5172324984984d27413a0ba99a2a04e8f28ca3697812220d3323649825a8d93b24cbb484b50494124588bb53ca1a360ea8b90d4b4a905d93211b2ec1254f5074048d09ea0e3e8868948435072069e8d60990947927402e488ac82fe2c8411e44e4208c23a830859c790591847f1f408f1d44f8f244a2a1211e49d85309111e5797606f4bc1064886a2244e46252f1349d2f40ae24a17ce709f49c17a208591e47515124211b13c27c0ec831e5152241221344487b1744343f8418911743ca5e1151eca327443424a8da425d94a11e0a1a2a9d94620e1e41dd151fc1744cc202454355647903d86a5193a08f27c54826452a2a1328ca425d96a6982f87510d0915246b048d1b49420653d5b1074952124c13e4983a9020932d47d09702796a4f826448aba12e24525097132b68ea09a4ea5e15604955d2447d17a4981322455d1741263e97a3aa428a84649f09710739c51d1924424441ce712e4e84644b14715622a41ce72447d1470910be4540fa90a0e7382f92e3a9621a61192c479024422cb1454e704c8a9484d31d44649d2ecc102948d31c0f20fe3047d1125ea4605ba468190704d47946c1494bd1b4b491a664e8a381a646a8e90815291a6607923469a5a86821a26a7a4ac16b24a26a7a236b3a5a1512a423c518294468994855b48c8345c242a3a325d813323683919274d3404d5
private lemma k4_6_173 : ClosedState 0 238 (0x190018040004000000000000000000000, 0x6c164920100000000000000000000000) := k 9 17 0x4e434a5625219e06925442922a0a362fa11e047aca34823d8d27241a5616950d2f504282b2836c55aca32a52878ba829294aea42842c2452f5d4691128c807510642a8675806923ceb214529560478934e4812d40a68d20d23181aca490a40a56558418890e203a8c590a418971a420c8927c07f20c4b8d209f20c8918c0ab68cb494910c813ac2ac1d64189d89f15647a6e10a11e55a566da1e0594851a4af9561025a829a42a5213e03488963c9716a9480ea156b28d22a5810434e50f20c0a7594ab16a95a8685808a5594e01893ea68d2075a86538e225e4fc50c9faba0832be75ad23a8b54652d01dc3488927c5190600c63490aa395f4b4eb042c4fc0863a84bcdb302428d22a5750a729543028c5394a1435946936c59a6e0678d26da9e96822485049aae2523b88f36d0f25c0675a49fa5624ea482165a56521429c28257d652140c64294a388b49029684ac8516510a48836c19c9fa56b2810d65194694a4ab4343ac21c34a5a0979b61b63ad431668680d236d6525245d0d4dc04a8ea6da7e3ad1925c21a41d272321195d4038ad234819d692450d20eb28ca126244a52ad3d
private lemma k4_6_174 : ClosedState 0 238 (0x190018000004000000000000000000000, 0x6c164960100000000000000000000000) := k 8 14 0xe721e10f26c21a4f46b1469589a90f29d2d08d90b4b4b50879b206321c11b59c4d04691959c6720c52ca9842d4d236b38b38ce21a13520c8753c8f14d0ab4348c94e2cd2d02ce5384654d2829590a0874ac6d4b52536c284928b3020c37a9a4350f2ec1374e5252d4d5083828ca10094a328455922a0a7213f3ac256758bb43c83812a48ab20ab25446ca90eb2857509113f09546d754649ba4a5a82ccdb05d93608a0a69590a58828626c3b8da5885196a2dd0f040a622c452413d20cbb162b385794e9584b823d752141022a4a32d54342c0ba1248113509e0eb176b386648352c8113243823c51a561361dcb103b932083284a32d44acaf1b5194b42ec2ecd91252d4d5095ad221e6c824ea9a561354dc51d2b2165787596e2cd2d434cf
private lemma k4_6_175 : ClosedState 0 238 (0x190018400000100000000000000000000, 0x6c164920104000000000000000000000) := k 7 14 0x2752f504b71450fa5a8a591b046c775f420c51407a8a9274d477274b514303591b50c832dcd30498d613a21aa096e041d9d5049d2d41452751702768c9175149d49c0b22a84d5832ea1434cd591e402ba6654d7316b4ec794f51509e8f22d41365193d4553934c0f28a8494792d40b75cd2f12aa08454928951e4d346c13a5b8146a293a5aa56598878af04656d5541dc2053911b4649d2d50b
private lemma k4_6_176 : ClosedState 0 238 (0x190018000000100000000000000000000, 0x6c164d20104000000000000000000000) := k 9 15 0x214a74b50b09988f0a7a5e2d69594e96a1a049ceb4f40b22ea9e5381ed3d1361454ac51428a329151c442ad20e75341142890ac0845d455250d23421e9a828d2b14e9696a6c83589994356c54c1ad4320c0d61d53505b8d62c4552cc21e4ec8c8be23c1191e4810ab26c272ac95303707d28c7703725c59c4e5371fcb12cc044ad6998d62660f6589665b93a0d626e1454dc7725445c2457703a9360ada664d810293b3a9a8ba09ea668aa9a4e829822ab98a6a292a59859856c9b0db0be5993a5da1a2b612c3e89992743c2ea9fa321434d42be4d539135272be8fa167514a088b91b1452dac182d28dadaaca724ea2a05643126d7d0328f20a40ee27cb15f53915903c926031454b15b46d49423c52d43049a324543068a800a329b8b328c2329d824d7710f04987d1dd7753c9b93658a5a5a9a615226659826c650210671443790a558758428832ac8713f12d0bb1d64da665b839c1596620c0aa59b3205d05d0752c5752cc53a4e1360a0a86968e73ac24c55855d2d50c4bc1741dc3f39d5b2cd3302c55f4b51b4540530aaae6a187929c8da5a39c0e74f4bb02a9661714f53305506d26d2f3ac4b51b4541b60999d6a781dcdb50c794b4878a78ab16e4d82442e63ca5a999668694a1ce0ba8f24d87d1b42cc274eb04e9654651b4540a19362cc23a5e25e8c9d602e8874bca19362cd1b16712f26d0b4b422a5da6a5a98e24e04224a0bc1ec43b020c8134a08421a4a915e2cd4503b96e2bc1663d859a8629a9d9a611e8da2a15e2cc12d4ac5500da92a5642c831a6578b34348d12508f4542728a89ca4a2720eb09b8d314414aca9ca4a4d57d1f42164184088590612634d6721c4543ac29cb3a169584ec42d5729651c5d0fa8c9460f6146478772c52d2d4cf
private lemma k4_6_177 : ClosedState 0 238 (0x190018400000800000000000000000000, 0x6c164920104100000000000000000000) := k 6 9 0x14333441cb549c2d53305d11921e4682353f13b26a0832654d43c86a5612b43d332ec0b54c50f12b0184b54bd3f4650b
private lemma k4_6_178 : ClosedState 0 238 (0x190018000200800000000000000000000, 0x6c164d20104100000000000000000000) := k 5 9 0x21a10d22a9691a52829e5594a2d4c7029e9dace27a0794b49389d8469b62cace52a2a054aa653499434d9
private lemma k4_6_179 : ClosedState 0 238 (0x190018000000800000000000000000000, 0x6c164d20304100000000000000000000) := k 9 18 0x2bc4549512d20e20e5584a47d0214a31643ba5a029ecc9021853f24e928498590ee96a3214305745928c4aa6e1629d80ec1349d6708c92723559454eb0a30ce12b28c55a5a8596a1b21b601c53d50d2d2ac0388791d54321e4b84f52d13336cab43410d0c5430f20858f2969569294a05647924c27c10f1645d24c0a98ba49962a1a5a85849c214b3a162668a9627596a638a98b512e4348385a823441a8a9390d20e9589b83596117125a4dd3d4548384a8868b625a1ac1226ca1a25a8c96e21e214b106ca8a5aa565585453713b0b98caa095616226e5584e4792d53315514163ca985a846812ea99622d858926598a98ee9b816246a7a2a65454349c0d968c5902ada310cb3024d731122d9629da5a2522524ad451292564f52707310a03485b23455a8a2b228615d37454b316a9d89e8d1a8608aa681dc791770431a4b312731c9d03f07d10a3096a15f2522e84dd29276429629682cc584b54ec93464232232a692d1e41844651514f2861dc0864f8f2046aaa428791b22ca5a5a8338104a392927d2d02d93e8a96287825aa1894a6655855966052a5a5598e869d607503a8a54b48c92641c9709312d29450c9d2ac4a420e94a324f423227694aaa4f41260e61dd9743c0e2194afaaa1d61d624c79156baa32a1855a56969622520a090a5581643128d3b126014630a5ea2a1e13b214214498c22c519049824c51b2e3ba1e0428323c8554191851950c28d2b4b4b5011a419469595e8589689792d45413a21a455434b4971294642525582ad2f08d08696a2a03c8a34b48d1228c9660974bc07f6256927226e50c9705b2ad2d012e9b92b514eb0468ea07525c468ba09f8a624d4308d28c854b427a9b83ad6d0a1a763ac714b515464046a868c89c8794ad2d42cb100a6aa93d4ec8589b842a5a0e28aa324688a88a8282388a69411ed154cd3725caf36ccd
private lemma k4_6_180 : ClosedState 0 238 (0x190018008000000000000000000000000, 0x6c164920104900000000000000000000) := k 7 13 0x2907d554a094a2d4e70359ce27ab585aaa6b38db94750d150185432d42ac1ce4e9621566682452f2d5150529ce86a4e0528cd0cd5cd2d2ac0ee62cb481dc536052d0157294e74f49d013a861cc4b8b54b57302c45a9ce4eab68a90722e9985a86689392524d191190a499ab981dc8c8498890890411412a6bf820aca49b2e0f222ccf14c25d8b335434b51b
private lemma k4_6_181 : ClosedState 0 238 (0x190018400000000000000000000000000, 0x6c164928104900000000000000000000) := k 8 14 0x55117028d3d4ed151e40a34ed151172360b605b4ed150a29155cd1b27c049db91653b45ca310723ccd23415e8b82769393345c8d99a4a88d88da762362369d9571dc27a26d1705145147112a9ea2e06682638a2a998268a08cd5148aa365793a698348a3ad622c34c9513b0d35149d015b614ac91a1472353b256a299a8d84ed450d30cd2764bd1b2740f246cbb049ca34ecd32651546428c454cd06988aa2e464a31511172369c99a2082328a8234a3126ceb9222a2aadca722c834c1dd17127464a303aa3609f46d1902bc9f1268d933454cd18405934d5d0a3a8216d2ca9d92509289a1654146c19a2b25189b16c08d16426a7624a9995e6985cc5b2ed150698bb45483a6a1074cd551e409a3c81ecaf0af104a3264b5
private lemma k4_6_182 : ClosedState 0 238 (0x190018040000000000000000000000000, 0x6c164d28104900000000000000000000) := k 9 19 0x99824c6912e559390af012a1b91ab0a720ac8ee2d4af1330930af34c5aae6b092b50545009d17c3749c0ea29814a1e85914c6f0b50bba6633c535cc7705291a25c8950c15f28edc8b295a5a15e116b094305e4b9a76a29a60f22ea4a89b81d4711124e895916a29d60af0b995e08aa4a4e2ce50d3b0b39472bd2b5151b09309707516c498e21d6189154154db4ec1d6362cc8eaa291a028e318d0ad2a28e23a93a1d61740499d646b123096a96a3203b91aa985885cc770714f48d1569d8a18b594d23424c1632343cad69d8bda869ba322ce28c1fd3b0ab56c4b44b48103b8694b48d54d2f1371372d41dc55ca1a7612613a312b1a769ba3208cab65ac471430a094d4646911912e3ba7697859c8d14150c8c825c55444a8eb99674ec234295a30534771971fda310c14a4e8b51471472be468b561457ca3b32378a3850c971562945b2c5370771620c4b7e3f89ea8e9b8a3a8697a5a75809d5c57312d0930b112acfae204993a255712f66da6e4b80c2b98a619763ca98ee5a8a084b41d5c426eb897b14cab4cc173584ad96a0a1a822bd2717315929ab3a768c83ac57d3350d2d46c038a8a93a36012aa68424fae2998588514a8ab64dc0b11bc710bab594349c29a8ca3609ea4eb9a669d8a688115627a50c6f04e5a310c4f4a18de468224a313e03f86ea9814aaa3b9620fa0a64096a969a68a84ecd302bc3bae650d6b12e9984ba7211a11950cd30d34e434c4ba6625634d1b5140a0ae65aa662361552a2b9838a7a9d9a68aa2e03ad734cc9d12d04e92637825e2546f454949b69b80ee408ea0ea25a8a93a15e4a88b83ba4e489a612609d1c52d2ad0d0468974cc34d272320974f49c89c8d349c4a51b01a457a4e16133d3b46d195140af34d1b53507
private lemma k4_6_183 : ClosedState 0 238 (0x190018000000000000000000000000000, 0x6c164d68104900000000000000000000) := k 7 12 0xa521a046a762d896850d3d0212d6a9827a96ad69d8e21352d64e53b04e53d0753339c9d05449549c969521414cc15e8da722ba15e8a9170ba22a1fc7d4944553508d1830ba20e468ea1fc2344f8fa11708d0771d43fa2a9d8825180af5f4610fe8a817d4548d18525254b534c23496858515024a468b29585d841d834ac5b28c4a96a2c4cf
private lemma k4_6_184 : ClosedState 0 238 (0x890018000000800000000000000000000, 0x16c164920100000000000000000000000) := k 9 17 0x59254868948b113212a4654502548d276458235394ad3d0bd15a8699a0ea494112a29353348698e1392669290d03b03195a3484a8a7856a522c53527a9d89c97a66829e424350cd16ab892213b286bd85093d162dd9834e4c7056494a669290d0bd0692b4485330848d60e71a4ad4f42f45696266816a3389b4cc4199e95956048ad60ab1ac3daaa4a9310d505599a3553728293816a609560e72d53b494050aee16a6e8684249b94224a5a811623ce721a5e8b530449c5e89389099e304f116a6a806e4849521a2d4ab3352b08694a2d42544d422529162a2829455a6686811a3492205ead686a6602c91a2ac954e490a7a66825c5a84953b25486a662324352930406092a485551d448420c9597a31d3d355232cc16a928938b10b513348ca5014cab4cc9191900974c58f1d42ca7213f09f49c919421f4f12329e97a1234cc93a1a6380ad24c2ad3948c8ca4a608464909e203f2f424249cbd18e19a462e615a20887078a7a06a06155485484bd1820ba24a1e29e8ea639261213c44fc909254649b35430203ea7a9c9272f5230b188697a9184853f464a314d04aa7a435232325599a8582c49296a43409319c485352d414263a1a6780ad2ad270ad435370515274ed19334db
private lemma k4_6_185 : ClosedState 0 238 (0x890018000004000000000000000000000, 0x16c164920100800000000000000000000) := k 9 20 0x4644f842c0690ec9fa164995e23659a4208d3544944da1607f036d394dca123292828509434b302ac9316501bc579264cadaa0a360499b62cd1b46493842d750b30ea0415942169d9336b4ae9022453908148446c1b659d634e42bcc9a42a089d92112146d1900aa9c9b6b1a6e928499aa5a8509192c4cf08c8919065788c84dd292320ea121554a51629e87381f4e72753548ca30970832d42324b8b528c20c4799e6d810c99832a5212a2385352b17c9d0951095344a49989493311d354ec2440db38a9496233d350252238d22049d19e8690a010d2913a9aa367395609f09d2ad3d00fa3787f274ab08907d2ac975242361b69b92e2d47709f04093a33c8316a579666682c4b3046c5f4a423607642a52588cf2ac11b16d2aabca524982362aa2f9266d99e5a85589c9b61362cd330378710971e23b8e72cc1667385989f684ab048c8512655845860c6d8aa5d47702bb1a1222a92659836c7726d290358e72cc4da8e58855809523c932d491a821412768da328580be4996a07321413b46cdb24cab33d2509990925c4a410e24eb2a1612b1c49d2140a4a968590e36c932ad0d3040958c6918548ea1222a49342c3541e26a92627c1095249883f81e2958451ac1c48b25452a7a919466c812919252236266588246ba9625989492342d25304bd
private lemma k4_6_186 : ClosedState 0 238 (0x890018000000000000000000000000000, 0x16c164920104800000000000000000000) := k 8 14 0x4944688d98e2f40f1494a51252d41e25e84947d2d4d50bd0fa1aa2f49521a60a661252946a8bd09294a057a4a529a62f4212b0860d3321286816c650baa2812e5e8caa699a9491226a12330451809745d651942f448c45dad5a54526a66a1a0bd3553106085e9468682469990943446d19335290f123209c82d2441275ac6b1d4bd1aa69848d0d010691a32b192b49c2553921266849c9ca4663a7a4e85084c4a149c8c92108125604d1644892a24e6d84a8654852505089d3c45a85a8b22660a134c8da8e4ac7504251723269890a56419aa1091f404e8ee9e912254d316a0a49228d921464cd04f4a14ac1529b8419a62ad330d304e94295a128699e11a3c46981644b08d9332523f8948ee488918790918fe1dc91090909153246c59163aa7a1470654cc4b0fa6097a23212e1d41214dd551f48ca7a2324d436c699194f477334b1
private lemma k4_6_187 : ClosedState 0 238 (0x90018000404000000000000000000000, 0x96c164920100000000000000000000000) := k 8 14 0x1762469e82b24697642d2d2a412421ead97684822d4306b045a924f49529c4f49882a823497a524c4850a59063f8d69584dc370538ab1ac1275fd2912d5bd431292124b52b48ca309982f88753d2308d15612320c5345b92d246558e71ac21243c831752b2ec4b473828c5ba6e3b84b57f29a24e1474ac9393e24655a8612d246bf94d045d6b51ca31569b90610f39c4dc9f8c8871112a493148c9389e81a42c91a224d54b4a73ac48c08d12e51832956a1a5a859b202442148f52c6b010f57c850feb394e09152c8f21cab05997624c23c3b9b2468558b325cc1
private lemma k4_6_188 : ClosedState 0 238 (0x90018000084000000000000000000000, 0x96c164920500000000000000000000000) := k 7 14 0x21c174439422aceb1332cc0a90f424a7e0d624c9d0510470ca35825653a7e459b225c0b29691901162c89e8c66c8a7a5a53a4619e05f18c9d12a1b21411a46312a0214cc4ca8648ca70b58cf1fc2444594e41a565589184e824533093a66759265584484245524c972cccd026cd9033c6b26c973acd50418eb017d4f48c2ad3329c1855fc1324187f1169e84c5234bc6b0418a14d45d4acd912b33cbb
private lemma k4_6_189 : ClosedState 0 238 (0x90018001004000000000000000000000, 0x96c164920580000000000000000000000) := k 8 14 0x6b2152b04f8cf4dc26e99a566d8594650858cf5f529053a6a0fe274651350d52d10b14e09b1ac5384a0d611e5d88584390222ca708f33d29038aca0e24d84bc8713e22ca7274850db10e0b98daad96509b94b43c335232169491e063334a7066a6659926135252488048cf10b13736c6716721c9b09390a116a191e26625e4394e6c9560cd29c14b4dc87a5a24a2142ac10ccf12d2524e936999b604d8a74b49fa86858125154db4cc36c848558934cc9d2cc971330771764ad0f24e11723c4da922920ee388494b4156aa850d0b0bb52c8713309b42d2f4a48d
private lemma k4_6_190 : ClosedState 0 238 (0x90018040004000000000000000000000, 0x96c164921580000000000000000000000) := k 9 17 0x4a5331dcdb03ad370518499cb1d54342c0b35a4a5a8e95a5a0969b6baa4e10b29c4dca30890ae59a4612d0a733c25a4f8cf364eb00b08869a92d1a4449b24f84dca333cdb43c8307312927413ab48ca08e1d626a9194e33d490c9a860858c6398389165384a46d1464781fd372cc930b58fe12d36c91822d2d2460951a4116338e220836c6713ec9a860a18c69382752711c18343d670a1a7a938ce959060e60d216436c288715a44505908b1c44a56519449c2ea91a7a2aa9a92a5389481a4831169581fd273ac8f364594968949350870760ce0ce4cc430531cc9f14925410e948b23484b5650b4a6a6c8e214349c9f9225386c864c36c8593e28d291a44890609310f2464ac691229484a4653648f214ab04fd3d26613321e969193ac4ccdb21653842d2d252147232858859b64f827c0aa0c52d2123aaae5188592910948c8c828c75a4625a85842c99a5a6db2e12f36c4650b51ca7094a4636c8f50c28c09933c518ee9691904183ba6694812928ec8aca1a95a4a4a6a348498ab1c404183ea393d5a44cd492652d10f1d62551936c2fe20d3348d3707525209b8d20fa5593a34609e9375c4a4a5a45d9f24d332125992e0d64dc29c10aa18969066c9560594b409222d2325602cafe388694b53d04ca5a1462564f8ab4f49d13d26e14e4f4b2a5a13d29d23021eb0a6a4b49f4acd93ace7
private lemma k4_6_191 : ClosedState 0 238 (0x90018000004000000000000000000000, 0x96c164961580000000000000000000000) := k 8 14 0x142a1a5a9b8848518a3820ca35949d0a12a52d4ac09b28d2d11a25a02936c549424ea6608d4ac4acab89705d13d58c8b846841afe95a5a0ba2553306b0319362324991a9f9d62662ae0ac92b215252ea5088d4b4db2165782bd2b057a5642d67006d2b23a8ba508ab4b48ca7a040a5a04286d4952d15250a5651821ea793612d106358358c609e8d641a6a0631ac4795621e678949470835548d4ac0e2264450912aa1329e85d01654f48c9990e3281554bc6b23412f53d232664390a539b209794f11e4aca121e099ad6958a488d0de40811c2caa3a4a959424284952b1b52d01c42caaa0e2264ab08591e50a5a11e879b26d821c4984888f1b224d2323241806e968914f412729d3d075a9e4ad2d12d43cd905d24c8d354bb
private lemma k4_6_192 : ClosedState 0 238 (0x90218000000000000000000000000000, 0x96c164920104000000000000000000000) := k 7 13 0x518992324680c25641e4890ca46809f1d5151e4a14b4bd045c971464f96e13a2441264e89120c27406f35489041a7a17aa194f2753302f52d232bb83c83ca8e554751152453725c4cc1e429c834dcab33422a58d2d0a11155cd5705d8ba4b408302b9265da7a73ab60334754b54750d2708a94209d2e616320d5f22e9ea5a9998e1272340f296849d2d234a50274934dc4cc939561228c99a6d815128299a5a468245332acc1
private lemma k4_6_193 : ClosedState 0 238 (0x200000090018000000000000000000000000000, 0x96c364920104000000000000000000000) := k 9 15 0x24c0b498e9ea2a514a108b845d772f4cd093115334db060a4e0669824892619a5e95611533c5e9429b83c89d0358ea1265b85197a6a84ac5d0790791d42a9461155c4d88c197528c9d33c13a5d9b60c760c0f42a83a9520790fe5d8bd354544a091731d3d0505732866384f982978a39410962ec679b64682341fc653040ca6083348913ab58d628e09f274cd17a3a88a863a7a4192e09d57c9a8274234a131c0651c49593a6690601fc974bcc10409826693e55a5a0cd65428d8b0578a12945e88d58c0d6aa8a793e0d60a11acadaaa05592e3c84a8aa17a6693e4483588b8979175c41ed6327c1425cd1726eaa8ea8a856c6b11709526ab19222b636c26a9395603d982294db0349822f4ab58c25a49cdb0c117a55ae24f93a15b58c56c285551d4cf127097836d2d24aab8aeb994f2ecd30770770bb0eebf8668710d31aace97a0bb27431c915253d02bc8d1429786a824c4a99a15263ac641ac21260710de469762dc176b585da5e0418a12ed3d1e42eca331c27424cab0890aaab6498b193a4199a09713a2ec9130573053955334142b18494c762c9117f03d98e2f5a707b05094e1685383b8c71ec35ac648ab60c75d431c6240bd9b09d5252d17a97976a7819ab19220cd20c6f4dd23
private lemma k4_6_194 : ClosedState 0 238 (0x90018000000000000000000000000000, 0x20000096c364920104000000000000000000000) := k 9 13 0xc10cd142ad860a6e05499e50817aa394e33d191ce9582d20d6b9a7a4e8cf09d19e09d19e668c1142ad9b6023c20b1aad976a99a626e0ba93a4a4cd01ed732740fe668c758c914f44f41ce2ea624c71aa9e817a354d34f46b039cc71aa9e8f2ad9769180550ea9b91a50824e45c27976a99a609d08350434c6a86a8c11ac39c4f4bd5b02c6498bd20ccd4a523014551cbb2852b05da4e699b68482344199e2ec4a49392f50c53c182a7a8e0cd51c334679069b9270a3a5254c19a305290a133d3701024b8ab3346093a97a866d84243054729c0b646811a0474256b51ca136c28e469825d81d48d02650915406f62545274a10ac8f202a8751e4a128cd519a67a562d60a199a10650cc729c1422954f0195872a4469aa34cbb4f40ea14a9ea9e94a469680b6cf9120970de35ac60d622e4dd551d414216c7513a4f89b89782da6eaa84bc9baaa3a817c17ce74bc8b976a98ad83b8a191a2552f14312208d28aa189124d37055a862b613aa1a5e15611924c28e4ea5aa184baa69b99a2862ec6994a6d8624112584a5035255573341ac4dc126ad8fe124cd58c26e668398a1028d252942863797a6989e8bd10217ab099aaa8ea26a14e978cd02d0c12746682948d19aaa98e48815ea0a5e0a29ce698c74f449c12f2846a8ba638c15cc05d53d175a361c4bd5753cbb48d15
private theorem closed_4_6 : ClosedState 0 238 (0x90018000000000000000000000000000, 0x68064000000000000000000000000000) :=
  (br 92 (br 82 (br 104 k4_6_0 (br 96 k4_6_1 (br 101 k4_6_2 (br 109 k4_6_3 k4_6_4)))) (br 86 (br 104 k4_6_5 (br 106 k4_6_6 (br 107 k4_6_7 (br 96 k4_6_8 k4_6_9)))) (br 90 (br 116 k4_6_10 (br 131 k4_6_11 (br 104 k4_6_12 (br 128 k4_6_13 k4_6_14)))) (br 94 (br 104 k4_6_15 (br 106 k4_6_16 (br 101 k4_6_17 k4_6_18))) (br 106 (br 84 k4_6_19 (br 96 k4_6_20 k4_6_21)) (br 122 (br 74 k4_6_22 (br 58 (br 80 k4_6_23 (br 65 k4_6_24 k4_6_25)) (br 66 k4_6_26 k4_6_27))) (br 134 (br 74 k4_6_28 (br 78 (br 138 k4_6_29 k4_6_30) k4_6_31)) (br 74 k4_6_32 k4_6_33)))))))) (br 101 (br 70 (br 74 k4_6_34 (br 82 (br 86 k4_6_35 (br 102 k4_6_36 (br 134 k4_6_37 (br 138 k4_6_38 k4_6_39)))) (br 86 (br 122 k4_6_40 k4_6_41) (br 94 (br 83 k4_6_42 (br 88 k4_6_43 (br 93 k4_6_44 (br 133 k4_6_45 (br 138 k4_6_46 (br 73 (br 31 k4_6_47 k4_6_48) k4_6_49)))))) (br 122 (br 84 k4_6_50 k4_6_51) (br 102 (br 116 k4_6_52 (br 149 k4_6_53 k4_6_54)) k4_6_55)))))) (br 74 (br 94 k4_6_56 (br 102 k4_6_57 (br 122 k4_6_58 k4_6_59))) (br 82 (br 65 (br 108 k4_6_60 (br 93 k4_6_61 k4_6_62)) (br 80 k4_6_63 (br 85 (br 108 k4_6_64 (br 83 k4_6_65 (br 73 (br 138 k4_6_66 (br 128 k4_6_67 (br 148 (br 31 k4_6_68 (br 196 k4_6_69 k4_6_70)) k4_6_71))) k4_6_72))) (br 105 k4_6_73 (br 115 (br 55 k4_6_74 k4_6_75) k4_6_76))))) (br 86 (br 122 k4_6_77 (br 94 k4_6_78 (br 102 k4_6_79 (br 134 k4_6_80 (br 146 k4_6_81 k4_6_82))))) (br 94 (br 83 k4_6_83 (br 88 (br 102 k4_6_84 (br 122 k4_6_85 (br 138 k4_6_86 k4_6_87))) (br 93 k4_6_88 (br 133 k4_6_89 (br 138 k4_6_90 k4_6_91))))) (br 102 (br 96 k4_6_92 (br 84 k4_6_93 (br 88 k4_6_94 k4_6_95))) (br 58 k4_6_96 (br 62 k4_6_97 k4_6_98)))))))) (br 104 (br 90 (br 106 k4_6_99 (br 102 k4_6_100 (br 138 k4_6_101 (br 146 k4_6_102 k4_6_103)))) (br 146 (br 132 k4_6_104 k4_6_105) (br 94 (br 122 k4_6_106 (br 138 k4_6_107 k4_6_108)) (br 102 (br 88 k4_6_109 (br 99 k4_6_110 k4_6_111)) (br 106 k4_6_112 (br 138 (br 74 k4_6_113 (br 82 k4_6_114 (br 78 k4_6_115 k4_6_116))) (br 122 k4_6_117 k4_6_118))))))) (br 107 (br 89 (br 99 k4_6_119 (br 91 k4_6_120 (br 93 (br 83 k4_6_121 (br 55 k4_6_122 k4_6_123)) (br 105 k4_6_124 k4_6_125)))) (br 96 (br 93 k4_6_126 k4_6_127) (br 99 (br 129 k4_6_128 (br 133 k4_6_129 k4_6_130)) (br 91 (br 129 k4_6_131 (br 105 k4_6_132 k4_6_133)) (br 93 (br 105 k4_6_134 (br 133 k4_6_135 (br 145 (br 140 k4_6_136 k4_6_137) k4_6_138))) (br 85 (br 105 k4_6_139 k4_6_140) (br 105 (br 73 k4_6_141 k4_6_142) (br 129 k4_6_143 k4_6_144)))))))) (br 116 (br 109 k4_6_145 (br 103 k4_6_146 (br 96 (br 74 k4_6_147 (br 71 k4_6_148 (br 77 k4_6_149 k4_6_150))) (br 102 (br 71 k4_6_151 (br 74 k4_6_152 (br 68 k4_6_153 (br 83 k4_6_154 k4_6_155)))) k4_6_156)))) (br 122 (br 74 (br 94 k4_6_157 k4_6_158) (br 77 (br 93 k4_6_159 (br 105 k4_6_160 k4_6_161)) (br 80 (br 94 k4_6_162 (br 106 k4_6_163 (br 99 k4_6_164 k4_6_165))) (br 83 (br 106 k4_6_166 (br 94 k4_6_167 k4_6_168)) (br 86 k4_6_169 (br 109 k4_6_170 (br 103 k4_6_171 k4_6_172))))))) (br 128 (br 86 (br 102 k4_6_173 k4_6_174) (br 80 (br 106 k4_6_175 k4_6_176) (br 83 (br 106 k4_6_177 (br 93 k4_6_178 k4_6_179)) (br 99 k4_6_180 (br 106 k4_6_181 (br 102 k4_6_182 k4_6_183)))))) (br 131 (br 83 k4_6_184 (br 86 k4_6_185 k4_6_186)) (br 86 (br 94 k4_6_187 (br 91 k4_6_188 (br 96 k4_6_189 (br 102 k4_6_190 k4_6_191)))) (br 117 k4_6_192 (br 153 k4_6_193 k4_6_194)))))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1.H1 := by
  intro c hcent havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  refine use_word [(114, false), (123, false), (110, false), (127, true), (111, true), (126, false), (112, true), (125, false), (113, false), (124, true)] closed_4_6 (by decide +kernel) (by decide +kernel) havoid ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl)]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H3_R1_H1.result
