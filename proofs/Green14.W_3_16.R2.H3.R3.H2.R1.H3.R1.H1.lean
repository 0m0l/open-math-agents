import OMAReductions.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

/-!
Lane-parallel unit propagation branching certificates (`reject3`) for
`Green14.W_3_16.R2.H3.R3.H2.R1.H3.R1.H1` (central index `i = 5`, words `[4, 6, 9, 11, 12]`).
-/

namespace OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H1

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

private lemma k5_4_0 : ClosedState 0 238 (0x8010d8010100000000000000000000000000, 0x240ec000000000000000000000000000) := k 6 11 0x16e4ac0bf4953948c2465e89b96a2860b148cb1a7211a9e85ea925f84952316a6385a82862fc8d16aac917554b33ac2aa9585f45555f4e52312f2d4bb
private lemma k5_4_1 : ClosedState 0 238 (0x40010d8010100000000000000000000000000, 0x8000240ec000000000000000000000000000) := k 8 14 0x46a56aa81335c5b504d90a2dc06736d3306da661d631dd71dc678ea0e56504f04190a6d8bb2c5552d413955c2c656d3528ebf8588b52353304a96216246a7605ea8642d2f04da8a58d3b0850b89622849716e99ae61392668593b57cd305e97e31c0e24685a97e2dcb305897e1642cc097234b34e4750bd276489a6011e2a942aaa7209590a2f57351408d29d634ecbb011aae8ad2c425611a58aaac6a7285a4604997e57825cbf1ae5980460b23b8d72141d48f2f41452723a97a50826c6703d85093e3b90a142468a292a58807a1dc7b11e4696612607e3a96a69810aaab02147565a11a109560417a48ab2448598bf4f42cc613ad37
private lemma k5_4_2 : ClosedState 0 238 (0x10d8010100000000000000000000000000, 0x48000240ec000000000000000000000000000) := k 7 14 0x1492346aaaa5d8b509c9495550b026caf2c45a85141858320c20c10a5088d5149c82847b0bf90623517525532ec2ec2ec5faca0af36c2aaa99762fd3942d0f04aada195153604af276aa82f4af02346aae62f5790b1122aa9612ec17a5d8b72cd4505895e0a15a4aa8aa8af5e4bb1430c7976579669aa4604f8b52ed4b49d2b
private lemma k5_4_3 : ClosedState 0 238 (0x8400d8010100000000000000000000000000, 0x10240ec000000000000000000000000000) := k 7 12 0x166498eb0931660b9554eb13909aabe4ed51195276a589a93d54cbb48c286598eb016640a72638b702729aac25543513527a4e89797a5da465084f8aa850d5523c276aa8544914dcaf0b989f1d4c73ac10429ab48919555453b0814d4bb09b26a5b96a058cbd126aa8ea09956c9115127219a9e97626a1ec57d5b0b5091a964b9262724d8af866a7a4e4bb44c26e4e55f26a0fa2549907526e07148ca6a725e89a93e7580cda26a994d2ed3546cbf
private lemma k5_4_4 : ClosedState 0 238 (0x40400d8010100040000000000000000000000, 0x8010240ec000000000000000000000000000) := k 8 14 0xbf06991eae8a78aba764fd550b1b3202cd6324c51c9f5cc1dd5b63456c2fd576941d421645d476bc07eb3821d470858623a9422ceabb4a18d15b6b47567581027d7328409315c24c7719e41aae28e17eab95ebe8858bb024c675cc1309b09f28427c26d4309f93eb390a23d4714725d651710c70933ac6dbae1812bc01f6e4d287eab819c9358d7f08508512abe8498ea67aaaa08aa8b1a8e57c9385cd630af5bc05d5cc07d5724e4182aebfafa4f8751e5410db4fd61
private lemma k5_4_5 : ClosedState 0 238 (0x40400d8010100000000000000000000000000, 0x8010240ec000040000000000000000000000) := k 8 11 0x48c971a627e0b14fcd326e508b90a12be27e14e56d4505bafeaaa4605087734c679629ba7227657c12f5fc1f2ec5b856ca709fa722729da2691ae212e2864c807cbb2854109117204d92628e4c97e284af05c9d636c970b10b102eafec09421629d9a64a8919270ae96334c3ac974dc22669a7e30215748d7d137246b0869850d0b2be9baca0b296f2faeb8ee0d345c85860db948d7f555390bb12e09b2142464d8598f258827e2e8671dca134c1575fd2327249cbf5c4bd
private lemma k5_4_6 : ClosedState 0 238 (0x400d8010100000000000000000000000000, 0x48010240ec000000000000000000000000000) := k 8 14 0xb3016c4d8ae698b90a12cd2f0a596a13e1612d4588a65f8a185aaa21221761512965a89d20d4164425c5f45113f2d56121453c4fc770a59b150d6903283e2b63b89f93954d61016a33a86b482d23da864fd9f5e4163504b2a9e176a982ed0f26e136a1849aa6176a3ac208b33aa1941645812841623d82c4d8a8664c1762d47b09d1c59127ab49394ec13b29c58a722c61262cc9718e03f24ccd2fc07a4989c94127a509670bd2ccbb05da7250467c19a41a724fd5717a5b8a89410bd2ec2824eca117a9c9a69182d53b46d13
private lemma k5_4_7 : ClosedState 0 238 (0x4008000d8010100000000000000000000000000, 0x410240ec000000000000000000000000000) := k 7 12 0x2ccb7053aa25da46059a722dc554554a9aae5da465086bd5b0599d62ed93059ac650d572660bb5542cd43059882176ad82c65397689aa24cd231511632cd372d41628d82447b236598298b13ac04529c0796d49915324d9501a47b5bc0f41dcb56742ed615e5510a88aa4c55748c3ac59875a7217613e75aaeaa87588984c9d6a89274dcbf
private lemma k5_4_8 : ClosedState 0 238 (0x4000000d8010100000000000000000000000000, 0x8410240ec000000000000000000000000000) := k 8 14 0x831664ec0fa5fa9224615e142428b5505250274b30b52fcbb018a4656a620cd2ec5a85b826c690a3926354af2fc27416e2fd8f2bc0b3275632d2c0942a0a561a605049f2d45b9a69992b02fcb54ac9292609b272a582d49709ca8252cd31ae9984e5414942bea0854d23029c85505254e409a56941024d1b24632af2a58296698d75fd33604a108d93326e5081a4cd05089f5bcafa364c49297e26669a9204dcb533c6b9260d394e919761392c414cbb34d3b44c0bb48c1365fa3698813658826c832d4db0a48274ad052c9d132c89aa418bf16aa98b08c0ace0a990a2d5812849da465da56048c872d4c7034a964fcb70a12fc06b1a450a9228210a285612f20288f6508bf5252b13b4c427650a465d82ed3b04d96a2dd3313b48cd344d0f
private lemma k5_4_9 : ClosedState 0 238 (0x40000000d8010100000000000000000000000000, 0x4000410240ec000000000000000000000000000) := k 8 13 0x11a0469765fa6217e2e4166698a123456a4a1372cc272498d508d2ec1271d493334bf4ac17631c9304c84e52b354bf12531c0eb20c50a624ad732bd230ad2620d319e59850a56b280bf1e573654c292a14248c09924cbf2ec4e9aa0b916e698272c292227217ec4959524ae97523456a4a8986992305c8b734c7581662fc91564ba84fc9ca26a491a2b52515116615b2765d8b720c2ec5b84ecbb16e9194215e09111a668244af354bb2fd2b0509232cce945c12f13325cb33ac0aa44cb71512ec2b4554a1a724cca109c94e0554a7355512965d89c8bb2cc8d48c48c09954ca6a961555449ca465d8a58a592e14d15157c9191a5d827c753351314d12512a04aaa249db5172b392b234eb2fd1f
private lemma k5_4_10 : ClosedState 0 238 (0x42000d8010100000000000000000000000000, 0x44000410240ec000000000000000000000000000) := k 7 15 0x16650d4527609891a2f5451470a19225984c48d2ed5f2fc17e0552cd8123434ab89752d41425d8a382ae24ae25b455d751472bc9309733cb503d0a79476643100c4a12cc1422a97ec091a2558d1812c21660b7254af0c091a5d844c85b26093276b19572ec0c79262eac29396ac689a041b0224416e489424289522541
private lemma k5_4_11 : ClosedState 0 238 (0x48000d8010100000000000000000000000000, 0x44002410240ec000000000000000000000000000) := k 6 11 0x137097aaa15e9b9d644c2aa0972cc234bb2c42ecab8132b8aae55475635230eb4dd390ac84dcb52bceb1ae99927
private lemma k5_4_12 : ClosedState 0 238 (0x40200d8010100000000000000000000000000, 0x4400a410240ec000000000000000000000000000) := k 7 13 0xa1813e25d4729e9993f27605eae24b8b702347317650895132ab82f4975741224ba7eaf9a627614303b932ab8698bb4ecb11576353905c459122698c74fd2303a97d284142264bb0a12dc8512a0508ae1425d84296a2161dc13e16975234750b32258d05090ab2aae06990a5b8b54fd41
private lemma k5_4_13 : ClosedState 0 238 (0x40020d8010100000000000000000000000000, 0x4400a610240ec000000000000000000000000000) := k 8 14 0x26e2624dc8d0a3a6e13b55531050c9896233d555c4b509d8979372f45fcb127c2349934c9182766b8af166a081062cd4325eb889d8cfacaa096a1552829786ba760b117a4f85a9669b9a611a4dca1a46ab8578234bb0752ae59a8215e015541292c0942468458af2f4bf050abe055098ac25b58508517aae9620479425eaca9b93b34c28428541031d8f256aa859aae50cb10b7ab605f85f8eac795eaa863aaec6a469c8166509d61372cc14f07756485554db0af33cb50aca6e0b51722ba3b8d74dc9305ad391dc5e8b52ccd34cc0a391a5da82041abe51d412d40a12ec0af51cac8de5a85792aa09372fd27
private lemma k5_4_14 : ClosedState 0 238 (0x40000d8010100000000000000000000000000, 0x4400a630240ec000000000000000000000000000) := k 7 13 0x11a2ae5f8b748c12728aa0a5615b0aa8ea5648d17aa28514aaa563065fa729197612b2ae4fd4113f09383a89f126b296a05d94e2cc448ea46a825082ed2b48ceb0a091a214215a112315532e51d81091966b791227658848cb118114502ab02655552c4c691a25442a721412865ccb31232fd571434fcd3
private lemma k5_4_15 : ClosedState 0 238 (0x1000020d8010100000000000000000000000000, 0x44040410240ec000000000000000000000000000) := k 7 12 0x14b0b111abe84ac7955453c4f850cb517ea58504bb48c16aa8a560a096aaea4e0c70b524618e2ec1914b266de8a60b531c6b8cebfa264980f61165fa4646d5b075a4643d37012a9caa65f8db4ac26e4cd2324e09baba9192723c2cd1b0db4bd732bc2860ad1d57546c958bc89912a5f8b694208544cd35241ae69863a8610a1762b4b5142898a7a36087aa24e4bb4ad3b
private lemma k5_4_16 : ClosedState 0 238 (0x1008000d8010100000000000000000000000000, 0x44040430240ec000000000000000000000000000) := k 7 12 0x17e09f0412ed4b26e5a817625cd552c0932dc638544412ed4b2d42b65d81326a817d5f2d4bb52c0a892689842976a5a724cd230eb1ae9bafa09c98e16a5fa464ac48c25c4cca896a5785a9662b248c2b23a92b2344f97e7584ac8d13b1516552304baa2151276d08825a976aa80951a54b53412e2ec7591a2555f00ca899762b54b0266cc9267581d4eb2cd552d575
private lemma k5_4_17 : ClosedState 0 238 (0x1000000d8010100000000000000000000000000, 0x44048430240ec000000000000000000000000000) := k 8 16 0x2ed452eacc8598249760c6851655734ac0654934ac8f2ec1762dc932764da965a8a68264142bc832a994d2ec296bf85aa562ed4109908d2855f2fc15e050af20c97e282514b32ed230b6891ac259c9b1760d509d5d4b517e17625c35454ca689d0442de8daf25a8a152c91819d4b4dc9316d0b529a428918509762742965d85b8a59232ec56afe18552d472d4930a105aa9a429a61410ad5fcb52cd5709191b31c2d42d4c71ae498ae8634a3a9648cb51425d8172a690a1765a9a69d80ca5c8b734c2dc5f92a0698c24aaea3554944c28e0bf1d57552431d3b0af05a8b952c5148531c5649d99e282564bf46c13a8d82751b12f4ac46c4bd2b60c8309dab613b56c9b0af2769585097e91805ab1e1790a10a2daba0d2285752fa8997609d05893e9ba762fa0ee284b5026cb55748544c17eaba466989d812e12e5a8bb5cc834bc4ad1b36d0f
private lemma k5_4_18 : ClosedState 0 238 (0xd8010100000000000000000000000000, 0x45040410240ec000000000000000000000000000) := k 8 14 0x3a4d72461622760289062fd6501ed6f525450b7ab617ea4aaaa982c54518f355232ed2b02cca1a4649ce90244509aa33423c952bc2a687860c2716f4bd5510f2aa6a97610f2ecd706f0b12142ec589426da568589194905799a2dc11a02ba92a9906878b695548c354bf2ec1452ed233ad2b45c1660a994143c5faca5d8cd4ac2ec25c5f8d32540d36142142dc9520d5706a8565eafa02ec8d614855752315b0d76a427c1623b9420ea276b891725c25c5b99ab082f53713b43d491aa99a26023caa92e599d616614b2ed1702c42cccc967235552caaf94d3ac12ea5a265f82556109d05d8eb09c850eb255850ad97e31c2542b825cbd162578c73ac31e2bd5b2ed5548d1f
private lemma k5_4_19 : ClosedState 0 238 (0x8000d8010800000000000000000000000000, 0x240ec100000000000000000000000000) := k 7 11 0x4a84ea5a0890892b4970302b58d64b8a92e416c11a174972f41acc14dd3304b97a1b229625a6c8a92f45ca5655825284838873045a92aa97e2d652c11a29e4c97ea99354b52b2ec5ac02731c4f4b95ac8b1490a492e4c4b94cc4e450c56d594942a42a44b96627a2429a89893d494bb57c15329a2a69eaf24ca965f817a4b8bf24c29a4549997a2fcab4dd13
private lemma k5_4_20 : ClosedState 0 238 (0x10d8010800000000000000000000000000, 0x8000240ec100000000000000000000000000) := k 8 16 0x5e810a448ad42c6acbf4b4060b0a858509a64aa521a690810208b4b50b234204ab2b45144e885039a8e08ea9a5a012aca1022ad5504caa6a490a02969caca4084f5249d0a298d5548d43c2352928427255855a820ad2ec54a1602b92a0fa2553d284254ad4a44b5212fc25e0399424e82850f2ed0b5245697a0ad1bc4d44a97e60a560a1018577525634d402352b2ec4d284afa1614728c42ca109c8a12f417a4cca142d5f34c2142fc638fa14f4bc50cc704ac5742cbf1472aa4f42ea685491d48d10a50842cbf024d474acbb2b40aba8a428d08ea0592156519403d60475284bd4b40fa254d30ad09913925a2b9425f812c30a160ba13e1663281d4532850b059936a19a61612ba859525e842c2ccd32f4c14dd25
private lemma k5_4_21 : ClosedState 0 238 (0x400d8010800000000000000000000000000, 0x8010240ec100000000000000000000000000) := k 8 13 0x14327ea093d2840a09269e97e4fc34d3b4841552e49ea2636c1f429e5c93d42c6da5e1a6286544a78d32e52913d4d53703898e2a457c5849ea2613d29427685913234bb2840558fab297210a12a4587d28425ea189ca7644cbd13d05e8b928489a1616544d3f04591a0bb53ca5065142184ab07728d3b57c1812cc559421754ecc1504d304a4bd26c2f45ca7627233c29e698a92f4514574973045ca161826da6e0a0af658c19c4b95f282a182a5392ba9ba16216504af8a095f51d132fd25
private lemma k5_4_22 : ClosedState 0 238 (0xa0d8010800000000000000000000000000, 0x8410240ec100000000000000000000000000) := k 7 10 0x4ec2ac4eca4912284c7172988568b1aca13a5cc2f460aea4a94509992a2e64ecbb0b9a7652cc717e98853d8514f04994ebe95d2942fd654dd2913b1510a699825c4e94e1265c8bf4dd2d00e6b5976365490a79261822a53302ed4915a5e8e69481422ac8b1526c822cad13a2a4bd1769c86c824ca92e424cbb4c52b
private lemma k5_4_23 : ClosedState 0 238 (0x200020d8010800000000000000000000000000, 0x8490240ec100000000000000000000000000) := k 7 11 0x54824a17c53b0e12637a5a5d82752d2e45041534c4a90a92f42a6c3853ae65da5a4689986ca6e0528a9265412ec5c95609e1395249113922c27250814259ad69682d80de2a91a50a825d8b784da6e48454ca6a5a54892941304bf
private lemma k5_4_24 : ClosedState 0 238 (0x220d8010800000000000000000000000000, 0x208490240ec100000000000000000000000000) := k 7 12 0x585371a65e85ca7a1412a6a58172558bf5fc2ec8f24c03dabe51d932ec5ca760c719c172e791e12e31d435241412249d9560b69324a8ad2fcd94c44cc5282f53313d1729d9a6126126a397e9085bc97045abeae8aaa8e28e4e45f898814a9092e050b26459769d8a3a66af9a61822aea394350525
private lemma k5_4_25 : ClosedState 0 238 (0x10020d8010800000000000000000000000000, 0x208690240ec100000000000000000000000000) := k 6 10 0xbf00b652abe504d30bf02e53d11e529a6a3869a5e12e09757caa9a699a4a0932be2e4d313b05cc972e5334b531
private lemma k5_4_26 : ClosedState 0 238 (0x40020d8010800000000000000000000000000, 0x218690240ec100000000000000000000000000) := k 8 14 0x2a451414f0ae41ac6a393b1610a933eab94531ca10599560575392f23088d2f414c0e5992e497049aba17a999829b811aac9312e45e81430ee0190e4ad5c56515f2b29e9721551435c5652f497050436d5f2854331c17f51c932ed2d0bb1661394cc14d371561490aab6a2a91a11e25d4715725a9797650822d6129e14566c2ac52a76142a3abe042b0a298454dc32e3ba5a5e8aa9370c28ee16b25d3d4b44dc4dc550a1132a3aae5c84c8264934dca09826982fe9694509f12eb5850ab66984e54158c2aa4982d09916616f24da310c4d819ca50554934e4a11726380ad5c42b4b357d2d2ba548c150c5742cc50c9325c698c14dcbf
private lemma k5_4_27 : ClosedState 0 238 (0x20d8010800000000000000000000000000, 0x258690240ec100000000000000000000000000) := k 7 10 0xb952c978504ab0452fd4901165254b2824b97ea18638294294bb166a095605d8b91bc4594a514d3037857cb09b245a965fa6212617a296a7b0a0fa18716ca7157296d286141bc53afa0b35cd4124c50b2a5282d94f0a78fa29d8f2ce17212e2e4608fa26653823cb9184a504f85494a5f8bd0ad3047559537
private lemma k5_4_28 : ClosedState 0 238 (0x40200d8010800000000000000000000000000, 0x8430240ec100000000000000000000000000) := k 7 11 0xa4aba55d430a32de4e52b55413ea385089a85caca1c828e299423aac20bf28414a14ab28721971dc5f8c208d1dc50a7a5c82cd790611335e424443aca388852f408d4eca314a60abe6984ec959560b32ac0bb594932fca50b0aca0bb51c9daae2c29f9420a31dc55cbf30541
private lemma k5_4_29 : ClosedState 0 238 (0x200d8010800000000000000000000000000, 0x48430240ec100000000000000000000000000) := k 8 15 0x15650a961565c82824ca965f843ca70a10a09b2b597e13b29cbd4e419d43ca11412ac5346745dd39504bf1829a80ab0ca56ab2534a397a09704ba9a5653704b8ee284d32e53d024c6992e60a6a9982849306c8264d9152448265412854b0aaa829d95605cca34eca1a1e538264ba84cae65bc95a1e14b25c22c5254d046aba4cd3b43c9310f15f08b132a585753b43c97087a66549561462945e49903590a1424b81453b14251a666997208d08d36218a9617155c958348bc93214aa0a9655811aab8bc9325054b0a715d296a0a768782944c972284d32ec2b454846879028ca92540bb15232aae5282ae498c26aaf24c850d5b1532ec0ab2846719ea5854871575412fc2840a15049b9321332a615916ab9669883d82cc4ec5d8b33a4a90aca66152152429722cd372ac2e42e460a762f4d3026537282498bd2fd21
private lemma k5_4_30 : ClosedState 0 238 (0xd8010800000000000000000000000000, 0x8630240ec100000000000000000000000000) := k 8 13 0x18e29634c55cad814634b2e14eb9aba9d9769882665c9a60930a54ccb917e146282cb85bd9905c926bda9e5d8504bb36d310ad15274a5a0ea09d2ac2824e83795a0a75cd3b2ec1722ed3b34d3113303795a6da6e948998568a493a2a5290e9276968948499b20a918ca32fc2d665ca32e4094ad63794e2de132a581310da2b8de0de2949964d4f24c151292b69320630f64694e518458a086356c2ca458568d52fc5248d4b42b450a6aa9976038a9e26228aa4932184bb36d2b
private lemma k5_4_31 : ClosedState 0 238 (0xd8110001000000000000000000000000, 0x240ec900000000000000000000000000) := k 8 16 0x17e1412965f92350c17e2ed414ac11a256256b994924c4acaf2fc678a49768585f85fa162ec2ac2d4bf1769582a28597e9ba1e23616546cbf19e1d62fc5fd654ac2fd4945c17e2bceb09196a558bb47c2cc1275049196a758558af024d410a091aa4a4e126a297e049a825297633d0b028c770da48852827c7109213e13e28cac8ea468a92fc13e5f8c72d5410a197e2ed2346c14abc8a08b72d491a26137564a4a3e92809351cbf16aa0808d2bd412fd2b1650234bf16aa0a4a8d80aea098e2ec67a2613e2d49d8eb06396a89a2e47d2109b83984794a27c911365f89192b2ac5d848cab052a82282114504918fa9297e048d432829285f2fc6396a8d818e9d91f2ac2dcb544d35
private lemma k5_4_32 : ClosedState 0 238 (0xd8110040000000000000000000000000, 0x240ec901000000000000000000000000) := k 8 14 0x44c7903cac2be845caf2262faa4aaa16631a5282fd1705d926878a4b1a276daaaa5147510b05ba66899170ab17e8faca0068d6aa8328221955547517d0952820955f59d2c2ca84ad1322eaa8f212b12344c8baaa34aa203e8d2244bf04b97e16a5fcb350c2ec11a5f83a8a52ed414ac1e42fc67aca0bd1265f8cf5fc12659cbf19ea18514bf4ad0b01ad632565f811e758c72d416348d5129cab030e17cb51954b13948cbb47c2ec24c52c999412dc1065a9769585fa6e87850c185492cd174a417e12659a860bf176a0a5612b2ac1512965596e16e9991b24c24646cbb19e9d84ac99956a4a260559067585a93348c15675a6e8fa6a0a513e5f8528194ad18e75848cb74acab01c4a5091aea24614932b497617e0bb2ac4ac4dc932fd290bf49c2fc75a468582fcb345d3d
private lemma k5_4_33 : ClosedState 0 238 (0x200d8110008000000000000000000000000, 0x240ec941000000000000000000000000) := k 7 12 0x8155523029d0f5745485750f2e40a6498a58c3a7617648d1f26c4ec8f94e2ccb54c423e5082ac8915223e5090a14726c20d411234ec8f96a9a8225572b62ca5e4112558990251b51d444b2e53c851790a91663a91a5089f80a95d49b1668d93f504b50176b9942a09430cb8ee26d391394fd234941474c49f824c9d9362cd412d456c26c5996a2e41d4bd48d21
private lemma k5_4_34 : ClosedState 0 238 (0xd8110008000000000000000000000000, 0x200240ec941000000000000000000000000) := k 8 14 0x272a184692509350cb30a9059a5a48ca10a701948d55cb34941362cd2d524eb014e978b758c830139494831424285453527652cb51392f5232ec16a4185585fc20cbb4c4b552c52cab81325aaa216aa597622e2b292a7291852c4d44f58d48cbb0b292528458a72969d68f8988514a0a5a0850a72d4bb15698a4687804697e2cd2d604a1172282246ad82854125a049976a09472d425a548fa2f4bf02ed412d4b34940eab985457343cad824c56c9b1d65a82d50f234bf014c932d4b34c412d10e2fd472c64185e88d05fb022a48328c17150496afe19350547054a628793628259a8609f26c5585844ed652d52912908357cbf09793629624c2fd532ed2d47d1b
private lemma k5_4_35 : ClosedState 0 238 (0xd8110000000000000000000000000000, 0x240ec949000000000000000000000000) := k 7 12 0x4b932090aaa8591320c11325c12e899294cd3125a8782ac852ec4dc28c4b8bf4949389293146c4a44c51b43c8b84c455a76899620bf4a4908948a7a5a25a98828cbf50d1b1290a19368da1e0588b34dcab02c5334c50f44c16e2cc3ad494b487a2e568266558974949382fd252868d84952d45c0b1214a09372ad1302551b4c42ed2d43ca9
private lemma k5_4_36 : ClosedState 0 238 (0x200d8010080800000000000000000000000, 0x241ec900000000000000000000000000) := k 6 11 0xd315615a45c5549e9312729291b1a42d40b22cc71090a7a4895a2e450435456a624948ba9204dca996a2c8630ee9883049ea9e92ae649828c9515a1470a18eeae932152a0a6245cd9
private lemma k5_4_37 : ClosedState 0 238 (0x200d8010040800000000000000000000000, 0x241ec980000000000000000000000000) := k 8 13 0x8d61450422c104a74ac48d1f049a3e12695a2eaa81c56508b9b2584195495f412642c91a5647c13e8f92345d552b42640931568da821494ac29c156caaa28faaa4a88f88f9234e424646d1f0933656129256a6a11a1262ca56c24c5daf247a8206c926a081ec931669b96f5445ad39013245b0aaf95305dabe4dd5115352c9ca3e09352c296498294ad2ed1f45c25426eae88b9b24989c863cab5ad1f48d3d11f2b603092331e558b347c9a8fa23e48c54cab8498ab47d5525515
private lemma k5_4_38 : ClosedState 0 238 (0x200d8010001800000000000000000000000, 0x241ec9c0000000000000000000000000) := k 7 10 0x364296a0828c930a09463ba5647d491692c20faa495a2aa4d4147525630a1a92afa36246246598349a60772541dc49af2a0aae92826eb99262aa0caa4a0b48f63a95aaaa6a8fa422462468f8ac81c44c95724d4149448c1dd372e515
private lemma k5_4_39 : ClosedState 0 238 (0x200d8011000800000000000000000000000, 0x241ec9c1000000000000000000000000) := k 8 16 0x29c45d7d16b0d503091658a5647d5511711f3542da4a83288fada594d55841162452b23eaa942032b0abe84990b020ad69191f55442c8baca5682b45ac17415abf8b78f614d8f05587ed5a9654495095139284d548c15363d2322e282059284569262ad4b2a29582964e56b48c1165685456b045a965455f254ab47d3d050d2343cc3852c175194a92557926455c26d4b50409709c94922cad5546a8eaaea620518f62dc1ec2642992634c6509316e2a9421162a44ac8f84c50f5e4a70a12aa0a112628d632c2958a4a3610f46d315044ad4f2540a78564589192e498a32b535
private lemma k5_4_40 : ClosedState 0 238 (0x200d8010200800000000000000000000000, 0x241ed9c1000000000000000000000000) := k 7 12 0x8d0b74c46a84f845c992e414718c9912a16a3d82c49516b3164c916ab8ee1395949e89c95707327a45455ccea72a389c95750d250116cca8eab9494c450498898a7226a0735048aa4a11a25539605231390a0a7292a2e5080711d55d08b55d250390ae48491a724dcbd
private lemma k5_4_41 : ClosedState 0 238 (0x200d8010000800000000000000000000000, 0x241edbc1000000000000000000000000) := k 8 14 0x9b09b8a513e3089894203b87a0fa295794c48a97249827a95ae6272272455650988e6b994209512b4dd3952412a9c82e495484bd28c24c47c990989492648902c84c9164982654b2928f8234328468d21323886f1641c49f4f427a49a565c97611714d6253d2361423544c82a6534bb24d5d4c44553513913d47c0fc10b4e4acb3a5c5434941c427224c711f407122c338fa5c8a116a9884e4a10d50ce5aa6aaa82aca48ee0a60ab044a502e8fa5a92627a11a28e116cfaae08d51d3949408906e5d80f88d27d2546c56ca994914955c55d1b4c4a15041568f83e81e86d28459011692b3e1f931068525142208575547515703791a1572348b28415c285630a11412a2988a5a72ab9265d80b14c45c926ab85c84f4989722a48d16a3551f20d230a49421470b6b2a2a14126a4e4a148c28429aa59475cd3143cc7
private lemma k5_4_42 : ClosedState 0 238 (0xd8210000800000000000000000000000, 0x200241ec900000000000000000000000000) := k 8 13 0x2422aaaa0fa2444a909135484ad09aaaa14355d234944a4919720b920c55c55cb7a864f8b10a91720b94f58d0a1a5a2969893d5541429eac615528458a724684184d8468ea0b55349f55417448ca11629c8fa11a2865c49903687e27a4d4890891ecbb13e5284e467027c710baa19161551d4892f4c70ab01c55f246aa91a2a413e09591a3387a9e9120ca0e62345585394f19c47a7a08a8c22245509f25d5525427c16aab91b4d411632aaf9595ad392b4cd
private lemma k5_4_43 : ClosedState 0 238 (0x2000d8010000800000000000000000000000, 0x200243ec900000000000000000000000000) := k 7 12 0xc29712ec29a0b5265532ecd509b36425658cbb1569491515903d96a11619d8d2ec50c9585c9766a84c49b3652d0830ad06456349450c2ad352b4c118e59809e14c991222c80969322a43f1ecb306720cc71353044d4cd2ed5f
private lemma k5_4_44 : ClosedState 0 238 (0xd8010000800000000000000000000000, 0x2200243ec900000000000000000000000000) := k 8 16 0x4a84c8bd534948949553346084788908d15aaa84c45a93245c2655301a49922454c8b97296809e469722d5553540ad16555304bb10908d25458c9e8848255934d5510a496b2ca8b9354e4cd2cc1229b92b05693d2642de53814b1c48b554948a5833aa29e92ab59093644a41551632a25392a9c8554aca7208a1f5514f56b33455c2c652d3919cc704c4a99320ce1bc3891a224b909e9722c85c8da0711940fc890308c61ec930544a5ad61ed3d01fa4a9c9312341d43d96a354c716b05589322c3695a668c12ec0e22953926a1535840916553922aaa92a19f4e423c2553922a8ba7a0a1a724f5250bb4c425a9e80fcc1a72ab89ca8638811aadaaa0755ac9a9434949e8ba14a03f1d427a1f9769284e44e59d56ca9a623d98e15a24aaa822aaaa4a4a54301dcad494a89154d4c12cd23
private lemma k5_4_45 : ClosedState 0 238 (0xd8010000020000000000000000000000, 0x241ec900800000000000000000000000) := k 8 13 0xad48c09515a5582f55325d232dc2a69a8b730424a2e824c3e8ca07e176c382ed8711c46c83284242ab956a082384e5251723b82353913103eac29c94355ca10b7a862ec4c4294989122e5512ae2b607749498aae15b205434e51f48cc7048a663045c82345a9320ea4e8998998999375ac7b27c0f699956ab84941e5311cc07d1dc53d554941252344ab02919314e42869a825d4f14348c9ab028a84e82fe3e917216aa9414e5332842b20eaae957494554292aaa4a9984cc1c432a4a11650aaa9c830a6e5e9a608f15a5a8559491dccf
private lemma k5_4_46 : ClosedState 0 238 (0xd8010001000000000000000000000000, 0x241ec900820000000000000000000000) := k 5 7 0x17324c8faa203bae64991f5e42429f82ed2323eaa89191b5851509d94348c13b51c6734d25
private lemma k5_4_47 : ClosedState 0 238 (0xd8010080000000000000000000000000, 0x241ec901820000000000000000000000) := k 7 13 0x9084fc970aa92e26cd349413326e909252d44cc156a593708da1e16a2ad4b26ea682ecb521ea385aaa6989255cc9301563e82ac4c8a62b4b5574564a8a66989150989a690811e20c5dae603f93625c83176aa9a692a760850c2ae93f09291a043c9518ed28ca55461133545311174f549
private lemma k5_4_48 : ClosedState 0 238 (0xd8010000000000000000000000000000, 0x241ec981820000000000000000000000) := k 8 15 0x21e418509460519069d84089e8d22764f44f49d8d24691e0a3821c93246bc8c29896a09f24c4291543cbb02ec158ce2653104690604ed5d4c492b3a3385d55403f1469d8ce26c0de9d97108aa4a2a252d312864f5552c641a4627e5844ecadaaa14d28e4fc9302e2cf94e13624c28d732b63b861d732de44aba9d8574855253143cc716b09618c2664b9152844545b0259321814eca305707726452c8726c484c71a41152143e9322944ec3b93631c4f09b8671dc3f8b3857cb3a763b84091e21ca30485a91210b4148929336dc8b12145c9713109b494c7022e40a765180ee468814ec4293612a0572c48525c06426692b025a4a15542665b899946b19060909164781322b89d8a62248f06921d3104691e16d3d2ec15d4ed5505a90a022c4c8b61a48f0b996f28c558ee14663aba15f1dd334ec5744ca922853143cd3
private theorem closed_5_4 : ClosedState 0 238 (0xd8010000000000000000000000000000, 0x240ec000000000000000000000000000) :=
  (br 104 (br 132 (br 143 k5_4_0 (br 146 k5_4_1 k5_4_2)) (br 138 (br 143 k5_4_3 (br 146 (br 90 k5_4_4 k5_4_5) k5_4_6)) (br 154 (br 143 k5_4_7 k5_4_8) (br 158 k5_4_9 (br 146 (br 141 k5_4_10 (br 143 k5_4_11 (br 137 k5_4_12 (br 133 k5_4_13 k5_4_14)))) (br 152 (br 133 k5_4_15 (br 143 k5_4_16 k5_4_17)) k5_4_18)))))) (br 107 (br 143 k5_4_19 (br 132 k5_4_20 (br 138 k5_4_21 (br 133 (br 135 k5_4_22 (br 149 k5_4_23 (br 137 k5_4_24 (br 144 k5_4_25 (br 146 k5_4_26 k5_4_27))))) (br 137 (br 146 k5_4_28 k5_4_29) k5_4_30))))) (br 116 (br 96 k5_4_31 (br 102 k5_4_32 (br 99 (br 137 k5_4_33 k5_4_34) k5_4_35))) (br 95 (br 137 (br 103 k5_4_36 (br 102 k5_4_37 (br 96 k5_4_38 (br 108 k5_4_39 (br 105 k5_4_40 k5_4_41))))) (br 117 k5_4_42 (br 141 k5_4_43 k5_4_44))) (br 89 k5_4_45 (br 96 k5_4_46 (br 103 k5_4_47 k5_4_48)))))))
private lemma k5_6_0 : ClosedState 0 238 (0x80198018000000000000000000000000000, 0x640e4000000000000000000000000000) := k 5 9 0x4952b04693d24a9596605b91608a942344b526c4545a966a19a61b204f8b735422a669662ed412d51b
private lemma k5_6_1 : ClosedState 0 238 (0x40198018000000000000000000000000000, 0x800640e4000000000000000000000000000) := k 8 15 0x4dd2d0509669385c84945096a25a5c93635c0b2926284b50428965c8b326c2d65c8d69b81662dd6b1ac23c5991693a8619e3345345189b08d16f2c64aa4a14323d272e417c5cc9b0810478c21fd6b0a791e11a4da4a49cb9024c6d4949a9a25aa760b9024d5d174d119e14213d4b4979ae16a6893a25a52824ea096a6aa765d852856ca1966668d10a705a4cd19e969662e408525c699a204aa32498124cf95733467a5a598254d319e5ca8619a34d5b4dc0cf214b91769f84b4b117612534c5d9721624944dc334af25cd14ecdb0cd04a85799a344b351433c2866792a92863d4d4bc2d41365a8ab2e402199a33d275cc0cd5ccb52bcb30d528541050cb333c464cd4b51b
private lemma k5_6_2 : ClosedState 0 238 (0x198018000000000000000000000000000, 0xc00640e4000000000000000000000000000) := k 8 14 0x26a9585349aa5667a5a14e06b17314314c8d0692ad452cc12b28a5396211a28611a20d2b514b31752b4db012aa1a6e599a66684c8cd12d13f25a9b9360b94b42ca5c8a14dc129514a119a93a960969662accf19a9596a0d22b4255190e90ab1470275732bc5654949c52529464b35140a182d9431dd7318d4acb333c2565d81b6a191e4ac2d4b333cad12b15e15656825c1d84e8ea29545023205c9309abba864acb52cccd4b425a5281fd2d0af8a1a3225aa09665a99e0932825a9a292849424a285452d49b3551b
private lemma k5_6_3 : ClosedState 0 238 (0x100000098018100000000000000000000000000, 0x1640e4000000000000000000000000000) := k 6 10 0x2cc9d95e1572caae9754642ba538d328649c48d1b034c6d5d517494b50b5028aa596a4da3605792626cb542cd5
private lemma k5_6_4 : ClosedState 0 238 (0x98118100000000000000000000000000, 0x1000001640e4000000000000000000000000000) := k 7 13 0xa148c0a548d392324e8126598bb464b50b512b13729c14d4ac832dd1909b85554526a918a29274ad190af11904649113a91906093a324d4751225aa8a8d82952345cb3119095a32a6a16668428bd046aaa50442c4d51b5742ec1192ccbd46d452d525
private lemma k5_6_5 : ClosedState 0 238 (0x20000098018100000000000000000000000000, 0x1000001641e4000000000000000000000000000) := k 7 15 0x528494b34dc17a8189c85e813a2454929c569aa8482648f45cbb00acbd19a84866a0659804891a84a4a5982169297a5d94210940c8589c83484bd0922e579762e4d50294b34242e50b4948348c2841420920b9668b866a524d4b504891a2cc2bc2ccbd2d4021c3781250a96514b54d42bc6d84a89496ac681672dc8340c59a8a23636d3533519
private lemma k5_6_6 : ClosedState 0 238 (0x100098018100004000000000000000000000, 0x1200001641e4000000000000000000000000000) := k 6 10 0x2aaa193f024d0b55c2ed3f236ae84bc9f9b646d352d44fc1d44a90625e2cc04513aba90a254830939260a1aea348594a4b553411b524db4d4cd
private lemma k5_6_7 : ClosedState 0 238 (0x100098018140000000000000000000000000, 0x1200001641e4000004000000000000000000000) := k 7 11 0xa18499222b6418a485245e92209320cb558cb8a3611e0b523c27cb30b716641a860912cd2334c166a1849c911352c54908d8ea579b60a70a758ca3a860b30fcb182bd6320c36d474dc4fc555450ad96614ebfa7a91a060a1a2a2469492f29d0b
private lemma k5_6_8 : ClosedState 0 238 (0x140098018100000000000000000000000000, 0x1200001641e4040004000000000000000000000) := k 8 15 0x49897b3a2e8515251b4252554850970831251d5470932ec6d09b17f33a15e92aaa25e12626d4709358c830ce2eaba0118d249849ace1251641a92209f50c850a709b0b309b51caa8f214e1a48124c29c40c8d926206a192219c5d08d90612607736ccf16e4b8a39361292ae42824eb29b646c859264f8fa03c9764d8af1b54d07912340c05b49491a164981ac244751ae9181549f0a28b248a365989292f13f48c25e59a365d83b810b24c438b29294212f20648c8b25c4bc22d4327cd32f435c15758d352cc35c02897a249161471d46b50cd309a96626d1b04da864fc2bc14e5ea7a16aa08a1a52978a08b4a7a91a161664fc9e8166b1a861622e4d74a45ec4a42c4931024da6e8193a04185a8b124c16ab79369292342c26c49d6530248c859a61652d409b96aa6aca4288595e6d858d3740c95
private lemma k5_6_9 : ClosedState 0 238 (0x100098018100000000000000000000000000, 0x1200401641e4040004000000000000000000000) := k 7 15 0x1543881b434c715149d0a19a6094a46598d32452502153725e699232361b600b9665e849cbb2c6b9a3601649312e4696634d230591620c08624a4591625e8088b6b620238d2cc8923681a811eda8ea312948b22e45890a14336c4d51b05d97a9f9571e42365985986d14d5cc93085926ab91a12e06044924c7517446902ae855475042c9b2ec6d09323575494b5
private lemma k5_6_10 : ClosedState 0 238 (0x98018100000000000000000000000000, 0x1201001641e4000000000000000000000000000) := k 8 17 0xd52f52340c1ec26c4b84b8b348d0301f485050ada6449d12a5882c53b2f45c9a68a85549197a0459ae5d8af2445645c5431a6020a8647aae49c23c53d3324eae96a142162698db01622dd7d5b46d0b885514236c699662e53d29409104d412c20754ec9180b24287955459ae2093a164ed71252a68ba0d324c34c5b47526c36c8584a54358c8309b2ec6d2d41429182d81d94225cb30949262850b026eb893957c4e59d31e9186b84dc8f1aeb89394ec35d0b34cbd10b355150588b72941422cc8f2be5e85e8d30a29160a12f4569ae5d8a182442843f56c5d97a04d244ad2cd23027c47a765e85282f45b48cb34dd09014a2f54556cb302945a936a19a68b82cc8d0b30932768a9752d42822925055b09c9222b5432cd2346d25
private lemma k5_6_11 : ClosedState 0 238 (0x98118080000000000000000000000000, 0x1640e4100000000000000000000000000) := k 5 8 0x274274468469362565d8ab46c083274b345c2568c8a488d12d2568c82352d45cb30ab42ccd
private lemma k5_6_12 : ClosedState 0 238 (0x98118800000000000000000000000000, 0x1640e4180000000000000000000000000) := k 6 11 0x9d4f4b32f52302ad370ab49413a9ea46079025d4550c9591626e49a5a8197a8c8918558bb1452428c80c64b8c79562ed2309d4653d2f50b
private lemma k5_6_13 : ClosedState 0 238 (0x98118040000000000000000000000000, 0x1640e4980000000000000000000000000) := k 8 17 0x9b81412c6a295e3582bc8323c56a56135035a6a4a85a97f23d2b46c096a28a292724c634a292d4ac292a091905f29204493e578bd4644654151452450c17d2b2d42d44649d5152d46c4e48c846c6b2ce4ad2d45cb30ab05049f0c69065052b2d53505052b2d52d095a7a0bf8d69585582055b2565984ad5b2dc8312b2d53502cd6b4ad2d48c14e4787704f8a723c3b96a14e46802e29c9f17a3a89505389527c498b71e42569693d234b30b315e029c5b2f448aaa2547922c25412a958bf9714dc8f1372cc48c9b94e55847830846d4b09951c2564d4611329b91e4f8ad94e09b92b1a44493e29cad09b94e04f1d45689d08913a0087f27c5349e91a1634dc8d9265984680ac9f11aa58ab14b04493ea2828a30ab24b54d2c295812a2754525a95a365785980c2ada6a4a54317f4acb720d19091a322ce96a2e81815a55824cb550ca711225e2069582aa53a5211295a8a07529d3d4640954acab4e50b
private lemma k5_6_14 : ClosedState 0 238 (0x98118000000000000000000000000000, 0x1640e49c0000000000000000000000000) := k 7 11 0x2cc584b692b02495a0fa0915e4312cab49754641569ba4281859859a864ad1b091a1645c45c2cc42ca70919664aa321669b97a057a565984845e9661454649b46c1225385395609f1b424d1926d0b0085430c6a8250c8d2cd172d525
private lemma k5_6_15 : ClosedState 0 238 (0x100098018000100000000000000000000000, 0x1641e4100000000000000000000000000) := k 8 16 0x14d14e418959660bf97517518c36a0636c4acbb20c2564187f2cc12e41847a563b99e13627e2844d8ea06f0ae49c830cea38859766984ac8316626e0a3b1a42d2d2aeb988d8b0a56598254b350ccf09509b21c559a606d2ae42811e3a91a579829289582348520c23c25c6501b43ba0636c831765a82ec6d274cf0ab21616511a45a066b82465594610a04690a419b65d82ad233041ac1565a90667a4a568166a38ea2ec214116859032345888193e6b846c81a8e678c1051c9b1760369362cd471764c8509022acd31471766780632350304109a5793e19cc12d42cc4d84849b081a8e3a88190669840d4733c95454091aaa4dc8f1663a855d2d08d04546d4b49092e29d0304546b1164e80fc53284d30918da10b4549690a22cab048d15154b335cbd
private lemma k5_6_16 : ClosedState 0 238 (0x98018000100000000000000000000000, 0x1001641e4100000000000000000000000000) := k 7 11 0x26e4c523045a42242354ad09f0ad2ec2f4ab4ac34c2665588b13d0af92e5e9a6968c14950b04bd7b4ec10a25cab0a31563185e96691829c90ab681810a3295607e598918284971469d9a61232ac4fa1602ed4f4ecd304b8bb34c96a1627a9194a042956918584850298771b44292e2ccd32f42ecd549515
private lemma k5_6_17 : ClosedState 0 238 (0x20000098018000400000000000000000000000, 0x1641e4100100000000000000000000000) := k 6 11 0xd0a8a4842ac5992503e89d1e444a9a03f858b423c966a3a5a13f48c50891892923284b31210252b195b1ad23494242aca5a55a12054d2d246468a12ec2469292d2ad0b0a78634b411921638a5a4f84852d2cd03
private lemma k5_6_18 : ClosedState 0 238 (0x98018000400000000000000000000000, 0x200001641e4100100000000000000000000000) := k 8 13 0x12d27e05592e2ed5f25a9d9a609103f284514954f43ba4609788212e24d3353c22a3cac226607753c12d3b28e4b8bb57c1a6c589ea660d362c4f533286b881846d5249ca5a2be0c6558558bdac650c93031b2e5da468581a64bc22d434b50b0a7145126858b089f9392b4ab09f8ca2b4bb48d09045a8605149f13a45a869f8a284f4b30b9a7e4f4bb05cd6b29cab45432e8a83184f51528acb97692a461452749083889195f29d150d314551c5149ea46050a2a45a86928698b380a64f9a6c597351c10a1b4d352c12e29c8b50d2d42c24c2cd6b0914a49080712d6a191628685a524851505f0930bea393f05dc8b1e42d6458a7515434b5034642ae674ab091a4a698358508890b34f4ab035847956ce858a76276a19a68a845428a8a8e255811e389561454b54b28669a320a642414d3b02769e8a64485b27c4b48488a9214ec9301f921454b340d37
private lemma k5_6_19 : ClosedState 0 238 (0x98018000000000000000000000000000, 0x1641e4100500000000000000000000000) := k 7 13 0x950588ab46428a9b92a5089189189ea069b94a8a8918a68aaad69680da22cab11a968504276509a62ae91a4a5289284853120cd542c08d17f28d232b42344b46a95a95a120b986d1029194208b08b10626d4709306726c53a7609f9429ea4652a4a8a97624248c2cc3b8248d31e210b28a1b87f57442c81ada388538fa8c84ecd314e2cc00fe2691aa4a465991908d42cad00c626c8d4ecd303e9a68594a9282ed25354c1
private theorem closed_5_6 : ClosedState 0 238 (0x98018000000000000000000000000000, 0x640e4000000000000000000000000000) :=
  (br 128 (br 139 k5_6_0 (br 138 k5_6_1 k5_6_2)) (br 104 (br 152 k5_6_3 (br 116 k5_6_4 (br 149 k5_6_5 (br 140 (br 86 k5_6_6 (br 102 k5_6_7 (br 138 k5_6_8 k5_6_9))) k5_6_10)))) (br 116 (br 103 k5_6_11 (br 107 k5_6_12 (br 102 k5_6_13 k5_6_14))) (br 92 (br 140 k5_6_15 k5_6_16) (br 94 (br 149 k5_6_17 k5_6_18) k5_6_19)))))
private lemma k5_9_0 : ClosedState 0 238 (0x400000068024400000000000000000000000000, 0x940d8000000000000000000000000000) := k 8 14 0x9904fa2a49d0d055a1a5289892705f038906558a73ac08788fb4a32a62518ab294a904548d9d6519a2089093936294a143419c7583494a54849cb509696a8691b08aa1a202146508839529390e6896e1d623e9889380972dca0a0e4352721c13e8a90d3acd10a48ee8097610f47c20e75887a3e9490101a4a943448c2764c4a50c094b4ec969d61464da1a46d29127404b710d24e21a49ca510d2367588f89381a43084a1f4a5094a7675a1a14e47d1b4c42522e252a1a8096a20205da4e46d0d26c2a283824d0d28ceb344b1
private lemma k5_9_1 : ClosedState 0 238 (0x2000068024400000000000000000000000000, 0x4000000940d8000000000000000000000000000) := k 7 11 0x13918c4245484a5092d49f05055526e849150a9129202454b50b913a6293e558176989621d6272272989525c90101d52d27c214276258ee558608b50b51764f86f29c2542d45149d27cb74242ca1529c9728aa5615613e548424690448a94245893a5b82764292d049c4f24454a62849152d44a42ac1525748f4ed0922a609b608496a2c49b04184d8de3b845483a3e4b49f2ec12a3488a88491b2d45d9360452a4b92dcd1
private lemma k5_9_2 : ClosedState 0 238 (0x468024400000000000000000000000000, 0x4020000940d8000000000000000000000000000) := k 7 13 0x9f1620a30aa9584cca3176688309520518bb524d15144ac07f2ad3f2a5292e410e5485492b2e45d834424443aa64f84c4949562ec28c5593e0999312764f946689721292a42249d0a909da56689721a23e96e12262a3e8485b82565ba52548a985b8bb34454c2dc9ca760a913e9da569881429593e10a4c4a94a44ac524b695202455f28c5da9268a3e5ca2a17208b2e52b1153451b
private lemma k5_9_3 : ClosedState 0 238 (0x10000068024400100000000000000000000000, 0x4020004940d8000000000000000000000000000) := k 6 9 0xa384c51f0559428a90f10f22a20e424ab0278652d4a74fc9f11f0b71268d84f8bb454292b696516542416e17d4f45487a5608792653827d0909f454ab4fca9
private lemma k5_9_4 : ClosedState 0 238 (0x10000068024400200000000000000000000000, 0x4020004940d8000100000000000000000000000) := k 5 8 0x12726e8a843a36127054936978424a9162968ee15242a1a2623ac1523051f4252b
private lemma k5_9_5 : ClosedState 0 238 (0x10000068024400000000000000000000000000, 0x4020004940d8000300000000000000000000000) := k 8 14 0x1368492a04d8da27d0d236588a106da120db13e8694209f43414a869b65892e12d18410a258693ac06c212b1a562126d94a13920e36c4ec8fa56848a506749c872a427c2242544aceb2c50d34c22415629c8302141ad5d296c3a1a4549f3ac51c0a343483a8e338538a38a74349f26c07d27c54a1a46c0fa1d62c69d9064ad0d03887d5750f23652813b51c8309d8f222c9f4348d93658827c9b11e12609f12e4d81a483021a8e4d9563895218543425ab08e244a12011255a1a3b8434a127ca509d92f12f2764f88b4349b404b504aca946c4ec0eea38ce12641a1a27e43c4ac83aca13f0559126d81dca314e398549d6ae81f5611612e61f414e4a8e6ae83695d6140da468a95950d0db5153b02ad2b2a51f4241454ed0922a28e028d3f4ec5054951c67027853cdb23d3b0b4a629780de2ad471dc4aa4e80a1a25e28c8390914720ca926cc1
private lemma k5_9_6 : ClosedState 0 238 (0x68024400000000000000000000000000, 0x4120004940d8000000000000000000000000000) := k 8 16 0x23c5198208f3045b93698824ca302b0b728c5a93e18a068962284b718a4b84249f2d52d0609224ad154340608ce2943f25c2de4b80a54248a8ee518a757c5f49c2020b8aae9892205b8ab26c43a9229a14680a722fa0990635f5015253149c1369ca5a8684d89890e0c11620790b9ade57dd93045d8de21c7728c24c5d80ea2faaa1312ed8f18c2e4142989d69596e21a04895298a5653a3616205a926176aba62488565391574c4b943c0a5a922dd1f21e434d141d2f
private lemma k5_9_7 : ClosedState 0 238 (0x68026004000000000000000000000000, 0x940d8400000000000000000000000000) := k 7 11 0x24a2568689da2a12e0ab1bd0d1275641229684fc5f49c9294a27251414341cadb225b5410a10968e2ac850cadb2210726d61504a548c4ec14328427c34a769ca4682a120509628690502ba289522aca10ee8488388149d21
private lemma k5_9_8 : ClosedState 0 238 (0x10000068026001000000000000000000000000, 0x940d8404000000000000000000000000) := k 7 13 0x101264409462cc4ec082b285185b1269d8a1264256b282d45b0a324d3b2047d08314f25c5483a94208f4ec4995631c6905a8d207f43c931151020a943c8a8d20ba02791e1fd0f5cc9305a8d250a6214720c80823ca914214723cab0830ce5b852c8f24c691012c441c16e25c690ee419029d88481dd6320c41cad49c9b10115d242498b70a2a021215a4a29262025b8d210d12c11454895a2a8788790d4049910f2c4af
private lemma k5_9_9 : ClosedState 0 238 (0x68026001000000000000000000000000, 0x100000940d8404000000000000000000000000) := k 8 14 0x2bc752c5310404af224404939322ae11aa292b242a0823c931012bcb14343441262bc136a5ab24c855c770a92bcb14c50f20e0af0af2250d2120490fa8a89381dc90a12335631224185bc5150d24284a56a082aa8489084555526c2accd20c23c164a3245412042924950904885b54940531454032ac698a2a056c9ea628a84da4ab190610d4252b5040d149d0d5349905aa1a24a839629d80911d4b14c42aa0ea989450a115e0ce245c30af005412344942a698a9a122a093284849c20d090a1245411628382454145523
private lemma k5_9_10 : ClosedState 0 238 (0x168026008000000000000000000000000, 0x940d8405000000000000000000000000) := k 7 13 0x15213a4c81dca713102d88b59d3925a578969412a4a54248a80a71d5652840951d4a10595432569c853a7e52a4614a0a1424a9052899594165514a4ad666d2b0692629b95e8789580a7285814aca543490a5224608743c86813a8a9320991a4a94c422a4ca8a578578b70969424c454894830239a8a5352b2bd0f29535
private lemma k5_9_11 : ClosedState 0 238 (0x68026008000000000000000000000000, 0x1940d8405000000000000000000000000) := k 8 14 0x8293b09589ba6208d1a53b414af03f86b41424613e9d8af4149b1310a1027d2124a82834a2a9d93629e24248d050990a28a95e9495212d02bc9d5bd414ac2ca52a4a4841652b23494a054a824684e559282529121310a716a2d8774ec16f2beb88a1ace9c92b2bc9904688125404ab294a50a460e21392bc53a760b98a29c81c5394ec990690958e60ba1e81e8f2528438b2a563a80a51d47d574294295854e4b70295391a44f94e5085c46901453925a3984d83ca5a2bc69294929520670f213e2552d1a40f21fc69284b54a426413d614a102713d1a457952949210c694215227e29e51d81057a9e4fd3b2852924a958578272538a94ec579320734ac29d5b2852341509
private lemma k5_9_12 : ClosedState 0 238 (0x68026100000000000000000000000000, 0x940d840d000000000000000000000000) := k 8 14 0x1050569230ad1d48713112b022a564e5352828a845493a7286808a9592f4d50f264af049c994342bd0f10922a9184989d10f28449c26249caf4542564bcaf43c9910f20246a6a15327ea4895857a629b8a484f87b4cc9ba42084afe578a948d052cc09a88149c8328421c99041d4f1364384549b2129d88aa0a4b822a2352721ca904d4978fa2852b0174791529aa2a21a09912a8a84ca1a9a8ea1314ec12c27ca115a9083785682647d1124f8d616d23414af2dc1a44d50d12d43c0aa25a3e89d4ec2564853b1311394ac96a6a86807312e95a9e9aa1e5784d42bd314bc4c426293857a569aa1a41ccd2c40f6b892d093ab215e04db2aaca6297a1a41c4348385a55706683b45483a92484754d4b5
private lemma k5_9_13 : ClosedState 0 238 (0x68026000000000000000000000000000, 0x940d850d000000000000000000000000) := k 7 13 0x27e9283b82b80f4935cc5c455d4b1dc9b17325657a5e24a2ba5d40ea4c89ca1e4957128297824a4caae6053543448c35e939250144891429c814d10c590ea9c9322352303aa468295e09283f2953b2d5090af27214b10a0a1294588ee16529a528fe598284a50988e25895e8781411c48a95e86a7607110a0b3a724c4a52bd0948d01
private lemma k5_9_14 : ClosedState 0 238 (0x68024000002000000000000000000000, 0x940da400000000000000000000000000) := k 8 15 0x4e84e892a723b84a8b102588a04912c5d2a4af0710af2a42ec9c9427585484f88b1a42cd231234542924fca1048c6f27c25c814ec0551c49f0c2824a3893e2a59d22403727c458423e88a04f84d0847d1120ba0fc08b654211f41bca483f2244509f0aa40a3eaca425c84acb28baa765082dc21d5327650a7a12b1c52515d27e165276958b34e52309f07e04f9251c45195e1463b91215e5c822c2104105d89f2bc2d2a45c8a09422e84f81243baba2464f88b2247548509054a4a48c1844951f24684827d2b0ae9094a427c45a8a8f84fd590b31094ac8fa520855754548c2a428eb084fa7695827d094fd252e4d900742747c1534e50904d51f55d3148ca38a09352564bc1fc47a461253644950947c8a9660d92129c858a62095ad61722bd3b149564d913f0714ad0913913f4c4b14942929a81c8a99552c53109da924ad0947c4c5152a4cd
private lemma k5_9_15 : ClosedState 0 238 (0x68024004080000000000000000000000, 0x940da400002000000000000000000000) := k 6 12 0x184c748c8a812b2854947c185254242bc2564ccaf27c0358fa0ac892109125793e09f1f4448ba12e4097213b16c5184b8952bcb112b0a495d4ac8daee10614125c8aa564e53b0164209d64a89f4bc4e52328521
private lemma k5_9_16 : ClosedState 0 238 (0x68024200080000000000000000000000, 0x940da404002000000000000000000000) := k 6 9 0x98a3e13b24ceb04494a8481f89d92f24c11aa7825295a2a4291f31c2ee8f9665c89084bc930146a7a5e4ed2b47c15d152e4d1
private lemma k5_9_17 : ClosedState 0 238 (0x68024100080000000000000000000000, 0x940da604002000000000000000000000) := k 8 13 0x24645448491a76041a56a08bb865d2b4bd211352368a91f13d16d4ac5251f027d4958c1f4b5a56909234ec0d6b382649515a22810d1f236a494151422a48d2b11533e5487907915205713e358a347c2ed2313b035a7695a2abb8a793b13b4849187e9895e23e15e5140ec2c5af06155428d8b47c8aa5604fa8a8f89d8830ca8aa920394bc4cc97a9a0aba6247d6305883295a761061942b2448791742248d525212e42c64ad3b05712b27c2769589d95a5c84ed212623e8524a909da56276ba91a12b5d47b21d1f0578114af4ac99a8a2ae28eb884ec534853148d09
private lemma k5_9_18 : ClosedState 0 238 (0x68024000080000000000000000000000, 0x940da704002000000000000000000000) := k 7 15 0x14f09b2bc25248c8f8b63084f818c9f1544389189d8d628caf0a792309c9b0ad2562625040a3a8261c490c2c0841a7695a520af4ad2304ed2b1851f424a113b1420be1acaf03e83f90a7583595e9484393b2920670c24682e82791a3e9420431b410e5ad2b2763595e849520a31362564242524287d2856515c2ea4380de429420d65489920c0cea79362cc8d12b0830629089881ea7648d1f08f85d5244554b10951ca127cb9
private lemma k5_9_19 : ClosedState 0 238 (0x68024000010000000000000000000000, 0x940da400082000000000000000000000) := k 7 13 0x1c49182563e94694883843a560ad4ec8f9022cc5d9a624213b4853101411c5214ad2f019d2dab48e295a429d81d48f02649f1f43aa3e48d312bc13328c5c42c95a2351f0a30f213b28c7d11a909726884ecd90a94c40af176ab9514c44c46ca72918132439512660e22b4b31a62ed3147c26a68a3666891825c10e9d883116578b31c422ca3484c5
private lemma k5_9_20 : ClosedState 0 238 (0x68024000000000000000000000000000, 0x940da400092000000000000000000000) := k 8 14 0x1dd2523e9d84f95e24a2ae11f4ec1bc31a460409310fc50a3e4949f4a41424ed234e4c7050a46629720a32564f829d2907b56cc702a53b504ac99a0814ecb90c70c715e15e142638b95153901d4c716640ab29184d49e90217218e50a528f863895a828d9b21a631c31c54c2858929a4f8934f42cc1424f98e33531028c2e9726c84aca9a7602c95229d3b1ec0fc4ec8fabe0a30fcaf27cc74a447c2053b02e49f4ed2b0628c727d3f49429c1614ad252626683f86f09c90e18c3f0a91424783655d2723d822c3f0a915a3daae638ae95913b4e4c548d09
private theorem closed_5_9 : ClosedState 0 238 (0x68024000000000000000000000000000, 0x940d8000000000000000000000000000) :=
  (br 106 (br 154 k5_9_0 (br 145 k5_9_1 (br 130 k5_9_2 (br 148 (br 92 k5_9_3 (br 93 k5_9_4 k5_9_5)) k5_9_6)))) (br 109 (br 98 k5_9_7 (br 96 (br 148 k5_9_8 k5_9_9) (br 99 (br 128 k5_9_10 k5_9_11) (br 104 k5_9_12 k5_9_13)))) (br 85 k5_9_14 (br 91 (br 98 k5_9_15 (br 105 k5_9_16 (br 104 k5_9_17 k5_9_18))) (br 88 k5_9_19 k5_9_20)))))
private lemma k5_11_0 : ClosedState 0 238 (0x42802c400000000000000000000000000, 0xd40d0000000000000000000000000000) := k 6 13 0xd11762c5310454d105554923e5499223e08f91e5497658a62488027d4326242aeea4a460ab2a51f0489521522ecd113740cc9027c43a4a48ca931447c06321d1f2466896e848244c9027cb115664a062f51d
private lemma k5_11_1 : ClosedState 0 238 (0x102802c400000000000000000000000000, 0x4d40d0000000000000000000000000000) := k 8 15 0x18c3041b4672ac5d80dd250ab2e42e4176315552446352424418a5ed610a88a226e38a8a172524914fc9f0ab0890d2368910648b71569d8732542ac8b14504ca8a2448505298a2ec7727d2b09d09d18c2a420ca52dc2e49d8398ad07d0ce5b8b95149f3441823246d0c91724f83b847d7b0438a5554929465488b4ac0b24384384ec87574a9172056a766493e15f25649c8525a2aa4ac4ad6b14b24610aaa92d58411206359ca9b6e3695f50d3b091a8a5ac28a9d9234e46854d47cb7089091aca42821cb747cbb34416e1562ed07256b2a1a94822cb900991364b9a62ac8709b27cb902c8312440952e2488f65298a3053b23e1120ab4ec9690a1232ec771230b71929d92d14525a1462daa4839aa2428518eeb582daa4951214224695fc950b09721723154922c13e9d8ab40d2b02f642a8e9392b4351d
private lemma k5_11_2 : ClosedState 0 238 (0x402802c400000000000000000000000000, 0x14d40d0000000000000000000000000000) := k 8 14 0xa482aca140405090ea89012dcd106086896e4d850c52d5f2dc17609ebf9612a49ca8e43a5200ea3196ea59434a43245092d4e41364a4c11494e5014bc14727c608284b52dc9b03054d26c52a4e4ac49c5a8304b5152b48648bb4e42d2808a9046c9329c699821825b8bb26c16e083194c95745a82ec914e4a505d8c92a4874bc2a424e46cb51764d8348b5295354c404d91212b40c49922b4881aea5a8558bd20625e0632dc06d1a4b749c31eb4a5e41d4904cc838da55a064d849808f2249b1b45e956489820fa049c7f2ac5d922305393251d
private lemma k5_11_3 : ClosedState 0 238 (0x2802c400000000000000000000000000, 0x54d40d0000000000000000000000000000) := k 8 15 0x2564f81169f93e648122a293e264d11825c86885582853f27c0da5b84ac9d96e4b89913e688698214ab1469584593e5e97209f050d394ec2be5a8ad49cb73449b4a416e16a15a2d4b726cd14d42f44bca70952dc256948a484eca79374a52b2e446c4ac9f3251509497a8381b49b0189221b53904d848a72589a60ce1a611f1fcab12527d392e41fc24460a820911fd3905ca924e49f0b916225e25e4cd4f23e9c94128cc940d1d013127c9907924e6896a2ec9b04996a2542441564286483e9824aa769585683f9152144cc9787d047aea11ea291518c2942965152f2764d87f27c28a4553528c2c29d9a65a89584996a09d9363195660a068e80a526d2f12a5b8a746d01
private lemma k5_11_4 : ClosedState 0 238 (0x42802c000400000000000000000000000, 0xd40d0400000000000000000000000000) := k 7 16 0x129027c892452523e6c824615a8fa5268850c633654507112f07148c8693e0b1a860854a49095a21a1120ad48c9789a22ab996550c9a93e38827c8522a5b9a20d15543641bc9aa2a1333644cd2322aaa93e1211ac0851046b1151210514492152963471344ad4ec04e9088b05fd211c4d102248711624ca911f36424cd12454f2bc1260711e43695e2924884ec99ad23ea42085122a484bc910249224f89787d2dd213251d
private lemma k5_11_5 : ClosedState 0 238 (0x42802c000002000000000000000000000, 0xd40d0400400000000000000000000000) := k 7 11 0x40c2a6549b24042a42664bd2505dc6712d2336480966054a769292304749940c244a94c48096223a424404b32b45d828a4c51f10911f2551d40c25e438a9840a5e818fe0285313354904884388f55d3147c9485d551026eba82aa880ad512522ea129095204ea0636494a3e4345242ae4bd312928184789c90e4ed230aba628a99a9a84247d2dcc9
private lemma k5_11_6 : ClosedState 0 238 (0x42802c000080000000000000000000000, 0xd40d0400402000000000000000000000) := k 7 15 0x4253b0932123e88694a0a1a429784280f24295a80850c9093121451a2a9d83c890897aa2549150b389f45428680a429d81620421d49540456a4209d8b6b3a2aa781b42149522410a448429422b451132a295e026cad152b3a522629084f825450a423e88748c0ec3e8af47d0904c54521459c9183aa3e8494a68815e4a84d8a315e5882124f95e21ca1484c5011f285295742869193b485090236a793b4851d21cc9
private lemma k5_11_7 : ClosedState 0 238 (0x42802c010000000000000000000000000, 0xd40d0400482000000000000000000000) := k 7 12 0x15a1524888691d2940de0be548ad4848a8474b1084a3e10e909523b849a7e9d831503252a388492305290948c08f5d42507f08713b1ac3f8ba84a425488180fe358831a448c4fc818e239a1211d1fca52b40ca18c7d07d13129523098a068e9624f82365284848f03d91b2953518cb11510b14840330351f455c875452107d4a50913109c90e4ed3527e46ccd2a4a708510d4c402c54948c8f952989220a148c8fa12474bb
private lemma k5_11_8 : ClosedState 0 238 (0x42802c000000000000000000000000000, 0xd40d0410482000000000000000000000) := k 8 16 0x425230978f624d1f025e49a024a54546cd10d114e0d10e69784590e1a208312ca924caf026aaa925364081a3648d9d3652f1ec36446d0121249966668bb04fa4612f47c8da8227647c91ab224616627d3f051a3a0b89224ed2527d03424c504889f4c4026a348f22a4d305b28d014ec8d80da9091f4ec485312bc2a4a534424c2a52509347c0ea688a92bc4746c88d9525384cc2f8a71cc17c4788e84755f26c23a36434a922f8a74bc7b03d1222b46888ea02364932cccd13b13b26c0924d8a30a98a4ad69c92215e28c61474c50d32ecb1
private lemma k5_11_9 : ClosedState 0 238 (0x200002802c010000000000000000000000000, 0x4d40d0400000000000000000000000000) := k 8 16 0x908bd29c28ebd96e12a2a690813e29d53484bd41c26a4f5530ad47c2f49cabe09918c28657cbd29c05d2f4a72ec19cab49c2ec2f4ab05ad492f4484959560bb484a74749109d0bd0349162046329c0419a24c8a12144e96e12122c22c4897a5582ec352760aa2342423993b1b4a10369435145140d6a09215641ad1d244bd27cb909500aa4e8248da9a92a5599a8a8505550515652845157713b5549b93e10e15a5383f9561751534e5db0a9a8a5541422b4b70872ac53b122768e8aa4fc9502b53b1cc2d69da7e0e69b85148751c9f06d09c9415647f04ed312148faaa54a5604292a22d2701ec87574a905c8aa172458608ab2545494e0850a13049507d0a890eae9525b811a568ab36414e39a764f8a297690828a3e84195a2a485010a568e69d96527c0ae4f85b14247cbb34509
private lemma k5_11_10 : ClosedState 0 238 (0x40002802c010080000000000000000000000, 0x20004d40d0400000000000000000000000000) := k 7 12 0x4ec9590d04490a2aa13b2152b254408538b146c0711752fea295525440a5684860809954cc14bc934347d0369562342f4a70810991264a8fe20224c2f417a4986b2544695a0c62f4992141022f52b28c8707f02a2428992f44f9461023fa2a424b9
private lemma k5_11_11 : ClosedState 0 238 (0x40002802c010200000000000000000000000, 0x20004d40d0400080000000000000000000000) := k 6 8 0xa30a516209097a869014bc8711509790e2e54903ca5e41c8a97a4f845480a5628e4bd2700ce1b455255154d4ab
private lemma k5_11_12 : ClosedState 0 238 (0x40002802c010000000000000000000000000, 0x20004d40d0400280000000000000000000000) := k 8 14 0x4481dc9510118cc10bd4bc206588bb8953341726687f4bc8702ea1a9622b48d24c17a14540c42881a1295881a0e438107206629225e8b102d695a2a5e816b6dd511c446a064381bc53a0620641cbd044a06589269d8484bd06283b86d1e53905898a162438b948498a064052f28c0a34ec7310321c40c9a94a0948e21f44891a4d4bd10708b15f1fc4ac4888b2350307f1a4b912b27203907114c3589a08c9116b21a13b03529aa992215540c8390a90841c8a922a097a1392124894a6284884ac91116819012c49f08080da80a8a4e52f40c15522a4088f96710ea4a0614f4ac97a42a8820297a0604a90a04aa12b5a2a4052b19d04bd31212408bd594ba825501212a2a06a88e22024bc41cbd1012c60de0de80a8e9584597b2c62425ea1a9384c43695a2542041262650312a3688a90322ccd09393b21d214d4ab
private lemma k5_11_13 : ClosedState 0 238 (0x2802c010000000000000000000000000, 0x24004d40d0400000000000000000000000000) := k 8 14 0x9082f65b8ab2f42dcd104182b9460993447f2dc038ad65197a22cab0458da2f49f2e51501472ac46af658c11a54a969390e8682fa508c157409f116958508a93455d21ab282dca70ab30413e22c852a55503649f0a13452b276a2847cb71760b747c2a53b5742b454ae22aa16e6888b0a91168f850a8e9589d82dc8d142a285591f555210454a149c95a1a4380a341caf93e568ab01c4479a220ca32a4a51210aaa42408518468a321cd107f13b1549f2e4068a8607950c8d2b441c21428438a7e568b957c9f1cd09
private lemma k5_11_14 : ClosedState 0 238 (0x2902c000000000000000000000000000, 0x4d40d0410000000000000000000000000) := k 7 12 0x29e4ccb7051d6527a4ca6a02bd8f5452f4ac09b972ba97f49c244bb95f13d25a8f9370d32a29daa605194f2aab585bca7ad65fd4503895e9eaa249d2b12b08d1324789505452b29eac8991f40fa13e23d591a462423c3e8d646c990f257a6a8a811e38a4e0e23a80951c4750c2d0ad20c08fa0fa29d270939731f52f5645913325e26a4ac97ab23c825e1caf224e21d51049caf04ac5b5d4875440458d63c4bd7312f24e24e4bc87039295652650d
private lemma k5_11_15 : ClosedState 0 238 (0x2802c000000000000000000000000000, 0x4d50d0410000000000000000000000000) := k 8 13 0x2361562de59d690931692d64ec9590e2d24cc8f53c4d42440fcaf4dc93a0e0a887118ab49294bd1b484087132a4a3626e1020992dc438c2a48276a7aa295a2a0ab4dc93831ab0a560854ad452820ab6753702454f292b5a768a89984b0a2a5e4ec8714f042aa24695681810e5391a2451b484b90919660f620649c8f0838711bc892ac20600c8f0891bc24a48c8904b234930869125b95e03d8931e4b31760939123789391e55838840c4b23c12a11c38922176468de11204d0f2a891a49824c892dcaf0ac91e10756479083a4e11a24cb72247d4842dca889992b12c5d84dcb513b26eb597f45424c4ad2f46c83849c4ad6b5149b8539650234b74cca389611e5da1a2568d89389341c7d4a4c1
private theorem closed_5_11 : ClosedState 0 238 (0x2802c000000000000000000000000000, 0xd40d0000000000000000000000000000) :=
  (br 106 (br 130 k5_11_0 (br 132 k5_11_1 (br 134 k5_11_2 k5_11_3))) (br 130 (br 94 k5_11_4 (br 85 k5_11_5 (br 91 k5_11_6 (br 100 k5_11_7 k5_11_8)))) (br 100 (br 145 k5_11_9 (br 142 (br 91 k5_11_10 (br 93 k5_11_11 k5_11_12)) k5_11_13)) (br 120 k5_11_14 k5_11_15))))
private lemma k5_12_0 : ClosedState 0 238 (0x4c8032000000000000000000000000000, 0x340cc000000000000000000000000000) := k 8 15 0x12124a4687d11124a1321f4242889252b53727e4b8929212bc27c594ae94d13f4dc13ea392b4c52104b88516427e3d843d652764ba1213124c429529280f29b93e1ec1ec21e3b8ce98809b5e4794dd21454b512502b4469a288a960b3a829882955709f51d254ec15a08d55cd125a8880d7214d156c15ea993b4c521098a761652ae42ab692868827c7d16a9088888907d345314553707d03e93206920ca93442fa348a71492626895a1462765389f2d428aa485250922452811a988a52846887d50422498a6a1ae21d6529a8782155b03295e59a4a9597614526a4f84289f11e5d8292b4912294af1412d44ec4f8ab07b2720969f8428529264f84b9565680ad5542647d56c850132428faad8d25d82564f9265984dcb30329125295e9285e537454cd
private lemma k5_12_1 : ClosedState 0 238 (0x4c8031000000000000000000000000000, 0x340ce000000000000000000000000000) := k 7 13 0x13325a43c29a08f962aa93d48c954d413525aa4a9a05346d265490b490928225a54a9244809922d532121165ad411eca143c1424a8264b5854aba4aa7a14214e2c45092ab0851495425234ac14e43ca495213943c27a25460417ca72ba45a7291a565c85f85ca5644423e444b92a4b703694d1164f84fa1e08d1528f95e2462465f89184ad0f27cb1284cd
private lemma k5_12_2 : ClosedState 0 238 (0x40004c8030040000000000000000000000000, 0x340cf000000000000000000000000000) := k 8 12 0x4248505f8bb29c1ecab5245780999222b5492fceb0269d625c25c759121d63ea6a0c208934c1f4ab2c41f4b54fc9f0772560652344ca920825243b89329c4aca495e0b51623e956548504af18f15147d35047c8f0f64487112f2662569c922072096244892a4212bf84cc21d095fc1f2b549025da324411e3295207f2aa15695895a86b297324d3f2cc42425cad16a0378969f90f04fd652146253b2c42a24796a5384d49da4605448d29c58aaaad976122137256b297324c2eea4a3e5982d4549662860d42fe5892f12d232bcd1
private lemma k5_12_3 : ClosedState 0 238 (0x4c8030040000000000000000000000000, 0x40000340cf000000000000000000000000000) := k 8 13 0x29209f06529cad15e888588a895e2cc9a854a7291848d61027d352bc48cb334515056aa65243450f09f9a20a8959424d11529a854a7291827c91ac202cd1115ebca6a48cd1455370a4942266568568514ad54c2124689995a13325ebb942a496605795a21244563524a90ad16a0971324f8ad2bc22cb30264acaa69a8a89111632b29a9674dc4bca589aaaa0894d49bac6a497668a3e0d1008d2ec579322b569225495142cd0902344c97e11257a9214a056af22de286bc8325349fa924482ad3f2849f0212ad8f6224a7071292579a287811e6b47915a6882244382a91e24cd1155425350b302c44d2cd611612b53948d2b
private lemma k5_12_4 : ClosedState 0 238 (0x4c8030100020000000000000000000000, 0x340cf040000000000000000000000000) := k 8 13 0xe6132242424932a40fc2644095e5d822d1f05715321c4f95e24c9714527e1334dd1f07511f25e36a2250809f4244c89a1761fa3e69847c0d6278571d47b091a661494cd9915b2c63f88f2b424c50a5609f1c40fcad11e4b848498a6e12b58c4dd210ac9322c5510aca92a2a3e23e5097624a0975ec27cbb47c23e4cc9904d2b51134c8d07103d89a1dd1f14211547c5090213e2b41649589f1d4054aca928f62b4910531e4930959255944dc36a849514f49892547c8d2d42a6555212620aea7a50cd3152979330d312e13625c69afe07e1764ad7f17c0d754c919769b84dd212665ca3e15a26e4548f9732d49304f97615b44422256aa64fc3b2847d
private lemma k5_12_5 : ClosedState 0 238 (0x4c8030100010000000000000000000000, 0x340cf040020000000000000000000000) := k 8 14 0x2ae5d815eae94b4252b02bd57425430ad0ae9769b8554c786a895584af4ad450a885444f0af54c2a4bca6acd8a2ae25d8a98a98b92d2d1aaa4ad310bb15e1552e6578578429762d2aaaae12e15ea38279769da6210a0a71532ed6d4ec26e919312bd2b48415e4784ec8512a44856cae91e135282908a7a62d495204192e29c8515a0ce08925c4990a2543513b0410b52dd3f23c1a62bd7150d091a115d27eb0812e5c49090a235b94c4b949413e4b852d2b2a412e8484d44c484ae25fc972b425c9893e69826ab492e2a25145452548c25c9d825d9b4dc2a291a4a989762424c426a9189b84f8bb624d4a624281d5232545a95e8f852cb89354c40b55c49fa6297813f4256521414322c8516a57a4a16a2ec13560484a464c4af4ad0f
private lemma k5_12_6 : ClosedState 0 238 (0x4c8030100040000000000000000000000, 0x340cf040030000000000000000000000) := k 8 13 0x14129ab28f61ae0a73555b4dc0615653709a0d728e9d95717c1764ad3b1ec51c5792e9889f93509f11e2b61594849aa76988be0b742414e26c8d16ead8ac854a76988f60a1a7e4cc8502ec8d16ead83aa629d8af25d25038a7a4844cc908998a5a7a4854d13d26ab492e1ae2964cc2ec6b8be25cb91334953147c4cc9e82289894b27e9e82289a0f614e408935c405124c9b5fcad0908ea11f1424b84d50923c810970b3b1a5391a23e12223ca92125b9760ad8f65b810c83142538574512bd2b48c26e4f8d704f8a735d6909f07b13e13625c47c9f1263a84f8971f45844ec8fa6240ad23484c4b704796e27cbb2a412e2556113127c499728a8958a08ea1351434c5151634949593e24602590a1dd254245c902056565494852350f
private lemma k5_12_7 : ClosedState 0 238 (0x4c8030100204000000000000000000000, 0x340cf040070000000000000000000000) := k 7 13 0x1374841ae42a4a44423c4083790e2dc2965152f1574ec2924dd4b28a8f81348716e9088892b43c5109da2227692843895a3e2152128a43c7b0810a11d41321caf24f46d4c42125786944523c08b1944313124247819c6929c9904308523c8d0958848ca1bd1f0650de5790e28a4f42847b25e5ba4624623e49549027a760d29ba4210f23e1f8418f6438438918484450da13843916a99322dc97
private lemma k5_12_8 : ClosedState 0 238 (0x4c8030500200000000000000000000000, 0x340cf040074000000000000000000000) := k 7 13 0x1062a8850971164088729c0970f48d26c1f4268af27c2964388f08b04c46347c9d92e115214872e44ac1310f52122a9d94e0de08791226c1710e4293e0478863285388f25caf26448c48443d550a735d3704da6e5251f0af03d47c8aa7a4882256d0690872bc751311495b48510f08f023da310caf10a98857a6e05f23c5ca3e3283d88905386a4f48708314e4789f234a9
private lemma k5_12_9 : ClosedState 0 238 (0x4c8030100200000000000000000000000, 0x340cf440074000000000000000000000) := k 8 16 0x5513612527c03b1a41893e29c3d19c13e0789b91f04d0942e8ce09b1728f911564224246a294e12e224b915448c2d8da4c8a988f8f626210e8f87e06714420c6d1a4a901791e27c1235448915420c2560ce8f9114c4d71b4a10419321ec9100045f0ca12e4088d29c21c25c8d26c052418c4d485315b48914d6340de25c8917207822431a6e0cc912a8844a8a8f89289092571d491371371351119c2bc11f4c49aaee08713457aa63182620b91226c9f564990318b606718c22a9893e9b806f16d6f43d2b09706700b93ec7a6e8f94216e11511229c9f13232858cb72841d48d2a414917d2f10922a123564630aaa425243b4dc55c9d92f494292448514a5a46b7a564890a13609a4f81126b89a1065b84ac8526e17c9f2644bc8f805f4bc4921c4f80f42b88754c97264b90b290a06921c5b9060624695209f4dc21e454d713e2684081796e35c832847d
private lemma k5_12_10 : ClosedState 0 238 (0x4c8030100000000000000000000000000, 0x340cf040270000000000000000000000) := k 8 14 0x4291a264ad21e0f20c64689592611a2b49f2a41942e827a1e90212e4c84b81e9022a44547919425c950ba6a82648909293221d0f1064281a53112310c09914d3321e4b95a57807152c9f9264b8116a392e4c834821d0f106428428ae8ee25c8d15a4d9a61310a25684688aa6248424c0f48d2b452c4fc8b264116a193e4b9ae0812e419447ca104d2645c90a08348c64448d3d454951232b427c25e889234f49284f5230ce95847812c9115a8f85c4ad4c44bc20d212464952b1942628891f0ad2129194202590a1f49f041a4248c262a5a3e958f25481262647308f2144948f9225688f856a762220fe2b448a761d847d6309515a9d8f64f9a62462220f6c6850848c3d8ae56aaa2762762145f27d3102445caaa27c85013c854cc9f95a9284249512509555491024a31aaa4887626614b5553b27d1f25cb7
private lemma k5_12_11 : ClosedState 0 238 (0x4c8030200000000000000000000000000, 0x340cf140000000000000000000000000) := k 8 13 0x850ad1148a88a9252d44943e84c875a661128795a2942142148883da3e568b12dc1f4188494892c4bb08fa7a2ae9289291f2b4b54d4504276429152dc14947cad14a24a0854948f95a294b70ae85450955c8fa4a2129e96a9a92a0988fa9789795a1334944aa3e4b426a4c45682c9729789982b53d26291a5a07e09e3d8849768faa625e4948f84bd1105589a099102bd87e8f95aa484f4116114ad16a2923b8b78b692a5a9f96625e25a4d55327612e5353304b972046a2a5ca9e1765a8498b114628e12f54d4f05f12e999722d423e5a9764581325d93347cb30b527612e9993e9884588f88b1f44bc9504cc8b1663e8ad8b3254b10bf0bb22c4f8269665684ecbb07b574b549521
private lemma k5_12_12 : ClosedState 0 238 (0x4c8030400000000000000000000000000, 0x340cf340000000000000000000000000) := k 8 12 0x4b4b505cca096a98a2a0832dc4c829cb7047c89234bb44429c22a43ca72e42628a96e9f9520b715e16a4cc9f4c40c247cb71721394c4849520a685cb26c399d27e96916918988a985c8a694f4c48b1529696543d2b0aaa560af42425d492fc4e409311675acaaa85e4eb52413f25c3090227c12eae82555d2725489f5e40935e4eb5253709993b25d1f2e42ec1764c84927c458308418ca0a724c268fa23424c55ca49322343e9160beaf2348852a44e42766b88fb42309025c827cd706b8b2538578d72e425648c8b2fc714c521
private lemma k5_12_13 : ClosedState 0 238 (0x4c8030000000000000000000000000000, 0x340cf740000000000000000000000000) := k 8 14 0x2860b69b90f4d41ec4b45984c92d28aa9a3e43cad14a22a16609f15690a5643cad12b294a312122a16c13ea9813e9aac6166a98f68f80f64f8b347c92a5611a2550f2d42cc45459843d8b4ad610b356425422c4304193e2f88f96690829425e45a1e9589882645f8794ac9b912455210888f2284b328c1664f84282d49f14e2f8b348412690a2a1468793a16522a22a9b8a191547cb30494a34ecada424b97208747c5aca58528870a295b04d54c7b11ed585152f63d0f0449729083da4a95884834a1e49416c097494851312d4b9044aaa2629295a9090227a16c13126511088942b184851156d3708705285f17e3d88b03687e4baa68f809e5fa3e4952b2ccbb
private lemma k5_12_14 : ClosedState 0 238 (0x10c8130000000000000000000000000000, 0x4340cc000000000000000000000000000) := k 8 15 0x2ec26a59a4e11f24e494bb09aa42494b325c16e2353d049a7a908578b705baca11a5886a058b3e1f89f92edea4a09727c4984fca71662ed250b149c8fa6e24ea596a12124c0eaaf89aa6e494b10a11212d447c972dc2c42c45b90626e5084955f47cbb08d12613a15aa2935284b348c2b248c5796208110e2247b085494919768785782ed5d50408d0f2051594d1554b50579a2152345470d15650f19b1664fd3749424c2cc1529e8894dca1092ae64ecb504c829c61235492fd2712b0ca9429b85552b5041664dd574d424c9da4a9184b82d4bb34495a3e66828e4ad2513724247c9f2d40ab1f45a8ad48423454a4a1528797e25628e4dd2108912e8f8142a9a56879766b825c46a6e0b52bc5b848c9716a9080a719cb12d53525406b4dc9192e08d49423443d2523c43c9b2ac2823986b0af2923b890a3e5f9522460244292352124aa4826a9ba4248c12ea4a4e4981129ba42494af2ccc1
private lemma k5_12_15 : ClosedState 0 238 (0x208010c8030000000000000000000000000000, 0x4341cc000000000000000000000000000) := k 5 10 0x25a155334688b8841b1217e22c68a960c11aa5fa86a292d48c52d2905155548d3b
private lemma k5_12_16 : ClosedState 0 238 (0x8010c8030000000000000000000000000000, 0x200004341cc000000000000000000000000000) := k 8 14 0x1a65689bad659417e4dcc115525a56ab20953054d01845734c2dc1492b46134c7b043a5a4dc11e9693734c668939825d821d2d26e13d2b4cd1493056b54c3041665f85f9373342664dcbf1566082bc9692e6aa925489e83acbb0751532b4b352427c2cd670b354ca11331330588ad1a42c4855c54503d8b125d3948c2964e57f0ba93e1fd370b725414b4cc9da8a1162cca6a7aa9826c2848d0214972842149127cbb04b8332444a8b495a5b8488a995a17666966a485b8389620998bea285a4b7166a4824d231d69295a092aaa5b92ab89a62761a62bceb1660a589baa2a692e1512ecb354c25ca789195f50c9da4a5a9a217634464c534bf4cc08d5253b05b9a21222a6568b54f42fe4ba66b983ad33554d30d30d712934d93068525564a49820ea19334d550bf0d30b5344b305696660ac64ed6903556b16b5fd5925275a6e17e0525692b458aa6698d54b521
private lemma k5_12_17 : ClosedState 0 238 (0x40010c8032000000000000000000000000000, 0x8004341cc000000000000000000000000000) := k 7 11 0x9b0f605994e2fa4e0a72424287b25c2cc418234b12ca6886885d1940d20888d254cd0a316612a4b9822ec25c27c4d91e2aa5a85883ccada8e4acaf33406124c02b23d472ad6306915e998a79294acc115b15b51c959768792d
private lemma k5_12_18 : ClosedState 0 238 (0x40010c8030001000000000000000000000000, 0x8004341ce000000000000000000000000000) := k 6 11 0x46aba585a125204ec9366c7b02c69db024a4112c535049cbf1a64dd472769092a13f2de8789aa460892bcbf0a50fa5584ac90aba21ea481950f5948d2a412235d57155246498919372bcb3
private lemma k5_12_19 : ClosedState 0 238 (0x40010c8030000000000000000000000000000, 0x8004341ce001000000000000000000000000) := k 8 16 0x16627e51c08d3ac5984a0e56507b2c41dc08123cb349dbd0931352cc5b8a2aa84fcb116626a50c302266b293b4d49f8214af16e2881662dae21669f86aaa96a4b85b8488b1176428ad15717f12c1d4772d44ac4ec7b08f2c48312b04fc971529d9622cc5d91a9181164295e246165214a72d42924284ac852bcbb43c4cc0114d49511aaa804aab69993b4d41ed2b09a94e2cd3f554b51350930b12ac1dcbf12b2bca90114ab4fc9f02b6b290a538af3450f0970adaae4ed3525604a8b32ad574fd3705313b624d08579332764e5711810ab17b24c57aae4ed351390a8b024ecaf4ac16a2c4ab1669fa466680455715715766c7b1371d64f85881dcb126c26eaa9761362dc0ee588b7024cad1363d8b157428658a6a9da4626a759a21332fc4cc9dab690803db5aac92925a9b868a463b96669804ac8d13eb290a6896a06925c21e4b4971665684696a5f8959372ecd7
private lemma k5_12_20 : ClosedState 0 238 (0x40000010c8030000000000000000000000000000, 0x48004341cc000000000000000000000000000) := k 8 14 0x27c2944ba961761560bb27cd3175335354ec17eae8574a1ac65a54102b4cd17e52a969580ab3cd894dc5ba7e1324ac4ac29d3b0504a51665380f65aa6a4b9425d85a85a8b324c6c8a08504bb0af2d4db0a495b4d4949660f616a339525084dc5a95e26a5f89a9370f30eaa09664a84dc5a8f60a9254692b4cd02cc8d25c26a4b80935953525c234b355412646a6e5a9a29382764995a16607d2a44ccad2fc5d9ae1661ec2353703a84988d2d41c49a9669b92e16a5a42d537266699a20af344db48416327d370554d32b403a9669b92e68a421662a69993b4b511
private lemma k5_12_21 : ClosedState 0 238 (0x200010c8030000000000000000000000000000, 0x40048004341cc000000000000000000000000000) := k 8 18 0x28612a608594c15242c4579a20a10514a156c7b1824781ec6912d2348702fe5d8b15144b57d26a448a52bc145234c128c1762948927d5305a4c12743055501626c8f62922bcc127eaa92a1b208b1126c97e2eca1504141334a108b04e535282668bf2846042fc2757167417e6093f5049c92aaa80ad254cd09a912609560349562643659d2729a80a19330764a8a9304b4aee44a825f84d42fc2cd41594cd2854905fd3516a509a29380f61774d4a0916aa99a0469620aeb1a3654113b4e4cd0830860af1626c97e2dcd503224690f504a295e60aaa4a824c9526a0269424ed393342aa5f82fd45254d92b40579062a650aaac085a4a10c98348b1604af276aa8b481a458b0257af29a80a7644b116e9da8a68a460a0956468a90608674c12bd55254292554c12b415e919a2908be83346095eb68504668d705ab023656d1415956128529
private lemma k5_12_22 : ClosedState 0 238 (0x8000010c8030000000000000000000000000000, 0x40248004341cc000000000000000000000000000) := k 8 15 0x542cd5b574d1050850aa66882c4599a2aba7202bd5d604a892a0d53cc3cd910ac95156d55024d812bd79345350a90334b3554955041120ea668d5524182a481823357911156d554d49508d15a254524cd2cc2722d8588b529c2a64b9232ec2ecb33452709d1521753045986a8b304d47b1d65f88892e0ee699822d5552542925649a97e2b21112cc40aaa524c1054d1155454d4934cad03989734c20caf02a6cf92756c972465d83e80fcad0fa4b81ec24cad5548d2cc2f2be8a9ada07d122c28126488856157d0935b5591692a215ec29794d42bd552d4d14842a42ec2cc0b1134b31029090f34cad0bb04d4b3444d32852d066827e608d34856d2b529
private lemma k5_12_23 : ClosedState 0 238 (0x10c8030000000000000000000000000000, 0x48248004341cc000000000000000000000000000) := k 7 16 0xaf0ce11a334334b32fc15e334db2d42a6608469571512762ba4fd590b992e34d712c4d10669661592c4599a29c82de1263542ccb113ac883345f95edab022eeb8857d815e4950a70b10972d24e48b1d65785985a82694257aae0752c53b3453505cd5525415e4aa6aa0a460a126a444b31492fd2d13f1352b529
private lemma k5_12_24 : ClosedState 0 238 (0x80c8130000000000000000000000000000, 0x14340cc000000000000000000000000000) := k 8 12 0x2852912d54ca308d1311125197e1291ec54ca5a5e25a4a58f04397215a308465d91603b84d504a6a560a14fca497226212f21450a565d952055a9a9584d84093a2ed2f06d11296897854a7e9285da525e85252f04f8fa9583aa4612b0a74fd3913f5242f5594942bc0615349fa564f84fd3715d13f4940ed334aca497a9499a0a72c44ac44d232ec48cbd0544b50b52f4a704b957292428bd2ec4ac56c972bd250a714910615e4b9760d755cb54c4d101455e53316a9581946f133235492f42bc11aa49520b793f20426c8d08d09b14e40956a4815e28d9f0fd2b2f5251254c4c1
private lemma k5_12_25 : ClosedState 0 238 (0x400280c8030000000000000000000000000000, 0x14341cc000000000000000000000000000) := k 6 11 0x2154d2e45d865d3f2920a9a56468ab2fc54c9b9765482ae59cab4fca697a053422d234ad612e42d45352b4c4d50529521525f8524ad1725e9b20b54d415a4e53f159089535492f4d3
private lemma k5_12_26 : ClosedState 0 238 (0x280c8030000000000000000000000000000, 0x400014341cc000000000000000000000000000) := k 8 15 0x3442ac1a2458da5e8508689622ec61c5d8a554c19a604bd05faaa6ca4619a2f4354b95352b1410b109751cacaee53533017e2ca5aaee508509a2b08608a11392f44fc9f554304a6a920a52840bd30495142aa812a5f9820552fc5e8554bf18235c89535490a116268a5605f9b250814e2fc669b24a89c97aaa81a6c094268a469a89593f091a5616c126584b515a2725e9561410d44d458d2b23c3e97e17a5d99a1791491dc12a14e21c031844c9265485655104ad77235492f4c103353f27c5249c8529234d4272c284e5850953f2f4d305d9ae68a4a0b50bc97a0b296a304a9584a0abe9f82f4d10a71a69f868a829184e4bd05eaf20bb16a3e85ab02b09429aa2a1721726c83b85392612526aa482154955cd71aa15610a5f9b254855d3f1aa4f805c832bd93609f214bb55c1a692828ec29352144d4a12ed4934531
private lemma k5_12_27 : ClosedState 0 238 (0x40080c8030200000000000000000000000000, 0x214341cc000000000000000000000000000) := k 7 15 0x9fa8658d571310ad1432d53f27c0fc48d390254a412f11ac491211a13326e979476242c5712e44cc28ad1a46948529234e40b290e4da860bc916a184db1691ab2ae858c91a520ad305591334e53509b08f2ac4bc9486b81c48d574668da08d574669129f85655b28608f1aed691a15ab2982a497a0b116a3d81fd4906f097aaa5c89f2f42342c8b92d412355c772c49b02f57f21c554264d704f23d5b2ecd1
private lemma k5_12_28 : ClosedState 0 238 (0x40080c8030001000000000000000000000000, 0x214341cc200000000000000000000000000) := k 8 13 0x4cc3526c04f1bc5fa929581f40371f563246bd95624c2ac5f8930692bd350af4ac1023289515a235492a455c0b89491849b55c771490a928aa39372bc13f5cca4926056c2b51c9791e12621cad2ac08a66847866a6a9789aa6e57ac61460194cd23c569562ed490aa99a0a088a66ac6544af4ac1a40ad5e4cd12e57a666d83787901bc8126c5d82ac51ac609b5ecb8a666dab2089089684b288a2ee298644711652b411412aaaa5e2c8388d225e04daeeaa91a448de11214556c9591e55a921362ca0a92ac6dac648c8f4a4bd
private lemma k5_12_29 : ClosedState 0 238 (0x40080c8032000000000000000000000000000, 0x214341cc201000000000000000000000000) := k 7 13 0x594591520b52bcb1068a6e112588ad0b12ac26609cb46a393756c9714a454af3341632564783295214a5a95625e26e08d0dea495156c8914a57858c9591e08f22a2f8a52541b45295a5197a0a551c9b828a4ba8e4bc9bae604787b67cab951524a084b85148f234caa8e17aa784bd5d4dd5b04a54f28ac28aa95126e5055b4acbb
private lemma k5_12_30 : ClosedState 0 238 (0x40080c8030000000000000000000000000000, 0x214341ce201000000000000000000000000) := k 8 12 0x12928c10a9884b55f1634a53f1294aca90951492565497e056c7b22d2b2ec256949590559722b4a915b2ecbd091956050d8148c5295e958b293512b0b115a55a7e4f81ec93077162558524772fc4ac225492bca904aaaa055ac648c8f4a4ac829c9f912a497a6685c85a93617217215b2c42a4b5594850790e62d4bd29c2562b64ac8d19ab78ad92b0a792f56c95a9217b56d57214246448919151bc5a97a5d848d59067d2f48c8aa861732153108b0852e4112398633342b2458632f47909510227c11642962256668bb20c0b15c595022c6f2c4770b8949214569724b840827c9b564b52bcd1
private lemma k5_12_31 : ClosedState 0 238 (0x1200080c8030000000000000000000000000000, 0x40214341cc000000000000000000000000000) := k 7 12 0x26a28c4bd5b0a90a11520d216f1bca11526d80d22152f5bcd12ec0e21124e8ad36cc10304b7a5eaa972a48538ab04994e2bc8b09494e2ac9f0a690a2462826a8a0aaa4d48b02724587d614852a4bf0ab304d90bd94358406ab06c394e0d51b6c1a9eb3859cdfa9e1b25f8b550408b59cd548d2d
private lemma k5_12_32 : ClosedState 0 238 (0x300080c8030000000000000000000000000000, 0x1040214341cc000000000000000000000000000) := k 6 10 0x13f04cc9faca3654f15d0c12f4b2a8ab682ed4f0db17e0bb53ca599ab09421821ae604a684a84f94ab69b25c85ac9797a2e4152bc85f9ae1612545691e6084d49509aa665757953549
private lemma k5_12_33 : ClosedState 0 238 (0x200080c8030000000000000000000000000000, 0x1140214341cc000000000000000000000000000) := k 8 14 0xaf5e448d5504bd235e4044b22b79634bd555446040a1a465397e304d902d4cd179304af060aaa6c95a14a1b291942050d812bd233456106f17e1a126429c578de4a8254bf0de0de28255ade282b0816f2a6c79774bc4bd7f5e4a0ad2448585331692c244a9aa484fd7d06c83346a9b23d97e2465eaaa0bf1763d80f66c97e1350d719a40b025dac20f6a494208522c1bcdb02987f1231bcd91b65e89185290613e2a4a133448c26a555233646b97e5680a4aca97941284bb0334588a257837853b3a5ea4614e9f9a216d53414d365236041ae36a925ca7226a26a4e4ad0a49122b4bf1552e42ac284bb05faa65c844854cad2ec146528aa949534b922c17ea994d2f4d7022cbf58419f5854d02dac1916b0a465c9aa36d2d
private lemma k5_12_34 : ClosedState 0 238 (0x1000080c8030000000000000000000000000000, 0x240214341cc000000000000000000000000000) := k 8 15 0x34c14b25a4a4a7364b902648b08b5e51116a0bf16a6aa969a822a4bc969ae1166a9723040d70c14dd571b2a582d25794e91a6a1ae0c152d35524a90aaa9207756caf03c827ca715e4eaaa355110574852864e4af48c15eafa2a26e18c2ae9b81aa4f8c6b9a9615d05c9062855563d5b13715f25e10a355710aaad22a53518d2f2a4a9630e5143a88508509d355710c7a5eaeab688834c871422ae57a460abae2a78aea5e1572844bc3557114f4d51152d152ec11aad94305d9aa235230aba861526a881454b505daae08b574a195e03bae65783b84797604d15caf55d232c4d10af01ec9b2969796a06526c09a4e9120a31bc9995a04392e9989ba9694826c54ab611e2ae19c1c47f1ae4da969784fd5b013c9b12e49a968a98214905f0ac4ba6e51ca7805c31a2b8ae8de6b8aa91e9785752f4555b0b492f28417c2340a12044caeebd91e11a438142688a95ec9f4454b2ecdb
private lemma k5_12_35 : ClosedState 0 238 (0x8000080c8030000000000000000000000000000, 0x1240214341cc000000000000000000000000000) := k 8 13 0x7b07b1f42bc2d47b58c1412fc7b50c2bc5d852cbb5a42bc5daf268814e60a920db56c2f5532929c80b52bcd10952f5510d10b92a28882bc1064389f2ecd14e5534542ba605790bb17a8894102ecaeb222a2bcad2448444ac94d2242b4c155409963d53525354bc1826d8368b9051a7e5480ac9f0a12ec609b6b58ae84f9350cd36d61165036d3f3345fac25085e9720a74fd4958c0cd1825483346095a6dac202045e89f5ad3f29d4952c1655254d04aa921af2f2b697528458c58cb99935acd74fd334a45ac2a4564b554c29d4305e9720a92e4145215492f53f4cd2d
private lemma k5_12_36 : ClosedState 0 238 (0x80c8030000000000000000000000000000, 0x9240214341cc000000000000000000000000000) := k 7 13 0x17b1ecbf16a0892725e8b53445540c0916554b92f409b34cbd16a68aa250406c93e4d85c953153224529165e8a944429cc58169224bd444a09a2525354bc069972a897a14204589b2e45aaa2504af1a668816b34c2545c9aa4597a1421530975fcb3b020f2ab95e17a699a29c80b522ca12544e414e9c941255550bd0b50c60145815e4b116a4595e0ee699a29aa4616a4fc27e5c8b52a42b4524d31b22722a6b683656b5248b2f52d
private lemma k5_12_37 : ClosedState 0 238 (0x400100c8030000000000000000000000000000, 0x94340cc000000000000000000000000000) := k 6 11 0x8b03687f4f49989e8b2a6e116999ae5989e88b007d2cd6d2b5371334f4d71aa9089b811a2f650a9e9b85ed374c4bb36c4ccaa809da6e6b8d953d612b535
private lemma k5_12_38 : ClosedState 0 238 (0x100c8030300000000000000000000000000, 0x400094340cc000000000000000000000000000) := k 8 15 0x9f126a49d68f8a5a5e1152845684543f88b2844e93624247c47d4d0a584e57f1c4112aa9695251f3ac1122ba2a4f97a10a1ae47c8997a0890520672248d264169524892f49f0b4a6e04548919c0f62b9ae9ba5e2d214526ab49122a68aa3e10a235312840a24487d05551f07b4c48507b28497054d3127a9791321c2629781447147c8f2744c404ca5e4855b1ecd71350a2a3e4848d25cad2ec5a41aead82cac6908a995b4c426a2aa9cab60a48eaae89aa2aa185085f07522ab9a7a0991424387f09ca425256b4dd2f14913709c8e275809a4093e5dac62f222a0296accdb466c4bb54d1f04c8a135c1322c95a17b47d5f11f4dd332cc0c64f8831131063e816d31226115584226b49394d4b38fa50817c9711f1554853d09744c114bca6256815aa593b47cbd2dc08d2b49713a09baf28f84ba2625ec8890afa12e2344eaaa3284bc9d05253926e8f92f5944c585214276988a9a3e1362652f454b9
private lemma k5_12_39 : ClosedState 0 238 (0x100c8030200000000000000000000000000, 0x400094340cc100000000000000000000000000) := k 7 13 0x4595a047c98a92b4856a6ebc9322929988f810eb5a8a4c898830ae69985149ba664541ac09956c7d63427a50d8d0b411e1ac992aa0875ad371652f011e27d155e49947d531550292ba4c88fa669a9661371162e65a47526a116aa95a09b9328a81912724b8a34f47d15a408b59165c814626c812e4d54845248982b48905755426d4b226ae85249aa9657c05f9d6a4a965cd1f12f50c14d374ccbd
private lemma k5_12_40 : ClosedState 0 238 (0x100c8030000800000000000000000000000, 0x400094340cc200000000000000000000000000) := k 7 12 0x3053105493d266a984e54f0bc932a989ea669aa3e1574c405692a2f5614d53344c4c52709988f9ae304b305302851f35c990a10993046b9522f5490235492a44a856d4f2666b85e9aa9082544f932131242ad91353d354dc2a690822c9747c9b825c56cb94845e9aa1370792929a92a608d955425c6083553d2aa089a7a668949b24f8988cd1b254a6a1422266c8d52f54b
private lemma k5_12_41 : ClosedState 0 238 (0x100c8030000002000000000000000000000, 0x400094340cc200800000000000000000000000) := k 7 12 0x23e176908508d712712727a9a99a304304b95e40609e6b996752417a60a4224e0bb72c525ab13566d6304555129a9a86da42ad9135e44a42ec4ecc14856b29c2f42caa6931524305214cc2e42b45e99a0bd2a4c10ad053a5e152ae9760bb02d9125e94e4cd3708a93b2ed3d36d4b
private lemma k5_12_42 : ClosedState 0 238 (0x100c8030000000008000000000000000000, 0x400094340cc200802000000000000000000000) := k 8 13 0x36c9f1534e4a395e0fa29c0594a94849895a13e4c9b615a4d9a259822a6daf20bda424c4db166a7806f2343d95a284db166538296a488aaa68f836d5b13954c292a59393cc2a6a5b2698828abfa9614c0c6b994b26a142166c3aa679a4e1392145a46902911a4c82d8af27521344bb0455532cc53854cb308d13a6d824e2cd452346aa924486a94f13314ea492a1b62423e8b69314cc5395a608264c103e8b22bc4c4939766880af16c5da622ccd1152a48ad859429c8d132ad8b334454c5ad5b35454c328226a7aaa4089992a2a4c1484b9
private lemma k5_12_43 : ClosedState 0 238 (0x100c8030000000000000000000000000000, 0x400094340cc200802008000000000000000000) := k 7 13 0x1ccd114a578ad815a43a9e3e83d94e08faca3282ea2a05736c2e81f53915a3d9520db2b4af03502602e3a8ad274d12cc14e5980fa2b9666b81ec6f13529c4bc938155850949936c11a3d89791515c06a3d89b1bc06716644a5e0ea0e63e8854c48a93e26210a408992bc19a9a94e6897609aa5e454998de1614d42cd4929c0ba5986b88911a5d88a99a6897a14935cb9
private lemma k5_12_44 : ClosedState 0 238 (0x200c8031000000000000000000000000000, 0x194340cc000000000000000000000000000) := k 8 13 0x266a08296318f2245232fc2820c69197e9c814625d3324669852cc10418ab56c4ba662c20ce88253aaa9191f2fc2ac0f69580d54148c4b97e66a6a11f022aaa9197e15613529cb10215232ac5197204aa7a584a0a4614b48c56ca5a6a2a652d310aa8f61aa29638a469caee13256c52d3151c2254f2fd2b22c04110e3d94213d254b281d57512b5954913d1562c41941ecb72b442a6a5f89982b5334b413d25a9193b4e4246ae92d4c52b05f92d22c30a925c81234ad3d26a5f8b1334a911f0a50a52b44a9562fc12a588112aaa6648cd30ad9125fa6a13f2465682ac5fac2524b94b4bd
private lemma k5_12_45 : ClosedState 0 238 (0x200c8030001000000000000000000000000, 0x194340cd000000000000000000000000000) := k 8 14 0x5845453b1330ad47d4909b14e14e05a932518a74ecab8ee16e2345f92613555434d3747d2104c96a11e26a494935252b0a4a6a05602744c8faa998925c1ae51d312d537099a3e09fae64dd3b23e9889b899524d30930b99260539261dd5d4ed311d291a4240809d8d224ca30568d26ba6e4b80ee3ea8252c0c246806e48c4b1dc7d2242561148d2e41f4326159e64d9561210568f6235491a41322354923e3b97e548558a70e92d413a184d301991e1fc4a96a9a80a95853f26a5582b274865554b50525a115d2929d93f234d349429c4fd25454bd
private lemma k5_12_46 : ClosedState 0 238 (0x200c8030040000000000000000000000000, 0x194340cd001000000000000000000000000) := k 8 13 0x508a085a4a158425648ca14e425d252c42464b95a266276544a0a560ae94b20d2b2669a8b089fa82929152d427c20c1063e93e23e4aa6a08b0f6b2a561234e49289aa2a5e84d495092a7e4f95a1162844e41ec27d612853504ba460e2a0a4a589560772544cc928555252b44948a825450a6a34551079584b508a8a60a64288f2f49f048c8fa72494d109ea925692e6989c93324a0a1454928a4855a3e4a88f9529a826a1231ed39604a102c8b794156c7b099a6a44a929582542724cd6129250a6a14a48d25135454bd2fc2fe1f87b0a123c296bb94f29c14a9c9250a10a14ac26e4ca3e4953527c2d45088a84c9a644816ca1054c5b2852311508a8d29a94947c48c5aa4a4b820d2b11a27ca734404a478a72f4bb
private lemma k5_12_47 : ClosedState 0 238 (0x200c8030300000000000000000000000000, 0x194340cd041000000000000000000000000) := k 8 14 0x850151a4454998f20338be26e3d8894c42ae2984ec991ed3f2c411552c532f412a3f814d672d64f821c99115029ace9893327c48a9612211f27e4fa761d85a49f02b56306443942142654951ec264508d65b83d81352844689e3d8af947296459ae22a10a1a47d052d3523e8a9421b314c1a5492249f027c8b2145e90e5d812847c6b2644e827c2d29d95b4e47b11f142459620ad1422147b0bd95a3596e0b7214508348409422781c43e90a2849f0a10f6459764b80445093e0b5a723b85611a21c284b105893e1a75ec972ec27cb519c15a4e4b11ec9b
private lemma k5_12_48 : ClosedState 0 238 (0x200c8030100000000000000000000000000, 0x194340cd241000000000000000000000000) := k 8 13 0xfa9892b4dc5a94208fa965a84d44089960422a5c55f2a68f93b48c246a9891949008ed884ea989f724694dc9702a652d1f10ae48d214b1a44688348c8708d1621629b82c45da6e4b8165650bb1e69d84b9421311ec4b9154dc2622f91552cb503cc234bb162c094205a9622565db4e135164152588bb4c4509e616a2e56b4ec4948a85d8825ea465384ac8a81941903704e0b23a89521cd50fa548bb0929764ac0f69093110657c9301263488a8c60f632af20c9420958a215a4ba6226a31a98a2aa596a02710a28483047c4121c09c28449aa64ac832a463420c4d9e610626c509761069596a04f43d54d1f276009085604872849748cb701120ce4088d1ec53a6e5d84dcbb25c4cc29c04a13c5327c8b08f87e12cbb04e8f60be1aa3d94e11f4c42622c8b92049704ac3b18c3d93e9b81769d91a0f60958c620c3b0f65087727d412d4d7
private lemma k5_12_49 : ClosedState 0 238 (0x200c8030200000000000000000000000000, 0x194340cd141000000000000000000000000) := k 8 14 0x15a0454ec3b15712d2824957b1ec085565330ab8f64c96a0f629645824a449622845297613124a3e83d8512842b24c53f2b4b513304b52c52cb3a765ba6a24a13b494b7092a921168f8b08992920b14ec8501ec530fa9992328427691a3e5b8494a09325aa6a4a81562647d09b354569720d70a2558bb2d42aa524692dc29e11a47c4d2b449423e2695a354bb01f54d2463483e8ee169534918da0fa5dc892e40ad0ad5512d17c51c512d48b0a315a0ee2924dd3b155534919720d74ec8f96a02c5412469d91f1a4b72540992d51f09a96e1511511ecb707d2ecb113b25a5a8d204c55d1848a96a3b93e908918918455592729d9334940de2d52d04a889172b082ba7292896a669f8092acaaa13955495056aaa5c84b53b04fc895cd4749521133272246246bc9422b225450aaa2be48d254d4051abe4ed252429f81465689da4a9f8be24a08b26696921534312929214fc89524bd
private lemma k5_12_50 : ClosedState 0 238 (0x200c8030400000000000000000000000000, 0x194340cd341000000000000000000000000) := k 7 11 0x12d2c25094e09191a284a72e418425a48c7b284b704a96e2f40954d49f04ca422f48b09909922c4dc9517a9597e04aa562f4bf234a30a716e14e1492245ca5a46848848a421121349f2fcbb0a90a49425e81492252d234bb274061102908b212122c1e49f4f411604b52127eac8b24fa623884ad3d04d5791e41443d952b081a49b9529894214e2664f898a5624604694e2fd2310d212e4b5
private lemma k5_12_51 : ClosedState 0 238 (0x200c8030000000000000000000000000000, 0x194340cd741000000000000000000000000) := k 8 14 0x26e4b4159312999254b4a5a7e05a9374c44cd2d13b4953f27c1470ce5495616a01e5594629d2b13713728c0a76753b08b13b0694cc9f4b49715714d55410247d5509f4b4972d52104582c8994d49593e0431ec9514725615a294262568b548417c15a29535282bda564f8499352564a94604b57b26e3d93e09b8f65682d9729092e08d0a327c8b08512a55825a51c52c8f27c8b04f91255a6a25a2641f44a956908156a5aee51c1cd374aca92fc524538908a711552c2852d2ac23408e45835a5a4dcab08b2fc5245094e54823ca703b27c096538bf22c294ab2d4bd0575372d42fc534a99472d4568558a0b260a11a408d5500ec1384703cab52d7705351d2b22c0be145311122761414dca9afe12d2a6138a99470eca3098a964b48f4d422c1ac3395614726e5590e9589b83e8852ac12cb5484a90a59372ac508b52f4bb
private lemma k5_12_52 : ClosedState 0 238 (0x8400c8030000000000000000000000000000, 0x394340cc000000000000000000000000000) := k 8 13 0x2a225434c8b09e937584ac82ecb90bb4c4c101454c4acaf24c94f2ecd32cc2e427c4bc9b976bc815d3709194234c996141725a8d307b1769b9435840972e4bb4c41769b8a697904d9662ed375849889b827d375845349193b4e44e45ca62698be848cb315e13e5da6e50ace0951762cc9704ed392541d610d392f4274bb1666981e5512625aae268813154cd11ae5a89c8a694f4bc0bb5a4a8a624f55309896a1022f54f02ec9f106478b1a5eb9a766980ab6255116b05c902b2aaab18354609765ac131354bb2d425e5d9a2a982d5514ed3748454c2854304f90613925441abe6982ed3d0712a20a15fd393452301f81fa7a4c57905e5514f499006954d7966c155632ec26cb193b35cd14dd35
private lemma k5_12_53 : ClosedState 0 238 (0x1000400c8030000000000000000000000000000, 0x8394340cc000000000000000000000000000) := k 8 13 0xc11562852f0345554dd530aa96a1a2939370f30ab09f2d53f094a869b92604f9aa2e434cb34fc2a69783387907926e5496a12f174b3344a15cc3441b6ad94b2ac16e36c9aa820d12154b08554cb506ba6a0d150435d3556c17e6ba86179654142b4850b0a17e2859b2ed534dc2cc548a196a18255a7eab80ae9f93527c35c35c7909f23c1ae4f95268868825cd12a41a2548a58d35c49f35434c5485484b87d14e1a4b536c26e1525a8d34bc1a427ca155cd105b2d21a20ab2a4d74dd212ec27c35c2d2ac9a69084b87d081132428d5344b9059c9f34c1f41f4d301a42db1ab496a6896e13734c0acaaa4495607735cb536c2aca93053b
private lemma k5_12_54 : ClosedState 0 238 (0x40400c8030000000000000000000000000000, 0x1008394340cc000000000000000000000000000) := k 8 13 0x1551235440af1666685ecb72552305ba825aae201129191a5d84bc9d93e0b213e449766989484ed292be9b827694a6e979ae3455d2f41262c24a4bd2443042f4609560171e627c930b52f4b33342e41294dcb52f4d709da461525a9a216a0ea1366b97a16535cb3055ac604565d3b27cd34fc4bc9b89793756c053d995949e9729ba761371792d52f2b202ad792cc54a8224eacac60a95942a5414ecc102caa09525a9a20a793f4bcbd0d709f91eb986ba6e9d9a69082bca90b31766684798228257c2a44a49797a33460ac62821ae90a769b860830457a861ae9da6e4b89f89e8af0b8a5e4fd730fc4fc9705e9ae15d4a44f5a310ab186ba8605e9526ba769b84ec810651711822f5791e5552d4db
private lemma k5_12_55 : ClosedState 0 238 (0x40000400c8030000000000000000000000000000, 0x1048394340cc000000000000000000000000000) := k 8 14 0x2aeb195b0d12f2a88adac29b93f056cae9532d41769a9569b8509a605496a0b4a765a8a15c4d101aca158ca1a6aa0816a3b8faac8344d34e52f00f6a993f2cccd06a86a9061225a95e05d92ebc9421795bc2765dd692965d9555045c4554830cd1424ecbb5440cc4b83341704eab654d712853934401655326a59895604a134d23012a4b8b5344af02549716a68ab61a22fc54c16a2fd415cc9305ac9716a688db2bd3709d0d10689322a4691f409f36e6b9635a41ae2e6615635a47d12a5a8688d32dc34c35da12e53b0ab05e4b5172b99269fa4205095e9a81023ea426a8a5825c5a95e2d250a461aa9b80b55c4912a45c49aaf213b1425dad2a081769192e16e24cb5484d1050c9734419a5a829c7d2ed3b36d27
private lemma k5_12_56 : ClosedState 0 238 (0x8000400c8030000000000000000000000000000, 0x41048394340cc000000000000000000000000000) := k 8 13 0x48c48ccd2cc13e949232f40ae5988313e2c62b65f8bd35c6984f9aa9a848c49c9a99a354b554d610770821f417a338713346b85181140e96a5e835d21246ab816660a8217abc9122429caaa4a8908bd0ab8a7a725452109f4fcd501aca1833a969fa52276909ae2422ecc12e41720952f4d35442da508b50205652853954c2765d8b31530d70954bca9aba09f5e541042aa6505552d42f49d9a690890822413209972a8843a82132a2b3612a24254c871022f55502c95e0872cc5d94228255c1420b6578aa2f5530a70a12bd676053948c29ea080fd572cab0835cd8aa2056ca155d632feb084841425e9126bb22b4813ea89212f42ec5a84f8bb2bc5eb02163484b0acabca6a09355448c19c2eaaa26a5cc5aac6b0824c5e96a25d2149cd1
private lemma k5_12_57 : ClosedState 0 238 (0x400c8030000000000000000000000000000, 0x49048394340cc000000000000000000000000000) := k 6 9 0x3340bd3052324ebc833553069a5215227e6689c9a691854ccd49d612840d51a6ae97a0d72d42f4d34fcb90b30aa9412d469aa225e4ed350750155532bc3025985397a50824cbd34d3948c2d42454149cd1
private lemma k5_12_58 : ClosedState 0 238 (0xc8030300000000000000000000000000, 0x794340cc000000000000000000000000000) := k 8 13 0xb121412e3cb7a25e48cafaf261458c9193b59c4cc50d5f0eb4ec4ec99a9aa48918b51722465849c89a13b4dca103a95a2a252cb50b71724aae20244b72545aaa216617691ab2a9805224aca2a613b5a45992e3ad450ad255494f455455d232660b1b46272a7abe28a58c17d795a5491232c62762764f8264565b1204bb544655574dc06715a91858abe9c825e7597a2dd492553503daa609717b22d532765d84296e0b36dc26a4f84b9761d6598b496aaa9394dc13a23408d095492a64284b84693a2aaaa10224cb52e53115504a9629181e8b2a5e35c2b44c8ca0b515a3fac2ac8998b30615593ac98ae60f624c254971391dc4ec8f48c4cc5caaab883ad5552525135135166534bb0b316213e9c9d60bb5347585a85647516aa7ad20eb2246ba6e9d8598988b1098aaa4593b25c27c0fc970459725256913107d6eccdaaa01ba5e4f8974dcbb54c2ae25c610a79d6aa9374cd21
private lemma k5_12_59 : ClosedState 0 238 (0x20000c8030100000000000000000000000000, 0x794340cc200000000000000000000000000) := k 7 13 0x5488d14201fa965153d15327652c9c8508ad13a4c8929392c57114526e4ec49426458a8a4e55f4d497098aa60b12be54d7113715357d3525c870a991a13a2d477029962162b88266b5a7a4c55325c54c4948d16a4796612226a15a98aae0ae998318a18ae0ea2ecb11aa1722ee3484cc750b258ae21454f498aa64b8554a88ab9514d4a9a6e5095e2664f44a92507b2664ec5dc27649498af61d8b35c40a5ac25453d0f55325c5449a939284b7
private lemma k5_12_60 : ClosedState 0 238 (0xc8030100000000000000000000000000, 0x20794340cc200000000000000000000000000) := k 8 13 0x2891a98839856976334af019c7b2ecd70b2a9215454d311434d44bd392cc14b5249a852cd754cbb02d9e613550ceb050c5b1c49b2cc2d65fc9c8a624aa195e4b897826c24ebba4a599311e424226226ab2a4aac8b202347d1272053d2624b82b4930ad27caf04cc8111a4b9ae13624cb32e427c3ac9315526c0feb587993326c759662a208527c5ea420b31ed5335c26a06354d512424b84b9572421e62c6ab9210ac9f2ed370bf96104089f2ec5bae24b85d8054bb2e53152cb5
private lemma k5_12_61 : ClosedState 0 238 (0x10000c8030000000000000000000000000000, 0x794340cc100000000000000000000000000) := k 8 12 0x9984c44989f2e4b5013e5a9762fd314dc27c12e5a9729682b42ec4a8ab13e5c8598f25a809f654b554c0bf5653118b5353305daa695a5a03daa64bd9309d9722fc0f65a93b2ed31013ed596617e4b96ab4a6e6b8494ad04d5250147d00a63daa6999352540f69a84c49aade2782e53325cb5054475ac64ed252661562344c82522991a24a3e9660931ec952fc2a69992525c5549d81265c8b32044a92e5aa6e6082924c48153c2da2045ea9e4957326e26a0b355d2504f5ab2ccb505d8fa1393ad250bb2d555094a9e15a2ecb55a42ea5985f9d625e4dc9d97624a39ae6b1809f4c4bb5e42ec09aa625aad209f2ed375e49908912d2cc07e2dc8f08f16e4e82dc9d1624882d569264bb0810fa07e1311f4b75ec594aa81964c9753d530b316e2a64ec2f65bb4a1722dd811a43b89899f1315ecc3834898af661da50d50b317e7597760461053ceb555394ccd3
private lemma k5_12_62 : ClosedState 0 238 (0x200000c8030000000000000000000000000000, 0x10794340cc100000000000000000000000000) := k 8 13 0x598d71aab0819cb94c41a535099a6206a92a2e5390b54c54d1391630b197125450b3e53d330692d5352fc2a29889ca9a2629981514c49caf24c8a29654a4060ace5bc9993298aa65f8165584814a416e4f82e48b1766b8c14c4b552c26a5589a94d2fc5c81dc2ccb50468f65d8d92fc3a40fa55474ad617ea197210aa4a9a2929a9ae0b71844f81652345aa664f85a952a6844a6a6aa5a0cf9562fd391870b91dc272668b92bc33e9c92d2fcd90355514f41914f45b9b2305792644f4255511aa131544c12d523
private lemma k5_12_63 : ClosedState 0 238 (0x4000000c8030000000080000000000000000000, 0x210794340cc100000000000000000000000000) := k 6 10 0x4bca9a92148a896a19a15365caba662725442ae75a666983ac3ca6655cb55541852cd63059ac6163286698cd654b503db2a17e2ec2ed7926433659ac64ed5128a9b832aab9534cd2d
private lemma k5_12_64 : ClosedState 0 238 (0x4000000c8030000000000000000000000000000, 0x210794340cc100000080000000000000000000) := k 8 19 0x54c5246f0284d325aa485f4cc24c9d9230978ca2b4d30d72fd2503ba4a1ae494294a167cb505da4605da4a3e97e0932b4b509995a5582045902babe5f8998558bb49523179097495373342841335ec75aaa3a80a5ab050c29836b0a4b8bf22c23c7b5ec11e275632867582048f0459325f85596e2681029c9165e812e2dd7b524a12b42241323d87e24620417a5687e478972ecd30c114907b6057b0264439763d8ab58c1811847b09929e5daa61a655496a666b9660de4f4928b09394cca183daa61ae4a41ae5084cdb52b56109c94f265490510598c166c7b494d302ccad58c2cca88eb1569994f063ceb13b535330eb494d316aaa854c13b6d4d955479a665142c4668ab93b4cc4ca7215749529139545230b1a92129304ab951094982106a8af25a84a55724e92a6e4a80bd2b5610cd4e5330d909915a2726b89393330422cd957cbf17908318235d574dc1b2355334b4a9
private lemma k5_12_65 : ClosedState 0 238 (0xc8030000000000000000000000000000, 0x4210794340cc100000000000000000000000000) := k 8 13 0x48c6b15118427ca78448a535c2e4d922c284b514f1595ec14214a174b9584ac9ae038a66918998d60a92fcd7066d7926415a1fab258455c26e4caa2564d719a5da7a17234c2aa608d71ec16a1f84d0208ab9455e49912d53cd31825da6259855855822cab1765084bc9da666984d8a1354eb0be84593353489053c4bd4b4ccd33ad2d08b4a457c13b25e698c1554eb49409114c7127217749453c1242aca1aee92abe4dcbf04dcb925c21c22d532ecd70aaa4a2c625aac92f4cc096a4ac19d6a184c8459315ed5334c4cc124564a1abe13325eaa9a6928a28515852fca1a52609660c20ea54c948254b291615735c50c9398292abe5f82b41d4429160ea309ae3552d01ae5f83699a9e939265372a549
private theorem closed_5_12 : ClosedState 0 238 (0xc8030000000000000000000000000000, 0x340cc000000000000000000000000000) :=
  (br 130 (br 109 k5_12_0 (br 108 k5_12_1 (br 102 (br 146 k5_12_2 k5_12_3) (br 104 (br 89 k5_12_4 (br 88 k5_12_5 (br 90 k5_12_6 (br 93 (br 86 k5_12_7 (br 106 k5_12_8 k5_12_9)) k5_12_10)))) (br 105 k5_12_11 (br 106 k5_12_12 k5_12_13)))))) (br 132 (br 116 k5_12_14 (br 143 (br 149 k5_12_15 k5_12_16) (br 146 (br 109 k5_12_17 (br 96 k5_12_18 k5_12_19)) (br 158 k5_12_20 (br 149 k5_12_21 (br 155 k5_12_22 k5_12_23)))))) (br 135 (br 116 k5_12_24 (br 137 (br 150 k5_12_25 k5_12_26) (br 146 (br 105 k5_12_27 (br 96 k5_12_28 (br 109 k5_12_29 k5_12_30))) (br 149 (br 152 k5_12_31 (br 148 k5_12_32 k5_12_33)) (br 152 k5_12_34 (br 155 k5_12_35 k5_12_36)))))) (br 136 (br 150 k5_12_37 (br 105 (br 104 k5_12_38 k5_12_39) (br 95 k5_12_40 (br 85 k5_12_41 (br 75 k5_12_42 k5_12_43))))) (br 137 (br 108 k5_12_44 (br 96 k5_12_45 (br 102 k5_12_46 (br 104 (br 105 k5_12_47 k5_12_48) (br 105 k5_12_49 (br 106 k5_12_50 k5_12_51)))))) (br 138 (br 143 k5_12_52 (br 152 k5_12_53 (br 146 k5_12_54 (br 158 k5_12_55 (br 155 k5_12_56 k5_12_57))))) (br 104 (br 105 k5_12_58 (br 145 k5_12_59 k5_12_60)) (br 144 k5_12_61 (br 149 k5_12_62 (br 154 (br 79 k5_12_63 k5_12_64) k5_12_65))))))))))


theorem result : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1.H1 := by
  intro c w hw hcent havoid
  obtain ⟨hl, hr, hne, hwb⟩ := hcent
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · refine use_word [(115, false), (122, false), (110, false), (127, true), (111, false), (126, true), (112, true), (125, false), (113, false), (124, true), (114, false), (123, true)] closed_5_4 (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), hwb 4 (by decide), (bool_ne_eq_not (hne 4 (by decide))).trans (by rw [hwb 4 (by decide)]; rfl)]
  · refine use_word [(115, false), (122, false), (110, false), (127, true), (111, true), (126, false), (112, true), (125, false), (113, false), (124, true), (114, false), (123, true)] closed_5_6 (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), hwb 4 (by decide), (bool_ne_eq_not (hne 4 (by decide))).trans (by rw [hwb 4 (by decide)]; rfl)]
  · refine use_word [(115, false), (122, false), (110, true), (127, false), (111, false), (126, true), (112, false), (125, true), (113, true), (124, false), (114, false), (123, true)] closed_5_9 (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), hwb 4 (by decide), (bool_ne_eq_not (hne 4 (by decide))).trans (by rw [hwb 4 (by decide)]; rfl)]
  · refine use_word [(115, false), (122, false), (110, true), (127, false), (111, true), (126, false), (112, false), (125, true), (113, true), (124, false), (114, false), (123, true)] closed_5_11 (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), hwb 4 (by decide), (bool_ne_eq_not (hne 4 (by decide))).trans (by rw [hwb 4 (by decide)]; rfl)]
  · refine use_word [(115, false), (122, false), (110, false), (127, true), (111, false), (126, true), (112, true), (125, false), (113, true), (124, false), (114, false), (123, true)] closed_5_12 (by decide +kernel) (by decide +kernel) havoid ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [hl, hr, hwb 0 (by decide), (bool_ne_eq_not (hne 0 (by decide))).trans (by rw [hwb 0 (by decide)]; rfl), hwb 1 (by decide), (bool_ne_eq_not (hne 1 (by decide))).trans (by rw [hwb 1 (by decide)]; rfl), hwb 2 (by decide), (bool_ne_eq_not (hne 2 (by decide))).trans (by rw [hwb 2 (by decide)]; rfl), hwb 3 (by decide), (bool_ne_eq_not (hne 3 (by decide))).trans (by rw [hwb 3 (by decide)]; rfl), hwb 4 (by decide), (bool_ne_eq_not (hne 4 (by decide))).trans (by rw [hwb 4 (by decide)]; rfl)]

end OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1.H1 :=
  OMA.P_Green14_W_3_16_R2_H3_R3_H2_R1_H3_R1_H1.result
