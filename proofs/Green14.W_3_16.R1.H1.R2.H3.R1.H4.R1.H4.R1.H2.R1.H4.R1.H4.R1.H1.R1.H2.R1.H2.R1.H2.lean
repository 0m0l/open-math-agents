import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2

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
lemma pow_dbl (n : Nat) : 2 ^ (480 * 2 ^ (n + 1)) = 2 ^ (480 * 2 ^ n) * 2 ^ (480 * 2 ^ n) := by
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
    Nat.lor v (Nat.shiftLeft v (Nat.shiftLeft 480 n))
lemma tiles_shift_eq (n : Nat) : Nat.shiftLeft 480 n = 480 * 2 ^ n := by
  change 480 <<< n = 480 * 2 ^ n
  rw [Nat.shiftLeft_eq]
lemma tiles_bound (n : Nat) {m : Nat} (hm : m < 2 ^ 480) : tiles n m < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero => simpa [tiles] using hm
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    change (tiles n m ||| (tiles n m <<< (480 * 2 ^ n))) < _
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by decide) (by simp [Nat.pow_succ]))
    · rw [Nat.shiftLeft_eq, Nat.pow_succ, show 480 * (2 ^ n * 2) = 480 * 2 ^ n + 480 * 2 ^ n by omega, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)
lemma tile_bit (n : Nat) {m j x : Nat} (hm : m < 2 ^ 480) (hj : j < 2 ^ n) (hx : x < 480) :
    Bit (tiles n m) (480 * j + x) ↔ Bit m x := by
  induction n generalizing j with
  | zero =>
    have : j = 0 := by simpa using hj
    simp [tiles, this]
  | succ n ih =>
    rw [tiles, tiles_shift_eq]
    rw [bit_or, bit_up]
    by_cases h : j < 2 ^ n
    · have hlt : 480 * j + x < 480 * 2 ^ n := by omega
      simp [Nat.not_le_of_gt hlt, ih h]
    · have hh : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hle : 480 * 2 ^ n ≤ 480 * j + x := by omega
      have hzero : ¬ Bit (tiles n m) (480 * j + x) := by
        have hbound := lt_of_lt_of_le (tiles_bound n hm) (Nat.pow_le_pow_right (by decide : 0 < 2) hle)
        simp [Bit, Nat.testBit_lt_two_pow hbound]
      simp only [hzero, false_or, hle, true_and]
      rw [show 480 * j + x - 480 * 2 ^ n = 480 * (j - 2 ^ n) + x by omega]
      exact ih hh
def AtBit (j m x : Nat) : Prop := Bit m (480 * j + x)
def Fact (N : Nat) (c : Nat → Bool) (b : Bool) (j m : Nat) : Prop :=
  ∀ x, x < N → AtBit j m x → c x = b
lemma fact_or {N c b j a d} (fa : Fact N c b j a) (fd : Fact N c b j d) :
    Fact N c b j (Nat.lor a d) :=
  fun x hx h => (bit_or.mp h).elim (fa x hx) (fd x hx)
lemma fact_and_left {N c b j a d} (fa : Fact N c b j a) : Fact N c b j (Nat.land a d) :=
  fun x hx h => fa x hx (bit_and.mp h).1
def Masked (N g m : Nat) : Prop :=
  ∀ j x, j < 2 ^ g → N ≤ x → x < 480 → ¬ AtBit j m x
lemma low_lt_480 {N : Nat} (hN : N ≤ 238) : low N < 2 ^ 480 := by
  change (1 <<< N) - 1 < 2 ^ 480
  rw [Nat.shiftLeft_eq, one_mul]
  have h1 : 2 ^ N ≤ 2 ^ 238 := Nat.pow_le_pow_right (by decide) hN
  have h2 : 2 ^ 238 < 2 ^ 480 := Nat.pow_lt_pow_right (by decide) (by decide)
  omega
lemma masked_M (N g : Nat) (hN : N ≤ 238) : Masked N g (tiles g (low N)) := by
  intro j x hj hlo hhi h
  have := bit_low.mp ((tile_bit g (low_lt_480 hN) hj hhi).mp h)
  omega
lemma masked_and_M {N g m : Nat} (hN : N ≤ 238) :
    Masked N g (Nat.land m (tiles g (low N))) :=
  fun j x hj hlo hhi h => masked_M N g hN j x hj hlo hhi (bit_and.mp h).2
lemma masked_and_left {N g a b : Nat} (ha : Masked N g a) : Masked N g (Nat.land a b) :=
  fun j x hj hlo hhi h => ha j x hj hlo hhi (bit_and.mp h).1
lemma masked_or {N g a b : Nat} (ha : Masked N g a) (hb : Masked N g b) :
    Masked N g (Nat.lor a b) :=
  fun j x hj hlo hhi h => (bit_or.mp h).elim (ha j x hj hlo hhi) (hb j x hj hlo hhi)
def shR1 (M k m : Nat) : Nat := Nat.land (Nat.shiftRight m k) M
def shL1 (M k m : Nat) : Nat := Nat.land (Nat.shiftLeft m k) M
lemma masked_shR1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shR1 (tiles g (low N)) k m) := masked_and_M hN
lemma masked_shL1 {N g k m : Nat} (hN : N ≤ 238) :
    Masked N g (shL1 (tiles g (low N)) k m) := masked_and_M hN
lemma shR1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shR1 (tiles g (low N)) k m) x) :
    x + k < N ∧ AtBit j m (x + k) := by
  have h1 : Bit m (480 * j + (x + k)) := by
    simpa [Nat.add_assoc] using bit_down.mp (bit_and.mp h).1
  by_cases hlt : x + k < N
  · exact ⟨hlt, h1⟩
  · exact False.elim (hm j (x + k) hj (by omega) (by omega) h1)
lemma shL1_at {N g k m j x : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) (hx : x < N) (hk : k ≤ 242)
    (hm : Masked N g m) (h : AtBit j (shL1 (tiles g (low N)) k m) x) :
    k ≤ x ∧ AtBit j m (x - k) := by
  obtain ⟨hle, hb⟩ := bit_up.mp (bit_and.mp h).1
  by_cases hkx : k ≤ x
  · refine ⟨hkx, ?_⟩
    simpa [AtBit, show 480 * j + x - k = 480 * j + (x - k) by omega] using hb
  · cases j with
    | zero => omega
    | succ j' =>
      have hpos : 480 * (j' + 1) + x - k = 480 * j' + (480 + x - k) := by omega
      rw [hpos] at hb
      exact False.elim (hm j' (480 + x - k) (by omega) (by omega) (by omega) hb)
def force3 (M d r : Nat) : Nat :=
  let d2 := 2 * d
  Nat.lor (Nat.lor (Nat.land (shR1 M d r) (shR1 M d2 r))
                   (shL1 M d (Nat.land r (shR1 M d2 r))))
          (shL1 M d2 (Nat.land r (shR1 M d r)))
lemma force3_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d r : Nat}
    (hj : j < 2 ^ g) (hn : ¬ Goal e N c) (hd : 0 < d) (hd' : 2 * d ≤ 242)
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
lemma run_join {N c j g d p q a b} (hN : N ≤ 238) (hj : j < 2 ^ g)
    (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmb : Masked N g b)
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
lemma st15_need {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d : Nat}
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
lemma need_left {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmr : Masked N g r)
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
lemma need_right {N : Nat} (hN : N ≤ 238) {c j g d p q st r}
    (hj : j < 2 ^ g) (_hp : 0 < p) (hq : 0 < q) (hpd : p * d ≤ 242) (hmst : Masked N g st)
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
lemma force2_ok {N : Nat} (hN : N ≤ 238) {c j g d st b}
    (hj : j < 2 ^ g) (hd : d ≤ 242) (hmst : Masked N g st) (hmb : Masked N g b)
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
lemma force15_sound {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} {j g d b : Nat}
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
def step (_e g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let r0 := Nat.land (s.1) M
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  (r, b)
def advance (e g M : Nat) : Nat → (Nat × Nat) → (Nat × Nat)
  | 0, s => s
  | n + 1, s => advance e g M n (step e g M s)
def StateOk (N g j : Nat) (c : Nat → Bool) (s : Nat × Nat) : Prop :=
  Fact N c true j s.1 ∧ Fact N c false j s.2 ∧ Masked N g s.1 ∧ Masked N g s.2 ∧
    s.1 < 2 ^ (480 * 2 ^ g) ∧ s.2 < 2 ^ (480 * 2 ^ g)
lemma land_lt_of_lt {a b k : Nat} (hb : b < k) : Nat.land a b < k :=
  lt_of_le_of_lt Nat.and_le_right hb
lemma step_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
    (hn : ¬ Goal e N c) {s : Nat × Nat} (hs : StateOk N g j c s) :
    StateOk N g j c (step e g (tiles g (low N)) s) := by
  rcases hs with ⟨fr, fb, _, _, _, _⟩
  let M := tiles g (low N)
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  let r0 := Nat.land (s.1) M
  have fr0 : Fact N c true j r0 := fact_and_left fr
  have hmr0 : Masked N g r0 := masked_and_M hN
  let b := Nat.land (gatherAcc (fun d => force3 M d r0) 118 s.2) M
  have fb' : Fact N c false j b := fact_and_left <| gatherAcc_fact 118 s.2
    (fun d hd1 hd108 => force3_sound hN hj hn hd1 (by omega) hmr0 fr0) fb
  have hmb' : Masked N g b := masked_and_M hN
  let r := Nat.land (gatherAcc (fun d => force15 M d b) 15 r0) M
  have fr' : Fact N c true j r := fact_and_left <| gatherAcc_fact 15 r0
    (fun d hd1 hd15 => force15_sound hN hj hn hd1 hd15 hmb' fb') fr0
  exact ⟨fr', fb', masked_and_M hN, hmb', land_lt_of_lt hMlt, land_lt_of_lt hMlt⟩
lemma advance_sound {N g j : Nat} (hN : N ≤ 238) (hj : j < 2 ^ g) {c : Nat → Bool}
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
lemma tiles_one_le_guard (n : Nat) : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [tiles, tiles, tiles_shift_eq]
    have h1 : tiles n 1 < 2 ^ (480 * 2 ^ n) := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have h2 : tiles n (Nat.shiftLeft 1 238) < 2 ^ (480 * 2 ^ n) :=
      tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) (480 * 2 ^ n)) =
      tiles n 1 + tiles n 1 * 2 ^ (480 * 2 ^ n) from (eq_testBit_add_pow h1).symm]
    rw [show Nat.lor (tiles n (Nat.shiftLeft 1 238)) (Nat.shiftLeft (tiles n (Nat.shiftLeft 1 238)) (480 * 2 ^ n)) =
      tiles n (Nat.shiftLeft 1 238) + tiles n (Nat.shiftLeft 1 238) * 2 ^ (480 * 2 ^ n) from
        (eq_testBit_add_pow h2).symm]
    exact Nat.add_le_add ih (Nat.mul_le_mul_right _ ih)
def firstPerLane (g _M x : Nat) : Nat :=
  let guard := tiles g (Nat.shiftLeft 1 238)
  let xg := Nat.lor x guard
  Nat.land x (Nat.xor xg (Nat.sub xg (tiles g 1)))
lemma firstPerLane_sub {g M x i} (h : Bit (firstPerLane g M x) i) : Bit x i :=
  (bit_and.mp h).1
lemma firstPerLane_split {n M1 M2 x : Nat} (hx : x < 2 ^ (480 * 2 ^ (n + 1))) :
    firstPerLane (n + 1) M1 x =
      firstPerLane n M2 (x % 2 ^ (480 * 2 ^ n)) +
      firstPerLane n M2 (x / 2 ^ (480 * 2 ^ n)) * 2 ^ (480 * 2 ^ n) := by
  set S := 480 * 2 ^ n
  let x1 := x % 2 ^ S
  let x2 := x / 2 ^ S
  have hx1 : x1 < 2 ^ S := Nat.mod_lt x (Nat.two_pow_pos S)
  have hxeq : x = x1 + x2 * 2 ^ S := by rw [Nat.add_comm, Nat.mul_comm, Nat.div_add_mod]
  have hgd : tiles n (Nat.shiftLeft 1 238) < 2 ^ S :=
    tiles_bound n (by rw [shl_eq, one_mul]; exact Nat.pow_lt_pow_right (by decide) (by decide))
  have ht1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
  have hle : tiles n 1 ≤ tiles n (Nat.shiftLeft 1 238) := tiles_one_le_guard n
  have hle1 : tiles n 1 ≤ Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x1 _)
  have hle2 : tiles n 1 ≤ Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) := le_trans hle (le_lor_right x2 _)
  have hxg1 : Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := Nat.or_lt_two_pow hx1 hgd
  have hxg2 : Nat.lor x2 (tiles n (Nat.shiftLeft 1 238)) < 2 ^ S := by
    apply Nat.or_lt_two_pow _ hgd
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
    exact hx
  have hsub_lt : Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1) < 2 ^ S :=
    lt_of_le_of_lt (Nat.sub_le _ _) hxg1
  have hxor_lt : Nat.xor (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238)))
      (Nat.sub (Nat.lor x1 (tiles n (Nat.shiftLeft 1 238))) (tiles n 1)) < 2 ^ S :=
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
lemma firstPerLane_uniq {N g M x j y z : Nat} (hN : N ≤ 480) (hx : x < 2 ^ (480 * 2 ^ g))
    (hj : j < 2 ^ g) (hy : y < N) (hz : z < N)
    (hby : AtBit j (firstPerLane g M x) y) (hbz : AtBit j (firstPerLane g M x) z) : y = z := by
  induction g generalizing x j M with
  | zero =>
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    simp only [AtBit, Nat.mul_zero, Nat.zero_add] at hby hbz
    unfold firstPerLane tiles at hby hbz
    by_contra hne
    have hge : 1 ≤ Nat.lor x (Nat.shiftLeft 1 238) := by
      have : 1 ≤ Nat.shiftLeft 1 238 := by rw [shl_eq, one_mul]; exact Nat.one_le_two_pow
      exact le_trans this (le_lor_right x _)
    have hsub : ∀ i, Bit x i → Bit (Nat.lor x (Nat.shiftLeft 1 238)) i := fun i h => bit_or.mpr (Or.inl h)
    rcases lt_trichotomy y z with hyz | rfl | hzy
    · exact xor_sub_one_uniq hge hsub hyz hby hbz
    · exact hne rfl
    · exact xor_sub_one_uniq hge hsub hzy hbz hby
  | succ n ih =>
    have hx' := hx
    rw [firstPerLane_split hx'] at hby hbz
    set S := 480 * 2 ^ n
    have hlt1 : firstPerLane n 0 (x % 2 ^ S) < 2 ^ S := by
      have hm : firstPerLane n 0 (x % 2 ^ S) ≤ x % 2 ^ S := Nat.and_le_left
      exact lt_of_le_of_lt hm (Nat.mod_lt _ (Nat.two_pow_pos S))
    have hdiv : x / 2 ^ S < 2 ^ S := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos S), ← pow_dbl]
      exact hx
    rw [eq_testBit_add_pow hlt1] at hby hbz
    by_cases hjn : j < 2 ^ n
    · have hby' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + y) := by
        rcases bit_or.mp hby with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      have hbz' : Bit (firstPerLane n 0 (x % 2 ^ S)) (480 * j + z) := by
        rcases bit_or.mp hbz with h1 | h2
        · exact h1
        · obtain ⟨hge, _⟩ := bit_up.mp h2
          exfalso; have := Nat.mul_le_mul_left 480 hjn; omega
      exact ih (Nat.mod_lt _ (Nat.two_pow_pos S)) hjn hby' hbz'
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hle : S ≤ 480 * j + y := by omega
      have hle2 : S ≤ 480 * j + z := by omega
      have hby' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) y := by
        rcases bit_or.mp hby with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + y - S = 480 * (j - 2 ^ n) + y by rw [Nat.mul_sub_left_distrib]; omega] using hb
      have hbz' : AtBit (j - 2 ^ n) (firstPerLane n 0 (x / 2 ^ S)) z := by
        rcases bit_or.mp hbz with h1 | h2
        · exact False.elim (Nat.not_lt_of_le hle2 (bit_lt_bound hlt1 h1))
        · obtain ⟨_, hb⟩ := bit_up.mp h2
          simpa [AtBit, show 480 * j + z - S = 480 * (j - 2 ^ n) + z by rw [Nat.mul_sub_left_distrib]; omega] using hb
      exact ih hdiv hj2 hby' hbz'
lemma tiles_one_shl218_lt (n : Nat) :
    Nat.shiftLeft (tiles n 1) 238 < 2 ^ (480 * 2 ^ n) := by
  induction n with
  | zero =>
    rw [tiles, shl_eq, one_mul, Nat.pow_zero, Nat.mul_one]
    exact Nat.pow_lt_pow_right (by decide) (by decide)
  | succ n ih =>
    set S := 480 * 2 ^ n
    have h1 : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    rw [tiles, tiles_shift_eq]
    rw [show Nat.lor (tiles n 1) (Nat.shiftLeft (tiles n 1) S) = tiles n 1 + tiles n 1 * 2 ^ S from
      (eq_testBit_add_pow h1).symm]
    rw [shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
        ← shl_eq (tiles n 1) 238, pow_dbl]
    have hprod : (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S < 2 ^ S + (2 ^ S - 1) * 2 ^ S := by
      apply Nat.add_lt_add_of_lt_of_le ih
      exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt ih)
    have hpos : 1 ≤ 2 ^ S := Nat.two_pow_pos S
    calc (tiles n 1).shiftLeft 238 + (tiles n 1).shiftLeft 238 * 2 ^ S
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
    (∀ i, Bit h i → Bit (tiles g 1) i) → j < 2 ^ g → x < 238 →
    (Bit (Nat.sub (Nat.shiftLeft h 238) h) (480 * j + x) ↔ Bit h (480 * j))
  | 0, h, j, x, hh, hj, hx => by
    have hj0 : j = 0 := by simpa using hj
    subst hj0
    have hle1 : h ≤ 1 := le_of_sub_bits hh
    rcases (by omega : h = 0 ∨ h = 1) with rfl | rfl
    · simp [Bit]
    · have hsub : Nat.sub (Nat.shiftLeft 1 238) 1 = low 238 := rfl
      rw [hsub, bit_low]
      exact ⟨fun _ => by change Nat.testBit 1 0 = true; decide, fun _ => by simpa using hx⟩
  | n + 1, h, j, x, hh, hj, hx => by
    set S := 480 * 2 ^ n
    have ht1lt : tiles n 1 < 2 ^ S := tiles_bound n (Nat.one_lt_two_pow (by decide))
    have hle_tiles : h ≤ tiles (n + 1) 1 := le_of_sub_bits hh
    have ht1_lt2 : tiles (n + 1) 1 < 2 ^ (480 * 2 ^ (n + 1)) := tiles_bound (n + 1) (Nat.one_lt_two_pow (by decide))
    have hhlt : h < 2 ^ (480 * 2 ^ (n + 1)) := lt_of_le_of_lt hle_tiles ht1_lt2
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
        simpa [S, show i + 480 * 2 ^ n - 480 * 2 ^ n = i by omega] using hb
    have h1le_sh : h1 ≤ Nat.shiftLeft h1 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h2le_sh : h2 ≤ Nat.shiftLeft h2 238 := by rw [shl_eq]; exact Nat.le_mul_of_pos_right _ (by decide)
    have h1sh_lt : Nat.shiftLeft h1 238 < 2 ^ S := by
      have h1le : h1 ≤ tiles n 1 := le_of_sub_bits hh1_sub
      have hmul : h1 * 2 ^ 238 ≤ tiles n 1 * 2 ^ 238 := Nat.mul_le_mul_right _ h1le
      rw [← shl_eq, ← shl_eq] at hmul
      exact lt_of_le_of_lt hmul (tiles_one_shl218_lt n)
    have hsub_eq : Nat.sub (Nat.shiftLeft h 238) h =
        Nat.sub (Nat.shiftLeft h1 238) h1 + Nat.sub (Nat.shiftLeft h2 238) h2 * 2 ^ S := by
      have hsh_eq : Nat.shiftLeft h 238 = Nat.shiftLeft h1 238 + Nat.shiftLeft h2 238 * 2 ^ S := by
        rw [hheq, shl_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ S) (2 ^ 238), ← Nat.mul_assoc,
            ← shl_eq h1 238, ← shl_eq h2 238]
      rw [hsh_eq, hheq]
      exact sub_split h1le_sh h2le_sh
    have h1sub_lt : Nat.sub (Nat.shiftLeft h1 238) h1 < 2 ^ S := lt_of_le_of_lt (Nat.sub_le _ _) h1sh_lt
    rw [hsub_eq, eq_testBit_add_pow h1sub_lt]
    by_cases hjn : j < 2 ^ n
    · have hltS : 480 * j + x < S := by omega
      have h0ltS : 480 * j < S := by omega
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) := by
        rw [bit_or, bit_up]; simp [Nat.not_le_of_gt hltS]
      have rhs_iff : Bit h (480 * j) ↔ Bit h1 (480 * j) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]; simp [Nat.not_le_of_gt h0ltS]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h1 j x hh1_sub hjn hx
    · have hj2 : j - 2 ^ n < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hSne : S ≤ 480 * j := Nat.mul_le_mul_left 480 (by omega)
      have hleS : S ≤ 480 * j + x := by omega
      have h0leS : S ≤ 480 * j := hSne
      have lhs_iff : Bit (Nat.lor (Nat.sub (Nat.shiftLeft h1 238) h1)
          (Nat.shiftLeft (Nat.sub (Nat.shiftLeft h2 238) h2) S)) (480 * j + x) ↔
          Bit (Nat.sub (Nat.shiftLeft h2 238) h2) (480 * (j - 2 ^ n) + x) := by
        rw [bit_or, bit_up]
        have hnone : ¬ Bit (Nat.sub (Nat.shiftLeft h1 238) h1) (480 * j + x) :=
          fun hb => Nat.not_lt_of_le hleS (bit_lt_bound h1sub_lt hb)
        simp only [hnone, false_or, hleS, true_and]
        rw [show 480 * j + x - S = 480 * (j - 2 ^ n) + x by rw [Nat.mul_sub_left_distrib]; omega]
      have rhs_iff : Bit h (480 * j) ↔ Bit h2 (480 * (j - 2 ^ n)) := by
        have h1lt : h1 < 2 ^ S := Nat.mod_lt _ (Nat.two_pow_pos S)
        rw [hheq, eq_testBit_add_pow h1lt, bit_or, bit_up]
        have hnone : ¬ Bit h1 (480 * j) := fun hb => Nat.not_lt_of_le h0leS (bit_lt_bound h1lt hb)
        simp only [hnone, false_or, h0leS, true_and]
        rw [show 480 * j - S = 480 * (j - 2 ^ n) by rw [Nat.mul_sub_left_distrib]]
      rw [lhs_iff, rhs_iff]
      exact bit_shl_sub_self n h2 (j - 2 ^ n) x hh2_sub hj2 hx
def pickMask (g M : Nat) (s : Nat × Nat) : Nat :=
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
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
lemma pickMask_props {N g : Nat} (hN : N ≤ 238) (s : Nat × Nat) :
    let M := tiles g (low N)
    let mask := pickMask g M s
    Masked N g mask ∧ mask < 2 ^ (480 * 2 ^ g) ∧
    ∀ j y z, j < 2 ^ g → y < N → z < N → AtBit j mask y → AtBit j mask z → y = z := by
  dsimp only
  let M := tiles g (low N)
  let u := Nat.land M (Nat.land (Nat.xor M s.1) (Nat.xor M s.2))
  let pool2 := gatherAcc (fun d => two15At M u s.2 d) 15 0
  let m2 := firstPerLane g M pool2
  let mu := firstPerLane g M u
  let has2 := Nat.land (diffuse 8 m2) (tiles g 1)
  let full2 := Nat.sub (Nat.shiftLeft has2 238) has2
  have hMlt : M < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
  have hu_lt : u < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt Nat.and_le_left hMlt
  have hp_le : pool2 ≤ u := le_of_sub_bits (fun _ h => gatherAcc_two15_sub (fun h0 => by simp [Bit] at h0) h)
  have hp_lt : pool2 < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hp_le hu_lt
  have hmask_le : pickMask g M s ≤ M := le_of_sub_bits (fun _ h => pickMask_sub_M s h)
  have hmask_lt : pickMask g M s < 2 ^ (480 * 2 ^ g) := lt_of_le_of_lt hmask_le hMlt
  have hmasked : Masked N g (pickMask g M s) :=
    fun j x hj hxlo hxhi h => masked_M N g hN j x hj hxlo hxhi (pickMask_sub_M s h)
  refine ⟨hmasked, hmask_lt, fun j y z hj hy hz hby hbz => ?_⟩
  have has2_sub : ∀ i, Bit has2 i → Bit (tiles g 1) i := fun _ hi => (bit_and.mp hi).2
  by_cases hhas : Bit has2 (480 * j)
  · have hf_y : Bit full2 (480 * j + y) :=
      (bit_shl_sub_self g has2 j y has2_sub hj (by omega)).mpr hhas
    have hf_z : Bit full2 (480 * j + z) :=
      (bit_shl_sub_self g has2 j z has2_sub hj (by omega)).mpr hhas
    have hmy : AtBit j M y := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hy)
    have hmz : AtBit j M z := (tile_bit g (low_lt_480 hN) hj (by omega)).mpr (bit_low.mpr hz)
    have hxory : ¬ Bit (Nat.xor M full2) (480 * j + y) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + y) = true from hmy, show full2.testBit (480 * j + y) = true from hf_y]
      decide
    have hxorz : ¬ Bit (Nat.xor M full2) (480 * j + z) := by
      rw [Bit, testBit_xor']
      rw [show M.testBit (480 * j + z) = true from hmz, show full2.testBit (480 * j + z) = true from hf_z]
      decide
    have hm2y : AtBit j m2 y := (bit_or.mp hby).elim id (fun h => False.elim (hxory (bit_and.mp h).2))
    have hm2z : AtBit j m2 z := (bit_or.mp hbz).elim id (fun h => False.elim (hxorz (bit_and.mp h).2))
    exact firstPerLane_uniq (by omega) hp_lt hj hy hz hm2y hm2z
  · have hno_m2 : ∀ w < 256, ¬ Bit m2 (480 * j + w) := by
      intro w hw hm2w
      apply hhas
      apply bit_and.mpr
      refine ⟨(diffuse_bit 8 m2 (480 * j)).mpr ⟨w, by simpa using hw, hm2w⟩, ?_⟩
      exact (tile_bit g (Nat.one_lt_two_pow (by decide)) hj (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0)
    have hmuy : AtBit j mu y :=
      (bit_or.mp hby).elim (fun h => False.elim (hno_m2 y (by omega) h)) (fun h => (bit_and.mp h).1)
    have hmuz : AtBit j mu z :=
      (bit_or.mp hbz).elim (fun h => False.elim (hno_m2 z (by omega) h)) (fun h => (bit_and.mp h).1)
    exact firstPerLane_uniq (by omega) hu_lt hj hy hz hmuy hmuz
def splitLanes (g M : Nat) (s : Nat × Nat) : Nat × Nat :=
  let mask := pickMask g M s
  let off := Nat.shiftLeft 480 g
  (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 off),
   Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) off))
lemma splitLanes_sound {N g : Nat} (hN : N ≤ 238) {c : Nat → Bool} {s : Nat × Nat} {j : Nat}
    (hj : j < 2 ^ g) (hs : StateOk N g j c s) (hms1 : Masked N g s.1) (hms2 : Masked N g s.2)
    (h1lt : s.1 < 2 ^ (480 * 2 ^ g)) (h2lt : s.2 < 2 ^ (480 * 2 ^ g)) :
    let sp := splitLanes g (tiles g (low N)) s
    ∃ j', (j' = j ∨ j' = j + 2 ^ g) ∧ j' < 2 ^ (g + 1) ∧ StateOk N (g + 1) j' c sp := by
  dsimp only [splitLanes]
  set M := tiles g (low N)
  set mask := pickMask g M s
  set off := 480 * 2 ^ g
  have hoff : Nat.shiftLeft 480 g = off := tiles_shift_eq g
  obtain ⟨hmask_m, hmask_lt, hmask_uniq⟩ := pickMask_props hN s
  have hs1m_lt : Nat.lor s.1 mask < 2 ^ off := Nat.or_lt_two_pow h1lt hmask_lt
  have hs2m_lt : Nat.lor s.2 mask < 2 ^ off := Nat.or_lt_two_pow h2lt hmask_lt
  have hs1'_lt : Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le hs1m_lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right h1lt (Nat.two_pow_pos _)
  have hs2'_lt : Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g)) < 2 ^ (480 * 2 ^ (g + 1)) := by
    rw [hoff]
    have hexp : 480 * 2 ^ (g + 1) = off + off := by rw [Nat.pow_succ, Nat.mul_two, Nat.mul_add]
    rw [hexp]
    apply Nat.or_lt_two_pow
    · rw [Nat.pow_add]; exact lt_of_lt_of_le h2lt (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _))
    · rw [Nat.pow_add, shl_eq]; exact Nat.mul_lt_mul_of_pos_right hs2m_lt (Nat.two_pow_pos _)
  have hm_lor : ∀ a b, Masked N g a → Masked N g b → a < 2 ^ off → b < 2 ^ off →
      Masked N (g + 1) (Nat.lor a (Nat.shiftLeft b (Nat.shiftLeft 480 g))) := by
    intro a b ha hb halt _ k x hk hxlo hxhi hkx
    rw [hoff] at hkx
    rcases bit_or.mp hkx with hL | hR
    · have hklt : k < 2 ^ g := by
        by_contra hge
        have hkle : off ≤ 480 * k := Nat.mul_le_mul_left 480 (by omega)
        exact Nat.not_lt_of_le (by omega) (bit_lt_bound halt hL)
      exact ha k x hklt hxlo hxhi hL
    · obtain ⟨hle, hbb⟩ := bit_up.mp hR
      have hkge : 2 ^ g ≤ k := by
        by_contra hlt
        have : 480 * k + x < off := by omega
        omega
      have hk' : k - 2 ^ g < 2 ^ g := by rw [Nat.pow_succ] at hk; omega
      have hsub_eq : 480 * k + x - off = 480 * (k - 2 ^ g) + x := by rw [Nat.mul_sub_left_distrib]; omega
      rw [hsub_eq] at hbb
      exact hb (k - 2 ^ g) x hk' hxlo hxhi hbb
  have hms1' : Masked N (g + 1) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) :=
    hm_lor (Nat.lor s.1 mask) s.1 (masked_or hms1 hmask_m) hms1 hs1m_lt h1lt
  have hms2' : Masked N (g + 1) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) :=
    hm_lor s.2 (Nat.lor s.2 mask) hms2 (masked_or hms2 hmask_m) h2lt hs2m_lt
  have h_lo_1 : ∀ x < N, AtBit j (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp only [Nat.not_le_of_gt hlt, false_and, or_false, AtBit]
    exact bit_or
  have h_lo_2 : ∀ x < N, AtBit j (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hlt : 480 * j + x < off := by omega
    simp [Nat.not_le_of_gt hlt, AtBit]
  have h_hi_1 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor (Nat.lor s.1 mask) (Nat.shiftLeft s.1 (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.1 x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit (Nat.lor s.1 mask) (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound hs1m_lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
    rfl
  have h_hi_2 : ∀ x < N, AtBit (j + 2 ^ g) (Nat.lor s.2 (Nat.shiftLeft (Nat.lor s.2 mask) (Nat.shiftLeft 480 g))) x ↔
      AtBit j s.2 x ∨ AtBit j mask x := by
    intro x hx
    rw [hoff, AtBit, bit_or, bit_up]
    have hle : off ≤ 480 * (j + 2 ^ g) + x := by rw [Nat.mul_add]; omega
    have hnone : ¬ Bit s.2 (480 * (j + 2 ^ g) + x) :=
      fun hb => Nat.not_lt_of_le hle (bit_lt_bound h2lt hb)
    simp only [hnone, false_or, hle, true_and]
    rw [show 480 * (j + 2 ^ g) + x - off = 480 * j + x by rw [Nat.mul_add]; omega]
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
-- A 7-bit index handles the 124 most frequent splits.
-- Indices 124 through 127 carry another five bits.
def choices : Nat := 0xedebe9e7e5e3dcd1cabdb6b4acaaa2a09e9c96948f8988858482807f7e7c7b7a7874726f6e6c6a68615a4e4c4b4140371f17110d0b09050300ecdfdddb01e4e1d9d3150f0702ead7d5c9130c08e61d1906271a23041b0a0ec3c1352fe2bf2bcfe82de0cdc516211210dea520d8a83324cbc7b73925a6dad62e183114c8d21ecc29ce66263fb9d43228bbb3ad9fb560562a1c2c9a3db1c44387382250ab3bc2644dc036a3d0c6303c44985f6797afb0714581be6d4ab86b3a7952a17369599946345dae83a951ba65638a3e75bc589bb24977538ea45547a78d705e9d424f54918c57487695908b5c935b62927d86

def indexOf (a : Nat) : Nat := Nat.land (Nat.shiftRight a 1) 127

def splitCell (a : Nat) : Nat :=
  let i := indexOf a
  let j := if Nat.ble 124 i then Nat.add i (Nat.shiftLeft (Nat.land (Nat.shiftRight a 8) 31) 2) else i
  Nat.land (Nat.shiftRight choices (Nat.shiftLeft j 3)) 255

def nextCode (a : Nat) : Nat :=
  Nat.shiftRight a (if Nat.ble 124 (indexOf a) then 13 else 8)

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
      let p := splitCell code
      let bit := Nat.shiftLeft 1 p
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      let off := Nat.mul 480 l.size
      ⟨Nat.add l.size r.size, joinBits off l.red r.red,
        joinBits off l.blue r.blue, r.tailCode⟩
lemma collect_cover {N : Nat} (hN : N ≤ 238) {c : Nat → Bool} :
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
      let p := splitCell code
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
      let l := collect h (nextCode code) (Nat.lor s.1 bit, s.2)
      let r := collect h l.tailCode (s.1, Nat.lor s.2 bit)
      cases hcp : c p with
      | true =>
        have fr' : Fact N c true 0 (Nat.lor s.1 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fr x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h (nextCode code) (Nat.lor s.1 bit, s.2) fr' fb with
          ⟨hlpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_left hlpos _, j, lt_of_lt_of_le hj (Nat.le_add_right _ _), ?_, ?_⟩
        · intro x hx hrx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfrj x hx ((join_lo hlt).mp hrx)
        · intro x hx hbx
          have hlt : 480 * j + x < 480 * l.size := by dsimp only [l] at *; omega
          exact hfbj x hx ((join_lo hlt).mp hbx)
      | false =>
        have fb' : Fact N c false 0 (Nat.lor s.2 bit) := fun x hx h' =>
          (bit_or.mp h').elim (fb x hx) (fun hb => by rw [hbit_uniq x (by simpa using hb)]; exact hcp)
        rcases collect_cover hN h l.tailCode (s.1, Nat.lor s.2 bit) fr fb' with
          ⟨hrpos, j, hj, hfrj, hfbj⟩
        refine ⟨Nat.add_pos_right _ hrpos, l.size + j, Nat.add_lt_add_left hj l.size, ?_, ?_⟩
        · intro x hx hrx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
          have := (join_hi hle).mp hrx
          rw [hsub] at this
          exact hfrj x hx this
        · intro x hx hbx
          have hle : 480 * l.size ≤ 480 * (l.size + j) + x := by rw [Nat.mul_add]; omega
          have hsub : 480 * (l.size + j) + x - 480 * l.size = 480 * j + x := by rw [Nat.mul_add]; omega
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
    let active0 := Nat.land (tiles g 1) (low (Nat.mul 480 z.size))
    let off0 := Nat.shiftLeft 480 g
    let active1 := Nat.lor active0 (Nat.shiftLeft active0 off0)
    let off1 := Nat.shiftLeft 480 (Nat.add g 1)
    let active2 := Nat.lor active1 (Nat.shiftLeft active1 off1)
    let off2 := Nat.shiftLeft 480 (Nat.add g 2)
    let active3 := Nat.lor active2 (Nat.shiftLeft active2 off2)
    Nat.beq (Nat.land (diffuse 8 clashes) active3) active3
def ClosedState (e N : Nat) (s : Nat × Nat) : Prop :=
  ∀ c : Nat → Bool, ¬ Goal e N c → Fact N c true 0 s.1 → Fact N c false 0 s.2 → False
lemma active_step {off a j k : Nat} (hk : j = k ∨ j = k + off)
    (h1 : Bit a (480 * k)) :
    Bit (Nat.lor a (Nat.shiftLeft a (480 * off))) (480 * j) := by
  rw [bit_or, bit_up]
  rcases hk with rfl | rfl
  · exact Or.inl h1
  · refine Or.inr ⟨by rw [Nat.mul_add]; omega, ?_⟩
    rwa [show 480 * (k + off) - 480 * off = 480 * k by rw [Nat.mul_add]; omega]
lemma reject3_sound {N : Nat} (hN : N ≤ 238) {g r0 r1 r2 r3 height code : Nat}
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
  have hM0lt : M0 < 2 ^ (480 * 2 ^ g) := tiles_bound g (low_lt_480 hN)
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
  let active0 := Nat.land (tiles g 1) (low (480 * z.size))
  let active1 := Nat.lor active0 (Nat.shiftLeft active0 (Nat.shiftLeft 480 g))
  let active2 := Nat.lor active1 (Nat.shiftLeft active1 (Nat.shiftLeft 480 (g + 1)))
  let active3 := Nat.lor active2 (Nat.shiftLeft active2 (Nat.shiftLeft 480 (g + 2)))
  have ha0 : Bit active0 (480 * j0) := by
    apply bit_and.mpr
    refine ⟨(tile_bit g (Nat.one_lt_two_pow (by decide)) hj0g (by decide : 0 < 480)).mpr (by simp [Bit] : Bit 1 0), bit_low.mpr ?_⟩
    omega
  have ha1 : Bit active1 (480 * j1) := by
    dsimp only [active1]; rw [tiles_shift_eq]; exact active_step hj1_eq ha0
  have ha2 : Bit active2 (480 * j2) := by
    dsimp only [active2]; rw [tiles_shift_eq]; exact active_step hj2_eq ha1
  have ha3 : Bit active3 (480 * j3) := by
    dsimp only [active3]; rw [tiles_shift_eq]; exact active_step hj3_eq ha2
  have heq : Nat.land (diffuse 8 clashes) active3 = active3 := Nat.beq_eq.mp hchk
  have hdiff : Bit (diffuse 8 clashes) (480 * j3) := by
    have := ha3
    rw [← heq] at this
    exact (bit_and.mp this).1
  rcases (diffuse_bit 8 clashes (480 * j3)).mp hdiff with ⟨x, hx512, hcx⟩
  have hxpow : x < 480 := lt_of_lt_of_le (by simpa using hx512 : x < 256) (by decide)
  obtain ⟨hx12, hxm⟩ := bit_and.mp hcx
  obtain ⟨hxr, hxb⟩ := bit_and.mp hx12
  have hxN : x < N := bit_low.mp ((tile_bit (g + 3) (low_lt_480 hN) hj3g hxpow).mp hxm)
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
    (hk : reject3 e 238 g 4 2 2 5 h c s = true := by decide +kernel) : ClosedState e 238 s :=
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

/-- A closed state excludes every avoiding board with the listed cells. -/
private theorem use {c : Nat → Bool} {R B : Nat} (F : List (Nat × Bool))
    (hcl : ClosedState 0 238 (R, B)) (hR : maskOf true F = R) (hB : maskOf false F = B)
    (hr : ∀ a d : ℕ, 0 < d → a + 2 * d < 238 → ¬ ∀ t : Fin 3, c (a + t.val * d) = true)
    (hb : ∀ a d : ℕ, 0 < d → a + 15 * d < 238 → ¬ ∀ t : Fin 16, c (a + t.val * d) = false)
    (hF : ∀ q ∈ F, c q.1 = q.2) : False := by
  have hn : ¬ Goal 0 238 c := by
    rintro (⟨b, a, d, hd, hbd, hap⟩ | hns)
    · cases b with
      | true =>
        simp only [if_true] at hbd hap
        exact hr a d hd hbd (fun t => hap ⟨t.val, by omega⟩ (by change t.val ≤ 2; omega))
      | false =>
        simp only [Bool.false_eq_true, if_false] at hbd hap
        exact hb a d hd hbd (fun t => hap t (by omega))
    · exact hns ⟨rfl, by decide, fun x hx => absurd hx (Nat.not_lt_zero x)⟩
  subst hR hB
  exact hcl c hn (mask_fact true F hF) (mask_fact false F hF)


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000004001000000408005000000000000000000000000001, 0x100540100011d5048000000010000000000000000000) :=
(br 168
(k 7 15 0x1c2e875f9cc0203e4472501412e5a38b94717c84ad2f22044b96bf57270cb12a39381ccc69b50056a031988a3d050e80bfcba8f52b734e5cc84eb50480caa158154abf0133cd22339a95f6bc029bc4a9e239b42e2700894cc4516894020bc3489061d0073d5cd200daa08091d80a0c3a009a61741c3012026b109f6d75c453e895ae0b09425336b9af6a56559d)
(br 154
(k 7 14 0x2ecae1340ad26793ada7413028bb0a7774e0599348be4a90fa4cda5dd714d5d043789479349043780dda8cc8b8d201108247d00dc8019d0040baf321135c26a10881402834abf04c61036090c7d05055c782e4cb61101b4ab82e09d77f)
(br 147
(k 8 17 0x9d961fb4874030989c6e1908c143432874c6d2210749c02b613974461842436fdae05594421d3482b7e27170fc02bf9d0dcd211cd2baa9568f89c3f00b999e068745e2b09c987e692988e6d54a880a0309e983e40129834947a2ff022014ea1aa44dd3068da9d54a8d080f950884a9068982a0089f1936b326888c9537e1ae022f06f1afc5d0409812023486c9803c61105fb04e4dc6268c9445fe015bccb42834a00ac21349b4808adb4a740a42010049d250e90283f71ea449c274f805729d097f)
(br 100
(k 7 12 0x19818e80664018e8fc4364a2a0c22c18fcd65a14c225a011f810225a1fdac44ace0418347358f8be933f8cc746b13d72647f006055eafb17e44167288485a571f5a5e23d1287f691f8e879931ac3a252a9bda46f018966604257790d26776707)
(k 9 19 0x308084c342405419e456d220c3fb0d10702f16909ec960c183e8722c0812ce272d110424e6d0a826d2017f0ae1da52ea2efc099cc3ed2330e8044b318a8b81d270423d271504b8178888262ea5696f0ccae0102eb86f169540a01813381380604ce8a6f17f84aad00ac4c20ccacaa0534b5c1b0215cc8b806152b84e2f7e194b5af43963287f2830e9a46534bb82d8f09fed2b71135cc2090240694173484dfc65bfb90c64d6b3984b26accab02670bfc2d06d0b4932772a8145702b78b49c102670ea28b445a5ae071cc4b06b4854842bc78aa0d630ac0a25023da5b0205611692fda459c9c488549cf5fc4b039cc02876b87b45378b59e69271e20e011cc021581990050727008232700c0856ced77f1708cba01004ce630d0b826d162b025dcf339381efd6c03558740f9dc9c1d4b06e79a4ab02875f40d34814466f9057821d1145715ae1a48e5d1f01a2a77349383ae73234814daa70bba7096b994d332170243484c9dcd285de309e2a372b874342f7f5e2e85f9fcd9542b87811761a5d0144401192a8997880b0ebc2455158749315928f59c289ac4e1a55875f502168959d8c63048110d67045c6d26187456a3810743f2a8543a918109abc073230a94e62b03fc6513358d60a5a6184c1301d7003b116e98341d15b38a60d14c1a5ac6de02a0c2606b18013e9024326ce531bc9a092b2517f80a033483b4701eb86f3293407021db196d082a030981455810ac0ff1783a159575c551793f1b39821a0c2ce7d0f939bd457e37914257d0e97ea60d631741)))))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000001001000000408005000000000000000000000000001, 0x140540100011d5048000000010000000000000000000) :=
(br 154
(k 6 12 0x2b782b04a081c3fa274c54a1902d842a0053e0a153fdf82a2d6590422ce81c0ccb5c904fe0aa218b58b94eb1268244d04b08848b6bd705d4a4105cfa059f4bfa6eb169)
(br 159
(k 7 14 0x6a0a9e139a5dc01bf77b3c573d0948a35330bde20592a0caa338cd06eeab298740b40a5f9350e94d06037daf0368345168d5c41b25414f60287ede7b33b59541ed1404fa1213a9c2a57bf4103a576bafcf68a25018b416359d)
(br 94
(k 8 20 0x2054512a7a44ae690144f01199a851129159aa94711c5cba7a118378dadd1c2a2e697711c0ff9bc2a36d3d1cba9fa9398c251028b88e6907d470becbb52690145cd46282c0494691a41582376f790de25472e8ee1846a8f7217d8b9986919e5abc98d6b70c8f60326f2b0115198b9a4011769c666ae21faa4589144f947774889e9f2ffc66570fc011fac51c0957006a72e4ce3160470aa7e53f528b2b012690b9a8f4010ba7c7a57ab053399667254182b82e585c2ebc0a9e46e5715d8e7918858ee913c968d85328a282c5a7e359d0365fdb0de632f8085cba8b352bdf82e350742e0b0d95c14050097772017cb782ddeec0a351e8d936bba92a572771445fae9574741)
(k 9 19 0x6b84207173ad4ecb50dfabc7b0b84204894c9950ba784209d708614030a8d77d1c3df9884f11084b686a47cd410799bc4a869e6a330b82c35bf03ae8ba851080720a164ce32a3b26afc134a2091c010e9f4630e43b4d3a1d10a0cdc438b91d0a9f0b1829d411d8740e210085110a3c28430ede3387107b76906f0b010e98a6a4af206a6209014f82b3307e8ede0a2123b42808ee66048c50b526a0085a08ce1fb686c6a01658da1085e041d178ee1d4f02a7ccd058fae19dd26aa08d4cd7f3a0ce74ca01071061d6baac0a674d8d4cc3b85865ae1700fb2d02995826a029fa506a7db733815a5846f12a25013ea0a740e0161b1280a081f3c415b8be0d814fa5f951288c075c05ac4fcfad2ae0ad7ee21502b0e850d75d04c14a8542c53a0a747d62b88547e031985e0700cbf28142a1dbde420a74063b2b5589e07cc18be42809a9923500a0c7ede6b80c6af1b10042d840152a74e952e781c13b96361d612ab4803aeae0184a6f0a8094ad70b2957ed755af5311c2e4895d042a2145c852fd05bc5fa08c66c9b188dbc8bf28817831895907568ab13787453008f201470b0755d848328ac5666f1bc4af2556973))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000001000000408005010000000000000000000000001, 0x150544100011d5048040000010000000000000000000) :=
(br 142
(k 7 13 0x5568a1cbf1b04d0c8fafc04375e0bf8a1b0c80954410dafcb4242542416695fa2c23261fccf88090064d768e49d2a181f13cca4cf411bb90c7a05f84463b8f6047c1102f767e0e1b2ec861b4133)
(br 147
(k 6 14 0x298fc46ae1ff8278f2187c03fa64955dc0e22fe0da0abb481e07805dc0647171e8078db642f27e22185511abb48f40217a509c2a01bf)
(br 82
(k 8 16 0x23d5c17371b409543d8889c1b28844f283074096ac40dc6d027f1120a951c11fa832085c6c063580e0584421f45e210ebda887e03c446c4e628a0180792c6c069e9f03969140bf20fd478d81c9a8e04c7e8145588fe114086cb49c434089c23d2321ec42432fb24068a179e44d0f398e61361044117f273e9684e6f2f83ec59c209353c861c31e309051cae3643451f30c060f0f83ace0387c44108392de21f1325)
(k 9 17 0x5fdd0e4720b0c27219b84f8257264108b8454a6e5707144f26b00936040b8451647109046c06072bd8813a9abd062e20cdd1c82f111607dfb81fe8723a0c1c5555c0968952b558759c0a83c6d86c10fd82c32d6483f1e99c9982a31ff8262f8e8661e31c0fb33a05c41bc6d1631712d648ce1b1881dfddcc33d27d806273649fa55608de4f8be3f77531e83c6c1b06cbe310880c1ea613d98367a0e308611b28954ac69b5874fc21878110426643267d835e17b9d832643825e211fa731f65b08338104a09fc1f0bf21242208269664070d87d0e2117474512a8307fc3a871521b04823d838030267116008b8d904ce0443a424b03b1037326f80c7c4e13078c9537899d844183c1ff03d7c6cce4194d54bc0b8441d99ad3f09e22171383cc5140134c5e2f838cc3e9e0041efe719106c0e6d60a040119b064c5f238806550081c4f4aa446c5113078b97629d781f6008fe069483321046c2b35c090a126724caf1be52b32c1d129482de2942ef6018b1ac9c47c82e11d507f3383760be77c00e3f9e13321f8a3968c82b1f1081d1f0300efa260e83c4e21004245500443956653ccc1549a0c1e111341e065a3e1054a3b990b8f63b238f898c8022118b7879098cdfc1e016725))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000001000000408005000010000000000000000000001, 0x1150544100011d5048051000110000000000000000000) :=
(br 82
(k 8 16 0xf93d894566107b4d059f9a9bc421acde9b421aa14fa63792154c4d3190a4d0cb78852da385c5ecd02f8fcd4d1f1b0fccd1b7181ff7851c2a17f10fe84537e9974166681fa2aa6e3c248f02486617b510d17fe12a181309fe5e07fbdb4c1b09a3d4434185456636135301a810f9689b620a68622167e014362ff5081e1f55c99c5f55c2b8fc5608a18da07b39846d342f4d94dea2b0bcffa5d8573)
(br 142
(k 8 18 0xd83c829874cbe1918c3a54b5935ee6c1ec1feb3f3370d92747308a13193984f33613d768e00d4bda888e5b548dcbe9521186c11823ac2d6011268e01550364e0130a88b82aa38044700f9c0ae817cd07e0a010058d26008d856f32fe40247b7c4437c28e2540466ba3e2b43a4d98e4ce11147204e23e18ccc3ebb7226a6cc63e84e0173a89346c4316aa82680e69847c0b41a8f5487d3c05746bc33b0021d35a195401023c2867793718580a211b83c6d5d8bfc078aa22993ea3b36543353d526d015d09)
(k 9 18 0x54760bcc2271b558f20a1946d5676156b132c6155505eca3b3e9063135b19b5443c4446d32319aca302679534c2ff1ac26f6120a8ec85439346c8728935566535c09024738c5d2a7121b389a1f3584c2464005ec6ff79b69060f2fc89a061b45e1aa21545e090d5d0349a270041e6139b6851269f7ccda260983c56079841a092d0dac2a213fa83fc87068a2da090243a0f992117f8630dcc7b6d60546cbd0e43d98ce1f0d84c271d51170aa359597c1e030e806c7009fc08c9739945a22710eb3ca8af6b2880c5e8731450144e7a81fecd0083413c98448a5e228c8132286985451c168544e054738b345c41988348ed30f2610d008b8c221511ac6151536303fe05018764d289872a0201aad061b61a98a2031e4c21b4d3f8109a6b134189c55558060456ba0761d0d4700549a79c4664e7914c76158eb096615731701a172f609c6559dbc1d134644d085458c009bc9c1fd2a856ad37a68561d028342f0f021545ef604c740a114a9b484450a21a6e17319bc0e8685d2a075c3c69302a7ccc0f3d19270acfa9a179549b0ece0c83fa0884c13db115ef8af61788a8e42124a01b110bf5c68e1f771c28e1f05174c52c64c5a8e539f0341fa3834124ff0b5865306c08e6e308a090112be6b90e8273d1c7c27698bc4d8fec1a0e9f8bd1d455c15134a22f074fdc2bb470bc09a898d1cba1be2428345c2543fb0d1f8ade45704898ce2b0f3d0b)))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000001000000408005000000000000000000000000001, 0x1150544100011d5048051010110000000000000000000) :=
(br 72
(k 9 22 0x13f223a4f2c36cd9f6c85f018e81e2a6682ac1275b204c3339f6c4098cd8e561b2d162255330c1f02114a613150d968c12b0d99fb9821d0de2d78562059c040f9687c9a786504e6f9af4980784c70098c1e6285a0181ed0a845810d88a272fdad885c127ec1a47163824e0685f6214741ec6661baf0cfb078e15fec080b664d3d3f320bd9a5d2b3590e8a0fd5e67379587403ed145a2a4084c3abe0986e7c9dc4c90a64fb498a8b403ec0506078fb88164419809ac238fe474810d954ed2a00fb47ada4d5e9e184a236e23e1543633cb0d35062154b03fa8b1182e148e0fc0302673e8b62b3883cdd88c6c3aa6836f07f022ccac0ace02a8a29164a0b270ec3186ccdc61f6b428bc2a1a40b04613786157cc0b1ccd46028660f80eb60547321386c0f1a9981f0698cce67dd235e0b4047e03ac23f8131998dfb205eea333e34f82d272598cde3571937710247d9980db5998045e47da3c2b9611cff6010a83c01634fcc861191182c1512a5834b947062c20d6308caaba3fe211cd48a0d31c8a0d1b3147706b198e0f61c08f213298d46c9d3e0ac6a1b114546fb3d93b89e8950e8c87ca9258d6c10e8ca6c49c78148ea205b0d98713d83c9c8e6d329083d1760f54ccc99c49cdb5a358346e212a843e0874be4727515d0702c236f82cc40e28abd3e0fc02830dbba7dc40f489dcf49dcc350585ec60d42b6e1f07c952c17a147c64e318c96e2e6459ca152f93ddc9c3d8daac1e3503c278d83cbca332388d627191b966ad518f0715e4561038ef96387f24e9f063271a86c3e5a81e30569)
(br 144
(br 184
(k 7 13 0x29d151e350db1eab21803098fd35144b35690c7b2c1718fc2d17d5fb215993486c9c1844ed28745730d4e68b086454f8eec71d61a0c6c9f3f27c4c27319359da5bc3f05a032195cbed2609a50201355106ad2954d1a46a7d0907)
(br 98
(k 7 14 0xe6518010dc519f0cf82102b69743e19cc617ed68678fe10fb4828c7e681fa0dbb4f02ff8176dd21a1f5dc884e3d89c3f16652e9ee9507851819741faa116ea263cd430ffe0ad2ae438cc6edf07aed226a0bf41e032ecd32207fad265570262d9f0d83d3fc41a43eb74703f402ae35247c4135b974b7474fb9)
(br 74
(k 6 11 0x1e28b6e195b23806f3d6d5c9c04c7c36aef11346f2ea2c43764b191ea6b37a689a1f0d8c9881bb375976573af35be7a988bec4378b84b7d2c22769)
(br 82
(k 9 17 0xa63106851af269ee126706899425f5507e5a036042b2d189ef8a4a0f0064a0dc3204cf2a0a29a049a0f6473086865b405b72d06267408a9ee5a056f1b034a6c509a1531258241a26036855423a783dbeb70a82c4d450c217fa548b311506b78df8812189189c9a2141fa53033b8a64b55154813391868092bcc78c31298fd144e4b05a8f2f0d047233de787fe1ecc44f5ede360587e7185b28840bc9578ad51c592c262d2505571e2578b09b16352e8bed7219c24c61b15412614587fa3f32abe6823f88df29fde338fde2bb7703eca211a9743400e2c363522c368e9e0980c32968d53fbcee1892c4a33bbab89a093b82d7cf84f2ea7e4c06abc5f6cb2685a128a050bd16258bfa0a4a17c5fd0577036c20a91d1e3e59a88584d06ca8c6a61e654a616256b2044a129860c5519d8432128aa3a97920fecce252bb85220c88d0a3f7710a368b2ad7a9b78c60912cbc0d319ee1219258945f642298a65a1849aeb3583416b67e6a026149a790aaa1459ff6dc5184916ba6317d89a6318954960d5be943)
(k 9 15 0x483c817b1a81285188de9ca11ec0a0fd66c58f619718317bcd12cf63c82cc43b0eb080b3132d683b61259b918339d885ad1d6cb9658ca1fd88ced5a2bc8cc44aa04a70e0d2116fac5b6691c0491bac8e8a098247ff0fe54e0d192d02ac541848c43b188248e1a7585f6324388c84945b238ce536b01ab609238c75a2dc2ab8475b06f88b60d210b08dd67b1b8848e090b5541082d0c66933f351f163b24981467531920fbc50d44a67b10b6026b02c0f98be13078158a2f83cd4013384c94840b404d402a6d156235210946ad75e2a80a250ec081a9511b3b78228b317c98c46df1e8e3526434cc092d80d5b238b7925596a2ac4608b61acec72514c0ae791daccf2381ba6512cc8c842c1197b7ab938af43789555a192149a6b1095a1917da3d6c091fecb615473d401108c43eb717fdec230c9b80c6d19de65e33b147ed60791ad86866350e52280916a90fa386a09bb4f4884a0b5713cae1a0e8bcaeb7e613f2ae331a8be571997e4320f21275d)))))
(k 6 11 0x45018f66b270382b03b7dd8363f0fc03821d1e4a61fc7af813705ec4e0f638246c7c010735)))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000004001000000408004400000000000000000000000001, 0x100540100011d5049000000010000000000000000000) :=
(br 166
(k 8 15 0x145118ad221a2e08c36fc0b91906240243e46830d07c8b2348ce89e0d4108c063681ce74f7e1e02c44de2520801bf4e844821f823cc34664f2440ca40a5150625034324402049d586533c88829110048d1c0601a174f010980213470340cac917b9342c9d60b0c9908c8bdc3cb4038b4341f33fc16888cc260f4f8920496631703e9e8201c7b1206a08592649a1df82e3d0fd061988a7a441603295f)
(br 152
(k 7 19 0x1261a730760a4441d03f6a73f8cca64db47a1a46bd13c3f06b948c7c284feeb292347846948f039b45c1f94b82273198e417ef03e334f4c838265f4c9e806230fcce8934f399dc930b28fb97753cb83d1dcb89d1d558351c5c9753a747c590f824220a825192e0e0fca7437eb7daa823d1de3e0fc8b40bdb43f2f4f5e4fbf)
(br 192
(k 7 14 0xac9416936be8a6f0441e172086a76055e0fc8559e44604a62510c5f07919bc74e423469263e3d208de560b88a2981518960d2b5f030ea034e9fe0407e4ee31c67027701d98e948331581b780f92d1dc40a28a47556a67e0b8241f93a8282ecb20abc77110761aa54f9fc865207ff0207dabc2d0183c034e439d91)
(k 9 18 0x52a087fe5d1381d26295168f239d0516f4890c2707964db2609c726d51075731472ada74260f02e483a2713c13359648c6475650b2740a5b6f1b41f5b4e968270bf63504445b5790419175d476f606f04a0ab846343ea203ce8b76d1b4133a1f23a515a723b10a2c7e010220ecb0fa2c115d0510e5e8b1ceeb5a210448aba26c654a121e24d74231ff81c4abe17874ca251b4ec46077e17ed920463d16ae08cf846112729daa475f93d3a11077f0d0da4f95681d2207815fd4a06e19038ffc2f95b07e5260de4ee42d8be46325dbadfd588fc7416fc399bc5f20081c1afe43864fe17c85a7d019587e4648955e0fc8e65c2f9bf9d0930e93ba53d220100399a385f32e4f47ce84e6dbf411710c0ebac03c764c4466da60875568f1377e59b9431cc3f26ebf8f48c07c81e83b10fec164396411a9434e607e5743e19a08c64b5fe70ccfea53cd9886af3f83f241bf1d5724c236fd0ee6bd0bbfa94221144a1e650f86822dd03f6ae028f2111ded016bd0e44252c42bac44cce4f91d0af622209aac4abe1bc940cec2bc682c8d2c98e9c03e5e62d3943013515f87c96af625f8eeb4220687c8610efc3fd61cd5dfc1d1443a0b13a5230fe461f1d9940c242503e562794f92c3e4188a7d3cb399444a53f8443c0707e443af331dc01bc8cc3fb1d3f4f29))))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000001000000408004410000000000000000000000001, 0x140540100011d5049000000010000000000000000000) :=
(br 166
(k 7 14 0x37ccd5e4f459177e91219262c9b403cf804aedd48c68888c34e20fc8392787d040e4303e175e9a83f27e096594733234465f0b8690f14391187c4f070a211188382411390d2196cc8066f03cbe47073982c1f91c472430583f246110167a41038f8da73bf89)
(br 86
(k 6 11 0x339c4197f1103fa5b1a924068f39c68061c82cfe5c410482e24111a8e6971d49a32c3891f)
(br 168
(k 7 11 0x71c83f60cc7a3afeef0be40b03816b2bf3a866dd399c9a86a190622e0eaad3e320b39470ac3aad0b9648a1144a353316aace4393f990be2d455f82d560f41fb1724bac481d3ba0c0d560b1a8b53e57c3)
(br 84
(k 7 18 0x3d01ccc220fe86d924260b269cc0c1e249040e73a708dec9fa169f4fe246a248e416074ca3c210f3dd0839059783fa0f14a37ea9d6d1a237b0d64d2d1d83faa137098c8e60be3b127a0748866c1489dc021fb06e031681e2403ca8f1cd2e339f0f48c5c3f6293e2e294662e320b11e2beb3981c033735ad)
(k 9 19 0x17e73088423f478448c45dd88ce74afe1fc4402bf4f01dc9ea219a58f1121a2c41108647b1a3685fa575da3516fe073c9d3c7a2c52b688bf918687137894044f0c9dc4a0f3da710f0984a9e1d01c05fc7a4fb17e021b8f201528e5a716077f35177a23974868b82e3d2b8518d1247a2e970d71c9a0e0c9144558894fe04493ce46170d6708c2e210265a1d05e62750f1b8c92ce4cc3739a2c8d118681b74576e901931e8b90227db887a6702f1939338699af8339ba933ff68cf822f4f192ca5c660cd04420fa8b4135971e816ae738d0448c008d4cc1a1e87ecab1e87e6a1e86805fd4a2e01811a539294252d1c1a8087e4501bf84b379fc04064121924b405d3c061c660d444b62845ef60f3ac689e7f46b691a8e7320419198d4420f2f808e63323818b8382d25a784f0ffc0e8e731746862e911e34023f16dd832179110d224672278cc1d1aa44e6bcc70fa222b21924b40d01099925c2e71268177139844810899ccc9a08ccc98e6c32cb5435388ba081fb03d56e20e1041302070ba4846863448302671cbb5de7f1250efc289341368934232649e508297176a88d1c0bf291c1c032f83c453901e011724a641c466623a946a01434f3450e4941aad86124ea0d032fb384b1361848be0e0b3d89)))))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000001000000408004401000000000000000000000001, 0x140540100011d5049010000010000000000000000000) :=
(br 153
(k 7 15 0x37018460507e4fd14657882c324fb1283cd292ce62e458b4326e3a98c9601b147e07659048433360fc053e4f8735148033ced80b3615aacb43902c3a19e2cb08a4c22e4d5c3e2908828393aa29265a0887402a31e816c40ff92a187a8b65cf869de04a3bda03432dc35368477446ed1a222c707fca62d4305c3e9eef77046e243f11043f20b85f20a76a047eab14d0c1f93d89)
(k 9 18 0x79079f1abc482772480ea3789e8020b14834388a4022e0d7f788d79429294e626011ad390631b383a1af05bc290a41afee353928b28a1e85852172d130d7a637d83c5a6303f241459298e7f1683e8ce517068086b2d0b8ca2b1485f043a7e6e0163ff4ff28424d9cd625ac51dc3ff2478c3f262ac53c796394fc68bf11f9a83b18ba94e4249a7d3c7a1a6a8da1a52728b63d00a348c40b896c434a2d8126b160d7f0301e0746dc96ca53ab2c5b65c8a7ca501df1e35b14838375b498131b8dfa9b5b49f1a7e2c371143c222965bf81e7a1aae095e48a2b1684a2969914728315804343f018390091b35161a6e86025b91f433f9360b2e43a0fca940c3f56ed86ecb8e8047ead3717048baad148845b6d0fa2c48ee81c213cb69e8694a5d73a2c13295fc22b6cb7500b7912c58a41aa507fa0e270f27531968fc75c3710ea56ab7195aa7910fc9a80935027358b0fc8f452074e43e865741053442ea51281c1f903f1f009ba18d60cb442fca38abc2e9e05dc5fc0f85d6c520e1683fe558460d4a3f01f26b1d0e40206865783c87de1c90c521f97712ae22074546250ea18860955ba50bf0b88a5dc1f90513c0761fd668f85ddc6a4f5b6aa082d87c3dc43988c1d03e4dc3d62db0f8fc450787fa07ca299d556860b17121f68e23f2e0a7a2dc1b4ee51e90c07da5407d1099a27a5396c06239b0ff189))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000001000000408004400000000000000000000000001, 0x140540100011d5049011000010000000000000000000) :=
(br 84
(k 9 19 0x4fc47a2b8f4034a024666739111485b08d1f4acb0d3882601a86723d09c7948278b54a861c4fd4a01071983c44526a47a440e2e8b7b0cc762e8eda6210ba3d5e23a503a3b1aa1a7c8f19ae476b2098f41e1252060342f06a181e3c1e0183c03064fc1101aad9d0ca4038841a2217d8f5268b5c8fa030683dde534a096c53eef48bc4028b038baf82312ecc42131994839434f84f218e524340e4f8ce646a2202c6a67199c80c9f19949ce0713ad03b109aa18340e09010ea1a3b038b82c9aa181cce0fec5a499a8695a0ea0d6442523044404167e6e07ab2e15e8945d10c4a2ba5ccd64961981d0864a40e05fb322e948d6941286652a53d038ba2c14290a6a524a0c44dcf609b2eb6a51622372be2481f21665c9222e22fa9ccc14af92c1e492942f06a963c2e8bd3621490f24c92c324c865f0996886830e834cc4d49e29b9ec453c1106472814d89442ada94a41bc20a52a4c1a0e2481e5f02869e84d2ca181c0a9b0b31e07028c9243980331b9431e924a4071c84452231247b2a1a126a371b306ba9f9c208d1e863d06af83c731103f8c48398197de42cad8a4009a8a5cd2e22070742e0bb98bc1dcbac8cd39948d40e2266e3458b2039365cf6269ee9c591e83c5ae60be9ea73983a5c97591d164ec26b993fc6240e4a512e68d45848b2352741)
(br 80
(k 8 18 0x411063444520d573765704c0a013d89cd61a1ec06091bcda09410d03412732923d7206b79ac0d110a1416fbb4709cd63403e4a4221f50613393739c0d240d1c53c333ba48f45312a2179b442b6af4ea9e14a149a0d2148e4d01e6f36a440a820840a6f4136d3804342129bb8d3ac8507e452071bd0885240291a492d5e9c9cc492109190644a81c336dbb0d1706ae22f948539995db492248da492b8e948687100878848e004340b4dc068bb73939a8849348c70cc8d4b61195e9e570297a5ee98b4e47109431a66e0f0488d248d1a838b923249aa3d098d40a072498836c68840fd1bf66c5e490908ca23b37294b)
(br 68
(k 6 16 0x31a482cf0dd8b29228a78b83cb74746af13f8b90c0a8d3fd9a66fd05c9e568158c9c10b347fb13a0ab83b18a2964a2172303fa5b1381fad501)
(br 72
(k 9 17 0x214b21327c8fc730f472732387ca8ec024baf4e6b6079ec1f94790a9b59832dd1421913e53767726642db8dc2eac908399a4f0388e79b94106203ad8f71afe12d3e3aeb6f88c0f3d3373290fe052709ec670b38c60a1b83f6891ea48824902b68491081504ea0e1c924ee05353325428f09b4d499531dc6a66020041439031d9d49f1e88c05270087ec050829902cf99866fe01a31323b1280adc7a1e99c0e05335fb103a006543a13939f0ffd12132828e04c6a8eee038950733a0cf998134505a24f403189b40e1ef040a0713ec9dfc198db9726ea7e1a468a2975eca905d65b81dcc766fadc36b400adc340088c34521314666f24b32d220775030ec199941fb4c8ec3404b7791e5cc96224060b09c9a45d4b473008b700882affbb4895e461a1e06726215b869cc524b5ff1)
(br 92
(k 9 18 0x8900cc81c968f71201994f2b837f32db4c3c89c263a0fe713fc676b1450e3713848ab379ca843ff9beec512c886dfd54c9496cae273b3cc793b0e424bc090df4c4f81784294c80faa9e272ba88da3259ad4723d5a0fa4e795084e6e035116c82270e4dd12033b03cbc79824bc2918cdc0677768e927888f91496c4f764915be6273ad0814ab817cc0650978fa6d09c390cf9d6b9dec391384833218244ef6eaa22089c921acc659415703251149caf85a332084ff0c9bc66261684c43671abebd83537a09d40c2bd1d0404ec209981414b79667c03065bc4c5e148ec12d3005952922b4dedf4590081d410507d09083d938bd44765b0a2bb2bd3948cc22fe4a9425e3b01c6b2282cff7649192b4da791d8a58ce75115c4c91f632a12d888936d08abbe12ba09fccdec245b504066e342253c9224ad888029a6393317e92412827f0ffc33af8d6fde822890cc8657238849224ad8326315e6ca6357404c4872521cbe886891123a1675590725f89630431c9bc4e018f2d822daf61b5ecec7b226843b872f0ba6d9788a244ebe3209c021e6302742b21be4265b0cc86d54694bdcd862009d83b190983c74450908f457b31824e419270afd192cba86307f4a4174c6dc8e3a75a13702c8618804e44309142f6376d11d240dc44065a3c9f872ce368f4036a83f4cca41d8c412721b8cec5519c8da3d1300bdc4a89465b114a25b27144663d6a924a41bd1e7236e98da1632594d8887249897f23)
(k 8 20 0x591da1c7b732397489498ae5b4cb98865b0bf52e575d8f0b222b70ce1b47afe2612e71abb06f17acd4d36854b0c83925b6d0b6e5b0fc7b0e190c4121918e1e263cb98d2306f6e8d07a252459a9d443a5f1a81285391ac950503baaf666979aa4a93416842f1a9bc1c0cd08b3aa3b664071ab54cf3e774b95e340504a35596fbd80472439658d6d1c379a8a6f4470b2bd975b4cb987b2dcdaf4e6b923a1c3d91e6ca2215cac8b2761b88f3e6a12a0e2731dd93e973b9a95e34cc5b04850a7ada39cc23884123b398c9444d82c120ab32f12220feb8c07e96c319c88625c603e64da258d4941))))))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000004001100000408004000000000000000000000000001, 0x104540100011d5049400000010000000000000000000) :=
(br 86
(k 8 16 0x3cea0f8e9ae237d0f54cfe6b8f4fca42e03dd40fc82c0f07e71cbe5e4b05e5d25ba82df822293984726049e83f2118580fd1f24c7a0fc8cc3e1e858299222fc818fd785f90907e407e9ea487ee7433005811488b0cca7e0bfdf4971f9cc5c5fd3a9a0882650253b4e4087d5e0b2d0caea810c8948120884ca750cd0878ee8f0f83a8f3d20af8a7753282416063a8251e116e904147514f421e209becbe9d330ea3eb71fec822e7f0d374fe3f068149d2c98dd6b720a3c2ebf4915)
(k 9 19 0x20e4c1f90f3ba1dc8e4c44e6048da7f4b8d2341124b98396c66d707476210566cfea11682264b74663d2305234490739629330db02227609ee96a81d225222d2a24391a23249e58c0e088742a16d63dcfa9b3b8ca2329116584b5c340bc25cc6602eb8b60df60f811c8a4cc352e248e446940a44552a52ea7a5c149d81e27e80c0f0183fc01beac848964720c3d420375909020d14baa480a58848ec1fa1c26ba470487e0f3a80c8e928f0d759e8695b071f1d42a5d170923d81034220f0b016ea3b650ddac730f41f95d26c3e13211d91afe520bcec3a751683496125ce4b2682c24a587ba8dcd74f5e25b741f93f83e6d31c5a975e120e503eead84b9b07e4265d058147f6882c266502ee8bcb8a41a4915bf20c3a07472336181d0a1c1e2d0147615164c6d6039b544071dc5f249a71bc0e28a0cee6b8f2480e6309110d006b162a8c7ac702cd872c315040a69bcb33622d21c8461cfcd105e7615bf02dac5f05875454c8335cafd0b9d92e1f018487ed2fa8205c5a30c3f20903730192cc1afdb4934124906122040e3905c1902ea092d1ac8320a896496bf371114c723fb4426110469efc6d8884d44fa091d0722e0b144d60bd44b24b4905b983454639e61da27d298a63681c82a24b5f88af806451281fe730ed910abfdf8062f3e848fa9a228bc343c035c84c81728267da72047e3e87884a6064b8eae617374925c7e7d4c88ad725c651c2e820883c51359697c1c7c110df65f07e422d6208922a37d946bea24094cbeee3e8787e114d339d))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000004001000000408014000000000000000000000000001, 0x104541100011d5049400000010000000000000000000) :=
(br 154
(k 7 16 0x6e87d73186496170221d7d27e9af3e0fc82c4b2298d761707f93a192c98c7f4b058483a1f0b844ab2084431a38fa94e631c1be80721b542a1f47ab85d2d442dbe8142f7a14c86410fab85f2d7bf)
(br 164
(k 8 18 0x1d077b92d4aeb06486411d55c7a3e110ea7a09a1c36aed0868844b3783f2259bcf6948c0823a6543a3869660e9d398411d55b242e83a1edcbb9d170ca4da1c74271e15029047a3e43972873d088a63d1d869cc07e47694131ece918ab40a75dca67d255103b923f018955603fb1dc94e8544aa30607e2a3e10c2a3e1908ce83e4587319055427844131f4ec821ac62ebac60894bf1e7623ecc0a3a15871669907e42eeaad1d90d640757c1e473b7a1f4963a9d03d03a582bdca655c19067e5e2dbac0fd4e91882137705f97d10d4c1d3fbdd7)
(br 86
(k 8 16 0xb7a9f41a0437eea65052941a18c8c2e167d588780d6fd3bac453ba783f95381fb720284c0b3e9440fdb9508348c751d81a435bbac874f2d8aae8876bdb8ba3c4eb5cf6947c1721a3ca51bfc7c1fa79f04c536f806fa14d9dfc1f43a74fc7491309e42c2300d3a5edf23c2e754ebe87b98faed20c42e50fa3c8f17f802a0c8c9ee52db687d1f421a1181fb72b687f3c3b6dc8c83769de3d0c0d4111)
(br 168
(k 6 12 0x132827e3aa3049f506019f494832490283129c84fd22b0e18ae64894052aafd755e3a0aa482dd42d016773f1d79)
(br 88
(k 7 15 0x1928c128e652d80f19308e75110985bc0912b1c68472e8981d3b0c83c445e15490d07f4bf1840315474bd0c1a1c8c62124984721aa2a6014e94cbb4ee2253430688d07517d034720f84d062119114a2bf653f11a3d072c9ae3b348255ce74a17)
(br 102
(k 6 11 0x95f8922481e030ec1979ea3d17df88e12691f0ef4a2948e8334aaf550ca5218257e0e0782db48d0296d7e02e0d7e6fd7f57)
(br 178
(k 7 18 0x2849910892a21a17014121724d281c8710e511b89ae9324324894b92483ed3a811f87e9da10b99c8c0905c760921a8443b923df1f17e9d04898fcdd550a99e060784d7dcc64a6417e92576b4072ac1efa2f732b7753b22079546fb30407d87aac0f9911fcf8ea150547d3e079794caa1d48cf2653f0b)
(k 9 17 0x2c532ba671a28aed0b59d6299530ce86218295c4b5290e7d2f046070dbf0f0f76777531541e152b8a2531301f60aff920980ac907d8fca6648b4c91697ed27a21683de443a312c0a531fb2e08510d4e8ca53599f41e9da51fc5e0680cfe1255014ea5f0ea8c68530691974a29dbf186cf92499c553ed394cee3e924265307ce8f82603eca65f07a58bca129945f5cc144344cbf2aaac550fd9fc9d1d679f251a212551280f96081eed3faac944303c60bc994453cae7f2d044260d04cb7241f70606863a1570f806053a9942f829e52cfe5312c3a0ff5067932cd8ca052d3f8ca21873f5128c430289e43028ff43f06a8d7ec443c912c1a4a01814ee3b258f27e5a7fbf3243a8301e6c5a034c20a96877b9fc24094ea9b1d22844c6963f04a454b3fd1aac087e530fe7e3a0f098690bbf944bf0f97ca21a4a0683ad13c81b062aa98887e1f170370d2e9a444fe7314cf27ea204c3e1a735f190b7230d0e4f20f2f0fd28bf2f0685e12ca1604924655110e0a248481f4d9a4fb5a32b0a88ae9100b6f5a490f91a755fa08e44074ba915723b70f926841d2483eed24c2a1d57131740efc1d1bfc9e079743e933e0e82c1a05074ef2258a488c0b1289e77930a8dfa1f571257e6d34b980f492795e7f3c391180a28c0a3a2d4b41ab9cc233cbe81655531743ebf279267d0c1440a96da25bbd2248b7486b750ab9185ce61fa5af))))))))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000004001000000408004000010000000000000000000001, 0x104541100011d5059400000010000000000000000000) :=
(br 96
(k 7 12 0x114056a00959075600a99766d007a5b25d26cee0151f18ed770fcab8022b4691b721f1f828b50080cc7168d003160fca34553a2e0789cef6e8043faa90560157d70b9163b01a1ad88b0faf50d520511)
(br 72
(k 6 13 0x37965441d072eaf41d076de5903815457a7fb02a26228eaf45e5f0583c5317af4ac0a4e0100ff551786f03d14acb11bed92375505e3f93b81e024a660d0be153d89804c21f519d)
(k 9 18 0xcc4e5387752bb34af461070ec3a15275101dda21078f67d1d938c802b2418de57128e82c0a418086f276b04827418955d7613b58241f26358141e09995eb180f309791a122297c0a0397542390e516993fd97998092b1842c0a02308c22ff50a96a57bae5d9a6611a40442a2488aa4a0b590ec6fd5a8ac652e30884013906e251d15984d100cbe392519808bfc0ba108a2dd315b6542f616d7b229f6c8792e0bfc1a26a101681d104c94042f5e878022b3393074660f1583a0f5f03aaa6b04a38be873205872b530bd4fa2b17fa843f3af3a03fb7b1786a64324dd0722c107c6a5c198e884773141f233811c83a0f409458c4f9917f886571c8270bf646352e21b753a068e4e627574693d2e5fb07364d207cb25336a6480e3983298120cc38a6a1ab811f6d428ad516f403e8464614ba8ce84d17f81c46824ec358cb409c34025303e40d57d98dec4d5107e014d13835645325c047e0e9acb2270d1911f2271b4b31e13650b2045a0b528729f3b268762709d3e1ac6108ec018ea0c0e6e2d028c8320b3180c370198c0ba177530acd263b50ad6a588e5320b0302acb7888070c8fc23f5268e019a592ae972b450088a289592897238bfd43ae6b8454da90f0642b29928f451748f64c5b1e84c3d93a90b2745b345b2a915302771cad6645a2ff2d4d29d074516c1e6b1f8025b270b6274f190024e13650b00e0164a399888f85a6f4e81e228b41e25670480937078381216a89c80e211281b5c3419ce9cc3e560699eb1114c982c6392c4234206845320ea64c86f3a151bdae450d3f49)))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000004001000000408004000000000000000000000000001, 0x104541100011d5059400010010000000000000000000) :=
(br 168
(k 8 16 0x488049e25b73b9fc3f4182a275bbc9cd3e02808cae50adac9abc9f0ac16059280801af1ee3b0c2bb506507cb442b252352abeb8229f8e9f456075e47add0fc9c25139e4792b731e6d4c958894ccfa3e806b116b244a562f91720c251d0fc2d6ad20df6151689c9f692018cc4a7d2188a1516894acbe129f6d664c3518ad3e30884720bb52040b1592ab83ad31c999862d49d79d)
(br 100
(k 9 19 0x64c78f43d45a3c8c3314d5f24f30725ba1f8042c530dc1627528c92dbc455296888ae45258a24b23d486f25ab91c17858b4a24b24d3e453babad41e6ccd6321ed0e078b51bb8f1105e16059474c2d05a8a40875bc1e256702f1119045641113a885bf80b5925877ef27a4446948c3ed213839070188924072b17d52115fc1c08c685b58db4189dfc271065a0b192588848237a15d22ce8108b92b11688d695ec59b4442f9ee3e9447bf8812d588880424139771a2216a228d44498f63c9c6f24d0616348be8301a8dd889d22488d28a19333230d2cc7a13084dc409582c925a0be0c8ea90f20c423d5f00c19d024e03190aa1330939cd14ac2b1c878aa030b06e032b0e8f207d8aa889e9103e4c056a094214189c2c3a0089f96449e278788d6ad2144ac2a2f1c86bf8b8ce8104c2c1a69808e4a52f45e1842c1d39a53b4720b1797094120c80c2d4613011bd4607cdabfeb82b25094240b94c74220f390aa065f0fcbe93618ff5920f0fc29818dc75bc032f804960417cfc07027a0ac4f1ea3c7c722f5eb505cda0bb143a7a49d72d40f390ee552180d4c0749889256a0f8124426b5af2d9900b0caa65ce6b58b1e9244e1de4d7c1cc98be445058ff6a25458a82e0e4392f2559146021d8ac8c0b15a7ef43e308b8184aef00c01c5abc98782b418847b26bfae11bf)
(br 96
(br 102
(k 7 12 0xb416c77380405894767f9031143e0101ed8761d87d6cda5d4d04aa63d02c3a132117476060f5f2c45a56884ba1f2501a3fd2f83b5e7fa308cf40d008c8480a05ac4ac032f01eae43531fb28aa3f0087e01216b)
(k 9 19 0x1165d05885140112954ba21058c8155930884089dcb44a1ffabc390134c5616320b57542b1018db010b1fcf66dd40aa946e0085485142f8084c6e32d62e884ef02844b44a0f8441645128cb28529757f2029192c7a8a491365a25078e4ba1f05814649c45178e47e4b4dac4151b8ac26110574c2c051eac5de4b12ae8e72732a98561582c4c3c1d9d40a152e82c641f252dad0dd764912c0ff02915d4766b6f0ac027f2497405b1cbe1e4e6d828dc5abfa2d060099c0e13daa28a247f8dc5e632a49c2f190b22d6a0728af46e4a4081c3193859ba0b1788a0b27191fc390593928408e5fc16b74da2cbab69301cf150bc9625324072d04c96258be6d5143f1785b28b8e300844018fcae3a2b648447fae745589021d19fa45151b82fc8445f6cb0a864242c3d159b446098ac161d10cf41ff1fe95c943905804ca04f380f90095db2e3099fc5408baa0c0cc1848940965032d03a150b3b8ec1132a8cee5a5b87c2212250e71dd3cf8a1bd2ea2c0e3e261689ba709058541f253906eda7704894153928c4a26588b44a391d44f9d5c0955d16ba93010f01c0b1e96d974e031161f2182c7a635d65f3825278f804545d22c075b65ba85594a532894463d0a8051636e58482805898040a1e1c81fe211d8184a0b04c8a0b1c8643b2500f19fc5403898447e05651740f018e4035e11039fc271c41b2c1f65b0a99c172d8f43a6303d063d0e8dc84cb090b0222b1cc18eea65a0a85c3a09319065b6205516071f00c033e57255f0d))
(k 9 21 0x14ead6a4cde91c4cad932836787f62490ae4b68e2d99415b051e0c99b53a968231383e5a2079940fda3faf241fd96a64b907694500024e2fb8b54801276c8be64d1c4fb21ca62064cb62cc78c64202074a766133f001938b276903a7e0e1636896bd005344d3ab38e5144d5e8bf6b50b11c2b269b85683109ac9a272497ec0a77dab7d28da5d9b4ba2a2ecba2a49199b66410a88ad5a7502aab2488c1e2f2736d79741583c0b023902a3902939b4bb5f322fb20c4241b29d4d20acdf60492cc639832d17442651383a83190b12c3227114568323048843cc911a0dbc1795814c909814a12fdb584e6517eea47212c3e392317ecb4771cb781f0c994bd523589c8c2c490143e03a9479def56c440243c6e39230b8d20f1a60cca210f975ae0e0df6830949124ded71381cf401eef3ad38dc8c724f6d1e9bc4e170fb5ebc0159c72ea3b32896d20e9a51e6d249c60e3d004edad6e9410816caa23289f37a5d0ceb40e49c8ea20544e3b811cdecce58465b6ba94750384ba5658488e9c0f0b8a69112bdc57c84b22773d03a4a0f7d6724c2a0b064c61e725899c2b8e859f8422d9e8293886348584f76a920c4ea924906c924b5814bf613bb8888da77484257488f416d6a4b5c2e2fb9f7f0d))))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000001001000000408004000000000000000000000000001, 0x140540100011d5049400000010000000000000000000) :=
(br 166
(k 8 17 0xb571aa45761534802733a4547a2e5c80c170a86e347312389a45728d0d125d88cae7e164caa62b0ade4a3329f88f1634cf1729052692b9c4459f0d9f8ae2a948d71d6a05c9446611f86c9a1f82c6a1b23bce28720da9b1e26743506aa6013791472065e89a3c81f616ab2f8087b8040c8dce24b1058450b156095f1cd17b9e9123c81fe8f5eea30322b9854e2571d558f2572f959f86efc2b8dafcbe1043d26ab859c5327e08a567b1aa186c8f3a89d7)
(br 100
(br 102
(k 8 16 0xa31e8187aa33701b77a3390766f9248dd4ac20a656299d46ea71b77278f5c47f0d9c55e1580c1d8d80ccebeee0baf4067a660d9dc16351883a25519d4331a82c4a71430f4660b38af9b909461b158b41287f6450e6c4740c4ba98842d12a4ce4a568a8d2a251e8afbc1b01bbafcf86a030586c030dcf87f1fa147416353910871d10ac5c198e82f4c3b45617b2c45a1597d3e01a064c5371a5052561b330cc4fb3d1fcc33a858cd062b25570dc19b081806722f80c72fb6a5a8e47a0d62e5f04a1d84aa2a824847404a085c6c0da1ccd6a192b47)
(k 9 20 0x2a8c2ce3ce28f2a32493cfc01918c846a57b0127b398548d6a457f092a5430c9fe7c0ebc8037f6e8c9c6f487558ea1d194199804ade292281a88e9927f559260c6f7a9d4ab450e46554334f9f4525507a293f2aafb0455151e4450cb08195817cba0c0c56c116858f2310dc2ade1c8dc0a988ac2c2f40a0c925a3217c2a2f854ee5c923d39a28a96105a151c8ca8c7a5ec302a324e7317c8d8b83110984161b171e44e2f80c5a660f4bc6d6a299e4aa39311555639114fc1611e5f2e1591bd46e362f9194705aa209474fa42c33a8fe7514cfa2b14881b524ee9fc237733117144f90d055e752f968188a725e91456219157d562f9b81fe95969f81c8a8decc42515eac41503bace6494507fa5a373233ad42acb4fc37e9cc8a36f6551156a8e5a9bb48720d924a28d795190e7a05abe37018ba95d43dc31240f5243669795173051175e8fe556193b99c4889532f43e8c6254472f2304eec331a313cee7d1b02ec31b01ee8893098a2d3f8c4fa690d8062ef2a2e60648e171b270a646512285c56519442b418b818e7030d9140fb61b04f4ccd41b558ac09c5c6caa162909c36553d10d121b91156d461aa8a4723f0d82f158d56a2e161aca22e0b9a5cc1713ecce24dc0a496aca2450aab80b8595c6c720545cfc4a0a85c4633897b224ce0746aa5291192512c22ada8f23d1aa242c05aae18e40d647f5a80c7f0be403735af281169fb40c309b86137311b3502e8d975a9cca4ae1e47255172bad506bd15017eed8565ce6119fad45739c6a184f0c4d40c6e150d44337168ee355f7389bf))
(br 102
(k 9 18 0x578061fcb8821028dc9a05c8f9db1d46207a21aabe8c03284dc948c0412fda3f90ef1ab90bb89d6b9333fba9480ea3af51aee054f8120b02a546619f2240bbeadc8095f016122105fa44533811928e4d1aca8da7c159d93546170774f2a3502c6a4b7e028242817cbb88f2a021fc140633d04256880c0a46037e1eae46652ae0ae357ab72f4be4915ba86103108dc028b2b801688c9c4ae253283746460d40cf6fcb32a8d5121ab052b7e0ac2f5e9997d3276c282a630ae40930c681d050ecca45750d40a020e9f986fc361d8741fb291c762e2500c1b6516a280ac1018f68d070c55048837abfb505c955a8bd2f1a97c12013b1545ed3193446732822f80cea490422fcd248df46fc214146a2e02df86c7d2ab0c7e821250522b51ac1d1816890321689bf005bd064a723082c81d1a897727edd49977817b7bd6115497bdb5290620a032345f6b90933eb5eb2edf82f54d0a3a0b0bd240a10475060b249f94afce40eab2192f3088ca5fc3b3496e8d3582e3b108dfaefc04590bb5c8fe5d7b6ba378ba5)
(br 96
(k 9 19 0x2732978ad6a012556a1d3133d822d2d415ca6e71814fe09f1cc7c90156a832d4505f6b957859964a4115114653c8843a0a4bad794e313d6a3d4187514162a2d415ca6e255f07456a300a7f3293ed3e1615924b4e6059bd47623b82d3e832492819b6ad028559e6d1cc2a6d0bb3ee476dcb3db60adb82f1da1a08174bdbde91aae344ea860feaeea8168fedddc9e48864ca0a7f0f3728d3f925cc79109d51a69bf8155c8c2b30c14050ae0aea79cf00b2e7300e35fcf4a443bc82b7132e442d698840a0c895665131a8c240c0486c847915984061b3b3712a0a9e024150404013c86101371c4753c82b14fe06621b80c1d9d4ad82375582c0b4f012c46e14db988023609503912b51aac16372dc704e4137358a3009041436638620804aa1fc0452c5035303b04e8a8c3b3b85eac13a29dc846158c387963815a2e2411901314827114a980571208a4c57cd47f06baa0c4d4a46480d79fe445b808ba174114a78230b8c4045210412e63a490a42f6e2342e822924556793f8049a463986201048bee94dc0094d04f2be235043fcb89474922aee14c0d8e3761904533c8a68d41ed0ffcf4d51e8018d3685c7a73371b89)
(k 9 20 0x50e19b1a14e63d005da2989b765f1346b2e4b808544ba94f253015d85bb9da31d8a6a0b0d54c1da19280c882f815e4ccf6343c9e8e6797749014f63b0dda42a5d144b2090f74a512f1a66c284f6b551a532d68c228bcae86197190125d34a84692ebca8865cc1c611c81caa6959a6ca5090e4ba6944ac9ea3f398072095cb8cc28750fda41ca506ea2f234acdd564073c8eb2e321581585bc48928f4f2c605fac2590abac4f1ffd741cc3964336156dc85db6bf9742bb707074fe0967cb5825f0a814e202a3ed5a431a15dc3f902a08975a8156e0ebd04239055e9ec070359a51701e829f5d472b22c84a1c015650f722e0ad9c1d1b95c063abd87b752b328e564852384d2837339f46779619fd12b21943b484a79199cd0ec6462d4c28751318b507049f4c6b7370dfe2a925225c450cc8809f4b2051f4569b3784285190491427071bdea45678d5651c134b2032ebb76873223d890058c768f544beae69004720a91c9d0a1e402b3db17c68620b4fe8caad599cc690ec3a2af401748727d271828e3cc78161544056782cd245448d422a259deb1a0147ff513daf53fab213a7c65938f4f3224f631705aee3d22b3c378a8dc5d12923609dbc1645049aa03a39644e05353480a2d1d9ec8e13cb40a2f92c40aad35348dc5c47498b)))))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000401000000408004001000000000000000000000001, 0x150540100011d5049400000010000000000000000000) :=
(br 140
(k 6 9 0x15fe230825303eb8455c8b1ea4f94579d01b5e1785e4208c49cdb4e95c839d229c480504353da7)
(br 154
(k 4 8 0x162a5f03fb5f4feb899bc7229)
(br 100
(k 7 13 0xfc09af44483128b0b8042d234e639a19485c43158046b021486516120f31229112185c1785c271235510b0301def3baac0312dd00cab8900a1a7d7c1d571165a518048a1f3985ca120af4e61f0bb8c487810ddd5fa5121fd7)
(br 139
(k 8 15 0x1424098ce291bd1e8628272b98960d39cd8756505464f25f610637a2f17c8b369a27842890d158c266a08f8162bf5961a2509034b64138a241c05a8c1283d328d064222cff2151f07c9a0b193120c03ec5f3d369181c9f120192a5898f244824575e41bb582af634084a890cac4ca0fb1466a07fa7c38b182416038fc4fb8f22581ca968269b06a2c6a410180e09885bfe592504cc258b45565a32169c52a5fa312a070a92e6c15194d010599b8909b045a16e8acc2d0b62426532f928a6f744ac4895fa339)
(k 9 20 0x47da9c520398c1612bdd222289098f5d401045d489068f4a401618d604ec451e49600d39a9c654111c84d2a22426ca3d0b042764b02c6aa26325090128a860a7221894d069dca389eaf4448fed4625258c562261a9cc07dc4a8cfc68a98f412a30e2ee733f12b1d0cf7c51d02676830fc2601411e476623cca9940f4c26ae6120481d2cac3b02c8402497375e39128749b1325462090b890622d0ce68233652148763102cbc04b700ee912032883217362e4684488c685c039a82098291189058751488aacb42d099c85a0b449fde8e2b71356e17cf8b004521a046b62473f640e26430461fd5b8bc820706809562b1142cfc7c547902d46008498c208092cca7529c088a0940877140c03318a3559dc041f601f6650321c08ca530b2d00d621fd874ea712980b530087f6d13896b144b7961112764100802321d6266d3407d9e44a04e2b445a3ba7e8d5672189949a4b0d4e6da2fe8c13ca8c745aee389586b567e096e2d127824ef12cf27c2c1dada2c52070d02c2a410841c1219012245a3b04856ac5626388c60b132180b0e8fa7cfcab099c8a6131c81ebaf85a0d18482070f83452260e9c814e780b2d6286889167336964de0b2b3dc7407d8747a0b1580d250113030343a290561a2903fd360b03416025a3245aa30d344a44c14914443a72be158745f288599e292d3f0743903d757)))))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000401000000408004000000000000000000000000001, 0x150540100011d5049441000011000000000000000000) :=
(br 100
(br 84
(k 8 17 0xcc46262a05b1b417b4cb48ae23aa8453c8fc262a15954268e3d33291a4c13302a9f41aa844f61329548aa13009ccd2824a2681b117b2a8aa521606d1ce600888a4d41440a94aad98522656012a42c011108a1927a4d0422231b0a415935ece62347352d0e66b07118ab12e881c08a64665e9e2347890462d2adc8009a8ee253ea98f6e62422a91cc6a210720a3c3995d042f3d08a3c11398382229449e4851c2a178ece6230e62415238851e891e984a429448c804cd7c334c816d195c69914d0484d042b025890997c361169228d5341c13150f)
(k 9 20 0xe2751a918561b1c9985e214a895563951e28361c826cd465a3f1cc1a308863624c52688212211305269235da2c8203a2c3d8d958826b4181b234a9594cec230d908488544fd2327c4a7c3afa8ecbe6106d4cb41ca29371caa5e13c725a5509848869685a91638a46c2606c48ef0d45a25b42a4662220463615114485603108e6042f46838862fee834a4cc168682c6a348ec8e0dbb1160e57fc6b7c045504c5a331480636d46411835462206842090595746b38d0106a45413f148b3231a90c83121ccaa52012f45e888ccf247120d150756906b9cf7160890ce299158a45e0d1e5424530937145d95c1d6a662b82d227f1a068ccd20750621628d50c6652a9230342fd5e87e3306984fa4712063487e2d559546652088cc12292506252010b0220243119a8a1398ccc26923890247d10d186af82a0f66119abc6a087114c690484418a8b48312052af1a450ae2912336095c1a99034671a413d00fb290081d6a1e8580eb59f5f13510023173852720681ab9d42a558bb06f095c0c2a2b91532350a889c43f3484ca429918d06993110440ce6710a919920904472158fc0cd409a68e494011a8a41a16f6489ea466884ca2088cc72092303890367d15978243344a6912261eb20b44a991a8e40691de81adb26d50a84723348544691b7dcca55203c6946aa4e23365836f472389cc1a120a86c12035123894b))
(br 68
(k 7 11 0x26b78640133eae02d2350d815132a8550b3a9348c2d039649a0f3526c32353488d1c0044fb2b8588904c709e8e7141351b1f08cca21239d47b08d1c570fdb49751e0c536f6e7348c71eb6142dea23da8412c61363b0fd889aaf5512c8a20963bb410d)
(br 84
(k 9 20 0x13647e9d8c4122ac2af4c62155a31b74495a65ab2b4d45732b08ca1259470ef120112d74472e9982ca3af4cca43608e0d1114ccef81a57b2e24897111ca41e00435079ad6ebd8906888a6653c20cca0d2933719c55c2c4cca4e24dd90652b0e8be632c9282ca4095e9441d2d8d45d5f4b3186b2f9357ab6514c8ce25529e871e1144abd095a52d0a0b26c661912a385372a58638756a834b5543156094755455134b0394d88a0c3a46b26617e4b285059f948451b0ac22132954b8809308535b571112c1261290ec66473c80b18211dad86434540b2094288898bc360d2a8fc549b22265563531c473d854ac4c093eaf4171252a9045a77596c8e26c7c495c2a367a26407ec8854ae690b4029eb909b32e2222dae408965343c179acf7225ca885b1b07f96c4838191e45613472d0622b470645222be1a87826ae194ae8e6910ca4221619894f2c66395caa2d09e8e5f1309401350c9986fad9cda4110f1b4d00bed1dad14a203fc422686764a2d20bf4d41a86d1cd2211107214c20926974afdf0232a4504a78697b9f53476631440ff488d72a0e03fc25ec26a381c425d004fbbe268fa0134b180212cd214a2110083a78f20b18c9b4f22be09bbe03fc429fa226824fb22590f8941)
(br 86
(k 6 13 0x593998c17986510cc28b2c67b238f0525b214be48ad8891e5b448beaf2d9ea4cda11332316e342a1a03552692e9424d42a8a7964153d91322638d41)
(br 88
(k 9 16 0xd2f30a55c1fab908ff0795c1fab985225b21b4298c24144bb121b34dca688e5d2b9cd6434c280231bccb257475d9cd356c288248a0486a6d19a79ad8cb20bdb4d30a28412c6852c9ad5decf30ec4ac6852c9c8681a31c28ac6142855bc9a184721a5d0a1510d6306d34cc09142853186a39b6db4e0d98c9b6a1a4447b2f995441b044ac7e9a05565bc3d985441c07158de453ba143407d18d66f57ec81a0749abc07718907f3521ba75a85d0d0568e9ab5368364fd8d61a6f0733bbe10b582a70a84ac60697c2a426101dcf86977528907e038de080c3f6f6150fc844c379d854038ac48132931b881b3ea6318510719114be031ad19ee53253900e0d2f298ac3e444a9a412c6850d2360d3181ca41eb1456030d4295a0e2680c2ab2144cc7a7926b1b78031cb193414d088472156f251640d949949a69068264aa2329374c295f0b578d)
(k 9 21 0x20c9ea22f3344ae82432b085e320cb9c6818a5a18545e0129f03dbb7c6c0244d2cc6ab0c81e24232bac888961ca89bb0555c4c151b01a8896854d8acb31955065cf21a2436194b09006112b06fd9b2a80c24324625864e66126cae1300d9e56ab0da8954fe35a42503a14661903b1e620598ca3c51981cd42304da44b6d03b28840723ae81ac46dd8f4f4684722dab608412a9864763510a88be341b0ab6e8612c72871e460aeaa46ba18a5e3a91c8914111c9d63c0e3184c24d51d4c646a2060c71e597b1742b8448c5e2a84a5b4984420388f1c838b2254ba30998d451c328ed44ba0d908c76291c7e0309ab896751d9982baa92c26f6478f233d056ae3f0f42145c5194631d8ea392357430a23a9ea3c8ccd7c34ab8a948211c818d21e150c442150e426153a8ed1a6eb4884a5446d0385433118456dac3b81d2221110a84c4853a3cd28e155748976ba1a41b1990ded5c43030865b239a55c59038f23214de4319a442d0d62928da4125a0f8f026a48e26bc34aba442f5d24624daa9cb0d))))))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000001000000408004050000000000000000000000001, 0x154544100011d5049400000010000000000000000000) :=
(br 164
(k 8 17 0x8d662e1642eaa2b0dc586a17cce33eaa2cac53418fe41b4a862b8ee1739278367b0b958020fda649eaa16954cfa603f6b6930c8f83649ab93c229f57c06350361f7d375517d56811299c714f228d4ae57668201f6fe2f8b8ea2155b38774bbac4a561d1a8f84b2b0fc09e856b352a48823d14c48927b0522b37078e71c36189f4c2821c5120f27a6526ee44868a5390687e7d7ef415a047c33a4d04267f5722402f65f6b)
(br 84
(k 7 18 0x1b8c41e4754904d607a0c0c549048e29d92dd688451a3bd861414b8937a765ea5cb6470e206431ba485e972cd1d7e83425386b7a4717e1e259ba4d28589d91d055c5490d1d4f3214b1cae0bc7606529bba913860a67d1217132f482f65283226c31ae851cf4af00d12469dab54a4724a18c70eb0e253e63b3982267a064128e6941294d2a90c41282bf5725)
(br 174
(k 8 17 0x3394c0d99cdf2292d2fcdc37c8fe6e02d54032d91ee50c458b208f6d60b6448a0f2fdfd281e0d8041f9217e0cb41b8d85300c588c3efc951ae954282528a4768c0584c96310681fe9b90c4677239667b2388e2dfe9412cb10ca42194aa4a53f85b48561d03d140f0eb1e8c2d5fbf0040115b38565a0267c0226359b2121fb412524ce2bf148f7d21f99c1abf05aac82864996652bf9f3d)
(k 9 20 0xf2f90440948e4ce1b5319c363fd0a63607d8070306ee0257e5ac300612bf204ce5a2b1a9be4b1130b9ac040f14c1ff037225ab1770acd60303fe534081a551097e41b96737c89e2602489237a49122ff164104c6e022f6246a494590440bbb249ee2408e405621ff0533f8ae46f49241072137f20c5881433f9a4041be46e690120ddc964f712d1ec0f389be4932a0f9112ee69278896923902820332323a83f3907b849540cea6aab01248033e83f6021f2206c6a0901638a5261b80c1e6dd8a65c4017f142360da7001037f2186cbe0fbf77a306a058e4813382cdc041495875c4d14f0e4bd55d19c50f54c30797a55239c89e436705a0886279dcce712ace2872e28dfce2b11a8082e2c971499d269400c03b7622917f24298796831a91f4621ffded385247579c53c5edf9052a25c3f66a3494a1835098740c8e03ec3629d9055350e818b40980ecd1bf8a93ddeafc55431144fd0fec862d0b456a72193d7e07d8e8b384324cb91ca6947f2386cd21c8b992219ca088ebda52942e53333e418d47505d642cc10d621914f67072031b955057e05f2e063125a7956fe120be062b069ac05864b0981d55805fcee5498b7a55435f83ce45523a9c030783ec2652159aa9f5e0992e9e43679f25024671482dd40b2580c2b5e82dd421c33700367bd048068529f783416099520d6d20958d5ec1d6c556897109a7c750b5f3d))))

private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000001000000408004040000000000000000000000001, 0x154544100011d5049410000010000000000000000000) :=
(br 86
(k 9 18 0x1ba8840ded9d8e9db1b83c01cb88c725e078726e3bad29ca76d217115a61711ecfe7a2e234bcda4d4599446170bcc204ca5029b0d959d9b61b1726d1fe86ca40f65ad1d45f1b83cca5e3a9f9085f57ba984109d4f49a098157d3ec603cc32e170b1b46cc6fc4586c9e76690767d714b8fce429a041e1b2fa7c9a76c2299b452698e4632ea74fbd8260bfd4231619b84a0a45bd95a61188790a08b6a75c816ca31077714f82c56863d0237530898cf86354bce4143a84c7a211cb8af912a1028843ca446a2e5dd29f413ac163d46a2dee944d9fea56e8b0b86803f1cf42e7b4994a2c0f21a645a7ba50e486c15081b3b27ce4424f0f01b3e4f0507476c21b63516977b411dc0a1d47e2b673d3686c278f43c72158741e9f02b0a080b1629d04357ccc8505ee43abf0d4a72daa4a75f85c34527a5f99524ec290a61414afc7fa993b2fcbf0781fb724965ad00adb1bcb924842e4bca51a490916c6c7a8bdc57e0d8b1f)
(br 96
(br 88
(k 8 18 0x423e010ac0203903ea8240634da0de34daee5d890016f030796cba1f4fd4d381f328494e1f0c74fb237d4a7e54391d0528cce9516c58c14a9849a02257cc421d311fa78036cb443fec506654452f9ac07464696c7654c59284a51808fce41b9d856c23901a554d0c548dd123e01a854602ca99caf67a9879129f028fd9f86433d2c45a07e553421158b21eca0087c2607d490c720844c0fc31cf18a49426807245aa10055e430e8a4942539a357)
(br 153
(k 8 16 0x1271631010f9751207149da8b4981c14468856e025bbb9deda18994774a5d34c5e3e0b4baea1184994420ea54c414169a94d1f6e26a80b315b45a94751cd59ac6da2c6e1f011d4c4953f210af97751a44e251994dc06a68611602866d0ba108269c1cda8b14d0c9529e48671cd3b6ca762e33e0ba9b5283a4c366224c9546070903c26531fb28a45b52a2d0c03fb3707a2d181cb307b28260f0b075da1ff8eae293a5004aa1d079290826d6ae078520b1589889133a80d3ec52aa985502898261f6214daa48b8a7dd4fc1f834141603433d)
(k 9 20 0x1b6d0ca6ea7b9728ee7f3d0dd6c5b36c583110e6bbc468d2dae8a71f8e20a14cf9e86eb68b1f1940637189755f4a049d446919b5160f5690831919643e5e21438dd5a621b81f5a871d4bc0507909ad945087c0d161b3781f89009b84a6513036ae6f35969d83e6b4d2b4653a8bc5fd1b8ed64de0290d368b07909ae940d0998aaf38982037f04ca7124a94c064f907c80f8284edc0f5bd29feb4862694eea373f3d4500c5a953594c6f4a94c426b27e8dc05169ac53169bc0c6727e8dc37ba9ae946d0869c6d37819de8817db9b4c55a132e8ec8a3735a6805448fd14d6032241d248d49fa05753240d1f80d144c13f48aa6050f3d00c6e0d114311b8ec7cd675531f8840acba619cc2324d3287fad1f8ac1a4330804dc8b338a46a6d29516020a69c6e5e1e3244caa078ab5a5e431f9ed58fe47d8141b96e970f213a9e86e1d65cc60131252dc0aca2e07942188781272e24590c04018ed6c016c74c772e8b1f03a753f4f8c10ed3a9862091da2c0433d3bb8ce751f874760e99c7e067a1bec81339c5d4721d808b5fc07c8fc063b0eab9ac7fa01486421f0083c6c0798803b129ba81e12c100344ba8846ece312bc24521b3b00cb17100f91f9fe2406253d2b8ee3807c099dd43b099d40e626b4da3)))
(br 80
(k 8 17 0x179aeb5ce211520ee77aae8671c978addb3db5ad9725d0fab2ad0b9b6425e1f87e610f864acab66528b24cb61f20956052285cbe15c0eea612083207d89d4b58d68503ec16af2083e0392cf482aa1063552170fcd9788c59569756e49559045920d988ca45b978d6134102fa7410d0fc48e83a7b1741e4655108520e97c52aab3418208297954b27d67d9c81a00436a5664d810ea0fe868e516291ec025649006050d1c8e87c38959343d9c1497acc9a6b0f85ca8d6390dc814497dac56821f0bca49a761ecc476028e4c20f01fa49a1b308302b89ecba33593081edc4919954462fd6086b903f754b72f2081e61b32969)
(br 88
(k 9 21 0x1b7da12148bce0586decc25e0c42e02612fb595a650284d34550e48a993ccb2526107c73625e10b58d6b3178fa72159ac662f03e8dec42323e842390d0d60b124a3a0280cd6239026b5581e840cd351c065d0b98c1731004647c3e829cc480ce84bd521f473893512361f43e3e8751cbc840ed1865562114202f73e86d5a9a0d1587946d3005ac8a2b0b406aa159f535ec7d2c84f97b188fa42532a0ea04ab2fd48be1f3dc48d6079ec3ec66734604373d83cb27d1b4d0346f1b08a361f2117c3ed3392f1622d1b079585e13293b0042d1a83a2ff3b10c22a1808834535ab98c9468a64bfb03b0c9a6387fd8a4890c0f46250111cda1b1217dbef341874c65917f9e69a1913476f7428368c6c00c5b062505808359401a14166701132893b328643401068db0e543d88572e2573087ca4612c835560f01c9a651e899584816cdf3471184dc4d4696c2ef6022b8b61717a2dec7c6c1b80cf6021646e7b01438969)
(k 8 16 0x9f2a90488c1fb3f95d6e008323144d4d38359ea7cccaeba05db53e57cb05c1a82d0c66029f2bd796c3086e9b1d98405248c9788c873688432798eccf33ccc1c336d1b40f2e10db924bd6d749b2a81282908dcc25e066055b6aae5367a6d231fc363a984bc61b30bcea66622e01d729b30d9807b7176915a9b308dd72d21252334aab60d44935d62dca5120ac26521e1d5541220cbc7eb7890b8cc564d3701a48358172c0f125b07612870ad2a753f04c09371fa4949e87609094bc2cdea9732e697824d36e34bac0a55170093dcf38a440fd17d8aa3b04ab42fbf723e3add2038b8ddc47f0f9755e1a5b8b)))))

private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000001100000408004001000000000000000000000001, 0x154540100011d5049440000010000000000000000000) :=
(br 178
(k 9 20 0xfc13f72a47ea61481f609aad9dfc558d43a7e0f14f7a0ac384d4c1fe84c950ea058653338787581338a43a064325c4609157fe11240969af4965dcd0a212157f02ece631bc7f2296689237079b475055be9d90f24b2e93e55251bdca6369e496b6bd0ad3d781283098a67414908c4c63785cdabdd904db80a351b94c0683014cef2ab10eb795048543c153fa570c31258b6670f3caac4fbc72d48ce53a703ca64a9884528d38690c69944348a1d9666f9c3b3292c13de4d0bd3682062985ebdaf2192cdc1d29b0cea20bacdcfc53619c426379d0eaa6148345fd12bc83a0b03074969d48b3cdc26678dc3d7c204ce1e3f3ab89dd9e0cbc87e1fe7e1834147c1fdb1d0e7151b140de282b8e21b8436a31fd9dd2cce114520b43678543893f61c262fb3c6d4c0a486db1bdeb942eb69d04dbd4eadaa40c17b556d5205148a81ea9a514cce050245206152042a1704ceaac86e2fe1486e921bda02f07c9ae8d8b4e0e92d0d86174bc373a84c9a9ba70f1d4ba4d4e8a69209368f2f71f90d049606178ea3c979f88696235f73)
(br 86
(k 8 17 0x1e47ea67141a19fc3601f2e2a72ac3a1b4e83aabb90dc079e2956e8d97118e2730f92d3aabb907ca19b4752f92c38c083e41488e78a8155ca750c2ddc1b2f82d1881a446e29116384d1b8fe41b5e9e259941d42aa7b946b88343eba3f8341d3f074ea17b08ff23731e3881753c874960d5f211344a129943a520b31051a952d32e85c9b22816b69d549b4ba1731044bc0bcb89a656119484fca77341)
(br 80
(k 8 15 0x3bd38efd65d710753c38a7404d4b905f69d5c8e87f674d9de4a9e66d423a9d774312a723b33825241793464197f6d12c620d2693a2fcb6c963105845532782cb46d248187f4069893ada3ba10a665048c5c407758253d3a266e188ee4f09934f2e29d0682e37043a6450bbb83817834163245776d0f26d4207fadc810ea650683bba78d41c8499c0108412a718bb85a134f0707fa65298650dc41d0750c2e359d06426dabe188625a7f36c067f750b41e190901c97fc42be0f093acd85109188e83387c725e6da841a1f00ae807179740642359b7506a7e0d0343e4203ed8aa3311d5b05)
(br 176
(k 7 15 0x46825c4292da191a740e09d33cbadf281c5cda025c42975825cc2e92188bf22909fe35530c60914b8a485e296d14c041a94b953ae60393ae9249d7945c3c36cb8049272bacda49170306e1924ad8a53a0e5021d87f59a295b772ccb69d26c4acd25c74b91377248b8a85b17dc82a1d46908e212149a85f9074e2630598ba40e2e0a0d)
(br 146
(k 8 14 0xd2903ab7deda0711a3232a35449b01205b69b438c603952dc748405fadd4bc68aa45d44509b154881e3574241d1f8e41e03f450e6d952570c2fca9680eedad8398b88f20ff85d013c8ca57d845954099d75c40be54ce46efa205572092319c3f00d18629abb360dd00bb455756c1b0e860539262092e8315b46838f81195128740f1289a599509424044a9093c951c874f2e24a809f82e111483ab66212864ba08536b63a091f41)
(k 9 18 0x2653218ff49a218fd0695102869e5fd1244182d3a1db924a18929e398ca9302ee254865fd0e92e730bbb8d42fea7a0807c8eccbaa130722ff4a995040d504872346490905d2587c44035e0b5dc9e14c5a221d1fe93477410ec12770143251cc491aa04ce32296d1b412751040e33e38b213344c607011aa9853130efb8020771d4c5a6d114f2030eca98c885e214d9ca2e299e4390326e9d24da14f449a020b9cd4e0eee388955e0d4b49b2a48b38030238a0562069e1e518ef531887a6c7e170261e57c94c0f3c8ba7412410126c5a14c4a22714906a1874071c8b41a4905e094eca98462460c45ca241008588cb38ec8a1705c5e072687e880f258fe366c65039e49a9b1304c5340e88eb8bb8a8e22903521d194c5323aa3881d714f074e8ca128758bda1c4ce29d591030a6d133a549f221e298b4952983ea7db07018dd811344b6214ee40d0c070680c3e9eee3b8a40e736d14c0603ca71a73710b88d9739a440600302c79507fca62d5584dc5dc026058a25db4f05cd504611881e2e09208826703ec670ee883fe13298b5dcba2abe0bd06a6311f81cab1343c0e09010e80f5596a6c028103e45340e19021d0ff8221f8054c62d6ee14cbec50488a8c36274640e921d076652fa986b16a9b38c7531d0b42d672531c830e83e4d6530087fddd0c230681c3e258c412174e87d240692c029d5b2058a048e8cb8e009291a1a78522136994823685cc43109438461f4f3537))))))

private theorem closed0_19 : ClosedState 0 238 (0x200000000000000000001000000408004001100000000000000000000001, 0x154541100011d5049440000010000000000000000000) :=
(br 178
(k 8 16 0xa586673c83c33ad8243a92cbc0f650a948281b9248d6d96860757892430ca1d5d18827142ead95a19d8e47ba5ea194828c1290a83fbcf1300982926c4a431451be2a167e1b0ca23d334c42a15d24e699a0e3e7ba1d9e492184a0dc7fa5f0dbc8521b0f1b77c00c6a3fd0dd390d264c00d74031b86db526be7c2305ea53384e4e9c5199c26c70dd38380e04d6e94464b3710cc15b04d825201f33e872a84e4d7c130eba63a84d7c8a1625d880ad967b543107250317c361da6ca44a450f16c7c638fca42593338e95d3c87c2b0ea4c7fa3ce3a18a87705b65b42a09ac41615a842b9f1146db42b4e1faf5705e3b6681e3552a57f)
(k 9 18 0x149aa004440eb62903354ee07498a57c458881c0203948776ebbc443ff1a92a258b03adb2c1409968a479050599409ae85d96256f41ff4581c7c9454494fa2c2a910452892818df9ce73c8251115a540b1d298187724a981c559cb12c416063714c15b1e73f05441974120622ab0c41216048dc2a565a2a82b29b10ce3717ec441ff15928110300854b412a286222088485e38ca791743e0e204462c931491679738c916230fa4546294f87fc94145d02835e688d3c0a22b70f8a5969f0443e2965bba4d7d0c1d9184a9b09f79a08b7644a52ea444bce060b4dc062fc97417ab4ba055b53a4f74360e52a9c065d29c7fd11b743fed2c9992a33c993ba259107f2dd17694192f7113fe96896479c01cdd4eaf8d54b2c6db4129b811b340d0c3605ed095920384c36caee08c6e875f8e0f295518947feb601d0dba5201c3bc6cb1b40e52ee0ffa2fb6eb2e4d7c79085943e0cf772e8881d6f940773446b66e2d8dcdbb61b03fb16ac44a1c805dd6d7e2c293b55eba112db342eabc36621d90b682f3099c8c42a5931954a0918885a61f2d9741c1fe46e5f016440e015b0dfb27161e1948a16c9588b427e9e4521759a561305994025ab1e7194f20bc705af26514af8e30f0ed184b1897c3c864a2aae0dc06d58d54a94211d83c3181c1f1611d3989ac2a2444a4991b687f208db40f4ee90a9484a93cb57014420781e750b2480ac6626b117f))

private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000001000000408004001000000000000000000000001, 0x154545100011d5049440100010000000000000000000) :=
(br 112
(br 176
(k 8 16 0x2f4f1919ca2c9058161b02b248c767a0a60f3da73501cb60572807c8d5dc0a4f970fc5a2b078d416c8898148c9d1e5a235028ff407c93c0a35c7bd12a67c91a8fc1ae3814da067a1aa74050180b6203ecd40e3fd14c5a351ee3d1b882f6d9b65c97538d4a7c70072f3b7b3e20c461dde968864f1aa98622343af54e0aad92851015b6ee5e13fd9c9153b1c0e8c390986de483018261e018586c0a7a01c681d1a8b8f43d131c814b1648f46a3b8b46b8f46e20072e2f3fda04f0486124ed3a961d9553a5e109f80e6d14d422b131c82c633082d9c3dcc53096424a9b06e96f21687f6048c40cce1b63d184a0b06c0e1e237357)
(br 174
(k 8 15 0x6cacda311794e036d854aa1e4376e6212c42620ed09b9bc951b8c40a8253a423bdd8701e37a12bc3bc696d0c056ee797e441dca340e6c8c28cdfe763d0285e4a08b294e2d284dd0e088a9363b1ba1c2aa6c0aef727ff1bf48cd13295fe3d1fa7c0a01a542d1f8f40a86017b6373d4887a2bba479e3e0cbbb1a0e209b437019e8220b6c8a64b43159281d0d9dd0c1f461b9d4d91ea583c4128a98ade443344f3ba46e64db6d0e410adaa3b32b47740e32a7ecd53683a03cf4961fdddcf5d)
(k 9 18 0xa33954e35338a26d05d91b51a028aff77d99f03a4ac90580601844f25683059686e1683e42d79519953e7e2a82208819267f14530bce4810e8942d530aca73e060aa2316b35dd3ea66e05ac46e4acf924fd9c03e4162d774f8d99a3707fc8107c994113ad187221038751107fcac08dde8d8a2e87fcc4514b2505194420e89fe622a86e362d5314c3a9703a5aac193280c4a56328c42cd1328ee1fd8fe8c113a8e494157d0c1f0b4f293768a80c40c7eb63e12a53698ec44365fb10d115111b97c365a689725f790b230b4491de8aea18dd4990f44141106c6ac707829c43e089246e0543651ee6f0387711d9cf578aa6392c5a07cfb8b366889254d0c10cbbee53cd9f254f026c3231d446e217187ba3e0f25805ef0a605230bee94e872f96c0f491fd903f629970c1f6e03fb8619128f85fb90283c0b0beb479299241f623fb39e0971c030544a03c729ba9e4922a8142d0c6d8dcf243af8a64b0f233045c46d3cb8d8dd07ca05866712c2983e75764530287ce21571cceea794301ffc563e78a7971bed036760918e671b0f158fc066084b1b9748876250183cac3b4e8247e4b4691afb9836435396e354e8e6bd2e8d53bca3cd38184a1594d3bbb22098d46fb21a494e03ec3722490f9f3d)))
(br 86
(k 8 17 0xffc033d05ffc60f482e20e82c39371d40ce633c9e7c37ca1ea4e634524894dd0b03212864aa4edd4f05f18a8b8638d80c7e714f9e831031f83115818fe7c1e988fc6c3f4be53518a3f18e6e3605cf83cf69c22a6cc47e811e82f1f92d94ba15ab7ba4b1764cf432a2974dee22e0f326713aa5bd4f56d458319e8756d268b0d989a84e8b1e96ce20c70c1e6a1141050161e4698f862f0324e9c09a0a0296e79256d267101403ed820f4b7a93cf4926a4e09c678b9cf08bbad9c4e47a8a3525c1e05459b42c366204a455b2701425771da5a25270943fc717cf1503c061f86c9e233d9d7f07e8a2a87fe7f1ca542c113c828768887c14aa4a07e9e22772d43)
(br 88
(k 7 16 0xe3009ab886c298078c7a06e8a498b0c2193444e1e65455882c39138bc0e4a9e3d17150d5869f25c4e12dc8023f35930f81fe85a04ee6f1122c1d07824d5c41730c12e27a0aa70df42d51083bdb8b07f2df1f05fd4f0b7b41f81645df350c309bc4c07368183a0a0119a8a050b66c031b8edbccd011157)
(br 100
(k 7 14 0xd11283a4515045128e93ec8564182c488556c4e73bb7f77248721cb784e150b00b41eef17ca157f25013946c09fa1625375497cf409c9f1615390d8945f22285c37118d8242c9344d6f3702c0c00818dc262c3f0d879030dd78e63f2595423037f499e836062190b030d87e8701a057c0586e5c4e6f164900496121f06c4e5f3d4f35)
(br 142
(k 9 15 0x136212985c0e8b2942e188241d166e4081c0c99424ea5ac50e818ca37409f8c71d16856ca2712c1e011580c242d61ba98c140b579540322c046305a992cb4010e83a06c1c5006818b38924fc0ffabdaa3606cc5639c514a26267a4ce27e31bbd02960a9e298ac1b270492c3b0eb040e623185d169303b880fb05b045a7e3186d4e0052eb66203b46e2124086c164e0a03e4270dbc8944d43caa8c811b87fc1b530f18c420ee952281c2c46b6623b14663710928e040dfc5b57a4d86712a843c9bc9c52a205c70c14c77a92d0e0392c6c3c63b2c9cf293609c4274f9c414070594d4a1efe196843882cd954fe53254ea315187819e819092443109a305ac162808fc0a0b4040aef0213b18b61b0772d638fca6167121c13021b8b01202459e58e624b3882a78e229ed83c0da58ac626e05818e293c53d5f)
(br 72
(k 8 16 0x75e53c8fe551c93c7e2a09aac9e1b5f0ecdc5d1d8ad06310312ae27f0504c021fc099c0e0f58c0e390c47f8e6e1b6d82167038e436be1198c62a3030e430958740a315f0d80509a79547a2a06c02626b3086421653703b8e4a8282a1e0286d948100a022989b88f57c9f792409d4ca535584c367f0ce05038c832a2311509665151881865311f9b96a281d031392a0ade1b854532e988622157d4872e7ad02a0eaf3f80129a78012b098149f6ce0048592531742a0102a79c8c806376f250a2cab700a949b270544eaf0047f264fd1dbca0513bf8b766a4c54029083ce66e7a02a023f93254f57c4fc814013bc5e151f8056d9600db82dc5add52cb15274f57802a6c7fea9038a83ce611484e66e02a4c36be7a4fb0b)
(k 9 17 0x32894ba129947e008942c3a8618884ba1f008d91fd8947fe688940f97f5710dc67f05022020514afe010f00c3fe07fd026090d5c1f24084d942beaaac3ac515c7fe1c82dff67b46893516653b1949c15719164fd6a87c840fe98d9a1d9944e1380c581c3e6203d64430aa622f8b21045b695dc09a795d862d155862bf78ddddf5e218147e21858ba1fcd3f9e87f07fddc9e09928721f1ad3c92770e5b4b4153b8382a3f078dc5a95055c67f4a8b5dc2c2fca803021f038be1ff83fe45433f8280bcd3f9e8c8d6073182d627f114c21935968ba0f41479c30b16abf6c190b5d4450c988182d450c411c30a859bcd8214d974c22a1363e59308a8c210a6c5ff4582eda979c055e42c7bde228ec4aa54d1547e6f9acb41ff0e54c1632029347e0a89c624d0b4d80e39058c9bd68191d818c64080472e7269b9249c3b6b6f)))))))

private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000001000000408004000004000000000000000000001, 0x154540100011d5049441000010000000000000000000) :=
(br 154
(k 7 14 0x13ab6221b2749d4f6913ab71a01a94321b9706d20cc96d3c43eaa75861281565472e522186415036228a9e25c5916819540a861f4aa861533529489e16cba9e2aa54be7a2c7513a95247c1dc9f6994518c4f6f410cc0cdeb2edf66a0854ac632c989befe52a517)
(br 100
(k 9 19 0x1b34849368d48d1a3916c4a2a220d8e6a40308ce41f4a229854a0cb453d3c9841e46371223d141a089781b12613cc420d03091841a3aa64720d159847f903095c15341a240d159a8788a148ce3a2b41924160608ca4c21e1240c090f892f097030a9d47faa0d83d2c1a420a4440dad8846a1ed2248ce3904918228914cb8391124978f52324893121f4a254a41b1a8891e9f21b482a4b54834842cd3c6cbc9fa525c1e95fa21295291a34cc50842094b231d812752f068520d4699c4af82225c44e4b30b6992f5a2937190351a17884c24b46c485247a7a7c6a0d8ec562f3545ff47a94a42f448691a34398eca41ace13b4af81a0bc22dd3991948d3b32091225068a4859c0cad4186c526e3381a22088a89c115f2345e6e1fc82a625130b513244a0b148824b9f1a8d2146cc1adaa520a7b7c331a9fcf5479bc5fd1097b0cc18b970a4060df22b18b0f045e698f1428fb3348341794a9aa5b42f478c40fd0ee25522a1ff45206cee9c6a092ff83fe0b0cd4e2a534c59184b158741e0bf52ecfa6598848272208442c21098bfe35064ce06612684c6bd813d6c068a2a910ad060b02c6a7f96081d15914bd565f1fe59c3710a8c7a793f0546a933987a2b078462b8e1d82a3d3fcaf99948335217b0c5ca3cff22f5f3d83e941988a494a3b1480cf6370326a3e80c0fd3db900c323749891f)
(br 80
(k 7 12 0x778464f3508c0554c6adc01a28d42445bd45e325967690ce9577028ee8dd51350a090fc8c48622129974390f13a485d45ba9ee67850310b338e65d645d4b065244d2c974764913a447d6c43178c41f3485c17378182e1f7b07ac8852375848b2da5225c0b1c824d492b21da8936092e944f7122941)
(br 88
(k 8 15 0x13c0d4909cbadf249cf4c21139c49a068842a931a00fd458240c0b2e1523c2a2704a2227914bc680fd818552564099861c4e36e5c0a9241f621e414d416360d01ac84e7307ecdf5093c9f2669f5858c0eb088b2e7306c48b8ee350da0914a6cd25d4f632c8b356825344f2e04f2e622c9584ecb56868ff625c9f3162e159f41127068fa8906b1c6bd862b342b7c4e428b2c1429a89e5c850ca211793869a634ad0ce4e7b318d866521946d850a2e234b222199e45d0a4b8f49e2712139840693a842a6e034951)
(br 68
(k 6 10 0x3feab45d5206c0a770c9644411f2ea2711235b57817915c43fd868b84ec732c1227158885c1a6ab91f)
(br 72
(k 8 17 0x9d1e185d40aa5d6a282c1d9d44e05712d9a83f01942393782b642b0283f3ceb2da5dfc2328475b74b814f67a314f48a99911b1623693335909f20f174767b189ccf472918703cfa7b1787c33c8ac4f6330facb18fe2ddc4e61f318a8cd84a43d20c3e353da840507e2fd6aa78cd742147c547a7f19d689e3d0ab7c4f93dc7e58691e2145f8f489d5ab961ab90ac48751da144eb1714481387ed1f96310d49)
(br 56
(k 6 12 0x27258891a7d5e8f0244ecd3096c250c8760505a6c61a7a49c56c13abe3cd41a22248ea0f399ec12211b068754792434fa766d81f6655b891f)
(k 9 19 0xffa8710c1e6d593d42f0c8e61c0f0765e569b87e5fdaeba96e971f4146a72b21d4f50e62464b9cc1e4eaee9f3d86a9fd5973497564c6179742ed98c45e7d25cbaa6f6738731cd23518ce7b212066431e8767d9530cc5d40f029c8ea7d178c5ed6417ba9ece62b0913c28a78f462f673870c48769a1238f132336d164260f1cb4cbe02a88ee910297442b690d3c44751d8db5a07aea0f5d26c323b1cc287a43ad95174c4ccfe01e355d028d902ae945b6dd1e47b488ff07d6d0918751a87a393f9491b7dd2278a4d21c8ee96054308639258c48d1a66278f0aadb2c4f13a7c350183c452407fc9e0a1a9dc451d9e8ce054333af0d41e8d0f64647a78238f36ad888428ec9e52468d7482597e1476467a15330ba6691cb06215079992a2293121a12796962b479c45d4292a050ba3b13a28953c91431513c1fcac5dc77028fc561fd0aaed4f49cf05ad8662c8ec668504a180f4b204fd24d41a1f472610503a2b1547b38a34a91a5cfc3311898ad15479663080d6403652b0ba2a8f1554c550195fa865199851fe0aa3c348f31457d4fc20c44160f02996cc0d2ed197c284f11a84a28532ae84612212cc12c30e034ed422c8356cfa73035627d4aa848c5361632901abe14852cb036548c4b9775d3852eb5986cfc3f5387f44b4291a63428a66cf639a5c9a7614885268ca7ae87baea59f45225cb834263c0c83c9aea3709e7127ea146a12214fc221a3a8fc6d262426ce623b3a70d40a156105f0a7d669f92e0e4f253168150c0fd85adb91f))))))))

private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000001000000408004000000100000000000000000001, 0x154540100011d5049441004010000000000000000000) :=
(br 154
(k 8 16 0x12c9a672788aec4712403268e4aa624b4b8043f3a028e4fa2d19c2e490fa5e7494645900c5c170183e393ad9aa80510c6a7449190f96424852c85c031f18aaa0301c5c3e3a49168922b039ec060e8adc4ae039987c4cad33f42be48941f227f882f7565987fa651952c621f2082a89489a014ac9a295935855258b88f9967a5cb2672cd524b6911124a4644903f424a0c5e7447110453a82a2de1294c262787e7437888a4291f0a622291913a32175f04544139353a8e8262010b)
(br 88
(k 8 15 0x4e85ee64e8476f368de849d379c9753c9d08ff07238ee844ea2508bc690ca2945ec5d218e412694e9c440b786f90b5759077360b1c8de02f6d347ff09d3a3ffd992a12a92884d6f058741227cf470b29a4ea88de070504c485910a1804594299a74594e9c92a9d0085856017127424d65c290284d17888340c4d5087809478b1726979068e46b239a6848521192b5ce395989d72428e44e4289d847407090e52e27048de9a76a21f9f4090ea89641a2d91f26d2f1bc84d23b8925cb2b3179a4114d1d89c2145074f2692283879448ea8bdc687910ce8064d358ac2413019ac746e068ac09035904e1a8b5c82419038c41a2f1c818de378ea2c129d3700c129d615149)
(br 138
(k 8 18 0x5b1d84417f586191799c74598d5449a4a3b2745eb105e3e1325aa935130a651bc070999c1906d3ce908350fce86a2207d988e40899e75263928c1ff169944c240c2681f712130e89ace811c8671c834b49d38c489906ce89848780bf5dd2c15bc9165476099b4242b448c22d4d9f41aa7090f2909cd6071c84e4b26ad84e31038e4098edac62555b0d1646a311652e1f0bf081f3335c082ece2681e6b674080ea3133a1ceb31d129949d3b5104d54a42906852b2231d67f132c8e40e2b510937)
(br 112
(k 9 21 0x423b3d8640302a84ea214d8566285176da3db6e5d6e3159171e41edb1eaac6e3d83c07d5ac9142e4b1ed36539dc643d3aac89813470970a2f0bac8648a62562ddb4d230d0a213f168e4de13310f4dc428bc726237348756d6aa340fd2125e6d643856755ecb717234d206ba52eda320a4601fd2b05c42390701e610ba6cf2563185190bc62314ce0a7d2b41acd98393a8dc5c1a1d8750a5b9cc5a0717083b917c0a7a622e884dce6460351a17053da0cbc11ea81e5d2c2f2553a7200cf522731319552143082ab8570f349cd2e26d7f6d3fa17f6cd247f500f9a7214065e3b59214b2212583464590b0fa0d472154e3d0f0140303f65ce6320ac1fd09c2bd4fa370182d648c247307db7509eca799073c984a77a9ec8e975a569b6143e9e41d0a59b30965613024b267098e9d86a2c99cde6d791c83a2b131642b8507456756da58124b39214963913050cedb9d5b92d7c59ea8bfef62c92cdc10ab3723d6f47230da5d399b93261098ba831d0327c2c0eaaccd7c3b8e847b21b80c0e7300e7c9d3981cd5fc7a03af87ec1cbbd750a0a46a38ba890a5912cb2179f4ad6656a1545d4762de9d5a12098477d0244cad120b9d12c8a1d326acc9372c40c13ec59256ab5f4485fb0b075660a08f92d470fc66535f1130a3a064b24b04919a8aa850b0cc354b057711cb2351fc896092887d9d04af81606259668e23ab00ca20935026961e08c5e094b053db91f)
(br 152
(k 8 15 0x34a34b646c2a5c096a87cb6409a266532f8325f26a847525be9bbb8673f1367f594287e5f68b8caabcf7259fc94144d2292c3eb94f430bea2052d8195b3f9c53429818cec73f8941564031badc7c193a8db72132204cd29b4f2c9cc6a6f1b4de0dc6ada5902c8c687c420e1183d18919d42e1d7848177218d442919ec9999a4070f974d22f8440a590c4ba3b349bb5ad8243407f4fa39048182e6e778eaa11902d561d1dc3f647078b89103099de1e26acc669e46da004bd86592ac3a35078b838ee7f3e9c40bd54311c460caacb41d1ad09f44f0790c0f5f1b8d41c7c0914cd4fe0b3bc1f419445cdc7d1a92c66135f3d9d)
(br 84
(k 7 15 0x9489a819c46e0512c176e05877233538ce80b114176683002eb4b92ebf94f539a816af3a1aa6d32b702c551fa5cd425048e45a17eccce8345971438f12e16d1522730bcccea6c16cf3045e9f46932b61a389a8385488e9cbb260711486075b1828a354c9c4032b97df4173a7a16412ad850389cba478b)
(br 81
(k 7 13 0x2c9ad161d40c6e6a2dc756f2689c0492cb2729740d194cb707357120c0bf4da2703f42f5a0398ba86d0389c0fd3585eb4623a2589c8e23090ea092304c46372cb689c2f5e1a048760935013a60b038162f661a9e83545c78ce2e6e005ce2f8f2b4162e2305c46cef61b4162e3b0488c3d675f9d)
(k 9 20 0x18667048e40c23269bc8629a05325b1c81c5d039a8b69d005a49434988bc2c2f6f3702c56af3790a9a4c978240c6f40abc2b17a5c464a0a22018dc3d0dcfa1301d7a748c2155726468f03828754eaa8ea21050197868d20b1a80a694d8d4442b4e8bc34b13d0f0246e352d8d22323d727157278e20a029544212860deaed24f1a8383689e4cbc8e0ddb4d2d5073b691c0fd935709233856c221a048c229c221a3509239d0629b1a8626e5f550112a86c19746a0e84c0c9d1384d1a835f09029c83947974b11e4eb721992391a97427f9345e16059be6d64394b0962f692d8844d0ad6532de1644e7e2d0092c7207357100e6993354d2012300e5e07faa56c344d388d52e1a8d68b169100d30a2858e48c973af602c3cce4b014e2451a8dc1e85592145525ad90835711996c7104caa68da4f4b8841c0526a148e1347ece0b1792da42d298e4c44b210d41dbc14e8335aee4daa3133379185ea95b0d02472d5345b42f069c4127926838cc710241cdb7611cd60917885d7166d03cb9164d3d49a7ea10782b0d672a8aa21090557f110b0beaa72473a3201db55e1bc5af6833acb26e5f00c350d5fc665a03afaa8590717d9ecc3d6ca5ce646168d46e72338e506108e5066e01cb2c1019580856675f00406390f2f0047a3b88c9e0b554466a0d7f0b9d17))))))))

private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000001000000408004010000000000000000000000001, 0x154541104011d5049441004110000000000000000000) :=
(br 82
(k 9 18 0x4b2092645170172243038b30646ad80c5ec5d141fed6038dc168c8a5e44e87128768b2caa86fb2fb5879613e9ad420c23256730300436be2e3e832065f19d6a07059f4826e064b20b372faa86e7b3eb5c6d991e912582d5fd540cd62e0fa912c7b259d4641383c360fd8c804968f172f0325900d98afe75b2088610d1776320456afe4121a2816aea98d4d2342e8b1342085d09f829957d01bd2251394250b258a4ff20c78996699208014c81ce6272d278b8846ca303516a92a7a55d763caec162e22d1a172a5a6410cbcd095eea4b8f022fe2ba3c2e8220844fa13217b0315c0700a2c12c592c451a3893c7af8553ed9a8c757392e3cb30c87416f6129f51ebe863686d16004562905bf80e365a210648b2a80426425a8a4170606438bd16035fe55106125964ff28b7f0d9ec131eecc05b4ccff5485dfe2c9c17e922d2204c94aa2726833a6ce3d934aa0f03c9bde1603cfe0b3df7b043792d271e9e571b112306c9f344be4b1b21a781f22111181b7101fd54b895c2227072180307d487b47ad8d854a78ca3a080323d4952471b558361e112d4506d22770b6b5430895d042e160ac1c4fa78473d95a0c011785a1a084494e51e51c8d8f291f)
(br 92
(k 9 17 0x831a18914f605fa4b590c8b6f68e490647647138196d2589c0e56568ec32411089d54211381c93431a5e1b8ec08904ec0e31184ea272f190dc2f4709920ed9b8ee35edac1113a3c620762741a7a3a34922119029210cc6a5848a1009e4931e568c2a70481c82e76d065062f2f8549d76139cedabb10e987e010f4ab104676c5fd13106842d22bebdc6a88320714c422591d5c7afe49a90422241176228d0388e8d2f54817a0e3c9222010919234eaa110552da215115d9201cd651111ec1e49412508f209284c331a16b31606cf46b13fd062107bf820979ac358caec1d1c3d2493ba4cc0ac4a812044abe4b4f992c83f602084361586c1b157f27368074f338084e16a22e3f9dc273d57a0c2ff51aa78f2483c721988f901a0d3c9222272f1ad86870483c4e391925520d3c4492431e85239331903cf61c928f616b2621d8c584571ed487719bf8f45c23cf46c4ff14cfc0c9e87a4ff45898a75219a0d5249030b8a3098889d52175f5123)
(br 147
(k 6 10 0x5f182b6276c8361f0ffc02ae220129746a88c5cc510c8564a3d1f29037511dc019119128f44e0ac8a5e1efe0ea79dd179e82b18a889197191286e7afe1f2917)
(br 157
(k 9 16 0x1829f044663d9921801a0c244456550e43a4917310069917510c41e432b97c84298926e07438962b09924c5542581fa3e590445663062481c84035a9cc0e12015b32b2487554061099c44993f92c4d44a4110be4452c804016b4181e5acc8765900aa958aa29178e4c4073384c5615a0c05445c548e45c8611230240eb511a0e07da85662392c8bc5826671e8110acc8a526af01e7c7a493315406861ed48f8c8991c8a42a99ecc6b3dabede792159e8c8195558843291cd78f4c5060abb33a958d6263b0de0c640a88c02072b0998a989f17819ec6e420ac5e322339966218705c73b50881cc516a2de2aa1c12590a9ec560f9c249991dc5e3c55268190e2b359654ca20451c720774f1107ad4cc86022aaa50e4d1c9880256158054431158d62f33c38e48707aca98c8660b8aa4db5338bc723200e022117516f41)
(br 167
(k 9 20 0x49235989c35b09d9580f1b01a8cbcaa0881147249066452036c26f85228050e313a83603338066727f8c452460d8eaa10118aadac395517036d64547904221383667614712a77208d81f60933af8a4063a934061e5e076229956a38762e0b81cce5e29371904f330d9dd525e01107a7a3978ec4732005acaac710e3623fc5e5fd2b184eb562e508365e27119be079dd3e5e3b11cc8e22ccb63b411ae4c0e66208752f308c8ed0e15988d80eab24cf8ba282f1b8ca8cf214d2656130a83f9830af458666523e089e41109cc85c072695866045042623990b8186201c29d4133caad22416b531f47d993585c813ea54ce565989c261584dad0ea68a1f984670d121a1c6ccea6564d196f02fe519189ccf2230f83e1252f608c82de5c9dd2e491863421a3cbe663e07292bd2a57a048a29536483e82054eaee45062f6f5b302a17cb8a08d9576a038a429598d9057cc90090a3b1388249e7338554c4c5c6122804de215848a6f27d9f46139a843e5306a22a8247947fb0ca21b8bc062189c260314a980612550a6b3308ba88c8615364acc327503c4e62189d432aa094514c5994c5d4431556f06409610088a5e1480544776f834b)
(br 107
(k 8 18 0x3b111180e41991483b3130a581f8e9ac722ff8ec023201b2b191da9b0809c9632561347e8e4c46b18c28b80b9fc268a2942aa9082e071c862951087664189d49a33620b9481815295711c2e4b149b80ac6c468bc1088308b8d99c5557920ac7e323b108c54a8fcac72c331450c46e614b7b01d164112ce62e610081914908f5060422f62820605c46010195aac533f0c131c9109140626f65702e13c93751)
(k 9 17 0xca4d8217c68dd331d867660da0476270cad5ac075aa69829fc911118071f2496c038547c7f201c76c34a8f8b64f46a3cda9f2481cccc3710549e07271110c47398e6aa393313e678a408e4927e13442a7398f9251a268201b2a8a90c1ea9230253d1c060febfcc8778f5c2911b558e6642c93296aa07fd8ac215b38827e5799c53192f151c5267f154562f9518260c496195362a54ac03924cc26a332061c86b1b63a349f61599c266bc90fa5e359d464760bc6c6662610548664358ac647615cca0af841331584c3c5c1f03a1c03189b83c8cc6ce67d01b08ce3e1d8321f5f3dc38f21f0c80cc45688476a31f0ca1c735098aad99629913f28f13256154183c7c2258a6684cc58a647cfe1b2c9d8ea83198032b4181e0333971552a313a83c3d832487a3e2e325e10a961f730c81c240fccac47d3baad7c032b8621f5f1bd1849730b91fa6d58867730bd982e42761b984611b83aa3131f59f25e4b30a8dc01c55fcce33b50cc0ebe0319511540649078926fd0422a03748cc1b3ff87c5c418776c034283c13758f454cc922f854f662018847f8d0f84b982d8c5ccb22a0f0f63cf70e2481e7b2f43d08627b1e4aa0c4acaa773248fd55dc998f83eaa8acc4311f17472329)))))))

private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000001000000408004000010000000000000000000001, 0x154541100411d5049451004110000000000000000000) :=
(br 72
(k 9 19 0x7e1fd88fb5a2c55a3261348a48a016c4cc45388a53c6c009f44e6109c3af6050dc3e8e8ec5a830fdb8ccc9e6a3094d14a1428bfa0c82b78261629b8d266183fca109cc26d45319aa0fea3cda6507f80976a300514474f028fa27c9147ebe3c93c614507f9986b583213d6894b34c89453620e83abe0319c02033f00eb403b533550ac37832f895561485814875581c36019646ede2c4cc3ead250580f072ca1d14741c9bc36290a41f0e322e43e521b03652e2b32a6a89c3e22ddc0a1f1bc8a2f971148a83279008a5a4bc0291452360f0144fdb6f8be0fd9986e05588d46dac457085279058d81fb1383c361a5e0050a83fdbe2f270d3986d54f485195840742bc865851f0c60b131c84771a678476022387d4ab58e55a45072c88e6173b78ec612283a4558f08be9ece13e55a6163330d1c63b331bc1d1ac0464f23d854841c07109858cb20ccac0b650c83c8fed1cde630a028cc1a389a82c9c6c0d87ccc0532964de85790a41a4f228524537a9962ad2506e8c1917e5568567133d51)
(br 142
(k 9 19 0x9a3b0489a6b00824de3218a1412a2270e412048183d64bb34975c2971a60b31b6534d6b6004f69a852ea7859550fa0163708b263814d0ddacb940b8544cc97003e66d37a7d484e1935964e7094dedd4f139dd44630c8486c782d1ed0b666b1900d645563065463b0905b0a63511bc421a4942d5181c3f699094760c894761fb316651f72202018561d01824b30b2e1a47e85299e43a36050610779508ec0c8d8049d44272b01c7612e20faa2f6550ecaa6e0f0287213a89ac533bb18886d51088699c689b1d8b44d2a8253cc8e28b45fa459cdc247df4b8123b6184d62e08b6553c04e2628cf00c42efada19ad3ce302072b3140626a88acd64aaa9898240ca964d6271029a9713d185951a6874aa21193f18c7700d54d7664f92a272ef0a5d34390ff7db29951331850a158ffa453180d548551049488e610380bf4161fb4ba1808d6639840e916690c323a951b3ead27e0259a4d4b80b0cd2534f03c1d4a82b1cf327bd9ccc46c7c3e8a64e0f1b158348543824071f83ca6c71b1f3d)
(br 84
(k 9 17 0x33d1dac13110422fcd3982117e6a5c8773cf1524e4d16c9b322d16a4e6319c029a6595002393190989560e35a1c9a0755964651c872681c6b2d1ac19549861cc6438640e35969473d1c6d142eb4c5611399780ff0caa8337d1f8051d5a99c32338fc325e560caa9961c876319456850c849366351292ac0ab145a8618c4286b68ab1155662881fe55108150ca5c68b0d69e1683fe3b269c34603cf69a3b23ab8d6212cada28db4866c8b492a2d2901fe291080500888a4d322b55b7486342ad84c15032116b03fd1ccd00ff2f5b691b1485e6343864853c692543f00b44456dd2ae0a92a17c9451c12668bda43f168311b00ad888a429136526c2f90a800e7a4c775aa4d5eae8e224e149e8585e2121c727d9509cc4ab070cc10b5a78c805270b1aca60326876a74b9644232269ac2d6cc7438b221051680c29f9802864f21c86a403239ee2da40560f0988414122255872925)
(br 60
(k 9 21 0xdd317a6c16076f3e9952e077ce976f26bc81e6840e1ade453904c950300d2a0a15211bc070ebc934cac20923c0bcacaf97926a3c28ae2f0a8ec9706a28843d0be5520d228587d0d25271350a35a14090380cb80e725da5c2a8b0e3769702f9876de4e5d92e023f11485559504908fa6d80fcc4d934152e036f1368b2e96834530a4290d08c862808fc2c6645308b64e850271505ea2854734858d8a41a06c1a03850a90a6113856b4030ab4906ab2688a020980494ecaa09d2b5a0a0e4551f66deb21ac562514aa4bb27f52e8a391901a2936a2c8e694d8c994246b7d16a8ac236945569a0a66d560a44c29b351851145a1b034ae1603464c20c985144a0bf3271f50a092104e1791c4e16220d14acbd87a3310af2276b048393b1e984ad509ac9c4aa2129061fb4c932e20124a0f3c8682d3317c724a070243b3333c0889c55c04270e84ea1108a544124d0a495f4b30f40d00938ccb925511bcaa376b5363)
(k 9 17 0x268df6b3e955765373138c426b7d08022918e98272144edef336bb86fa15a89f35521361d0a7a8de8487379c9524e9e322382f13a39cc9ab61350a86d2f64c914c62713232272fd81cb680e871d191d9a4bc0dc0af227548c816451ba145ef6d60ecd2f6121a42acd2a313681212d1acc6e630ec0fdab0c48a0ca98944c5542b5bd9723d8de3a691d8693684064c66f3cd68de62669d868250a7203573e6df275106c161482c37423913974284e6de0b2290eed3b949951cd227334e61fc83f42543a86d9135dd1cd2b6179442f28a39a4355d644d358244e0aad5dac13b5821dad46bed60e7a38a4caa9048c9b63feb545fd0da8412b93786201039724e0cc1c125c93e78a51d443909f2436b54f8b603cf144a426a38a46729a18580615954a2269547a97f556a39e8e0c544a49b056f0ce390482d1c5215b78720901255997)))))

private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000001000000408004000000400000000000000000001, 0x154540100011d5049451014111100000000000000000) :=
(br 152
(k 8 16 0x279640977438068304817740286e2f3791c1fd04bb919d40513c242f43a8db819439181c1fa22731f45d8884d91a58fcfae27f39a882211a45c4fe0b1a13646ee0148d64110e8144ac600806054888a89c25b658a14391d79a85b549445214b54b64622e94f0bd52fe1a0440a5206f6532936f9a2710442732d90441a6a0b7443c20c053f6b1131422c7028a4743cca8b58e161b06cd50d3e3c910288f1b02a785b4f08ba5c5720e0228e52e5231f)
(br 112
(k 9 20 0x2f56876c607398092f2abd9c212a79dd76a259b702d62d98d9941fa13e9617ab81d0cba4fe81fbaab900e5765418a26f31a1c09594337f9bebb288ca5311c5e090ad96653c5503ab8696a57318fa10b286424215a8e20d23ad7a4098741af21080e7d1325328fe07eadc790da301cda09309f41bd2ae3d9cc06b50e71e0799bb05fa1cf6436ae05150958d447d0698c4fe964c250994340742fa906753dbea8861513183fe44379ed7626c1cb2a263792a80e37258c82425aa80c0793e476fa4a038dd96ce34478aaee8605024b28504b8aab15881128692a7d430528c2a7e134b618134b04c75e4b10f10ab8934390e871e1571103662f04a0c2f651961c11d06967d430a9b6346c20c6c029b84ff41b7a18322a6d4b214245b814da9e5707c386526c8e86ee5703f56417fc434700a866d0a9ba58192b0f31e154d8dd2dbd0b1a002d0a1cdf1e861b4b0a337c79ec06866d02995440501a1c6e13489b436b21a222b80cc9b718a1b573fc696e07e86f54dfa1f95412475084b43a186f49180d6cdb8ca251dab9c48714cba9eb50481416a78141fe590141fa1cac0b6e59d913cae0903fcb20537fa18e64715433b205150e68e150129e51cad0c26ab0183c2a59d9032a3b08240ff2ca19bfc0b7225965ba87018b2ab0289628e540a319b3761d0c541a462cb94056c805b73115911f)
(k 8 16 0x23407b2c6b26158f036632b9663c0e09a881b03a599d2aca1ad191e0701cda02030ca018f132509e011ac79389e70995061b1ac7bb89e0958c96862a93c593da1f846ff03f5762c8fe05ef6d0d91aa56c455e2795c1e0501454555998d36cd0bd0e9b0b46aaa8e5bb7c47ad0aa6232a58fd5ce2350373eb53b87f732099384a65168087e2d21caa3f5721c0a5527d7836b527cc9c4438641a8e730162559ab835656c068242c4ab7df0e60d5b35438f10e3f01a6c264392c5a32259d98c012745005272d8bfd2a49988590e4384d6c94546ff0826214f4889cae0944eae6ff09ee445588866a057107111f)))

private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000001000000408004000100000000000000000000001, 0x154540100011d5049451014511100000000000000000) :=
(br 176
(k 8 12 0x3b8075d8487a1903978f28e70826b42f288a2b2094a59722e1086ee4e342db2d257606c6f311cd3845539ead9191c23a9c8a3b3d29330ea0febca440e147268c3b049063aa9a886d29212524ccc852d8ec6231a14960bc03831bc9d394906418dc0fda70dd4eb71e1dd4c87aa46ae1686a3d5d876211ec9c696c511e918142a2886fd039a83128919e8ad375b6583d2ba4e34ec338bfeb7361888fe66f46926a63c9c0512522276aba4bc6d24a6c6d48924e13681492b26244816b23b924640b0a27016da491c9a91805988de3c92231386d52214711)
(br 152
(k 9 15 0x2787c6e1d9681f4227cd85a360184a0f16ba807330fa1c745d150a39b308dcca316d230506a1541a387c332321d945f0287c9215211e649291dabd4e153552249538ec336d230f98a8808a39f59a1483c68029dca44402461f0c51692a8c44ea920fb2c5b948eabc178e1ec76dab71b414b688adc8c3ecb24872490998c350f924030e07254f0903fe11045ddba491a86b62790090135248468c0910854a311309e714011aa982fb3888fd8601f265129d57c9362098752b8a9e254ab8158b642a0a0b40aafb14f1366311c081c221f27bb99b590ea94ab342fb5abc52765384a3c210183c8e1b84a486b3dd4e5823149d414052f84dac122d88cd647018a52574df37cc41c630783124d0e18b1ca91a34142307cc5449202936070fa88cebe356b333d)
(br 112
(k 9 16 0x561d578d0ed423e1b80d8c4747b34ccf608aac1607dd4061e0f92dee4a09455421906634da3a0f88d4b0f9d88a3ba102c924a0f8caa84b42a1d74761747b1a1f1930847c926343f3601fe3e192c98959795a6d328ec568bfeea6523d092a04dd41fe63e8aeb476491f0dc766f2e924050d8d4864937a787a351750a0a2d9755a8555330f8c8ba3b2a9d47518db42251d680f08bd92e14351f2b4761f1f5ecca792b15af6390faaca8f218c3eb50a1fa19b0c68a13518cc875f0334e228888a5b08bdc7814d15d58c111c8c87d540156444be4509fa451f2495989183a1283246aa210b4360f1b84a190d8cc54b16282ab105ab8e9784b2f2a8634d979547c3200cbc86560c2297ab49625cd8358d0f88c572487c467a76228923b1f1143e2f1d9892d062589f2424a0852c3e0e9b4ce7d1b8ec873110e7d051c80c372a460392d189b4788c3e96ca0f83f1a1187e149b0719090ed22150553faa6527c0331ab924f42b8b4335a7907044ae131e92c424a82696311085476f20753fe1a8f4ae213b0840e249893e57ad79a300a221d89826f24a518bd0eca0ed5d761fc8ca1fc8ec6ff49a181c6a668e04c92a7ad0742b0e63048f81fd384c926d4b04c92370b426491b8bedbc751d4ce470f99b18ae0fb1927cc4718d0e3924ca8482ca1caf6e911ed184cc6158f92409b7906c649a7310ca35953b2351)
(k 8 16 0x215dc68956285a35c1e19f118ea21518d5dc3689c12461f0da27239b36466a21bc6e46470f862476d83016da424a8c4756d038961f0384b2ab821471acde168fcd63d223286551ad3d8c66a189d50a35236d4f0355135cf85a33874ea956d4f490ea65258250ae7230f8ad1aaee3404c69440fd6faed1c420e08e5504d6cf9dd250c4f4689e3599a4892d9488384e191f2bae8674a8dc192c8deb4191c988623b1a86239e1478f0dc8a03fab24298e355dab2205e3ff258f64b228148c0fd6d0ed23155dc0a358f43ef214af5218cc47c1aaa45e0e4c50a769555078aa2298cde9e356b495b))))

private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000001000000408004000000000000000000000000001, 0x154540100011d5049451114511100000000000000000) :=
(br 84
(br 152
(k 8 17 0x5b5c8960109174f61971ca67635964c42f3e8094914ddc0a9629ba89205478761c9fa137450e6a21c96ca4d3f4505e9a651da1462091943b0e0781564423200c747a0fe1d724b8429691308fa478ec3864bc149205f0a614b1845a87028f41dcbc7924c4fa121f51c6e650ca7d11870d54e098f4fa875f0f5420a491d476e7239ba582203591e4cab33e89242a11f40a3d1ce3c92627e1e50d8544a44b1f897770627e7b1e4925c2f26ef9649232178c4428e361452cd6613182f953a8363d3a8bf7e144d6f9644d358d8a4ec179d414924203d1eb94d134bc8716815ac4263363a8e67b3174884953a85e4d83fcf659310bc856c02a9e6572331107)
(br 142
(k 8 16 0xaa42974a66b10c082cd904955724916c0f143b82d345612956bf1c650ac0212491d9d4cb24c89c2934acf96895432a982392ab0d2b8a25522495b499f84e1740fd17d896631356d0b1e86498fd24b53c49174b64198d34b2119245f686990aa622b304494b83f6bc7f3e1d49a97194230323dca1bb9986cd1b0d3e7e248f60921413be8613eedcb5c44324866e19f0eb677227488f24d13b8838cd9b18c9b594380c25d6dc9ea445f0f44a19051dc0c02a596476870859b43ae414067a465649014327b438ea3b0e98d0e6e0355014564b2aa1c05018c51e5a1223d0e3d332488e873080cb4471ea1d22310ac6239a10521ce621cf46659248dc06461580d94fd44a4870249ab70fe63d9a611b)
(br 147
(k 7 12 0x6b5b8076c6e17a6c0219438a8328fd0d344310ad526092ec386ff4795c9c3f5a8390e650482f872a4d64e13d6b0e862a25c3fb2b8bec1f3d1c6519ba21b8999542b2428c8cac215494ca2b308fc13198729)
(br 157
(k 8 14 0x4b5d188ac9a359340ef63b05492032686609a495c2d629f55286074721c5a030980a333bc7abd22079927e82a574798eee91038c55b9656c0e0a6710c0e7382194aeb9176bd1e7c1333c6724a382a8f03a7c9266b21f414531309e4e87676b00c0e42320754e18a84420a188ec1207faace4115389a58428162866c71301426726759014fa3725884e6322f944120f056130504846a221118729)
(k 9 20 0x3fb0fe45432264262bab0fe414c0663332e8650e2a19a49341997fc024e14c0ac54a8cc62b592c56955b1599038b6570d657335493c9cba19268844f01492664d09266a94995c9c0f9e0b686afe104c0a02999022f1592d2ab6931503cc81d249895e358853cae4e4399c26ca1383864e101405332da4c540f33928e11d32076501d4e5b4783fa15333a89a993b10e4d5b2399413560ae8f06265a8a22098fa9b03fe2dd10a79e33134b0153b9b248993f0197acd64850c8965e33610dc22a8c57ac2117e4bb2a7d0213321cd98859f99ed09367d0aacc0fe9f5d62591d36852eca8962f3e98918ba2eb6c629742b2610bdbe164bd362d15108c8290a67c80c3451d2c1513019187e21559f4169f80e14be0c16e3f430a90253b1332482f1dba9146264a056a0ff24d18640edd48a2a4296aa0445f393e99827c78f4ae8e2f3f248765d3704266261b8844ff5082855c785444561311c14b3188ac26925a3e9e54221044ecbfe174f23b2f17fc92031b802ba918c4cafa198dcea3b130bc6f4217b2c2b32c29e66d642ea590acaa16151025978dca20a6701a14767a0bf2b273428c87a075f46e0333a14762d43a332848089d88c92aa3eadc5e1305b5a66370506ed921b34767a1204d9246111dac819a18f4464903a1305ad4ba128584f2c60acc46e0295cb655308aa84158f174a2b12d95484ca49014fa3e85e120985492055a9888d182f0524944567a2143d310a9987a1e82d192a2557cac26496512532427e114bc492b014266255198729)))))
(k 6 12 0x1766a570645e36adc6a1230d9c6862191563d1a51490ae9f04f932aba664c6a6621d44cb6e5506d97cb8c8052f2b995840f73d12f24304dd232a31a1b8ac1e7109ef21951495d))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000001000000408004000000000000000000000000001, 0x100540100011d5048000000010000000000000000000) :=
(br 108
(br 170
closed0_0
(br 168
closed0_1
(br 154
(k 9 19 0x2e17fc3fb0199d927d1ba28c14c932033117088c2e60181422d23da2d8a6ede1b9f49417129be946f589f532a11288a6f8741058360284d8a29b14dcc509999582e0508813168b8467411631c75c0e0882cdcc4117d0c5326708a74e212abd3a7113a56b07c0a8b2e85d0fa09ed166bd71cc82209cd141042376e6de20845740fa09ecd7ae018440a4b322ad2c0640c367f91b989741319df505a407814c5160282d56059589804fb4a9a0060fb49bb53c0141f64e076b618052700e2e1139b59373c4f00a2d270384dac130c915ce643685cd73a0b38d2806b1058144a1f40b662141b5836054e9066d25d2a6b48004a6f605a910d281fe82a741082b58dc5f5dfc415293a27250834a9d0d8050ede23c2a1b9d20d0a05a52083a03014561dc91ac065a3792c6e871683100fb89928c82af51882a0283018dc5a0189815145c3784c6cce2d19d322d032f8115ca79fc14823f9bc4d3e84c64424125691c2ef7f08f031120b48584e734189d259bd0a4d313394c44534157511067106461051169096ba8b009ff5c36eb864d25d410442c05a3c6ed34a12728c22a1b2f8193fa7829bc713f8829d0113c149d0b0d9b80ff57802e22f9bf)
(br 102
(k 9 21 0x24646204c7ff7b078274e1e8187f22c45fe603cd1f458621f308055c0780c5ff1a804c41c60d7834b647668b605658db642621cc4d67af107f217d8ff6669f0389d4f409540a07010c40a470080a079f07ebc66f134f186fb31aa6c6e5d13af6d607711700c375380fcc2e693cd3a8534de736178b89ab30b9b8249b3eb4eb51c4703f42fb0bb2c86ba049acde668ff2375d9ea3717f8c4bc4f909f9029a4bcde371702ff4707fd42f5a3b1b6cd189bcda9b010b814d63f1ad4f4d8447348569d2a84c2f84dc68ea7548141f62351a5526d079bd346cb3268337180416c46a0f81064d21704c1e6535c985d0936d30faecda0f05bdf2f1540a6bb3470352a1f178022f6d3484908aa2b134cc37c8dc2e6b61254760910808422608ebb9d2e9b4312f0495954614d3581453132d0026106c0824d4131bec2ff0b89ab626e28c495ed043883a04ce15a660110a64e23e3103bb8af58c2acc623a42884190683d9c632a4292d4e5d1886b172edc9d8d67107eaf023d9c4c2196769006012cd1cd61ad1ce3023e5983ea2ecc4656e221679d03c02212e9664d0e2016171d49759d040789a6b950ea764c133d2185d294a1736a9cd20dd1636019559c030b0486e211884647a533032216705d3ce80e235b01c168dc06ce4e9ac6f034a690ac5dc4234581a0b0281d1647a5577f)
(br 100
closed0_2
(br 96
(k 9 20 0x6ce380c57318aae412043023d4183c221d0d02a1d21286cc4e0ebc5060d3104ea83ec01984221a172f032c27313e092ac50c2230d20abbc4fe11b8e183a17cb0407809cc2f977419bc36bcc8c2e1501eba171b909bc3724052086219208782d869dbac2a19c261b3b568ba941736a08652309610255a2b0a974c60317476310d824652c6531b2c2a1daa536074a854c41bad2ebc882de7303fd02904bb0269a8402b386c64de2e4e5a37c4e051712d060556d4c573b8233eca01854130799437275e1a01974e60e938ecd60d6fb126de217138442bd28090eabb6854baf100c2b964a82be27f17931942156a6cc46e2e8c856988bc440a01611acca153c8044ff8557446610d1fc5c1b854370a9ee793ad8ae16bb89c07ae86e122a8e868e62e1e426ae270b6ae271ff9ccf6bc11218044e17410b08731318dc355a6f01c6209319bd2c0e824143281a1c3c0bcc62cc65543af8b618c0e623a3b049b909cc1885864ba05954266f172719b521739a09284389c8c2e5d06ee64c0b78d2609274f9b4360aaf0dcf331989049b09204fdc4713d2ac2697405161e3ff135)
(br 80
(k 9 15 0x1bc811901c3d5e0380412e20fe87631062324b05f580148aec65745c850bece21c49b7665358841c08caa964daf038f82c3d0960326598dc7b721126dc424d41d80614ca0f8480bf4ae12da220666a59b7c2934671b9d974f512c9b56f39941fe6b09934703e09a7046da17109746b28c270a510ab0a213585cba9ff1d0c2022e898261e12006a4da1737fc9868bb5cc989e3519ddc12137116e96612380e3f098d421378ce9f0343711108a6f1a8f53c85fb16eb43715c91fa437039ed365d03c0a162581dd37225896de25db85db7368beebc07309bdc55c079c41c5d8ca680b4d6101da696e6d24d80ca62681b2a021bd3feb934934fc6f1bc855469238ec0d1ecb45fe0bf68a2d1bc8b267195015662b0981a5b62398f61a4ace0dc346a17f845d3210903239909444526178249a11c34baa2ae3d0b41)
(br 176
(k 9 19 0x4e6d14407a9d5e0c8c0f09807abc1b9b48052736855061cc024a03a05068a9f03c468f09868ff5de2e139b42282c264e70998b9e87309c78af06b37484f9f724a8628510a78626d2fd9dc0b184630a4b232383b814bc1ef62105e6b8531b086403168952c1283cc3067b4d692a59a0bc76623723239ac0c6066b11868369b05988afb0eb088b481d5c5704a7b7a9ad5c550649aee22d223730086fb3056550290605776f014e65506908bec4558894910b02aaa050151cbf752085699b1b8c40a460c8c4d3671e12842f616ac44a0bed6b2708fb69043b60151400a3f40a320c928a86212f6856ee4b7b18c360b338a13e84cac5e1bed0f27170260561846df0c45d14051b858aa0eb382a26708592939ead80d8b4549c0885c6c061320cde6286c22c3532d00f91b338de0f22cf90647b7abe49062988406836fb16971)
(br 88
closed0_3
closed0_4)))))))))
(br 106
(br 170
closed0_5
(br 100
closed0_6
(br 96
closed0_7
closed0_8)))
(br 170
(br 166
(k 9 20 0x34c785b323ec888e4cb61998c150324c46022040e5d2b5ecc83e335d8669f12329ac075d1accab6221a2040e6f128b41a560f0ac056a0042c3eb502c10c9dd86a640e2cdba324d03472992322f943f22222787a150781e0472039cc244d3c9cc7a171f858223f133a0784a0f158e45e4f33008de0b3993d22375268a17126434f69398fce902b53b8229bc64c64dbb0369e44374ca1a9e4519c791e0b488f8880f47134aff1dd1c03775269f1e22289cd22bd0a8b8ba3dc3c161d2f8fd1d223f12820b8d6bd5b49a740f804251ffaec9117cf44ad454318e4de3a97a98fc9615a709f7ad55d9b4022bdd42a2b0e916150384818e50ab081c2e96f94da17038540c47c895a611519c822158900879466316d4ecb0087d7405adb2c0e422e84af8683f0082b010e81926be1a877e0a91a829d08203110a8680d128ea1afc412aafc7e151300c5aab025031d431e919129909d192c8bd4cfa071d1281a8305ea63a2a649f7047b94cfa2f110a96c884640c89f4479043491530ca8a0e22319d40f5606825aa3d4b5aaf89b0a8555b3d97c473a090698d12411f3042a2e01cf83f7e274831e912fc1c453c2f1283403179e4bd1d12954647a03b2859481ae521847414483d7b3a0f9822241cc6392f03f4460e57a82890fd856861a0f841bd0f15ce99adc28c661fb41b50262dab00cbebd0b8e8122f19839483eb52196a1e03bfd7)
(br 152
closed0_9
(br 112
closed0_10
(br 88
closed0_11
closed0_12))))
(br 168
closed0_13
(br 166
(br 96
closed0_14
(br 102
(k 9 19 0x5580e8a260e9f82c059cbd4c20f5f0ca126b1fab84d450d68c2f1881c16bdcbd2a3e83d1b4c3c0f025a26528f8d5d1c6c2f1c9ac12bd0e4260fa91e87f33122f8725ebd034bd0f1a81e3a951cc482b2f2a9347b53de8d9987221078565526aa4c6d50415412422d1a82f0f3d824692d8941068f9d21efa55217af4cc7d698da0c5812bd02472755e8191a5d166418d2e83af5ec4620884610bec8ff2b5d86125ac8856e5e2bad43e122347026c11f80cad56488ac868119af82b1361a242cf4a4530983c2f0388c1fb0fb2c35cab70411f0fdadd12362086c0e52082333681dec6dc455258acca23af4a6d45c748de61695e8328e8205c12392095d12e2da1de3682208cda8b52183504431ac492823d99ad7a0bf47d0415a0a1ad4cc019a5dca40ff7834667a02426ae027a47db51991c3f605612b50d85cb403b1718b9d)
(br 72
(k 9 19 0x8c2b079f7240f35588c68b13c1cb418f245427d858962b1be471c52de32f45a6965c48c60713f8c6a18c1cb2851543117c298cb5ec004641cc62a5e98c3c0f0190a3b0ed2af631aec26bed61789e1d1f01804a13c83ebe038f510010707f098c5473bd89410a26309f6368e105640e1fb08563473fd8449ee5db8ea155d82d2297d969e635d82abb3183fdac1888454ea5e13db4bb524a89e82319881b4f5d9d80e4165a6c362aa2020c615cb039753c7c00b691868409de644a7d45a786c453e8fc16098016109c48de1a8b1f8a8367d05aac25112361305855153cb4195f6b2bc7a0d82dad320586c5fa079167d07d8e2331b03ebc169e5e03a040d07ed04e212aac6a9922c998f058d53cb41cf86241a8b1536d16133e86a0b44a7af86a1d0cd3c2d20a66d41689035117c7a0997e4c2a279cd6a81314545a5f9955224361f0591ce86a4509854de7344835ca0163544ac8d834410a9a41c7c1b0e8ac6f0ac3c15613ab99125b1e9042a3f3b22324ad7a6f058178a17432410d9f462a22601cac5a839043e91551f46226bd2d01d0a03998560bcf0e71e82065cb9576b517a554d8bcb561190f77a9b3b1b1516a626121485030aa350413d04b42a3e0abacbb6e10a0caa329053c1d1c6f81d6b9e6318c969d1eaac5107335f29)
closed0_15)))
(br 102
(br 154
(k 9 17 0x18a1d422e3e86cdcba20895a429094328276650039d172844090a8eb504212ea2cb2321a482199da9550833a290df64b189749422a0d19942419b08dd0e074588531d6864ad3d85c0eb6a955117d299091f05a6f22a0a64fe9a07c5cd2d66980676373d9a433018064b3a07897369486cec6e7b2b08275159b8922b03153ea7d7b531b44bd0a081e6169d6882295bbd8526d2131061159946d045c961da2dea4b24aa47ef4175582eaa00ba6ab5b0b2b682930bde8333fa0c020b22cf6172495d98674300925ac218cd047d8b249eef6749b4a56a9c761dde8ca2e07d760b4949aa35fdb2a69c045721a98022b4e87c4222d3a024d3295a614e95ad9b8aa010b8842e898042fd09fe4c21e2c8842e0a18402b66e622197c6b4e8094c079341cc4923093402568ed2e173137a5bf)
(br 100
closed0_16
closed0_17))
(br 96
(br 152
closed0_18
(br 92
closed0_19
(br 154
(k 8 13 0x27e4151b9941e8a6f0544ac1078dc326f1cf264b050368aca9e458b6821b30cca2eb8855277f09fa612a8c872162a1e42c7f150f24dc673994541e05515c4f2be569042d90494646b20815bcad0c9e42c531586594dc9f613cff9225218f2221510c26be5517c1e46ec8791283dfc5ccd398b47d2c19078320f0286c5cca2b414f25f39a88367656104c20a0a85d7c0e373129)
closed0_20)))
(br 86
closed0_21
(br 80
closed0_22
(br 100
(br 152
(k 9 17 0x1f50a391f14874163d06c3a2a428197fa31993c3c6dbd4768a184a63e4b7d0586cb4198edf46203370462093ded46911b5592461058350e3f81679771e8c8a84523a147c454384c64d20a65a321f0581cfa62be0d81c07771e82d647a8ec0408b6868c9670586cbc0da04ce008a8b844a17305da416b22396dd63b14602320b1f376b184762381c921697cfa6613078f8833586c7cc275078c9bc2352e023f41119bc3f450fc7a167d7b01fd911d9ca71218ec43031f0443e460382ca3558f88deda5342322886d201ac864018fc7c46f66a5082271199485c02491ccface7a8b4d201089f425490b8f85a830f47d4626418649a3d098580981fe8a2946b98da1a0082c262e411e4268725928a83629408941664a7aac991993c1c6d0f85c0c1103a2e368721c8c5422c687c1a693685d042503ec7a4f137b01d2e19919ccd21223d71398daac3a03058d40b0986d3c5c0bae4627a410f4821703038faf8248543a2ea6730bce70641b9ce6293b1becc3e0f8ecfa0d350645e3b1845c3e826ea210506351b8fe00c8d19d88a0b4d0461f3389b0c1a4d3d0723e4b098041a5904d44945db9d2e5125c69241fd0d8db2f1f118822307af65185131909)
(br 142
(k 8 16 0x6716324b0301cdc01628a57c1faf8dc7c12c0c4a33810320625290396825011f858525f01f66f10cb4fe0f8ba2c0cfa463e8665916404ea4b08266a9218f818521f20864115900c3e5907f9baa8e60468432013a8841c12908b4321610aa47c2d19822334cbb866fa3ba2d074c7d02cfc0d2ac1c047f00e33427d03034fa0a422fe33072d01701198340e77a35ce231f161fa8505ec01d1ea60d29009048b115f0dee60d5683e2e0d85cec438b22cfa826ea2018fe3065d3266221eca26924889cc1c311b0dc1e310d8ec690d8fdec2d9cd2e491d998888c7c3f846547f2086cb47e169a2a87c7d51954441ec3022ab8e1852ca21fc0c9a1f148c968041c80c64e60128d483d8f8351c3625d771a86074115406c33d09)
closed0_23))
(br 88
(br 138
(k 9 20 0x22b526544c61f9546ab50ba5c12721a81fe6b0bba47c1169a5d6a5aa65442e3b6105da6630ed4435115a9384a2fd839890db8d3c3f355a9992a6f139449a0647fb74aa4b68b2ea786ad4392aa54558731a98361f389583229069c512333f08fd4f4c8a445aa4ba9e1a639de244f25311648a4f0e434528917151ee9a15298e42609158343c652aa1c2a9f8ac790ba843427269cc1e392f191ac0701d4c525e269543a7e199c4ac7c6b34cc43e5304b181c89d968b470b854250b46a29a7897042a661a229bc9a5e07704fc1f2689cee712b51370ce0731ad5342f0f9642456007336f3086a241226ac98d440c130c47eb11299a240d0f98f0c4bc489c1a174fd81af72984c3c2049d42630b83c421a3c8d8c643834124f9890a21a1b449f9b87e296e87c897113a641b44824df1440b798c4d89033d)
(br 152
(k 9 20 0x6637308147cb21ed52220530868870c8f845f431999e46e590283fe62130197b1e45c1cc2871230eb22a1bd0a4286b0cf2639b2c89b0737989f416604360f90454c2ac3879505cc6590ba473308868c4fa7648952227306108aa644047e7d71278ee329f53d223ed2278ca390ac68796b1f43b36005ac056110b48f914371941e39598c914e62e0b82e4a1f43c322f844947c3f30966d234cd8f232450ab5c3813e5ce7317468e465bc349e414d60e83c0a02b48bc2819a445fabb0506619845223a2fd5dc28ec2a3b854663d02b7ac9780a730781e0302822ba3e7b162161b5909b1ae9964330202b39ecf2168d9f8320ff73e86b378c8ba0b4d8f988639985b9773774889741a441602379b8be345417ddd2271012790aa3388ca852eb7c060bf5643222791e60cfc3d8d55f6fad23ccb20986e0f9b348f8f32ccb9a445918d18dbc040f81ff42fa313b4d064ca4d27fc723bbc8f4850298c851e6ec2666971d09a0233005790999dd8de4d971537c3c9acdf1eb90bf8ab101a5c753c2c94d1cdaee42936215f00c74d4211c87b8f109372e9ff5c9362d150511014de391c466037914c623f26d7c0601cfc632e3a1bcc6e22a2e0c534b2851350a171480de43a3e0e59ac61f1027d17a29bd34ec4d8bd9a1b50ae53dc270a441b1a0b53d22056c8f81bd96a9c42e02d2a21dfcc51319ad3c4233455bd964722117ea5c1a59a8fb914bb8c6817ec8a5c831745fe954ba78f8083e850681a870f80d0af6592f0852e1f018bdf407be9cc260d3d09)
closed0_24))
(br 68
(k 9 19 0x80c4218a1ebc17b2a84b34d0b05f62119388073117814024e798850a17f77c32030c43c252ca142700824b25098859c47700a2935ec8c6909caeb54f804ee12a7fb2013bb045f21189c0218a0ddd6a27cfb486963ad1dcae6613cae5111e48ce162d9b0047e0b19c6762a3168c8bec310cc5700a4e653321e0a7c43d94508a152726cd82a5d2cbac124d108c8464d09c0cc9fac12b9380fd8726a28a62d1902c324d9b17de7865250c934b97095c0fea69198c052b93b4d7a389e490080e278057764349027b12a1c6f5e16c89c50db24624c04e24e04d29a54fc028646d9771662d07c29245d87175344e073307e391981c5f67700c862690d3db277af47350c64d3582a468a2703f65702c8a2a15d3e4f0b22bd8171e22014568500be63da41cb28ae22e08cc69e9f3b89c668e3341d8e7593f6276387f2cda9351b23c0a2370ba42d4a9628111b28144ff10939b47913814236c8260c46939b484138f9b4a2caae2b9980292995a431058231965378849ddca13d89fe0f90ab50cba01b634398994029dd8da4bc4e43866434280fb6f1939ce7694dac9180197aa554d692b6589242acb08c1f91b2cd632632716cd28d47b2c228f6055b2324b2c9ea4690c84329a0c391955204ac0a4614d06211397aa5248f6b016693a918e4d445fc7391c6a4e6d0651ac791c9cdbc6cd0ecda124cc9f2428e147930bc0ff4993bfab72c5c27cab49224c8a491a93aec466d4faf0d)
(br 72
(k 9 19 0x12e99151aa251ecd112cd072152e2a0a6054528a598c8c4e357112ecd5b330b28a270ecdc8e9201f21d4a80f90ea549c051c8742797261386ebc02c0abc36ca002262b029764c63098e5b492369741c940082c28ddbb8a82ada0e49d241c95456352d36502009a227838a0acea5a13854db8b97261384e92138a9b6bf8c4c88db596b70fabe249f4c9763f56e5a24634a85d17da38ee02da0ad1d321b11e4781d78b53cd9449aa48ba2ea38399813fd069b1d8a8d4420f0293b34da11db5d20589e6a49038842b0f0a86abb0a8872c9e4dfc34990ee6fcab52c9759aca1ccc3707a481912a5a14541fd328d43974645a8caaadecc3a854850aad0c978e55c88efe56bcc3a672ee915a4b13fc64f36a238142a423aa16dcb75d08495441ca42d98ab4876391cd51221fad9a5b8f248962a239382c638f9146d630424e369f0146637054667ead23c6a158780a0fcb2b47ee133937f07eafcb17c1e0503ebccc2b121a0297c2a4b0620a87016546e750ebb69b153f0142a3a9ba14bb5a521a82d1216d0aad0c97815975b9d6ccb3036b94b190a93e4a79512915233df2ea7c3e1a0e7a17a1c795b96c3242b3114fa7503fd675a0a89215310960707a282c6b5a1991e490a98856632ad6948f89dcc0d4fcf60f02b895218c96054571150573e0511855ca4f8c51e870380a151d9953e3623c942a050da7db82541956eca2796fb982b02bfbbc361b59a9e0e13c1e3ed4711f2969)
(br 82
closed0_25
(br 92
closed0_26
closed0_27)))))))))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, true), (172, false), (76, false), (160, false), (148, false), (162, false), (158, false), (156, true)]) closed0 rfl rfl hr hb ?_
  intro q hm
  rcases List.mem_append.mp hm with h | h
  · exact h0 q h
  · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2.result
