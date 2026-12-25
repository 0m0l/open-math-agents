import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2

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
def choices : Nat := 0xedebe7e3dcbab4adaaa69e99948f8a8886848281807f7e7c7b7a787674726f6e6c666261524a48453b37270b0907060503010008ece5dfddd3150de9e8e1e6c10cd1ea131f190fded9cb110402dbc9da211dcd17e423d7d52f0eace21bd2260ae0cf16641a122d1c332b961e14d0b7288e3125c5ccc3bdbb39322918d83d3510d4d6c72ac4cabf2024b5af5822412cc6c8bc714e91a5ce463fc2b156b9698cc0434cb8a25f9fbea04430503ca94b9c5eb3b63a382ea8349a9b3655858dabae8740b2479d5d4d655451b098975c93777590a3736763a74283536ba1a45a59493e57898b926879707d4f955b6d606a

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


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000001000010040008004040000000000000000000000001, 0x40000000055d5548010000000000000000000000000) :=
(br 160
(k 7 13 0x4c88c4fdb8552ed21d1ec2ab60dcab320327b58292e152d84eca3507fc1e033f0333227da5cd69f8309c3a0e9a664155b1651ed611878afcf208c5063593decdc932080615535394f2eca26156268934a8c1ff0dd7aec2a4f21)
(k 9 22 0x230d83fc8a371508cb6151ba1e945b11a5c1c070f0181a45446c5351eade1cbf4380c226e1198a1d0d46f0ed237324c8ae991506a15992ba9714060f092a503918f88e6f2202a9f1b1b87c0fd992382a23c52642b1388f162c6fa94379199459cc4f8b724463088c542def1ae4461a5c52380c940ff9a47a3d83f41527894a5290555c156bc501cb8048f83ff32c51b8d6b7155b054561e0a06f142b8ae43c5054380cac18c8a3e4107fc14430a83fe6b32054b6c20ff838b61e7e19d6e458598a7e56094ca11c90147f8b32da2671486031b47c1ff0d894c469e280c1b152d98a1b0e8acc4460e70a43018a8ac470e384362a2b01878d324958c646a56d2118aa63903ca639029683e41d38161f393142a0aae22c821d32e2a1c2a9e09fa0ea2ddc7c9e1b031175e232490c0615091348f83fec2ab118142a0f5b070c65527d147c571b2783fe0141923ac9558a3e4f07fd950f4a3142a0f5fc58070b28b156c05aacc6b74a0b60b4a0293ce4068b05ab8b6038714f9e5bc1a44ae8b2961c2a8a6e29d844f89d14810db18f904270ea5c3e1b55294829e7587fc4f2a83fe876507d463d01f28175b18556e47b4c2a0c894c615d11fd922074392a8763832dd14826f32261585415870dc2a3d18887141e0a86a83158847f0e0881cb81e3d0143b76da62827ca4c7a1219359b899169ac4ef7795283d4e0a032b35f061a43ea7611e9541ff43137f))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000000010040008004040000000000000000000000001, 0x50000400055d5548010004100000000000000000000) :=
(br 160
(br 90
(k 7 13 0xb9228444a6f4f88f2287d2a8e9f12b98432dc8702311103a2c110784cdc5421888220f0cc64269109c436604534268a3e922483c26360653e15c54f086333b81f71205e296c1560b946e0b4d99)
(k 9 20 0x16ade0bfc05dbc36ae4b3a1bcee4a927f094b28b014423f1947e29c35b56807dad8515b5aa5cb24a4308f2e01f68e3f2511c54b2952fd8b83f149bc1422591d0307cae111548e9f11c7ca21b2727865611e9a5ac311b93c511893d2e8e2e358dc614a9ac6e0a0a8b93e440d87c4fe1b181c146a653f27c6a310892a074f478fe030ca7d123e438a056b43c6f0ba4c29c14d22a170787c6eae0f4742e930713c8e1f5b82b2e1851d7615588b82a57ec889e5b6ea44c40bdec182a470f82bde0742a53d98c6f6ac212791d8a7a23b45849432227086c9e0155c3fb2393f9c370daad1e5905493de09c8e4a914188c480e348610559d5d39223191c942502c1888ee09a6af1380b89476f56a8e190ae2a1d0387c6e160446c3e372786fab03c13901406110167c3301aa805568d6ac663606444663e017143332b38c233911cc7d3ca43f05781bda5c22369127e189e151f8b8de030798c91479ca0c7e3a22c543f8f2ce2bf8cb0c888111923a3c1c1923a780881c16e64f01a39fc5c1f69a011891b434f87e0530f14666929cee2b85cfcb96e6b1384f21adf04226280f94146603ecfc94628e87f69304f12e6a5c92b90fec543222758fc66029e89e1f0644a6e4f928e081f69a3b8fc161d0221d1f4326adcc806cb116066e1fcdcca0e8066e17184aaca160f8826e01b2e0cc80b990dc0e03a98865aa460d840bab0dc7e190dc56540d6c1e0febc4cd394d644a18864bff0dcd71e5907bfe280e1f229322a031ceab2bb4ad43a34ad4ae1dc501a644ffc14d13))
(br 156
(k 8 17 0x3717fc921666316bd825ce2ff8d87454051ac7e2d5737e526072b0dc5d3437088148b144bdcf45ab4540b038baab038de0cac17078dd163a9a1585db4ad43030925d1e50e2c1bab87c3a1e260ae17d608e18120b07f75a0b8ea68c20b0b4120a3f0bb682a3489cb31c89cd755538d84191425dc7c9e0a02af6b957fa0cdc4c6b3207e2a310cab8a4574c8a51e2fff19c615568a674054446e3fad23d2e19cf02a9a85350eddb6ce34329d8e3130aec860439f5f2e25da60f8f951dcd227591660c4c37078b55a3501847d83b84322d1b8073135bb6dc5)
(br 76
(k 9 20 0x15308b4d210c956a4e4f8a29fc3570049c98f0e7474c13081c5627c955c272b844591de34d3949a1fd86e6f45ab86e3a16128f33a27cbb687931904140a9e4820a362e85c7cfc1d55944821138c36ee5ca7d8ada33b943673209b52e01c75176a12a5ddcb53ba183e41c844b2cd1d3992e9f6eb35b44bdca7e4406d7473ae411b8e6224a4f8442eabc7411bd4b9284a68b917fc8236653f0dc4a054290d163041432517b0c9552686c443fb329395c2c9510d8ea1208122e8aa68fc94252b858123f17fd2eda2e060360f934b6b0c3e452783fb3513d941ff9be2775b99823fb4d046771586c2a0a33432e41d45da82c17fa7cdab5771de4a128aae49f4e10c9a0b5d55bc904408289a3e3f05b289a970c82c5d26a5c1625c9188881a48f7398cf57208af143945feab61185574e07417ae9a41718d816031046c9eaa01b149a3e0a1346b050c9942a06025dd826526b19be392698d3c4ae7a0c3e394511504dc371f88a271e9e46e650905412720d858b8622717412e3c9104ca920d8ba05b94f85db40b649a654348fec821f2780ce51b5107131341b9340d73bebf07d80e351561d051a8061308892110bbb83ad47c0304d160e253703f64907c2e6924a1b38090cc4a048c5d4d5b)
(br 104
(k 8 14 0x3e2d02c82e5a2f4c3a5645455a6f2ddc3a8b32d07153ccb0a98a399346c26a7c4f8a9e1f051664d5d34c2a9739059bab88b97079dd721dcd23bb9e985486b20e057055bc5ad48b7095c163e9acb04365c4b94141e8b774905d792093e2d6a05a8554229845fe3e45838b51b53ef6570e81d848a47372d6ac0c058383cb5629b8eb0a10b051b8bfc37ab031f14ee10507a485582c7c6e06c5250860e0f2d18a3e6280c166e0f575b)
(br 176
(k 8 18 0x31844b207ff0584864440e2891d65469a8b16d0c0f2191422ae46030508f75d34460e670295c8656022ae2b02a2b27eee80c0b02416049c9afdc6a6bf39664570814ac3c0fb4d00a56da044160715c29182a07d8ad0c6c019647a8b4f8b557436f1c28545b79dcac63230862ab50f8c7c26a0556c25c6a2a1f6f05d1ee98a8c43eb69a0311250440a0140a93f4159703ec4712de474d4f)
(br 96
(k 8 16 0xbd073989e6f1b95837bd17344540fb2ff86e0def45c2a2e4549f61b827643723caad842ca8bfe39470dc0a174580aaa2aae586392ff82e3f02a38a92a1351c2a6b0de573c26a38fcd706560dc544701c5c071bc88473c21831f98cb813b8d1d622ec905d3097fc528e6217fc55721e21f17475c83748828242e2ab63c8ae2b2bed1c0a6b5c82a8285d8407311597590841d42ad4de212546b649bd845a590b1f9589304adc9eb22ff8572e2eda1343e223f0dedb1bb142dfb90cbd4d590dee4556c8b29b2e0aad1503ec2c938c28e27ae9d2592893c143fc9b8ba531bab804b7ca8bfec503ec8226904ba22239b8220ff0ba22b3378de44bf617fda23f698bac7165b615a347045a61f91d171349e632b25)
(k 9 19 0x1d5e74c293c1b4943fb1709411038fc6c56b42cd6abda634dcc00a0717048d8a8dc3eb205c137e5ff4d4a9b43caf0881f68f05c3f1881d3b0ab5568aa7c09a3717af737914432788645a78b24635ee6138756a09cc20a0704424448288e2e9e08b5d361d5ab7a6827a366a043a03a3858aac8239bc561654970724de5348b1d118a575e7d3a5907ec8e5ff3242e0a4d42e1b1bd989caa0a85c59d1824a35985815a304b75349c150f9084173311113e3d13b84146e69088c1570887c84110a9a615dd03ed358c4fa84224d153986cb40acf85c0be79ac9c8227cdfac920857288a8723a22370ffa2e07da6809c9189ac0fb214f250568105cf85db7146d15bca168532eab8a88d966485c829e0a9cc278a9cd3416221fe40b08ab9b9292a344ac46398efbab4bfe0b82f96db8b1606e5ff458a9b4118424a2a0f6584a0ae0b2347d3374d08c0fc62af460945b1c1128c62ae59bd1505f2c12a2c559617faa83135864ae2ad337c518c0ec507851459d28b4d1707d78fad89d238b64fe2ab928089556e7425472ff8070bfe0a1737f28b6074701ccb3a4d5943)))))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000010000110040008004000000000000000000000000001, 0x40000000055d5548040000000000000000000000000) :=
(br 176
(k 8 18 0xf503ed869ad102e9a2f5352e27d12f1220d707d83cc402123f0ad8a6b1e1c914189de483174f2d10f6d2448f13a45346d5e9746d26c88620ff1f0bf22747a0d226d875901fe0fc0c0d08805341e15b1368c482439b572150da1245310223e052b0bb08c207fac8d72c8ba0c560d2f47e792c83ec2a01431b11e1705c1a511a822351901c6c8f1985c1f6de9a108dfa061982e58a4422de9f4d36b381b5aa68286d3ccb81f6b1014f00aa70a85cbf217972a74d27023a21163c140fb0ad88610b9e41e411378f45de5983a3)
(br 146
(k 8 16 0x9c724f1b82f759456c172fe5998fc0a02804940465cbc9e050fc64499c8c51e5f51062b7333387a68022533814370c44e39332a8143c078040c3ab7a68dd447b192315a62084223f310f018643f018944f01834c219973ba8c3817e44a62b74ba689a0f4b9ec32b70b0949a35135cc84b11385cfc4bb781c1e0a47a141e59231b062591b0c80ff30864aa5f9700207165744f055103b521c1a806e6fc07e4bc512dc389a362e2eadc451caa817e69d6346b71b0504a1be909edca23121389461b09d4c8a3116e47ed88c574138b9ec4a7266860c4d127ec951e592fa686f0d83c9751a30506c1e69db15c560f26b9c0d13914caa2190b0baef21865bd0e4f2121c0ded92b5cfc370d97c423f93c5)
(br 226
(k 9 16 0x11422a7f9894da176456212a45464209111b44ac20109e190389117e879796c4504a9c6f0c889dc0c0201dbc5e5b044c2030e044c207f81e28a6356883121610bd262281888940286be0e816a10ff444310cf0c3aae07fba208e18761c6523c9fb5b03ec3a22c2a180ff5cd353c1146e62398f78a0d8e309168c0c13c78bf2c70c44f46338ae51b1dcc0ff5a28a0ffa8ff30b397a680f0f8c5c65048f5111f2a89e111b02ee61b07d87e0b03c0e3aa2689948a12bba18110253e93072da6a1c454380c2c65108cc112281a1c6543d12f1723a4d0ca62932e412b207db9843931954413a20220845419056d0e061fe82ab081a18063dc5672b0132ea30a20a4f1e9080b4e555c85f093da0c645f0b8ae0257cc2666250824a331489081d20a6b14652f81a7a286125d1a7cb112de9640707c79c60f6d137149c8c4f16405c6910d)
(br 90
(k 8 17 0x6c03ec1e126ec507107e897c240458b9c961f538480c17b74882e660e17c24c73688505875447c6e1b030382867ea4d4e035d55007e43cf29f8321998846459158052e1eaf85c333292cae6218a0c970dd882e095dd38014d4b86d56dc056f8e4aeb70256eab4614ea1b12c8080c2e2849a4b09329880a915385edd44431352c1e0d83c0f37328190a28914d4f9b4c70bb085a84b3cb2020781d1954012c424a61974576bd17e714945e9b51e074e799354e10495e6a70b81c1e06724e3788a2701194014f80f3c1a66019345d00c027720a28ee4ea2018d8287a03ec360687214f)
(k 9 19 0x55219b53e775689a2f5343cbc610dc3e2f0245e9a1e24445445311412c222a4c450c0c1f818b102a8f44dfb53ae50c0bc50100fb4d3680453d9c0e0f0d4960fb4d2f02286c5078dc3625418ca0fb3683751a3c4445092e8111b896f5840fb211f81804138393c020780c028a5d33310cc0498e166e2703fb398756c9a3e1e410944d1107a881f0ff5350e363285fe1b439bc0fb084ba222681f6160f9281ece860246cca45288860f8ddf8123fd03ec2f84974fc4530ad43fd5c8296e112dca211452096a11090b01f6652e80612930ff4cc040101f60f9112603008026573310906543208dc36065350908020749a1c060f1848a1216145350e32824ba1e07b399979589153e78e41204a2812db80fb75388425a2bac28305fe332793b1cef2e9848a2ca3c824f465181eb221478c236129844ebbbd28d066507d8cfbd2dc0fb5ee1ba84e1383a0ca30c2224a9113a88a3611b0301c5d47a8c0c8a479b44a4f3d03ec51af5846c7fa174369a09c25a2931feb1cc3159440ceb6a63a3c2730d184e139784f46b228d846d0f8c5c588480c04c8a9c8212818820e31592a8c7a7164152c410b8d68c3d4f0d)))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000010000010440008004000000000000000000000000001, 0x40001400055d5548040000000000000000000000000) :=
(br 88
(k 7 12 0x15814461704906279f436825d1c98eb11c8b40a0d9345dfc34128f9f40905278256527824fef60b8ba39389fcb434090688eecc9048833f4a82472f60d191d01a02174c9a4428f94df41a804fb322b004a63a16048ec1a465b870c2a3268942e3a094fc068199132127f2b20c19310d21)
(br 100
(k 6 12 0xc790fe76e301964b4343fcd85a09008d958f2320bd16361971cc812cc834bc25e324476027f9d2fc763171)
(k 9 20 0x5e9e434228f032331f9885cfafeb912a7f278dcfa1a5fd1f466020fa4a9291062ab2d1782404fe560691839312c4241a068c4b4b21c832fec7a33bc8a7f2c4fe9e2c4245ac2a32c4feb22a71db60fca3c827292588625a2e80a5d2d4982474b1188cf1704975521a18872c7328694e657b2d49a8892b24a0ed364a7f48812453f8340d04a6c947266069fc22c90c9081c8b494fe1a0af2588e58e2a464120d7d2c5e20d0b8580d4163928090d050358e413884a0a42360603139bd4964a452a453f85c58d48ec0cbf868222e3607e037f248ec342e1c824d2fa95a32c4f232ac42262195cb083fd8a457752710741afab20482f33a0974cf3930c2fd05fa1d25806f441f781f907fbc85a01e310562b2921a184145c171125022179fc14fa5a02994229650838041088876a90700819587d6902d3ab4d4bf89493084162207198040c2f7199194b118888ec024ae48060119050a9c94760a061a5d925421dc3a291a181202562410d2c48a43460199212454887b410ee448a5a7fdf0ba06410ef01a4d88942522c9094622e8696c085a13ef451218924a061a248edece4779947292251cc3a073e86ae45c9285efa48c796ad83ea085cba4a1e45dfc2084a7fe10d8691432989fcad225a1caa42fc92a441706d88043700a44c91896c44ac034737a927917e48c261c413a9fc07114ba6520c396cac3a17152925b12cc9f87221589461f87e6a377f0d07efe391240c395b990927246b9194d)))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000010001010040008004000000000000000000000000001, 0x40001404055d5548040000000000000000000000000) :=
(br 182
(k 8 18 0x2684e7e1f89c12421c8fc6e5551cc862090cd543d1b8ec0b465d9bc0187c506e126d28c647fa1e8e522054f04f9559c40c6a438bc31599083d0916858423d711fe9ae058de8cd9df4d0d49b8a051f8d90e49268ec61a65bc14092a809461daae2805816a425223b1fea18684318a862245610c21227a30c4226e1892434049ea78b84e0905c3c273d1463b1f0ba650c275503f5d1998664672407934221702992176bbd9bec91146e3da321175660ec7fa0105c3ccf91ed193c6e0ff58a016b8c4114b678dd5a370e12599e20f1e8c68c9caa67a44a23d02f464e370d09c62090681e3fd2d2b0aad7488d4340f4349c9f227e44e0d33e68ca31e84e1ec51759)
(br 88
(k 8 16 0x58a8c5c6ff0c83227218d21fe90c7c0355007aa361a0ff4063b15968853ae1a64b20a0a6036ad184864844ea8cd3aa374c988f6f10124e5d0c8852b659d7568c72078bbe9321907456ba0d056175d06ea906048694363ae0d4c478d9824ac350286c34030789c765717a33f0c4ce0d86202070c52f54008da842b33a59f8b4139fa8c6413e4da3d23ef54323f0121702d4d182d0d92da59d2e1b760365c1e271aa6a072992da41b07a5c5c01078370e7e2183c5734a5c6c1497048dc9e422a90c4315486d2034b0097b6902614a615412f60a1d4143253271b7d151d4de73338ae6f0a916e6670e63b2733d18d8e41a8f5f403dda2c0a367e0f4d)
(br 100
(k 7 13 0x870664b27430186787218d9344325c092136c387ec07e53a863d0c86605392680e3880d0efa21269b4c4a3c99907a6d330db0e139b4764f0d1b1b40c5c07018788b2a9b4241e5681c968b0224b008481da50a8629cb2ed272ea4443092d2b)
(br 84
(k 9 17 0x18e4f139840d371a4760ffc2ae6aa0044e1a1542e09872b4c854f4592be58ed71d4760aaab5cb28fb4318f8613cd8bf23b0f02532a907b381e2702dda0489dda45490d46e11bb034ee3c0d50acc11068ab09154ca5dcea417e442551506b38f513879245f959a31546705987248e9a8440703090c25d590502afae95684e1e089566115279e8ec1643d2e2abb27e180f23f56e0e112786c745c933e87f6690e80e647681caa11090296942170881d2605c3c062caa8a8b447848ec5a83052b0d40a24818f4762480e6419ad0ddf0322728e66a51e2a54ef62a518c4922e4b91e4f0ca4aa434e407d49d4c2bb1242a9747832091eeb80f1d3d8064f46fa07865664780c5c0485cf542561a86842070b80c28a982cd4761c4903aed2621c54561e21a1c762b0109c2e09051b3f)
(k 9 18 0x2b4b1d0b87e2b0b87f21d178a91422856154b1d490849e0d0ccdc02111741a2d15ac23315550298bdf6140fd729b5243d2a19884921f41c7207d68fa17ea2d2c54211f8ec34640c844c52a0f1d82e15079252a0a834668c9e595103154090445c3c0618822ad3b0083c6c210d8cc7d0f019587b1387802a3033f0c4223506968d2308d2962d5082e66fa59975e2175082e66da069659232619a421310c8346c310b834f5243e8c95438cb9f4dc2e3d812279b3481fb5fa15f4530fec6aad0b04484d72986cad333f0f15870fc49258c8331b554a80154944230e491f805188a824a21906cff965c248d865f4549fb7d2a556d990340d0ff5c6c350682e0d778f0870fd1858bd3a8319c619990ed306078141a43814543a16ee0d61cea030168d3b32056b30bd1a74768a8acbc3c1681e1c76038d8d23f039c664d6b4b319c07860d8542c0a07b48765e023d83c5a150342a5bbd82a0713e48581e7b6499aa8b347938b403a3162a30919a0c4f948eba9d66a48f02496024ba2a2b18b5fb4311685c2aa70c8332e87834ea1a805870f3a5535c0dec554ea9e64d73fe566a7645680455320a89927059dd241e99cbcd216914030a1e360543cea2a42a18aac2a2f2b0f4c9d53f2960b81496548961d1587979991e173b7d431141a0155b52013eb880b01038d4a17d0620211d987bb)))))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000011000010040008004000000000000000000000000001, 0x40011404055d5548040000000000000000000000000) :=
(br 182
(k 7 12 0x273d8e5a200caa4e1a01ed2970125c0c0d552fc88462f0124e972297c0c8423178129f1ec12be970306f9030ff4598b7152fca59010e4aa0087fa1650c0c9c341409168641a5f18874ad0ff4160d873b004ca0f0720200b0b5c8a0f873f)
(k 9 21 0x1e03870695a0101a19e6014b80c6c034153d33e52b4697392ed49533e33c541a83649520e59a8c1ea74f938a34307944e40ad483cd1391b7b33c460d138f6270741a7e44678dc314515649540d9153e35156482a9f2a43f23a0e5465922ac4561c778c6a592079652a9f9d27e3c9cb37b2540600964cec5018a86848274eac97c04d187fa552cd4c19520f4183645f42787a0daea3c21be86cc23a13ea2ea7c2a3930bd81afa9ede272b12ad195222ac455927d478599952a0f7b1564a3e74aa611ec617893e50678b245a6a1ce7d1938b24f2a83eada1b143fd12d42030dd193caa9d270caa7277797c7295150d0502422316d1621109489b48a0252e5f188a80c8254854090f209b867aa42463626d1b3deb80941ca9046346209393e0d0a8ad81518d8653c138a815069136b080f09638ef3d9bfde2cf271897e7484034ba3d5216974015081efa99154fce87a67975670e7897c625ac907a72cf048549e8c3443c070e9f610c41a45a1c3d010f414553e367e0888c0d0ff48ff3bed9e37f101647fab68c1155278dcbc65108dc3fd1fc384ef11697c5993828be7e5198809d842351f84e228122795cf116b5f4c12846b0e25829180977938950b1f8148765e1d496c057dc506c423f3e8167c1645765e66d00e1e7562be80150cb5d49e150d314fa3d10c1f2221829b48f8c0fcbc4488ac461dc507b4812da150241a153550291777d08c0d6488c2306c084f461dc50a828155d18424091b3f01bb))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000010000010040008004000010000000000000000000001, 0x50011404055d5548040000000000000000000000000) :=
(br 146
(k 8 14 0x9702cf67212a2158859b89f357d0914c1277308c5620b3f07ecf3e848099d3958c389c451cb648534b0c430e052cc772705be9343c3e994243dbbb6c9a1e255514c532dce9650210802859d34c3885590ac1a4eb782aa90a4b7d1740e110270537aaa1e76d50c2510c1e87b11544d670c8fc9e01c3caa3f05611547e4f154149f22783fc051f80cfa9613c3a0d051f43a250b231b)
(k 9 20 0x5f0bb0872079542e1101b244ae48f42e3fba3478c400dd80c1f624e1bc0a5b3ea19444e984861718ac49c0e18b68d8e846810d83643990ed769922be96e1c139149d433ccc83c06420ec8cda4e9366427d91732230315c9e277d0040123bb324626d13884e53b79191e35202a44af92a4b2a23129c0b4609bb0fa09a748906644f02c62a30480ba9e4762da8c4a750aa191dd49d4678d928249f6e3030d2a5020109c13c600a3e1fe86c9c1d639741657c9439589925a190e992580ca7208d8594e4d86c9f2811a944729a1a0449440868e404ea9931051250343ad899f141856090ac1418cc9a92aec430edbd06030d8f435f4b427254b4274b0b80747d0c82024a2e82c979987018f5090c4a6390ac24b4930b49603078494c724efa009c916976645602018783407171b03e20a56ee8d14038b8b42b5a93404650e4ca02270b9280c64848648a3900a071e13e385de584fc749f59a9a270182225484f6bf1e10c9407f8d8ae7b019dd7f442f93796d4b10c9ca1a9f50adeae7b97084ae4fb114c21f57daa1bcfabf1e11486755fd1e35d8cd7d72878e9161d09fd2974d07f50a42a2c821f9f46c0cac5d83cc1b52d9f49c031d00c1e1b57239f))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000010000010040008004000400000000000000000000001, 0x50011404055d5548040010000000000000000000000) :=
(br 154
(k 7 15 0xfd7e04862c22d13dd878ec053e09d3e2308c642f52970301656230269c2e16c060123068c92e7a924b8049224a74f50f32250fc4903dec2c3fd4125c020ff2df2b3a85c3a21030460607008781a5a3b1b)
(br 100
(k 6 11 0xa71ca441e07a54aa594e9390e034f16d8e1b268361049ee6c31781a7487333e05a990b97a5d6d0e0b81841031b25)
(br 163
(k 8 19 0x154d0248b13946a46e062886e068f871904f94781a7c8a822685129954548203fcc42e063600a2aa9973d4e95a2589542009a49a2a99874302a2d67af815220d35a53678ac3809005da451bacf0c3f7896619071d53814540a84a4c8c8331f505b4ecf41bd85ca71893878ecbd4b8ec4a8f012b353ac552026795c2cf603fd4fda451501fe62548d43ba8c4a87694e8cd0c6200a08167a1a2083542272cd62a3831749)
(k 9 18 0x31b8a8c44214613765d548ba06aa53938c81a755b80c0048b7a929f01a88642d29b3ca700c3423a1510c85a082c9391455228365d3401c8a27090f612191385c42c207f9889682059740dc71595c82539849d540c6c248689ff208012494c17ae29a080e73756f870aaa6f75b13f687273d2445a310c96eb10a8644548d69061c2b47a4523f3d06136200b3c5d8391f53d83f4891424f748858a68279bbc9149b1fde9c9c05ab40c0902e4c824e048c44e8a0b88c8b224215d235a4102477dd3bd89d543c30de9647bdeada44210f5f8649bfe9caa9127d5a4a0784f06add59d0aa964dd0884b625baa06140e85ef75b12de807b1489ec02229387a693a77428c21d258089a2d258048a2a998702b0e43bbd064a30883a9014cc8801a912a64c2aa2ec3d1574175024b010d09c8a4ec3924010bf4945493598346656055241e210cd5c4a2e990b430040500886010193de89e05acc124a451da1a3d22bc63d24ec3502a83069b8db534115232aa063d02a020b4b2212f6a81d3205fb506ba174041299879d430555994c54665c032a8f40b2ea19d8562d08a8621338ad9e408cc5e7b5d2842c04977dc212d8be6b4540245456164e0241643159f13f7a06025525e22d4f9ead108a80d0e0281fd159f5310e0fe8a8bc5700df84ff03230f95))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000410000010040008004000000000000000000000000001, 0x50011404055d5548040410000000000000000000000) :=
(br 192
(k 7 15 0x11ad81bfc6212bd5ca7ccf4f93ec37fd3ad867284156d542cc245ab65f008661b2210a5ab72a8671ae4920109c565f6d09c542aa444e5e54a48ba02660a8b855152483eb61797d5249435a8287952b50588600a4fb43992578d6c1e3fd)
(br 176
(k 8 15 0x1b4189b5841a2548a982e9f36889740ff2444a0d04544911282a9f08a6a19b4253d2449f6d0b9342a1fbe2790c3617412df0e3bc08d89141fe1241bd09c5a25298f4142d229bc8735328da323d27c320d36a0859222b188543c20834da062286a756f33a644107dea6806411e83d6e930b178102d0d035ec24489b49a061e67974f461268146a0f27024da322444e1e990136291068540f274d075dd4d0193ec4fd882e31185949c910d432f02d910a9760ff1e84904ba4a1688aba37534cc17c9042ea6ee84b7a6b0e189b435079b48ac2598346a0487906454d6c2767837f89f68a22895741146fd77eea68882e82f1b10244a0ffa3)
(k 9 20 0x859dfa9c54461d0ea27c80876f40d0438136b79d43fb235a97e534954884f054127c9143113682e01aee251545eb6170507c5e9f07268050c015105c05088051e9f4336ca93812c38055f55431509caa4f896a61135c250cf295450095b012be4d168285c771100a1b084a1708934028103fd055320bbe81551be4e823614612b15ea186c824895444268111296853cf0d430d977743fdb907ff531aeb65f0910c4a365d288a81a5c85c4a11437986f6f8c0c04968bb6884ae5342e9889c1209d55aeedc12dc6ccc0a009e4062299c454a9b436073e28c04094f952b95b799b40c9c005842382f5368c91812010125e9a0080c2701ef9996c671ea122303051d0328601056310ff4b402139b466e78c092fc1629d14ca7b0519938127b311b8a730939ec6c095c861a73d82aa8b60b025727b02554ce1c540548a6d4afa848b64543aed2a4e229764f4606ffb11384e362a2f312ec2af679170f)))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000010000010040008004000000000000000000000000001, 0x4050015404055d5558050410000000000000000000000) :=
(br 80
(k 9 22 0x6486072dc0e960c80d2a072a9980e9e020096d1e075684b62192a93c39a48d9a812708d4360732a4b38dc031c83708812423f03198d45f013106aec479a9dc2a838422253198180602b7431e4224a9d9a4b601a6a88d2ad1d81a425b1f8041682089dc113b81804193f0dc346c0182cccbc7402d664a33010e465ab1894c9c6e018047955344e52a076721b01328dccc4232488020329938dc336e219dc0c90c9a313b3c80760b7bceec0457d942020b17aac9668985141ca68ec640050c9c0e360882c427a92129561605864846e198dc6c0c248c2d04855d68bf5c1f03934fc4d0380c2c040b2981cee049096c44116719403b05346602048114d19808f84311824044253328126616673d0420e01004032d10858fd04113707e0221198d958860d0760d03d614d184ee3c65a907088ca3d3ba7a4809110382207411b86e25088d818b86a0b844425fd00ab4012302c7e4a92abe320881ce6398e8d90c0690827392e9985f328892a430b0dccc2409170861d013985cff0c0e64ad0885f010894d5b9a17e4be32138249e4b934394ad180865091c9b818652fcea8412a66b50c4a2b517ad05e3e74d4188b865038b84b380e9d012844e9d1353a21250b88a184521a6ac5c2aa0485c270d30239091141633170700eb127b300e027e00f9a1197731b15)
(br 192
(k 8 16 0x1c5e75364111862a073717adda99e1705e9c11a4a7cea479786bb20b8443ff827445f92cee4ed844182c9c0200b38d4a32e88ab42a57aca09cbd52bd83053b5326f0a89f65689782fe97c18895a6ab64a33fd9e1713249351385c221185cec940254cd4ed1109d060a1d80b09c9ba2f5a822b300a7f44be9900e123f16876178f2fb0c881793e251113854bfb868f01eb408b3d84bd31cbfaad17c46024a0fd49dca8069ec04998041c3ffc79387b639185ce4ec6c1189c64560d0489401051981a05168cc2a01455323ff0555aa1b75b5543)
(br 176
(k 9 21 0x8406991197b3e0ba64460d108d4bc010230b050094c0c229f14c960114c72069f2f0bfd4423fc96062d07fe771da6417e427df031dd6c5d598b43e7eca2cc0dde2720ac60c1432a47442a771a277651c8f8885a1535024c3119cb55023f059663f5e8c4ec050c6882942930ba642a2267824225d0b834ecf4091fe47e3d87c8f1f894ba090a87f62ca138b60c09450505cbd198935b199a5dcbc1c053b48a9f128b60b26b28f8883a230aa643f168541511ada6744d47b26874ea691d8540483008fc720097854640085c5e154d0ffe3285cd1153308a4d6cf584611f834022cc04225981201599042a0a17088192801dd0882201419d812a729c82170308929396258b08ec4e8a0bf3ea7b018090500ccc8c620fe0c5ce46c7b3c8b46a538243a2d010ba0c5b009e90635417685580c1117435cb0904d1f108a867b0226ff1a9063e9c9c6147a9c30fa8030da18648c1a412fc84e41789d85ce4271a8642e478198d78f7534828a04894250e834bf227011ae22c92298411679878e0ec68c07de5cc0f4829ac173993b8410f8886466060886ac34799d460d4d459d812911d8085a0d13e4729f054f)
(br 200
(k 4 5 0x680a44d12a864f3155b)
(br 64
(k 8 18 0x4e0191fe12170a95c8343a170343051a8933d0d55a05430b4bfa0544e77f8eeca0b74552bd4fb260c142e908b57227115682d5b8299c672f41032c65c9423418441d655683a232e5940a171f056930b8881c17052f1ec1688814be3111dc9d8070247c0c22329702a6611499eb089a250755213f7aa965250c8193e41a8c10786653b90a4c4465199dd560a4f9941d0c433b945040cbe6445048b4274885b52e15885526a10645a660e138b7273b489921215110740d4312904d422827a32eac60c05819145e76863d4b82aa84f8441d34764f91fe18a553e0867e4d844f908a8eb4d8181239611d998c8323b412893e034537)
(k 9 17 0x10a3084f1bcfa28047e171c8342a138342e7519a4a02769a0b52623069782e230e8353c6e168452a10d588c4f8e85cef2b11979949e3709c02ad09dbc654f5103410b41a068120d3b3d55194391d80813ae1c91fe162390903153707e110300c76113925c2363460e52b320f62a04a0c839f5f95138be723f03254627628874273c9d91b0812139952e06d8adccc1c994223a0d1842a036f8e46e66094d551904572451840ff150b8421979068df3c81a25ad0e8e4bc14edc9c123f013b07e23391d89e4e1389402495e44ec239072f20ff0e4fcc4335b94c160a9e48a6e11550445c150241a9a418349c9e0a0324222010b8fc58938284ff47ab4029a82061cd6a5a9dc47cb3202bc43731199340e7c6c53498be4d050120a4216824cc2e28de40ec74f80a17568053e5e0561500f1b7ab465028b82e3e9ac21749f23f19e7b6f4f858270d0164e47060494cab25a68fc16022682c4116824c983058285ccace194161884908b5720113889289a0b0c8243a2cd06010542494822cc124aa32704a4e3f269c914142e0999f25229091e4e171107fead00838d962038ef2522938280a4b4d1629aca0e414cd545b8021756d4939e4a93109c62173911feb32ea0c1605acc12139180a0b1d010e592090b9959c01350ac5990804241748938892822390bfc050b98e4a831c9169c3907f8d81132acc74b332bd856329183208b3cad5a4e31b92448a02938465f7718ab5e5840509c020729a0277018cc644a1982edc8c1660293018cc164f6e560d553b43))))))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000001010040008004010000000000000000000000001, 0x140000404055d5548040010000000000000000000000) :=
(br 162
(k 7 13 0x2f3485614d28f4fa6909b6992612cae45b8850cc6f675834263d52b683b1c1e09852612110c522b1d90f4a1a3181c871dbea96dcdf4ca4cc631528c939160d14a0902869483c0c1303c068556a34321b8688a86162183c1209834865e09ea80e1cce2b53)
(k 9 22 0x1b244675a2f0df47d865651e0e416ae891640705c98c63bc14d2f3b82d25adc4e15fad9a3e0675f05a4532c87f606dccb271831a8e68f049652cbe1c4c8709a122dad429585c6d22e34b2051b51a42528ee143b22c167d1d9585c3b029d4fb1baa0b8780c98835b5068d038b6d2cb8871b2b0b8298b8dd507d781e050841edb733a0c83c0789a75ed221883dd9134282c5d2103414ed38e0d2dc40d0c9c4078ee74e2363d95f20f26436e2fa01fe7b8303ccd9a3b558d106c93093b1c1e0c83d0a1384e029607a1496f7737a028242e4899a134cc6998261984e34129619c0ac2a93b8f01aa73d99c7b52548260133bda46e4716383e3476a633cc2c72707a0fdf52b58149984c65da20c4f5213557b04c37f99c887a3378b25c60f09594301e76064df0ffcda26d5974e8ac1e0c8ae8c26884672413e65c1e2ec20f61d7219098530f4b8c23733a6a74664f915a0f3b0ec9b2e3ace84e3d0c83cce8cc46101acba75cc349e623c46609974e8376acb80cce4209ab584f32719a500f3b3d85c9c3584e553d0d079465a621542e626ba5c7114220391122261b54e613d82c64d763a8cf6056b970871e8c8b5b522059d0785ce46929a940f92ac0970a58af54450f1927a0d078287a051cbaa260f1582732161e8ac275289814130f2148b8986012c9aa0f06ae487278141ab96b024c4aca406b24b2013649f66fd84f903d64c22cd7bd88b22e204a4442330b8c674ad3b4379))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000010010040008004010000000000000000000000001, 0x140010404055d5548040010000000000000000000000) :=
(br 139
(k 6 12 0x4b894268f315b82f5baf84c3c8631a780603da87c571ff486ce63a6869e2432ac8e0f9d27894824e2758c064f1e9048f4e8cc2693471b)
(br 84
(k 6 14 0x24dcc612fd7864d65e304bce6b500ff2f93e4d615d825e3e60ad42cf44189e01bf2f5a8946c6322ad43d1cea2a9de8313478c43d0d8cd065f14b1adc351299)
(k 9 23 0x645a9f57ba8fa22c6cce05acf160a45be978843c3706b0c99c596c429f2f3a8ea0f7dd522d3a020af8f278b1091e09f02ab9c432fa2f8162ebcbc3c4c4fbb952fabf066b49102dacc8fa0d87b4b548284e38814df7b45d7be8ce3d8111454c18cec9780b4c65f4f8f896831b893307b1b2fc49087b1b198aa6bb50501c83028f49c832fa440bb25e0b44e3d8f47b592fb4b0c5bac4ffb12c7a05692710b0ea624592f88419712f7d0af13f466d2fa3d88405712f5b9904eb23d8c954310ca5af6185ec63b3b62623c625faf0c2ed64938842d4997dec620b46cab53127609a75123b02676ad05a66a4050c4c83c86422904452627b0195e20c77025301908a4811980c099994c064f00b0bd8cca85a2fe9ce19e24b65a16864c6138997f50c630142644a74b4c68732244279a05010e2638b030c6545f47a5c2a9f436f6833184e6359008053ebd88b16bd8d8312d17d8f65c4275ea3ced0c05168717b5187b3b3e93ea9d4c73a95af0d0045a270d84e2d4e96d0c957890d6a5206e747a0c836542768a550e0c0d27489d9434a8289d1ecc56e860303332ad73212d44e96a566406639043644398ca915a97f42d5a86d3eaf052f108784ee4371d81b890596cbc262104e9f2d4f6645213e371613a7cbf56741b1986f97d2a47b2d3b0e76473d184e55209685fd0fe4fac61a1312c369f0c4aa6620908b2fa16c633f3a139943264263b0122c0c94952f95f2410c56e4e1347)))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000000010040008004010000000000000000000000001, 0x140110404055d5548040010000000000000000000000) :=
(br 139
(k 8 17 0x1e6120d3d862833d85e11091e8340ff9d10e0880db61e12415f0265c27592c75e1101817999d54afa863d254af903cca12be18cbd4826c731e74be31002666d049849e1126994f4824a4e80b664f51881549082c665300801874307a94241af203e576dd6a14b651a545fd024cbc65ebe08bc85e2056a5f0a87430209741a07fd7a3cc43166f1b6d7c95790cabd27a6a1494f4612e8872f3300a056a0cac75f1297831429793ed4f674048bfa4f00adcbc009b57d350a01f311ca0ebc029a5bb3e19061a058044e5d1c0d139040d2089db40e68cba35790380a4ec7184ba36af44e4ff1ad398e8f2283fc828e0f1b)
(br 83
(k 9 20 0x373ec5a1c7d43ca93437ca541f95aae59a856d87d272b82e2c0c130cc0aab4b40ad456aaa04041e87430c16692c0c7c9e97388b5a542aac224f114625d59a5845009da1c425b81268b6061248b3c59b287c9607caac3fa630d006c2638fa1fd2719c0a162593d15aca4a55689aad008b4a6a74ee0203cd2183d0a3e244da33310055a120b0790e1c4d569b8ad4d1080c1a9e8e294ec42455696c030b3e8768952aad0eb543096fa114b2b95b5a82c0d0e1e07a6cd840beb88663e8cfbccf12cd5acc8afa5078a48109a71030f21be810889951c760d0790e1c672680c967d194853c8166ad66402938060d21be8420309c0a2109caa783cb50182c430e03e1d366d044ff0ab48a01164e20d0869dac3b1b8dfe110183b41a2894ba4db5a75ccc4029f52c6619c98443343d68010ffc664a9aaa03e43b4d3e88a421d914020a820f15a37f9d9a2e266cc8771099a149a7d0309dcd1d8a4828fb0122c3db4156816b4d729870ed285018715a89884060299bb800a6b4a147cab1989b4a21ad471b)
(br 84
(k 8 15 0x1a640ff3080208aca04723b3112e5f3a8ead2260fc9ae0d871d9e876f701b0e9901cd81a368206b7b6106cb80c760fc8c852845d65c063955a7a295f1d84f0d86a5c695c87a5552cb898ec947fe2797a4b1f104f46d192c50625208d94eb120d7c00af81fe1e8cc6c3386296303637d8fb84960dbad5c0f87f201559046e9405f23693e17306d563c9147b06bd48802a52298c09319ae735706695260fd972ac8a093dbbd23c603f42cf7985d663b971af9c627f9cc31ec9cc1fa00a949e364a5e2947d0e05a4c0b0f9146c63192fb5134717203aac475ca2ac8962d792f0f)
(br 78
(k 8 18 0x12a931724eb12797d2e10f54940f7938d1c2b8790536430da5c477945d90d50796afa3d2a4f095e6f2761292e3ff15d968e55ea8832a8b1e6d57923c3808196690624f30ce58ee014a9b4ecb74a1e4269d028253b0ee1d1239432f04c3643a52d80c4b2c84a4f4a89814955b2380406067840221cb73a0307e45b4709ae4021fda50919b1302ae5049c25674870e17a386c89658980d8c3406d4be697218879a269d4496e642a8a52a472d80415330a03e529b238be94a6411e81c862196849bad1cbd16228790c4c2f9922c23a94bc348699078d8060f370b)
(br 76
(k 9 21 0x3e4f1990807059f5cc2621e6cfaf71f48a631b8bd0ee6672a3e8bc084c4ea55af00812318f44c9f1ea3d5a420b817104a5fceb0cb3122e81356961aadc17030e5b9145a0d10872498248ab72f1089842010b24e256315efa35458104a2f56ce96426662dcbe1f891783442050584c250bc6316c3ce84ccc27229f4260b02c224509813dd94321c2652a8c862b41c427d52cd92e2f43b9ca9e44787b13af09c16b2869736a582693109f4b63ec48350f5f4caad3a82c42e2870260931aceca1c08c895369f4841a06a0464618f81d5aa511486ad0cbe84b191955a7a430f9a25db4439f5cd16571b66e540c3c90a94fa1305e0b10a3dc5127d1f7650d9a0d6008ea5b27e4be87af59479e5c50d2c6d2d9e40d042599e1d6238b0ce60a1c30f9a71219cc8409fa1fd61a1be8820022d1306b8baa2c3a84c1621717303d2ab0e0c16ad12c226703415651ee2871864500904a50d01a12253398b8a1f650da4ab015beee07ea2c36a2ddce63ff0300ae29d4388431915c50fbe22c5822051c50f56438383931b8a0ab764bc6c6d1b72a06712d8167d8112c06712dcd8e23a8959b027a4a80d9a129ea080510a941082c0d4b9af27d1b85)
(br 125
(k 8 17 0x148f4f2253e9a45e16570f59c21b59b42ad0cbc524a03ab4ca6221a94e52c79338131f208eb0e869b53104f2062b4ae1d91ca50e26dd466940204b1caa11c25641c1f02f07c928ed5c331d82f1c6243d583e131795c62ab27d285912a18f46257dbe93a59639b41d2c688172a592791c1f0cc8f0e4f253e948187a070b432070b03d2cacdcee35e961f42c62914101a9938ab4b1565bb066e1c6a5325999f42be406661309c074a4b573395a5280e0c41b3216306b0b7103876da2aa085e03355b56221deccd8c3d8980c3ad54f6594e8583b04a1be8af3d1dc18820ae2146f6069d1047a9d2f219294ab16d2706a4233055092f20dd4da258ce94a5050193a3809bc91c9cc6214f1b)
(k 9 20 0x3914ca250153e2d2281cb907edbe45185c40147224ec4a3e3659a3d3e1156428f3c9c724515eab2722a7f8c02e2b90bf5e8e251f4b0ae05108946c5c886ad3e5b9d5152e6cb72a86c420029ff7b938e21b12b187603d59683d2d108b20e01451f1149622968066e040d82c6b4f82f2d5d122c842ae16914760ca5919af22b8a7c4a96860581ceb2a13f7c430d908eff721abc0be8320b0795d36239752a0591cf44b0dbd971799cc1c3c0716cd8049ac4ea61e214aa5c4a472fe97832027d01f2ab1e4766dd50784b3193c5a4b80eab88038b5c25773af6912cf6db471b870e2ea3b038d638c9dc5720912a186b22a7c8617d5cd813815e56e439b8110c0a4f1b4109e1f1b5b8ca866219ca843bc5e46d968e0efd68e952187919a5f54d2959b136474b09fe2f0b4a90f04375e8ec44ba9952d2a3e3889cb7e13542c424f1bc08cd285a39689dc1848a8e30966bc4a39cca450398d2c5903c0c497ec89f409784540866bc4a86957d0587981e2171d908f0f23b8b9a56be1c00a573282c669687b2734ad2ad88703a4d2c31a593c5a571b354362d2507a36190d154b8d7ae43c2fae44a963b48ae2b912c09dd0c0d894b4272fa293de4bc1c50c6b414b1c45e16870c8095e6d03c84d7b89b52c0d93c6e01d9810045e16ea1a4da7d812989e433b958b)))))))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000000010440008004000010000000000000000000001, 0x140000000055d5548050000010000000000000000000) :=
(br 86
(k 6 11 0x123f218161a1f8148e56128ecd2e7531fc0a0b16a240287c9e524701434ad2c3e91d36112b26c5c72050e40a16061f40a52471f4c61a238345c420b81)
(br 150
(k 5 11 0x3c9c51a0211bd8c49a0b4e4aab10b96506109745a621a20c4b46390296dac7d19)
(br 84
(k 7 13 0x358e40383ef2de0684f039883626bc175681cb95e0306b2c11168e61d3e87f206ba0140c2f48c04060d971dbd8633d91cac23cb91835549447074730ea38b86f2d819a55ae92b2c43446b22bc32a9974780c8f548686f731d006e6012be3d1c0d008ab1f86c3f93ec4836bd5223758d074f2a900a69af3ec68039549e1b2e7d8b7f)
(k 9 23 0x395e4767d12c761093c2584a1c5a3b012b2c436bc068eab67daf0313d2608df481459567d230b8fc150e0d034d28702f3a717d39039853e9185c1a160b5f41a354ac76a1069f81a163e0216cfa52029455a5b3e9c516630d0b86f3ead81a1656024a4ee17069080a02d48e40d1093ec2e7d01a0ae23a064a4e8710919efa63761faa43f58828123f1f2501c1d1cbe812170e19071d1009267d16c09594c830b8ea26bc3ea0c5a56230b81ca8320d3582e0d750f66b251585a6217094fa75318681ac8a2230185c7d0296c4a2301948e25487ec690fa322d008946c014baf1f4e225031d00d5e311d802af41b18680101a7a3c4601a3c9ec22a9694e1ad6039024b89089a417068190c691a65ba996023b82cd106a340c00a8ba50263279be40101814563e1e824e494530eba4075149964697500a21290e80fdaac7d440d6d1c0618f09189585ebc6b1423f23d1823d16b0e40a1a022ec1a3b010181a6f9a92500c149a5cc062300c5b2c214f8d05127d83c0d64bfa38965520349f6b67d025c93d91ebca30e4c92569791daf41d1dd48e2a1952a48ebd12c680a18fa052d8122523094d23b189f47e5609624a60315856893ab7908b6013a8fa251f56d8c3471081691d87e25d5ca861f6bc0295388312ca344afa3b38a3c0e05032d84f3ed789624461a6bd76016f1d41fa5894b712e5431de30a40a2106aaf31d1985067d0ec064200e2c71438d1d0f67e5617096210386caa622d02868390d0349e3ed7c681a8b0500b46d52b6b7f))))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000000000000010440008004000001000000000000000000001, 0x140000000055d5548050010010000000000000000000) :=
(br 86
(k 8 16 0x3e83fe024f0a3c26f0fc48ed2469b441f2181e25248939924ec8c293988d0ae91ecba7d0280a92073b2b1247607fc34346c41a232c47312253ca4848b81a237480d114d69219733ebaac81197095626b0943e072349068c6250c8356428d244a123b068bad802b58e5246f0886e7d2f2b00fd71848b818b273568833da48ec5a0a37008d6359f40276932b116490d1701bf8ba6307c523a87d448c091ca0d2243068b92201c5ebcc4379307c0e00c48886e2886c14510586c86231f0395a38e10f9a8dcfa0f8b4bf61f47c0e03b98083fc8a40fcd94512023365b99183e3e8042300b9cd8bfb13f41a362e01b366623149f56c0d119781ddcb44821a89ad87)
(br 80
(k 9 18 0x36811f91e3c2933b84493f8cc5153149a8dce404864862d3ea4ae4760d5247e590b47e1e5e0e1f41ff070faa7398093ce4a707fc07b11fb18725a2485d03fd24c637d7239281f903816e133944ea1fb1b98735a1d9b8f20e524fd2e02fe28cc64a3b03a086802508042c02c2476931e0161205b85cc76928f1b9f4e41d8b48a3184a4838723a858de010747230fc963b3acce351db99a41a805cdfc03fc063b253f96896c621baeb404a2c5a4a0f238ec6914536e63300536764349231f0e63b3ea48343e84524756c1f84404010b1aeb40b07ab4671e1aed6b12c879f4c6375b063494b96422621ff263b12aa4424194247e9297470708e2d5d1ccd27e108fc62078a4bb2237d70886e1d88a28222300858f86b03ac524b29112a09587d391f8448e7f0fa0e393c84a3f868ca7e19cbe698863251f9e62c284347e725b648c647118fc7d4447146632da4d88591f649280fb151c1822c918bc9deb1390917)
(br 150
(k 8 15 0x1f85c015ac3223791ac3316d321879061718cea1107ac48a118c8f84b83588287e0e80d3f31c483d62453107491169e6f3e84494045ccfa4a7f3a8fcb47b07bd324918f6550cef98cb4250f98c34910b994fc7b3903a8907885cc1187f12e7721f8365c1e340d318447b0c8dc0e1ba241b5e06abf66e42f11736510e94216e6850bca3267d4900e2b0b9f834d72e35878d60d595b)
(br 156
(k 7 14 0xc8f6923b1467e0548dc8af9508fa7e3487d78931e3d8151ed613c9fe35d7a3c84319a8dcd6050dc923f3900e623955016c4010052455a9579660c34391258f066b488ec3b319f834c65228f7b0731d1e7263b187a353e9fc686e03418fc761a3a17f63f0c4aa1e0d1f40cbc2c4ba8fa36b1541a5bae110b64cac6328c02370d17)
(br 178
(k 7 15 0x3503aa44a588945141a04965b030787d1aa4ec44bea3a24a8c5fcd894946f6488c224d54948c92478319263d8ee63a259198e4f07310260c5529d722503fcc4928318644ad1c589f4ce4a471053cb12c47cb60720b195434831e8550f1b9f40a0601592ce7d4f1f5061ad63d81aaa6b1552e6b3119)
(br 94
(k 8 15 0x728d2a8f6c25b096f65d50d78cb0e87e402b672c0d558da90341d378193c35c6836bd5231c1802292798986338ff25e23cb0c2d66496c0f90cd880ab12d864192dd4c68063b168321706c69e283091f0a76fd31fb1ce5ec193185d7a3f2bc347b6131c326139049145085f63a8584866c41d2451148d2891ecb64b51278b6c61a13fe066ba4c3107492b186ea2523970ba14835540cb65f9)
(br 160
(k 8 15 0x6b0685c6ba32781a17089886400d457a069792873675685c1a9e5c834df2c3598c5a3b890b893620c7464f308ba446e631e064863e1b0323e370106b01255192ca70d968dc340d308045c1b588653dec028a46e6318ccf2c63088de3c1900a356f257b01596370de6d5a9303192050fe3c767b5fc8b46c050e63902b3d5a4c6a9e3a0c829238dc2c6b9623de86b2397c786530968646e8f7b0657b2d10892323e2ae3d3c8c351ac414f168946c5c96881433505a4c8c5b6488e4f0524c0c741aaa032490f479bc7446064c63a23931ec7c934ba3c1aaa238142e3f29c82620c85d842d06aa8d82e230688e7b18834421924e2d5a3a0c8b48e369e04464c60d3707)
(k 9 19 0xa392a9940500eb8f602804031a8075c94831881c6c1977a7a498c28b9cbc2501038729e248958ec405318e4aa016b11f88415dac727928e40e1b49410424b03b08a50601d86f51e48922092880bc84f2d83e352da4d8d1c2f009e4ed124a1adec4217af4024a378bdbe23895be0086e086f93d97484168945f21151458f88e3d128ec529e92460c601492509bcb2541ac4241b28a7a4c1b2490c4a9300434c44981f478898d44928e0cb1e622509210238f86d849e920e65a3cba0e5841c47453f002bd2781a61032529cc672128e60c279298ec41468361b11c9a6011b27a48484af2f62e1920f7349128bd49078dce403e3c25063b0756892b60c605228b4d61e75492d8497317928ecaa19f840e03945bd3c8c650bc360e4dece9e92470e58c6e2796c1c34373cb24720f2381c0dab59dc25d2d81c340c8b1278422024094925030a29b1a82dcd5a360700ca22f458075d288d5bd5a3b4f171d0018f8bec49e122d35806cb3c9ad1d220fd22b14702c940fa7804dd7400a3a445b6b0583c091ac2c09068183e374fd77b00900d893fe111f93d252237070447a638d8c2f2008445a372398c95542a9b8920f260285b4782845240e0f412b))))))))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000000010440008004000000000000000000000000001, 0x140000000055d5548050011110000000000000000000) :=
(br 86
(k 8 14 0x40119bec48362558df5c43c9ddfcfa7631ad8ca83068b4b106894245d22994b1090680a5b6b490362f5591fa073fe81f0103bd80302765601aa21f3bcbb025b19c49fc762e0ec7c521486c146635094041f0b2305235039a4360a3da042c5133470665b05a38fa672a43f679072fa3b23a4906fe631b86b243316c3e1b4d8a5f48e37088ce11238343e370b2b0377b0dd1ca1199480a0b2d909283ff828163e7678ac45a29952303)
(br 70
(k 8 21 0x7fda2c0be9dd855975f40e372c83c09113fd49c51e079c5e43b14884cc0881c360f3ed4c68070b199be51468161b257d0cd56c67f0d02ca2653e81e12a8c841a122e234940e0f13ec254786c1e9701d02253288436330444a160f511705c351c0c3f91c5a5e2aba9f4ca030ab5b8f908cc362a44a7f213e8061b0a3a084b606795d9d41a8d1d8fc19c6a4a3e8f1c9d51c09239841cfe2e861c52d2a01a5a7d3191c0e5e86732b)
(br 96
(br 83
(k 7 16 0x1bc9b252245248c41d2d06849218941a122e58a8d062dc74b4520d04ab6c94b01e36291f7d0f22d83c0f5627916441a558d849082d508f944ab5088a92435b1ec520d12d6eb716661244a55974aafa3722ad805ac10a4d4251198f83c02174423e4b074719e0a68d4392170684871b78dd6dac0d070ecfa332d013e20d034661748c78a24307470b)
(k 9 19 0x8aab0cc7dab1d10c5cd947068af3e8142e471d125561a23a5c760ea780a7d294991827adc23563a048b8359c078e8bc2f17438104a5a090bb3c1be56e5e8b2799852417d03c22293ead803494ab1f4d9ac1e0a4653034811c9185df47d3091c0d5b075d14c3d8e40e8e2e0f9993e4c471d874ab1f0cd3cfa8aa2218141da48948c2e4ba4d1cc7290ec5a633f8687617f9748e25034532e8e83c82fb0200ade02ef978a48e01504741ffc14347b90c8e2923068480a0f208b83f0aa2360eb34230756d1c171da8c6523090ce12fa025958eb72501c6e03b2868c90bed263a5d03cfa46670380b8ea386444668e8bd3c673e81c340903c0e62c70964c1a1b6312ed1492ea54f204d1a2c089105079f47d292d882220c85d8e075d1f4c28a11c3ab6239307cfa0f1b5121145260146cfa520b65e4a04864ca3e070ffa811b11b168511be802118f8bc367d255de33048ee2cb445814ec86011ae5dfc341c849fc5c5184a5117094685b04a0494ce7d039fc340928a4c1b3e9fc35ac845b218947b048945c2f0d470b0e2495b10a1437c3a3e631bad868b62dac9e48c68904a214414161a31214868c2d198871c279196c6ed64a1dc2fb0bfc4f81118342d07edc4a0d11c28e84620474b70a420121f90388c1a3aa2fa094460d5b06c1442330ef5e0b7d8d08c920f0391286ae914360a09634927f0c4b6250d3339cfe010b8b4b))
(br 92
(br 156
(k 7 13 0x852c163a1f9585c1d0b844330702bb80fd19f814042d064aa6601508f20291e1102b08f9541a961f8643116839e46cec45bd87e21748760f07235eee40798bc95e7902b8ec8af248ed2d52334a83231908491b8b4a8711b0b52c763416a4964e23b2b0bbe8052281d8d0c80a1ace96068142c3c944144f92b6b)
(br 168
(k 7 16 0x212584b20ff92a910483fe310cbd8a4a30c83fe424723004b63b0d146955887636592a849125b2d068212f00a395829329698c050ff8a124c456cbc6a6380ff868ac460fd1a45e8e024a01b124a01ff4ab1864c4120dbb2c48a9218496816322acbe85a633e83fe01699ec7d148ca1916a3cc41a7baf8d)
(br 60
(k 7 15 0x2fc4a3e3505a632b008761dc19852ca100a88286307a49080d02808581f3b3cba88abb4a8040f8ac6d024b18c952476fa0681e008b8341454a48942c035dd25f52a720548483fe617db11d8170682f5cc2729203b121ec3362920d7d59070b25a631d81c1ff0fab11cbb85a073e9be447ba0f03e0529959f40e498ec1a96158340ea20698c2111812f5b021112547)
(k 9 20 0x48941fd93ec4b0ff9a42d2e91446235f47f6115b00b641f7dd2422d901e35109140e66068440f9a10088d078d85f6a17d1f00efa1a9148d63509f8c6a1218103c010d984fc422da6cc6073312854dfc683c31929641e45bb6cbe8497d1f686ad2c17d82fb0d3640d10be96c1c2d03a58669511ff1a3e8bed8c2d31e084544bc23128740ed90943a2301d1aa12f0080e8da4a84b2fa3e075241e284bc3a7e149085e1d330b417f8340ff8ea483df52c118c60722dd8cea108c683c8e5ea2ee11ab17d4940846bea5a04743f911b648eea6f8843eb1863518d079984a0f3da58a10fa54ba4b7d1154243039a1695422044bc9416f223e072d2d802070047e5b35814ca2daf610880205089142e8caf6a32f612aca83502adc3f01089792dc822a301a5a118d8f045e4014343a4b0759a02112500ac92db44968c4096c0e5e015ac0e45af7d00a56171185a117903a3d8409118d40a1739493b16c02549ac1a472d9788c16c340a92172388d652a24804940146a0f1f409f4bc491285c46023c9d492010b8883e1706839df280e8347c1d7d2f0bc441885c1a2b2f070d2ee0f4b002d22500e634954892250320e5f02fa039825e4b330edd2235b898b))))
(k 8 13 0x134c966f0c42582cbc021219bfbb02322052578c95010bc0295189e4ec6369a24d7b3721ed265e0ccd6932fb95b2e4f245472483a17d4aec1902404b1914c6bdc405c246237eddca8d629039ecfef10b5ea32425225e46038b80cc08e98ac8d657b88132a05e01af8d2d8b004a594d023a620e9449328ac9ac8c3111908414185ebe34315883fe12cb402d65603b021b6f8a614e28d8b497d)))))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000000010140008004000400000000000000000000001, 0x140000404055d5548050000000000000000000000000) :=
(br 115
(k 7 18 0x33d02332681fda8cc92d3a1bf4d735b1ca672247d584c66d0ae7b10995662a139531cc71a2fa348d09b1c18dab21e1c9acda0f1b11a95190246c6a0c8323635614198842574f0c514074958cd63141)
(br 88
(k 8 18 0x3c86d50432ca2c96bb0f13ec54e6188665cea9985294364b09c4332e242b54e66d031a6715f46806322518e2d030f0cebd118a4ba250338828d45d0583d2c0f12c5a9914c0629055701533d625850b44a993396d0421430866a363a0aa149ed503c05cf418645fca08ea995ec681843992170c5fc9775427026e80c4e6a9d6ec418f2346a13597102aa5f10ea15351907a0c82a62e80a0a974e257f1292082a1e472a71865768d4d)
(br 84
(k 6 10 0x1eeb34699c0b148c8526112bb4360a4c634d40a1faac360e524d50413fc74de850a896b7058554aeacd1d42acd8d43)
(br 76
(k 6 13 0x2f4a82ca525a750a23046ea130b1903a1b469bd9a131908a21710fe52a860b695430e92dc596a26a031659a8d05294363d44e43393541)
(br 68
(k 7 16 0x6139049745105a040b40fbe7878a1652b83d0a861d61fd7498a457028a7dc4e1e2da18492f8786e0c17a8d6e1e825607f283235cc0b40c2904bcd23999c0f9611a2983e7975061e1b4a91a5241032196cee3a0bed969523)
(br 92
(k 7 14 0x654a07884ca07a5a04ae5e669bc36a53ac28d40c83ddc4087c2e181503296ca35045bb3a8bd64bf4ae22610607852d9d4758d188d2851509a58ea360bc2fab0f878d604742dcea942d228d84ce20a54acb0209a94825d4b2b)
(k 9 21 0x5714e792c42c3039d3326f4cfa936d3922a936f6918c24b13bb4ac2b02b5b6522b0abcc414947ef0a130477e032897896451ef63c2b604d6cd749ab884c4311695af8732fab88c071a4685f24c4c06b6a2469ac8d5f02ab83157f94e9656b21184ea711e78843f058a46426d2c16a69372884e66d91f2333687d0249234be6705fe2314cbaa34b9b2b81f9039b6040736ace581822e59fec6980cff6b22480d7d6c5915bc44b070f84b04d3bb42c1f908db6143c70994b22ca58dfa2cae80353558a6343c360a3a1096d4a23678155b17944260b2c85e068d2dc272ba35265fb2d0bee512f18d6f3c3c332a02c744296d1b5e07457b68d03698035f4996c4296ea48d1a768c4ad245b3188509e9ee85d2d3180d7e542fe1474d3a715a549279a9cba23249895e26b21e152595f9184d1a1e37060a5b67253099068d15ca85b5f2c836850e52c2badc091842ab81c7e02a8c7e7296290b6854680d4d560196ddcb3023a12c464e034a8a4ac2f9ca3426a10b0f4100e81169580b0d8ba565eae65856c32f2da888d3397866232c95f94f72b85e230acd2bf97c611c28578533858be7708ce7ca1cd5c2f119ccbb97c62bc2c08eb78512f02b0a5b230e457311e20736c28e4debe01424c72a01c9c316d4aace78ae2f24c4e2ef08e56d2c0de7944462910c685e1bf4966f94d6e090b852d865f72deac96932046fd25c290a169213814dab2118b72305e7c68e8165d02d1a3a2b0b4b2494693856329689d1ac246b1c1ce8b62f9024b0c6a60b41d31d35)))))))

private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000000010040008004000500000000000000000000001, 0x140000405055d5548050000000000000000000000000) :=
(br 164
(k 8 15 0x7abb4ed832e80125cea642c15008140aa34149c6b0da04ce5d49fa836a11df69c8c6156482eba649945b0fabd282a5098d934a6a19e84c6090da4c670f8b94251049a9c988c60503a392ac2a9b0e8d348ec041f0286c3d0299d242aa12d0142aa1a5291be9b055980501529482c87098fc7601fe1a3b539398ce50429198096593234263b0ec146c5692c821da6808597487099420120934ba0a721689cc61535551066b09d5424822a854134a32424c4055e8e24146f7d38a1ab1a4f512029680a6652b2008a4ca3d127eea20bc55320b0f9087ace0685e2a2d14e4e7b2baf45a62ccd28a4bb420a815898711f6765d3395)
(br 160
(k 9 18 0x4c1e95448323d4fc832f6911d82f8918a2a2e0102eae0285c7f320fd68f617bbbf1b1067b498fe243a5700a3d0cec8d8f6449d47a9517da88eccc339253271a9075320519d55ec0ea641971a924c18ee754ce28ed2c7f074ea4b4c838bf664c998eaa72b4defe6b24ea858666f348743dd4abd2ca9579ef64951eac42e7f44962d2138f6ac16afa442e318f5a604153d83d2c1322f3a4ac4cd862d6662fb1a47a070f657515687eac5719c7ad2360666c171b33224249f808552ddc274e9ac0de2d7924af06854c50ca9d2afed2160085c170b3b3907175068da85024905a360f63a030233890a9482e0d0a8ecea0b99abe3ba724c170ea263d762a862552cec8bec0f81c921e163b7f17d1e02805ec810bed5405152919a2fb0321e010b99b660d0b004ea3b29394d)
(br 162
(k 8 16 0x61849141f130c82ecd1c5a48b3242868593d8b4025885ea4246a89a6432857f0b3de19a7149393a6942a1c2642e294e7b7104edc54132d952c63b329745a0f06513c3954f63e49b5c1f90ec1d921207edd6ba02038045a0096ca4a307ec32ba2a126c51f10c48bcb69d0f4b62a108d40e195d9901a2a2d1ea4cba290b42a3b090c9c83d996a804ce2d0f8581f33c480d1f0aa64351313312ad45e2b8a14a32298ec91a80674be173ba5812942f44876ed32150578fe43fa6914454eabb89870ac520b438789909c2ad22e0bc549fd5787bf837fa3c9c17310c8ea073f85c628fbb3b33)
(br 178
(k 9 18 0xf73acc99c0d6f8f956c593033de3d511565707d57bc4f9a506445499ea95fc52208340ca96ac4c162cd84ed0286566a7b1359540f310f556c9155928fb1159292b32709214ee15d79240f0c4323d490953861714e80a920da505c19661e8495c1a2098c1a4e2e364389c1a598147532aad28ce13a0e8d8e04816cdfc41b3814b364bf9060109aad8a67a56b00fde35a4aec27db3a94fe8a06b5f1d0f4c8358a130b4b3150a2a89d2245ef1e8ce1f7b81c7b56498f52c2ad0994267be241c9625aac7e94ab1e87a12912901d0ec50027a4b52c285c084e139e923dab12a80e4b319620d171a9890eb1358c82f348643cea065b6d30e557f00a120699e62934a07966752abf8580a89293321c7a2c4d662ed488a13117da4b4c2743aa864068facc920507cbe0557291ac332f9490e91092a8584e2930aed0f4e29c540f4555e8fb85719ac3231cc3da19497f1ce321eec4d61563989128281a54d)
(br 84
(k 8 16 0x6b8384e4b35deaa4c6648d78f76804d62731068bec6718c340131959483d37bb5061ac901cc62e7201d7a3d1705a31d74995bf81a170a41b4e0ba08642c5b3a8ea0d2d8830c9049cffc77b4a53812292d9882c090b9c862a769c8962910f63c3346025bbdaa71896d848917d28a82298c6719d7150494e18c5432af7b04aa812010fc9a619af40e8f1683f203d782ac27211e5262589c82514ed30a9c82ab91062022d0aa9c2d410735e1ed6920255a020f8a4429bf757a1e6e8b8963d0149871aca30e6bc8fd4798525c6553b5f)
(br 60
(k 8 15 0x541aee0e249fc023e5b8717a2d5aa516d0eb10f8855c5d014322a8f158ec18f2414620d05a3e8b1d0580257528b81e75038f4162a9236248d6191682c12455f1754a2eabed5610414ca8a560058a0b0ca12d627ab0f514057f225ec546559814092e97c1c7a1a9625a84a11dd7b74120f4ca3550c383c2e2b81d0716834f497ba9271042baa111e127a26d741a965e12c7caca1a5294bf44d580e420e45c52713d17c02965b1581)
(br 156
(k 7 13 0x312a864152f1e8190644fe22609174126202974c20915314263f07c78d8325520d9f22a81cc40f028245e2a04c7a581e0c44f563b174c8540b95c4219770597aaf02d28ea1529078d81bc3c7f2bb14f68641554a0cc4173b3315312991d8141e754b49)
(k 9 19 0x1a6a95680aafd91220a8b4aa120dead151fc9c978d371b6cdf8b7b108a4332ead89645198ec482f0be7607943c990482c450aa3c009145413a7122625874ea05daf3128824e4155516602d60082f9009c955aa28825d676261c15225aa45ab0847a63224e4891f2dc08050040ad65534d16252f1414b065ad6189ad666139229d829538c6244153812298f2f54e4b1db0aa41d86b24635e4e3097a61b1519dd06271d876272901d62168a14821509491f4fab3a1941f068f228229dab949669d0b6b13a1e310026229a120a9c778483c5302149dc88620f187dc3225a3c8f6115fa5f6d9e86624079da7a83272f81531919d1d97906ed00882775f004ee6b0cd7a8cc22912c7707e452be0685ebd460ab0e687ad5308ccb3028f4c203a580836438fe41fd03c62efda3d99aef064385ce802bba3c1626350b9d9c8026313854a957d89563350948a129639ec4e13d895e00ce8ec34c49945a04de5b1144e76834a9229c12be0d648319158802990994a0189179c81235826acf45418afa28a2998f28c7a0145427568f22855f7cd8eebc524e0ca05a9a559a3c12008028f0707e1d3d539041a0a41b0c020b9301a1989673917c263130812311e8a809d49ca0c9c308147a2ace8f6b01939af338340d0955092998f0ab1caa17dd975152c5883afc3d69a3d14c62e8649e864c6be910f2a594544c97b15122e97c07152a576130e0212c83049c9398c068255202635f116ad179c852355f15a58107aa503f898c024e404c41a5d2663c316483346614e8bc3903abdec5402976a4768f351b71))))))))

private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000040010040008004000400000000000000000000001, 0x140000405055d5548050100000000000000000000000) :=
(br 164
(k 7 14 0x241fd0138a94c71a82a0953118c65aa1002ab508494c5a5d279e9123d1aab557144982a0d16ae804010b1742e014193d4cf44c03414730073c2d00814355a1f9290309d7a512cd22351fa98f411e28340682954ca06520b41)
(br 88
(k 8 16 0x1a4263f86a0b13534080af53d84cfe4f148c629811443a7b108a49ea612052a101109ecae630cc0813a52ba99f8aa0ce7a0c1e0c8e675013fd4818510781bad0a991a4dec34c84e040ca980a060cb4853ef9e019a542598a26e1707f881efe5bad132814387464527f3521c429907c48a81f02d28124ff904a4a50be5262a5285402160093d4a195382e137f03c5453426488a658f0648f150ee385c4fcd983e0aa614865060f20819383e0f0a8a4ce516a86a012e83226428a8bb15ad4690a82a68921cf68d49a9452148145456138ad44af0267ab48271a36a4b20f032d0a49e2784a1c144641ef6290261cb42d07c640feb0e1eec2b4581d2951078a20f44c384c5465419041eae1e83c8aab1a99e3539864a41f40858e60b678d50641532723)
(k 9 19 0x189fd4a0d0b89f9228b4550c85a3d0b5294c5d008e566533a52b8872718faf01a7ec700accba370de94012a5cd0fc99e7b138841b8e2d1511858461509e4e1559964347b96c541a59ad0bd510f8ea140d0ed6856a611835660b8b010a23a0d1196c238b050540afe52568343a5d2c5165dc70342a0916814b252aa0b4571f98a8c4ea6139c5a619a50581df107e45631290a50e298a4297b05a8f6cf14186696a5040c21d4cd40243bac034a26c3aa6935280c6e350061d16161ec2b46a906965441b832231fc494d07eac70687e5a18c03ea210ac7e8b150533c127f388149cf40d13c06658054c740d49977ac228149c2aa13d550a2b25f029ec32168650e750196e94721685819288a2870fe49d4c37a509c352d1c85d4a08989309ad80cde850a6a20b33c582b760ba678b10c08ce5b3fa8aee24a72c4c65310b6e93f757148c47a0916c12032119fa3f1689f9168169dec408a62c8a51ac58e6337fbbc9f3c8b274b21727234e2597b17c2659310ac170a5f84e092e82e2c465b429fea60c571f8e45a0b1024e29058e6a50415048ff60a87c2c0554d5c843102526290a42c542fba515e8ab01408bca6090ce4c2d412b3fd6817c3479c4bb048295db0c8d030a8b0109d4e5101c8454151594eb4098242aad5319bfc387841cd0a84251208642b420387fe4152a84fed210a8306858c8390b410399)))

private theorem closed0_19 : ClosedState 0 238 (0x200000000000000100000010040008004000400000000000000000000001, 0x141400405055d5548050100000000000040000000000) :=
(br 192
(k 7 14 0x83fa232995c850b19e11c2808465f369a948165f189e85a0115f64e1599687236d0163d852d9c9561d17bf8c9050c4326b32e380b4631c6412a3319ce7853af9199e5980bb44fcb1c3616722719ccac73137e86b00c284b35aacbe2d05c2958d6911c8124e46108c78e093131c622f061e99)
(k 9 23 0x20c5e6216964d6820b82c8c320640a3d0646a3d5b45a985f61b1047a16046b6ae52148a78323f5d409538a56c050b832c2737a149cd3f61042c0ff18a4414ac984166a208bc382efe19482ae1b06c24413900a2f946904a4fe067880c59191e86c3d0280c36122082436195385832874594437127f13045655994872820c4727f38994167a5e82c728227b63a1fd8ef6392f8242cf5c8c46c882462c34e3d042b70498922bd77d391fda6b0f61653638c7b1188663d391fd8c8658f33e5de37f8a5227b05d8e05039086232fa8157c6304f691a6ba76123d4e57244a4093590d194ef7188a6a73c6b01566ae3589d14648048ad6499149c2409198fc264d13426778d0271e8d0087f67da35a29c98633b9e1c5e228e9666b04914ac26fe0e493071d08a3a9385018cf5baf8fd5c26169622a4491139168c8d18d78ab6b1f948270c9f88ce422afa44b400d7c7e32f70f4b4d6168264a9c12ed024d6e2910647aed5398ce40b208dfa1709d7816c700accd635d3b0b69de1736ac4710a9151a04e7f69adee0d61296cf33e442e25b3c52da623f8c51a4689c677f4b192f44e2d064a505640905914fe388fe31bd7b17dee5316b1c63ea1154d2620bb42cee76904625633635622e439fc4ebc46bbc4e7b33d7c654e63a37b58423208b119208eff39f50245acf5fa306b138c919fc561718905660c3c07f85c23328f42f0e4880c056b59a1cb3131acdaa718b0a3c5d9ac0a135749a784103245946217db1d3b))

private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000000010040008004000400000000000000000000001, 0x1141400405055d5548050100000000000040000000000) :=
(br 160
(k 9 19 0xbe0fd98414ba9ca6417d8c43adfaf441189ca99e6d3a71d51652459d5fcbd3f871735797c2b1606018f48a232a6f43f01af55efea7130af95f3b0052f2a4f631179fca9138c46d363eec4d3b8527f8911e2806b8989ac311fdada446389d42acb3f8e54e064c8ee750306e24478a0544153828194ed896239d1d06c162add613a4d02231b572f0e405a989feab4b084163e03397a7023a0e51e6714b347436211181ecb4d21fb0eebfaf39148e85247b6bb8902125a2446a396570ee28290ab643f8a4b44215db3c6ee26b41d0303f078102a6b0c8eb394439c8a0fe89938066209b58d83a0ca4c2e538a83876171f0b432261615e4e4131d481ef98edb6f7cf569063d7a0c8b57c7b075ad4e3b9d39449125316005150cac87e19188f475277e138fcd6075a4c41616854e512290545aa730dfaf41935afc59fd343c0a436af0c9076c7f2ee9c308f44fce168eaeeb429817eead028e83a2f9e1c9fe24066ef3d1246318b5043c0ae0b148a8b6fc3cfe9b1e0a88d123bc767baf11e7a0c57ad15f1ebd7f9d03a6944a643387ab83a7f4580ddc9ac38f11eee1d5dce88f144885e4d0501dcd533f83878c64c8e93caf8a0dfe0d578bc4111baed81ac8f69900c8ad60d03d325a4d5f6f)
(br 156
(k 7 15 0x36c0ad9c337e0547f2131d02e3f5a07f21fb0cc282a2b4d0f03f1441a9cd66dd78543e1c428784c0c152a5070e43e2ce82a1fc8ae67fa24f629498861425847a585fea149ab8a947b99582efcbc4c8504c3703a8a152d430e2ea0d5a49813bf62a1da58e960303c0f03e76a4b2020c954550cdd8853109e2854d475c43b97)
(br 168
(k 9 20 0x3bab54a18db6778125f0802055747317daff487c352cc853b1cb6d62a91245848a5bf68063ffbb459452718ea331244622747f685d51d4d395227359b675cc6b3698c645ba9c322a6d0555e3f61138f5af29d651454b4e2c4607de24c3e531e984646b3d984764e7203f0a174465709eec54e6b77ec5087342301fda888c54e61fd1309c758eeb77e11c2ab807228494c5357df0af7edf3d42413916fd0ae6565e15c54465d057155f368fce401d161402231453685ab09874b1544e229544e2600c9ea60c09938720b43829272295d7a0804af98ecc8b5f88b573d8a57d2287392d825eba4c5441270d914aeb43c2f3482c2a0641cce290322a17020d9a71446228d217e8bc39810f8320b8b6287899e24b418f4a90aabf5d413991ef06150c4be1565878ba090c89818ba45408a4a6228a401628a9d48c066987013429d50ec55917e42431849ac45154633d14849ad7c079e9ac82b35e04d483403db994b7a70143956a982c0e818b1486cf5459e8a9529935854d76c75098299b56ed83c1b3987f207c96c77161df2db8716c0615079cf2d16461d84c0bec0b021b568099cb61092c12230289621cd6d84621132d9d72ccfb8962bb8820caac8245351549e41069af6cd3178fc121c92cab42d6a4454832bec1529789387e2c8247fb5b2f8527273450fbf1d)
(br 178
(k 9 17 0x4b814a4361720852412b9de41350be285d13334278a00ccb0647b124fb13af0a89113628a401ae904535e15f30c452512082a411493ec31194b4820d1ce030d96d489816d4f1854278a2bc4d8b0e62dded8e84e090a922812b8287cb60b4025657063025b1df30465a190d6bead15870a3270bd38126705c135b626d0026637e81d9f225398c625b0aac63daffc545ff938aa013189cda5a1961bb02789004af8a87772ecc55d808e8771197ff761746fdf304b4c556c4c19002630aac595ec0901d260515059380505406eca42909af46102ac4b101bbafe314c4eaf096012b2b8774c48e799cf776699040a89c8b7e5b11417e7de262884d262a8387c64bc2a848642aab80e9114988575d19d89635a2a14f7cc61500a1f33866fd5c41f78c4ce3a5e0657c1502ad64536ac57c55d3af5d862b16361db1741d47dbbce76b0963aad03a3f9a95787ec0c3c0fda1c36864042a2dbadd8358c4ab8e31a1c9c5485bb0de4e895b1d05abb6d98db42a51488afb308554a4b27cd1ec4e170745fd00c89b47b1385cda6397645ffa06614d60395522ad15870b496632b8143e6d43ed82a00644da1793ddf18aa2748ab48514bd76c3f6d30f9d)
(br 174
(br 192
(k 8 16 0xe0b2b99d5a2a01204a70ad904b27f4de725b2aa445417c8b4eb0e8052d070aad8705f20511fa6478be40a72313242a4b578ba6b391c65f065a0851d2d2f00aad59b5a44728b678ab08522bece4126d6343ed8729115432a91ea794e3132a844b43a2cca09188799e4f2598f665b19116870f14aa8a872310ab18d6392a8c432530e4128b7686462551561c503c668b438438c82574ab92529681e29850665a5e761527a1952e6a143a2399)
(k 9 20 0xea8b6e905e6150fcee090a9d59a1f91078c0c1780caa12246bfcc4c4b79a2c8b09eee2812553244fb0fc9d8627b0f4827baf0aa4fb1048b9a85031c65204a64f4838a358a42a550fc9668318992ea0343984523ae29ded8124514a44c27ac19ea0ca9d5e2a293d9c95e5a19e574fc814f6f548a9c54538ab588915418c83d39489475e292df3073ee58aa56d8a16c578c2a848af7b049cc48ec0a8c644d61915cd757bd8c63d310ddace7cc4c6bd398462191c83ffa887a3981429bf4311c9552c25d9896735a08a3ac510abf2d0a3347596570bec5202d8476ef160e87ec460600d4e122c5ec2aaa0a80cf7227a954f5148f5578a6a59f0a2a6b98d5ef6049d9ce98c2312b8aaf6778dfe7219e09b135c8a620e88a627b39af06fd568a98c574537fa7e441ab9ec37fd39041483328c47204a455ae1328a862c263f52fdb15562311cb4cd301afd0a2e9cf0a032faf0e42b9c9bf47a8a57e7231ad0247e19194c58c449c82a65312da90fc84b0bc288c191c8d6394b488d277ad1513404c2d4ab4799c9555a2a1f96dc38781e0eab4ae8566afd1606585de07ec461f91878c0d33b64d0721ea9c526fd0f4ba5bad0f08fdb0f0cf1f98f6376d9574c03429a5168919fb68bd352e286d9486482060a8229780f341fb43ed8060abcf662c3cb6058da1548a5fb61e1fcb64b7c619a2b75acc33b65e170082b6b0c834291585eac2d0b0326817033a87f30e7669806870f76c3dc60687f2d3550efb6338b5ede2a8a4cf3a8c7147a439d4060a8c87f22faf97))
(k 4 9 0xea6342e4e283552239d))))))

private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000000010040008004000100100000000000000000001, 0x140000404055d5548050410010000000000000000000) :=
(br 156
(k 7 14 0xd21241d34023b02c3a0841cd76301d36b46ba6808681e0b108cc9a02c9a021100424ce00b5d989a0e6909a1b01089a6b4ac0f3649a2683848010580c4d1080c024fd08d989a0f222a135e47a951d80a8ed8524b21fce8386203daf528f493c9c8764d1f17)
(br 64
(k 7 14 0x284ce5e8a65d0bec0e3281cba925ead3503c5e56198a621352145e348bc4231916ec766a92461ba594d06a0f4d6aa049625bb1da48e8ae348380e2987d820ffa63ba926a04d08b84a5b852a10949095423b5b8b4a656064124b0649fd35491d0b8889d91409349d119288e0bc247f92397472259d33084960b8515)
(k 9 18 0x1bcee210187f62245f62895e156eab6080806010b096bf0588c24ae82d3404426731868013422977013f0df429a330ca064d198599cac1fa8404766526ba80b112b8d45c0d44602772985852424b19c0c6600878e8be17c8a066907b0822c11826927eb78053469269f8694e80c76ee4195704cc488ed24d2710cc061d7700ae8eee50e96e1b0685cec9a690b0701c0f5d0240c63018c6ca4234b541132bb858a7588ef9c7a090112c065d0b824fc0f00802078068c2923f6ff9c07088921e01094d035ab008842421110cc6a1980f547e160442c5e0306a987e195d5117f6331094c268085aac7e0184576decc6906850a487846020d49653233a8f80e9a5243c02ce9a03e9a1e6f01998771379c7a11a88741d090101e3e510042fd1b29968230d1f818583f350081d2680858ec05b446a3a0d3b998381e184cc1c7e57018c16703809441dc2fd51010782406070b171860f76805240959854951e18bc8f22500a397aaf478041f92fa2889c89a67134072d3196e090387cac0495038842f03b880c5981ccc42473880d7c2103b485a9a2aa54664d2889a474e8cc22724a2a268ecbe034e49403c22515ad981c173a2a5981b6c251f170220705fe3e3300818072685f20f0d4447f22a14c3676c3751dad)))

private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000000010040008014000000100000000000000000001, 0x140000404055d5548050510010000000000000000000) :=
(br 156
(k 8 18 0xc707e4bcae508f4da161f06f17fb4a6d421a87a1dd70be4229a0e058130b2bb043e662911e59368382c0be1350ccc3229ac5735eb89c18454c1d384ae0b1f8754c235a5687c19d687c7e132b5154c8f0547f8e0c8247f660e961989aa6198723f4da681cdad573024598fd5a5e0118472966639b9c1c1699c88ab38b336c181fb0bf52c775120cf4138398d4c049aab457fab422a6298d42c5915ace3d4d1243f6662a361342a0b3ba841cad074eeadab149152c224203842664e8dd4c5717804423fb01609530f88422a9a84420e6a01ca6123f26c18a621418dfa791f8d81bbf6a884d20c424b29b5a2e14c1c5a10d08044d0f9980e218501ca629b9a14439e086847e332989b73134b39c5ab30487c4211ad2b)
(br 154
(k 7 14 0x1085ac21102c66021480409799344e2d5b94ccc27089098801491686c074e7cfbabf4d130b45304adc2c424b02302092386ac6071c5e285cb5912c0e73088d8afb038b4f16308b0826e1137baab4d5f97f0a2ae142c048c092e8260b2ccbaa1d767808465d2988444cf6b002115d20eccd6026749d2c5d08a84ce1ae0d9e11093852cb455412b05907008473c823517)
(br 78
(k 7 14 0xb2dd4d49008534d2d8a402249e5b60166998857c1f092f35b0fa98723621130ccce11108bc11b3059a14d10839581a80884222c9a53a1b07091717d72bb428134ea16ed248c5dbccf39649126149a8e1984c2b1a84c04c25725fd532f95)
(br 70
(k 6 13 0xb32b0e998b6dd4a9dcb21b3885a173b89aa32d8c4bf952c9c54c362f9088b3389cd2d2a112115)
(br 68
(k 7 14 0x19a842f0673aac8a962f95fe016c255711342871131cd6c2a3a5ba84261517530f3130717c5e66608b56cac2b0752d9c17e4cfbabd374dd4b4187fd0ea6ce60e18c8bae1153610394b8f0085f2be9a09c326b53410a7715ca6ce60e37534cc56291b)
(br 84
(k 8 16 0x3e0a8b94201092f60d2201ffa24747bb4cc83089094e272587e9109a098c22a6398a41604cfcc6b31cee8b3038482c075d1c80e21558c46b7a2f91ce45dd11ef4310c774cc572594ca42d319aeb86a0a9985e73070100445847327edba690bf445008126a2a4d959062e411b1242f90bfadd912f484317991cca5588848d226008b6332f2b17e3f310c4724709170d5665e95fac255008a8d9332cc0f220089811d92b19e358f008adc85981da26a13bd2d9228318914d63923ee774757c358248c8e088225f9318048f689142201610d40236518c4270980462c37a920f822423300d7bc84e5523ae46f14eb915dd176f418eb849ff460eb9042336348bc1d17eb9040a8384e977ab6005bcb6691f59)
(k 9 19 0x5f6817954854e63980e021504cae16215fb892c1fc8b20bec8af140aac1fd3bb88eef305f64bcb011307ec74de2c9c556a93797dca1648e9539e59361d14b88aad873071cd2417f82aa75e038246c4b298a4224206c4c527e1d0455b598b42c8396dc407a9bb668232c91c422988f6423715b022215b0b04bf31fec75d6ce2a1e7867111ad99c0ee79619c167715bf0212c9a8a925bda4288b42a0701c02370a84918154b0881c847e2444273a11f9586a010040e163a2c85407011f8842722804d45e1411416c2a92fa480aa58550705a98c129854b696422625a3d465f0840e2a6a12c4c7e020392d7e3bafc5456011b7114c0e1d09342561aa845e1471009967100b9caea86388d6dc53602ff0094e07c85fee3ba730704e07c8f5c26f8be54c46b603cde599606ca6122fd05fa693b83823cb14c0f22095b0b02c0e5b16e0e4da491c165b91cbeb61a94c0fe7962e0bf40b3386a1cd1ebf137161530d9f86b599ccb37e4fe956af5499ad93670c02be63b05640b7909c021d2e8ad2c734d8315f48a98cf5b0b608becd399cf9e5998720708c247e28e847e1f944d45c3f1b852f1ac5a07284a61b03848770ead97c3e158386cfc271498c3a3512d2baa23089084193856840556d22275310807090080ea221c10d9a8b9ba0fd83a150548c1fb379ba20c8c1fd770e8c7b32f1fcaf802073792409eed6cbd640a918b69b3397ca999423f04804489ad84c62d9543781c5f60135156daf82a010f80a89cbd6c3e66b2138b9e40542c240205416aabe17afd99d)))))))

private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000000010040008004000000100000000000000000001, 0x140000404055d5558050510010000000000000000000) :=
(br 64
(k 8 15 0x208a4211f864aa0ca09a8113d1a8b8be25370f542290888c67508445c3d3712c15208441a4a0a8245f26a04f963353286a65150d46e63528445d451c37034565e23528254ab98613503a4a95bcecf31eb44b2299b6942a0ab8839f99242fd511e8813706eee3507f5447a237147132a4925f1286e552991c15951eb8825170b44a038b4535f2a77aa178af429eb7b54351e85d44111592c11af4a948231aab5be967429027962ca6b984447064691189b44760e29089ce450322129f39148ee23097496592086406867744fdaf442e651d11451d34d4339d4901c32116891c1941ccc550c964514735bb151d)
(br 70
(k 8 16 0x818d49a008cc0e3b1a8be9a5a0c4729a3347a9ad54ea5404eafe0f4d6911c9c5e53a189b4122117c9d4dc33618847f1c8948260a9482e76f0f4528e9ac605fa1637618521906f9b2b6628b9c1c0080ca4323d1ec72911f80ee717c8444a8e9a9d150040e13dfc448205904220886dfcecac01938fc0711c540108bf8ecf436c110bf43083eda94bf608e1a381a884d048fcc42a030554a528483997129b40d1c82362e1bcdc191943f236864a28e369fca4cc7f1b4e68b07c80eca7e0c81fe039157c442f9b51c5c32998fc2e19808aa0dc1a173303e5aa03c13bbf94c2219859d832651486d2f81c3f3ba1f86e0b1abc9641f97f0a82a25474d1d)
(br 78
(k 9 18 0x3a671d8448d937843b27f4960367010043b308559c5120bb9b8773600536676f110ec2794a26a101cd89fc206d3ca101cd85f29a2893d566a0b80c9a156701036a241269bcdc0a808d4457fa0f4aa528d9d9a45287a925f0242fb4707a1b0d1594a320b8ad1cdd1d27eb7a68195f158342e350c2de1d4d019f849479454a4fd3b9083800899b99c0e111a8421ad506a1a891184cee8e379e4267705c3fb009d9e87e008986e2e07eb1bc195588430404ccfcec0113428e823333381d4a3f268131180844f4198c845566c530199c7e1f99c6a3a523e0f81a0e6705602963b99d374a370563503809f844304ae1d334a87c6a029b132acae3f0fd041955148180e370440ea53b4283e2977339082acd70d4a29a9434be170046e560080c6e2b338442ef26e8eb7a6d9822771f8ab6e9946e0181cca379b3319a3a13211a81a7e3381c6e35098753464018345615a6afcc12301004446a520233602770046f3b299dc1c07f47402776708d0a1d351b6d)
(br 84
(k 8 15 0x5ea513fe1a410039b19551e8395997a946c731786fb3d20846523588c73755287d4413e44f611ef099c2f39839b46d1c4102d36726d3440601b30026a3d058dc7c2d38536e6ce29404d2370d4028e0e3484e1980b0f9cab199a51d9427f97fec34b80ce6049ad22922ebb47a55250fc4a8e2a39a94829b1fc531980512e67a0222fdb99a51c693d208d8b86e0704d94818cc046e0b038f24734a150282e65600405e08c94a0708a080e352d18c1b52476324173799b23867e8852401473d01a293980a2419008a444160082d054401038a918a239818b44919866362311f2cb688cc6b36018d403dd81070226a08cd46e03cb5b94f843303858510bec6a89731cdb453198d6cc448db747e9b07670e4c61fdc9646e0186a220b797f1d6f)
(br 89
(k 7 13 0x1a1417eacce6d1d54e874b70b37184331d80c1d37088c9047a0e1badc520b088f8a1070880c8ece1b91c3e67038ac2e03868a46702c8d2a07410f4a24520812532787c444f228dc2269670474a11350663a11138f46a41073b6f)
(br 139
(k 7 11 0x75294c160125c0e03b781865232989e013b3d01d36a11e94c6e351f88e338d4115303a885a08760d0893a791b8460cc71f81cf41e8346f120341c726d03470ecd4671a844023f411b)
(k 9 23 0x4c33018c474ae0468e1d1989a8a6c7a0c8f4d2de12cfe5d4ad99940e0c9dc2b258f83e0d048e4940c88c7d42da1b0df24b9b465421b07446aa1479e326550a0e566ccc651982fdab12cd50727a9447363d0f41e93c07366d5989faaf21dc9e0e6d5fa38d872b3638f43613c661b0bf5dd968ea203e073305f21f88f04ef3601c5fa8bab19174f4b335b0c6c741b5281cca07ca0898a10f945bc5e072274919208f59675904a23d9513009168f9984c331b209581f0313f403e4a23d1fb941c522fd02315c480ccdbc1b098a6f43309866131b1584fc10483bf82b118463212aa95fa9d33039491920892afd1e898be06ee3a760207c7e696f01fb17cdafc039b51c3a6093c5e1d4b1b209454a266a328ee3f609062b068481a517f32a94ccc114994d22b5094c1a350a412448257c2941958520d15b28d4cced9c950675536a5095b3e14d97a2c070f80736350d8e80f91d8070fa3a2c0c7a2285604561ca5c2abf23037161180c1f2c31d7726d7ec12e9fd4a038647aee339dc5e61229d82f90df6574de08187f589658e0e395983c8c46412fe5b99d85b46cccdc511e8a23d0eb787e09558cc0a9aa2f65a17ad3606071900e0d03528ec52a23d2840e560cc06bf131b0f4529b2306de67f65a2c2f88c64523d42b2cec563a0f72c3617e85e06754714206a5038747a130da08085a1f7095c098ca8404a66a018191e8080c4c0d894ec74d62b064cf131a8a81a0cc3464566b0a944a63d7f37033190d868ac2b069046a76ce160e81ca60648c0c6a1511)))))))

private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000000110040008004000010000000000000000000001, 0x140000004055d5548050404100000000000000000000) :=
(br 92
(k 6 11 0x52dab804014425ba375099644a3e44a742e9a6253a3a0284ce22a02af5d46c293492c720f8afa40d09077710a896244c2d9383d22250042526130b55)
(br 78
(k 8 15 0x18040937f4e4a6147ac46a110949b47a1e9458c2ad8247c81f2355105014840e3bc1402390e4da8ff4781c2a194d144a34f9084d2660ab535bfa9e0682c2a3149996151301eae6d189a4b6de4f184ba1e83426150ca79a53554279a414091f826250fd80825098281c5407008581881c2e6f9015680fd228802e93956a3c0f9a1a844af860b84db5346c052d8df21281804260380e0351058a49e0690a25bd3e224f4c26d0698251068080d34af851f)
(br 160
(k 8 16 0xd43934c9a7c267b308d37a779ec7e138f14c26a127ca8511bce9a5422a8dd2b0209ea20a3f4b17fe691b098a82909a586c14313a32eed8322426b203a849ebf5e04caaee052783f602094b62d87d453e0a06c94fc25288b67303eb61b513bb7a7c2c370343aad1f2790818de9f0959613150625112b7a7c0c370123184724512d4c190b0e51e17110a40b3725d84019ba3f4b23e488c426088542631bd49aa8461d164de1e8ee0ab53c03fc3f2e1ceba3c0287e5d1ea202eada6013507f2ed6360f4a20a539ace40137278a7ab098f4a735804e46c2784dcc023e5f254d)
(k 9 19 0x204a63f2680a6d030f4a2c61180ae228d88947a024423d2598d455a5701a29b80751148e2289281c9c37da8c4a3d6301402650a442654508d8c7a5604d153a8fd1f0021205268c40f0e8947a2609c4c622915a280a190aca47ac6aa028122e1ea694c0f1a87a0200818690540b04161f2b9180f1a8042eb20e1b4141e69008ac7e3109a5938a72589d4612171755c520a414ad146c31128340291d88c30e8981a0a4e1df464b051883a26008da28ba2e04b04ba29214f164e220c84010b1d5357c51a783c6e2ca9c7ca71b17003008247d1e9a0505c0a4f0700c0e050b8583e070f53c84ac44712c8040503b6c9d3d0c9341ebed306cde0281893c3d30f92e252c9b401228580fc459310dc9e024140c3ebe461675c4f49b697d220f9b404ebde929ac073f01222160940da64212ea2092f80b4c14ac6d24c019280425743488446a23d13c3e891a83c7a0a0483c7a7346348029ff43f469a3f28c6a163628c9c7e29c9e38b8c625d34ee5b510589aae2d8747c1f55074329e074169a771b13610e4008740c11351181aa1089c98d44110ca3989130b894b151829b89a4994865542588ca62feda8865c4478ca2717444140e1356a8884329e3781c0c2b1516f054781d3419388940a7e0b81405128342e07510b24c514d131b1508446130060453088042c1957018be1ead0d3854088e4c52135082e1d5688c0c3780c7404045cc2c0a0109ac8f8032b2982e2b0e88c3e131b804146988804f4524a054ca4a17149b4291eab4ae42134f95))))

private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000000010040008004000010000000000000000000001, 0x140001405055d5548050504100000000000000000000) :=
(br 156
(k 8 16 0x152653108fd424d04c3c0529a84f409c58c80f098499e831904c9a293d04d265a57a740a96c231ac816713683c06a4c32f20f4d1ac1ea601631071a8c8540a1d597aa452116642056b4b37284591140d0c9b8448bad0e475e5340fd18da098be7546d6321024722e0351a15e94a82a78793707665120f0de020f099d5167e4ca2c7a1ea9c2a0f270f41e134cb58c738bc86828da510e8247e07008f4150ea14028b290783a261607c0a6f12e622945b999c3d13b18fc5e8f65cc272f21fe43d346c1b4a83d42458f5422b4c9aa152b81f0d1a938ac6c140d2981271034a1d5a9831a87503868540d131b0b354d5291e9e41e2bc1aa113bc9641e26079ab3a590985a58b231c62390d1b4c63230a8c246f4b8c4ede4e30f4d55)
(br 76
(k 8 13 0xdcae1b8344c420bfc740e084a22337358b64c3dc22f26f4d0da126b214f3d0b4a2028fce4019e5bc6e1611412052aa10243b6a2f89e128d369bd340e83a0eaa570b0a28d046cd7d0208a7908fc64098ae5d2504c9e120484485427a04c9a6710e097422323e0984a22028e226ba1340abada1722ca2574981c621903a7a195d3f068eeb50e8027e0e89426794d04c148b1584c790ea6aa84805271346a0d038ea2c0604c747a0d510b1b)
(br 160
(k 9 18 0x99da441a06a2f043fcb48d645a242a52c106828292f8281a19189db7826008a4a2f607ed1613108c85a453188b4b14aad84fc553186434028b56a030cd780746590654eaa00cb21fd5eaa4a49c7c130aa442e0a95c1a6f45e082a0b84def1c1d0442a324506908143922b59b85a1d02a27105ad16520a1aca47a19214f00c461ec16e2458543c3a2615fe0aaa516520b6b0aaa7270d0500f1302806be0c31054345c2bc5a4c52030285c14e883c04fc6c29c72bd2fe9844b2de37008ca370893c03360285f3b0d29a8422351183f030a8d4163a02c0a3b40e2cb47e3e20a7806a3188443e4f21292cc16b1c4e571a82854230b295500c2e13037db975446158b156d4147e011b0dc9ea906e4fd373395969d0113a4e0d1684554f4946f0e546823d54b655e07b455f1e5904ad3348a88c556980c022339ab5165f0f0682355929a5760f114dc251f9646c9e3b7a5d894af900c2ae91ac46eacda3974d)
(br 70
(k 7 15 0x3a8947e4d05a414d0d0ab030a87d127505f2c706e06152572c29086d160c42a4a5901b39818549775347421068fc1290a4c0e3f152b0f4d30780c3d4d090f4fc2a02a3a0f4d348d8b82e14ee8ea5967d976cb0a62f5489268f4ea0184b031f00c6e2ffbd1d5b)
(br 162
(k 8 16 0x4e2d762f88c263201426a6b53d0267a0b47ea69302ab884730193d182a7a84c13190a8e83c190994ca23d04c1c8a4220c4632ae6e00b6cba2100446a16f1b89c94008c8fc22311594883319ba08f65d048321d1291422032b9b81e3eb2578a40380c563a23098480902949bc6e5b0987454790188c2a131902414849945414e081584c62504c82290a96bd81d0f859092b0b0a81f230a8280e5703c7c4c9d5451004ea074585c9cae1d0451aa8952ae1f159482856150446a890a8c95c1d6d456127a41214f)
(br 164
(k 9 20 0x618765d0b594021a16c9aca560b6764d511d04e6d2bfc9d0740de4ce0a4d059180a420fd4446054588405570b42a05008ea982d0a95c6221f7114480d0e8088c408499444008e83446c611b242a012d3519401019e49d4201a0a21030880503009a497163a89284ac7c613882a0d27368be0d3241ad6f25d9740913ec766b3dbcb3534b56087c853c0083442124b2b9ac010b422a6216f072c6110463a4d2b8a40d5fc8d58b66a750ae2023e1c85c3a2e82e6b794d044853cf40d5082ff2b845264f2732897790ea683b118ba2d1ab6828562325cdef2152d4ae6f1d4d31c5a15498746a2b118594aa86e291f81a2be546396f27088bb36e8af4d735ad416b201bc9685f29089b4729e82023edad66a2812311f21a01834d709a745829a403076151616028445a4f08c57133482c093f0fc5c04f48b1ec529d3f3130c563d15c1a18656e6b5459487b6137ec7662f21e965ba1d8c406290a9c87a7e3a9a14e39299026b23051a938445a82098160d09b685d2b1ac1feb106855342d41551b)
(br 87
(k 8 16 0xf3a8c43a9a130680a03f6c212aa0741e130916a2992b120b1cc2d658985465309826313098c1f31a68a7794ec08493804938a704a21d0b0a9d33c84914ae2d15d661d6b0698eb3309053a4f06279621207905664e2e102512b94f56bc07938343d5777037692b836bdca238b0e81e5393c4c1d319587b148752f4e2a15c9c34290690a3a034ecd2130ac581a150568c1539570564e0d0ac0b5828350180424762301ee513018a62c2c0a8c47a191682a196139016e4835e4620283f968d3a4e0a8c41ad67ee20781f20fa042e2b09e521a0a0380c2e010b1c5ca231306179976e839791d4d6d)
(k 9 21 0x1ed4e790198c320c8eb338640fd1d24c1e3521f502a9ec41a1209984761107abe7b0684857130e81454e48a04c9f90932846443d60854320a9c9b41a6241054ae451e86482d60688c06d7c5875854582a048b59422048b4d5bc09369b83362160461e3d2d4ae8b1d06af8910583c09bb2315835b40d0a85f138a878f4562ff1b828090aa6c824e190df6f60d0e80a3d0e834dc4c1d12667018e95c64456b068f6049e65cda1d024be3b0365dd5bd355458a0c247a0d0c8020f00446130181eae29069c81f627380c030fe802524ee231994051cc260084cf4063a028aca413148f484241184ce4623201b4c0368862b311b451e03dd71270f58e0ac142719188f5c4525ac2098bf82113180a133d0f6726d19069b8be830892c014980c622b29074f4c71394c11932e8461657148c8521a0a5840a4241411c59144dc4b5541e83424132d14ac8f806cbb4de40d0e8544c024eef2db06854ca41290504c0142426db1db1074f2c204de49c6d83f63a02a6de6442eb20335e01792ca5c5f035baf29a0752c1d168f8ac15b4091fe472353d95c1a1d0d60d0ab04f2521305710a236a581b6a369ac1527a701ada270aaa94ce9626b3889c6d038da079b2b8227a1ff5608e2821ac2abe2b05214f))))))))

private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000000010040008004000000010000000000000000001, 0x140000004055d5548050410100000000000000000000) :=
(br 150
(k 8 17 0x4fa344472710989f35278e4260d075280a6f3a82cb625de6d43a319fc564f874144c027a3a93e0513068046f00846211f84cf69aa5415102caa410f4aad2b50d5e679b89a56a3aa50451aa311b720fc9072eaa0ea0a6866134446e62028fc264d419f1b0b35d5a898fe751b9cc229a16a6607c4cdd353e25ce2263dcf8ccd413a5db447343acb946518cd25e4d19f6db786e210581d3e65348e6490d422d18d2da689285b51d19016311cda8eb4a5b9d112bed9114ca0a15505690fe8aeee3f5fb8a74715b1280a0db4ad446332dd28be251a87a0a07cafc250b8d40b1a0f4156c66004bc4ce41b1ab94e5235ab34b6130b04eaa66b640479171447ea1357f43)
(br 60
(k 8 17 0xea4f1bbc9bc3c844de1d4938cf9e81f01c1f2125bef2123f4d1bc124d1b8bc7e16054221206e2fc3036109a129e4232388c3268189a5e17f86b033700c2e9e38d2cd806591b8c84d031a8bce2e50bfc9e26ba8dd45043527c8c7705a97742500c9ff068846e93104d534059fa30038696174d40237cd5d526028fc92010aa933be575569a00b68180a4f1a82e7f347ba9534050592402008be4820fcda3241d16d81b7817c819c4022149806b503f40272a7c05033481fbba224f858e8356d0581c6e3f029c6746c3d179d2510dd044606498d43f6aa55b)
(br 84
(k 9 15 0x1088c0249750d746609083475dd28d262724bf88a3324c446e0368cea039af21984c210281a6b68c69b9bc4981ceb1a131b42ef29e3a5b2942218cbf1a0e5b074e4fe165729f5fb7a4c5f04d64f2d1039372c8980dcc74bc0936a4c19846e40cb68d16e0b328e89aa8220303a6a6724844063752bca78c1976e9374a0306e1133f5842332a84d6f3603791f19174b6050aff258e9bc1a2368e0822013c858b600fd13049b9945f61b85839372d87ccb820f93e9439111951021976e8eb4a321ff416bf069ba26dd55aaba31ff9563d2e8440881b794ab72e804220887e68cc49702c2227297752427d3b6809a37f197901c0a13f63f9111640a8d08df80a1ffafc2203f222bf79dd06a33190b1d00cda09f6c20183fc970898c7a4a6d17a39976c84e0d27dbfbca3402f39151a0300c6a75111d551b00d42354981caa0e8060e978de6c21018dc9e79510c86c44089780a6d32a79360e0658cdf04790186ade1a8d8dc2c1b4484cd25ba541)
(br 86
(k 7 14 0x810f8fc162371249bc1f7093d3e1104cd26d2100543714e8952e6d56aa8d8009bc6da5442189924de5f924dabd1b4105913002551319a19bda413249a4876a8910cca353f04d7ecd21190dc028f8cc2686b55b)
(br 90
(k 8 14 0x13613c9c6c6f0d93d4421868dce407cafcea2181e08f407c80f93a8d4f68d0f66a034d8fe50c7aaa116de43031e8ea65028f67c02a1c6998e9509540d7e9f3a9beab288d8ae6e2f0b1bc0f889a4ee711866a1aa48fe50ce604a7111430322237d9398e160889dc6fca6d0eeb5252f9b46e0a063693ccfb398ddd4841e8281935029950242014e405015942441028897ad8190395)
(br 78
(k 8 15 0xde8d02207031ae250d2e3790c2210c0c1cb632089e4de971b2b411bf9d044da350440613432fc059c84635be7c010fc49212cc4e7c1300d129d46ca84e0b552a4aa9524b94ea12899a8a921058881d0c218dc0e724fa6c86370b27c45043d0db5e0609a18440e0764cda07218586a3713c0622432119044eae5044351982db433bf9f0944c092e8fc3f0fe8c2bca41f31bcd)
(br 140
(k 8 17 0x6c1d267739b2c3898c0a1b8f4a29319cae680e25ef87c711b1d2f17c26024ca25b18544c2135af92ab66e096265f319b8447c9e26c420a0982c0a453727a0863131982c2205208d819d20147e33c307ae5051346978390d979a42e979a6547a01424baca348624222479a8fe50c16abdc41b8c99482050301a8457f20b716904c0a3e866fd916e747774a4c6a3337c228f16526ee0d466093b8decb49d2335b89)
(br 48
(k 7 12 0xd901442337714295248f4360a2f998ee7f08909784a59549fc550d8fc42e28d0ff21286d5c42ee02a4c6a21014bc4a03e5547f08c6ecb4802886a5fc029287ee93b8f9c89621110d211129dc024e411f8d86a012aa1fa10500aee5f3f71bf07c3307caa0a7265194c2152296417c854ca0662a63389787d667424ba115b)
(br 92
(k 9 18 0x12c260150815c45fdb7c72fe028fe6603f52c1a845c6047f2199d6013281fa26e51947411007c8283826caa1e92bad8180546a770d7e30dd32a311e8cc6a26258f40ad22046a260043235133880dfc325a2b379718329226a90900c45641ab880a499df0dca0624d7b86337287b7f9ad90d4ce170184405338d42217411e9c9286a22a6c56350504cca66408cbb235695500c055d04c551282a34cb62b70df635108880a7109895656cbc253f87e5972955563302201ad0cc7402978baae3b8ee19281c0cd2756f0cc19f58144c055b55902ab0981c7410d49243f250ccba01030c4ca408ac7e3d25809564b1e82817d999a8984a211f8059b15a4c3fa1198d435713289df80a330cdbca91d0043519e18744f94310c81cca01996c56e02a4c441e828d5656cbc7c0fa0dfcba0b19c6cb3a6ca2721f3f2fc3a12042123f13898540bfc4c7f28d38cbc4a9d23404898388a3300ba89554820a469d4420d0a81c3903989045cd91780c820486485260b1104420df875d226024225d10b88157f0c4c2112e885c4078dd969351b)
(k 8 14 0x6c3d093f8710e8dbc8127f951fc3e77210fe711b0f475258fdfce23e051748764198d46c560510b980020b1ba58e8c8ac330a9ec9832a120a0402d2ce26507f5023226e0504741c611b87f25854dcca3205a0909be3f028846a035ac932105a8904410737e0b2a904d4eb748281fd07008e8d9780e8dccb5e0e9941c671d60e9b3724d94cc7e054fe3aad24d94844b1095d3610a88584e1b9443e4f3690888c826092e8dc0e113a4e6e556896131bab41b9a4682602111d045bc640244c1c01ad0882d5403fa3aba0b0881c2e056d1b13c220c44a27111c89e96178dc9f573604a225e4f1c9b60bab25a88166f8e51f6e31b4103))))))))))

private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000000010040008004000004000000000000000000001, 0x140000004055d5548050410110000000000000000000) :=
(br 70
(k 7 16 0x52c91c8fc0c0701a6802c426a8e074d018dd6c1d82cd4ce01428fc2f5b0540c6e23886760301b21bf9a994352d018dcbf69a009c476031ba08682f3f4282c660be7f434d9d83e0d824440e8e299ba69581f834ec16c665e1f2fd83e568e860ccbc3e0b01a88391997ec564114e5fb15806728e362e1d63e071b894011982a721f09e7fd071b13c520a8c84482de8e5b89)
(br 64
(k 9 20 0x37585dcd89a2e54332a88ae20f88c1ff0a834b2ce035bd420fdc4761fd499a23b228f866166a0c8544a3111022ce0707fc06b1d241ff1299c06b22e09a857b0307e5763b3882817f8bd0ae203954300c6a014bc6e3fd8e2b51599caa2f0345ca88b05142b20e110ecca1322aa82e6a26a4c96130185a1a08178571d826a67018441a844ce5e05011c4d3bac2ff019d41422538b8460333845947c338fa58f60182217610179c7c2c3aa85ec6a671dc4e253299cb21617994e2a1070ac45550d1c030270b45e880a8eb5231be75208d405508599dbd54431ec14ce029a4ce563e5233844ee7507fc0e3880e541da180c6e02564038550d946eea111903fae90942659329789a63299b81c0d5742fcb254f8dc440fe81c6e1a8dc0e6317068440fc8140e563e8e00c563e520194c0e4711c2b1ab79286925a187fc6e82a2028ceee951a82f0532b783ff07caa950507fe6b06519a2de153288877230b0a4aa2f35c7fb23aee549601c0abb2f2a998ab230b599d)
(br 68
(k 6 11 0x1a2b0a41a16208cc1b0a80a5733bb8bc2dbc773440207e8de82951dc02d20a1dc1ccc2fd8337700958de01150b85a183092c463e07e8941f79494d)
(br 144
(k 8 17 0x8c104320d0b0b8cddc17bd16a7716eb5412a918299c050148c563ef2029d655bc1ffb5406eb28869a95c88251af128089a742fa25dc1a814fc5c0307f48c12cca53098156a1177bf0c232254a858f8323135914394e8166f0ba16f404173c815fc11028a60541250825fc8281218d189405c46c1d47c96812b8080906ce91414131199456163b994cd54208281c3e112f4302a86dd43e497915b785c2727904ee269d6d0aa310d5fc220b9284a2344b98aa1688b6bc8d61385c27465f0d2562309929840992aa856137f014d)
(br 84
(k 8 19 0x10a29891040f868c85d4f29750e74ff8449c27868c80586c644d543d8d93d07345d2f88c1fab0368a0555b481485818866ac347c34f3914521ff11ba859098ffe25250c5103827949443456231f0cc1f75371750c39d5ca28155f082e130b0ac7c6d1c230a85c410a4b71ab2d6ae9758bc0aba02c52ba1493eacbf61a6881c8c0b88f45cc43188a4552401028a6ae27a846a3308c6a330b834e544322b8271b244579c56230701c3613d756e071381fae7409a43451219840e692b0bc8c7c070dc8c5e168e2c9c2330d3845c8203e6d2fdb2d5656220bc7c169b3703065074303464822930419abf0aac3e1947d0c151914a380a292183e0736956e68e8523896f)
(k 9 17 0x2982ff1bb4ad47117eea5f95c453a93988719b4179082ab69471b2540f93fac340d9549e1f7913e54957f1e5249c328f81c168e32348820d75511d4aa49086242144904a6e207c643ff0161f1928d78940102f337f4198c64aa6e0506e05510d88d05e4199a45917df9062465c48054400e2fd1f5ac482c07eb0dc02a2328eee00360a072b7107ea15a41b55dfcd812da41fae2130b036ab1305afc7c304140284c1fb36022f04c451b5a83892221fb3865228287f1194c044c237e0b814cc098340a36331561371235aa140ab3f456d216ee0a8662841466bf127f42b781b60828ea7700aee263e33066b542b483334eca15bc3e0e12b38de19ad704771f2d50a2334ba84c2d1d0c129183426371be429086191f428825e27c7c5e4a6f915482260c9b83f0510bac2e1184c6e4a3620864171b6d0b094da55a6cdc4267330c29519828446e5a8a1209fece6461512e461495888e61132b38826e00aee730b19ccc413737c9284241198a48e149585c0587c8c662b1b6d6f03))))))

private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000000050040008004000000000000000000000000001, 0x140000004055d5548050414110000000000000000000) :=
(br 64
(k 8 16 0x32714996e565e7315c321d0c433363b9bc85240152cbdac3d160bd2282958d46316a8826330fc152cbc4b752744b3ffb38d3715c89405495d0cc46119a5646901434261711ba85827af4f85c2505d1aee5e72866c82d5709fe371d19eb286820c4cff3f36964be6b0f10c1eaa1048608a5dea886f068754c43234de371d06858920f03b181883d25b444652e9a208742601ceee526a144e630894d241ad3ea6332b2f0f04e11490492f53599db5)
(br 92
(k 9 20 0x1c961fc1f298e66de49fa579147f510580e0bbb8b01e09b24c6eda61398506b11883cd6176f5ba7e920fc64f21f85f2270c8be6cd6fe9a0781c16655fbb8013587e881fd73917653a1585c66e30a4d22085e25242608a6202835ad62d3490075d05b3c4ee404010836b188098d26757c299a472264a0b32b010e8d41ed22fdf87f0f7771623011307fbb0bc4d526514938ae329b2020f9b0012d773f83d9c3f83cbad2a20089b5a7c1402bb84c940e83d2c36130041e13230b0a1208299c52077721710147b2a8f8ee7500ce84e0d0c83f9ee2029dd9d6603a1eee132ed7202fe139241e190e88d6a2501e3f2f80a6858011a8157c4a008cd34a45f1dc0d1184c04955213879cc68531b2b8d4353314c4c130706a5e1300ae57c5e82acc3fde09d7a57055987c15836a5fe0c29188208296c684c1e3f8a5ae442e06404a9099697dbe139dc025f3a906feb34b17c329f070b59)
(k 9 22 0x44966333e087c5e1495944141d3302db4e3130ba0b130c60e05cd994223a851915d8661cfdb9a6bf14c220a62963732f8351913b6a4c290896733681472d61e750644901a3225970c4aa497f05fa1f60a241775428d820a8b04bdd2751360b13289983fc976253f939744c92379a08435422312e4fe9cc8c2eeadef21f884ca3f975ce321c9743f45311066d2f8525e9b77cbe9232460c4fc465f2b0b849450088c1f91fcadac3c070665231045e5d410bc96592231b45d08b98492fa99742221073f8c86d191f988dc125a25e372c97d2dac3c7414b988cb2410b24e29844645f3d9284a7b2fabca7441907e62ed01cfe1119105dba6297306564495f0f186322497c5336031a9a12434560682d19288a6344a4102e1d755fbcb78a61187edd4b8d944824baef9c272ba2bc89b6d3a678e4520098cc424964260987f4bfadb03b64db3e1199cae51035678fa9b182689338cd2c2236908165d08838c99209809b4114030a922f4b004e5ac3c5fa15e51a9d0042f0b33800a4b68e4cc0e8d0f1b4d2896f8bb5177962f008498a42e7c330a8914c2224e1524840119b5862248c802d69f17d3e174497821cb1ae1496db6a8b77)))

private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000000010040008004000001000000000000000000001, 0x140014445055d5548050414150410000000000000000) :=
(br 184
(k 8 17 0x4900c9e370a5ec247e288a5ac4f25034640cab8a46c0cbde68ab1991544234f195ca333a99c75531a45652158451a0d749d446a23e148ba7a28a043e293de89c96e0b1a4ac120e3481306b48f93c1ee0ba4bc642b82ca2311e4ea3146d18a584290983fc1f2b234563a9fd88da39120d1d84f01835746a035d4356709084062b1103446a6018ac1a230b024228901834e45d18606531709f22b81aa22e0881e25cc666900b4602048449e1a93cbf65e47814a6332b1b470052b068f82c79630028e094f09e238d670894892591296225ed4681a298029ee617ed060b2b944bc318447c161793c1cac2e8f81d020b23473d0a44f230c3ae630881d0641818ecac1aaa398b21b01d8c6e1a2f196f)
(br 44
(k 9 18 0x234051ca28725a1115d8233058c12ba2ccaa704b187e4716add14223ace338560b60a59745a4988f088f2fc69e4270caccd81211229b9c6d30b5ceab33c69e4048448c562709ac84e1108c5a8b10ae635cc7c1685c231a2b2c99c112a635cc6c0d5c966396103d366e0bd0c19582092f42918ac3c39219d8f93c2fec16860244e69428f87ac82e23253049e0dfc41a292186c2e04b3b84e4d7057afe20d33cafbb90354609693a8f8160d7084c9601f722b0896e7b2e8941a2bd727e85fa0ac46f6d2751f590bc860d1588d86113aafa39821d8fef47b5f0629b1284c5f17c647e25068f9ce451f8df6ab4b2f2a44a368609a38230985fa8ecd026d20ac903e1ff54c225e0b8da18bf66735917c2e898b8d010ec2e0d238e503cb42f908a193c7a088ec8a4f1701e86831d9588e1a3e18c3ab219a3cee6c2f91c44363316858b72fd83bc228e3b2f3493c7c821df095834650ac3c7646020d446171b85a310bd7bc804792c8ac391d4783e0bcd4707b98f20d0b89fe1d002120595c0d738fac81abe8eea5c85abe3190c9e1c96c79063f1db64475f75023a98edc83a07a3c7b9862b714c52c62dd1d3c39a390c462f0c8888e190f598d6f)
(br 16
(k 9 19 0x36737293d2446030c2a3068fc61069c85715b0806aa135f02e135709fe4e0d8d2f430564e032299c190199c09d300ba72289c6aa813918cc52032d14c42633f0f71a291905292121480c4946826321698e9cf2f6178428b2b8a426d23490fac10a4bc93f5842f3380da619048292d04452331aaa3e68ae4ae31358d71a6e538e469e72051431170440256008adac17448e72282c4d1316438d1b0f17fa6ff88c490183794398c4071a008d4eb0f3ac69398ef4584331a8d93d24494327f8898d1e5961587a3417b0852351b27e82b06e89e4040117a7a490cdf21a2008fa6c16928d37fc465e1ff9a2e6eade4d82c22c10245a110b412c6ce358451a31450e7165f4d9e40c16b4e3c2f5cd1ea61105c6aecf2aa358f63147c69e4dc0ed24063993f79c0517d54365ab705a116700e6782850b05a095f2b0cb038d2484fec780cea794f816f1d122a61d48cc203113be9c551e8a40711e07490ce35bcc434178043c07fb0cca45589026291493a8278f8753692520f81d1152c3c265e0e84c023686030907d4e5d059cc1b2e9980e84c1ec425663200a8a010f2781a13030badf0d93c144b2293e8d244b098261967a9c2c0505a6ca634018d93e05ad648d089249e031ca368d1e97866350193fc59431ce02968455c674d90e041486c82926a0b1d0148f47cf2560d6f09a2c2b4d99c1a868d0125)
(br 198
(br 164
(k 7 13 0xd542434724adc04544860897ed1c08b38e82c56370320c6a1a9c80656232d144036714456e91a88c7c473c9ca786255218861a1705e9b03f4d20b431305c6a1785c2669433b2049e47f954313cbd9c88b178980c0fd8d01)
(k 9 18 0x13916c4070c8c4011ab58d68a088de0f3d85c35413260c9c016b22d18d87b6f86401159f802a7172722846136b11e1f229f98b08317b0e8a4a73c857010245c521d1ba304e1f090f45c4d81c361f0f136139102209c8d41700bcb7a788a310c9e4008cabc8a0cb583201845ae1e0c809c8ae26116c4c409804ffe7b1f6103b1613372782d04879e401bc8342183c32ae2906dc8081f1e69e8aaaf8030b4188479399b8ce072f81470974f2e65f1f6117d1eaa51a3c052b3484c551c80c26f23628d1e0647a7816392ebc8068f5f28c4f228c4ca831f0589ef203af97ec1b1b8c262b90dc8f249841d7c478b97d72794f1d0734797e043e9e462781c1602af9e46502844035f09de5063e56de8e1ac1fec703da6475dd3886030d00cbe0f0044c37e924323506b4426c469bc9ecbeb12488e4e17d1dad845f03e0f99d761e8e0084e044909e484988557b068064930938d6453d48261490aa125f138374ebc6f4783092a32e8444930915761e8e08ec2deaf2280c8f3caed8f4e4e768be62d153d88861a2eb2168442e17818320985c9c8e11a2dce131f6100347171b00e2d1301aa87eed4784f4e3123876aa3a1d984461709a3c8a6e17f5a23f3455e76238c63c475f2482239819866b06238470fb08740451c0c6a361ea7a49463f5f170be9e2f088b427a9d1c5c17f7648e7310c191b78a7270a627725f148326b85c6c0e23f44e5f14b08260d1ad7d550c041793c741e0106803470083426be29c3130a9dbd1c020d17598d))
(k 8 16 0x17865492f90d1c09fa6947978df6896111d62911c9b81617e88e02049b8ca3eaf551a62c2f80a6c473056619d749abc6fc826473ff8fb09468b114ac39130ac26738f548da48781095dcfa2e603f4bc12a48ed1e5f3048f1d97a19186251068b41203d67ae4780bae07089ae11a31f0c482111b27a495b78e6699b86c1311886a601c5a658fc10fc8e163988978c3cd125864d986cee712233350c10b981b78ae27608bea74721808891f8642e1e0d8b8d093964305c7a0d0f8ac2b6f0c66714e8e7b090c83f44923b78144717e8781a09ffc61213432f0ac2b2bb35bdcd640b42b2c5573012930c9780d86733702c85165a24317e87846c36892512e5cb092470f73214564714566110782536b25f036f1d)))))

private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000000010040008004000001000000000000000000001, 0x140004445055d5548050414150410000000000000000) :=
(br 156
(k 9 18 0x10a4c01c16911636bf03fa50c190aed32e4574965ca1447a9b2fcd0bd46271167e34a4de81f1c9882de419552ca18e178f38211f7086e0f5602a6ca2373a4b2731faf229be0b41f23ee1144d62d0b42c052dc04c7cfe237cae664b03a4c0743ab0e44d81cff2e949b9b76bc6b1f824b20746a297879d44c610d8593082cbfd018793c02d19f938f4273d8854e313d4627a122e31827613f0730f2f2d086df0559b584b008bfb2e8fc7c6e0194c5e16070901402e1058ddac2a8243cb75c1380607f12285c0f2118849425a01a844207558b77cc6221bace4cac3502872aa1eac8592f2342639550113c17daa8aa6a310b8063b3725c550324892b26387243310c58eabae02f21a10b36670cac8ce39550938d6722a58d6190328367612af08630cac9c2aa6a47954b2161c964126e23ce6550f1b844068fe3ce62d352c81a13ca4ba533a9a81222a2038dcac07968440ee90b6f1d)
closed0_29)

private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000000010040008004000000000010000000000000001, 0x140000404055d5548050415110400000000000000000) :=
(br 68
(k 8 15 0x2a01416d903d136826479dc54670781a7611031d22303f640c2a207a42dbd542300d5419818fceace074260601918eb3a11ca8287500cea76862e1d88cea2042ff6a847ee4b3b0585c0c440b0ac1fd172c2be3a170f1f01211129048a758ee1e0d11ec81a74dc290781e511f1b8521a078dc1a2e130dc4a3b93fcde0fa8817029bed26029fc08eb99c217f8326e2a8dc942b75947640e88cdd2a269f03a0669915b26e490fb5)
(br 78
(k 8 16 0xb8147c5e0c81a050ca3eca54309441fb5f964f53635545366a03224063e260b88db24fd9dc26bb0c6261dc1fdcb018332d4fb785a110380c276f612b2f0f00ba2d94a91c2f498ac662301898472b1fed76131dd2a5e1eaa075a232254a8a60f0bc1e3509631b206223443a9302c440c198c8141ac69608c561131878341c1e98826030946806d695450ada263258a9b81f292a8646e933ac52050a494eb2a02894491046fa21fd125dc74290ca541f1d03a882d1185fa0fd8bc3a6db90f3b05ca2178dc52562128452237785)
(br 115
(k 8 14 0x8a0931810a54542216731587c5e6393054ce212298ccc4130914ea228e41609318ae6337d8781c0244b97a63a4a8128a1d9b132e42f94f8616531e3874211985c3ab9c11d80b0bb4506b9bd1dca82a231dc46661d3185d64771198c2ae20542726d5022963e0e8555c9f0ab041a110b04cc702322bcde710f05d04ba6084caa41df204565d1d02c1e41579b0ae6f8be5021e054503)
(br 157
(k 8 16 0xbc1f25942092f05238e12b9bec1d6f0acae3e6d1d859421514c12290f9580ff2e85e8a960881d1a0399cd4a61bc8c1aea762587446693644a811481e3540a4c1a4b15cca0d8517f8a87f6168603f024b17847cc099c74644a6b0685a6b17adc21a068c592d5b86827538781e8125c28a82907ade04ce5bab8e8280e068b59c16bd8942a05068a422163b9104416da0c147129184a2a1486858169b672dc1605810162a47068935b918c41a2b1f4b090302a160bfc5e890787245151a446150b430a4ca57498ae0d0a81e071f4b0721ece06174430b0a95c2f4b0f10c14accc12d0c3a16411c536560454b07f4eee25e12d025d97ce3e22fa2a55725e461e1748a01f642d0c3da1978ae7502c0c7c1bed36432f2b0501e933a978740b433513)
(br 104
(k 7 14 0x72e80f1140e8603d712a9f01aca0cd8f70f06ff7986fc3c4a0701e120789434b06b8677039ee77890ba0a06a24d91c530ba180c0a0292c08a10b55d261e252381e7a030b04ff090721e5f9a80fbb1cc497802d2c0e0496979243c49398740f9b3523144c22d1cc5d2a06250bc1ad3a6c0ffc4695030b4485e5611c8b4e968601a8821233d051f)
(br 178
(k 8 15 0x13b7c96a60a0a99866ae932f04722451a842cf8b55c6fc9bec6aa611c25525309742532f3a8f85e08cac961f532515c851f039d42c0342b3a232f144454b1a856231f09058a42b0592c2a4a6686398a25d2fc8825e40944ba53148f8469607c14ae2f4981c520f8926703825826d12b2958472f1503e151782868585207a38c40910c3d2e05d93999818c70702894829b0d50a090a8ce0b030c6153502ab90a751783a18d1bb1ecae8113a180c090aa491c23979e61589fef385031f0f17)
(k 9 17 0x26c6719aba4c02a6aa29b088ac0aa60ac0a390d40a2a075133072533302e2153573d430be151982a16230f0381e2103c8e2f8e0cc3c165a0aa54460a060f56e1fc980a6686354b274de19a4cde5e49022a107aec76468d076227700a6a07c9a7d4233232f0be71051abaa188e3109fb953891c921e058ec223242ab8969f288ba490f0299cb70cab8e8199e430b423da248160c211485e0a8a142125d1122846032d0b2b00c1681ca80a6ab30d0ae0a111889105af878ae0281ee60d0e81a88227a2e2485e1617b390a3b0e8b41795cc6114f9aa4c8c1c8380ac62d3300a2d33149ea186704879946d4710c7604612b728e0bd8b867eb118e926338e969362b89c5c3a2905030be23468665e0395dd50c1107b1c0a5d1181a580b8bed8e2d030ae1e6605124066d11a5817d879458e0e0cc961e17932b611f01fe270e822051f044120d0a9c81fb158342387445bca43b045ba67953291c08aaca6ce028a44616de820e95c565107a5a6307483471485295d346b640c7c42c1bbc632ad2d1a7a412f0ae20f4654825e364ec10bb462bab76f2ddde2750c683a10eebb93e4f826f52aca3e0183ff6f0b11006a6290531a83c3072ae3f770582f570193f260b1107e8ff0ec220ecbddf5c1f90f42d0497d4a55942ace189bc40845422dc32f0cd022315354325)))))))

private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000000010040008004000000040000000000000000001, 0x140000404055d5548050415110410000000000000000) :=
(br 68
(k 7 13 0x548d3086c1cd214807ca98a66c05015541c6e689b452220613c6e33cb1e7645311b652fc2931448200bc29b970ee681a14040e978b431cdc5d2f1d330b8667e1f8660bc209cd80e42a49a46c3c1f8cdbc199546e3a074ecda37149587b38032b4981e650899f84098e80cae25aa82603012f0ffc86005030aeaaa82a9d8797b781e6f0b854226e0bc3c3a151b0b)
(br 60
(k 7 14 0x2eb0c328d4bc0e1ffb0cec254701f050391d7f120380a3e209282e3fb014bceddcea01601c12895c051b49658dc0f88c14020253ea60ae923e372321858e85321822072f0d8282c3f0117044ee0736a8c36cb21003845cee9532f14936360a1ac147f666d2b0f)
(br 112
(k 9 18 0x1a606875e79007861f490de86cbdd1bc05a7c7e06cb07d27976d7c075d25ea62300899a5e605c9203124ad7c2bf334c86261a47c2637249126f1b1360509e1b94165eee65819bd87416472f00c2609bd8a4051be4268eaa7284c1339375f00e6ed200c740e818bd85276c1f82dea292388626018041fb21f2af87f7340bc02b295890012ca9978dc462c7453e1910c432b122607c0e3f0dc48265fe66fbb2ed96074cc0449378aa1b87f73446060df2c4cc10d81c56048fc261fd66c4b6811430aaed4eb4c2669ddb09a74f1e2edba5781c233a5e03008aa031bd4ca8aa3736c5184c242ab0bd85a453100c5ad6ee17e1806bd7c1b0c8dc27cb4d8411a91b6a353b4c22c31e3380ac23f950b52a2a8fc26c3315fb90dcaad318886170988e55e42d0b426be1b81b69d809893787c0e039bc0406658040344dc812551b958aa2d219144c09accbc6ed69f5f3044e4f81b686d2fb6c1300bd884245c6d014362f2b03348af979b4362e8e0188e632cb44065fa705c5e89118dd9)
(k 9 18 0x1b1c89e392986c1b298c87f52e0aa825e231588e3f1b06e2fd190b14c664f1955444814a64e6d1f8d8a6233aa5556328e41653551914c7a0f4377e3a763e0fa8823c12b874691783f46512d043e1907e3ad51d8d8aefe6c59a981fa17e8ad1210a3d2e0a109b8e1751b924bf2287fe2489e052b8914d2639cb118089b0d808dc2de41183d252bf4f25927a241fa021188417963bc72021c8283e337e3a1123653794bb341d449447c1f75b04a2cb1083621cd1182a3bb80a0b039ad3e3f384ae1f02c35362b8969e550fbb82a7507d2c460f9982c7e021087c44a43d41d845d148e407615184c2f6585896da3f01278796531a7c0e099c9b4dc46a5c9214809bd840114a4ca667a3172026f55b31bc520b111911f2c30bf40fd658330d4d87c66828fd1c0d1907e0705410348207216f5103053465507eeb0625328290331ef8aa6500d066c9d0fc03df1f0a86636162340d7e02c7d7e2f27c5e42be69124ca8d4d8ca5f019542cec441f0c4aa76690d8383f2d2b91c2b81f21d03255f85a0d3a9248d0694824ec3f631245228866e703e4742e061fecbe4915054122d639b08fb24491c942b9d4b4ec224761a1d2f0acd9a82a4710835213b348882a492380d392e998fc5d21164aa47108ff94332a8668d088fc6c191889c7e427669070f63b1ffc0c030aab8ae6a07caa41329d854d2220e9543669070b6f43))))

private theorem closed0_33 : ClosedState 0 238 (0x200000000000000000000010040008004000100000000000000000000001, 0x140000404055d5548050415150510000000000000000) :=
(br 157
(k 9 17 0x1c8a41a1b1681c530688c8d2b8a41a36a11f2845d0486c82b79b1045720b3a6c570bfe85dc2d1486c3c07c8747608c1f2ee0f5f9522db95b8f815238083c273b074b12c3e03fd5c41078d802070ac88571d4515d1cac1da544689409d49cca4080c9623704c1594a93f41c712099409079b20496cd03bbfe907f52a2986c960feee8fb0c3c1d938129681097825d0705f4b0d894e276bb9b0022f07f5023e1e3a07675028080c9c1e0705e0f0511abbb83607d3641010383e0a5e562616e4b02ea808e200c8c567f0f03f6143b0ac76130f2ddd5dc1583614260e07b2802819d48d6eeb1e82d051d8242b035ba9809153ac0b780a069dc018a5c4fe0da9098480f1f03c182080938142a4a11a71338081754de85018028d5c9e44a4600475fcec6c03e41a4132e18ac5fe161582c3b12bba8401a586c1d3f92c2c3ca1353283e0f258de2f974fe76391d0733)
(br 164
(k 9 17 0x7c8daa06573bc7a20cd9781979d56062b168f82c742d0a8030d8584e65158f948065586c761d0985a08b7098f8551ddc0fcec26032f0bd0a3f04d2c2f2b40812135580c56811d1f0770a13009cf3b238e858051f0f48e2d208597a2e07d027e51238483d238a4dfd1f3490a23649aca60928859822e23a09c8d87e0143e712f0eca8968200c7ca4161f8365341149ccd8085edd4691c14c491d8c0d979d82605a147cde298d809a81a0f71a36811780c74090a8582a71208f51224804a4518e8342a8e0e91e343b9c56e02033b050047e009c42a5e6a0a98c033b848a4841456e0a0ba708e7e17db2542490a8485e508080a0663391703f1d1e805bc5314884063ecace27ca6a15727d425d4b0b43b1b2b37c3d570e4ae768d23a880627cbc9f5d42adc7cce1947a531f4199ddc840300ecc4a80614011d238f85fe1185fa0e80f5502471b0b11)
(br 178
(k 9 18 0x95ca23540a866c2257a03022b3052c1c4b4d8d6cc00c3c03360701c1129cd9580e63228f4ef414b0500b364d84b04a6350140e962b3302fd0f3a9dcab0c6aeab0f3b8f46b52ce0046a1d068385777b30775100875361217e1d2b6f8366c0e67831ac8e290360d5c141d098a90380614261d0900ab32306c1858b94d88c161e35331453635144220e81338470906858b8d80b8acbc3a1e8d3a804160c65e1e666f87a0a33c300c0fd5f813120780407bd8c84a87ee9be037700e7c1a1de24368e5ec08480fdf002778947006069d865e004968109059fc740180a9898f82a2303c56812397805bc530188ca2288342446a98252c091a95c565301c06ee264d94c56660a92c12220494c0958a7c04d1ae5144b15b1828b90e919d423030b11c1a311711c1653149d42e35331f5f)
(br 87
(k 9 19 0x3da4c69f0044c3f0b8157a0294621110342e16077703a0b6128ddc4c1e538023ff834ed07524e02a0da2310b8fd3a0040a063507898a6511e814ce0e85da4028fc042217773b0530a1d055a42e1300a46071a85cec2ce420938c405024044e351307a28770987841051f8084dc291834262ac0a023a160083d15ac0085c22a30d402f604674c3064e09cc20a356b31c8217189cb790a53a7426089891476197702a130b0283fcb344f5285149f808621947835bc07b4892670143e0d0ab79787427066f46f02958599f9d82c750a1501b9074d62d0b81a171a9381e67089883d1307a26a94e93826850f988087b130b9cbcbf80e5e624062685470fc130281fe55d91c742a04f0cd2359595ddc29024c5fc0403d1c4d144202a1413728480323648b4fe3f8695e2af6160253e6ba905f91354bcb241b061143c6a1114f52bb013b10a1604c13663ce48473c849c8ec040b11012026a00cfe110abb88e7b538a476020a0467a41f10c8ac0fc8e5e41b07460f41476a0c27358248e3fd1479780c3c27239ac6b7708c2f0eb944de4042ac20052306c1bb4048a8342f0e75c4548d7a97b0b91c1667e05d59d389d808eade318042e6730cce013781e6a0094466210347a1fd4999c32eefe0f80f99b0b8847e6707c154c070c602771f01ecc1f3500e3539259999c4382109a51e770088978061a9999c0a02822395eecc18de49238b8e2010bce8ce053b238d)
(k 9 20 0x4201099194c17db042666199a80e531a8be238542eb35311b3821670395ab8350381e9d055100f5355828420e5601c264edf0c884ce6c5fb344c1d84d4c12661fb391e0e498cddc070ce0777099facc1305014b046131537e138d8f4183f029149c925f2b83f09df95cb40529868640d38b3d621244a38083f84e34171e0317c26230182623bb011d00a0f2f03c0a9604c0602452b096bf9018be0a6603c0c5e4200d3abf230b03a235f82b380a0b338b91a172342f7e08c2c8a314685d7c45dc0e809d4058bc021e75bf02d062f08e2d0b77255cabf010047e171aa2afc29628d0cc058ae44146a5a019d45e2491cd51402918f52a3363006ee02aea84440e8ac157e02de3f812021599884091260d1a0a0144e094b09d44e40c8241a4193e780183b70b1dc490145004090682884a7b767012274b0641609e24fc06cc2b2fa344209c92462b0b0c8885cec058bfd361587e1602339a84419838447e0f17234f6090a41251470510a089585c3a063d05c46055301ccc840383a961e0b018532f0e87f8e178770404f5078059400979d4d40b24ca602352d03c771e979d4951d00d1c144c7f0094cd51c8184653950b4a411ca8130f791497c24048085c6a00424652d0f074a5ec5f4900412792f988f61984c067f0081d2c536700c262321088c708f9f3c09b70b193b611f)))))

private theorem closed0_34 : ClosedState 0 238 (0x200000000000000000000010040008004000000000000000000000000001, 0x140000404055d5548050515150510000000000000000) :=
(br 90
(br 144
(k 8 17 0x226e4550d8df61c8647c551bbdc37c206c962e867844cce0f99c4df878a2c10a21a1605999ba2ec795617ea3fa4ea4208802567906b051adc804f3d21ede0610d96916fc0051a5f7e0fd88d2fbb893c80c3c7917cf20d8a6045e06de10207338ac6cab27f8bdbc269210babb872df8957c36810bc0259b951e009ca04da730bf44c3c061ac8ad35f5d9b4f2288ac66288ac675633a6e040dbc0086d0289133780ddc17a04eede0d81fa2f3989ba877014bc1f816f2244d2474210c80a2de9dbc0e011b16e0717f5bd2ea201402de95291b60103b78e85fbf3685fd1880a0281af9b6e5760644e6bb9010f85)
(br 60
(k 8 15 0x1d3607d2d4c52350d8bf2f944bc3e1b14d422d1ad844e179251c521209c445a33ec1c591b8ac886a930a8b858a9491b91496151242a36420860dda590141636cb6d182da1ac2a19b95f06ce452020f8bc2f7702ca48d8dc3c0f058acea219503d1c1107ca24103d241f475f6fc31440fb99082c95145272e02770ee8200416de5202ddc416f1b014822928a3e18166f9250c36fab0383e42049044a470b00a0b08804941e362e304140d89484963e1286c6e37c9d52616378590f0b2b6d03)
(k 9 20 0xbe510af0481352f0d8a4152386c470927c8e7207d457e3a1783e36ee2b854accc370887c845715cac04da0e4bf7e07eb2c0e511465405b96fc1fc9cd02576b12c470b398163e30c02aa73259642feee06270405b2c5f20f9681607c157f701f04b98e6fc0e0b1b1c289cb5111257cb5cb7e6c3c74e581500ac8a25e21890f4a77e1b8857e53810bc360ddf8842c2b82c9cf6aa22536029f03f49232978847c0f81c39108fe46c1ee91bece30042a36f18fe4d3058540ae20847d03137ecb00e730787ec0fd514702a730fd9cf963ff773a84a234f23c967cefcea897306c121f05fa7581bb38807edd80a07e806fc734480fd39dfb0821bf1f18c8a39059b8732f07d95543c890580f91082c0105dfd589e891d41f7f02ee3a2636b2c0d83ddd1c3ff4a84f03f41f960fd81328e581fa0f730fe4740c0e8ae04a21b037e77e1a98ca63e6d0bc3a6505e736951159986a0e87c07efcbfb2f332d0bc2a1f1103ad20e493685822425bb041e1d15607c9281b254a83cbd2ea20d9441a3e0e4ba3a4f014022e97c754407ae8a4ac97753308ea22903e8e3733904524a0c83d7c671587c1fc9cc75b484553ab2c4a27f84ffab2ac8217d834845661a6c360d884560fe92f0b036f)))
(k 8 17 0x97170712816221c84c0adbfde5c16026181cce3b11c4705e6b641986151408aee4742e76de1e3380d6f279081260944342c03e7805067e13191448101544ee42299f822560687e289584a1ade16134116eae5103482510485c1e154b828376f2106e553b1045c2a16158122b46875bc4717e8071b9d86998661988416050790500d381fe39416f2509ffcd131b1ee5f0f19aee0fd959d43a139f03b1b03828631f1b95c1f813addc8420cd958ea1d8eb861a068af86249d8b82723b0c3c8256160d9cc16c33b8a62b0e8420577110a63a0d012585))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000000010040008004000000000000000000000000001, 0x40000000055d5548000000000000000000000000000) :=
(br 102
(br 100
(k 8 16 0x3321c16ae071a49520994dae24701c3722c7f5556b50b19d288b53338195a425290ee6295a49fab52956e050140ea5018bfe8a2dd720a4d34052693e8b6d01605732ba2cee4a03f52e0b3680c3d894066d05c971014da4d09fa1f26dcad99a9f5f9897229495733a667590c36a5296acda1ed682d22e4ae42c070f322d98c79209283fe074a80ddca308def5350e6d2ff842610dab4ae87974711c71b6cbabda24a061e42664470da124779a5172e445cbae42cad3315ec50183c245c092e45ada4babce20f835681f95ca19590e0189f68721f5d26ad2b1ce6535fc670da7d8a774580a4d182e68b3b95e2521b4cf8934d0d89dacef139ec66642e4b8930dade5c0c4a9d478d)
(br 168
closed0_0
(br 150
(k 8 19 0x462c83ed4ade9a319fc0852464563f3f85c1fa4964c4d62ffa68785c964644a378cc1e7e9b1a08d4ade19066365c29a49fc4c6d022572fd86e8b749182e88c5d4693fd251637dd1d4d08d0c1f36a752e77a52941e5288f2c4c2eb6098264d7f6982b09bfb4cb4014952f5ed6059749a3109cf802c2974265617a50941fb0e93516478a24d4a528fed34860d4362b1192a5c9715a9446161726e2821bc92eaa41051e432593f9acdc4df586c32f5b2c75160e260984407218c46a7e258d294464d6184c25775b99225166703e05f29b1149231585dbc2c86adf0fd29199d5e175b0ac2e08464d6461e4308aae2612a94137fc508c86331f85c26119987)
(br 80
(k 9 19 0x33b142981f61e9235026a62a0a9481b299f9b40f132d09a2e0f10c4d21894841a86442b701dcb5b36acc1485b984a690c8d24b12844e0d87a6573094d04ea22e05ff4bb2424bbce170bfec951176cc844d0789cb11099ca297b325cb24d07b9c88a8883388c441e2a2b1b9122b3f244860f052a1298b6447e2a2b0b03c2a2b330169a950548a6e2602227515ba3a6c7e0899ca62a2eae248dcce410ab1426ad4f02c3a4d0a98207d972150c859b8da36d688827238885d11211f809139bc446e2b0b1709818384cbdf5b409ab98dc5082c6ee607d9c96e331096ecc4081f6429b328f86e5b6d04617eda2595b35151b42303ec8e5b5906e3523791725c2a06132145989224b2da09a5c2a8e9dc5a5166d61116adc39598a265973490c06121585612b717368510f9a9f8cc3533ad803128552e6e27321fa44121455c5a6a2690d2e2210c44e6670793aaf9119f3a64112780c74572b20d5a9901f94d0f15d4a094c9a8b84c9e4bb173597c5017188ce6d4e1226b843d8e59b59b8ae2785f21fd9b81f06262693cb71f80c5d3229675760fc51584c27a96ec1d19376d7f)
(br 86
(k 9 18 0x2ad348c17159b4208b99c564fd0afa40c491b44206ee2681f1a81d020b66a6a383e51458ac0c1f6036cd03f42c0d121a45657891f1a4420b0718c8a250b2d2bf89019b8981fdad5341b0f8db3e4327d946f089940bc6d213c7727dac9e4923b9737e69e30dc378329c3e2527954650293c1ce137d720a689a76641a8b86fa6a742c8c05c2d56214de904c1365208266d23a5c1c2344b7aa8738df607e85fa8fb4496f56254d0634d01bd8b8185dc0c144c5c89473a48949fa9a13994e8f8170880c2a8edf0c7c65ac480c4d7e029ac22190a9455cdd6c164542e251f8b5a4058ac3e4a312905d129911f256129647c13329146aaa09a79382b75ad42c26ae04f04ae348260507f9b85c691f27a38171893c943e42378541515d672d3a05cdddc0987d652fd207c5c272ab6014944f1ba2c5c690589c8e132b0b7961b8144eee29590dc8f3a05a5c27320dc37792509cab6e28398f82d7e4f0d828dc3102cba4f2aa9c1409189acae6e53a4bb82e370adb42177338181f6087767310617d371aca5c4c051bb6e293237357f)
closed0_1)))))
(br 172
(br 152
closed0_2
(br 150
(k 9 21 0x23f5464d197b7a8b6221c4bd8abe4f807d8ff462490cd0c9f24c28be370890ed419498b4629aea4f86486973885a0898a4ad80a4f82cca0527e15ecae029e4336a4fa6e2cc8ca11017d4f63ca7c926d1f4669e1119230fef60091a64be4c84d1e98a4aecb61c36ada6493279197c26b3441389aa4e642316e641e920297d2e0f38a451458989ed224507324e226e288d3e7c84588cc6418a68f40fb4b90c32920467497045629103ed342d03ed0d256c03ada325548895343fd87b913cca2e81f4642b93d8caf55c8ca458748954b4ac831697c2997422922a915225a560083c861b43dc6439f231925a4b6e171f43148954725a713f8df03ed62a30ca485f95e8c40e190d4aa392d07586757f8712472555b4d14642052689f2392ec91250d4c47f4d2dc50d00d3f85c4a920bf6927f348fe6942958761cbb3c835c42538cca1842c198874325f0b878ca7521a1c1e01b500fb309152e1907808560f0bbf8b45dc38e806ac4c45a2517e4327949994d3f)
(br 142
closed0_3
(br 156
closed0_4
(br 168
closed0_5
(br 88
closed0_6
(br 94
closed0_7
(br 178
closed0_8
(br 100
(k 8 15 0x9f79a1c5e8505e4ebfb52682207228b8ec1f2e53e1f27f84e2e3c978782a89e5a9f2b9b0785d044d66824216fa2c0c5e9d439063305d58b99884a7c1e56129e45c6c17c776fcf8ca2e5e2e4bf8c573a3b008f21e861690e1212b3a8701ad8e4cc035696c5e9a254363718c1ac4ea9736a1c870921191cc10cbcbfb0e3455a0b268bfaf10d929e4ec02031341e9792bc73a4a887437082c7b52793b35486020305f2410169c33b11b270d)
(br 154
(k 8 14 0x25278642d0b63a4f1b82c65278046e27bc925bc640c06ba8ec5a27248023708a78924a00ca6626f9bf4c9068b44eaa1d88cdc6401929629e189ba0a691617f8dc796102fdb9668184d01ad89f23f0ba48794e111945fd71bc03058d5763a0d5506a0123f52674008e9b8c80ff538441889c1c222d610660e4d1184612a708832092699c2c043c2a9240233330e118143708822423f024820a198dcac3f208b8182e07f8341bc06babf05ccef8114f1764c6e3525c06053419da85c46730080c3c7702c042b118dc220b0b81902170e835be9a0385c222d0f016021199871b)
(br 112
(k 9 19 0x27c622224c256e4e0064e12193cec53e312f8e827c8fd8ecf27588c4ac1d81ac4722e008322d0beea49223b0c854f10b94eb53919433d53c9d93872271dae42791f509c76b96a839155f050544da0ccab9bd1da7c2a4eb6198145a390e53476190d40695270b462170a8046726ae0061617199de17050460c9cbe090136e049185e47645b1d80c5a9f2dc4eb3914abd8067958ae4d92542476190ed3e4e39230b80913918b4069a328742e16c8804bab131002791e40d3e4e4f812be0126d88657ab1c0c9b225609c42466b845623f2b491f6105402cf176b92f8a85f9f1d85c4606ad5aca8069f63846441dfa9ece4024a6423b0300612660126a29b8f22282a4411324089da0c8c642a0451416e41223ca3b73c918acc9188488a0a788c60c9c3099a440a599af6e15091682a2da7024075981585922d1f02a12bd539b84e72f6aa0a8df03210122208d98143b410c29d0915006c2331d8b88203f601a34f849193902f55c8760931134767927450fcf3230b80ab353bd8ece47b7396e150cc0685c14995c8c07c25340a56aa36198040088a01095b8b4ccc33f109889a0b0e69a0b07016210916d08ba090b41609012992c4900a29995801348c83e774a88a5f4a8392c220b0beac240919b1e44112123003b0a8c229a922e0c833726797472f6138bf213b288a2a9886b566732a694203bd8442c339994c4611039b848536088a0e1257159424d19a88445c270dc160e112115a0707f5ae9d3302709058e9a832b31e81c3653393f1587)
closed0_9)))))))))))
(br 100
(br 142
(k 9 19 0x168d842ab4b40a186725999f41b199f5ac71198b0b4c6b61ac527fa912d683b873e8d55a010f866178cca7ce160ec2c66053e8180133d580c96c634b1caf3c9da0ce2057f0430e0b2e85a02d5b885a1fea47ac70b1fcfa2100d8c7c2d0498d2eb4054f31c167d16824e247070b47682361a1ed935225094368f22a3803d491f1c821a57bf81a7f79170362135842e6adb9128a731928e40d929fe0c578b71b728f311c60300929fe8c033f8e402213aa1de48e1a3c8b8630b8ecaa4a8f0908e4a093faca4d343ab496c3a9fc0a4d1b15689691f0d11c5c633f8046917870fe750d0b8531687adc51c4239c6ad8cd73a81506717f066051dbf98c12471b01f91d9fde45d934a00c030e004063b2c9c61cc4613d98c0e2db4aa28b75dce3c05318962552ab49b92010bd184a71b1090021b0192801928db18685afe06d4a0183d64f25a00cd23b25012b5169e018ed14c77f6b102630393c5b03732ac0e4da532ce2020d90eb51cac2500b0c334d9792a9b030f5220ca1c7a0d7d00736069e90b880e06b88e20300cbe6cb938a54c603195b16e427d1e4322d814312c7a0e58263892d998653d999f53a4a030b8329b499d53425358f43293218d31c9a7d01a74ea714389e4381a948a4201a945c324841aab058f5c40e4d091b99)
(br 88
(k 9 20 0x841ff755aa1d361dc581f558d827ff0517e64e3989f2e25871124e169d755c425b5ab81213c9c5a9f2ba1cf436809cc64c9129c48a2d2b89627d9144a4eab5ef2349dc0502593b49dcaee2ea251b0fad50c3aaaf5512432d86e4fb50dc0b034a304165771268d2388d864054a4347087192380832b50293e96542d9488a5755884b6154140e2143a190e8296228850e5b2967cd643098de04050590c268e182d2ad294d014764d1dc9a02031b2b2b56a2b52a74132182e1c4b269d56a031f13406751b00a4d792191c29ad674264a4584c123129b88f21a47d0e4f096d254b98d922a63b712d4a64d14c361326b992d78254e93ebf8c26aac763e4f1346c320603a1c018eca40eb51f27d293871471289e1f1e908073d25a3d358c342d1080bfdb621693bba8ed0cae12cd2ea399a4156a5b26c4814c5ea886910293404ea1a04d353ab52f996733b863592f8680a38ea0129ad48f2a01e2c2113a381c6816570690d3611d0e7aa521da926135280ea5098101a1d44a7327ad6bd1cf5340636834065713904032d43ead0198e0ff27c8d51cc707fc7a3554c68d8b83e0f61c5a2b02eeeaef222dac1a0a13a79d5518684c2cc6279167507c8351b2784a94034020ee2a54309e1a8b0248622cae364eaa3d2763414d51d81a099c46452f243213549d8b42a942616960ec22ba9dd0ee26d791aaf22b9081b194285868621321a344e2ea606818268d0640e547b036261115dce5c76ad4d7f)
(br 150
(k 9 21 0x5a9344d8be94b63d0040b1780512e7160f4975e0152904211ecd8e26d1b874f8c6455795ee28d0326b26d4bf807cf3b98787152b587265369d4fe1392e3ff8b3d4f813d35ed06c29f169b41a82decda4e4bbf8a529a2c9fdd571191ad6e9f0c87fb0ffdc4c4391095d0e2f0b48ab927d8451fed2dc473458bc2d040c9ad3e8b4b5ab6c3de44c8b5c9fc1b714e84c97855a94a9f2f84d0eb524c42190146d0a9f19ad6773664590eb69990589a953a876a83ff3e8fa5e792c87f6015281910978046926cfa03a6d153e5e5b6689a96241f5c40b1207e93a458738c4c1998ae51a198c8074d915a4fa9f13d966cc838cc84da4fa15e671935d4c1bfa5809c6964e2b33187f4526702a7c0731a942f593c85489b89e6647b4ec6c185e011c427328d251b07f4b1097b5416a60993fa4fa76654b6a854307f2bb99f5ad3e32a7d4a5227c4ccfa29952ca60f4310d320fb515402652d0d15a90ca736262910c05792cb89341e822f504520f0015a95d2c14a6612e8cc218290b58b50e365617)
(br 156
closed0_10
(br 160
closed0_11
closed0_12)))))
(br 142
(br 76
(k 9 20 0x71c8678611009ce3f81c2fb06ef8c23340c58de45217d890af7d893fe696c328d4940e07f1906d78244b12578244a5efa649d4fa870b1187d0712840a5625f47c841904a3d6dc4a10a20e6611008614954a54026f9456e4bcd2bcde950d6cbe8674ab184484115b049a93ab4d1eb98903f4a90b844fbb2154bc1ffcd7f23dc6341b3194401398dc720d250dd0e3dc046e0d97c319412170355266a48641c28b7c3f6cd00f9cd1d1f0121f158bedef0a458823a55975448b0e8d9cbe8321c90c43250d0e46e07034824317d8c112848b8a23e8bf4061c2c03844faa2434d8ca171d5b1fcc6198dcfa3205cfac90683862173ea88dcca126b2103074511581d26d207d561b03ecd1aa790c56bfd894581a87690e48c38a14e43e031d7d1a43e853b9cc1a0e21f06d0be81d2c218f9cc0f0207a021f1d438340e367e1cda4fa1f1f40f02438a3281a8b7d035921639864ca373e908549cbe8fa438a08b147d1280ce50c213e90cd210e283ae403a5cc3730362c3d6832b90681b2548efa4c0d62b7d360775e087dcd1ef157e563184947974e423608f868fa1b08a4f7d443853d82a1e91ac070c9adfc0f8d7a4e692237504a4f970fe29923f0641d1e64b5c6908ea37199f56c6fa8ab53649974840cab1093d26351061749070e62d0c888dcfa2acdcce73390367d4907030721a8129e3f949750e51e593ce296c753455a2c071cb4c4855d086df40d288fb0207ea85a446e23bfa4460103f9008d904227d066ab038fe5a435088042e05849f5d525340b01a21659be05a7147d5b4e8fa0187a5)
(br 88
closed0_13
(br 84
closed0_14
(br 80
(k 9 17 0x4a80422792c8797f249642e6208dc48303fe6b231f85d24490bbfbeb6403975f407531788b024f14c52421b1258e793311e1f1f41cb407fa3c3efe370d0caa364add4e8331170ccb61983e0b19ca8e404048cc04225b0386a6b8f3ea481173792e4de793b96db34a4676348840e8907c1f817d004811094c7c0e2f3b1982f9298cd6c1cbe8943e8cc760e059c9687d072db187e0b2eaa45b2d14d8c16975f4c621891f0d0bc1e14adc048c3eb181b073f12822008387c011c8943f121212a38b86910a594c66038bc021a01c021a7d177f43044126b478dc0147878663b1194c238b6844496370863b2d7d19d8d6c31162b67d27804c63f09238384233009f44757f831090b866c6073f01219b08eb3b11a74e25a032201d0afa1f9d9748e8a08c0423730b1f2a48603b1a840394df4225a0d005adfcac71068ac0e1c9185c71118ed2e2b0bd58c26b1685e44291877a462b0ba482d639aef514049d99d9220c8e670badc120dab02644c31d9f5146e3e0ed921247069741c84674781d0bbf824979525d64463ba3838524375ab4c90c88c2eba149dc87563e2491cf2069f463372539331f472d133a3c0e678cc0e3b0d969fc3e8dce43e072391867f944420d09238b82216cd9f486072b0b03)
closed0_15))))
(br 94
(br 150
(k 9 22 0x9c648a4110432a20bd4c7ce32c89492360b17a25e39f0c62d3ff89768a789149241058d816319fdb34c3f02dd89f0c9798402be6d0bc461788e7413ce9c56c260628a961b1f89b25b34bcae14324ea7d0a4f8dc58ae01459499e292285a4826850322b310b84d25fc1c8a577126f03a2f1fdea483297a9804923914c5c68efd3f8ce0b369443e3269a7457062a60b1d014ae14273e0c804a413864bc455d5b590274904c922b7f4b2f91602d61e279fc35baa941a0693ee741e1b51a3297bb0c63135cea94941887a0152929fc2548c6ce969c60f9fc504fd0ba0b3d2511a2e743718904b6c59f1742fb0589cc8aa230c8193592d24070fec22a4c1802824b2b0b878fe5b458044c0722c16854ea98a4e1278b40f4b0bbf9d48599198ec38850d4659a1b14a24fe0b49094dd66a48e532553f9667f298d0fe4b1042d261c194397cfe20846327f0b84e1149c7ec3531498a48311190525ac0fc6462a639149fe343d340d3589d3e2917a7f33d28847f1ea8a647119ea4e4bc0b759a45e7f18815bfb4a64bf203dfd4a5b0343a992f59132fe3914c685d2f75af998f6d301c8a0169ae8f4899d2241e1305a485e89082a9a54f82e0d64a909cf73a59248a4690b028e6340d171b0ac1e178504e1aea46306fe5f06a947209d24d65f450e4271ce484c633e3f85e3a0b06a959d2ca55097a3d0c52c5eacda46ce4ba290f4cc940b474a45e3902714a84c43292fe5d052924a1c9fd121d14c68bb66a6d0ad22fa54d43)
(br 140
closed0_16
(br 92
closed0_17
(br 162
closed0_18
(br 164
(k 8 16 0x5a4f0081214d0f5e0d2d00b3a09272783a2301c5127ceab4caf4551893d57b6262e89c2753058c766bf4d3d18446bd2f80ffdb0e85a7a3757a5997fbb606acd5ade3a06248b40906de9d85a0a88ca616a942be34e55034aa060a074408a95d4adf8a6a06f952b7b343a8b0748152b78f6171466022ebad660bee4c3d17c8b2af5eaa47a3176c6a6948d3468b4c659031a67e2d1de2842171a8f459b297a6a21291c85a7e0b12413018fc7aa60b00c1a491694ed8ea083706904aa291043f172a8df6c74020a474e6992653a4e2d0082a0a8b8d40b378acae99014fc81f1d45b4800c29a4064e778a29974162d0d316992e82c5bb6260baaa3d208285d0323714e46b068b492da208fecd123b4d1b)
(br 42
(k 9 22 0x64b7659bd7e249041fd2707c494bdf2142e8d1c4fe5f1301ab878e14b0587e0da4974da57984288a57c37b66d756e9fc770494cba2e8a48256048a40914d588229452a5760414a49c4be410a62941db5117452af960617e8005ce17f9166c0f94b3845e1b810589df8db23e57f02510e62fb3a5873db07ec26bf810f3ac482925bdc82920de686e20975ee2947c83e4b208bc1f3b62ec9207e9fd092eafa58ba290d75e29a4af85e04311081d5c2990552208645292be16124179a05124b4ac3e147416ed9b4fe8d1127fdb11e270ca35c57b761f5a16a5c934a1f8a2195787a9265c6dd9cca92495c0c12c145a560b4be26175705749cb5f8e87ad8e20757d1a572f17c2b2fc4d48e26dbb0a617c8a5023a47b78561d5b499d2745a19a0a69548b43603db5d881019cddcd2e27f2b0247a0d548b812db549c4e66d3f8980300803521fb001e71f2b82dc4747512c520d864b4033a069084b0d570985a448a59b1e5f0b403523b1b8a0ffe9b20a498c7a248a42e9dc4ade74af55974292a8df6c29228beba0b13abe6d5d9c4046e7607ef14742087e0fc8b76c753a4e808dcac8f138253a2e0f79d560197ce27fcb20405cde5ed898ab4b15604428bf756925599685298582981628cc057c1889ea576114fe96770594c4505aba497c02318ff64500c0898c716974fe9612c029257331feb482358b604ac22804315749170f87)
(br 176
closed0_19
closed0_20)))))))
(br 80
(br 88
(k 9 20 0x2bc4a84a60f0f82b44e095f2c3a8b102eeb51dcdb361f03f8473cb0e84716021181b7723e62425e0a0556b544e5897162a2890d021f1586c1f59ad4da1b09039741b65a2c4c06c0f9076199c52430100e1b1342a0452e6a1af0ce53357085c024b84c1e3883c02a13947b984b131aa056a5342a741c0709a554229b3153f14c1a1703832511944c52e637025a88b6d4e26a0df448e261721a14556c2d0d8a4ea3981c070d158973c894be5fdc29184dd604f544702430173d850c99c2636021a4d4260e90cd2855322c19298484e0438a19cd0a530384c6c2984852a103a88b426462a162885c1a1b83cc6114083a3f2e8352dcc07129a40484dcd66112882d4c1aadb040e27a84860709098977112d9a589653218a423021a81c2643256cc11128dc0e7fdb5152100eb8a14da6a010b279d6a31f8d4434b409083a260091cc84e2129a849e0116d3628a6cb61fb1328427324aaf4b25f4e8a8161082c5402520ec160e4f298173629550049e3240e425b2642d4452820a82c0105898268116c26721f1747a50d40f2109811d50b0a694609448426038a4ae210f00e570f218b85a16370b4454c794c8260d338a4a67e599a4761d85cda6a530384c2c6c0f00b54d58b4c9b642b242a1e1a94d423b790d65c0f61ce8d2867e078a429c925c1c860c8a6cc0d09a6452da4296fe078ba23011aa3269a522dfc3a9914cfe19168536d08dcdac7a005b46c2c04d4c294b191284cb6a594dad6a4252ad8fe2e1ff)
(br 76
(k 8 19 0x3b908c8a221411e80417c9047eab1fce2011d1b03ab2776c9cda40b838044203805742206c3f9a3bb78661b1d1dd8e333703994013280e65330e4ca7e12174dc84da288894237399942239ca9bcda163206772ba5704c2c13e15b8262e82c042236aa03e419390082242088646e1b0b02cfd040c179a80c2201058112f0082efc1c9e573120903e416110664d99ca366812f3503af8b7035081a9c9780cca5d3f058cc94a1064c7661f08804509a84465008fec918ee3b87e4220840e3f3571085d64b7f0440fb2d21a86a070897821348fc4a6ae2b6860886e163f0444f190847e171b6d85)
(br 150
(k 9 19 0x510c9046d04a0fc91a0864972caa8bb428a233730d80836034a2e736288a47cd4531a8342e16398459c05cae66036af2de38894a51d6365e1985fb6a1993f54822379136d8530fe9140e05db8a60b03884640f837e21fd0727e8a623982c72d6154a611058a4423200924dad6460d96645208c4fc53108cc16d65633c046a2e1e0c5867e00b580217858224246179d01c319a8cf0c138654c3e390da27491f97c19590707ece452cce4195d14a5844339988433268384433c1914b296fe114e5c26d6b0f1d0d4106d68a19026e66d2704d8c22920cebc92111247211732f17a2349590f0cc2680bed34d41632a65d1e8bd4d319c43c2d11493a8e8163931846754ab60be429419042c249fccc741981cfc466b2b1a56a85052961123210bbb8b21280864674b04a0b26808022126b38fe1d351f0160f3893404e401004e417008581700988643aba0e2f85c462538a1448af5069217595b43)
(br 92
closed0_21
(br 112
closed0_22
closed0_23)))))
(br 88
(br 86
(k 8 15 0x2890e15160094c0653ae85c566f91d8761a6d10daa9b139441f558a3c213cdda898be51068a4c114a04816f4caa8dc0366c07e87fd0d32e10348e8155a65366e2610d9ca2533f04ca2290a43413471f6910c04566520656990b8d451372642620ea84eca0750864509a8aca1113281dbc6eaa104536a2d44d2c3fe1485c4b430a6d40719098f8580e1f12d02034c94499eb191144ec90389e4b03a040736822856a269904c4b9b410ff8448d4bede4a524208bcc170af1a7d769d02b0fa8b784c325547218294b4294cd20303f62594cd28629cdaa9121ffe9086960bec0ca6b5348fec0ff85ddc055a9bc0e530841a139b375b)
(br 152
closed0_24
(br 150
(k 9 17 0x9d08506c6234e252488c426a2029346c7a4e284364d1fc57bd89d7faa61edc4b20d5d1e65c4c07089266d09938264d7f1966484752e8456c932f802d526a5c4c132108858c857791a2e21ddc4dbc6d32c8e88c0c43a294b01422375e3ce98f271231b565cc10a5c327b37bc85942b88ecc813f30f9f06c7a291dfa711ea0cca4e2686da641174e34104c1637333e4a3c9c478a7c6dec4695ca4291ea88286d30ddb1c729a1c404412e82976a9189e5340520cc92879291fd3427221383e521e974b691519d13a792c9ccfe6a913681c19148f81a111b0b2d0653e0e8d87c17dcc8a2990a64e2d130d2e2b65f128287f5391224d299429fc846909827336a17430141e06a840985a592651b504a9ade37010a6433d079542a859746e260dd2d32428a4e96802990d4265305265345a0681a5a190b1b0294d02cb9c55e99072251ea2c63922d9d4f0dc1e09835320a0c858a1a32112e0f794d7f6b)
(br 92
(k 9 18 0x11617c568909808b621298885ba10994c022fbe90840a1f8840a3ff0ff865bd51d4c88d05034fe1622af80694c9c140d0b3b2d84d2c1088d69322f8ec441f6a10814af05d4cec26098a6d44b02adb08b6135927415b4b883c775a8073c9395d664c8e87c041d5aa64d44c048a834b89fc72abfa898acf4b534948b2820a0693a4e2ac8a5313591716a26214d2e2591d0d4341cad2122a3f290b0c48a2d0882ec718ce82708d7862026147b89d84b0694c0ae3695aa2400815c4fc3f57c185cd5028f42f3a3258eb518ce9c43a8ea7f02eace8f71eb5af3b8d1b145428101405324a8a1c399b52d801ab10802a6810c7336a27ed6f8c5340dd857089496a9d998d05c3a760df7aa07477aae97b3884c210eb9427323e07d8e04812a720a3ed0b66110121532b50a8282a2e1eed202156702c3e6b0b8a2126305d328d0ad9932150527476227200a64826a361ece30acd098ad32891fd928a132a5943325981c1e35068d81e8d92c041e3e15dce69039152cce03c28454b2b3780260f92707b5ab8342b83e4ac6c06c05321d84dd49c1ea11f0504a520709826a606c0852070980f023d29852056f0facac43b54864051d81f24e410384c1e36163283c573ac6c27c105014826507858160e0157d323e1952b5e776a0149c8a570887cde01c6a65098bfc543fb5b55)
(br 140
(k 8 19 0x2a21027ed153c8227341352989a05184c61318c6a11190785406051d0328d1584d848a1521084267b308a66508878f48a620d103368d464a63d210284c0190814260e639504521110284cc6821e8225d21074066f4d1d42a4d01ad82a16050cab9b85d03d79bc9350b980f572e81842191483c068fd00e2c0281a2c8c2908c3a065618cdcba111f8f543323e03d37574c88a2d319dca63a261d2823a7b03c52ae148185414056d0a4a66915c5203791e4253c9c8fcb23a9a078753216475342903e9c294105270468b294c86a0514827aa3f1d0b1b0eb853a95d161f259480fdba9dd32260a4751f36daa84061e8a52c1102a0908a1970445205af01a684a6d099942905274f)
closed0_25)))))
(br 76
closed0_26
(br 86
closed0_27
(br 150
closed0_28
(br 84
(br 70
(k 9 19 0xcb0f4bafc6a2380e4fc1458081f23808b20e23a080103818d43519c0e1b438d2d10d1613e4d58c12ac473ae6e1a00c11570f53d1d765b8241fba2780f471e90f4efc4f1a8f65c338d46722a5c24bc3e4f7913d2649df80e1f0789e36970313f4c020457e01472ac061e305268e3c83c846c110080e5c013d090024aa32cc7a367928d14fcbf620b0cc63d0d30c0f7300d3303e0836ae03122e0aa5eb92d87c6e0f83e126b2dac8781b252f85f01431047af2114ab72d30f3b13c2e4307c6c520f0a41e8a0865e0129d099a9e14c3e023600948881e07afd2e5e4f3686e4c010949f7a0f0da0a3959862251c0e5b07a344f73add26b2e61281d8caf9644a6e0ecdd660d04a8e2e364f09435dc894dc110b8d93f740c74430b566c297048a6210882447044071a864a329420be47ea633168b2dd930e48e59c1127ae561e4983412213781e7e32244b6d304a4c8e1e070b8935304ac8bd531cc6a181e090255444239cacc6eadb39297823cfc3c6a1107b662f1a078b2250bd981a5c8e0880493470188fd1fec3ce48d4482e271fadd1c1719844741c6c4785d2611395b8320e9e2a1f8739786c3c54da57eaec76089422d2a87622930f2b0686e0487e6216c884526566b8e43ed31b8b84f058dd2656173b07ef36f030ec35e4150443e1eb20a84ff0a876861d27d49220dc482a3382e7e39310ee9d0c631f8e80e3d4f244223b558f09cd619548cd6634311e864b903977f)
(br 64
(k 9 19 0x531588415996a63dd1056064ff733490c3d1996a731aa380aa1348d4665a8cc6a8e6f92193f446364b28649208f43d734bf480719b990c1e8c4661903a49948c2d40c1434110e60b32a481e846614819580f902a045703a180c0594d1c86a22e0340e8e430b422472316464d4695a88c01c06c2e77a1e3e2ba4c0ca18461547209a88615a08283d2b2383886df748f5260be5445c3502ae84a4720864c2208281ce40d6f4251a98a18ca47191e814240196504320c9440aa89aa3858822e8c3253b0540e178d4330ce68f1e80e562f8aa3888a70b07f96bc797d84b224832471ec8fae05c98f6475cafb087b0905c2a652388ebba72705643096398acde87979960a6435706a2923a1e18a83446d2429d7a4062c894ea4707b9815238290c060f118975981502220fe93a4460e560881c1f6a399d46a3aa383c86231f09fa1283c0b7a4696775369737dbc3d4d86a5323a14068602878a8bd0f328bd0f59128cb0f054b9580a3529c122a46968697aa811a4a991c660191dcc860896429119047ae643044eef4052e8d7746721adc663174995c214c1ee65a02994860e148886211a079c5ae9351cd86e903551d11d162e8c8952e11d26329f03c8e620797d2e299e8483811afa5c648949a880e253d05e8e1e2204a4c0e0688d1a320640ff1d049547b360c9272ea22f87b197a21045447a1ecf8a2210880c24051a8e4ae036b4537)
(br 140
(k 7 16 0x128d286055a86a430cc5297619e59a435aa4c491c27a3444ce37029782950b0c662acff2c38d89052f39706cac6a8e508cc6ef2e60dba80898544671781d3c6aea1a90e242a46066348ac9fbbb12015d4bc8e1047a0a470b4d45a9a838cec1331b017c7c697ccc2235371d)
(br 78
(k 9 18 0xf95434362a83e123f1060f950b586d2a868c8ffc3a8fa6c17158d80f7424ee8c6011bfba5a757484100e687ac3971ba888434dd1704252032346485551504233039d80cdd4101c5aaa562789436630073611059585c158bc0d122b8ad3c2493f484010bbaeebcb781219ede5e048b84c829233ac866070199e34320088be70a6ae8a16ef899822e0307c26cb0190817d9bcbc08828046c6e57ba1e178561544b7845018ba2407c85f273a0423cecdf3124fd0ffdbf750c0a6432f85468780c3b1680c672bf48175224d22f3a9d80c9fa8522c6e131682fe8c4bc6e19b90ffacb0184d64da1725f5ea92ab4c7fb5dc69822d18d65243f747474828d50a6305fbcd03f5d2028d5d41a03174480e052b244af0513c5f92aabe3d862a387dcde1507c1615848399c8d1e79a4f93598275615301a3e0b290178218826ec57d90b8ac6c0347a3f82152b8c8150adbcd20a08f9e1cd395101471642fd6180b02e084c56570bc4ff6195cea3e8e02e3e0b8559d1c2f015392f318d0731e5f03f4ea5a219d402766681fa15e96fbf)
(br 146
(k 9 18 0x18bd51a0b0d67f4689c5d03a7051fc530be5361322ab8b13fe858f61d2b0724432faae4f6014668b21b383a5f45dd4918c055f5931d660b2f8e64c0516853538381704731a0b8e5eabf4709f20d5cc0a073f3d4e4b2fec21155c05a0a2343574982466ce2b708ce2ca34228a96498c23967165142c04b39cdc21ca4c2cd5542b94432471ea9816a1072ac0f572381d0c315c8748e15c3c8e0b06d58187a01c19c14d8b55c160503057138781fad6621239ab081a9a6248e2f432987a291194c1ab3a1a887a17844468e160100ea8804151d36290325185ee3d0145a07ea248e16894f536860145a53691e83996060448c522d5ba8419048b54c0e030b5526c6b838194e0a35c0d8403250860d0185b8536aa5600852a111829cc430599ce44491d0cd443048143d0488c1c9102824d406ab02de0f41919d451dbd3c5502a9cf53f01ed1d303dfd8e0fdbc610f1e8010b29390a4728a6b0f621148d409748bd0f5c9e62920284e1e73378b13085a6d021208af5a776878c45d64588a46219495c8516f384de1efe028927b81d648a0b0f2f031acb32e00c0ade2f399287a1e928fc2e2075da26129ca71ad98b5ec8f3dbb46235170f19c61013797a592fc04943117438d0255d349847a1329828ae350d6ae8101391794e0be574222eaf4e702530701c9e6b0fc1e1ecba8a0466ce0040f56c301c1ab7c1289cc26168e3991c1aa38fc8614c49d4148913888088c8f6c44a12030449e35171d1b)
(br 154
(k 8 14 0x8585f24b78376f0b25804ac1bc1e562173118f8010f8b22c0da49a4461d0f07610878f874ea0ea84020f8108c2dbc37b441e3e0f86c2ca40f378816f458e84c0f74e11692de63749813118ad4c69471a93d9a020083ea62127818bc862b7474f816fbf13c6e190d846308dc36112b690c4c66107ca4069c91c642b1b7900c650d8361a0081c2256230c8f8420b88c7a11bca780c1f0295c082203158342dbe5c0d27804260687c9e96045261207814b41a56098f4690f01a176fdf05ce42ce58b7f)
closed0_30))))))
(br 70
(k 9 18 0x5995998fc420049407008dc36290b01c6e421c8fc421e1bb24720581fa1e47c304a14866cc911f01108766e071e42a471298c6c340d8083c191483ca20a8d8ce1d8c83c3b0c94452be2ddbe341a3e289041c84c32c8949e1dc13968b6728956de2deac96511f19c9651071142a0d1fcda0236663a0608add2a59868740d23ad44e3e01814b880ea46c1f0d8691c54c291c1e3a1206c041a033b18c3611a7636031d3f1525f488a834750df611339940cae0d1f039085c8f8083611388a8ec3a6518c0d80c0474fc33888342a424a14a84e2210887e1bb301e07c80994420b1f02c42854703958162159812361d0b50691cbc543a2d35074ca0e1f0bcfeb52b334311db6210238fb0c761e420733808b1c84723f0741d1e59472093d44db0dc663f03a39041e1851c1eb2360607a511b408088e8b570ca4a060703b111f3382a1f355081503072103cc22b01c76351f03cea03038ec8e360a9299a182fdb0c4a129b46d1c9b4106c8e06cbf60e671a8050c1b64847035a8f8783e371e86c1ebf8b1580209238942a6f1d0b172146618c5a6a4981cac2a0945fb1ec293a251df18545c07332f01c03ddb4c5c2aea178541e85154ea76d20491c7e12c28ce370d1d80d7309cec7e3a1f8eca76714c687fb0244a7622065471382c4494329281c1ec21c64fb4712ac8166e15171822b82d2ac167650071f2a8e888c20a9b8446453ba060a40ed40d3289407110a22a3229975b)
(br 64
closed0_31
(br 78
closed0_32
(br 68
(k 9 20 0x74ba093d0c87ae3409c545b21fc9a61040545361b08b021f0d8ebb8051b158260f90c2a2411b8a3d628a4c740f94828fc044d80ea2570f94cce0d9051f20ade1ac093baf8aada15050f03026966f14e51008f42a07b482b3846ee728ecc1299d4e90e94c3c0fd13182023b2e94c5334c1f21e3d14828a603338fc96ee46888535b81c1595c3c151f2c23e22452ae0d1183ff3b8ed2c0f0a804ac4b15807e913fc3a653a8f8d33612bba7101298543c7b03e5dc4d54508adbc9604c7e0f900ce93b9c44c7e3e0f9a47f36029ddbc04010194c722b9dc7615c051f20ace142de77572e8892803148289b13019a43c0733bb8da183a28904044f0049ea237078260f1b0300905673b8ca1d8ae0f925476772f0509928252f8f4146101878463d771f0761e2501ddc6d0c5c4f0897384cbd0cd21e2181c9e0a1183c041a639b876251442e06018f40c8f8f5366e2882bb85249019b43c6c2a8646c1a0f6701b1b89feee5d3f80a1b6d00802831b928e85451130ecd200a0d03179d9a5dd0d7e96174da2587ca20f368099c360605052de652e414268656662081a41510f3aa02b78446c1e0d84c5c012903ca20d14958263302806690d2561d556f072ea8bf61d01379940e1a19958062e131f094030bfc1e26110e8a403075dc3411171b430b)
(br 92
closed0_33
closed0_34))))))))))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, true), (170, false), (148, true)]) closed0 rfl rfl hr hb ?_
  intro q hm
  rcases List.mem_append.mp hm with h | h
  · exact h0 q h
  · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2.result
