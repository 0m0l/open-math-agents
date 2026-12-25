import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3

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
def choices : Nat := 0xede9e7e5dddcb4aca8a2a09e9c9a969489888482807f7e7c7b7a7874726f6e6c615a4c4137170f0d0b0905030100ebe3e113110807d11f19df04e615ea0c02d9d335212d0ed5dbcf2fe833231dded727e01b0a06122bcdecc3c931da28bf1a16c72925c118cb14e2222039d8c51c262e10d6431ee4bd323fc8b32cd2b9a5ce2ac224484dbb3b3d466638cca6adcab54a4baa36b1c6b2afd0303a98698759b0b76760d450455e3c635f737734ae8a494451bc7147beb88f6d918c85555ca490a94e865d53816254529f83abc03e6a68c4578e76b69993648b8d5b404f42a39b759d7d6b6570a795ba5856a1799792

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


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000000400000408005000000000000000000000000001, 0x100550100011d5048000000010000000000000000000) :=
(br 168
(k 9 19 0x1fca3d54f69add4c864029ed147c4d1107d3a8e3877584b201815324c8092a9f4594522053bcb26f45802193ddaeea294217c8cade1d0f89f0ff79f5556a9a059942f9489bc01379ed3532032c888b856155d9ecd61d05546c51595449e28f4937b3156abade9a308353382191b1de02b90047e176f1e47a128bc1f1ea7c3bda0beca2a2fbb554d311c28a015d8029a00816bd36d1600b86d77514553da68b92a0528a446614815bc050f97cca9a220aa64b2110c97e3c8fc4a1ac54cb78d80adb00a7d7207d54ca9a59313b0633e17e2984033b662170e8081701005363fa11d8bc179434415926ea2dec5c0f64f91bfac88b297511d4fc8554f8df96640b93f21d2b285368b063ba910e9580a642be41b4fc9584a932a86595bcf4030028a1b378280f86ebdd2031d709586b171d8011d5d8fc140087fcac1f93fc0fd108db08322f142022f27e9ccf5321bae32a547e4d05aa4aa771aeb2531717812875365127c9af2677a11dd34a1379d86f253f9f82926552a42cfe1645c0aca2a0084d3b9f476020a00864536515015bf1405ac9bcaa2f29cb)
(br 96
(k 6 12 0x310b8175b518179f06c2808153b50a2c3a188623b1f55198fcd40f1591c2faace88fbe10ce0c0201dc2bf0352cb6aa830bec5c1993e489488445eaa763f69)
(br 91
(k 6 14 0x518442a214d129edba26dc808e803b79dc6c6f518bc44ec6f13e6f08808fd34c45b17c963303d442a9a3891a2b32da8422f11324b73f9607fe2f02a6c54de773b69)
(br 81
(k 9 21 0x515f0d0f1355f308a65482fd9fd161ff5b22ef52abe3243fed28a0d58416315725605016ad7e7774012a8645ab0945a4a7ae29dda0c531382c5780c64510cb4c041f378320622bb5f4d17eb9356b88baf05fb68b61155a40b179440a1b805a75d142b19b268d0d375ae6905456021ff9d41824c03565312afa882d351c192fe44fb008329a1b80444ce451a572d6374d41a81a68028911458f8611b81aad3a6b854a2afb05e9e892a8062cac094ce8a0bd76e801289351506d28e3a008743e1e82c3a5615814221d5f1447e028075d7ad233065935e9581cbd050de0a5f038888a3b3a095ed3fb34168bba0c9dc662f0286a6901878887fcec1bc04aa0ff93cee8a3f19ac55e9fcd68a665327c2224d1a2ede0b8041ff8b2944f93ba2c7e0b9347e7701029286a1bc6a56052680a2f9d0d0142f02ce87fced7c6c00dc9bcba4f86406c535194a524745de00cfd58fca15b4d31)
(br 176
(k 8 14 0xa1170e809dc25c8a940fd86f0c01874014d911f8bc7cee0a0b9262d1fa68dd3627ec3a7f284a6553fa54fa5e3277076320e08874763e2a27fc0e9d134548b48ba4050ab0406d445314ac45472582b063a17d3476530e82e9b299743a0a2205e154d25ab435222b350041a15cb6906ce215018d4359e8bc010f8bc142a139c46e158572c761a678146f8f6a65b1c228d436cecb01b1cae740a8147f96351a4ce65844111b8e828ce2a01454761)
(k 9 17 0xca7700868e93d628645e0675c7e210d611140d69519a84daf8c99d1602cb64d2ab486b01d145d081f92f9bc5e4d85d5ab496ac2ffb9d1853fe8b65170ceef1fa29dca9378d4eebe364e93c5e690c2693b4ebb594fe5198416cb553b802cd5e8ccca558b1d1883e4d85c1a86cbbe8fcee3285cfa552f344ee3fa1004ee760fe49a29506028a710aa1a833513cca3b11e4c66003ae8aa2a51d05f94d96c3419977441f28954ba2e6b9da2888fda41d1b844115aeb811910959b960045c3600684cb962854726011d8894a2f55d74513cfd84356e927961bd462880a288817cb1b1fcfc5e0bcc436771fafca828faa31b68a4d01d72d1629a8ce7f4e81c445c088c9dd462116814030c808e80a770f86402360bc2f06b907c02e60f9a8de110640a2f651f87d34c4a109a06cfd10589a2f3e99426d78bf2d127648025526858b8172aa4c2f2c26879f84da105cd80a2116bdcca0b8585f92079fa6c2d3987c668d028beca2276d217a8c0a3333465108145fb67f3480fd17c8d45c2e42c0b8a950b4f72c3d1f8146e19008d8051786f07ca89c5d147113806168782e95210b02e580b138fc322f451b0d63832d11d6115))))))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000000400000408004001000000000000000000000001, 0x100550100011d5049000000010000000000000000000) :=
(br 168
(k 6 11 0xa72543a18ebb1df4370ddae0ed94f21704cad38ccbc05907ebe9e9f8cc039615d542b995546ea72f13)
(br 152
(k 8 15 0x1467c2237048fcdf1b83e553b816582a4aa3c1276170ff26d1d85ce702cb03c8e810df625b5e14d195550d30422e50dc2e3b9f1a8163b5562ae437d81fb0fb8846042ff8a69f1fc85b2ff92d52aa1be61db2c4f97fc35e4bc5946944272fb1c3ab61eb1c5f65b96c3f9048f2512584c161a025c8261d28c684a1d1f658165102ac82bb892c4d722f65adaa88f3d65b34fd3c1302a475b28868579f2cb849f1f27dccba16cce89288249e1fd04e1a5f148be5e8f9f110140886abc770246a3f85e425a24a20f0d2d55234b2273f69)
(k 9 19 0xe5d6f508ba6f8b1322c5301a3e2b1b07109d80aa10a8e83a1b5183a1b850b9124183ae4831b130117586835cb4c698d6242a3a5c9745c170a62629058d6e4c45d146ba17099a805d2c3418daa81f09dfa3d4613ed121b2980c2e05d47de8d329aaa88802032485fae4a6fa2612051e2a6313b33791bc0e1d0221b3b1885d540c42ede1d24be93f04f4c10543e870ebe8de5a438b91db79271ccc350a8537d130d86a130be43f9258b85487fdf51a76aa24b1db61e9943b37199aca9788e2f909861eb537d8243878e96a2f128b67d2c8bd063fbcb38597ae0fab28d0bc0a2554b5dc2ca1a764491a1f25226ec2882c8f062fb0947d1fde5b04891db1c26b5d7011126f132b416639e44d962f88e27be6a02f2c26791e8265d1e8265f0617af81444cb17e40a6f2584d8e3dd71120f07414ef46eb869d8028310e59bf2b92cebd71d21bbe6a5fb84be4b11175501e221d022761d07a3e41ee584d8f06c51d6221fd8775cb41a8bc894a0f2b88f960ffc5cc16584cedae3791c0d1aba45c920fb5c2e2b469def9bf69181691c51e3d1782ebc80c3a3e498503e2b32be944d4489a85f2d723854471d0443a76d2068bf35c180c624b5305f90795da51c41b583c6c4c0ff892a32f479a47a95cb056a3135c84715a8c4cbc7a6e15d1e36530347626288a63fb0a97d22d20220ca153188ec362611da75d025b3e20444e2d707f796313f)))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000000400000408004000000000000000000000000001, 0x1510550100011d5049001000010000000000000000000) :=
(br 102
(k 9 20 0xee8b1dc56c5490fe8b27aa4b6669d1ac0b01e116cde111bccd528e008166656120580c92399ac2de1158662b0cd14bf21b4aca62d210b4d601799bd1c69976fc22891e4165babb5090d0066bcf0982b5b088b502239e546aa229bc850bed527d5b3311e73ed0b090fa561c6fc240a066d6a33cb4524ab548566b08c9848151714bc2a3c88f5511eaa271683c091417867648f0691c5e8a810b2248e2f2582c9a26155425e284bd524f90b64f5c9ccaa81509784c3c2f8b0bd1e49c68366f65092903c1a67518c5020a23d15024f254fe81a308a8107b1412c28e2046462cd1d15a73447611d8476810b08a8161d70cca61701647d1449ff5c0696f5c7a8a554095a9c6b8660bb28665616ad734686b81ff0a6fc9f45e1fd2ac261725d4adb649e3c96e9c37aad262b00b5c4d4e8a4496c5ea921c4a1702122d9e55aa7024922f3ca2a07241125b845e53954b21328a3a04161559c3a3b04c1712038448ede1a0747f78a52049262da71f49e8147858ab48354ac0829812287ff0b4f0570aa38cc7f6c95a34249e22a68e2812782f2432604249a0d2182de48137ebb15a4359bc56124f056090249d5615d9348680b2b2244f07d9129fb0912bee4f3f8ac0836c084b74138486bc9564f0a9a49fb1dc12d9025b29fb4504a66f38a22a8c130d95809460ac20940ffc3c540ad70d7d3f)
(br 138
(k 9 18 0xa710806e2569c42a6a1594e8e15693081916af81219018b404af4b49e1947a711e451ea3857241530b49785a27fb74322190a9ebe05e71c92b824dcaad20a8c215019ec1c652ea38e6534e16038490d192b615329b922aad234b2486d97d1584b46af8124e1388d1384adaf5140bc91848a8da70caf68d1598464270448e8d13f41137f59c8ded2751b4e12aa5e2e018740a2f0580a17a700a150d83b4eca2b353108a8f53b251a2b091c4d110a287f47c81f62fda3e9d6cc2084219d0245e64a46148622038545e0aa345f0a04814422f0d1b044c57c212e8bd2db3554152b91ce2329fba730a7886ef15886d25f05e7b14d39a7242cec22a9cb7548ac92aa5e43015a45a388b4320d0de5e5b4890da7240e91aaa0b6916848860fdd715c5f469edb24699cc212c92f00e035d9551a5e05a70bca7c919ea9a713c4a639e4e2324b96af848717907e9d88ac9d70bc050f9a80a176bd398ca80391c343da342a0fd04b08ee3beecfe12048a81229bd0241695308bdee9c0f46892071900c0f423898522ee2253989d8562f089a4e203f4122fa718eb9f803925e54ef66915847708d27e2d0315b88eec3708bc2ea527fc420945e9e691a5122117a57640fd2913c5e37044a6892ab4a9c216b8bcfc8a27cabd8179feb9f4a25b2b0d13)
(br 78
(k 9 22 0xf6299245c5233c8e530288f95392ea43b4d4314c1b29a2a9d44678b874363100e2277a7238a979f4344980bfd265d4e0d91c7629c967ff3fe948db331b82a181677018060bd10de8617f99f23b07d8a9b6088138bf6868f97cf23a2a9ce2a214cdf9e0fc91c150b94c4931099dcffa53814f60fbbd0ec9afa5e0894e1d1285c2c1e8b50d7a372f044a6f52157a11298a21dbf2f169f765a714f22142ad3925090c215349621ab8bb48083a2f348c5131895c691295c752431268d28b8905fb201059f57a7650bf948e2268f2e7b98514e3b0edcab8b501f67a315724c063303ec5a5e00b4e2b6416f9e9fb33ec868a8764d22cfa9b2892e482a0aa25170a5c87d1269450ee034e0fa9ca5011bc0f8a362e77c5e0bd2614494d539882a786e5c8e86c871f088311b9bcaa2e768e86c2aa98c4ecd30f8450e1d25dbe693b0da28348c45c3a1b970b850d2db2144e03fda4fb9e14da51ca9097a645715518a17fcb91ee4bc16a10a4cab736a4cd2d9570bcd22d508d279509d9b69dd104ad2ff36260546d110089425179de3d17c8422911453b26c4fb229244915b7936060c87c4a4926c0e5c5e264293647130efb88b85098bc228065f146c2f092f226629e15c73d9130e98a7101f26e7316862324b9c47a311baa82d27e97653b713aa434bc29138f2362991d8ab9134f47842f6af45fb4f03fa2d1b885678c8b46e8fed2f0645a217f3ba70905e4300b04aa1a639c42290c08d39eb1c34bd52c908f92bed56066154e372f479f73c8e127600719218dcbc341fffb50e53a14a6e2b93e8495592011795)
(br 170
(k 6 11 0x90c9ac97d0580285b7628240ec9f0aa7b72893f25e098c42e3f0ec863564b04094f4a8550917b779)
(br 84
(k 9 19 0x160dc3432711080417c90c4406e1844f4090887c925f220681f055d5194e42118913f20d2445f861786d122229dc487442b24bf804a8ddd1a22144bc1205c3114162882d121a422a089363f215de0b250d0fa3707e8ff61092cba1a4914a4b1f84236530d0997034bc4917db898b72b9dde43a1240a070f8681f8481c34ae2f135d238523e90a1307d8fc8fb70906e510d04978882609db95a372881d2521815e434841e838448e2f2b41423884243d2f02c122a488a42a2f050d1b2dc1a22a8cae0508407112ebcd582f150b28d39d817e18443db765048221f2e8ba0a90845e4113d0d3105f9238a25eab07d4e0a1a0848e050d01034e2013d01ac97d0e20d08975f5927a2f34c88ab0d1295c010b854d0292f648550d9a044d24fd37569f41d1342616ad3efa83f17858241f91ffc048fc313d34b79b9f425510dc5)
(k 9 18 0x340073c358a8f4d5b98a04f169bcf01a143454b8bcd5a0db70916e137a0351e9ab700432db8aafe728364eac6e2b9267ff26be848fae56fdebc82e01218177b14c4c2a4307f826a729c8422091ac783f907e4fa4b2ecff56074922953db928130129934847d570577d05febdab130e9351e12d2089863a3eb2824aac5c121aba10caeab268ba3d46567a157cad20dc50d40884c04168042ef70edba451e1204b1455a40b9dfe0b93e42612fac9850b0623b3d518548dd921a12bd69374f31e7e06cec04dbb745c3b55824ae62108d42209189ca0d048136e428ae09b7177d79950545385db9768d09c26f6051492a089e9a76421b487f68507f24b145a2493b218de55236e7d0d07625914d38e3d05868533dbdd26163b17f6dc351ff63c240684886854d045146a02c6ea9468fa8ddde58fc52f))))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000001000000000408005000000000000000000000000001, 0x100554100011d5048000000010000000000000000000) :=
(br 102
(k 8 18 0x144366f0590b894aa3a111fb8ab4738a684a65ed2248d7330dac9c4e44d0ac3e27ec868b6b83e49c0b2d417ae3292a6c3e064cc3e422c4941d64358e41fa26c7251a1448a6ca4e0180622390b10b0877531083a312c85c1721ad0945217d8840a9528d8c1846591486b1cd0a2409407ae75a128b2594524d271920a3ba85d4520b815942d2c4ea68a40eb1458623b8af0562167e0213a7e610e8bfa027306b29b09ae2b3f17f4b2020e1b01452b90b995ae3f0bf2056b8fc0f92fe8e40b9842d64ba734b3d0d72894c953f26819646b458a4a12893452508293a58a64b58a0c7c04d22f9f2d506db2683b4d059f87153095ae7ed2299c4e4134765c7a691c86aee144045219654bc5)
(br 166
(k 8 19 0xd61b8d23becd402d33791d7c0c3e1bac9146192402214ea0d12448d41d7cb222565466b008f914128025da0f0c9f6be5d331d016011b9456475852a583590b3aa2f4da9a189d2e8bc160a8bd4e0c462f9ba686505acba4ba690024e2f28af4be332ca1805b4a7daaea2b1a3064e9b420c90c6e4d9456459690cc9a370dd64d2466a622cbc5d23286f27ca64a2c3591dd74e261af99a4ce4010297c01991d40a99350dd7e332280200c9a660c741909b52858be0c46860088cbe9a371a988bf592e8022e05eca592306b78029200945dce52c17c14421600b424fae0acf4760b759c22b9f04a216b93b48ba9f52afa687bc9353f0febf1ba7c6fd3510d34721dc2c52129bdaeca0a8dd26513b591dc72a6268640e596b89cfc5920c7e196f4b1b)
(br 142
(k 8 21 0x440a84405dce62b2e97c2b19586b93c8eed721d8a6c16023f97ec334a18681d290a49554231be43fb472fc044044a6f459655594032fc9a02eea6029bd225945876c30eccae8a6954884a3b995f3307094c17d846649f2b266265ecb105ae5320d3301211d6a19d0e81d289382d3acac20280b322c94226bb852512862d7658a845f6ca4e4583f965019dc86dd30858081de8453f7272642c04534709c022549550b133cb869cc02c34048eca124021aee2296148140524888dd0b124524e032602cbfd5900dbc2ff608955900dbc5d4a8bfcdfa03fe86ef792989114958552abe2c896532f844492c97c232eab32611b12a9d012490c565f00b95c8a6462b249298d84d4a809cd32004a492995909a0d3f8a4290329c8a545e49774b3d)
(br 157
(k 7 14 0x7b29a8c44ba79199bc1f4480fcb8f40ea32f30484070c928147415964f4e6158dfa61399a89d2e839bc0a2bc1170a22a915682c7e2f3985217174ca2f48a94f5bd340523f4e6590447e250c8bc1ff0d27d2e4d0ee0a288b8bc36ec650a8150717afc07ba05313b5f)
(br 147
(k 8 17 0x84be085a432dfb0664b69735c8e6b1298fc59488fccf5d060942e2b994a83b756a9942c578dc7d7e070185fb48b1c6e2ceb49127975911655489949d2c9b25b04fcdd25a442f5c2ca0e44912f87e43e07e452a596eb5dea4e4b8565907c857821f25ec42d0c671584e82aab28b517e507b6791f4d01096badb329644b00d94b202e1159e8ba030c92c3e5f8df202afc2e0b17aab48fcd4010ad912f9660dca4eb10965d17749255a00a995a3d34a1e08b245994919b271e8ca9b21a45a75c2481974ca2b0f70617c9206255536cfc9d5a10c7ead1e928e6bbc69a21a0c224d09c0729aa80e32be5e0f80a1532b4ab47e59359f)
(br 87
(k 7 13 0x5948974592efa9ac028941cb20d57cb23e1a03f42016935f085e9d028b2256907d5a599f1e806ec348042a515e80a013ac8b09c24921174e16b0d656020e0d53e995f50954023e59170016127d7c0c01345657a15a8d327ea12f99842775786415509ee6c012fc482e2f651f11)
(k 9 21 0xdd7e45a7c56e137b58d430b497c154153322d70d76191759f06ac256182c283013040232ca309c2d2b55d032981a06b495a9900986d45f17d0c02349ec32cd7ba6cc25f01d780203b1111f09a5e2446e2f030fafab4a6088dc3532038ad5a1f0c2b1088187c61b5910121264ad011751d6427cd3228b3a808eaa52ccc814de0fea534b840d4653752c87c0a6f35194452c5f2c92cd613b7e4cd1acd286358cecb2415259ae4c661a47c5f6b6ba94073a00d7402c6ec2111760c1ab0ce8185d35088faf8ceb24516522661ff07f13e4aa911b9644a0c8dc2f9834e92c9f6e3350146b1992cbd8355699922412584ee06864d25964f405e8706064b0f806675f92cd4610f84e432f17cc207a105f94cc1a5b49667ca1167d41956b449a0949d42add70d01c1f182ad0d9d032288ad601d66c43fe07b1287fe452a8600dec03ad2aa4d360c418880d9d72a0c1cb235ac52a9648a29e8083b52d0648888182a294cacec41dc9d2d0642020220b030d07d640202e0237030fa58b2994f81575a4431b9940a139de457ad7c23b8759f0589fa148ae83235651060d430375c0293404d22965002c2ea0cae93ed62061aa5c224d02c9ad20457e7c03244be4e023e09d0c2a094b25f93b8a25e4fb4485e710284a9ad248a54053aa2d4225270133bb1d)))))))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000100000000000408005000000000000000000000000001, 0x110554100011d5048000000010000000000000000000) :=
(br 170
(k 7 16 0xd161ac641c01c52646fd4b00c0e830fda8061908507a6452587c21011d01c960310606213383e4197105c072201f2ce03388743ff2918a8641944ce9a452f110251d909ae44a54898c052481dd534a102e052188d8ca2494d4c8861ed0c0e0a0f9100c55164e2548c128b854ce323d85496aa0199d664d112f1340a01a0c22865502a67432f2931)
(br 102
(k 6 13 0x358860c5c524d12465ab2680f8538d9e28945ed72c813abf5404d2cf1657401494054408606226b691388b656bbc40434288085ed228964d22a3bc9d2e0b06c23f)
(br 147
(k 9 17 0x19d42063d1d87503510364b0333846442a865344e6b6533cce655d4d85299255d4ca591a86a48a3d341f603a658a6b16cc69b0a038b432431ec02494d270eca28b4c8f6513aa2ed45236249364e3e4a0d916ca13ec953600844aa339e9480e9933ae8784d7b0f6529143168910aa18b614842483d8c492948827db18ed421b078af27210f94296020923e075d0180554493f0503f428b149259e50ac942531ac7615073383c1d8b85486751b0f942174b192740f2c8387c968b55124524e94c0e3207aa888a61b0396978061f0e96210b4c3e4d250f2996a6d94a478e534b03c17d8741f32b33a80618e854a4d252901c422a5a0e60a0e354eb0c962fc85f660f01e960501550020842f8a9a2f1aaf888030f8283cc516b584893a8a6c84520e94c1e2109d924943358cf932944b4515525029288c60f25146849d7a9143004a2750a80cb45e01f64e488bf2922f554d00ceabf1e964ba2d214870411358369)
(br 157
(k 9 18 0x7ff0d2881a517aa194a05628323700e086754869450c5c00432cace3fc8510f295182925868281e9903a8c0aba0a2ee02550c8525a4ac6304e61a510f855129488c2a1e28ad4ce25194d2cde21a82f321502934d60c80582e90e9646f96707c0f91be4256b790d850dfe732c8a4067959c5a2922c1e5914e09bf403458ac271560b1452a25e489940f32a64a4f4050fa2e054d48a2c520ca2c954648a2c420be51a8b2551c28590c9347fe2b5f844bc2f1323ff088c8ac02053daf05c4a2f1b80b921dc1532c9bb1b61e0517948b25d1f5832225513b064ee3b07fa6a1d4f722c65905f02928bcb25b17002031746b28542b2d894921580474c716ce328caead71285403628548b064ca253b16aca0cbc43ad03ca60aa220e440559522055f275680f2c96ca2155f0da561)
(br 167
(k 8 19 0x350a42e210bc170dbb5f05e71348d4176361e1386d4612fa38170eb49c56a2f168326914886528c9745d788e8b82e77635f0f62e0547832983fafa6afc1ee19c55abf4eac58483159628a9d212cc8ebb29ac47aad0050608d060d62e1a749d62ad610a2850baf8be1a9d21632c469174d2be42033b00c0310bf91d462d2c8420223828e9625988b6283692c9c7843c0ff49a631094c4d8ec8e9a290e98c3d7c1c62ac43c6730d1814b1172141eb12e99c752c29a44631cc928ac24b62806218369074e2be006e2bec55d1f)
(k 9 20 0x2c4561d6ce9d58e98097c51b1b5c3ac18351c5ea46ac3fb6b9462bbf06654d40d841af049a01b9b6c1e31abcd4c369daaf838e6239a80fd35ab0ae80620d348a0d2c9b8d217e8dfa4e8181d7ec21904ad2673593a0602060a18de0c5ebe712e81da8d76935210bd221755e477130dcd7c0511c0c1930aeda8f8f1419346ea31586e9d357083a9b804631b83afda818031ab4d76c310a694d7e0bc6ebebfa330cadc21e0ce42c3611ab84b28a308bee10081afc32d61fc538546b5042d201ba9840ffda55e5349a84eba6021aaaf2eaf8ca0c3fd2daa480117afcc8070d1845157e980828429d078029924b4842c25d014466503c0ac699d3264d7152c096c5061e31b946a9d0acc65b72e39c29d698ac5a2f3886807c8d582bee18306a1538f0b0cd61e45610dc563049a1a7307877078aa83256b1cc0c3f61d4e64d5f8dc0cd57cb20e0026b0f03965851c356983c2b2281681c370ccebe59615d03cbf0752abc03c4a17038303a774c8a1bafc372f1685f675280965846a421a414ce015881932966ba2eb8af9a8f8215880827012906b011688b86b102b0f0817e1042070091af8eac21eac514013081900984356247a61e9ace8a5010c249452475d8c5e8b14d58d6248052a5902b0a660d2c134b6b30d794010285c19bb18f4cc33581c3246b39d30ccf06061a8780e26c1abce533a740fa642be2b0babe8a348f85a0f0b6cc6a830387ccfde101ed752918ce59078860c17e5a48a5908d7e746341f09c245354bc51d))))))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000004000000000408005000000000000000000000000001, 0x1110554100011d5048000000010000000000000000000) :=
(br 164
(k 8 18 0x8308b0162859825e00a2d1a5d0684f3b22be50b8d65ae2ea288b012ca59064525846c5314bd7ce26a2ec5e17e93d7db203f642d7229ac6e0244b5d22593d042af358ad7d620a828f52a2d90c9e5e712303222afccc02be716b8be4609e862198c2d7cf2370dc51d08c118142702a24162b0f010f9e5140df7222556aaaf88a5fc53901c9605a75a6628784591eb2f80964591f04b6b33815157e736a1597e2b178698a7a951183b88c2e4e3d452265470b39dc0e4f0b114a656022949e0b013909e8a7e36014949d0f55e07b50d858bf10856010d1e859fc5e2359016890139cb)
(br 167
(k 8 17 0x11aa54d07f21e2889d3246a6466fe6287a8e241887b3a44068043a3387d69e4e206a74e279070e2065d3ca8c7c0d4ebace38b7e2640cce11fb12a5339fe5c0344bc4620ab380615970f3c93ec1d19914ce01f15dc4b9d17e1d770591fcd68199d3a1e4e92e8ce24d0cc060f5199c0f01c3fd7e56520083c07299dc0fdd28070d1991462289de743c07a3ad01c3e592bc0e76a3713c908433f83e2b4d034880fd9746291030f93ec00a344300c882eb4e2422e13fc0522f9431382c4ffad38cb86a3107f235278c47b86884fe2918a1cb9f7144f038a4ce17189186229992f0551983e2f2335188180633891082b5924b38aabf4987c579bf45f6ab710565f8187f5803109be4ce332983e1994f38561f177939)
(br 147
(k 8 17 0x2150c4933221d9df61f48a68326998ca2bf2599d5e18f1c843e020b25291d50042bee1983caa196399270bf97182e421f066b602c29546b32397925859c6996f83f971e99e77e493583935cc84a8948808f8020cc3a154880ac86feab8c05cc0a80ce90d689a6b134d7222691fe59003428b0a91fe3f5a0f3820602894d6391f2e89105128cc2a8b14aa9383aaf00cd6323f4b00407ea9481d018b0a8fc848c14a241613fcd34c77591b984b98dccde24ae83cb36a08d8cba591cf88d4cc1528a74dd0b18e2464276b58dd64d0cd98ff144c919647b8a99c64aa0666556216f90c35c50d43e3955ad2f)
(k 9 18 0x1ed3218d0fd068381e8a712914275630a9ace251142010fd9c44e87ec8a71c5ad4d14a1f0aa6a24297142fb81e032c924ee1503c2a59a114bf8527125a140700aa8861901d0942579ad54526605246aa192fda2c9405078ced303ceee2c707014066b1f0052c0787cee2b451a60e0fad38849255781c1e664322198ac32109ac7ca92a48583930c89e716e98e864ff0324a0fc90d03fe2ac2cc8032681cd6321c514b6678a160be42ff25c0f91379d0d0a27f8152b50e0c2b5085452663e8c9186629991dc2957cbe2978350b288bc4d0580803353581e034eaeca637c0ca6d5179a8c83aaf458084d0117866d41c0115914b23c9145900c1bc4e3a642018046aa2ebde36a174321a0c979a8f86f922a7425c33589a1d10b4c052cd51774c3a0cb581a0797874d63e4c804d696aa2e3b47d8a22c3f65d8ead48b1284a8b45299169fd678bf3aa07cb24a533259e292cc5a1853560688d220fd9864a06661428d4591a75324edd8d6254f288f92d54e40117954b32144a0507884661a19e295425014f558420bc7f5502804420f3a2e199553222532aa210d4cc34e40cd0c3407ec1c0419ad8061b8a1f09419070fb545c3339bb3b))))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000100000000408005000000000000000000000000001, 0x1150554100011d5048000000010000000000000000000) :=
(br 142
(k 9 20 0x4902ebb34a20a99c862d2ab34f54f5f14d3a490283f2cd0f615551a99c5a8b2a2545a4b657139424854168e2b708dd0582a58a6e1087aea24b0ee1691a51b64e09fd417ca9e361ed42152705caa28081ffdf95f20df62dad2fc560d8ca772fed2c0405248bf45a4e12c075d15620d4ce4b1545a2fd5f00b1891015681f622c2a0548808bfb17efbc9c4502854cf93218b57d3c9b5189333955949c1f9950565a112f2452a4ac98b5c48c44856fc5e248152c1da743cb2249dc1e4b5500c2a4925888b57c056f60511df891246349277011ccb52d175c07926541715422b2055f1b1ac2a0524f5896e27a2898c5f6b979c404eca9e894da2808ebd76780ce2152f9682a2f06c5a0300bd7942c6fd88d120ac3c924b931688e289b0115b34e51181286d449d5e3d01050f446cdcf00107d9c4d23d2ab28a99e161589e022d35d9ea215c5cb)
(br 157
(k 9 19 0x19c2a4912a8c02b185cb60b8154433b19953d962483ca2230153c94043d8781546150052112808010f548aaa50511202cd2880c942b14405949d8c2a88ccf225b28815b3bc4027b0aa949d945c4f128546f0513c0407ad07e4ed7c1581c062d1236a020f2700bb38d43512a32b0052548938f64212a79caad1082ee6ce33d280a2eb86b1241e8a3703808016311b2c2a8d0f603630ab2cfa770042a1eca4f2a398672b10c0333958540a6083af86ab4bc158b8945a2f108736096d8d2a8b374540503c073a93b3f042a4ff5f116bea522d4a05670789117fc4a0f29b381d162e3b65886cb4197d3c042c0a81c162b02af8150bac8041e03a17916598c7fe0a2f9dd3b4b7e3fa940e01d4a020a05d1b98ee2b0391abed603814563dafc0a2b338e87307e8bfe7617d0c32cee9e679507eac9780e670c6d6e727a440fd33a2eb9e817251ee246e14abed7631785402cb4f17c31939ed451a05c1e015f030022e1f37959962aca035ad178954475028553c0e635f3b00e3a17294f6753364c4a0b8142f9079259d8c3b0baf4ea2acb0bc50a90d630a88c5f5aa74564f5280e5f67013f)
(br 102
(k 8 17 0x1a944d26f02207423ae3f6971030d4180772ab47e45271dc324202084de030d00a487e490ac731f8182e02009080af5ccda4bcd61a3480fd711646a5e8b9e3482e0203c04d2ca2a228a115938e95e058fd5e0727b53c406b15788828ca3281fa1a60e459b32938fc059a69179182e05165fce62c979ac02dac056a051796a11eb1fc186b0124a29e8d36b9ca67da25a69df1578f5143f03c97d610c061706ad69c5)
(br 87
(k 8 17 0x1e80a27946ed3a0f0d6e99e490af4abc2b086a10d332a8b5d63d06a156cbeb757a635f2ec5ae1278542da40d12a8c7ab212a556c0f0f7ac12b194654be023d415ba5b3d8caa21a40e0f5f2f1ee2d0b028ae28be01709c57ed7002be0b5511cbfaa69b5f34350287432a2009ac5f23e9ad46a0e17c04008285554321e02c046a690ca286f922b142a751f171c2d235385645d0c93c8ebe32816b12480dec0d628a8f805691096438eba8c2189004151434aed157c38b497c05b497d2a4ff17f14bccc5d289a49b010193643168a889388bc8a1a01050f11)
(br 167
(k 8 17 0x49199ec567f5687c629987c34331587c9346030914d93808934a944fe191bb2bd8786732a6cac52a34b27701114ac41e2af9981fb288643c0110c9e795f17c467e2b032109b0185dbf1ba293fc34a9d912241819bc1f424656998af450189e5157c186899ba866a24210abd7fca0855e8a511bca80828b2034bad28a835197d120be42b1032e6ba561505e8a0b05330712282855a45a1e4b06605e214307cb943506795f38819064b03c924b5f2c9e842bf03d7c450e9e5529990b280816a119405467114b428b0ad7c2a010feb1d12e2bfcf48ff105e8663835f7091ce25f91cf6210197d8a2fa2d951a3497d365608405065f9d0651beda4ad46ba1e19d140606ac4ba0356b141683692f8f8454197d3602494b17)
(br 117
(k 9 24 0x16a44b2ce029ee2402999ac1eba3fe28f64a6c8d5253380b142aa783f50c3be4a1678920a02928ba1e559f45cd44e7685c4a87223da8891289a89d942a2eafc2b249e854652302f921018b0657d279a84a862f5cc5b55a193c8c1285d0ce957afc3e6a4ff04683bd00d42253da799714bc0d3a4df21d21a3d41cb8568b2f4300d5e0795f23d78ae9a88b2f4500e082483d46f5772c8040a569390e447b028048aca00aeb421a915ed8a652f03c0235248865f17a62941e35c520c65011fc2fb2799f143f200b14fe55005da0793c9516f61ecaa054585e440525bb5948c002d246933f954860aa313c95d49d8d7cdd2c8218fed767b2789fadd2a4b64fd95f0d00d2da0cab7535d4906ab20d567fd43630cf43548866554deaf9780f19af9a457142c3d929649128c0228c0fde5ca36320c0382be1982d146b0e60162afc0cd64b5f2280267a60ca4ea105c0322155f18c2c146934c9d5d449ad7c1992d8d162b0a8587f58165922b882180b64b62785c8cfec61d40acaa200c4b42672882c23652f950ad010787c7a8a3507c74815864e0b1240a5e6602a58022d35f082b5d078840a8e05627c978ffa0fd54965c42b1afa48e164e90059c9c9f6004140671bf3599ea24ffeb0d0ce25e0b6dca03ea017846bba52944c6b60cc1add2db19445f8a13cf62507d64e3220ccce1f647ac052a7104ec6d2ca678713365129562c655080c4a2d2f23d7)
(k 8 20 0x7089d628857dc202619ac4275028433a0099e8dae38d0d3a05472bc1c8d2c9c7840c41b1d477e35b8dc23f90f0be8d6b23a74470cafd06422f99f647c51a54abf71b8492ba8a3adac0e5f1ac64a60cba82c0a714b18c563d83f600c68478b4db297f3a5d26cac2b150f1428b48928a6ea4902a580a039a42cba38d88fda82fae8299c2a2b58b140d0b3140d72ab48e6f418ce0d065d6743549232ea1f318390641ce84907528147fafe790a55967318ac7f2038ac32aabed703092be961743f97287c6fb4199d7c3c9d0f83f915a3abc1f0c8ac06bb2a7135)))))))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000000000100408005000000000000000000000000001, 0x1151554100011d5048000000010000000000000000000) :=
(br 96
(k 7 15 0x1a331c82d05c72ffd1f908210b8e49c656094d2217ad1ff08420f0ee1e39e2bf29896d7eb0426db0f840e53c735c72532392facb41a18fac627e2880f0b8beeb4212d1fafe29e400a4a7b32939526507e48facb65105887a3ec42b5270b8086611628b57e0cbf1787c5f18897155a3935)
(br 178
(k 8 17 0x1f4df0872425b1c273220a68e3e2119da853630b888db0f0ccb561945c2050f299c8745105d4dd2222d0a2c74883f5eb8c10672e223923f5a442c085d51476138051bb19ebacc4fc041ca4d663fe96f1c088e5643e53038721e1a088dc23888f81c06350760dc44706f937188b40d47d738811095ae622d6307eb046c64f5eb5c356b9e9e459b5c1fac31069e47622713fc5)
(br 166
(k 9 22 0x1a1b8c5661886a6e7fdc70086ebd058015b354777a7a189093c1d0ea07f97a34f58e18b98752f469445ca114c18c307988450642862e99416bb1455a860780d07a6018030094e84ca7a2230ebd062b43f61107838e80d2d806ec1139a79d8467307a6fcf0b486a510c845ee6b639ae80203078447a37650bc52ab1b974cb06629a00e0f310100701cea941ef1015ad981e930d03fd5298a4dcc252d01c1ea51682d8141e0e022d1d3a45c1b8ec61785e8d3d0a112a68bcfa1a230c53cdc5a6a17e41d1b83c5a62008b8926a002dfd7524862527a96be2583e032588ad45f12c060f12c07a60f80c96223a478bf60b138a2372f92e4c5d342f9d844d40f258445101fb46a6f8454b4e483072066b2d1d5263b1c85e5b882f4b8e4b6530d022351cacc7c06e23100bc82d5d2c8ac0241a385ff9b91a2928a191aab08994468ecdd753427a3476f1373511229116316af9c4f12880ba89241e051daf82c0b9b5d3b9062b088b426abc2e75148eb0a518356822bf35c98b57d8c188ac1e17960e05f4d65b881fe9dd7fe5b0b290b526288085dd49297d61a8420711258764b37019565a12c1ee949ad88c6e2b2fc9603d3c8e4b111686806079b8352647b3ebd7062a5b5028621eb32f8344f41b95665f164c62580cb20f83599880d4b15f21ed7cbeb0afb75b2d66620d792cc462588c5fc9e47a0b4d0f57c07a5f58d5bfa0aa484e351e84a21832f83f675f8e1593c0303c44346ae2135c5d63501e56471115f25f35c1766cb313b3f)
(k 8 16 0x1e4c7be1248c17e8734331da8381e212481d741f03a38b82f490283c031f08c26b89e55e1fb071d16c4d608290552a4989dcb2149162fc8cf3aaf0fd8e9e81f2f148c4428d2c98caf0e9c45c1ed3574b263072382e21491100a4202f58f4c61f0275488d5f2579e97d8c3e7e07814be3a00dd6453f078b4be19908881f96259241f33875cc4d3180e0513924a2424708af8b8108fe5cc6620283cbe3a09cd68a3d1765e481e10bac7a4ed787cc48f4b90c7a25f5b2c5c4d630b01))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000000000000408005000000000000000000000000001, 0x1151554101011d5048000000010000000000000000000) :=
(br 166
(br 104
(k 6 10 0x3665c46a74e61a2b3d09a291a9e87ab262135521e0343c42363a989d8618d65c6d8c9d10816b263c7)
(br 98
(k 8 15 0x188e49401f70e4361c99c4ac6234fa5fb03ed6c033395d68d53d85d76cef71506a0fb1262e3927cf04e7da30bbac498ba8d24de6892495d48d27454eae20780437baa68942b008953243125f847ea682a7b1ffaa43c4a6b13ce2a90fc8b2391bf42d0fc80259273895a01879c4b239112106c0675258bb2877bb3290cd576a6576431cd481ea303c6c0ff9cc68c6390890f1d1ca18b40f31a10729aed2d994338e58ea44d1cb8c983918b549ce24a525984ac71c9c52e9a1bf52e31df434d412ed8d4ee3905cfa311ce3a18b21d19e39129985c0f0c894ba364b97452f)
(br 100
(k 7 11 0x1c6e454b80e4d0d53cca2920c66158a43c332e3a7484f33108885cfa761481e590765d3c6c17017ccba782d0c230e8351ecba7879245a7212dd2326f078845307836733b590dfac71948cd43d16924e47d4d31)
(br 96
(k 7 13 0x1b0ec3d52172258c64720943a4b718ec3cde0e8ecc6322d3304a0f6523592a904f952d48665c42ad8e61723c763058081fb1d82c366e39856879c42efe320ca256ad08ebdc760b37032377f7b81e390db2832c67fd35)
(br 92
(k 9 18 0x22436393c5fc9a4673598920583135b2c906706925f8cc030fd9dc147f2b9704a0508c18e408c9a6fd0f1cd59e66b258fa3639930f60311a6ccb06ab190b266190460b8c59a8f983599bf4962fb064de5a2ec9e7bf12ffc836e9ff40f0c8449fe864e2851faa5065291593435e24d99d126abf0f01546112cc66c30f1d0441900d284df13583c02159bf41c5c2301a06473b99a4c6fb5f8b492724b866034d01f064194aca746a3949461afdbe4f2e357303233496b3113a8320cdfa22b518849112223977db4313a831161ad5d47d269d45c03d2f7e333aedac95e15a5f6c3461988032ee6420fe51a128b4a311750021e3227f4013b1c8b8a57d0be5bc2d0226fb0183cdfa192fdbddc6eb4015974c5aaf02cc3ad11064052e878462f9065dc6c0f3a85c0f06dd42fb6df2101e0a079dcde4bb7cb61652338d5d4578b82e2292968a4282c1ff03febb0d0033b66e50920a7881c3c8c05059a966b52d9426f1a828bf9598d43cc3128cc5a426200a293287998df62d3937c063aa58ac030383c27b50840e0fe90117c7)
(k 8 16 0x1d03198eacd41a14c4171b0fe86720bafcd736350b242355f9ac171986c623915c90067b5d92a8c2d150015b15a68d10084455360611a58b816198b66c0a078cc54c4154da4c5a73420a81ea910a694215d5016b22d3903c6c3a06c55424b17650cca12c805d61081fb2e86dd10c9e6539269f411124b2773924c4d1ff8d8a8b3365289d051283d349d3931290d4724d04d01168e53d423ff0b4931ca84bba9111ac0aa1319b032016524c32079b173b007a69c888de7f1d9945c50a68ed92bd2d9982e3b2690852173ab252c590557f6771b8d))))))
(br 147
(k 7 15 0x5de5d639a74f43324a64f23cb18174928ce9645e02ede031289f92c8dfa2f9ad288d832632d37c7a9907d420a2f6b07088734e9641c138956602df0f03f659c337d3a035a888a501078b66403b0cdfd5355f4598b0108bc908064903b7c352c9cc360740e5e0f113d03e0a248b80ee621795d)
(k 9 18 0xa80721010c825518788e7e6f8d01546e30bdf48d288bc3d6c15432061e21650040a66864548d0a8a21e3f7b1f0154aba298654a6b09f22566e18ab0f51a3884190a54a511080bb84893c8c297f66a643c4d489d4a60aa30fc847038040d009dcff2514c879128d3b88f772925085e5463b9ec52c31fe466af52a64149c0310a8c1e012294a0b0a166b42564bc8de1f01cb8ee07ca5ea42aa2eb40f02a4ca421a5010b6303206590f404660a87c1e0a0545201a31ac061b1af8c14274f46c3c6b07cce03269ab890a6c8f471753526978380f944934016487ecf1339cc49008fabd141f03894b206d8c2a8b2893404630a90c9a46df790022d6360cc88a4d710dfa3b965e4e245d32107d460da8c1c1f4900c843d2841d121e27466210f2499415747401051776307cee591d00696b40081e74228b2511b01835335aeb631120710949fc063a1eae8795e0f0d9243f4607c3a81924f48a3a5e03a8dc444234c6ea0f19c862f3d3881e3e061e8e671b50883c868f5343f913404235e0e528043d3c802ebdec2b5a031f13201f3068f5cc1c7f0fa740e039e888e33383c1d4a0a3601b0d1ea683b59c60f08932a2179ac17e8f54a514d0441fb6094516ea0e0446a0e924501d4a069141fb0f87b44920aba128227f02abcce06c107ec8ad33580329a640ace07a64022f5101d33162c888d932670280c92ba8e2281c060043e254ced83c014cc58d8452187804b20059d4af3a6399141f2c8050ed45280a6492032c8883e0303964dc4d712117)))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000000000000408004000000001000000000000000001, 0x100554100011d5049000000010000000000000000000) :=
(br 168
(br 140
(br 118
(k 6 13 0x50a2401c8894c42b712454a7aa05741ac54494440848358a4944a59123feac85848cfa1cec96b11f81aa7589222708a9e7c8c872b8751cfe50a47243f1391d62bdc52f)
(br 100
(k 8 18 0xc200d94c54e0155ee6312480ce27e391c4c24b438bfa32c9fe4fd1b542ab03f446311c938621ab08e4cb07cb6c27fb88fec05188d4fca715aa868762b32a8439538eac714da26f276d83fc331c8aec542aa919908db6911c8e21a48cc8ba27e9fe490ea100c14c27700decea188624ebd1cdfcf9320680d42494cb28069927d84e2aa4b83fa185d24b5e94e7cbdc907c80abb9143244e93382d0caa13ec0cac7b0ac0676313f1100e0f9acda5676d129c620fd0c43e0c444ac96a719c6230e782cf85888afcacb7488fc17264c213592c3b128df6030ec5653313fc5)
(k 9 22 0x1ab3628fe9b6ab155d164da2d120d04966a9a13126d1203711fcdf973912e7550085d37db04a6330cc7ee66b0552337ac80dfcbf028ac7f37b142529989fb69b6a93faecbf4387207c88a843aaaca29808ae650fcc43a0cc62e601a114e7e2b0eb683a22129b4a673124f32075125307f976872981a09318b3086261a521ca7569b017271daf439d13d82ef73104fdebd590b22507faf52c35aff4cf0f32a15522c50d284a6e4c02d2a1b142b1c8c4358f8561f31308e49a775312e24070f9166187269d808597e0fe80c862c9f93277284042743390058919acc067e57c8bf66200acfb74c808b862578e47b0e4636e6b010b0bc9c880bfc164d560b9346250939dc53390112c2701c504a96299b56aa1331ac662ff43ff7ba842c1d0ffe2556654455124284adcc020ffbbd0e1207e4924d8fe93a1438480f9398854254bbdc5d47f65903e2b32a9a1c673f88566658a1650914fedb2ba2c1f0380d128b0095ed40354803752c97e444ff2c29a1c2e4e01b2cde6b2582fc9bd122157e8346d799169c9cfc45a1c24a2430b81)))
(k 9 19 0xce27d80c4a2dd8eb94b0d90e6d4dde9ca0407459246d359883b0983572de36a48646c55cb26c96412d5ac4b20c580e0fec88c535839d809f96265a95dc13fd024e6b2a84902448250200d024707e804f69c43a7c7b0200824151396048ed3e411b06e44fc5489482f732d2a05ab94482ef98732c5765c3bdd7a510d70e537b99d2c111294c325aa88d9b4e42b24904130885633358ee6c574148809fbe9425084a54a22b037169b0e6123dcb4a944e79cb159610413b65b08c40bb0df8560ea08c85ff2b806230687a56261a8f4c4c27e1892c063086c0601c927e4613f4ef921fd20a644404cf592233f370c419058cf8c22284bfe6b189f86716770fd9e0b408673f139884ede0a12d0f3e3cd633e0d1b9398487069844eb139867574dac41a3b3d3f21cc222439bca66177031cc621eb58872a8955c16655092e2a8feedec0ef4d1458bd2ff84e5d37a074464470399806811103ad681379919c66191147f0e03258c41fa5c08e13b2b8aec3588df6368c84605841d9dc075cb5a1c627e188c844f437d8cd163f08902350501b7a0d3841159ed849937a1c926d37d8a6870ca552ba08ac92c2310ac927a320cafc57262669cbd3d05636a71dc0d8444a7330ae44e410d7be25d0c4072087f37a321883bed6f3f175d26f4e716de286a9f124494b61c72f))
(br 138
(br 112
(k 3 7 0x2d462e12580d7a99)
(br 140
(k 7 15 0xe1d0899c96509541ab12982cc64f4f9b414368944e7f3222416aa0598cdc449b4df24cabecfceef60dd1a4f36aa8717f369f84807b393c17624b04f3e5102d12567765836dfb3a2416491f2583a37d8bc1d54079587b96073f61)
(k 9 20 0xce8a57959440e278599657a54e20707eaa8365a0ecde2e63050e44fd13aa542536b180e3603c327d128b93c1383fa8a0b395501a2b278d8740e5a822841e41168659c390583596bd0345632230d4b53c050b505444457a1cee8249378ce4b19cbd8c124576adb962b8ac4115ca65ecb31a784915ab93c4a9146b38d9f8050b432b927047068c8b5040b82c233a5c03bd10406b9229381c6d32b0847bd13ae4b73098c4e57412dc27c8dfe0e477b1901c8e03abd62338da17f89d620ec2189ea08ce3388945ec674cbaaa8e2275e9840fe88904da0a5e13d580441b0e6d16a08fe46c2865c8039fe55e4f90be6f4af714c83e4e63370140f219540647f13a1b1b0c38039788442938845fe43611e96a080396a8422c212bd4c859726d6490c9b3d81a2a864bf6e74102b08192884e1fc5ff1ffdbaa8a2672388a0882673448e77197b1fd0a515e829780e7f178aa2f2b8aee90d844a255ef55a085a7857509fe56e5d938ec0ff9fcee0713d162731884da4393d1c0ec213c625e675a84f3faddba5e5fea1d1c15ceaafd1d9786757eb55b46fd8b9839e85ff33b74862312cf89fce82388ce21615789e35578d8ce22308bd1c5d8c4bc0d3e11c36530c56a1dcbfc46e53b13d03db5b160b087a3688584616180fc4353e0e3c462672f478ee5dec4f0676abb4f505fc6e2093848508dc3f35207f8244617fd960fb993fa7)))
(k 9 22 0x6252962dade548556f1b6249cb78e590e3c2316086b18adaa4163217f5628b0786ce171330b32dacaa43fa711116c8f92a873165a1886cb15501436b73300c671b2d1adc65c258b50e4718aa9e97d3813e40e89c72708fb68844964f3e3f0580e3d2384e11c963b5497aacf8d41ed89fd38893123847a7258c459b6939fe2b486546b34a35a07f84ea58add556f56681fa490488e1435f7a781ac0649678ffc42ee9d0b042ee9db12ac9cf78d289420710bdcac347393c244672068e58a5e2c49c2799cbca213e4c61610c9a9e33446c2c60239b144f4b8849a0216b8ac2de22359fd9e16446c2c6338ce66c5678c4465e1a22cbc028f318f6cc36e2b3c0fd64831ed68a6cbc4b588c4a603260a00200544349d84b113cb22a93c3fb665b2cd265905229788a0177966052986306b0809386630bbc05120fa8512009ac9ade1a62a26cd3c01ca2c202b216ea00814c2c1a2d27612dacd8d2a12164b13318855b162cb8f407f81f2594b8f6cce25f334e0050f1c8c4b197164391bec22599902d9914be9c4556ac45e394798d867c22b082a89f275119ac07523159a0133d8a7934f44e1eb0d3964fc21069348a005445e01b3cd62dbbc0b2798cfacf4db58a1278fcfa56077f3684aa53e178b4026b3f8fea1179acac9fe13e6f6b36baa88681fa23611a2073ba3813124c919bc35278247e71b322d388ee7086564904a7b6c492188c060183d1c0f4995b08fc3583c5a030121602e7713ac16514f046716d3fb3c569cb)))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000400000000408004001000000000000000000000001, 0x110554100011d5049000000011000000000000000000) :=
(br 104
(k 7 21 0x2a49e7d318621891f762b32f96663b481fc520ff2ce690441e76cb193cf69c69351b9f405f943b79658c764fa7790d2ccbf0615dbd2e11dbcd654869e81acf6cea5a4027dcb4f9667971)
(br 140
(k 7 15 0x2b8242744b18bc6365a24c4723545f92e8e59631a7532c42a1e658b2b529b2d3a632f9acbb4e8e048bd06cb21044070d2f9bd2c11758c53e23a24de315f1443ad51ed3818a3edd7064f28a9f2c329bfa512e87f796590b1c8bec210e81c2fb22417c8da0ff1949f247060437eaf1d91eb44e9f1b5129f836313dd69f1b53e5115c47250b93e45b07963901)
(br 100
(k 8 18 0x9d07fc46532b89f20ec148ecf41f7d722ff7d23c23f315e04cb9381fb57dead84e8f0b08c12bd2d84e092daf51f3534e038233b09f98150d8ea340d94c942a2eb616e9ea4688245fe7d548ec2e145682d7b521335046260b06df4e57c4b85fe791c9c69c1b96274ca5d14cba0e26032cc180b70e7f3d89ca6fa261bc36ca11aa5d4978d35085231396cfa320f9f03fd0be78c8d43ec242a23425d447848f4b60e8c5d4441f4ebe3eac9b831388765c720765c722ff074e21ca98c4643b27ed8dcb20a7538e0ecdcbfb0daa48cd4b13c812392c82d5227af9d84e10ebb2e79b338e580d5987f41507cb9e4745a8a905af964365cf22d8e4e39632176cde63537a73303bc7193791c5346b2cf143843e88251f2373d471528f90fa72d)
(k 9 20 0xc8d8dc4b0df59642e048da9657018070db68a56c5305fecd6d7506d1bdf35ae806561b54c4687149bc762da580cdc4c0b80c64e4250067665233517437b289c561e594182d0a510743794c3c1226b646c385b0cd5a47be05f2cbd60b20fd07e43339899189fa513517ff0a6e43968b60b39506094066e85eb13011bc11078740c50a1323350708dbe590eb6d2cdc727a9e718b236891b6fa5b2884e6f47c8c88737a3e4b405e75063637fd060133a24cc270ea24891d998233b0e8d8b6fe320cd1f25b5a0949712591bd863b224de064b1b41c640c83dd31269b780801894381cde5a04ecc1a2d27c763145463bc9c7fb428892527fd4434be0d6292527fcafdebd0b10a2a1b37ad84e3ff8ff607f43477af45fe1607fe255f3bc1fd138bff960782474a3d5215d56c5d2d82c2cd883fa1a852fa885b04a34a2beb12c8093e40910427fc3f21fd2d82c35962d8120b5f078becf4530a90a17fa88a2b3299682f1c398b46611d4d9944b622464b26f0645fe270d16c11988e56552cb3d6313ac3010bb86e94eb790e53065d2dea34714d0e594498c321af237a71f4c63d0526d0485c6419008141b2763b1af8dc46bc80db19465d7c6e59839f))))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000040400000000408004000000000000000000000000001, 0x110554100011d5049041000011000000000000000000) :=
(br 176
(k 7 13 0x158a43c3e034780601b4c4ac2c64d0acc42ad201104aea126924018a94c018a9046d44d216d0ca41b06c1fb1fe83c1c530da840dad82a53234306d42514d31023851cc0730c3cbd6ca24161188aff07a15e65b439846179acc82292f041228797a88db18c6373f5f)
(br 104
(k 7 13 0x1568f05bbcfa0dc169af731b49c4211e9a4032b89e292087858158a45e9e4d349189e25bd373ac7a09f254b35858c013b894320f130b04dee6e3602c231489aa41bfd15d6c61e598dcbc442ba945e0f132182637eb315f)
(br 100
(k 8 18 0x4af67514b3cd64725c98dcfe260b16c86471346ee29e043510b208c58c9a06cfe1fdb189a157d5b278c61d0d919be2c83fd36ef836b62363450292893c2c4a5d1b12586426180fd8fe5b639c38c43d9e5181f237f80dc60dfe373a2239d0c260d85df4c6475b2e14cc49d0994f7cde188742213070232ed925c264523ec34416d1b3d06c8e47fb8cb6970782e411b616412db18870f4793c4a5d974505c314d0e914f4088d83c0e466fd15e9a4709893315a874260ed2084a2370f018108780c4c83be452c8cdc57c20858741b0e9dc058d98d1a820e9f52408ad56c01adb1b4abc1b2d43c1c5b02cfaa900c561282c4e7fd7520b18c65b208ea8af80fd86c73718780a8724a29ed7d3c2494f1c0f0d81e158d81bcf07d68dcf5a61584437d3035f1361)
(br 112
(k 9 19 0x1b5704e9b339ccdba6d12286de4335595c25ba98c1e28cca1f9433dcc607a1b3746343a81fb089dcc72e1f96db12940fb66859045123b3c8713fc1feb348e272d73d4416ae0383f601959cc4ebd0f24877064ac1c33ec8ffdf758ac0c09c2fb430eec914df06fac8a0fb0bf43c43c28878507da090e3680da6cd3fb1a4ad8369b0082c0b2518c820b508780f5b00f44fe375703e253cd300c5dcecd0065598c9e0fb5b8d01907dad8049b339cc560331b4df55c573724d7a4f138cd048c4488c05864906d124497e42b00bb878490ad12670187ad805841b3f86131a18366e018d0cc6f36894f28c06e9088c6010580d840fd924ba033af194e965c34c0c0e01a480f5b4100b08068d20986246b248ac068e3ba1c0203b68875b00c686213b2fbe07db290c8d9eaf8165131912522d4624d511e8dc16ae2b8dd2e6159af48d1e31c06374483faf62903f28f128c712851b9ff4923ac7a0b5f5094c771b81942cf084af1a2f8dc5cac0e928852446bc97c1e3715faca7d4448192c148792c42a529888ae3a2eac4a662258521f2600d85623137970522b2f87fd5157924d72766b6d2149acf6510687c060a6d24f0708ed242335f71)
(k 9 17 0x2bad8d8b841851d0a5679f46c1e2e2d442ab8d8b9b23ab72ec24d294ce05f35a335902c048d68c381e01059754415078449707f27d55a2423d636814055fa0680fb7300ed9e8491b836610f8d208920101db482ae30a880e030a4c21e16ab81e6181c1e360fd828a80e1115d1a29208c2a21f123a9e1083da65580c46ca1083d0b12410f74a3ad596c2c28859b45a23a303cee0a57a94e51580da61ea31105b23f432931fec3bb48e0f16e945b511700a411296c7b0290626b50a449d40a410b1d14a2d33e47f2e50df4a1e2182ddc138fe5b6e5191d54b0e0c8041e10e36615ba50842c742c806611fc97695caaf118330e2e5281b5a8fe5ca877487821f8ca46e8c0311a1c1e2e232ec62245b0715fa39ed8da784eefb347a0b0cb7e3d1b82e153c0ce1a24226f224226fdf1183c1b01a27ad8e5cc41d008c4af0382ee2be5100c6238d7c7b0f258745f315b9711c2a05512e25fd31ce25c2b897e5c153782a6f0283fac9a6181d7cc53c029ec861fdb1c5c610bb27ac170e92649598b6140f49875857d8c315785f20d0f41aaf07f57ca21880fe86e435f170eadcb8894d148c42b03cc414429e3ad56a53087f4611b4521e215f631169)))))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000400000000408004010000000000000000000000001, 0x510554100011d5049141000011000000000000000000) :=
(br 106
(k 7 15 0x53873a854ee1d0c41e0e0ee8f4ec7039bcb414af51a654985c5ab629c96475b451cacc2d278580fdad82d262d24d3c03af0e42da1a4c9e8a0d4fa8b08888761044c7619852474720ed0ec34e36aecca7b129767b756333)
(br 84
(k 8 16 0xcf2b6893a2b3b8a8ee92290153bf4f56cc4038a8ca29058186f8c96568d63a259c8b273158d9be62148ee2a158a78c0b7b2588c98723b829430d0b029e3a70d9dc12b65a074dac23283fe8d299dc2a0fb06c62689753623262d230eac21a85d1a96d843c744b38c741d719d888056f068f75a079bd850ef31b0de87ad31370260d90a17f85f269110fead92e693716d98854304c620f0e9b85221dd8dcca0a9946e03e4847fa0994c7629de8543d6ca72d0dfcd561baf542430cab60a858dc748708d7f6761bcec3a2ec0fd0d2dac8db09980e764ee66931692c153d8da9c6e2d9dcb22bf3453486a1515815ab23d6d4e59054d4ec727b6151)
(br 98
(k 7 13 0x633d8623b7d26914690598e1326be9fec14a1892290add8c2f6036760fd7d0d17a0b451881fe63258c6bd6107f67d33eec4309ba9fec53998b45d936398e6f671e2e9b42a0abb88a1ff29af447378a40e4b25c52451b00fb03038a8030786dec8a1561190548e532d0de52679f5ecab12bab442b2633c1e0ffa28df2310a94c0614862de530ae386f96db1c8a1561335b)
(br 142
(k 7 17 0x492306b1876615d846262909022c33d1aab40ec646a032c9e8b207dd6869e64ddd06e7cb9318b99f1af9918322d6110e57cf0ade69f23479268f0f53e4652863f8c44a2ff7d012abe506858490bfcfa460bb3)
(br 92
(k 8 14 0x59ae87ffb58e85247098d86a27d86c6f568ff4c4130e8c40323a596a0e048c5b629138062936f98d84504ad8d69c031e2b6260b0062507bd90c9f750700c0e562dc3b08c81923069369dd1fa4631091588fd2900d6c8e5a00c7fa2e81c0676348d40e036f16d0a0336852234284e5cba361a9a49603470770b21cb42612491761aad4f81b0888ea29508944501894ec1282dfc369183bd8cfd03fe67e87b0c8e21da66d2e9183fe2537cad8467d0996c8653845bc87509d85237763687fa6f0d4475aa73133)
(br 88
(k 7 16 0x4921abc2f475b21a73c26141d2b81f6861b00f029bda5730a632e03a1c04abd15ba5b1d34d584904c381c6b1e1696526126eacf855b4d0476ea18dc13cab323d524989c871283ed0c7b0c40ff3489c4fd0bfc0fb6e8a817440f03c623a69bd2151e12b74e7d)
(br 74
(k 8 20 0x76848a4690c95a6c65348a5ec87098a41326098a4130909fb4d376348a4f619572302e130c9ffc22c290b4e6ee77a85fe4d948a7131261ca7696502a9b857ab9c128e85cd293650ff90e2904c3a4dae9b852154d998b42904c9dd82bec24f7368d24c5c86a60a8650ebf16abad819e451bc2c39a42452575ba914e33150cc0e3626ca633a73485fe064a50e9b37508985b5499464034381c36a106e4c445ecc32afd76194523208984ccdd42c9ada3c4df4175095ca12b8a5bca13280635f71516c74328ccb35a36624d)
(br 68
(k 8 14 0x645287329b85b61108df5c8c81e98370f019a89d5d84924ae1b94a589b7b1dcdb7637b28ec52663a994654b03c4b2694f4c645c0f01977360ca4ca62e150929621159ec660316c5d94d32e80d0e333b13a26522201fd1badaac4c2a33cf625018ac4c2aca1194c0915b68259d3694e1cec13570129def899653e5236048a4da051646ef69306b3e5d01d654c5f90c6e35070c86a66de1b4240f1a964ca767b2b8a456ad994bac3131b1940529e780cda271531)
(br 198
(k 7 13 0x1bba8ac2b2e81a336529e7c8a03a3b3114827c83fd0a274e03b487f42ff231d44e8519826852b4cd7e3fd168678e18854a65709cea499d4573c1f93712e0600d4cde024646e3fd16d3808d38cafc6e9f0330ef1038227a3fd1b0065d57cb9987f48719abc264994f0e0ed784f3d156c09064933e0251f262da74d)
(br 218
(k 8 14 0x4fbaae44f9b9a65c075a5d44ca90d25d234289d580ff0fec234afb09e33d866db4dba8c7079a48c2f9adab4d086223302ba2327508e0f379bb444c6f568263269168dc37169096a0bfc4ccc439e8c46e5c15168061b06c1e7b2f3e3789c1b4f9bdd42e0c8b744330510ba29313869857689d94032915a75b13439c8c26a40ff1b84b87f69c9aab098dc15148446e1b878268e864b84ccc9f095b8f)
(k 9 19 0x2284dea1d1fec2902994fe6fc84c0e85dee4e451a94d1af6932850e65bb04c5203fd0bda4a328ac7b46a149f3c8c14915da3da70be4c31e638f41d476bb5c918985f28f2769c0c233a89c266525ad2a408d58cc8c3fb0460be4657e33abcf12a68960f198c4ae098742e56348071934d3aac1ff99e075383c6c746f312910e294fd82933168dc9419e984436a71897fcda76498a414a95597424c4f562503fd842f919e6f9329b4898098c92866ab16b2817539b1d819c39a73c1f1b0a0b82ff55b6d3a690c8986d1c67cb984d2130523209b651e851116837f9747b9e6597309a43fb4e1201a4c1dc38ab616c899274e6909168692343028435302612431b16874de6257d10123a3b249a41b379883a3b24a285ff128c209192164c4c87498645a099a4626f290b8065703ec62453b4300626330da391a77368dc0a1d9995c050495c5a0ff04e6e9c87199a45a9aea1d91466290a66d3d072694eb503c0622d21e8213bff452604b6e783cc4556c4d0d2461a42a46ddcf06913229184d58943bf4746d6503ca669019d87a620786f27cc444379e8593013291591ad13b0ee9d0c071884c29a726ba8da1b149240e2a04e14454f8a69c246402607a725a1c3fa3109218db13a199f25275250561514a3824b56c42a1c26931285613af199190e8d04b4c36031284f92b8a447538499f35e6391cff20f5b37f3)))))))))))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000400000000408004000000000000000000000000001, 0x510554100011d5049151000011000000000000000000) :=
(br 84
(br 140
(k 7 13 0x258a77b11854122218d6caf0b28812290a8e8526d3e88968292d0d54a5111430a2b31d01014868782634f157289b82156c24ae51a71b83d7e0dcfe293184889d2048898c04eca729f7c49077d7370a3189c8c07088b4162a07fab3730131)
(br 92
(k 6 12 0x36ab45a04fe8d9be9537264daed4a1b0950ccc5ab613b7d440210c8ccd01a24752195c4a26b60d2894a09142a555998b40336898561)
(br 98
(k 6 11 0x1ce250041e255b03794961581601d12e9ec6c7229c724e3fd96d5a37b308a5d0be6cc6a432def84327ea9c3b539056c0b139044ae70d03caee702c1a253b1b0fa2a413961)
(br 118
(k 7 15 0x1366f01af1eb008192c2912ca6030bfe34ae9b294129b4500cb85b529bc245b570581f1a10ceb1a0901610c31a5704b1a57592354285011d142026f0e9362909a8c44ec07c68ec16574394a8d05b08d81e110ed126d52f59bc110a41c966f3d31)
(br 68
(k 6 10 0x622906c6202188e4b4130ea3ff73888264d1c998b467c8edd20707a469a03360264d013f8b55c534a134cade75218460581ea31ff95c1276363ad0c11845346a2d3d31086492b3915)
(k 9 20 0xa0ffc4acd0982a86660aa6c444d388864da78529c1a07d8e54626af66cafca0ac3c39964c41d4b1b46c290c45536232603e4060933826258d03626d5a507631099ff566c05234948d508a79d0ccd6c3356d420d130e83a2a209c89736048ce0a0e84fd41da6c1426250b10426e704f4e5397504261225024822399e9e6d6ccc19824b71a41058b63b058b7273607ec091d025460b3b0ace454458403d04a4411bfc4d5b058a813e79b1c81546ad86fed9482ada1e39433d10ec277038346728e9402b9ece1257d50542276148ec130e7795d4a0e528a4229ab63b834b63d21cd5a7571d45243250b176122526b79699a9b20897228cc826115146090249f54da0587482e7268ea0a71935aaae139b452122a1fe4da451998412a62295d1cd16fa709a1e228490a411d00b2e213099eae250bf6850923d38da8d433b1944532b08a5b63d3686d3d4d0ae2a41184251a76367ab7c5207fd731ec2bbe5db662b60204c24132503c9fd095965c2519daa1da3809d50eb0d39693433518945a368a41e26828a94eae860986c0489b08b4414d9489b4213483a26f3aa6c622b261e89cc20199c861d90c0f1da69e984544d189851a436d12e616489e9c49cb934c66c048c19938851393e52602368065d33174021b930130a452d0fe85a1b0222d128169c26b96f8bfc1b0b41fb719353b4e0216354d66d52d386da7428085d4d83e9c82851114e029a130b4024d0b3db3))))))
(br 92
(br 140
(k 7 13 0x1892c075710872b08c53e85dd27c6fd84f76ac369345d1a461d91d6a61094164d174fad80a9c290382fe91ab4a25b172ec4614d48afd1b4353e271743008de014480d3f66226b53e6121110d66d752354a6f61a1c6f070902c4a232908f4e31212d)
(k 9 21 0x828d18a2446906242936868f699409c333a709b786817008661ec3c722fb04934738669c72379a9cd72010fcd5d681fe2266c2efa5485c0ff2723224292689d535a07f9f63c2081fe163109a885ff87fc0300c8b361683fa1119a093a1d0286d7215c5f682392703fa0117c918ce1c8b48c39375ead51d89aa63403a500e1a818e4fe47366ea3e26ac01f6b951aa694011705f947babdd0b26c192ec123b9b10c02eb1319401a9ad2352a3c16fa03d94a307fd76ea0785e3d441ac4f52a50166ca5090b099f4461ac20b81fb2ec5d368a02e1b4e85a2d6a7c0b859f4512183eec63ca03f24e17c86245578082e014d8026f0cc32ba672701f75a5fd1fc4299d3623262ba6c64664d80be91cb95217528510b8da287f271dcf8930c8d8ccc301e02a35a28cf9ff41fe83cfa2150ecd03ececf62ff03201174d8cc3fa460c8b42b8cc494e2d6f1984e023685c9a42d48323337a241fe0b9049c8f1ecc09a1406324d808cc1240a9fb33218b4028a018ee0f02998b4bf42ba4062414465a214999fc4c2ede4980c1e191685200c045a4245099d806314284c322d8904c1205008b432068b43206de0b66c198d2899842aa5462b4311144da0fca140451331681204eda7c646e5caf5f9b61f966a74cd048941f22484726191d7345184406192bbd8325775f71fc244a04998981e4b018cc12578880107089fc6b3fba8245c4500d3cd956bb235ee2584438d817dbf9ec5ff611a2138ea124c9a2906b78254fda240e07e4d61961499125a479b095425283c428750a2802bb2ba8412c2c7170b5b))
(k 9 18 0x842652e9babb941aa152946018655c1baba8e6c12528ae1204959b73649271aa6e110cc24498cc1f1a092b0ec4a920f45d074e8493a2135a34fe497501d3a57370ab624caeb9198ec130a8233c4e415b73af5440031a461bcfe3fea884eb560b8a4fe6f8f1da84dca29a298a64608cfe3b37571ecea328ed427b1117214956c1c6da6e4e29002cf234da96aca11670aa12755829a5935b090bba11488d261215f6295b1192deb480e00b48ba03a756d843d9d4760161479354412f6e6cc2510da27c8948c868f28808566106472010967944010cbac9ab8134a4d8ffedf26da54a52fa2151ea70ead9ecab0646e1d1ecbd1934c045c68af50e13171b024eabd5284e0fca083d412da75b5707fe3b7a85c271900219a70dab94e1739a99723febd486bd048e6ac3b3b4ea3b5b6e8b6ef6e8e8447b8e8486c16c9c04fe138c8dc5c6b1e2a2b8b42bc2a0811104cc1f90cad898a72290a426b09ad8b99a1329c2e1312eaaf4ec8f399b08b520b9041089d146bbb1ea209fefe891857a2a5285caebba11482a760aaad44570ea9c62530c47627ed3a233600a0931079b844544d098dc4aa3260a4ae53a523d450c4d8c43a12510ca122a292d0ac13aeca62e315b16c3b0ffa191e25048980b80e4b3d8556ada680b48560ff802aebb5989b53188a6d1438946276a501fe61bbdd7d0b)))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000000001000100000408004000000000000000000000000001, 0x104554100011d5049000000011000000000000000000) :=
(br 100
(k 9 19 0x27c26378feec7633af4163707cae7e773486f91894c3d3f1b889541b4fb4cc2154f4c2e64e9a47a1a77077b04665196ec5cae00d767e5749a3d3406c3ff9e0b3a99472763f8e8a89a22d94ee1a371ea7c1d93fc0fd198dd1e4d551f82823019d832d9438744e390ec8d1f3e5d9ec26ee4a92a46ca5208de661018cc4c9347a6813d905a54a13389aca772347dd82fb39aec661ac78e89a9f599660dad0fdcee42a81a3c1a09a39c806cf4a89a3f5d4780a7f01b3dda95478c49329753b091921d348243fa0a8c4067a53074750e839dcae32098094e9b4ba770702dd95d54793994d7a8b068f4fc29b9839ca8e6463e650d47b247a09309dc093a475094c2e994ff2a298a8172709655d67c1f1d85c76af9fc4e1d08c4c5f2998cf82e3b0ea3e88408ffc942abd3d84a40a582bda1ff1b41d76ae8da174b750742aca11894fe1f3b092dc4b170f97ab10c8243f83fd62768c9e45c9c093c865d4caaa118248b29824ca9f07c9423a1cde6975f3b370c472235b8ec3abd1b86d4392c3a32556519406a7594646ebe1f1109cc159974f253470399cc84f91acd278864620c8cd7496b173091d50e265e40e3d498cd740ad195218a105039a43e77148242c31378124303038326f992c4720d4d9e4ba8e3cc080e24cea120b5c9140305cb8c90d1f64e088d60a81038e5872c768224e0fcb08e6199cc3fa120e85c237a3f10e053b0baf48c7b368643a654fcec3b0211f7a21d2a8ed162fa2ccc5f119941)
(k 9 21 0xa24e130582a512bc2c262747f29fc11e9dc04b23f0663727c7e77738e4f654161b82a2702c2a6e07ecaa7c7e12137300e123717ec7a1c8f5ce0409f5f4393aa8447e4fac866cdce13813aa8587eda37730966966090382c76130c357cb8fa7f04043d04c0a251482647f9b8447ee62f85f63f17dcf0413331aa9f5f0481f25901234acc81f91898721617ec160e4c82cb2811ca39a8b25301f3b80c3974014cacd98fc591c80d023f731ae58393984601279502e3d0d0ae2e3f0b20200998fc140d1e8dc56dc2cd1509d44c1ec0a3973009e859014d8587f7a5c8d4563c68834f4022b8ef3806d91986e163f4a8072aa4c6e163f05d3a1dd97389b2313730088f0b1f84c03720742c263f1ea74e6e70d091820aa4c2fb27399ac2c07c8f5827e23410340b0995c4e94c2a16ad09909ac6f6e353063d441b8441a164309c167e1860e15098f73c08426b0053a127f2c48a3d1a9ccfc750772701018480376bae6f3e5b097a01c2ab15503f6d45a98a4fe65018fe2a0fa3ea83f93f8bcc9341d238b2bd5097c9f9075b807f938a4af166c5425d37c8761544ac40ca92cac41c5303e4725f3ca3aa87e250b72c844a60ff05648e55332810b8680541abe0ff01ac46fdc092c7c0fcb283f07f9346ab140ae848992cb98345983e5d68e03cb0b325de75408ef3a83fd62125fb5682553688545f0496496fe3f8e42a3a179f69))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000000100000408004001000000000000000000000001, 0x114554100011d5049000000011000000000000000000) :=
(br 140
(k 7 14 0xf2a903e4728e1980bc24b07af2a92cccd1c16aa449b4fc2a82c147a03822e903aabc8f231c118c0fd25c9cfc23a9a345d3a9e43e113f10c0d88bd58aa4bc5f05659c2872cac4a4359c2cbd20500d5f673148bc35d98263de4962f8272f032ea04cb652a5020a2f94888da2f21c6fb179092c391784cb1078742239164bc268f90d2d9f)
(br 100
(k 9 20 0x23a8d96590e6f4be9708e5d711f0760a578d57238a0f887a8e2d80e378422cf5c6e20e0776f2a271d5721365ad8bf52b19f1728e2fa052c4b1f7080f59d8a043e0e04db4ca3516b62af2f83849c20e92c130907a34b2e34701e1a8206825c641077111c06595e966231ca057c0b1bdc57bc2018759681204bed905a3a58d6531c4b21e094aa3b0ace8495e0f17d02124b5d20839e84bb906ca61ab37082fc658878265c59072360e72c84072c9e85c9757c8e2fb33d48d653b170d987a01d7c1e0da95897f43383a465729af84b5f2c84d9662164be1a6709b2c3d6e7c6447208b6a91c99c273e4588e8b7120a7d2c77d9045b5484c733ecb2d4965f972113e4165869cd020e5a57acc18ac92c1e81b12f8de817102dac9c41fc8e43fb62b90d2f9e8b95f18ac65c14ccef35b0d174cf6639062475938acec67c5794c34e60f51cba41b9166763916c5f47c868f67cb429a399cf3074f82a4f9059cba339fc0c59051704f7f590fa3482ed3a9d84f54bfa54ea5bcb55112cc5901e0eaf2392cd6390db12c4671685fd3b09b2c340b4154b8807ca2c3f95c869565ccc788ee7c6213026b357e94cb50d92a8e0fd7f99a8ed03f655645f38942254685f28b05824ee04dc2981e0406311dab2810d1667c04a7b5823b2d74a7020d35964e103a04c5543a50e531384dacb21a6f3300ae2093779)
(br 102
(k 7 13 0x110c92c5140954160fedc9c47e0e5b4b16b109440884c436366e501034e23f050d4e20260416055d06594b25b3d003fece3c7f03ec1f9a9669f839471aacb194605174663f005025d07ccc7f1f661b47c0e09108147e66b186df10d845460384fb098f85d1c4702aec0d89026f05964321c59a13812c82e3cc66a04fb388841fe020a67e4e951e84e043945302313f639f79)
(br 92
(k 9 18 0x4964be238094f3d8104b1cc1d7f1ea42253d1a46954785f07f71ea428afb5aa9665105fa592f944e6f26604814dc0d88e04fc11d6a013289c42135374a799ab201dd29e5916484c45ab7964fcb51b4aa2708814269e77b948e7f022345246093442919cd23c9e093f1b8850bfc3de24b0f2fe29550a6754725852aab2095b35254e69f869ed882feacc423f03003145cc7209a92d808a2823f0d1b852a5688b4123f810a25b331b8a25f408dc9c7e0a0794a52cd1284da20507f14a587ed1c07ec820319089027e6b0d3db90ec5a0520896ca010e42d018646ff1bc0834f13d8aa395f008354c9c40bf9f9025b951fc9565029042170a8c37c9cc6d1900a985de90ca38090baf8572891caabe0219398d9c26eb12708e110da1257c13986ffb181519acfde41daff520913f63c1f93d9f)
(k 9 19 0xafe34e81fe83a34fe9d212e802124708808dbfe0b37091fc7f23f350047e0ffca2522e884e6fe259f0fd3a5d0551c0a129aa3f071b51cfe6a1cebc055d19c52273e3894c0a9f3a5b28f63022dbbcf21138c22ea0d9ac4b0d9484442060680fcafa04d47919d8838a66d1542c19b10641ebd04ad81a22058326b10a24354681794704b1b08884ce23b13a42337afacde58e020080211791e8166a71b7c03725111c41099ac7b727903d314b00cf24e259c8d66d10954f23e47b10aa6393ad8e4b4190883c5a390b015443474d10fcfe21414423f0d3504cea41214723e669fc5505078e43f36238882075195ce25a148c83d208b55c128e051b4572becb4f219251e41205111b44a57131fcae09558119516553f9d4008f46ab9b340add5c755bfa8942c852f5ac034049f22d21513b0024b08ad94410998e6f52b8a24a090108bc8f41f1f944966a358e46a7907f32e0391c5314c0ef362023d0e20b11238fe4ff9944a0b7513fe391282cbfe3216c8e23886c51f25a0880a3e2096c0a5ff550e4be29b1c047a5882cce211900b2d9ea3e58e5a458061e0902ce5552c209e9e4fc34412380e414bd888271238c8827e0fd057a0923412b62386595fc0281dcd56040082c820f02ad816a23f1cc0b020981606055fb9d54f)))))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000000100000408004000000040000000000000000001, 0x114554100011d5049001000011000000000000000000) :=
(br 102
(k 8 17 0x2c83f2017c41f9094fe47593d07ff2fddca7c668340406c20420701711564305518eeed1ea8c0526193641ea3f50eb62716c92a780a7f3cb18711ea1c04fe810b40d011e9fc5584035024eef5484f1ec263090b07a0181d563d094f00d844c6c93c350206a59b20613ec4362a8182d3887a38aa09b318d1655812907f6092783fb21b9c9e1a8175234c6712c47a799d2ca7d14313793c3193518e2591bde4cd020a5e0094f09d5acc8a817169)
(br 138
(k 8 18 0x4c29048852e1101a825f048ca785a3b2885cb505fe321a050988273032f3486e3d208ed328c45c4f5b9db640794c771e338f5140bec8db21313adc3fa6e5e00e5c3b2f0b2f48d376925c0ee7049686d148b424226902b1d8882c1306546e0381a08af9aa1545a57640d4f412c4470396848584167824ce6d07238c137288b82d0720944ecbc37355da36ac4b41a12c6c2148fe3d11b1cc60a42a9e8e5a370222a290545263471b979560b014c62737091e6523261b90d2260cb18b67c9f6684c82025042604ae4c6136d4f04cc68b0be634f094f8de820d9a454a48d0b87cc6673496262291bf29e2899c0e0dbdb0aa913c1cec6282132f23cc631948053b2f9555)
(br 106
(k 8 17 0x761844b4c1012e9e9cc748bf2470d5c80cca3983413058bc063a1bc24ed162b8e60d09d52d0cec31ff81c5c8b4d69faa28bc4ec73133305a1b07cbac06222141f95715d0a56ea9384a3b15c210973b98f53c05844695e142d0697a930ff95c2dce01c708eb5199b77c43abc3a425d73099823d05dce2a84c24340fceb9b0bc82d7313b041a119f07a1701b09c572798f58ecf0ca1d2f0aa8c12765a7985e275d88d84f2178a44e9eaa308145e389d8c4ccb913d8404175483fe2302a4e7f4fd595)
(br 170
(k 8 15 0x22610c8620d3a8a42a6796806434bce32e2214aa918262f064aa4fd1108485209c91b412291d94d8242b1813a798dcd5ac215c3e2ac114ace331dd164ec21604885460e9299c4d0b71010322d14c96b55983e4e2f30066707c9c5e62a5f3e06d2986824cc03344ee1f1d9092c6699c54520f45a94ba66554f970043e1981f30a0bc7051ff2710a60f99f0b41ff2993c25820a80c1200f5812260d6147)
(k 9 18 0xbb1e80e2157808242983c221701c227f090d1bb480729088544200c445a464e83e8a67085d496ab0938c2216c59e2578291ca633f55c0acd84ea822191d06642072a91c3e76029e2ac0755a784898150bc784202168662d2eef8211526f541080aba252fd85f6761202a16451299c84a64b014f154468f27b8c4dcc09304e30a9b4848e09011aa02039561a01090343fce9f2a4b81fc9d41c061d9692c1681cb848d697168f69b608164d2a0a85c3f88e748a76131a4cea6121a592f274ba210bd3a1ac114c0700d5fe24322918cc6b1081791e18191435ec9b73a8cea6d04f36ef1ba2d4a160e86e3682c2ee7532a3d88d8c047b02c0b18fd406a3c1014701e6e4b3c8b466358cd6a1d484b4340bc2d2a789e85e5a7973089540c14c639d0b4a8429e03b6b980842014702c57031784d9424af1095eda65334ae653b0e83a01b8736659700c7693e783dbe0d099509ca3042ae1773068088f19805cc1a12160e81207af748ce090d2f156100400c65cd828d2ca2c22039149603fa121a594aaa896038c8b42d0d1d0640fb0847a6922865cc1e0d0641a222d2390a8f4382554ec150be4f6054d2f0b4aa3b00992690501402122f639f0b4aa5918c042f4a84dec63290b2019f308a89571c951)))))

private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000000100000408004040000000000000000000000001, 0x114554100011d5049001000451000000000000000000) :=
(br 140
(k 6 11 0x2a076481f90b28868092884c47671e2cf7c0b4087f792b74f13ca22345012420f92c0b3f16819a85e639f)
(br 100
(k 8 16 0x3ba9a34c2f217d88f02507f87f53e8f2707c9c41dc79fc4e9e09a4c66c21385f6960e338848b6b1897659b30c5b224dbd46712cd988a04146d508cd46312586a5a2c9c41a61258c2069c4e661272ce6cb45d82e3d6e955513d0c0c4349965020aea0799c4f2c99c4f0588d0ccd028a188b5464b408ca590d98d54632c93c162c9e9e40be412fe1c8e95cd76603c968d7f814713eb22c43d0e4b169c4350208a2c129f31a04f4f20e19f71a16ce98d3e59095621e57074ca79334516526a10529)
(k 9 20 0x14050080a3929b1014290d00e53020a4fe365db3009ed070244fb0185207b5470088e312582d88231fed1734fc01408a4023b683d88d426048a6f3f2c8a6e907f45a944051429810461c80d594411008a31f6610ac5167c31004522fd8148b62b2174620e0328c143f9e9a9b259052db0245b13f637909c2629a347fde099cb9cb20506f53132343ee939029647e1f92887f09128fdce0509c0809271fa28630902867db6884348ab30a9a806131c80612051d4123fb364b890203407ec0b8802276251970267ff024290becfc260d8a81604cd03f4021dcff92cda8520fd0723d9a22c9b30127fb33556c68a1ac7e13031b454b76c829a8520089902453593f5c4f414b340b02450c68909c08521504b251c0256a04141f8048f63667a51b94f0d4051cee546433f9acfc7f128a48600a8f353c3580a4c7e7f2873c6a994761921150cc86a13668dd452779456e93c92dc7e43338d9ef5b8f928393a86facb86ff4b8b7649c8c44202a98fc346ab30a54610b0c0e530171791acfe1f9746af2b738848581a0fe54a3d06ba844d5946b4f2238cc3415020041a81271e85f61213ac49606164c67710808065087dacfe732c8036bcf0d019a8c84364e6b1e809da332788e06359dc0e0a028e86baa04af218b44f210bfd0f9085c34e63d3f8a902273f8b70d40d289681af0b4558107090b1e30273449ad463b98c120d04b6b62020855e2a3580a383eb13c818ee473987c0d009e514ba0a7e2c5122505848d62fc8849606008253a1f071361)))

private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000000100040408004000000000000000000000000001, 0x114554100011d5049041000451000000000000000000) :=
(br 98
(k 7 12 0x208753cbebd6389e0d5517cf22389e9755209e4bd1ee2690b5920bcb40a559763dc827bba382d3ca381c6aaa110da05088d9c42d4a909822d109786b08029052ac68f04db452aa2d9f)
(br 88
(k 8 18 0x549e8319be764a5238140d389381828a4feac6fe0647fb36e826c87f138cbd8820a37070ae37d93f8ab0827fcaee23f4102852cd42af4867a03cae82055c882571d01a05715c9d8e584550bec19208b4be17df78cff431f92a7863618f0a57a4331e480a02bf8a4c32e1849c2b93b247629456c8be3bb74783fbb479d6a4c922d1ed176894ed3c0fa157645c90145c737a5e23cae0a2ea941c82184be4ebb0076127688a63c4ac61f978c22f12b4542b7294fcc3318646faa1d4bcfe37557b091627eaf1620be77cdc9e0dc92bc3d87ed5f56b70911f767b5569)
(br 80
(k 8 14 0x4f829175fd5c75253f0333f36050fd4253150dc4a3b0e366355f428483f03038146acd9287e04cfc0b2e19211044113048413f09eabf81f8b71c8e071e5044c795f2901a06073c97c324e9e028dc0702ec85a824da35724e209c49e3b3f61052030ff834aa6c8aa377b3500dc4bb20a34bb551712e1ea12f81aaf8941e466e4b968e87e392f9542e051b87e053bf9dc88d5dadd546e13dba8267028dc7584411627132bca34655c83fe8d2fe82d150e8144f941231040a5fe8756e02b45421ffbb0a45d308323f049947d3d1a2d753b2f1e53e3b1797cc71785ebe0a3c8ec32370dcf3aa2f0ecafa2ea46904790505ebe3fca3d564f7f10d946ef663ac45e17dc9483b91c1a2f411904e873389504ca12aa4bd545a376163)
(br 70
(k 7 14 0xf8846ab90c92e5991c640ab6a240a8b2baa9d90c3f9b5545a1fc1a3b554d845044d3c03bc442739a84a651de0b08c16158918197f36a78da031544f90ca0848048750464066aa2c423097c25725a28d04ca6d08c2555d41e412b906a8d84532e57d62fe6d550500dae4967a9e47dd89480561138f592dd3763)
(br 74
(k 7 15 0x46149d85412138575409ac48c12af03cec5729a38260ed27e049b47f1484c2fb25fc12214736c6876530993fe9b750f8aeca9e051a4508e84c11099682eaa3f030f2372e8484c1e1d5ecaa2d8b1f83a4f098fec41c1d03948b10d89d742e55052f1d2215187d3c2f050bda64f1e9e2ba25a744f2fb10761)
(br 84
(k 9 18 0x670fce786e112cf667c70b4965e79385862d588846c221f8b4da1fc241e2577b889c3b2f610feee5333896b57989772b1318d823292087f2920b18523b9bd42fea33b05e297531bbc1241bb0a48621319fc413b5292858afe5fc822090c957213d53f00fd04cb98d620b43462b94326c520a5c5a4f214dc6765e7e2206024bc1d41aafb131d98cfc86210247e07464c2fe0bcd5d2ea17d84713f1c86754d5319aa37f8843632f6820c8fc0f95c427e65d5348a8ee0b47ecfb4e82f77b91b108771b4b4f4d296109a4f2f6521c8e929bc9a53b62615c88a3832151680c0f16895163f006413f45898779c410ef9e756d0fc32421208dec7f1282a5d2d05464ec3a5e43116ce3184ed4368982546f23fa2cbc17974f4f259f496aa676298fcba1d90a17d9ccdac67a0a978746407e986525a1ea19a6c47b08c7e82104da254284864ec413681a254db0cb7540b5d504bc3ac2349dc3f9d258b4ba4111071a4140e45542b93a95db4060ae8207049b7540320dd803575ca8c4689752711203413685f4107454254612d05127218d053fe07a8c4c6d5184c1ea10a83bf87f4484e0741fa395723186dd041f824c6820303f5d5164a4781bcf753f84cbc38436197723448414701bf836f62dcda5f1b18c5e4327750742a13178394828e94eec6a17f3486334939fc94772906cde293b905b4752f0555)
(k 9 17 0x29939fc1bbbcfc94ca364bb13c7928bc272315ece3fc8943f0697b24dd47b25b46efe0e3f8fe11aed0cfc790277fab6e87a6d473f9f0272aa6d52d51d919fd881ff75e5545a3f5f4119ca53fc8340d94d4a1aaa0945e1a1fe55d76a53f05e7e76178748e12d188e735f410ce1b0caf83287ec7646ab5d11c0645537b174a63d954767f1b90c3f25038f750c79f2708c4e0da8cdf6375508829b25523c32bb54978dc0730c2e3f108681fd2f8f6571392aec067049dfd0c2be1c7efe0397845179f8445a4246823741a33f45ea625509b5546e0ac210a343a0380c22212f9d811aa41c82473d176670c9d476465e211527a4a548ab549f8b48c69128bd531e4f6200d7605230fcde45c706c775a9ed1cf6e4a4bb2a80e031b8fa348246abcc28f17c64bb2d1d17d1a16a09d8324136962b91b984d2f651a35da29749a5d42abf80e7befd5345aae7065d6a5920cb448c2504a2e5709e6cdc374d8c8a63c5323d4a23551ba340534e888807c71eac4b1612096b1869548a406ea2add26922938bd52577f20aec4a00da43bbf8324a75292acd276c7839da753d989d8638f6c812d8abc1c8f31a3904067a01c06f2b915d84824e01985c433894da3e8d69d53f09)))))))

private theorem closed0_19 : ClosedState 0 238 (0x200000000000000000000100000408004000000000000000000000000001, 0x114554100411d5049041000451000000000000000000) :=
(br 170
(k 8 14 0x2421a23478020094c3fb228b486b405c7e421f2303fecc0979a1c26632f4121f8295ebb104ec3a33a1c1d02949048fcea4bc1040a0163478bc8d6e066c1010480afec68f5ed5b082607eadd3c4a8091ef55b99ab70d20b093ebd2189d1e632f15c02390352e2f2716e2f413db24953d4445048055d99864352a8f0c703e4e757b23b9cd3a014f68a7306adc9c040d5e8ff60bec7e01b7478484e028cd5a57cb98340103fe5739e083615058401484d63e5d1295dea5687e33c103e0a516683c821a0ee252b837544f6e430980b0a783a209d92ac11f835ecae0e834869e8f2f0b)
(br 176
(k 8 18 0x5038a4327f4d81d01172ad362909128fc1d21c27f8967ae57337052877542bb4439daec223717a90ba7707258540716904861d25b9827c9b8fc1a430dc565c03abc1e6e4bf31c9183a0d33822191dd48a40707fb5e6707ec9535370915e6e110556e3a39bd0030d608d6551ea25e16844420a8d4dc7fbd28b484e6901fd1f8bf482730091b9472186471045fa57f8bf23904d584107f95f56221a8f2d5cc2908429209b46eac040e4028e486827536aad586864210426d65ab01105cc5294d1a6d1cd584c2bc8360fd8f32f4d8840c795d0bce4348e49c21089743639a917c7d985347ee8822903fc34722f5163)
(br 80
(k 9 21 0x7f211208068d2091a9e12016bb0727979040701a8bd82f071c80ca4448381ac36100c840b3c888a86e332c85e0f2a8cc82ba179e49e41054cf0c147180de410c685422516101007f82c6ed93d1480ff9d4820e31438a48c9e5e008d401b55787eba0a8e4028e2957051352f0098417460dc1c82074abc60f2f27828e359985cc727180bc85e7701482c235279286d4d90452f2a905eea6e72b659a414f093b01e3f3d0590402393c8372f129aaa50c413b4ae4107648ba62512dc32854dca21946905843da210584044ea5cbc672eb08880e038f9051a0d832ba2bb29051ace3164848b861791494416b7004829e18497860d5e4c20e4707f1e4f0508ef2610142ab89b368e5c44a7746a141e91adc7fb1ac5a1d3fa148216376127849bab728836a4350380a7f03b09045f54a94293c73aa745aa02410419d730681fe46209c8bc85649b45e233563)
(br 86
(k 9 16 0xa6ace6352ac00835d49716a1003ab5b9a96ee6749e24b73015761096d21ab1ef537613f02e1a0e85fa3d099ac3f0a9ac4e53731adb8dc458545d80abdbc2873b70377dea07fd76571bc2b48ea1d0846e71348f9dd661e41fe2ecae3f73611adbc7858ea398e4260fe8feec0e84cc20ff1fbd8b320bab647e762e80cfe4b1e81c65f30fcad03038268f5211a65139bb983584070545a030ce5dcc1ae2460dc7e3b610460e470dc1627eb09a8e63cbc4b12c0c0b2ade43f2f071a59a35818f20e8e19b547e19b3552d51f91a951e059e47e2d0790d21330708d1e064100bed55de0d670193811a2f2d481a270b016163014672135826064d826712ea156eda318c626fe6a368266d334261a3d6114808611fdbb982a73319056e0d390cd3884dea57c98f946fe6869a81ae606b7ce272b7ad4f)
(br 88
(k 8 17 0xb70c20e05178dcd43509c1f914f78bf6ab00a27288ffd5625b70662d27b8b4861258fedd525e039fc21939acfec229630148a63178541f8660a032100f95299a4c5ad60c8fdd2e6029cc2e2ac3b21a0e5e63d06a794a2f3d80d3993af6ec0fcdf679731cce95c3b44a27b709fa8bcb70bedcd7a729ca7b098d0417adc2a37358f1456e2dd3c2e1a4591c2e15069ca14394111637050a1a5df7b13cd22a6b920542e0e470dd4429f79df2e3d28add3c772093a371ec77210b8dd3b57ba18c9d5d8959bba459049c6eb707dbc81dbb964c6c112a74842e1a3d3c53a0d05c6c260550c82425b9c61b03908debc1f90abc83d2e61cedc0699586771ff95e5caf274f6101)
(k 9 19 0x6603231bc532395f543a020570113e760b08263f1fc3f09acc0c2aae388f47e0a6a1649cfe1a84db09380ab9047787482022fd8fc860bea0758476431f86805015ce13353890c8c7a09869d273413901af53d649a40d715b9040742643eae736811c861795c45717f4b2d9649a9cee573069ea01fa2a8d14814f5924106c34e5e6ac558fc8d926b214ba13d92a536c2998fc1411d4d92250702bd823ba81872174d8fc14553580c7e250b86827329c9cc2e1c888cc0e466aa461166a78fd048b0b8144627cd94a570bb28ce17028213991cd81b122b85d949b27e687e4820219a1f932b05ca460f1e56708f549c208b437cb5219a748e19c0a17d93b35364202a6d1265ab79011124e25208dd0b9364225010662d2341c3732bc261dd1d6ad66b5ac2c6370d4578f20827479ec270d1ab0b24524163082ae59adc9cb31a835941398dd4f64a9e695107b1f814d4ca07f9183449c76c21a9e372f1cd6e5110441198647ff2fd9ce09907d6aca2208525fb234f0d213328148c39b7c7a46e238dcc0fd610f4263759a3ea472512f0bc0a4111a3b5712aa45e05353fbd))))))

private theorem closed0_20 : ClosedState 0 238 (0x200000000000000001000000000408004000000000000000000000000001, 0x104555100011d5049040000011000000000000000000) :=
(br 140
(k 9 18 0x14d2c062fb0932936f01406931b816336a80419aa8da0332a62b85d26af19b7806814c97443126204b32513687f661891d0c20b984057d0233b502592dd324ab020e82d22359ece92cea9ba23068b87556645eafb253255b2533ee0b17d3225a645c3fe19bb82a1b87f681bb4895d324fd2f350340a2b83754570bb4a57c1398b8743db24351e578105d7a0ebe80fdab2acd407e82c34465e86451ed6224ac46a3e04a65747510c9f54fc029a80aaa0100c0e148dc9435212b90e534880858be7e409bce93a9a8421f0380d0cbc11a04a20b2f04a3c7f374865e0185aa863260865315af85808b9147094c7c6211a447f325f0346a068fe050c8a223244a575f1540332090223305a0412be992f1d3b1d47e2f4f8592185876114f95cbc27f50edd3b2ba0df44e0ff06a0062483ed950c4a3f310445c088c73c4a6725c99791a3d34238fe3a2cea8298ed64de0a47550099866062989259066a6112b8d51d54892394d8e022f4b39)
(br 100
(br 142
(k 7 15 0x613686c7699bf3c836035083f919ae4ae3b24afa0481611907d9965309ddbc0c92d84421b19a1a4c2992e644b0181a93ec0c27d8d93fe63d195f3c8774eafb0888551bec923088a086466198195c9f2987)
(br 138
(k 8 13 0x4aec5f1d6112e65351e90441118dd76c22f9223257208eee8564918e6d1294d7a0d7d4aaa898ee03ac40c921760ee135bb9483c9bc8df4f4003a17b2b950d3f01b58bd89874be13f427e9f9a9886a134a9243d0347c9239ac47b2fb7924c2360f9245641313f133ba130489507ea649541175b43f091f0c42692aa0d8c41508a7fee9b328752214c0e847c1549112649911a544a5d0acba0e1bdd193b)
(br 82
(k 6 12 0x142a2bb681a4901892cb0e1f27c7b1e43924472980c031b47ee460ba8f4c4367e489953e0d85d0e761884d5d0c2fc8fc569f798f4444b8f9945726460fd1e11abfcc244b3d6f)
(k 9 18 0x3781faca250a78f72fa3785fe5aae46afb32259e806b561007c918f5847d350d07c961f46e239b4e6bb3f233507e99234bdc88b0ff8b945d58067e551bdda4dd2c21200c65262d47c97762480cf6159912c0619774d5548724a446e1a8f92caa862e3cc1c960902852414319942bb2b9565727f90412c23b87c074f8147745ee9a80a8722032c2a148a1861048cd32060527cae094935d10f44c6b2e8848700c0a6ac2917f04fb3514abc422a3a1dc56069d2586ff1f03e411590c0c0e4b170ad1e81abdb66d9083584930c8fe263527d8e8886e191bc7d458f857062e4a9544105a549548dd80fcf9060d5c0287fc91bb0d1d43154238c8acf52e10c567a7303b08986113f425e6990157e1a1841c0a4c90cca2f820f86457fa8c12136173351b01b9f97032111b824919927e9a8fa8b43924de861a89f678f81e444bcf8d8ea27208a8e89f0cbba6af643924df7610446a143570d58eb999f71ccf46f133113232411983e7e0d8f67ccf128244c531e69d6b01ba92a6e84c64aa15c3fb133f1f07ca665110a6ba03798319906b2999329f518143760a7cbb2e366a0ba6a3e0307c06262de74ae3a07c0a6ad35a9993e13578844460a1c320e4fca5c3d04898fa3556a88db080d308988e493b43f13031088eda0ff2323318928f8ad3e41b900abb4eb0827e53e82050fca654a267995f41495816477427fae4ff636556018fcf8147a1485fe0bef66542b0b18504297b97fe2503fc1f97db701f607dd40b22399e82c68b0a0c790e030ad0e291b0d4823d111cc034f9a80b2e3d3123433b))))
(br 96
(k 8 22 0x2e905bca34faf472b949131d60380c234495e0d825a99463b626390440f3e0cbb6269f4b5f19104fc5525ac832065722e330e939059a37104e6b9668d5089b9bfdd23a49c4fd2ac18cc4c120742e4171950cc6e7105cd47a1aa49351f088da6221344da363313231f8128dc9c4f913048647e2f8e3820f8eca649044923a929b8991a5604b20a64e95118b874b721dbc2505e89ded18927c5737b8d876a3123130106c3a0e86c03fc2c5c642504a16ef07fa55540715d1c1f95280fd6eaa8e6253315fbc4e9546289158cc1b7191c1ff19a24ae3ec373064ab0659dc83fc4c6a0a4ca09194feaa331289918fc270446b0f94cd4621b130d4fc1719810843a109125f95c420ff27032576f1083e33478709f2da2602597d79)
(br 138
(k 6 15 0x3048660b0b1ce206fb21b9f4126a3921905842c28aa8e50641558a2ab5ebe8f4163713245babd00ae7c626f577d738987a7d18de84412f26102c26dd5e87a2704e5412f2611b3f)
(k 9 20 0xe110ff6b709668040c81fa01570b944124e4181fa128041a463699fe368048dea1995425339bc1c498948d6e2707c8e62c1d91cda94459194849444c4d3f06a390bb24aa3f0d06455177b848040b895ee07d8489826861602ea50b3e8b35c85a0af44626952cc0213024e5418acbae2739505c7386d5c9c009cd5c5226465924e7d340ff89c02434fc92a04d357a3f232544fd1f849a8215704c3a562888e74ee002ae3f0b11a541fc95c5d04470dcfe09861b4f9249b2889b3b848584c4941111443fb59398f00eae46e1bb28f218583a7b1b82d5e1b417ca00ad4676e120d36d040d5ca2c35c59b744ca46264790402074f63703058b7bf088dc66ec9f48c01db04fdab26ccc17ca22c0247721211a089d6805dba8c3a2b1303e35d93644d2aab0d4788c0107d0b11a5764345c039f0276e1731e130b4ae9a08415edba8c4627c7c5ed4377648f410b1bc110c2610e778f0985a5504209274c2b5b8d8482aaba6c4c6e95354fb990e1512482961242482aa04888641511847833e72004ec31c14dac42128300835836fb216cd5e899fb08de592081fb16e4d7d3f9849d730c4378c8ed6011d4ee95268ba890b87462fa9f0e43977c802161b8744c124e9fb08263b9353e39090ac6e9f174188818720e52a921f828078c312c844731247379761b8055d361bf4c223920898f160e98442c113f614b0fc9505cb80729b0c3f48ca82df534613902c52091f8555282d342efa610cfd26ed8622915cfc16fa613b044aaa506acc4dbc1f826ae097d3081472ee0190414bee0c3803250982c2e0902c7e0915191b3d)))))

private theorem closed0_21 : ClosedState 0 238 (0x200000000000000100000000000408004000000000000000000000000001, 0x115555100011d5049000000011000000000000000000) :=
(br 104
(k 8 17 0xb31467d8f0c428c1c2246dd12818d63110e46065201ba8b5031f636592417f58e03b58ce631f2b022f0076a0507829e32c9352c599d906c35ea68d8363b61887520dd18883ff2e8ac7d59ef94c0621c0d7a9a26807ebd45fd7d59ba8868b0380e1b251f209884d80c0307ed1483e41873b02aea1f20988880e8700c44dcbc310f89403fe3cbfa17f42686df5664123f32e4b317ee3b1802a8cae36117d795f)
(br 102
(k 6 14 0x39408a50100623c18a12741a284357128d80a063de45e0266d0a98ca6db07f0812831108c76990a9088e96710169)
(br 170
(k 9 18 0x4915d323e071881f24ada550c313b9064194e6407ec9c764541949326e21a0cf52e1e1106e11992d472063ec62392499bd14c86f2952898df604708b48f0671011780eb50011f01c28e8e4048f9240e220b89b260142988770f8e4ce3157149440ee080be832050622103956140088615f70664b5109143ec74b8a287108b4e40390e0c06038c8b4745d69a742adf29922152990424cb935747c03e5e0c5a42621080ca201a6acc8a1be42fd1c8061f085241f37cef8a63b438749b663bb89165c44bce32983c420115ed36b4881e0121228ead47209f64711c9c5e5139104740e3e018645ac70645a6d534897483014045a16c3b7c842ea98e4821c906447cc4390ba426f9409144cb680c0e3104126919ca8c130af21c8df223fc621f19f6c03b336c3e2fd1c917ccbc458c312883b8248a565c221fcb651238c8ba22212f4b5f)
(br 112
(k 5 9 0x1a496118f24b1b58b1c9ce25488c8f189b4f68d790d6d21b478301)
(br 140
(k 8 18 0x23ad57e1d1225d315a87469b1c1e1fef1a448e9a0e16d2626854c60c84470e817f4a2b39129988756a0e0a7bed3498a2290198c190b18c62f0dd3198ae874063f3248a58719285484354b0e96821238f914960712c0e3a6e108c4062d1b88e032286acc4b350926a2906a180e3a32a46645508407a62d0870c2942c086a1a87acc420f963110a6052695f23d084da534892c4d4708d6653275f04e8e3b03c076332c60238422532739)
(br 92
(br 142
(k 7 13 0x8b28882aa190ee055a8341381a1c5e320fc31b2cc912997f032e29bc83b47a66cc1a51409e47c1561d045659946646c4407d1f7be352051e2307c230af28e03e74923c8bd3a311243e86222d21)
(k 9 18 0x13b8235bc9cd06b5074b92e96009097e2d0047f488065d2cf2070f8e83e070294c430383c96da48a691605faa501418781d0e426201a4c420107c9b48b0c9206a307c892d3408810d09519460f9791107de64fe9544d3680afc5a0bf566221749ab6323f88456053597f447f91d0e1dc4a734183aaafc316191c76020f8883e01298da0db519791b021010cda9c67f1d00c8e071100a0153311549a7b15437c94574063e3d994826d15d44520200434e61251a0c06eda0c5fa223a8246419135461f922c1a0a6bcda8709ab15ddc8c6c0d2041a51913f874b3024340f90091e383e1151804422483c120307f8e639864bfb532e144322100a986c2936a1d8e7f03969d2110da3cc83e038e9b68303e546071114cc431212cce60bff06b36d1b0524107d82404b36d8071cbf3c925062d9731d03526e87757264524117ec18471b108085a0197638822948c0a8c793839904921ae3d58362d272303d2e8fe510a6a48a4dcc029ab6c0b48dea6ac76d8bf41d81f603ed7f607f91b98924d1fff76ac3b6140ff63834110b5cd820d07d9180719e52febe8c72e8c8ba57338f7263516d49f4c71fc37527d03ee3ecc01c0cd647836d86f819baf54183728bf403e4343f8e149ec6ac76d9063d4419214fe3b1d21ca63b310ed2ebf078d836530ac3c447514a5d8e5a00f7c0e1fe44a1fdb00319418db98060f9471d44a7b14832490f92d1f2eaa0e8c4360e87faed4b98fb6bfb095b2f))
(br 188
(k 8 13 0xc6442932a8423a3550e211f3910436907547c12071103a42022984a9b851e936091488988724d0ac3e0717128721213424a225190245222365b82ab72b8482943894ec073887d0a27574d09aae290a46f04851e8a42286054572aa3975363e2102444e44d1c8060171517d0041130c17111b0744a42329b405f40b894043223894325d0395614009546e188291c9ce2170050d5a8c41c42528085fd47857dc199)
(br 100
(k 9 19 0x6a8e798f5064d0ed3abb4cba88ee329e9ad41c074386ec7d32116c87039b9452c514181b855e7be6ac12fd06d3e30703d0e490f90852512283251913fa58b474972595fe3cc1db41a038aa03a1cdc7ff5e055144fd4bb05441b8a48b061f33afc0d28bba1c151481d823d228c8525a3a168dc039ac39152e019486a976090d44ec5115fe1e3d0fa1c0f79a1ca22881df8b48d1d944070195fef6329a360ceeabf29819140e8183c0787c74a7863b05a060ca48bf442914741f32e1a91ca67a0794cbf9238388a174b07fa45258b30fabcd48be60dfe6a69b6cec876d579e8d8493506974258343f2e3a228762fe8dcd5b67a863392de63d0385d3d93ec0c8e258a26d579caaf19f30fa1c41a1c1cce7a369a220350725cc994f632143324a27dabc072e8192d543d018066a27d8881a8386b861f088c82b263a01cb61aab8c8993a80c4e15072e92d541907cd44405489444609148564fdc1277eea1f3507faba210d4b65a23fc44ec155d49776124a46a75037060a2d8a8e83a9947fe07ebeaf44617fca6052a85382b60ac98a61bbbf70b25b07108b432113b430bf9258c82a27d80c966a59059e30713ec967a20cd42feb9f98f66d0282207498aad8c3b30793a4b19418f61fe8f6035b02f98da69895e510651c51598c50e591f4ce510aa1c3ef9a3974646c422d0329a9906d7e0b90f6c0f80f7c8c1e8d51e0db72fe87f3b49d9be94444e4590792c220f5ba0e030f9d836872492c0e11f716ca2392283a39188f8b23911930760e5a0f844365901b8318b1c3eb782394341)
(k 7 13 0xdcca7f548a49a3db7447290a8621d0a80625172321c4f921ec89a9b148550a5b092dd07220e06ae32bdbc891d2c23599c9062d00839b741b655722171dcf601152d8d84b1686d2a8141c97830a03fe5991129d4ca4b351c6966e5f8b5827201a0c961b85cd41b391199)))))))))

private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000100000000408004010000000000000000000000001, 0x1114555100011d5049140000011000000000000000000) :=
(br 106
(k 8 17 0x6ea0c9e17e11169561c6c17438747d6c0bee93eb41b4390d5a1d332ec3a03bb4ec1d3a85e3cbd4f20c074990e6649a78e8b442a785cce871b5bc10ce1111fa3a170b11b190eed27843b75516844e4170ea546882c745d158da188b4313f4762dc7a28f63b5cb18e49ea2be3182e1d0d92d14a90d4c67595144b68b5a3b8a22881c7c323d9b44a8d2d99c3c5c3922aa52a0b3b00e51769dcdabe25635506c1d1ca791467ad2f81cb6043393c7087f4d43c0f4b71)
(br 174
(k 7 14 0xad2a06b49028780d9c0e08924d57d0e2d842070f80c6a435f690cebf21c3f6d3248d57c2b8fa6e81116b7561d502374f4381c657e141cdf41f22cac2a035b5f431d0ac7b01ab80f0f86c19035b1b84f16399ec3483d9e6701959ed6c6eae1ebd42b018343f22fd8066e274f5f1303d0e0504eca7d5487f4319ad81a047a01a05a413b163)
(br 138
(k 8 15 0x12d7c2a070f9c463952fd627100a7b0f0a92f4d540f069243e2b0a8c81f5f3889cc6452bca22f838546474353193c770a9ec6e2a8553cce0a8caf80a2b0e97d140557c34322b511b0ac7a13cee922b13c3c36462799c493d19c9e12aa723883f2a5f09cbe2fa34b69563254ec5f159caa8ce18cd48ab1230681e56471911056270f379ac965f0396817c98ea428ee9393c2747aac5daf45c2aaa2d090b)
(br 98
(k 6 11 0xbb258edf427e966577465f54787a9cf2a78930c93f426270172293f4d44e13ab2789e7d06c26672bc121da2499d42acf9513817fb058f2a27b72dd3c264ff0d)
(br 78
(k 8 15 0x6f8f42485fa1e4b1ee98963d3d80c210f1d05603191700e3fd078d8c63b0c8cc0781cd6323385fa22920e6661963274a6761b25d3c0c339987c210f07c6c0ccb819586843492b80c6707ec063b124560319498b474071580c5ee40f30c1a17035c99c542499c750e0dc06d2070dc5a3a06e8ad3168eb9c28aa6f0b9a6c73c42ff108683fb60e2b074ee06261cc4c2adb2280713931689edb3b85f21555f70e72e2b6d89e2a071b1145a130bdc80d22e791c2a3daa82a2500d4ccc5a760e86ca97b8cf7eaa23968062230cba470186dcd72db336309)
(k 9 18 0x781c9d874276e49b3cea49434f6f8d307338e4170eb280519492ce3935182057b158e6e4870306c062d73632334c420a9c98c076709c279c86cdf613550e6ce035c8746f1b3308deab711066a35c84c0c725a122ddca26152756a6a1badb391ad5ef82604edcc68f35054e42405ffdd246ad8d8e390b8ca6313352311fba1d4ae9306cec4a333523430d333128e45a49236de083fc8799c3e09b7cab09186099d6f91cdf6aa2d0862ffabc8d6e3233730bfc70676a47c104c8ee6460998d6e1372fa728bd04b1c0c13f5f412c7d3065ab0191b19a964074cd3a0645b902e066785c26120b48f7c05018db9d4832bb0327716a4edd523a21cec7b170ecce69151121c22d11ec2a1e771b10d0e275db181d5db1a152a8f5b8abb739023762e12160644cae0d586d21f1d38cae3601737c99e5c3444032d5a55e3b038031087c66ba08da70c74172ba2c6c140be46aab1d478ec463489b75bb076340d3b0304ce6270e626460e1201c3c060d26a06261104d7ef7028ec6c0d43d74ca3af6003233522b481c36671537))))))

private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000100001000408004000000000000000000000000001, 0x1114555101011d5049154400011000000000000000000) :=
(br 92
(br 86
(k 8 15 0x4e0b391f016266f0f04cdab60388472050e9052c748f9bc1e378296c6c0f0f8960f0db294a2604665857fbb2082fb728e452dfd4aec818f0b19c365795907a40b8792c57afc148236136d552e4196acb75a7d059089eaf4989441138e80f211704c3ada0e02a940f95789d2c05d1a43a627031e3ca194840a6d1b44efa73790956c2513858d808066d2080f1310abcce0b249064c1b059dc0b0989f6c1a02220083942b6fbb350241126b6812526d0241bb7489c3f839048f350b2144e0b528d4de81652d1e45adf80eb4e67280c044fb9007561a0b0167f9b12ad8c3ad2e91a6f925834160982d6c741fe905b63500b4c0610d69bc44088156a026f1b33)
(br 106
(k 8 17 0x899af5d9228b413550443a6642bbc17e93682e053fa550c660f80c3677b1e4c6607d5c76210b84466260ff7909c394ec05a50bee85721432943a176b2942772808b52752548442e0167fae472160862e1d07dae443a94443b5239ad02bef54f60fbad21a148e3c138d95c729e03c37ba851180e27ed683a0f4385c4a0283c368703c362e0d9c91aa8725a6680e5a9e1bc3c47171fc4e862d124722d211181)
(k 9 18 0x7708975720d0b8e4ce66bdc390f0b81ccd1c89d2d24b507a343a670880e274a8b8087219419aa67ad2d85a19338bf41a078ce1d8b0685dee922abdc3301f382103e407ab525180c2e4685fdd9af2027d1303c0f012a924968707c266f1983c5d258cc1e921083c062c010459c96871721c0d944181b34ce0c8cde409ab826fea97d00d6c170786857390385d3a0383dfc390bafd07263300c6622921aaf20e7d19aa403172b444066c176a82eca9b81174ce835c84257490d40c030f8466c1b19a265b8d3281c3289a262c162b8466c6701d28081d06c22430090ad9f5021a26c0d260d82c26024a0f924490099c2242558854a6d09f621359b4ac4a360d9257432a6c8c022ae0cba014908818bba86707daa4fe17fc664e1caa4390bbc849671cbf806d503927dc49548ce390cde5524e030fe2e8df717e898219fea4019151c46553f8b9e44ff45898694621c5aa43ad4a8e248d088742e7d28c2ef2da17246f51328e240376b56a40b82e06261b77bc8cefbee252a56c045d338cc33032725d17e9581187032240667548084aef07e4342781651522724d5b64070980858070b086a9ab2793fc0da349e03213680d2bd80e5d1244e7fa5084ce5d8b004941606523270117fc01a51d9ec8357894bb262e2e9dc022ec9e028111c597600b39ec5c79408210b012ed28d86d553905)))
(br 106
(k 8 18 0x10d1e852a4aa0fc89c328eca6a902eca3b0f85135b0551322b9c02b62d4f1d408c4e144ee75b4793c737a02f900a7adaa4721205d0a2507aa84b394f16c080056d023b0a568ce0092c0772048b83d543ac29bd0c4ccf079bd1e0845c4f1305c26860216279c85d42a3c2c464f06d6c2f2616c6b0b16c166b09130e8e4b55c0e8aa175e0e85c4f0b408d8ce661027f79206541e6dd7a9e16aa93169c8a8010d9541f9408e53c332d5ba813915004ee2156d5401753782672810876e5b3a80c73aaaf4a05c8c1b2ec4c2ae0b94e4c10985ef4121c80e1ff9664c2fb6089c2fb2345260fb5481bc1855b4085c5816454981384b9d9a4f012b50e5a93131c83e330242e058093c1e2639119b)
(br 86
(k 9 20 0x10f8dcba06eba46d1154222b46e4612e8ec8ee2e86c3fe66f60cdfced0a67a6c2b7f1bddc580200fa8dc373a41f2e94cda6e0e2b0c37b3ba2eace972ae406f27d274dc048c39b29b64f6e329dc72d10f356371fef342b5d932a5aa373e9ab6ef52d4fa37bb7496ab9764501d743280edd5e95420b9ee9b6dba47dbb1580d5c2e80c570b42b60fbeecdd92a8d60f01804b51a9686ba10099cd8e677008de7700d092694d11f49c03b58045a33cf00e56ce118850a3b80924962c0055db5164296c0277689284900b6b46342a3a36bdcfe3705601a11dcda949b1b8043b1a220e84c565d1776401a5067129741c4c763395c58016d8d1cada2a3636854811f468132393508b4e53c1a8be43982e567603c052eb7408b55c008b93c3acd150345b1a468559a370a1b8041a814b9384e2d399511f0a4b8095411fb3752498dd6dea2985cdf6e26c2eb65296a023f85f6012db7853e8985c8de2c3757854a857a2c28b4547404cce562d3f91e2caf5f80c541ff85c4f36220045c3a2dd9a26812d83a17853ec58f6cd151b14a8f7b846dcaa2d390b)
(br 74
(k 7 12 0x2b8d3e82a09d18657b8ea6d5c895280f8d2bbfa6ccbea0a81f6552bdc74142b4f41fa03f6dc0503e2afa465f936920581394f01fa65138ec460559634399b02aceed46807339e4927b362f2a0295c2e1101c1e496b0b)
(br 88
(k 7 14 0x1240512aac2693168dc0f1b8b4f472099241d84c4f5225036e5132dabba99ee3578280c585096d2a7d3a9bec807908920f030841e36ae33edcb716022e5181ff8f76474111a802070fd79fc572c94c845c078689e5710c7a0fb3b1641a3d038b8d8e45453509ac93008426b5712bab3c09f60281c1e5b218501173a407099082ed676399b)
(k 9 20 0x15924373a8b896342517f6f6759b0da0d83cac8d03571ec764946cd8060fa13d0dcaa2b04e373ebd8ac5c4939b341ab9549a24e15ae460a4aa856493b094565765858d0b4193b15dec928d00dd66c8c0077efa460b57d229591896033587dd42d12c1ecf011b955b55c1e8341e1299a18b45189525546e1983336873430f2337018d0d61f7507d080d00925d6940f066f2020d1f44a4603e74de2c011b886e75c878940f3ba6c4e9aae4f29b03158647903ed48ad1015705d27358974512378b0de85ec2d9943e02aeab83eaf2e89201b91dc6e81250043c422b8d0acd63db44024a0dd7e662b3587d94763dc4c580a7d151d01465014680c56a5021cf3b9ac962c8d128e332abba8de168bf901572b018074a0043e55571b80d4628d4a0346ef87bd89854011756a15572349408d02ae7f12b682877134486e0f650ac59d8d85d1f258049b06542458ea6c36f61505432013b0f1109bf55b83f45515524169b4aaae8b1e5d2df497d23013232b83fa3e1922c3d3645a4822a54d864fa06f674844ab020677c3a9b07cb2353c832a34703194651f0c8d82766a2573bea10f150554a1b51681235505394f0b70a2180e8777c80207ec289c74008ac92ca7f1710c1d83f6147a6090c32b9f749cea855b40c680d7f00cca2e00c3e2e220b95d9a362a0141581850da0bb555de552050a9182e153fa240a1b3d3901f9171c887039fc5c730a279b95))))))

private theorem closed0_24 : ClosedState 0 238 (0x200000000000000004000000000408004000000000000000000000000001, 0x1115555101011d5049000000011000000000000000000) :=
(br 188
(br 167
(k 8 15 0x26904521743e8a3f854526727db8c745b265f47e41132bc67038640c6d1f630340ee301f356711f85726420198c0e934e87c4229274ba1f378bf4c44f31a2c2a95047f91806ab4aa7c6a949507c569e2a1a2784f37ca4c9229c908714818563492461fd1272a0b0982b0c91b18c6628109076d5334982ca211c78953b999126d1f63410062b0aa983f122085493c6034cc3e1242722549705a54aa9a1309f682061594c7c030fae856310175a56a0a1908b8ba21a3)
(k 9 19 0x1a6a3af1477e4d148195e713328dc6d64c87f619da81faf1092bd12030a8d5a63a4e899318fe492e65ae98c739b1b053bc64eb5988e604a2f4c1571819a6476b188b80503225b4d60c80a1513eebcd66a36a2806892bc042ff95403324c805b46b00e0c7e8200932017324904b53b819284e4d1f47ef76b128fa3f6d1056c2447a3132248b2a92854153182baa2a9321bb63f050260f93980a161202a48a6d6621b5164d40919149749a2c0aa365c8b93232391434120ec3f2514100c8f41288982a22c06410d4f47858aa1193c54168d20946540284c0646c91160d47090128b470ccdb12828163390948e0b1c9ac56410c472830520c050998c04572e009c62c1537a1c0c5c7c6b69932469b5329200f123a398b0062536a4ced2a535a84824bd9abc45af8a080612050741ddc24a0c8ce6b520b05126f229f8f87253114927602c496ade6622c323e2e2babc92458df3237a74241c06019254a8b3308c12c1024c616593f315d3c43327d867c6d320cc156abccd144688f16770a9e2bf1f33391138e1fea0d4a0089245a9424cd140341e98e5262622b4c450a91c0e22a558c04722e0086345a750e6d2c84c04e313eca68fdc7678a74a62007d3188bf4e626593f21))
(br 100
(br 104
(k 6 13 0x14c9d11838ccd4b24159863234d0bfa8117e8838211657019dcc629237d5e847f919250217eb04425fd035071091d98998e1145)
(br 106
(k 7 14 0x116f716e5472074cd14076e73125a3ed6ab60b033493783cc41b2a2d91a185c47e87233ab00e2fe916ad2ab30767bab4a87e48ce322aab188a39114726fd0aab625a288a1187e50c732a0e9143b3da543947d91b181d4571f3)
(br 86
(k 8 18 0x2541763b9c1ab986a677104f9339503e35195f8cc5a1d065522d07c86ae22ff978505a1917f95667188a4eefa0b0843e8702e5eb52a720399d227194d32720e8446a391c4ce206f4e4a94093cd45ff2e3117c89318a551a46234ce6a31058fbe7569a015cc06390e8422d19876b46d0b47487393986b018b8e4033388d69ab1872248144a55a798c2e37da1c7c4399c74840b2e8da29338429263332383c441740a4caa4d3191c22394b452ac57998644203249183e83b4442475a05f60e21b30936aab0196a036322ad83e2587d545b1893c0c472e4713)
(k 9 19 0x2716d5826ad47cb9cfe60ec274fcd685a193ea3e5f748179d99ba7d067031105adc66dd432549e8a4293426e2205535b0618d4c2a0554d0c114384fd4f2884d156c19c540a290ffcc48a1d9fc4c7b26b9d1a47d9f4640541f2390a55fa621880c7207eab4d427ddadf8b4e70e5f40b9d832f7c61382d2a4fbb702ff3122aac53131aca65d018ca4c5ab78e1a067c9483ec5e8fee156d224f138e4055ba3a8b5b0990217e84ef49715aabd103f45fa9bce0de19037b028e4f73b83da22d028a69102b386b01bd8144287d31cd6914076980c72672b0ee060eabc77a6569c94b183b430bf556028554c721229215578a7c4488fe880e04ed45fa39c1258c80e33109bcb45d338b42a19158e64c5b318524df300d5e21894c61d1f10806530bf4e4cc1f4b872d333dfc9821772d34c621c80c03251f1900cc629b38e46780c1c52671cf988d6be85a1985fa2d310b886dd59a04c1331684514732a039cc1fbf25817ed5998b478875ec8a294b8981593168062d3b098890e670992c5dc48c1704aba031a964c43518f981e1302c2a623e01cfe062911258261d0764a6205f2b518e38380a9bcfe2903971107522133791d2c641f41a23850b26b5a624f174030a9746474031c63b29beb9f1c4ccc190aac13109be82ff0b14831192a9b6351104c86b4e49700e32621d25d5a22392d99))))
(br 204
(k 8 17 0xa525818c1033f008a673578349682258c80689332290ac301a44126d3f9147461874ae8ff15fa8701814b20f37df81a27dabcda961f8f9880e29ec83c0a4aad891031586631052300e3f19f194e6407416b1142d0c8cc1f451d03c6d44a66fc7e2d2644e0b1f8284e6b25a080cc574131163f0789a448c0b409b55a73090bf17f44d5a463f84b040c42aacc47e0a11a3cac6d01d82731303a0c8991d68fe64d41754cd6915a8c4c103158c8045c1aabc863e4b168ad18abc163e4b40828af288f95904e4058c44f2a0c4cc6fb16a985a01e4a0902998b427d80988663a761561a5931608e43f226abc4ce1d41e0e8b3101e62770fb041f39338903c67011bed5a1d899045a8a09b04fc3107e44e131721)
(k 9 18 0x5d16a062143bc43c9101a0452122182487019645a42108957e15018240f053319cf1338880843c2ad8bfa3599a4326d7a1eb446b6a240a8a1460515488ef24ae990b1f1d066ba0289fadf088358f828a4b24901844110fefa1d6988663b378aa21199c5d641824447e061d80898460d4082c0b0fe87d118fe0866570a864261a99c325648ac8191f10c082c1f018c46f9198221f0666b1fc864067309be82c350c0f965f706b4134ac9f9c94508466a272174268a6f1c8448c8cc756a39030083aa54c8047e0a314b13a3287079bcbf0681eba771108d1f2cc49bc12359fc5221199d85247d8d41208d2945dc772dad1260b228cc7c42199d866ee1ca58fc140340c66220891fa42913b802909881d0d4e888ccec5a338ec5a16c3b1267168520f3d814ec8514044584d1fea782c89afad19c121f36a8c723783c3f7e220e4ce66ba0cc075a1fe83c2e39212b63))))

private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000000000000408004000000000000000000000000001, 0x1155555101011d5049000000011000000000000000000) :=
(br 100
(k 9 17 0x7c56ba1103e4e608b0c4317c80f90599dee870f07e40285462132683f2869e35408176e13ade46b40e8d49b2a6f9f964266f8626f2cb7cfd2e2da4c5a1904c9a7f863ba5c56b36f83cb32a360c4ba8d3b8ac3a131f8186fd074263fb70b26fb6d0686a15af1b113d12a17210d8fc266301f2639718c2baac52b66303c3f82fa1b10c29a18dc3fb138bfc1505436bf0f7d31cbd68220fc15be8983b683f67a3580ce50f80e5dc4650283aee00c9a7b24be8367fe6549026fd04c9a7e03ec7ea9218bfc3795d90221b198372e064563352307dc61b3640c9206c927a9710832711f07c1bdf4b873158d9eed8aa37357d06c4a030a9ec7b0a8380e037f14c4c0d13837ea5cea37b6355517084361f054751b2a416063225cd4cc5a3a06c5a6b071820f5a111081ee74b81107ecbaea7a6a621a81b0fc2aaaccc81f5b0a662210e91d8c30d1cde362fd5e4f1f21453890e078e9bc6213c477c05c8ff5b058777c7e59073d41)
(br 92
(br 188
(k 9 21 0x496493838843e990053247d30455e6b004dfe064a9940f8dfeefab932cd55040fb0c0236471344fe91838019d5266ff72abd32023f2103e4e2a8fc8d9a82ae11c55a08a46c9c1b13047af5d81c6c061f5508d9a7e03ad4068c7d408022611c9f30a41036ba213659fe416ff8fc941b00954417a88eac4480909a6350e86e4c0103fc23269aa0307faa80107f534892081ffde23ab06e4c4fec09382841072480407b501c5613b311641430ba3eef6a87493260110cc3038821fca2c7ead0201270501c8e5d004823e25c92ba476ff9281f43498fc03ab06c920140e03271f01dbd040701a306d03b791c3e362206d163e314383786490892e23fc863e4901c449c841f2056366f03209241ba31986ff13fa3fb0afd3fc87fbe20da8838290bf402054c8346c0f8607c6c066b0d16dd78d828cd1c010681c4a1115836c3088223fd03a954c75458ef47f8f846244903a390d68106b5ec5c49ed8fdaa0a778fcd67f26ab81fd0095c931350ccfd07d93f4ef688d17b0ea96b4d16a9a2d5df06c3e1d07c82926c9009dfbe07f90e8c6fa181fe4d570361ec34823e590507e834677abfad582e0b8590551d681f20ff4dff25c90c52e238bf4056c2c53378220e088985d098f8fc023108c483e5d4700f12472287c22425f90ba3e006464f660106a0e01a301ed4128fc6c84271f828422203fd1b0e8391c330fa1c0e0f8ac6c29158e9248437f467160a11ad7728c820506d6a3108dce0227482991b35affc1c0fc8c29054c8046d1c470280d863106c620eba0181cb518c49b63f3b8da94330d8fe64008d9241fb472173)
(k 7 16 0x7c361a83e4e60c4de3533eb006ba2fc8af13fa2b0f81d69745c1ba3113ac0d6b40c0a330027f9018776f9ad4605ad9d33eefc6ceb5d019030642ea509914046db6e78614b7d86113a82e5fe93a1fdf8f4c8eec305159862b08a988c0f9cc4603220f818751f6aa2c6fbc50ddcb3121d42e51618164f11c88ae232dc480a1c9100a49be17eb0c3a17054521))
(br 112
(k 9 19 0x1f1ab32410701c842200c1be442e90799797d0ac1179008f42ba6a645208d345257eda780151d79ccba2ba68a5e41c0f6d8071fe845e5024312568340b01004add207c190ffebc1cda5d09a4f1cf5b321bfd6a4627a08383f86ae038ac820111ab60195664035a2e27586110fd6908cf57159b50f461546e2111838ee6d2d4424a17010575e3341737936d120f15c2e4d1fa8c0bfd46177d5b45ce904172b22cdab506bb9324c879e4828b3bf881e4d0180e01734ee195ab7069b45677112e9e8d8a63a88c27f88d3cb66fa08ac6c264991714a8cae0e2b1b79198332e497f0cc199df6e20d35698441f1b0e70743b0c01730bf46c064906c0e66421bfce2af01e8b51839d5d21928c1e7e1ed322b07748645b2682cba6515a2c5df4f2360d81e1716ce83f622493d47)
(br 107
(k 7 14 0x2089f23e3100e9a434b819a23607d5e410734592411e844a23657adca271470b01622369a80664d568992410b4c925ac249e2d1249e9c4443ee35d0494d21ab81523ea85752b242b5a86370b4c909320eadc5635268590c0335807358ac2cda4d1cc572a3619c56871b132737f35a740d1c911b665164c9ac6e4d0b5d3d7d)
(br 147
(k 7 17 0x279043c0f37934b31d5706c5a6b0dfe752dc92062d35ab87b4d2d855321e7b8146fb0fc92061fe47e496a875641fb3589a0524b989d5b0f1ad053c2b815344d359e87fa07d35cde41c134b626ab86d1b449bd3c1cf4b30189224a78283e49b5795d2648222618444eb0c8b89012980c01d0a3601c6c2d2a02995709a0e0a117921)
(k 9 18 0x8b069b54abb46955220c9444e850a8520302bc83f795685f25b0890ab30f05415577d3d2142a2b16d663f0fdf4f40314bc8520b920de290512868f49fe128141fd0c819038aeb5667b220540b5a2728c560aa4c32b6053d3c912851bab8157d1b86f1619088ff3c5a4621d3a6d46964f42d429287a295e47b5e6d3dab9ee57778ac140f12a880a785d398dc56f55e83fa8a7d01f213fc5ff7781c34028f39827e80a01454f47928438f27abbc8ab34724022fcd4028a9e8f3d042b30107ff9268c79f6142c0508c236d28beca8bf3b83c7757e916914d6d8d83f60141e4d1a8d83f62a5fc4912150146a734306c463528a6bc80f350da36bf44912f20e2fe40324912730526915e47c1f2ca443666ba0f407a30f4153226a8806990c8055fe0d1b07c031e8da541f038f516aeba1dc6c6e4a0f4a2361e029c43e070799e195a1587c0687115277d321cd1404b22190e0281c01028f8ae2cee36068050a03208058b4d1507e25e48420a1c6c3e00ca4da8900c6e6d2ea248a7a1e2224724294890c033d3c9189ae301052220ab3535122445236891fc54f43c911348c71a680ab846a54880c922446c0494370886e6a06c2a890c83844f41987954ae9f32078c1856c90c024d11ab8b25727b6446012526403532a2b8223d8a42a2b0f3d01e0e1b3c95d3c864d0b7d1d))))))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000408004000000000000000000000000001, 0x100550100011d5048000000010000000000000000000) :=
(br 154
(br 108
closed0_0
(br 96
closed0_1
(br 168
(k 9 18 0x9a0441fa09009560931951bc22313f06f091f83fd2a0542d9207eb357a510994a0133fd16136e138fc03ec127627a70884f93ca90e0c20d5cf4165115c42a315048d83fb1d1449a271ef202d7c14eee2b3d389d9f815c4b2f2a7d9f13811221b2b0ac01255241b5a804ac16248ac0212260069c36490ec792a07e81a9b45849279c0ac3ae08804d76f02d92b212815af2a0fc26ae2b8a4143b604022b4fd9345fb090ae26151d0029f091483a5600492122b9520466ed64b14fc3fb7d790025febdc3e379ccd62b3ffaa4242b05854fc09124164e804568909024553e7f1e24ce65509e70259aa12867c014f845f415872cab158fcba774181ed390c68925bbb2772a25d0c0db1f047c232210c2b638fc8c78923dab07d1e9b3e0467cc3a714e5d05058ac6c7a130dff561a03fc5da5d38cd7eb955a3c244514c6e3f254c23b470ec169c261d8495e04438ad241b3f0887e31a70f4c200c623e1f93a48018f69cc2496b2e99c2731050627e49185363f248c86237052b0743f95489840d9880d7b6b044aaca921ac0cba6719c92620a248621b3f5f9593fe7c3786cac1ff022d10545d3e4eb8666b9cf3c0c8c41923874ac0b9ea79f06d3349874ac4a4e8740c332387d3e6f02a4c561140b086f7f2a8740b4e120d99456523787f14848ca07272c0b4f9071e06d243edb3781a7e398141b4fae1cc264519418cf2ca779c52f)
(br 174
(k 9 21 0x12c7bc8de648b70a91005cf560096c5856157d088653c5e0f8ac0b3e00ba2553b8086422dc8d4df00e18441b74b0c2205008dcf64425cf20249cd3d9160357028a8af12458540a5744946570aa25e47c0509a063edbc88b62a0284326a8a057b220f4643d4fa8744f62bb203828f3c1f6b62b8a5e3dc7c4a192b9f45ec50b1d01fc8463c1a35790ca3597177149a4b934155b0b651971a8a25b0d87c741f4d07d8378a539f2f124de4592594ba14924de4a16cba920a02892f23e07ec6a37e97a7988054f8f4f6a91790a8173ad8040943fb1e3d4d31952040b26cab140fb1f4b65130416432d8d41f0e86b4fada1a28515b1aa68b773b22487f2055967f14bc5c029c49d8a0b144160baab3da78dd024e8a8e018447f24cbf44f62a05d08ad822811b9eb157f65922b9925b14c05ec4d150be864d1bb1f142c5c2f0a15b2903508b8c793c2e2a1649cb18ab67d02a4d62ad8eb2d92919f69314e21f4163e82c4a171b4280bc8931745fc57b2b08429cb136f62907e28b50700b2c3624171786e0b1c48ab6f62296d8a7f294704a2151179fd2413fc5d6a892a8dc5f02d22482b5b2f0084d80cac62071a403551bc0bda982494c1f6295b045575b26857960114b4a38078c5277ce6e5228e6e53f948ac25972e85623e8c622507dbc8193ee79722f79cb1b9f002c5518bc6c8e9e261e53c5e8d114f2263105779cb1ba05a46597de45e379f3f)
(br 176
(k 9 20 0x487448b94f62e4ba9edca721cec33d38a815a71f084baa6b66e15c2a2d36ad88e1fcae44b3717550540e1f07cdc5a35bf34d6aa7038b9174725b144b95c52b60d78aa607172dc1a3a3fd338ae175a92c8f86325380751ad87cf62ac501922925da748a018a8e85303aac8eb617206b6c54981a8a3fd728535b14cba8a2e869080f3a7622048557e3d1690e1581413161521da65d553b07c5c0f4134e5d070a8ce52220246f90714854646c1f0a47b51910d6050154d6c3e7600d86671930c426728d38d43e2a1b311ac5605488054e8ba9d1c120a28a47195fa45ec2b028246c3380c31288bfed9435b154d0844a6c945520934432570a424aab65e0b60649114a6e54e9e9790af22218f3a4b229bb744b5b2dcb69753a884902e08246a4b97be8b8178b8f54eddab4d052657904402ad9f4f4bcba250f4b6092590efa2e06a68d90a4e90d565e0036edd7d3d19209970125e9d0bd3ad98ca88521be8aa2b148a6b6371ec561103bc898f604c22db14f20ad1cb55369028453cadb5c5b1b2535b113c8ada4343b29886d7024fa2f6bb4a5cf21a1ad6d460451ca6d215a8d02f28a26229f451979f5e47b2a01f6132b3485612010a944049149251130ac12d72f0d51a05872c3108a0ba8b2a27025386c62be2684df5e4024fb9691811b86c26c20c54fca0d2f3f)
closed0_2)))))
(br 108
(br 168
closed0_3
(br 176
closed0_4
(br 170
closed0_5
(br 164
closed0_6
(br 140
closed0_7
closed0_8)))))
(br 72
closed0_9
(br 166
(br 168
(k 9 18 0x1246f528089b234985d4a12269f82c720742ff2895d1e1aa0c7f616d21bd3e9a13019bb864521246570eabb3f4da704715dbd4e261fbdcc43f53bb919a8db13268464da70aff13190466adb158fa35f31eb78d80981986dd7b0dbdc657e493929dba3950a0c9a26c78861306cdca7762e34b1c3fb1a8e94e07299a42e330d8d22306dc73e0b06423a1018cc7e379a54edabaea0d8cc725637a1c32490ccd2370c91a9c16ca413b2f00e3f9ccd6c303f41fe2330ce57c3b08dacce312cbc86218be80e1f6d4181fb304c8e9c2993b4808623fb49047a353f588a737ec4c76591fa0ca72ca847e092310ed3137d0e9984704a8c8d066e1b8d40fd9cc2fca5d7482f1298363b18ac4a61564cf97a5e84e461d5f37e897a3109d7a1fd090129f0eaf9b8ba3b0e99d38f3a73cc7abd208466a7d0f786c79f195f9c9a4be641d2389471390265323048e48a0ba74180b0484dbc3fb3f20c72fa096db0fa3a0c3a162d4fd5a7d23690fde2768e5f4f49f1767507c90c058265c0b07ca1c669c2b21c1b6c1f712fcb)
(br 96
closed0_10
(br 102
(k 9 20 0x3ff0b4b0cf3c121e5d5aa43230259a1905944e4b6768751a6883fe2fc9ad1c57129b73c9d23830680207c8ba1645738b955a2424ea430795cad85f68900849d6cc052ea1c13e43c2a2997146ea39149680a0f1c88805528ed0e2925010b4f00414815b51a8e310c434297891402e900a66ba2947ff5b07e41a7a9ec60ffca34f478009dd3c1e7f330e8868e0a0f8ee1f7a96d3ce62a09294465b1e82c079991c9e0a5282c9e12c614c1216130c86b3b8242a1f33054128ede0193cb435869c092d834862d8052626928524d2890cda1f06068258447e8ec120c4e65d83ed0d35a8e42d8f711fd9261aab004f21183471c48555c18e21a3a08aac2bfd6a0f0fe84e0d842c17ec24faab03aed24929de72169e057d70604b0b1831058b60b03fb2fd82c34b53c2643a76929c8f6c8f4fa29944fa018322812c2273e2d98c1607f4721a14a1d14451483c1204cba3ec5b138b65a16c464c2d0145a8a869e7102d27a384ca6ab711c76c1f018b69e1373b66cda416c648679a79f2bc322d43846d5849c9241916926ab2184c9ed21ac24f8d60f698c49f432b08c166f4f949260cbc7ab9c5a8e8d0494a18f6a342d36853660d476301f2e99bd514298b41e5d3373a3413632e5990e0d7493a048feecdbde47122416c670bb83d59d482fb46fa0dc40b599ebad1c07c5766128307f64af28d69066c64f4e8d68e2b00a6b00998253a0a8251e9c6f1fda4561a015db2e5ab4c18666325c630fda760ec4f2c22ccf34e619f3f)
(br 174
closed0_11
(br 104
(k 9 17 0x235769b2f234d21af471cfb1d8cf50f4fe159744c8c1a03fd4e1d85f913088c4a7217891a6826251e81f77a23cd209de91b086a184de460d03c4209379586f239d285744c5d468d45289878882e9648cf4c431694f234ea3fd85f21b0685226311bc7fb7a9841a04a84862b8d9d8c53c13bd2f371147a3511c820966934ab30b1c828a279ad385e1fd9885225208244c430c426ae31dd84d4364a7fa826a284d9aa9c71e84231a184d9ac206c6222d49d9ecbc66a684c863250d9a7a66b0a787f61a1604c4fd036463b4d5e9e8460d630d415c70c4b21d8c4a6224d01e593b1b3d2f04c1a432698d8e1602605290a9e9847608c6a593b05979bbe9d64eb642bf78bb1e2be6a2859125d26be8468f3342d520fca7d8c1d8589a7d2307e71c3182d7a371326cc677a7278c7d6d22781580918ee5d159077c4c4f03fe9c158a49a9f7d068d86e8a7a3580e0981c629b75349dcc64fa729d8e6612b3cee6320a3c9e53a29085231438764106827c9da7c831e4f3d1b2fb3)
(br 100
closed0_12
closed0_13))))))
(br 152
(br 168
closed0_14
(br 96
closed0_15
(br 78
closed0_16
(br 82
(k 8 20 0x11d0e029509b8a7c8a05fb1386b959214855ea051fdc858de00b8bc805a2e68654267649ea781f472792c059929e13ab28b883f64a3c7251711e825153ed21a28e32550288c12452f2cd1a26c1d1a71aeb98e4b207c8e2377a34243f93500baa2504cf80905a36ac1189b99643b03d2c0a15354fb48134292ea42294eac342e80c72a6122e9160e0647e0b7b46a387ac282c474500c4eac25e40b08c0da423446091cd587f6c94aa3de4d2239cc0b8244a030d59a3ce63610c0c0a7247e3bccd24f3ec633a542171803123f048188b01198fc153f720d28e4b0d5982186406f21a3d8500a09fe3e1607e8f566510d0f4211e814355602e20723e1a22a8dc88d3c670cab5664f11e03b305849441f918a80c80ea48c164f28bd91e55052f5f)
(br 102
closed0_17
(br 138
closed0_18
closed0_19))))))
(br 168
(br 102
(k 9 17 0x40b6d3209c9a4adb1c82514b89081f5712b68088a898301f239c24927533e1c05020ecde238ecdeda02009c4e41fe16e02e246831b403248ace506813d7d1424e24c9c2407f95d0e25952885a8380c3aee9d258adf40e86c8e2b0184945162992df4e5844a8529f0ad152a4e3d099da4a83f592faf20b0361f23bb4253e7d613c4ae07084569f4e84466bb8676a4a88a7df58404b27e33c5286931c9c49a299247225148a65775134c22a022a86f5307fa1c154fe7d5355db8ea2587d542fb2dd76023fb710950e3f81c42664e80b080e9f5c56e1ff3283aeb261221ac8c17d0183fa0110c5c6fcd482fb4384e487d3ab6cfe0ec4a21330fac8336f44804a617e5a28e96528761c2ce75496472ad0091cc87f174fe9d03da93a2b2743e5f9110909a0ff9ac6f2381cacb754a3c0eba28552ed8f26ba8484e8ac241f3b92c7934059216993f69132fab705824321d04e064b124ca954986456c272196ecfa77159fc7d73ba82b6d3b994a75607fc52772699e2929871b71b5848a124dab1942c5343ccaa8310e9590e5326719bc211981d4c96870e4061cc242d8445a453398a45fb01f216c9432f)
closed0_20)
(br 176
(br 164
(k 9 21 0x10506db2450a41455486e2190804bb6a08cdca2813502a918501492014690491dd28e08d461f899d0e4392c3e8a3528cb8e8a2479045d4e9fc830a579e8b888da15488b5298fa4e3d1767002ea8d87288d84181055236e2339860a1c2a3e3502c0c28f4e42d16c0bed6d030a27371221537138e45a22036144e0212078862e0183ed2a410bfe4b0f8760e1504b4d87c8cd40c235b9a6350187c1c9760915b75e671d2350e070e8ec6c035a80ca1c7f3c3fd078e82e03174a61d67158d8ae173d95453239d8af6a0e4983a2a092492da56c2b255046716d1e82863506e06150ac6a030a8b683ba2fd244216e9ef3c2a27f9041f2a20f95e6907c8f4af970cf765306c3e2a6e20a0c153525c8a1520841dd4b8d406760f9511123c0fb209caf978071d0898286359b83f8eb69948d372157627fa1d581215d9552910733691bb1fd22864620c3cea6c9d42fd1c828434391a3c5a820925c088220c32d621d301f06450f8ca9107d8e83e19168bf405209c82d2181835b6811544aa92ba08e5448120795de9b28a45f40d010e5e6123d42f82831c872322d04919381a2b4a9ec7220c797af96a1b0e85f978b57c240b9fc4a08cd83233a1c1f65ebe69c19ac369202d0c8e86c7f112f5f1b81867348250601d7406832f5f409582533a6d7c6e02b6c6178f50e0f0d55f02010821e5f630d9f8925324cac1e2b98dd43d80f1c8a1e80cac8c4c4196c122fb162025b0482304ada28e44c2480c135617c9655a39589782fb810d62b813fcb)
closed0_21)
(br 164
(br 102
(k 9 17 0x13a8d1181621129984a360f28cd9232792413ed4ef627928c680e2c4f2ae7d2a9187ecab279240f2793ce89e077395c36588795c183a8d6788c341992d620b1e4e20b477700e8e4b32a854b3a1982c8e892b0cc89ad1582d14242786eac1651856091f7907d44ab3d3915a9eb13e8332b27f80b07254169e058108b2a09392b44c0923419781a15804737d42848bc2a60eac1f450944292b603e44227bac26a9778432f5485f3c0b83dac041d0b402e2c15b876b3fbd0a2fb72da4eac24341284c08018493c021a21408a85b48262844e63bf4e8ac5a250b1b40b36a784e2363b13dc840d80ef7210b1de23d9318de9d08cbd88d62b1b4d7627b0635abc331b274eeb921450124f1286a3da46f24a240b369583e2a0781e1f2be48a120495f2e23d35124564b110546783857c51a2b1b811124e71793f)
(br 104
(k 9 17 0x4a8ea074a9b6c416ab699142b57974a904818830ec8293b777ec9a5ac073a81a9e6900f6e450bfc24840d04bf89fd04a1f26b21b18fe194d9b4bd3a8059b1a0693a33035d0754e819a8f9b80200b3486160d1b80d4f179b216ea035debd4f6ee784abd0f98d5245af4c7be01004dc8df4bd0c606250f8c63741fa8fa49b923068c6254108c82661241f22aba84c69e0b09795f0848a692a482458dd1a6da302c24e9211785d0f008db533683caf3483e48546093b0124303ff178245fa358f0b6304f0589848f5e57c708666d121a470ef865c5626a870f01fb210c974eea1033aa5d508bf56217cde821e20a5b1c08881e251fc56792086e6b3f858074600af4a33faa5cc84046017b7d4f019280b00bd9043c0b0917af82579549040d20858bc0fc5864922bb39b4ee4f468ce4f05a34ac6b2fd2c088dcd12807459041f90b2788d7c6e02c609482260a979467a068044f4167886ae7b0a858210781d4cf22995cda25012ac6e130e0a8954797895ed463fbdcae3195cf4164302c94412f4f813b1b)
(br 100
closed0_22
(br 140
(k 9 24 0x3caea29e2ea34061385f2aeab0dc24018540854a20344a018b01a942a810513a335d61879860488702893e804a24e24c2b1af886a91291eb701eab0212161592c3e0091e4181847ad67272e9070abe2186e120844eafd30107b1db1a186a7d2455426042c5c36a257cca0515685092790c2c01656d4d5bd8167f36a141a2774bac02450941af8145f82c3c965f8104483dec46095f01398d562812163006852eaf81fd0dc561f0917442be164b1700b2b00854ad40a148563090b9a642be76223d806ad22a0c8c1a00c9f900c8c5b5a3718c2b918b6b46ee62ba9536021a8bf0ff4d442b71e9ceb7948b508684802688bfe4295e4ea4370b4027d0913fedc2c4313b3c1607e88a1a035f6dd44059176e231b84946f44c04acb0aad17ed12635f408ea630b08c12630587802830128985630021a81418581e0b271100fe8039731af808588cfa2e3188c3a4d8bf217491585f90b89b0911838ac340f168df6c2fc818cf238b926376791c1e7a2484901d2a34fec601ab80e330780cac4901b291c189ad8e42950a12164b71)
(br 144
(br 98
(k 8 20 0x13f41f6270caf57d134aa041d4f757063fd8ae66bd8779e15c563713bcdbbe8476d3343f21960cbb48c7ae49c0ff8980332a46fcfa8f2dbdb180ebaa1a7a5431a29b2d1438dd6e2609c1e25453c8d87b52909aa6531938b858086b1303602070aedc841ac6c9ef64a01c3a161e698dcba065742621339596a099581601109741f045c131086a1b2506efa1fc84402c27b30647c11717e375c8042c3c0c3403f2ed5d89d0c5ac6e74a8450b2a4570782245ad608bed722b9684ec133631c810888744e39635c9aa6a9c81b75a95c85c9a041d8581facd438f12a8f169c89fabd4f02eb98f13f49f6e0342c4c2e44dce4e8f27ada081ba540d5e3a0e85d462207c5c1da79050c84a30b92a76361053d2a273915)
(br 94
(k 9 19 0x24ddb2ab20d1eb70693f4d422dd2027b015861e0fb025459641f6463dad430349c0700a07230d00a0e14150480a3051a1fa687021984121b995526922fcba6a45208f8d6413d8927b2090c0d0a4a10c37508676434832e955043d460dc330aae408356e12161e804060b259e6374093c4e120121637b76ea049e4b2a2e4231f20966b4e904905540f80c8c643b5166a1213ee5027723c4ff09550c858aa1995169c8168dd3c160f81dc60f04aad188102a782dd255253395a3d1089c938540812430a85c58208f41e094f33a55545a193908a6e08d5e373539d6832af3d22d6f0a04868193d8101a6b352090c6e010066a014561a014f971c859d8d80d8cc1e6b5a01a0cdd02036561f24904135a813901241518e8ec721605f285008ebdc1d1b951106c060709fe091a8127503bb2b81a323921904093ea3d544313fdb2193b0bb529089c52908dd5e1404b91023775004ad9c41d50ca15addd502ce00eaab8676a9bc98811b8823f77da3392636545c235185c0cf946aeb3983edeace0f86c12720722e477257a949f0635416246733fc72b908308df8ffc2e2701048f601035de8f094ab66ac2c0ec1f6462703a99cff20b97fc8c1f6272ac4e135a0b06be8d3830c81f55168647449518881d878ba770555168646c721543c97720781d7e0508864724b84467550c8dbd8e9ab00f9238505ae4722d098163)
closed0_23))
(k 7 16 0x26d16ce032096a6745e686515a2d9c8d2a00dad5e074595c36251259adb10d9b1606d9c4a41732179066f70f13b344a4108fd2107a54da3a81f6f51df9cca119ecaa4fe9952a864113fe0fb70fc87b273aadeae3425e9ad436ae1aa4e3fd918cf9e978bb11d4f6410b))))))
(br 140
(k 9 20 0x31da85fb098525355e1c73c8fc793184c1e2b0e8de0e8c5326361829247c19c494c1e032642607ae8b45d01a442a6f3d22414d129f9055d79359880645945321fb0a8e8533d0fa65d6133581f07cdc0ce36a1d171740689034a6e6578062d73b530532551d630701c62910fa246f030a8133d02d151d1898c8c13992f134629b5789948854f4e2061f171102ce20cd22e2791f93c626300712173193c4d1f988bf48d3242018bc1f1091a647a0e299351f1e8b8172b0a99c662d1103a380ffe5275893db2d441d44aa22481446b6becb631fa45620ae8ee1258940a3ab54883a115f1f80e095d5a6114758b8b2d3c08406be15d7d1dc29a1b49cbe1098b2d3de42f92c1e07a899657473189831571099c8e434898d969efa108443e0941e5789130444721298f35e2e6311c5223ab83c579355c54530a9345f2c172c55e0ee13592c18a68af962a0ba3826af98c498d6c4d6591d229e16128cc620ba2caa1e469681e4b6982fb2108c482269bca3842ebcb1121336b86c44b039691a3d9b624840999513625b0363990183)
(br 170
closed0_24
closed0_25))))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, true), (172, false), (76, false), (160, false), (148, false), (162, false), (158, false), (156, false)]) closed0 rfl rfl hr hb ?_
  intro q hm
  rcases List.mem_append.mp hm with h | h
  · exact h0 q h
  · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H3 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H3.result
