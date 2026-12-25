import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2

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
def choices : Nat := 0xedebe7e3dcb4acaaa89d948e8c8a88868482807f7e7d7c7b7a787674726f6e6a6662615046372b1309030100e1dd110f0b07e9e6d10dece5db05d92117df152d082304021fc1eacbe827e0c3cfd71bd3bd0adee2cdd5e40c06c90e19c7311d141625d83335293f12d62f1cbfd277b91a1ec51828ad10da26602ace2039244d2c41d43843b7223bd036c2b52ebbccaf3dc8a59f5ec6bc32b6b14bb34cca495c9bc4a4be444aa23cc05399873a695f58b234ab4864a79e5130715754a6593eb88f45b0a1a3964f55a98347915d5693959c4eba8d989763756d5a4292a0ae9a4067906568736b5b6c81528985708b79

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


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000000000100008004004000050000000000000000001, 0x110000104455d5548040000000000000000000000000) :=
(br 150
(k 8 18 0xd00691cf0690806ca05e3701089083ec268184d7c7d9f18c0117a446e2d945d41c0898ca20299033280fdaf994fa31330da561127aa80556d9ebeda3fec0e038d0c63c2c4f4580e8593d6dbc312e8880c2680b18cc914680467e9bcca0d0951210501080b18746211034c65108f189e6327c90e017189f31e0a019547e08d212c80a0c0c27a0c0cb67eda0bec70e01e301fa5f6e8699c2c8218806835b28906518b33ea802084045f9505488484106828fabb224122f758d3382c0143f90d0bc0275f58d2099f6433f59e43bac23e2a9d4650bcebee095f6e90e1306825925db281c2c050070563014ca06da5d80504070280434ea611f0c633188e9d4a2015b40c4181f6065103edac6020181c0205f2021d2341c2c03090d2177)
(br 72
(k 7 13 0xca0b46c89c43a7d014ca20a451caa7599014016ec8a3dd6009d5d63236804eaba07d8d5db6a3c7d4191150fa9902c8868f80607daf83936958c4de8b75802375bbac07d9c9bc145e0681424010e834bd0c89adc0d0c9025b01070641a5b7b0b22ca2197521)
(br 90
(k 7 13 0x6d04c027587c86444f80a2f4fbc838641c829985e4b470663aeb0c905aa2f2781e782fa3c27c838055c01030511e7c34910c6a2012782844cfd54fae805231320a6d00a6d4791aa93e46d01a46910503908d56d2463d1cd52e904a26d117b)
(br 64
(k 8 18 0x25f7402393ab840700ce594257ab842500e511290994e4e2ea4fb01ff48b6b8463bd13dc6113f00227cb1845c70fb04f13e48cbff489f84c223fb6a8c617db834d50bc5f22b160a07f6812f0980607008c8e2104727e4ab15d8051ae11b6fa0a2a20ae8688747fa030520862261a5d87e032a807e80fea6d392112881070a9c77634b205910b03a1300afa34637180e0117d5c061a1508828a40182800874842f66463c17c87f6098073d9c3397a45d605105221d33bacebb73acc82ec8646356eeb0499c3405808440aba35416991387539918d7591663051561)
(k 9 19 0x8757a7c0d46b6406f71ff405fe5b0d01088cd7c0b3c9040a8a4c4c6660a9e4b6757b98d1c577b8665e0d2c9fb282813310c46d02c547e953d8a415561907208018d02a16f7410441401088c45d8d9f1fff56061f48ef6613387e031899c3f2a9b8a87e011918c533e28854c6008dcfce31a124a104ea9f2501a07319b86ff331561337fa382cc8815b8ccbc3a018294e4a09e8b4b11db22bba9b82ff478082bd434010180207f50e8c8032f5d21034ca414f938033296415ea72aec07db1807f8011bf29f97764ea018047fe058d251f40fb3a805973a87d112a9d426058d25f708e0b32028043200c5a0405b68141d029badc32c616cc60a192c94444408ba6e8b08b6984a2ea01974af098cec9085b884c6f20b17f6320e048080ff3189c3f02d8c65c928838a86a80c68791910805b44e07bb2211c62512accb443182a190911c0c8c4e0c4c647224a03b95a20fc0a5d116d84cb15500a630701a7c1a8e4611c14aa9f08e0ed9019cccb299c091ffc0e0492a61184fa2558918281c1f61121eb)))))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000000000100008004004040010000000000000000001, 0x110000504455d5548040000040000000000000000000) :=
(br 72
(k 7 15 0x52646e79650620a7f224ab47332acdf3ca7428c5ec32004c7124fabe31129385f60a7f064beca06148148e7b093915e521b92c0d7b8065acaa3008030c9687403923e01c9afa47993fc8831178051f030483eba72028241fd98d6e16c641a2609af9121)
(k 9 20 0xce935782f05fb3190c6f091c33ec3331234fc31037d11ccfb70b2a8ca4234bb09a14847fc20157018680d00e0306bbe71c9200cca1faf71d6e5a476d469578664140d32842990620157018682ac882b74cb64294c8285e13269744d359f9ca420c8f2194b9d8d0153a8d0dd3af227634642494278fed260bd0e4f90be417c82f93303258db09b6eae7802030d1f00e4a44b6ca28d145e4251e5449aaf248185a1f11fe65993cadc6b1b6d6c50f8049c0ca421119941b80484074d32ab80c34a95b806e2655d0508d992d31d1c4118818061a09db94627abc14da029cc824f032511a0a1086ac98a277783283fc0dad5efef61b8444e0104f8a578280a0357be86b0ef28c9287c24e4492881c12010ae03a91486812e38dbdd4287de4b25254a3c52030d1df2590bec920d214263f12dbcc91f585894b1caa0146beb1459be801c724aed1aeb6697e4e0e4d01d468f3223ae8b63725868b7793d8641abb1040d59031641a8eca1b5d72600c8e7b7d47ccbf846051b5d625baf3c7d69ce89de43f1940c0e32518af7d2313c6812d50fa1972b751f207dabc8dec01004ca06ba4a1348e96eb01846030080a4a00c682352ba3fbac5e320c832eb47fa3e641204d6d027f6c9ac06090d219100206552383dccbe939321f68abc234c85f6f2e22a91c03591d7320939650aeeb649ec1c018c4f2095b994a53232a140acfeb2302414a580532471a08d2d23979048c72055d250bfe0a49400c0e5a1d6546d78141a3e01acc3e4799919f))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000000000100008004004000010000000000000000001, 0x110000504455d5548040040040000000000000000000) :=
(br 72
(k 9 17 0x1221548e633d3adc5220a14bac0a9f6508f0af5253a8af6513a5c2a91c3137b88290e42bf81405eb653d005032201928de85752ff90a61015c40565006f5408e3a97ab687f60fd0129fa940a2c329d58d17ea05291953e0b027760125518070311d2c6512bd4dc02eb4ff8eb2691e5c0e7d99af054ba654c9d586447c550582ff1fd80bbb3fbd87d1e4f9aca2e30fb08d61f4f8b24b3faed8416ca3d47fa8f1ea67c85bd988c21f1481f7521240b6b18bd8b27d613db50ca179c6151feeaf05ad40ac29fc8347da84af9166f0a85f6c907ade4a0bec0100724036391389223d0032212713792cb8150082d019280726442fb0b00b31d78a5c57c0901c052d0e854034704d787b392ed921502c8859bc0a82b2209636165052132082e5c6b0f8c4e3a90a4623d6591b5dd04c5b718312d3a80c3e1d190080e0d0f9026345989b92205178e40b40b22396d3d80fb0c8e4f62f945989e85a14a3eb0f43e91245e43d0264434a90f8e57431b5610c40b049c8034740216eb04c883872661ffc0642cb40322f641952c609510e40e1d6f107220d1741b5255244726eff5e42208bc167f1cc8205fa5a5e1f6bc26610b4bd5f60b650dc841d017b2ca21390cc8203710aaca07d8150b3af78844fb0544fb6d09c42c2af0967)
(br 60
(k 8 19 0x7cbd16a4c63308442af6f70b41a317586762fa088b4fa35fb82c1e8185411eb1780311bac440efa0b931f59211318fc8922d1119bc9357f5b88153794bdcf600c7a3f16f5a35f49c2fb134aa330cc06049f64cc4238a9f4b24b88c0c9ce2af5f050b23e048c62905eb00d5e8545e8e33053d0060773817acb20a82a5deb2c8882e459439adcb6eb0d469d64d3d849740341416830143aeb41a042205a7ffc4f56e0791210b3236a42a44bfd0467d05083226b2ff60c5f31884bcde7a328842fe891b38235a8265c0a2f4882e8356a260910918deaa104124621489b816bc37bac12057a918bd2283e3176270291a4506216b617f)
(br 82
(k 7 16 0xea067c4084656a61578397621d18d2f8f88e1d13daa0e4a5d1d4ca0041cba2d0c8f854070197c7e1d40f0d464a5e0a8d6030a87e6e4a12369d4373792c8e4a820012f23213e8037d19064bb49aac0c15093a86b5581827956a1882a125d39253d)
(br 88
(k 7 13 0x2710a1406b280321a903fc1527390062a0d4c91816918f4544212497127904f8cde1a118e4d1afcf611c63ee2a564c5d789081fe85fee3c59938c640531cf41219af911045e210489c930126d8861dcbc75e414b919322520824434613c8caa9d12cdc3d11a1d241ffcf446821be17fa493c8c231eb1454bc7d519ed8a12c2ce9f)
(br 162
(k 9 17 0x449e0f494b299630fa4a873f014324f2c9ac0516864d63fb0442a19278f8180d08e0d47f8547d1f0709c22aa0f86b67eb540f1ac50a818976e0a098fca2115b8640723a58976ea4c0a7a1913ad40c941ea7dea46935a87c2bf4f45ba78472414b2ca204113998c8e811855454110c89c0c09b68fad4b72381d6b3e4a12624f994259f432038d238f4024b0603e25c75b81a0a02add941c7d3a8656a36b2819b725030325a819284805458be56a0f9453faa57b08ad48290b4032a8fd8e3d237ddd70803ddaf0540ea3c50b4591bd58062d0105b3e263d004ba1e904332f9217e8e4df0482a1f288643582beb8f764c792e94455288a80a933dc52508e634d4f87e130449f29f0c83a1c27fd3e1f7d0447e515d6789e322ec8d262a06ca0a4fa3ec5168dd290725402075da680e8f322be5c607014f2098ce381317ae8640f6e0921eb)
(br 92
(k 7 16 0x55d885b7639280a75651f4242f23aec6e2d1516c1bee19416656a0685f6c900655198a6647d712300cf768919c55e7a1f40fd2e452a903f6bdeb7659012792edd96744013897fc6a91d0587320bed927389c24e4688e48cf494411782a120a66412720c6462a870a42ff033d65eb)
(k 9 21 0xbd6e312bf42bf4c40c2f009bc8e1208944068b428a93222cc40c9c73378bc661545466229965050045a935a8626f09709d97d4285b91cde62510916b28626f27050249e9d5ac6928015abd9660c1788c8546df208025f4a4043a210a8195a8546209d1498a40be4c53a6b551465c2f01d791800949e49c2a213681336bd41c1691c3a2641518052c4716c2f97ad78491bd92b387cab1889c274aa14c6238388e06461fa1c0631579338a7a00c2d27e3adc97092143e93152329152713cb1a2c2d4b43e798eab71a6484c70a8845509eaad1429e956c72151388012a8de422f9730840612269c4df79b70f50a238f4629523490d055663581fe57cae5525116e421a72295d15d9e269bc0ecf0a43775ca59041d10d14cc8a21567f08420386621ab51099c8289291cc69306884250e7acbd604c3d0bdaebcb2ce088114d13e59e8b970940d04beb78287193f75625949cb8332d2a92e8f320081c2a1074cba8314818a3318a8492f58c939a8c1239670e313e7752622024fc1ade990502f032d1b6b70aa16ac5e3f04a3962aa0499e261893cfce441034aad30347f629053d0874d208a97447ac17f85f66134299d6ab2ca0bd560923014e62f0342be44fb763868291805cf3ff827ac844c91cde622501c09ddac45a0a590540e2a8b4de29278289664231c8b484150deb5a852eb5ab39381a154981221178fa2104808fc8fd407f642656f904095e906d42bc212e889354818c64f04904262d0d00426ba1133827cb8ab4732b1128a82a4b9c642df3390412250122d9e263f39eb1f61)))))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000000000100008004004000001000000000000000001, 0x110000104455d5548040000010000000000000000000) :=
(br 78
(k 7 15 0x15894ea9f910783e07d802b61fc8c7409bd6c6d0fc48d2510305ba9eb3e2b01c420d2480e299a4b206144ac061a299acd27e18d4c8a42022640e5932a99992cde0a0fd0e2f50348522591f6ec2c4a09404922a994f93897114850e0d0245544415c8078b1140c57220d05eb)
(br 90
(k 8 16 0x2e94c3fef12d132e976b28caa6917f2a4ce9f132578c9859c74653e8cc54b2a34341d25af73c03459397aa9229482d295305032a92db29d654b28325b250689e4411fe4b65492da2d4dfc7ce904994838cca63e69788280667265daca20c0e44498f9540aa6af7fd50290191138745da4d32fa7589f669271044e74c981207199cb2954144e9ac6aca76b3c1b22fe0e42fb16808cce9578df6277f53511ee14404964e047c8fee2c7cdf5111754a4140fb297dda917f7b02c9ac0225032882939c40cd7d257a37009ee2f87c9dfd4d3e00a1ff4f8b4fe3fd70a1a52c4b00a64ce7f270657a0113ed521e52cd201f16506e0a028fe05f1655316eb954829fc0e2deb06e57bb4fe1fe8a3e20a196519fa6b90cf586e657b9121)
(br 96
(k 8 16 0x5b85f60a7f1f80a7f991fc1f3fa8819c83c4cb24d5429e82b887d411262a2d4509c7f20ab08a25903ff1600c4ec61347e3e478b18deaed4a8bf73dd9389fb323183d03c911665e65c8b03f451f2a818b5f403bd051840a27459f42a87c5afa061aa057d0303ccbfc881e3f81e3e16c2b087231968990fa08f41a319a585fc0d940d74c03a6e38242a2882bce0fb739014fe3f8545a6e47984c4f47f4398c3d03308c28a18ca35e7f0981c7f358b9121)
(br 92
(k 7 14 0x875af48d472fe716589c27148ea966f09ab27f3309d765b018d5954c07f3be3e1e0a47c7ace288271f1946e4f923da81bdfc524e2db53d3a9284e3d3a8d4753f8fe025125be8df3f8a4eb6aca05a0b6ed447cea7f0107cfe4e0f91daa7f0ff452014b2591)
(br 162
(k 8 18 0x2454c10a8c64a1681006090083e712a9ec470484d7f7609b7cc60125972706f2e253d01663238dc024ab36a0139ac0cb6c602190b0b50b0725126070b0160e470df602059bdaac8d594630651f578d58c043242249cc4a8914816290f91caa08a5114838f8a2aa4706292172e02c2fdb5252dc7eca4e07c4a928100c4ea217502060d7185808280fd388b282388d4325eb55043c3732807ab52064421322ad837bd6d0b28ba8008fb54165124ba814930841eea51029e81f973e9481628bb4290a80664172e4f163282d8e2505b652a894040e27193584927a97f0656a8145803ad834a28b31050fa25010380f52fe41ad43a3d0b4140219214b)
(br 154
(k 8 18 0xb54ea645e8086582b20086406409a4010c8580c4e127201634014044f1a19189ecfefa0dc1602191881564beaf38c62510325e7318c380c5e9b87fa191884abf2c09ce60301028646212727a00873635e864063122a2cbc010643406d20c832b661458983487fa021939ada240612a61b8c41f4aeafdc345894e609cb0326e1ba69c8378907cb600946259cfe3d45a9a5875289c83e97cb20a13892da2c4e188629613a2c97aa7695556a28557e58ba7230825013718862a2af093d0c47318898bc120681a398927f4e60a8b536f)
(br 158
(k 8 17 0x18be5a46874f5f40d072350313b2878c64700ff05a4abc62061bf5416aa331cd5e0b650cc9a0e47a16026f00c7a009a4e4276f7d530509206b74c8c326ada241cd34f627db8cd6b627010017b5ea4818ccf45b44a6409329040c3c2732cf41ecf6a0482c941b8380407238151a016d01cca03f6093d1c81dcd6c1f6a86619a685f336b3d21452193587d4c0cb501a64944b17c6a05038b75)
(k 9 20 0x4903472021609554131f058b70680d32412c8263e520fde0da97a01894aa6f45ea94419c941ff0aa0cf72e0282aaa2573af8be27cdd8df1e7db5006024059c2a0f3974ad42c258251c1655124542faa8156a0b037f3d00272552d4af8f1c9e8063313912aa1fc301c0602c7f6926f148d20b378a5d4fe5e4481d0a0b0df22f33139544c2e49a1606270900c2f92cac44281bf9a84ec6e384144868bc6ab239014a4438dc6ab2397309c051a8345496aa0de0ab6049f83402826d46f269642ceb12075024505048bf1c37829d62c1c550d2aa4e0287b0100432ce05490b1ac35c687d764e19b50352aabc4ebe7abb7f031cc9a1af540e0627337d5304d054fe4d410d17a1c042f07004073f068484f9002b6b75a85954822f824161f7f154662a89b3938059397c4a025a82c5e0e43904546a1e264042099f21537239ac34318fc04aa0d091b45ab30482c94f40140fd99b8691f6992689a3a96d06270d25ac808cc0a4a69ab31f8161a02035246269150f20c9a4b69abc1d1af180ac2251a6610118aa8ccf5cc2d5b8349f497041402f0532a60e01d6c1fa68150b00928050a858c5ccf424e4009790556470bc821e5301c663d239a8355fd89cce12115256e2b9980b2885f07facca2bd3f8a4f4a6ce1f3508a0217f854ea120c97b58b50d5850572c105807f47e82350b3a80bc056a070f03fc2c413506a485ed6a6b20a4bd03ea63d0a584b6c65122a485d3528825ac05345a8c8c2a60f310365))))))))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000000000100008004004000040000000000000000001, 0x110000104455d5548040000011000000000000000000) :=
(br 152
(k 9 17 0xb6935e8cfd4fa898ced00697230d948480119bd86e1c090e80e094f470e6b165550e472af4b6023713466bd12b85eada6167002f56c9c4b208f94da61656768bd800b386d226102b2c785ff2c86e7c2c9301815221b118489f8468e0519be81fa72034e40a5209af6931981908818cce48d221f4269f02919c41e5207ecb86739b089416d26f52494bd8f6610da4ccca206caea01416ea0442c0fb3a96cda0fd06c0a113a801050d2116175e1079c85f053aa3dee0f651d4de0f5101c91f29b4c202110e4140b4984691e502832931c5ee055b089c8130108b2ba80a0f0466d66944040bca003caea6d02944e41f6f642224b6251d00c0bfd94b2e1192e90ea6020e994074590894dc5207434ba0ca390d232e808ca22328fb6617c04fa373283f54c7d19804ca1b290511b261b0284c109f45e033094fb41914836dc2112849c80145088067b5e93cbc260912b2ba8f8fa49c882f0338d980d3e80d7d0dcca7d97d91f0881f7d2385f62503452ca721b194fb220a21eb)
(br 154
(k 9 18 0x25e67374612f45ba85d068f7da0fecbfe022601c2c1d130881630b94171aea02d22ea67511b22db62b0185ff3a8ebb607d808662ba740e93d16c31aea03ecea054241a9a368373c049fe07fa1627804a296091989804ba88aac2a3309db8015108b3cd32a034bfb658c59e2fe9a466da28844d2cf0021ab72ade0a2db646eb6c2f976af43208f859c7c015eb68581e02d22116d658d83211002118d37e8fba8ea0447c01006f4c61137b6c4828670ce3e1b5b368585e6905ba813fd8cd2020a060fd00b230a622f60a070d83c5b4480c5b844de460a028343e3780432b6260dd580203029a41d16c040a0d1373064060500914222f917504a3683c3eb616022015b12bac881a112581f60a3483c13fc141e6927fc5e02060fd5903e590040cc2167b0c14c93fa5600b99ca5c010692c73187ceec8c1c8dac4090363e8f0d2337d8462b5f03f41522122591f0043669489640c2cf61e1b8643fb288110500c380a19489cc241f7b06c098684436695902ec41b2c4b3ce394c9bed845903756502200b88112ff89f7b31a044deb10263fb23607d828889bf74942f012c8580202c641903cf6610102477647d9c9c03159aa110342584264a89f6116a985a2f505eb)
(br 96
(k 7 16 0x1503410983f01139f4b3288a4ba22308ac88f50a818acc2952ac1567834820fdcd869d20cb8f8948e55990d80e3114b3c1a9333c3303b98f8510d2b65265921b0031f08ec81f646e2264fc8e1fbe9c436659105)
(br 64
(k 8 18 0x234aa07192c855d92f8783a00c4e53010daf80604c057cc21b3641c3d9422aac1c43ac82b3c85fe390d3041fd39974fd94119cb880d65910100fd4380974aa470a888031f80844cc0d0341fa1186c3365d948a582da7922224b7d3286ca4140249c277b4f288f6291106c465905423da7b2a42abe16104442a0109ccb2f2233c742a0785584017b14b3928be08826beca0fcd6a90b6a8bc090c8445e0e1fafc2f29308a9a2018fe440497740be34fa018de64e2e1230d80a0695466faa612df436c22a91c590c8680100125c10288a2ce65e440511e88255b0660a1b24d1c1b06d14220f37db084a7b045250102586332206676575)
(k 9 20 0xf54f91ac965a7c66ea914c8a45697092b3cb058753da3f2c0fd304ea018c40fd23390627275237dca5f43f499d49614b2d664739738ea01c9896b1237d05c88470a9b80c3a8380caafa531d48f233203f4ea9705b88288b71018cc2fb148d811059d40b15ea82bd5ba6700603fd860a6753590780e462f67523050d94af81613e40a8345382b17b478d6004a25222639308ff28a7f0566bbd13a9827599050aa111c82c15224c8cdd46c01a0b3a918299c046631b752667077317c1105029918697d2671144127e0a021bc96371b0784d053a91a3863859ec711cb98a612470fe44141d6c14d9c2d22054a639078c8453e19ba8d8183fd0c5b53e5b23c3a11bd0bfa21b4f0cc02a2088bd0d595da65ecad94088d6134b01ff290a838d86a83f449296787fc11d10c2ca294cb3e7c469b4a4b32a461ca553e23710da4f9b5ba93338480cd9b32f81203c9656889f4109814329f4151a9f2923750783600d9d7d2a0f3089f07fcc237b23686d2a0f750ce9ff527c1eb6051540a3a8fc0a9f1d5946cb2da0fd0b1945ff6ea540dd982832004d7aa0b0481d6d262381ef49f02a8bac88b31141124c24c47e4b81918299c1ef64a4a8ca1b594b8d500f9444966f054610f32ac46c1d672500c8e015f27)))))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000100000100008004004000000000000000000000001, 0x110000104455d5548040000051000000000000000000) :=
(br 162
(k 8 16 0x1ce7f0a8060a70c1fb0aa549c1593ca52bcf1a278ad648b1593d663d2cf58a9289489fb6a11c2395809d70c272a437147c4ea0e522bc700601290dd1ab37e1586c729a78f5d183f01803010c84d169f397501c179141e2ca22241ea49e0460e8a470109d126e0688a3d8b549453414fe598fd12bb0e5be4911a4c1f6287b9abb8b0307b16a34d09a068fd72e04f1149e512d290103f2c8f83804577abc47a59c7eb050570081f58f40afe0f1120e51459fdd5f4051e8bc3a878932b052880a26021913c2609fe4fd5d84d2af1051e80a3d7feb21)
(br 167
(k 9 18 0x3ac56fe158a4fa150500fdbd4153aca893e9c53419758f41e429f1944ba74b27d650551a592991a7ce2020794c85543d108725dbe8ffe3f86cbd84be8d042eb1e88cfa0a2546ac8baeb0e9722f6384a65209c9f5244161895640f9d4425e198dd31648225028422482f5cb8023d8c83dd6035fc4f95a855010cbaa4b48a67d0721b61654d02deb198293d6a624b94c4681405061bb50bc7e558fd8d0601234ffa4a0a466b5237d02d8f497f3acf81872eb2c86e392fbadc52e5f91846018b473d6fa1582d23008e58427d32ab283f8f9c88ceb2107829079f48c42ea32bac053a8dadd14bc05109f46e6c885944a0dda633051959c32361fc3fa1fa7594657d230527d237504675610f0ffe0102f58986300a78745a9706c4a97050941f6a0371a4a894baa81c8d92bad2ee20cc7c6e596382fb1644b6a150f0020a7b428fce40555650b9251f0141a011f9cbe8cafe759f0708cfe3d04d0153599fc2a074b88c1403139a64d0a71f3efe3acd2020aca2241c9a029a6d49f34bf9d61915550a69a01405942981d150219550472e653feba91a0f5f002550507badf40113865d60f2187)
(br 177
(k 8 20 0xca472c7071b3f88ec301fe075b8dd3bd61b2240eae2ba76fc9d2080f8eb746854367f55230e44ee2cd1e88eeb01fd5ac6965d67f273881b1f389fe7ca35985a72eb2c875e09586c8ce20a2c857d528829fc470106db29f1548e0a4e064a08c1c011ebf8292779b1c2a471d6473f1b95c8c02519ac4657391e8288e591b8fec3269589d0466b1c6c7e475b9296a06ecc57be6902bd60107ec96a7f249548f3e06ca00a469f03c0c959a3d00c4acaea0f83c7a35912b727378f4157cbb699ac1a3f8eb253ab08985a1380caa651f3f84e652af0801a3fc8a5a4900c1a25c72a87e2520b2958281382819e8c765238f6251a7d60fb1c9c140c699c4141cea720f094bb1e828d3395a838e21a753fcfbe86e254348bd66f4384289fac350e260f21)
(br 192
(k 7 18 0x2f863b9c725217d8ac7e891b0f42b5f2fe8d2e060ada2b50193b9c9a3d10a4e294aafa981f1680e4e932b1eb8836bf01a5c8c142d4a4141483e5c8c029cb8ba80e5f0f40de28ac1fb0a9387ae21e94f9c2b38af82be4a47e0e1538d1852469705550e4022247e27010c97836d6652aa2d27118021c939c4ac1516a04e2751d41e1b03f48cbc1c941594d9d1e0f21)
(br 92
(k 7 17 0x59231e94ccc03860a944e27d2694c341d62fbc3144532e00945c21f89f25516f58f5f43646118f5c4a6060083623a4a083d89ca4a60b0f6a548d2a98f11ca6de2ccbc2602fe00666371b00636a6017509d9206cbb1ff48c4e3fd61989ccae207fac1e497d06501759186ceb864a1c9fcea22a98c7018ad941686c8e0a753906c3c0353c307)
(k 9 21 0x510fe95aa49e0aa0e56471e70e66922493c28c0c7c5a72149ec9e46023d204c64f0e4369a3104dc729298d6814918c3b790e62954422d2e93c4f07e87f4e26f194429bd6319ac56530d8390de38556e3d65188cafa155457e1d0e6dc8c3400e01c175959d62945d50aaf41b3547256815ec990263a9057aade4f07a0a6707908460a6029e4d02864d606077f08c01fec63f01028640c00819bc1c010c8a60e1b02c4ba82a319747a1194cfc0d0e43b793c0090e0acafe5c8147e4a00c15460f3d864840158d02021afa44ade1975c32f03c4f08a2bd51799afc0294cfe0f1f510117245a31f8bc19918a4636b579341427028bdfc010a83c5ecbd6190026b0cbabac010cbf8022f45802514529828f32b91d84f6050bfac4f23bac3580baa286755244914b643611d24320135bd6d42a91d2425197f1fc5219ebdf08c3627759e6a7d93ac92157d004e25308d4eca19405f4472e80efc9a5b9ac6b27a4aa8286a085301198844986c14017f3a9780a13e56b8e4706554c32083caa3299865d45d2047e19414f18818a60314c470289ca6fe32baa086b480dba89c1c1688c1c29ad40a0e250156e870d8fac8495b828490741866d4a26201ce2eb055181f2482b288534338a6b661490ca7e1826a4bf9d41ffdfc0a4d474113))))))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000040000100008004004000000000000000000000001, 0x111000104455d5548040000051000000000000000000) :=
(br 100
(k 8 16 0x970316814a4360f7ee052993058fa210020910c988c526a458446c00502b6491ec1317ada4c1c17f99fed54981a780e16512508436130844a178881b284a11288b60e0d590f2d4da5d0a82c5d4900e9e523e96a2a0503a0e050840a6b2e81ab85d289fc0c0aca2352078167f0a8b56c548d8fd6e1d250535293058382115039fc2782c3d524a0a8521b04929fd940c0f03c58c80e4701c129e8b0542c1844a9e520b4580843d1a5c14a9289280a4bbc8ba023ff3e8521b5905d0307ea4a20529650b36a6d174a293293d112a5160b1945)
(br 88
(k 8 16 0xc64195a9e8c200e4c14e7d501426ba28a4c93050173cbaf232926271fc8ca2c57c9267a42014c2d5030358b49819f86a052301485f7ac439247a4993f57ac01fbd60600a5ae8061963dd62a11108c978235894621128ffb46db4068547d260504c3e038f04fb651bd01405e700d7444510fb54065d4af5d481a0296dbe6b0fcb706c5a460e438fc6a06321a90412054786b281a4d0df656a8c8340c8efa0080cd7460140c13475d0140300815743dc9a546494cf5488c1a368dd72a90684433e207d909584995a0c4e1b0216d1a872360d4aa3cac1b83f16553)
(br 96
(k 8 16 0x3e8bbb25a00d6e314f3e9e4c22d0ccb815a79841e9c4e2c88ef2631589c512a4a206010f2e888c203faa2a91c86e7c04a4e5c3f930ea8bc544d0786526279784c112884fc484548840d0e089468c13008f49272650fc5191c48971f28a4e2c25c423e935112ec51f03f2ec531ea88527160600442938b54c38a87a150f42bb11c8d81503250f423806c577160380c7a4f2e0d887072b65007ce9347a5485e42cdba1f236795a2c335353e0e7e0f854f2458fc2b2880774253dc122c3e0091c98af8b358acc1b303ea819aaa91749fe1324d63e23d217d05)
(br 154
(k 8 17 0xaa07098510bda71a04bc403f57a160bfe4cc62b8d391f0a22f903ecd6b216ca25978bdbd51e6a0207f528b288f86e165486d165104a7eab45806256d01c0436adaa4d42ce40102ff54818020735f885ac888c507fdeaf10d85ad46e2b00565940d61fe58c94a20622015a9e807e500e2501158447c6433ed56c0882cc64c02c4ca296032a46e65da854446c1b5ed1f26499ec7cc53288959c21f36a3cca2b5305)
(br 160
(k 9 15 0x9e811f89e512dca20e28819883f936d48021cd0251df5481a284b3d329b6259eb74a4116e82e4c4b2e80c4e23844164579951b04e59328dc9a2f0121ccbe5d56063f014f18a122f6f804ca356a5be5251110b6063f54954a29315062da548fc6b512a41c44111b86293318fc24062a0f4442ab62a8c411848bcd60711012b7111b8abc85d0bfca26b030a8dc968e1600fb1125a88fc1541049463726898f41104d9526591e8823d4d09cfc06036a1e0067a0ffe5aa44b0ba15031680aa42636a34e47c95027ca018d1e87ed401238292d986d43e0628a597659bd4c21fb5070f01ffd508f945098f8cab505a8a9607b6c8ab537490cb1f028a76d6a51111b9f0dcca2784c045e08207aa2f1111c070ea58da47c8089e7c3eb17c4d59f37dec46eeb2d445fdb3c0e0fa4652c57b93052b)
(br 94
(k 8 18 0x9c5501c4c03094f8065526f3879f424c0fbc100622514993c038b25c691efa5200c46f60184f171e7a25cfa09dba4fe516dbe4f28b34fb77c21bef64f17ec680207139f63ca48b2780089d7a7d298b8f3d4500e3f90692ea41409e543e5481e3c271ea1f45549492e8e346c3f4188c03b980c46270f0a49508945e23d18a7d52272a4269300c7ad82b2807007c43c30cfbe91a6547b341383d499a65088dd14a62291caa7a25be8280ef51b59)
(k 9 21 0x1801b4c447ce44613022191f36855ebba13f88f4118092615030f6cdd92d839a8478180ac8111e8d8368f599f0223e3680fb593287e0304564ca3e2324cf411dd0f7d21c2e80802c66b168440c2d08a38f20e1ed2c2ac4c7ef20d0722ca20b02ca22206248f4161104e0e117906aa988110b06e271b0f82f900e2c9e00246069d278fde4370f8687906f0a35465ca4b206dcf1e39c2d960182baa6aefaf49e5129973d4512c59a48441104714a454bb5213e6d0d290f99223ef4f61f0d07c4d07499b59e306f436ba07d6cd61a63a3def37144fb2b1143623ae9e40da292c1a9055d92561a5485113c22f77b628bd5217aa64ca51e635b0581a034044e5d5104403268f5495ee80709d1eec0da469edf2894d882c0094962bb2b2882e4c2b59f112c62008167b2886a7d14f594454780e08804b20c10729b327451889e144938202df47959cd954c2d1f8622d258fc020e25b75525147aa81f291e94c5101030f42c0ffeae16c04342d4b006253a277041c373f1ec1780f7ac4f51a521aaec7e9f23cad9416460060725a2cc4a4291ee09624603435072b65937d05)))))))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000000000100008004004000004000000000000000001, 0x111400104455d5548040000051000000000000000000) :=
(br 88
(k 7 17 0x36ff4a14566125eb1840a07fd2a56756518484ce7587c161b4c21f03028343506817ac16ca15a14d64f0bc163e018ac3ec102c38c22b090691be81f02834ce57fbdc1ff4a91a3e4db17c843e017b1960a1ab2cc217b2c121912432daf7677d0190b6775a5c0aaff013de970043a33e61d942d217b3d5a8ce1f7481f6d1b4566fb009a803351080135658848209673d53)
(br 96
(k 7 14 0x43b6cdd18909c48b318ad2baa329160103835f6f47d06974de690a85bc645a4a88e9df6a8ac3df4431f4cb9f4d5ba5ea2dc4e9650501a39dd7b86c05719a9083c2d13437ed8ca98b2315095759e0f611f022460fbe8226931818e27d1822acf2303ee2c16807f22bc637e918fa3c14ca253505e2507e8c84088348cde0a0f6185)
(br 150
(k 7 14 0x38070ab6a3cd40198c0401afec9e11f29a86d943d50e39012a8540e6a20802304f6dabe6a1b0647949f5656706e49269c41e0e553d452be07f6f5078087e490365066ca071b751bcce1bcd2ce850243c6c8409b50e30b3a824821e351f)
(k 9 21 0xccbc3313c3301a2c1116835028b6d13c229a62f66f1a466024664d3100d4f5b697b653a8283dc180854350a92831bd9bc1629309abaad405849847c750060d0106a1f0375395a82f05ba9eb88c71b42f1f0307d842c5b7b87cc2ea0da6a160e002370b35155a8da750f89469859ee1f755a9a40c3512ad41c2ae6ca064f63e750163a8548d012539090123e419a495cc19378bc4f01b2824511a4ea458c806669e3101cdce47ff35210f02a1608a1d0a36ca44fd10f78285e19af4a2522100cdfea05750858239046ea3d0f1480d7526f0574b85d40e0329078ea150b65dd0421d5950475090f014e2c5079944a523e36054151ca6d389c88c52b5250f849045e90978796a5e9456aca213882ca813d02493106bd9bcea0a953880a21118f52a291bcb234420b43ade117d0c5ec03062b6de2fbd0be1418b7cd6221d69006212321d160bef3308c5265429c46c11ba40465309a6d43e3c1e8e42fd7b0f43d3db142a724a065189649e0f0a919aaf812352501f62c894f7142f3288c4925d508a0116d1e6172b29e83fd390bf421038b43a7d591a23fd257b6d01235251c8050ee11b635e78c8ca253db6d240fd41e91884251197d946c078482d8b4065ef60198a17f85b2c5b09e57a802c26a12984423c9742ac5388a7540a8598452f5651b75670c17b0bf66aa30d87fe12ac806351687ce41f18c5a0216866d7560fbc455638b43fc124a3e4c217cfcde5123f3c3ff7905a024737af4348c0fa3d7a51291b6518a3db29c88c8400b3ce4aae20a672b))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000400000100008004004000000000000000000000001, 0x111400104455d5548041000055000000000000000000) :=
(br 156
(k 9 19 0x10e1f83d7c0d4716bc41506b999a36049ccd603fb0d439ba7c92068445abd28948085e854a416468e0a2f8f63983fb678589f016f8f05b50d43db14a5ca85029b4040d8488c6a8eea0dcbe73ad48c02918d859ec843771a7c834f968fc6fb5016757b4ab38dec733846124b4719d3e091a882691523aa85e118490bf83f23885bc5e03f091780a1c431efe022128e211b03af710ad5bc150922a12d96707d5a90fcf82b1d10fe7d0a8492f54f61ed1f6a3f1ec357a5129050fa16f703f012385b381a526a0340d41178d433708847fe0abb1b0786a1b07ba9180525a0c520f3a8698a3c87f8f6f0507da8153f869f80a75338048419d863fb783c3404361190aa83666e6c20b50da4adc147517fd0ae53dad67d2a520f0b6610b5a8c2eace1c818ad8dbbe6f288290a2ffad67d2a52274322ab503216b37f3ab384928361ac0db19adb43d1e531106adae50e93ce535878c8873da5d9d3ee947bc4041146e7c022b69e5129309a839490d84635944a4c26aceea2102ed424c79ac9e830aa61010c85e1b4385ed616065ac0bd6cd602194f350ea029ace478233e0b19dd28f4f9a8221b4d697f03)
(br 186
(k 9 16 0xd96814ea0086447693e94d040a46c46332500a267521134465301c301e67331d45a8e0c80d58163f0ac2b05411c6ac6a19c36820d402566725d5a3856118281e2b3516e5756421a19c1e5b0b158bc0d29884b63fb0c1ec2269f18e0128959b4144a4f99a253e83d8467078ac4a6a0686a1b86a9cf2561505ab0704711292acfa378695804010026f5109959b54c157a874da010a45b1494c5602471f67014220119c522a6929cf8531b054f2192558ba848660088c36750c802a65ab7036666219814ea01210ac7523058161e2daf81b67004ac130f1d402de421a069e4569f028639b86866f219035f44c418642ac7088d93442b72dc6e7d0996d58b73ccf84cfc1c1b00a740b3f3a94c01039084b98672d9a9a43529bf8832e338ac12d61fd4c8e71d307e537f078824a9a1a4ac398d436510b0f148883c8f904d2533f8ac044151330161f17b38a45603e25670b3f9f8c82f0f0d66a674a8ac041b3f8c90812950592e33110c8351904b581ed90082d340f0a8826917998f60d948c982a611cd4e60979497503)
(br 100
(k 8 14 0x119ed3e820507c24052083c5e0a4ce3612098426a078d4348c1b9492ad82317494232392c04e488c946652361281bec94b296462c905b2a61248cd452ce19c0580acb048d9a250f6103c1f35099fc0a1a80b230d048156c4b6207cb2069a82fd054f8fe35078a40ac2250116a929f2a894542d5a83c4a663f87cce14c36cec242e63582c094a82d3c8a694f835ae45e1e82870d42aa67f490b2c23503dec350a41e364a513f8880f128580b34ad9a8c8548799c6422058bc236d0a20f2303c3f6c203ecda52452179ae7c2f533303)
(br 154
(k 8 16 0xfa3c14be59016618f17cc20b7f0d45e39d5e950b3d8bc646100ae8438dcd436162a0d9fed40116cf632008a84b386e89637f9955851fc204815fd2a1a384141980eecd5e4e15d2b233c426188095e8045f1e04a7ad80f80b1c254406e1869a69fcbe4651096f050233f97c3a01090b15b380cd3619fc0103e54f7623c9fb0f82a15643fb3d8b9a983617c7cbc00e031f235c9784d4c16cbc26b2f60550e07044026b030b350f)
(br 88
(k 8 16 0x2f06b030bfc5e3e6a4386a2f191a66a41331b8a819048942c26cf1e6b32381847b31fbe9abc8009781ae8820957da8090bfd0e37d97b0031f35728019691dda6a6751f889c0a0cbd86a6115f0a2609029ec34ac6f3080c4e6907cbe416715e5f16ce62337d89e3c142c59eccbe36a3c7947808822206006af8737b39182b01c7f89a846699f5308235330d4dc251b8cc2752099782a050d57da40d6d94c02af8e9a4d65633a585625c901a79072d4aa3f208346a8e11b1d3e27048bd4c33ad5545a0b2e8bea666de0196c185450acfaf0be4acda6723c25e72980f6ef46f2e827536d158dad2511115fb6131b8465f05e0b03158f9a8c8d80a20b044a561046627d3b30931ebe5189c1fb67058560a80cc366a335c5)
(br 150
(k 8 18 0x74386c379b937040f92082f010900e438246ca40b3480e52bb7d2702c438742d2ade2a8a2de2f290240d41bb231eab321c5ba6378bca4950586f0d2f4b4a6ec0466e601de3a295034d36a30c1ca56420cdf86029649c1c27339f0048fb342c6c82ce5a86c290c8040b0920b3818117b6aaf5a216846eca22f4d555c304838cc0d2e81caa33182021b19905447c118df2734380ac9596a0962d8c4ce06071f1cc6c2d643c3f0b4145c8184c4d1f80137aa8383431249353fa0b8667036150b038020b05095f0040e1687cac870683c02be8ffa07ad838670d0ab987b232892479439ac188f8cb38186e6f9f0b35)
(k 9 19 0xb4a21d1ac22252a93e25369686a25609f9be3f478a36e6f0d73de4071f92c4f6f91c7e024e92d443700ab86828033102fed1f03bd4640091d05560056a4741030389f058c4d76a0300c02321d0a8492816fb6d45e3e07c4e02150982a1216be238b4ba29074620716a8eec2fb07cba01e1c6407fb4d62fa0ddea2af607ec5b17d801e5af0b60137c3be9ed7c2cd59c0ab44798bcd24f1a5b4a57c5701caa575f23053380767b3ad52a9f0b01a462b99c5f79014341c5f09e510581222aa0a2ab6114642fd4f8469fb5030f12927ecc22aa8cc9c4701ccc6d479a9183713d9b98296ace028b523672d46a5959ba6f4223ec203e8a3f9f37cde512585a0e089a423a79a422b62d6d01c2a0f89c4db603ad4467f3e5200c4e3ee536b44de169676a27616717c9a376e95e5fb527c0a3f6d7485928e64104864075d8525d2501cd25d06af81ff0f9459e23954348c14ac0fda9b4b5378b42a522b851b0bc0836a3e5f2315acd644f96c8c941f2f812bdda836160947e3700a1c676ac22bab16e1b23129783819aba0cd2021b16a630b27d444460853aad60d490a222293f186461b128c89e07eb225230b0d978181a05ac8940362f2359748597c4a089f43f07ecfa6113da82e7c1c0cd821b59128582306ed564011f82c364b3e00133230b0d9784a2b69037308cbe3c90446160382c5e4a2a2c83fd7a81fb821840406bd8557a515481a92008c81822009ad061907f84e1c4a16de2f6250723350f)))))))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000000400100008004004000000000000000000000001, 0x115400104455d5548040010055000000000000000000) :=
(br 96
(k 7 11 0x663053484c8547b5406828ae55bc04ce4fa23050ba0a07348180a5a0f8e431a1c7c24d22b520fcc63e950c426c286a1eac12c347d2a25091e806828244a031f079aa886a38584e436f167)
(br 156
(k 7 15 0x7b2f80c5a0bce6964a00ce419ed5a8d96a01091a54c2c19a2d8a7b8f0d569189c88c1985584068b21f3c150c70ce6b637ed84d1988af4d28b0636ebd5b36c315b39b7a9c785944140de1539768580b963604a02b64b0c944d502c94a21b6165b3ba80640cbd56131b46e19119bc391191c0619378d84956021606d64088041a1606824ed6775398d0f)
(k 9 19 0x2f4062f064042d9ec657c0321fd2fdd8f866da05864bd640184cc22f2c918b26fcb1b0261b5905e1acbc717b1f8d01946a053ca2b5070063f0735b1f2f808949e165eb2461e02c1f7a46b7864458c804df560784b2365864dece952f05b37898f7e246cb737505903878fb2c01089bc674b0642206ea5c9f82d230cc1c2d2f4de1912ba8770c0cc043c328b4092a510dab1305d131f7a81f131b05b1f01c4a26d5348085e1f038883e11150f19c0b9d0663607ea7a5416c057a19671f757318af6a9378bedb098042c070a864020161e027d0692c7b191f671da676587c6d2aea12720bc641a69289bc1e21c03b6aa4a222750d9bc3c1b3387c642c18a27c94795ed52079398aa0c057a133781d6db42fd0f0ea5c9e48c0401858b43a321781d1f2782c641f521e48d442fad984eadece726a228c55b0d0130b39139452c27944541662a34636a5a93ca20b69111851eed0c5bd0d035a51e1c8bfa3312e5caad5bc142be402114f0d54400c9f165e95099447c591880d1f4f139a41f434dc3fd0887ea427aeaa4d3aa1aae44e0889c7c3c6f4348c36a2578c63cc53ca14cf0dc7b7828a207848bd9cac0b10e33230f1582b5ba5635863700406160628a61869e63ceade0a15d6f864a979861e260f8c49e3302dd41b0c87d9c670280d8f3a86c6667236f07b986f0b04fcb0046e6337a74ac1675e103f414130ea163612c02c20b03f4323ece00c01090981b03730b0f3953)))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000000000100008004004000000000000000000000001, 0x115404104455d5548040010055000000000000000000) :=
(br 160
(br 94
(k 7 14 0x3fb0c48a0a361f0b67b0044e3406410f0246e3d5186d84851e90a3619be87e7ca45b00d044d4e86d461f07d9c245b019867c42ca985d2f7050060704f29d49f0481411cea0a094fd93fbfde363ff1e8e5a36180233018c21e823d02ac9181b04ece3ff2971)
(br 158
(k 7 14 0x1824261f14c6839138a92c020489c8203f2a291a9cba9540c3c06c4c2c1e7565801bd84c3f1403854ea0f1f0d948364ece1c87c8f930472130f338065185f6429c8d82c9e7c3923e5960a0d80c5a1d03c9c2262829582a0fe4560707cf88a39169a804452e83c3f915889ee7d05eb)
(k 9 21 0x9e6bdd0aa7c3c0f338bfe04c3f75d35e0caf46df12f824132587811008a8360f4b9f658f200c6402be6ae91f0289f078f958720111a973900b3b6425d7ce4d436e900c567d024e4151b9f07f2cb3685fa610d82a6146f4803973e84c1e6a01cfba8a922a7cf30a1b45f551471c46a581cb5f4ad2e0a520bc2cf2518d407cc6825b0b30a5452750d4bc441fe4ea6a2f07258067b309d4043c3ccfba4c2352b02ac85d031440a9441e24c29f404a892422df16e8dd89fa064b9f02a122d17804265d964630f9f6fb65843f288043f025be8a011f54416a294402639f03032153087f49a0e6a1784d3e07ba404ac3f168a263018a8aa0a65cc58663678d5e417ac06c1e45754705a792bf436b729050e9564533808ea331d43cfa078c80501224670db20542c3105ab758181b022d50def9bcc47b51290d61fd2486c13d9cdc061915032ce3a050b093d0c4a727c0cf451549bc07ba01af85b950c4f67a9f7580cc602554eb11511508a77a7d5422391b0e6dc1b13f4a206f21ac5e360f69f2f94e5b752a1b036901d16b38098fc1c7a030f27d9c1304bc8d85abe05390b06d84c6ca2631f8382f39748540c17f8087b2c1b054188fc1c5b3e73d606d1a1e0893c8f9004e67cb30fe7c9fc17b2906cc20b1683f1ba7808759c030d8031a0045b3e524f8745b9e192b1f27)))
(br 100
(k 8 17 0x1c06390b6111980d460abe198e45200ce4162a4d3ddea85788a43c397d4f81414ab8d8b6a9378020f1302af9a8060d19c2c339f2f80309944a401b3ba50a7d65f2a7cd4238cdbc6f510512a050b1a8d9e8b2290f4246a4a82d165b0d014122f0788d1a91adb34c206e9f0592624468bce4594fa743f8eb6ae0cf12b20494a680b72fa8b0707a01592543e1113c3652be060d4f42fb5516586410b40f920be8fae666a616ad4360507c162d3799db455072bd005cd356e120d8a61b06c44de0139075b27c1e3d8b0be9f3d028095f1e5160b350d87a0b338a5340455f28b49278cc6d973ca8f4c5f0d8d416056b390371)
(br 94
(k 8 17 0x388548e336708e335700c971ad908e5554949ac92be17d8f611606fa5f05c786c8b1ff4df454f8dfe1bf241a1502ef4f6558064521caadf8237fbe8976f3042cb2495f8f0d919e8fa3d01c063301c736a9062ca200c9f3be8a6917cf4a449008442d9544402162d89c030b45b489222ca416810719b7c783f28989a4660cdbc16e5559f53044cfb2494c57044971a5fa300cbe11594bca83634576fa5f4b80145b4849856f22c5d1197c01857a65d6c2cf63dc4140f748fa3b596e17b059844cb701a088d0701804247d01a7c9f1550e0709be9180123c1c8d643c9c3600655e7258cdb25f0620e9d3890e27838cd549c8c140701846479c4164e5908ccb23dba524e594505078cb07bea087e599f531f)
(br 112
(br 158
(k 7 13 0x1545f85006a361724364b859ebae3c032aa7d8a2a5be3f9036060d8388a4709804362fac7c4500646397d3ac0313a024b8b1f27a3c3446de8ccf6d200c5f853e8cce574ac08e34be009cbeb44018c401e10257c46118023e4f1e390b32c238d1aaec733ea608c133947c68365ea3d7d4c23eb95)
(br 150
(k 8 17 0x15868731e9a6140c0ed105aca3407a1a525a3f026c79e9443e2b448889c093c8227a1180dc8181f8d5bcb2376685a0dc75715c6ec7790b6e4020e6cb44b211462bd2e9a4440c0a9e57246590f8385be8c3011a89c0e03c280e270188b269a4a20622288ae0f0a52164344c4440c371e160095c0e046dcae4e13a31570193804a47c138ae0e4601955f08ab226add723d5f15c11b7c3398d6821b3306f9470406a7b6948533e0b066623f018740a5a207be6f110d60d291a8f8dd0c47f040d019e85c7be8df37b447a0b02c563eaf8f04e3e362147a526a34df47a07f47af323c35f55)
(k 9 17 0x60befac0e0cc02410300cbe5a09a7512690a85f7d6fa720a9542d81adc5af6eb1f4062aa8ee8031fe444de4f154b4a2be1c83def9440df67c167a3595562514f82c6c470a222eefac72ae9d2a8d89a2691facae2fc9aae9d1b2a8682c390da06222d00c556081cae16b7c9e5119a7cc435abae53e5560818060737cde818d199f9493813289bc1c22178180e7e1bf51e9f2d0340628804b4226bd6fa0ab0e4e01851293d91a734e8e79efa4ef20d022291caba743373016451f8a49c66aa12a8f0b15938d6cf28948490b1589d26a0514a47de41a36be5b88b188fa691c5724aa46e11238a80d01b9a741f58abbe807448aa759e471056e8903dd807575bd882a0ad880d54472aac93cb8bd4f00544470c5349e6095f2aa2a145d63103124de5101a2d3403e6c4b2aaf218cf6311508a279146252f6f2519f058ab2d1f815df379455466358bc07f988184901945344f28aa85a3f1980cd527945540a84bceccf80d0a808cc0616fa01ade11037746f15467defb1e11c9e2a6f0c41a794d09d4408ad8b4de0d28c28037b0c63c26819c8abef337d295f3d23)))
(k 7 11 0x6392f80603b3a982d2d8980e8397c64550384c3f019c806b21e4e0fd820ac878933e072a8be66a63e006be0c94c7c07db64511f8f94ce3c2c56717d3e1bebc58919c4532d7b67046df2880628c4afb3f29e84d0387c0339f089a7ace9f5935)))))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000000100100008004001000000000000000000000001, 0x110000104455d5548044000000000000000000000000) :=
(br 88
(k 9 19 0x1ca1ced079289307049190a8f024d20517fa9f426701c0a76933b909a60db943e7765028f2a93285ea928ddd3c0512a6d9e76422099e41670346b2f03c0b0a464d894d642fa109f412994fa3fd4993005234d955f5340c930d669dd81be9d447a4c150a4f39c1d0e03218b00661250281e7502c988e4d0285402a695c4a06fb1201fe7907a9c94251242fe85f2ee0915072042d1508d74f213482e349b28ca4a3d30ec8168a87c770f65108943979a7030043717ca9cae3d89014421929cead90307c582303f20f2e9dd944206d6108021b2897ec8928a4d162a4483fc03cbdbe06217902974445d0c9541e968169cd651b7c9a052e9041e2203eaf769b1790be8aa07448f4027985a77cf0ae210558515523d7d032a5723d8b879104d6c81be82f099f45a3e0507928f233168110f2b9e40305390f20a2f00fae1f13024fc8c39018141e4a00d0e0f57ea3df484248cc42af8f49803398d834465a4288cfaed11078db0fca4c1a068c83b2806b954a4c0e41126a9a120974442e8640d6e072d912b)
(br 154
(k 8 16 0xf7710355a2f2c81ab72299c4c93698b3085c2c7ddc4ac47f9bb161705e4c458947c560f9425e1316817dceae23a8142b17e3fee173ab8d89183207c14342e21b5c797724c03d59ac2656750042a0182b4ceb1617f771390112bc10a80ff41a72235945ba8790e1724d161f2208ab7050481c34110721a5b9542414ac0736c8a135b81cee1a0f8b214f25d078b807278c834c239c7c1e679c466d130ba81c225e2dde61a5d388c32e0a22835dc0cec358067315868cc6e0a014021a1730d88060d1584c9407cb4c2e67005765923f62600b4869c85e110fc1fd2b8d60feac82b140fa6894560307911e4ae0dc14ea6109d4916130280a061745877d)
(k 9 22 0x753285dc4b26f88a4347ca2c2e02a2c2e61015a63af791fe17c585cc3ef0a461348d161e2388e07f9d83fc8bf613335fba8112f0280993d44c63e05498fe4751d40ac217905be051d40ac206760f250968c7ba6c147503f2311fc928aea33dc023d930a4e68951ba8965dc4851d9c482012f2152f0854f1894b48fceeea018340e2d214520680cec692099ba8158594088080711650770aaf49918b45ce4150bc8a5d3c83e3d3c97536e2062cd6247571b838ecca029dc4622caff9311b897a07f9d812776508d26294bb0ba81d8181ced151f00d2e0501cec8cea0043ab28181ced8a059304403169c8b92811ac404ae3d12cb8eeca1f225ca4c2e2d01c26e218444e29f098b48c079108d9661046ca9b8f128d14791b16cc0181f9071b1288dc4a12e892090d3b01fd1984c0368423dee11da7c948d370a0a56038b42fb3885a93df0981a2f00cc2932d0550a93071584eec5f8ccca5a388a81b6259390b4b207158ee44df2ca84ba48838880739598f4bd37684391dacc7c5f26f8b4e22212c28371fa2684a1169440ca117ec031489524a26b0d0ac3e4d01a2d699b8e402331fa2d120e30a2c5607b20c4392d17ec1c67621b80c014d1289e1f01c6f0a1422f90ffa145b277603d8cb849931d8aca3bb15c2fdd1aaca4448cb10b49f030ef646e87c4b422d08c9919945f60a3084d161199cc25a489f8e625098d2ca1aea03f62b85fa07bb1eac64407168fc8fb75877d)))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000040000100008004001000000000000000000000001, 0x110001104455d5548054000000000000000000000000) :=
(br 88
(br 135
(k 7 14 0x9b6acf1ad7414262d0084e2a1680a0655099240e010bc325d1f8b402cffb9174431bab92450a683fa87c9784cf4015289d721208ff05033252e652d44c9c128a284222d1d84c125608415be0fcc580e1500826940103a9)
(br 160
(k 8 18 0xa1633ba4dbf22f93592ccb5f8a89217f83f209a7649633b83f29317cad41cb525b7c826b2d1356a6b2d4556e21004b710b5a581e940712c830f58d8431a4c5bc74a0047f3522f912c02d600a0c4802a16c924016b1ac240e562e8f25d084f45d2b5a82825a6816d44d79070f29a120f552124515a701c5a6303c1f81fa4d61010f5522a1258a9c96820501574445a86c0e0a192082471aa424d62a472729c8abf29ca20129c542749cf3cd4e7907e8ee3d304f20122ae862d2e7a4d8c7d4d9d8d60723a4828112483f2511687a0107e87f4bc6ce4a6c3d3b8043c2a53be865042ad3844f25d4d03)
(k 9 19 0x231392c5a518380e0107e2716a539a25340101d4e2641552d42d2686c220fca383f4d3c8ac8e09e8c8a4714f2e9b6a6391c4ed309ea48a2a0e1accf492ba9ed4ba47268a36b53d08440ff5b65abbb58454f8a0611c4d79806d49d138a88af20e1c854572eb3537c63b03bf25cadcd4d96a5a89bc8020ff0aaa828f2b535844b5398a8b74d071e40e1501f2611fec974c1178124d3d6f81e834e1f8aa822f6b05e1eaf49974440c1aed4f2490cadcae5d03038928e03a84ba225608c2a110309ac45a28eed621911839387e470fd3a270c838b5bb12ae75a91954f4ee074a529341594078245e0e5d0a914453d2a426452d0240a6e027160ea50280e090780f1665528f20a2f9971722d0280cba268f5e4070984dd89b620f0b13d5484814542e52c8a262f1e80e669c15c0c145e2d1428152828bc4f9229eb582a053c87e455d112105a57e9ac8a42470b4441f169248951934923d1250764490ab6a814117b585a892b90582991ed3800c59acbc82df11037d)))
(br 76
(k 9 20 0x1924711806070040eb11e91815110393eaf45b2d42939917ebe8fabb01c475087c0e65927600a053e4b1680c7d391f45fa1b241037d11014010380cf2fa461e496188bf40a779253ac41207668e68c515c8f4ba05ffbad1297be2806070b80a80724245a1701456b10bbe87fe4c944f31954472a9d8b1519353e1ff1353e7619071260f0e2e924d12385ff3e413585fa070baa14d95774414f9648c3e173b036505c47e84c8327fc27164f03801cf269724f055484c5fafa0180a110981f8d527603fe3b2f2781c64cf09210a24a871450e5a1ac457a4f678842d99125740c17e4a225292e824043289535329f518385a028b5262b19fa2fee5b149499438bc2627ca7c1c2bbda10842b014581c6654a7138c62326cf4aa064b7114259128b4e34e971387d4a83c382b0994534115bb88485124818062d4709a250137d7a06fa4598c12e215412248e014a83fa71b3b5)
(br 154
(k 8 14 0xa92b4b9444c450482b1371986d49e111f067abf49a3ffdd21851af21935141404f9ed4791784e2c5a8281f780e0a89f27e38e841fca4c4dd5a93b848a2260444a49e793456130384da879424f289122a95039840f0c92cba5cc3914bc19289744c2b4aa2c9554c3914224062c5416c468bdc042a991154e4fdd4381925268ee431503914e351090244c0949889162b5d962ba22cc85422abe2c6fd448ad72ee0a7633cbf4d19e8a764f150883c2607fc764b118ae5d0a9cf931882aa118a3f61c27161fe407f5740feaba3f40c1daa68426cf2b05164462b0aebd9617e82b1f3b85fa260fb57d)
(br 178
(k 9 19 0x448fca7398c41596ce8544511932232b449f838869b1e9823d4521ca2810ad487ae223f504a1358bf60f47382222196ae841449066b6ee89742aa12fd8ae8938838412bac974ec7120d4d38ba2e969ac0e92082814fc883e6ae4919eef4da64a48693389e91818234e83b28c1188fcac1e8fe9c0c6088c7e71071e80684037921c5554a71f9253a00512490af164987e87f4a7248073c07f4baaf46003177a2b03b886b009149f271f3031e67e5397407123d4d00256035501d9445a689b12712267402264704dc7359142e02078bd5717f8142ab5854322388a2524a231cf53217ec141f5930d381a0da87e1c9941fac9681c0c1f9540c974e1508e92621e40c5c3c8181c8c23f40e4c038ec7e5624974dd4f8ed27a22b03053b424b4d7e510c9cc0d042607b525)
(br 160
(k 8 15 0x3f224a239cb8784517cae812c5f2023732a9d74b4652fd3f217994b34e5d22962032e98c045a221f84c5100cf89f20e2a81732d8c8d720226ae44e59a567c5e2225d7e65010bc4515e462a5c040e321da7c1e51dda4c011393e0fa631afcbf2303e7ea4074fa2962735f8023f0341105522a587b71454890d8ec3bacc7656ba270ba762b4a81827b11d8392e27328062b1e8ec6c0303ae47b261da548de41422655269731d982a030eed79e009dc3d464d12e9ca75f8053f263090a263971869c4e2616524125d09bbc0a3542512972392c1f90f41b5)
(k 9 17 0x21c8738cc9548e650ec3d3898e8452124af4263c3076cf1f2fd9a3f158ee854400b88ed345c914d6ae629eae8192a4f9d89a449c40c4a94a4e2c563ba10700c0eb1438779a5085227142c6a71c87316078e0a62d7acf4713a4713a28f4572881c8efcc901aa8721fadce2239e8023d238b4d97023d8b1ca41c071c734ace622cc792c75b81e284fa6c9a520ecaf2218fcaa470ab1b23aba74abb71fc58b33891b362427eccef2e7608aee491f0531647cb16845790c2393478f62dc42bd8c622495c03172e76060f4011ea6c58446b03804b14d451143b5703e4bb7e35aac3803a8949dd94546113cee2a51054920fc945124d9454e71552dd137e067398ce28e1149d52890708ae22ba38046e3f00471cb0a92cf5347327fd829b2249d2ba25c6fc22c5a24468e08e3f078b168460fec4a680e0130aa8983eaf6880e2bc482fdabde627071347e47018b1242893e49aa7249762c0c4481944cd0793952ec0ff49c028b2b83e27459711a9c1e91542c65e8b40e92a7174860d975ca23cca28f62c0c96e20453226acd5b9a9b7114958297e13158145115934020710e5626059507f9271f9343d9431804d54f0318cd677651321904a25160caba9c0c5ef887d849b2c95ca849028ae4300b7e2c5606e232844e2051541b5))))))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000000004100008004001000000000000000000000001, 0x110401104455d5548044000000000000000000000000) :=
(br 62
(k 9 18 0x9e09251f13221973289f6007673221678347e540f8a8059732844d24a21254ae141127a044276038bc2605b12c84fe882a3148ff350a5995b50545a0b65c6f322100e1512a1fa4155a82801496aecc820fdec8ac76ca016ac1502d9d8bf88f291259e651f022921f7ada8110457bda65f174962211f951d82a071086e9fb2c155eb510ca84e9400c557a15456ccbb6080e03dd00e7df414055e93cf21506d28ec6f2edf54a430a5a80d62cf04f9976b884d90d37b3c4c4c85fe47d86c0d04b51ffc25fc8c2a8fc442522cd2060709da81f92849a469048184a0e1944bbe77137f0f0422205042854a82bb8427e1310a1f768980e7e5a52812422a0140c5a0700f3ad302898fa971084c0e7efe721a42a22471546223ca7b41499019f404a3954547d0288bf89f3f81894cf15088a54fa384427c80c8e4ac70a04c823350a0f030292cb81e055936426052300687050991df6d4b513c7779128ff6a0a27b0cd22f458a90a7d5a887096196ad22f156f213d)
(br 156
(k 8 14 0xaa96d42090c0c7111d0ef210c0df6f4b527924096f458a833e2cd206fa4711cc687018ad28410325e18cf5aa148404a14fa920625c2431216f51050719713e422553e8a806a33e2096aa5150ae063f05f6f22134842ed019f45401b493aa26f0734ac70a1563f997688d82fd42da8280fec4f93be5abc47029de14591c9ce2fb95a59f252d56252a1c543911818056c72c434a4a28a1d6a036925c8e1cb488e2b32128d24731d888f32048a8fa2103777f)
(k 9 18 0x4a131f0941506a650e59c2b29a362fe361287122a3d0a7fbf398a99ebf5582ae1d983f612e5cbcc92e2b688258530c832f32522541cb70a744c62a55b4b285503cb869e6cbcc8cc0df32e9961aab4c224a211c645c914b2bc857caa3c1ff291ffc42cb32da8a207f99473946540ff85112b93297edfce239945867f208feca71991125709398840483b28c95958e1bc96e570fc84ca11c1ec4735b803852100e52cb822fc7c8e65992c43627a048a0eaa2a0829213699997eb91bd73820bf69f76154876ae20543fa6f38d883815505ac0e3c98a4a9c0df48c1406968445517904e62a4a8555116c281c520668a8f8b70c1541990529995259723c3e2965052c85a59063030d8a8262487c2a995381be994e20a46089449e2925815973295e2fbcd2c8ac3e7c0247f21c4a47c3ff824d24b6a3b07c09da948ee1417d854e27fb377032ee11e7c42a3179288e238192ac7291089e512ac0da44aacce225970bec42ab790512a51336967c7e17d895293482884b40b878b4ab2ada41444a30842143050837e3f3c9284125118fce34a2a0a87e075584d4b3e210d65279449a44202ff55dc88cb41c2a16a9cae83358182be83b4e8b44c154c82b6e891cde5720a128641a82230060a0d7d7f39)))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000000400000000100008004001000000000000000000000001, 0x110401144455d5548044000000000000000000000000) :=
(br 92
(k 7 13 0x2ac76ae06558046615550510319954a5cb853d0140d1f8854b13bb052a52e9683e55238687ac109f95753dd81a087f864a07fb2b80a685a961055d32a71e8181a0e4c84c99a50281a06a080c1f0680245098dd045f76018dc664bc12300c3c95c4559e47c7e674c83c6e2ac8ce21fae4ab2a8fd04e6394bcee713da50365)
(br 186
(k 8 18 0xb23d4d90b64c30baece62cb0ce63f1e90b0978231c40c5b8e150421a89057799fe41fd212e9340eac63854fe1ad35c8420300c5466e2004e207f8192c8dcc4e9e5721a8903fa065ca74f2e64a0ce64ab63a7466e20e4b8892fec867a733c8cce2094f5121fd559080fec48cc427123c3051dc421e894850500d12c28c55e0ae26381c86ac490b40e596100912c7248cc170c01c920a44884b47f0ae6263a8f44abb05a061693cf424afc349414068ccd31d8d602060ae28201dd54a172080c0fd580e332083407320a19aec60a6504072bf44c944cbde144c998f87f99c10523a30ac2096d281cea0d30a3b030384c17998f49d1e9a435fceac20981c5e06809d4412e81dde8c150ae5d6b1ce74940d070565)
(k 9 20 0x2d4013a94abcbbad159166904d635a03213082f95ab84332768e15be3f8fcbc27f6d4fe26518cd6b76170966ff0b4496fa0434570cf0457976981a089d010052c15da8b41c4c94c3558942e732115c5383fa13891995d561995cfc1c0267ee6c32b869569d39c498666413faa841b5188b10be5031233071cc821ae22246b1b93d058629b5224c40ad446ebf41618682637ca5dce3f07250cc3b268663123ed2f567357032c44a0ae2f9735f85fd559aec43fbb0d0190829180890c0c890b40d6266258a72e87ed960621dad792607d89281cb85055685c4f05cb48b35c380c44868fe42ad4867f1fd85a31233eb58643b1d1e3086b7d2aaf2cc35588728c9a071c3f627ed5a438b2ad864303052104b6f4483c94ea3f9d4bc25389342519da8b4aa211ad1228e18a3561a20556336b03fa6230845ce552ba68840c148c108a4860a2d1c6954e470c44d1bcb97f4a50b45f296109361c4cf4bb1297601c3fa7f379293346263d0f40e2a90219a5da637572484c96ac1eb78cc0719e0e184f01258cdcc16cc0309803414eb98c2365855b76fe04e8c94ea2c8e63f4e85f64851780c2e6977b311c2a0f03fd52b07818733f1981cea5e249cc39da8941cea2600f953b5bcc5d6f869d5040e529d4fe27460ad047e15b9816b9ce95d4e2514ee651199f838291869429fcea2301411a7ed05874a1253f60f170d1055614ad4feab77033d65)))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000000400100008004001000000000000000000000001, 0x4110401144455d5548044000000000000000000000000) :=
(br 107
(k 9 18 0x500944ce2d0b4ad02ac83e3b286b41a0fa8c5de3a68dd5fe46b985014a16d8695a3ba933cb872ee870af850d0244ff1fcaf855391827caf4147c85028dc3e04dfced480d6781cfe3e3107a887f511741a47fadc6fc84a6414ec0523ae4fe2d03bb958b9095b819795c825dc0a274625a5113e57a795c8692aaf42a9d6a0ac2b895661437970d052343d283fd1e65c02268c6845ba6a8a1ca1068e29906d585fb008e4764ba746e59c722d6838b939778b15e0aa53a86e1f7f06ff95668120d5a88cea7f038f8fecd3b9b8fe770e4e97f1980d03ca9de778c25118eaa57f669b99a7f038fabfe1422c6d6e5fb00b341f0dad4375a8eeaf97f0d114b50091bc86e2d1991da444bfa7463332e2688ca53a868d32f620dc8a2ef38280409bd0385fd5e89fa1b024047f073ad088ff993b1fc8e055080ef26916a669c075a9fe1d8404cba1c7f02b092e3143c581fdd7868cbf1ad5fc6195a53d)
(br 87
(k 8 18 0xd26ad028bfa59661aacb31638a1c12652c958e28f45a26c42f0ac8a8701a2c15fc030ace21581fd009d527163a804e34a1a030500c2e2b054035a1224d2a1fd52aac5e093a4868b75b10b4d62f3abf9c812890ac5e3616a561709ad0f12c1707f4241ffe4d96434286342e599685f11c8c67f6fa509fb07e5ac631603053d06fd4585c52a2dfc1e85af3d00609b91ead4750f31172733a294bfa852ea9c1e0315a7bb82d951dc7b7a27ec541e2e9fd4e3316854069e0d9162d02b183e74539d4544a7f19a945bc6e60185436b51e95e3d00c5a15012723dcd8507b62ea5696b5f4b2a398bc0922a1c6c722d025323939943c6ea037f61)
(br 72
(k 7 16 0x9a9db944a5c4f37c8099e7eb739438f2194c9fc060f0fff0e7a450635d0a9b8c4974f186d5321e84db763ae9e47ba674d72a91e819c828060107ec0f0c834065391c02190780d3cf4035685c071120f5a3205390db318c5842e7a029c87a39398875a9e83dbe24542401218fc3c857ddceab54a25720a4b85425323ff)
(br 156
(k 7 16 0x3f802870a9feb40d2d5ac6e7309e5d8b0198406d299734cd32ebe65fc14953f81870415ff9c3f80c620a1a1b687617f21a2431bfa541ade113775acd672885c5432124dbdcb224dad5e370a974fe0a95ef1fc379d45402a5092bc461adbe4c86cb479260fd90d968f5d0a8ca372794a07e624361a151bf473528bf62340c7bf82d8801090f)
(br 62
(k 8 15 0x141fb17815051682a2f04808fce45df380d034579d6b0a5ad78073201ade67155a848023f2b54bee33cc94aea872f33c12b52b2b44a2e9781f54f38ce5e3f049ce6ca8ca07e5c6031b91abc7299278a1231fa1d325e0ca2bb6455aa1c37916d4f1429bc548c242e8252a8be74cbabf80a0fd8ce0d3911819af414123ec5e91584a0a8176de2182f10d052e8bc8d0e3908dd5fec44f52974fe3f4383a8a839750fce1d73c22070d9fc75018fd0e2a0bfd0e5da13ff846591752d0e0541f9195779dd44521c54c15daec2817f9740d0f420a44afc2ff01f67556c082f0e125283f235785bf603f259129742bceea73bdc1f966a94b30a2aaf42a0300e044f5e87e42434593a93d062f993b)
(k 9 18 0xd6a010b82ea14a9fc1a032300c2e05ed4171523d509de72e83c0572454383f6992f16457c914fe751b0ea0e01f26f93aa943fd9625d6fca5808fc8c150b96a56006953625356d4fe2145cfe2a460d05c560d00e56b1c10042a00da9fc8c3c26b4169acc61a74d481a18849d80fef85ea0ff8894d5bc2a54ed6a2ad7496e3165b8e27f1da68d6a740f999af2129c44d7983f2555f94436c4ac25458187647aed823bad6515cdd2b8697e0d008a98c12c7fb56806c556570d8b00113fc5f2278b6dcfe6b07e434ac2b8487665d8897ddce0fcd294e571892a6b3886854fe2bb046b00bcc34e2a73b0330c4a032b69caef24699051822fd834361518b185fb0a8078c590d852809d46f9632ea9c7e465e01a9a76314e81a5d22a1ec40658954fe31e190a7fb5198c626ab994662a07f4b2f2469905731725901285c60d224541517093f807c9749e7552808fc07e53c2e512245407cba8034a0d09ad002c326b98c77e17f6dcfe18ced2a7f2dec54409144e35626a5d066b1687f56eae034afd32d69cc56db87f4c7359e60756ba073578b049163103f709401e38bd5f9c5412def5a57095cc04a72bbcc3fa0a93d8e25ab006e5e4141be4975a3f2b4e66f2edc457eae4f2150fe98e5917e42a3cae5123103ab059939))))))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000000000100008004001000000000000000000000001, 0x4110405144455d5548044000000000000000000000000) :=
(br 166
(br 186
(k 9 19 0x208142602b7c7369098090a0514852a323470263b4984f111da8cce9342ab5d43e5f9a404943a9dd3a3d050fa1402e6123f824050bd341f264f94838020909e2f0483cf8441691c0e3e20bb9844715e7623d084fd61358696225793488ebbee549c41f1444a76b33586cc846b720948280995d353a0201585428e6b08ea3398bc94ad17816756e3f077f07c2205332b0ea9d4cacd563d11828d22b20a39427924c463f1519c7e1f895e4d2095e4822a8e121e44c2a08ef2b9048985674251184c1a7e0e125e5721933a50794c838b67c770687e0e33a5171050a2b07ac66905ee641490480e574a13f6099352ba8732e81f25e52b48208bdfc2f76ee679cc1d8a83504d3263495b08027f34824ea104048607049581207fa645e5d2b9a65d04db8d666c20f3997f3885cf31f4177a303)
(k 9 17 0x2d0067cee06070c2df1184c3d5b6a0255ac2ea4f80fc8760e7e9d20ac48c14054f9d4052ea74832ab14280e9407d1edd3a82809038d83c942ec2104e5953f828be940784a36826959819dc6f9185c5a05fec22cef9a4ee061840c52710b8fe129fd842e46123a8234d359d40d5a770b978141040a2f7f614ad2d1c982f39904042228d82ad1320da9ca8f0990c03bbc0fbe53b308a42a95f66160d19e20a950cc0e130951c0b5b6a0484c3b0528c0ac21e42586208a417247c0377ab5646c9b082c178d182607198fb089d05f27301239ac346dbbcfd3af209da7709d83806656a330512a136f8bc130bc121316a547d868c331d8285b3e4a4623c52dd0551a1694ad0cc7e47019cecc821781d3a251041a02154276e9d0fd89d2e968277e2ab542607991782ea08081c662f61a32654a278ec123fd0be4148c133490aa735b246b3f3255c340556b25a6030155a66779f95ac901d1f603b7a900102ed8127ed601ac20f9539753c61568fc0a9a8204c122650466c3464c82918d9ddfcac5982a955a17094022be94020a75094385a0a97818b3a5014050e1245ec27103933d))
(br 158
(k 9 19 0x1548a008fe4df378b84c01b1a4c03a313c3ddc010b8ae1fc85d664498c2e460a885011739299f04c5a1e29f0b3e0253e021377089583e2d096642561854630710c9a07a39300e3383129dc1f17a5503e68946c0706a84698f8dccbb714045c2464acd015497bf76843feeed0366c23d08776ed08380e6606deccc29580f95cd29a0207d34931523821a68c55c268be5031247a107258ce2c208090c561ef0a762b975344b9d90603e4ba029a867222d1f20091494a39b10c8a2aa484b4f3246060b41ae2c0c033233933d0522c1e1700215291e81f24f156a14155ebbcaa4601854aa07c92b51e42a4c3ed9215b2bb49cc86601cc70109a147c3f6c99b232b0502b012284e8c2aab7a4c976a4c8a950502bd96af4849499582a083edf14899181fec9b244fb0f0c1c9017725b52144c808ce8c33104066c00cccb84f8ce1664852a86603e454066c8c11e64664c82e87e6f42a06011988e14e4f4772ace6175cc833e028193a0ead134240429158020e038a4dd0f83f30b926713024aa1328c2ffa4c27ca85bcaa1107649f72b852746cb255befde23845de7206b264f74140193c2b0b3e034060211658260fb29232508dca2bb5a509552d1b247a37f88c3c88c863b035192e6c1401ccb949903fe8ddca50f80a064a09695162842ff631d8441fda847a5d0b5321f6f08d2932a314b42154c8c6b5a3e3890c68118838cc4d18a86f62c140f5e8ec668b03bbc985189fa734a0df3124119cb99242bbd829739252975)
(br 90
(k 8 16 0xe527d87e6c764988e33850bec13f46fcafeb30bf2490f833e5ed3fd1cc8a36100dbe01b5528791bf3a9c508468d5c8efe5a8edd203d856a02a51680200a5466c2475693a5afe822895435927758c490bec1ac951893db6668a148503f694ecc9259e69c617f05549125ac770a1b87e33ab64d9932ed30a156afeae0a0cc0e1fc75190a7f59a244d07024b23701471fc091bfc360786c134641a6838055437f964627f2ec738eb72d131420a1f1684ca10c8a5da0f0108e122d3f0047e2d02bf978289c80de1ef76c2984520beecc102b25d608f81453de3b7686f950824d61e022d9f25)
(k 9 19 0x2487c9ff60a6dca5c8dcd6b508ed637990d9323e0a26414bc1c74a4a1f0517f78063a8bc070483420c587f2cf905570fec47ca9d5a25c3e0a1fdad66694bb2a06a844124a7e54e5d0240a0bfed4baae4e8cc6e2f03cc95a853a8494fca9f64059b1786e074ecc8dbf84a0496a013f86c1541253a8bd843c0ea9525efa301eb32084ed4568dbab0b940040c2e410ec0241a556dd8b67c4100e250d03fd461055c0d163bc94ae07cab53af2366189413c1c067f369f2093b47321a602039712accf4143d0481f28c0ed431a05855a02110fc3f44d0844aa2a4a8aa3f8ec2206638dc55855a2d41253a99e4d0389b2e5e00d553a26a9caeb51846c3b9d004aefe2a8b5049418c0caa76b3518769d7f0941e6400e841a75f7306cd329b0222d69928053a169ac82aa3c8bd35fd627a0b2792033d3992681a0707a96b6145206d5e8c068542c819324d4983979462913619700ac287d18a4145362e13279bcc20fc2456145b3e498010a82616b40edce59094cc28b67d474a099529da8c1f2ec2ad35476133781ea5a3851864dd4610684c0e238261b5a749121b26fe4a5b932293084c110194614942fb0cc034ecb91d5608eaf763985f6579b1b001a50fe5565b80434a2113ac28c6619328422064a762ac9a475701f27a5901cc61518ea2815701ac356966147bc28a64e9407318534a064bde39d5c26330cc860355ccd18ab19cc8944b869e8d3994ba8c1ff89f2112524892e535ca8dfb0afeb10539))))

private theorem closed0_17 : ClosedState 0 238 (0x200000000000000000000000100008004000400004000000000000000001, 0x110000104455d5548045000000000000000000000000) :=
(br 147
(k 8 17 0x283fe1f0b94ca5378ea1ff6b9eb847532895c422c1644a72a128047f0fba4198066c2c5c173f9d5021285cfe6e3a8cc06bd4902aa767c800b7a44c615e1a93a9fc7d84033ac58786907a145ca90e24942b78e2d2913d055280a3f1e0f8c57b0fb292a55629aa3e4a134fa8f9b4c8cca22e1ca3ff250fd281fea9ca21e5b7f23cfe0a5635a2c43df02e24b0808cc97523890da40aa2dae75a36f37c09008a3be1e9534814171be024b0f4a81644a4654c9655a2330a44230b0fc7857c98a475b7f4a83c7f4528958d8321f359240a0187d0a530a6d2df37b58b8170fc2869251e94c4f916b03c3ff0954f22537f02b085912b58bfe950d6fea6563d94d7a348a72a018049fed63f815220b1fd228e7549254a62d2b25ce2305fd4d2234a2a54052b4f5b77)
(br 87
(k 7 14 0x1097cee151c49415018b8574a14202a62152bf80b81998718e87bd8536510a947afe459dcfe3795f221d4878ab98f6213a63d0a29050495b3080a1c867326c06d72185d2a51398163c17290b21e730295856217f1b)
(k 9 23 0x11687fb94043e25034068dad9b8067a3db450c0a808b8786f1f0860aafcc631f2ad8da243e170f07a1e0117e1e011b1287dca1907f66f01eafca28a1474b7a048a5142ab86f4f7e0b17084750b8644a060c85c1e240f0a83fb53dfb949e0dc3d8d6c030b8dc024944bf8a12da98a52a7fa5e30918c226f0b80b24b8b3c7b61825c6125443fe1bb8cf6e2620fe5ba7121c2dd2de7a22ea51ae341b059e1663c3fe22decf45b01a2c8b4182ea6bdb9863c647fc8ca948281bae8a2ae493e9c594b222dec2e1f48a34a4ac75129f43f8c9583c29089f40f79528383a2b01e861163470ac96a54903c6ea515116f61f15a152a7f749c414431292dba1f0b82e1217aa07fa5222c45427a750143d291594c24161587c4587e871bc79d5ba7a59053642fd0b0ff97a010f85c7a4390e5b249ac04243c16f0436120f52bf83e7f6b94e15840e8543c312b10c0c00915c41ff4a88653488f50e010f03c2e7f1b95ab8d70f019fc3ac64ab3c0fd3782b8ddfce2ca59149598c141fe85c853d96c2e12430bdf03f61bc3f6e229599fcca10c3ed71707aba973195cfe030b82ee20b22144454e87f6a7bf428f41fda9c96851f3940a0137358b82e21818431701894547f0c8c4f43f9082c4848620092c921e430b8e2253d81fb213f8d6e3008c64414064037fc64b2785fe6b188024f3d1fc1e014909024a7beb6298ea0f7d4282e4204b3d32c888495fc853f82b084d89492ca537f1345724a6dfce20a952b77)))

private theorem closed0_18 : ClosedState 0 238 (0x200000000000000000000000100008004000400010000000000000000001, 0x110000104455d5548045000004000000000000000000) :=
(br 147
(k 7 17 0x329c4fe4a27cce4a138166513819b78bf4293beca7fcfe2e670a416af3390613b7ecb34273bbf92be81ffcfa3ceee27a019ac3a139acee9f65bf9c40ffc2e7177a99107f059c43ece4e9ac3e1de1251cad757bfc89581ee693ecafe7153244d69f198ac139e8ac945335a443e1ff5900080c4e1ff92f09fcace52995)
(br 88
(k 7 15 0x569844ace33a1cf4085353aad2b4f59cefc62bc7ff2715a4427119ea4867af1a2060710aa55f2204e213d48b08adac21ebc7a46913b8ae7467488ac426e15a44af3d49092bda448e5cf8060268e1c3704a74e64e4e8bfe87214fa445f77024049a4ee4fb492b53)
(k 9 20 0x482c82c4a42270ea7ddc27caa6f77308a84762875dc2e063b8093e8f3397c8caf05b28cf30bb89f66b0babc8424f4e627c1569094189238e844e1d1300e03312489c240950cfbba9826012921a29772b07b718bf31215018fc421cc5fe67c80dba62678431b8380e9d64312499e7b189240c8389bb20d76cf6b0b0779f294e884d13bbdd32bb65a3e0c5c67a5d8add419e8429624974dcd63b87f653cf87a22524b223b87c34888650601dde84241fd8044e263082c148a8040ba88540ddc27133d27c430bfc3fb3585877479460c5d9a14cee0e6b6884566449103322df777088cac3fe138757d530025f2719803198dc02faa6d22109c1a0119873270746216a62100f5e3e262f82e3a8a42ad711a38d20c4d69f2905bb88c0c7737809e8d24f84e3aa107092fa06a6122f80e3a17f824ef2fb5c3ea6560071aaa3b8a53e134d004062bc2ef446b748e528fd10b61153e383be93e7d4d85d2a8085d13cf818b93e4b9d53a0195c0e5dbb0b4d8064eef5227ca5ee058a53e07a06974d85a7e35dcc45487c964d5d91d3225cdbb95c88038cc2cf61d0bfc0fc8259d5a26754f92b883e3df5c108ccbff37f9c47cdd2c87c2407d8d5251ba16138225921bb8d388f87fe04c171baf224688d0b1f532b06e2633c6ee34f838268e01910242601c0662e191f52995)))

private theorem closed0_19 : ClosedState 0 238 (0x200000000000000000000000100008004000400001000000000000000001, 0x110000104455d5548045000014000000000000000000) :=
(br 90
(k 7 14 0x2c86b5fcdf78a428a3d0ac23489d0b9edf23d0a92fa198fa5f27710d60a1f17dc4822e1997d9d2a0999c24828651386b4b98ce126f99c1a955f568caad3ea0bf8d66fb3c9949053b4921f00fb650514b15f412b0b7c5b35cd896df678650e1158432df3733d8a196b07fa92cafe31c3f36993daec9c00d8b360ae204cc2496513ec0fb9591)
(br 62
(k 8 15 0xf5d96409209cc664f818b2bb1f3f814068380c6b33895304575378bf427b7af5c6fe9503fd0ffbc5ae3d1bd768f050b9821f7f532101e4abb1ffc43fa0c8a0221cd602967a07ac8010f8dc017f0f3ae281e00954010a80d964a653d03c1ff0f91d642d98d32090fc54903d8baf22017d82a3c27b788a0fd5ebfa572c1e7a8d0060a9f017143051e7f7d055518e9f2a8cc06c57d3f8fa9812c0392972525c4b76ff224e244a78a17e67c0a728f5229f37c030b82e8aa153182975482a4775ca1a42ff1ea785f145fafa35944269f1053eca1e053552fcaf45fa37f98abd105440249714aa477ab787a7c9ca40bfa1e97252980103879fca64e1f4d21307e94c840f1f67)
(br 162
(k 9 19 0xc72ab88391cca0a1533caa27cbfa7c99258253e2882854a409aa9347e990b4138683e4bd0fec2627554c8cad74d8302c06a5b2d3263830149d1c049fd321e2a004340b13b8c1b061278cc41d6c0ca4ec681bf4c84c93cb9f634275916f330610c920f92e988163114968fe3202924023181ffdd9640a864918f4886490b0cad818b6008c64ea70cdf96e0d0620a008780b66b69625462b65a12432b61fcbe8edc94bb2c29cc67a4962adf4bf9285d01128640791a7331c274257070f405294d235565c4d7986494096b1ad46872c8144afa3f989016a913b88a447aa6f4f11d2521d1f0f0153e1f288a6ce5c1f049358287c1fbae56b85be9e25e8f82fd14beacd94ea12d4e1eed20d529f5d0044e896325171d42ee5032435b258585b0b94417a4491bfd324e208160b687d20b3e818470593838282eeae231e5c065532d2e4a13e59465128642645a92197b13f486b7d2fe8a2d84a1218d9eb6130187dfc2e00b94322d1060f430632a433733d8c96195b10dd2d70f8b83217890b21)
(br 69
(k 8 20 0x65128590382994fe9f5180501735303546250f01e0903a487f65d0c8181e2e01fa03b8cd64f07a7e1486a605cbe235f5326503274120ea78a2507ff094f8943a411944a060700ea63d1305fa6a81d0aa60aaa970fe05c5055321d00aa805249ac82aa063f81cbe01c14beaaa7962583e9fcbeaa07f90cc671cb258483d1c20812411bc16154c7c9c0792c07ec861ecb258390a5a26214f52a430508117e9fd2a0f4293cf40f21a154c29878f4fe716300fb2983f59c2484311a53c31a78c4e2121fe909202248c40c13a48a84bde9f43f607d8f50fba5c54c1421a54967a062e32acf539bc86a63542ff348fed8c1280d5f23103ec1a4b33a48481ff9643f610602030bf28fb7d5333a0842953889c6710a98f651035cc4e1e07130b)
(k 9 17 0x1292c9961808420fc835762e50f32212c80855cc070904a4b130489907ed724c94898551331885cc04d33983f629158d02fd7f149c443884fe3fcf015c4513fcf80829695f80b322a7a4c9cc5900a0ee27d079ff143fa1cfa0a730aa7d540483d3e0ff83f4fe3ea605339cc8392d9e69130a8e203a9828a6fe728b21fb154f4a62989cf8d2078144cae5b81f26906a484c285d9384f2e870861406bea64422509dc6344c1089cc50a39a49ac1302c384e851fc844a967a1549b8643852a321c9df4142719b9826278c5a4854c0f9fc9c750f9fc53737d12cf8bf2112e4e4b128f2bf530715c92251509890d61211ef466e2b30a4e25398ce21273650a41fb09a02e21941fb4b938010a94accd2fae61e038ad4d13a74d650bdd87968f7d0437d07090cdcc5f84986921f35a7c1ecaa6298891e8787aa67109349080fb354a233239485271b3017e83df53e520b1549ce27a06782fa714ca9a08b81eaca18044f8481434849fc0a1f43a71121269058ea4d34814d69f713fb18830134a7d7432094ca26834c6a60f69314ea470f624242959ba43e97514d20b31a982a48653dd4c6b3d1148e6b44a483e4275e9469c5a619d52e3d630cc7a4a0ffdfc49054135dd2009c4ea433d29802192281ea2d60cdc4a66b0f40f03e9b99a60b35a0a48c93d03e5d53bea981e87a0a7c1253654d1703)))))

private theorem closed0_20 : ClosedState 0 238 (0x200000000000000000040000100008004000400000000000000000000001, 0x110000104455d5548045000015000000000000000000) :=
(br 88
(k 9 17 0x271287443ad1a3362a938948c51416b81f80866863c0067daa6174b157a1909d09e85793ef9454232a8412b604d0602bd1b825be1bd0f18b60ff826d1514588449c504826c5a18f12ce62e98cc3a2410986baf7d04c844fae6b8023f09b288f27af1f0f007972a93885a25d85d164940a598a3e0bba2f6af27ca2036a8745b1e952043e8b13c3e9f632e85d5b01abd0e3143e0e032757013b48b0185d031e0f23c991288ebc9c175dbd00a012584c5b1e95491ba900405a12184c17427a21f57a18657ad7108096b899496bd7a884c0509d48e357b2814274230814863c6d141443acf4506b08c2d543a484b00a6b7d5c37d521f0c89a9eca0ca54941c09248744a0247131ac550983d1e00becda645d09a9c4e4a82249e38a271b82958ad431091e6b2d826421e13896011080601438168486138f45144bfd0a18f0da28348f0e8b50e211320b28920a5610c3c1700c02050bc7a288a6535d7801208b426ca052b7d53)
(br 158
(k 9 17 0x6477b41805d215447bd3d938783fdb0c82d54c8191c134d00dec1f1508703238a87b43818030087d0f1d367c6c0ddf8ff6552380feca5e29b218f85863010c90d361b1e80f953aa91c540b01fb619ecd8023e1e8dd1d345c04aba85d23c90e1fa109c0600afd5613a9571b07003a7c1693e32ecd2354ca93da3cac74d491596d12980701209583e0dce6024506c46ae0e4e26aff148f06d2c0d8ac048a1582d1e920f9102492dab4e60e26ab3611306450b659e9360fa54824da5cb6a14a85ea4950ba28da182827e94a6c1e87c82f537c3fb092901ebf0f9485868a366c1f2a7550043e9b4d03c3e8e2e0234d92c2cf63c14050020a13416c81cadf402212520604dea092901a2c1c0abd4a41e035527c0c67c820aea98c0c26523d4a546172e0190b6a94d48bb5c0181f04fa2342e12134fcd90c7c030575)
(br 178
(k 9 19 0x385aea3308780ff8744216416f8d68e25a65968f83002520185fad70f0242d6581e2909031ad54fc0482c638b7540c3f79aa9953fe82219b03c7c8f1487d1aa6750a4d5288529ff41451705243455481f90d3eb6891194838a9439ac2d230ba84a429e0a7d0c1e4628353291e9bfa220612c468d294788d291e85fe0066bd11048ca51e920f9007370194a3c224ba70863d5b1355108232187f6a13a82a2e52ca03a3c01c0496311e94c585d961ceae0095e498f60dd94816176590cf40c53b841c7a208dfe3d03990ff917da0a08406df2087c8f499b0caa18f0f776496fb95ba6fb287fc14173957ef36686496539b8d2b0b6612bd8a7b14f88780605b08224703cf8f912248191e8a4e906a48f27e807460a0f8038f0065510c787c3fe0a5614b5c168b3087dd56450b28754150fba7c1718a7cea7a8d142220125c4c421b89ff469e966243e008ca3d2381c2646a74b12d4e11bf0f1aed605ed25)
(br 90
(k 7 14 0x104951e37c9f7e5483a5120a49ac9a9606dca170b030a2b2174707e02510fc8e4f298983804c6dae175b35809aa22422d9ac5d1104e2651144d683010b8a23a9659826012700e57e93d3846fc011bc492879c22481c8f16a105)
(br 150
(k 7 11 0x22459d42789108383227165940c17404a4115122d3629bd0a4038f00253de9a01a2ca7a3678526501a68380330862165129754504f1fc8af03ade5828860c4db2aed3247885ae1f13ac8ca2e0180673651085c4fc60198e176510dc80163410f)
(br 198
(k 8 16 0x652880105448fc0c491d574264a52ed0f40e018fc249ac0d04d11301dcc231f86c8e0fc8e751b0fb0936471f81ac8afb0fb7c5d948b0482e1f0399674752191d2a173d265e630a3954f36541970042a070e85c3f5e00e0347f94a549f14a5428b084f7c0894406a52c4b3c879010aa5446fc5d2084c7c943c29768f4ed470040612c6c533e76828a22e2d651449f208523d0503145868f2e4f8b403e40c5a0109a7e5c51055503d120e1be961f0f0284f09b7ca2b6979525830af170f8d8e30ae82475090c47bd1e49401cd894a21a8705299545)
(br 108
(k 9 19 0x400422e50307cafc24112ca083d5b458582730af5120e1cdba8f0079e474f949384ee905ce807124d010268f6f9398a2901c48533aaa75055cf290e80d3f36156ae4e264f5e6074d0990feaad5c01069af0c75008bf6d30e802a2822baacea11b715fa20cc9e8187a3aa2c0151031b8741ffeae02ab075bdf83d319053ea2130f4066309a1a38159d03fc010304e372590c1f3e63049c063d0ad38072300a85a6c701dfaa8d822295783d4d6f8480736139353a471f11e3ea75517970eb2ead0fd3e5b874926b689740c1382cba1d011bf283e4270091d2c35f28472e907652c3f076108c2a008180e4b1b80c4b0689a7c9d6e00a09e65709a3df8ea005aa0b07e47e063fc81fe008dc75d7e507c8d7012387c06c07c48eb6614b11c012398c475b30939cc0fc81dfac80d25858169f1e6bf9f032acd9763e2eca05812132bd0c6e6688ad8071646801089d6f5644588abc8c7c6ad08075b13d70b908516102c529503ec9cd6238056c5d1384e0fb3a8880e01c4c125d0101c120b005563d63270341f9a70ba023711bf0bbdf2d9841c4aa88082651044a20352961b8044d119e9ad4e008dc0fe8c792974685cf400b0f9c0ff59118925)
(k 8 18 0xe00c4304ea596832be3e5f346c3e3941b54b97bca49407f32e232715b5e0471597e31e09c8bcf0709c275b250889a060b6510317e48e4e249441250f362d5c2183b28dc2716d0eae3f9124bacf209449a02008444e2796bbc9514471944bde129ed54df1fd8bdbb0bf50c53939949647071445127a18fe60c011ba0406570920243288bf24e088a20fb6690d04cd5d144c95527b15423f9314964f00c2d450150c5d4948284fad9cd1207f53c4f30a7c448602832310b01545141fca351200c0e0484c056cc23752d72975))))))))

private theorem closed0_21 : ClosedState 0 238 (0x200000000000000000000008100008004000400000000000000000000001, 0x110400104455d5548045000015000000000000000000) :=
(br 150
(k 8 16 0x261a5124829d52a674283c0285c053383cd2220b3aa481f3e118b4ea9e0627c142e0b40506fa08fb7d174b330498f1e97f25d053385c118de2b7d4a8285c247513cd6023d031ad06669a054ae2b0980135a49440c15aeaa184160f7d4c803199d4ca437d4a86ff19866018cdc5f52a659b4c8280a0f014040501404cd3e62a3cce8675591f2640a0f0ac3e2d4d01f22d1947ff4f8f98c0c4941835541683e4c64b337f)
(br 90
(k 8 19 0x47938ae0f03a966f1ba385c6b01998612c85ecc1f1651c3c0427bd8285a9b7f25232cc4a1299a26aca742e254b036cd0b08924d26b030170b0101998517b0f84a16cd6ca3878a35f8b5924a249a21a1d0187b3873d1b247e4a1b1ac3e6103a031b0b5687ca89b128d2d60233003308f8b66c2d005dec92325d90ceb5fce13f82b280a450980a2d9ac25a755ab5951c11906476513028f84a230043480ecab5943207321649b5761b0b642e12404c203ecb1e0a9903c0a4a04b391be8020664e0d23055685c4286e6b8fe10bbe85682c3c0a239b6c87fe4acd04c8a3593c0e642585a29099183c4e4a7d6771)
(k 9 21 0x72cfa8c943c0ae4bc9250f066ef26955640f9b18e4f4d8943c2e05a31b0b0009ae5de6d31b5fcdb042e59136aa26c6c15820db0ce60559030c2aa12c3d4e052903d64940d60a171b078cd128d83c3f3e073211a64fe3ce663c525913225010f25cb2418781999393e00e7c9c75cd0d216124d69f5bef951fc2e11cf964950b8f5984dbde8800e6c8f65847483f69b97118580205945a26903016b3748fb0ac803237f0eac2d1006463fc9345aa0fc9849d664a0949c361286d36165986d845c3c1701e9f25029ff24f59408c94b21e9719a0f4f8d8f406dde75c1128f4a45c054b21e4a46175a25c6c7a2319818f042c3d06df0281d41f2e2511858d817440c2495e3e4325e7c8f02858dad84b914ea0636338b0de162727d3a6b1b15f61e1d42c551382c3c94662ee2139066f2bec4fb308b813aa99466de0a24a0e2409c8dbd121659114de9f066462744c7837a0f745f9053abd41645cf9064585176b8ea2289d6f6f8b8dcea2fd4f928de27dbe6ceae201ac9484d87c5ca4fe20cd60b031e8bf2594acd322e0f9649d9460a643e52e21487c9ff2bc3e124044d4ffcd85a64c24600c7a524e803c1651e9189925e0939321452c06ca8e328964675d509dc4943df4290a5941f07accb314cb9d48c7a03cb6522dacc1106532651f92f4e17f38297577d0302c53dfbe84918011e8793928920f03ecea1f0c32a463592c524c9843aca250663e3d12ca93acc6c23138270b65b653eb311ab46dc45391b34c93e88c064ead7f67)))

private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000800000100008004000400000000000000000000001, 0x110400184455d5548045000015000000000000000000) :=
(br 178
(k 8 20 0x13a4f123f09d24ae2ba6dc4492b892de4db89340431268dccc4f210511a9932aec1cfece17e3e4b72c6994be9901c3f654c809c413ac97ccc0b21074e21f88635664a438cda42a1e4685d3625ac8011086e1a0a03e6dfc2eaa0287e249747ede1d0b80b2831572e8dc292cc48652b80884050bb484e1d3423335309cce008944e2a2e44a8d5988c046e534b0283f35c2f821f293283cf93249005a4270081a3f0091a9ad21f954920d9f5303c3f8d0089a008cd4c148c0c195360a173383c8c692a83d3a6525a240e2573a48ca0f964844e311b8230f29cfa2443008284d2329aac6287008dcad5c03ab994bf22a992c4a14d2c8403884ce4e5389a709)
(br 90
(k 8 16 0x5f07ee14b32b92c9b2f95c896f26808966603230cc4e991195e4f24bfa987f56f3994a659119091a0bec8ca61381fb7780827198fa3d4e57559b12595c433b2a64494f0fe324209f6cead0284b6702909283f652693a8d09e7f95f269c55430dc5ae7f6702909194c1fa74cd569293d94be210f15fe4e93883851381d1296660848cca194a6219d2c8692c16a059cc63a1194d34270794dc4044c0380c02feb30780e010780e014fc9ce25cb44a48008dc4a0b965c8748a87bf44b18497f599127e12c844a0d1ba25550f4e1194c0700914c6815f9096512270a60a2507ec4e8949188dd5c247f1087410868650d7f149c52a17530dc3c660050e92310369)
(k 9 19 0xa05d3eca05ef1a43d9d536ca361f29b88330380e0a711b6ba7e54428da5c530040eb60312ae2ca61058f05907008cc7ad76538a5d9c0a9a595125f4580c5f329c4a62e1f0f05fa28cb526e119953c1c31119980ccd32cc8be02654a4947b4e8dce2253d00074d2463360600b28cd4c2a8db641fc9865c07f4a494254f1944f256b8089e4b332345f94928492ed21e298a6d31bb484a122e1c63ca6070e22a950a423170f970d8020d838362a71650cab21ff814366605fa10aae13e5290bece21e0cde7851f948d92cf887153490c061a69d550f91804918f46eaf0512e5a7c6c2647c8c7a250f033328283e6d4dfc9f01f3e615938823134a80466be2343e5c0f00c6e8bfc3ca5964b9e9289226402b913348bf4248248c4ac2fece4e079d4cb07898146318c1fa653cb85b5487914e26701c025b4b130b406010243c670780d4da4d32982a78022b974341e00984662621b2c1e011982cf7a6614e265051f12c023d12da40a02a9a788ae332c59bf1e9a58c674288a857f611a47ae7258b95a9707d384a68c20086c661935c4a7f0db394c4c530d98496670909c664b699d0143a7506dc41e028180f0fe42aae61093121)))

private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000000000120008004000400000000000000000000001, 0x118400184455d5548045008015000000000000000000) :=
(br 158
(k 9 16 0x3c0c030adf81467dd002030f3a8de7a1881d9c0b0ba84cf3e3a19c4e0f430f29a8a269e80b108181512eb6e0fa5f53053389455038940311cf99c6c5603b2425239940e672b1a60247038456d2c0312c485223b394c02aa91cce071fc8670b08a9602118051d6c21a148a360513ccf96061951e0a0f2b1f4bf120f94913e0e01016a4010791f4410a3d3e363d3a8041e13b3ad8053380afa4e2934cceca56079d413a38859c0a4a07f22b07891310c420b02d968f108b825971180a650b85cf8f28d750427d0317c2e8e87098030b10ba8363e894273e49010f09a1b11819122a01029e818ada244e9f07530c56e5b12d34072da38547d18a7c0d9c4d0289c05311b994ad5c05802250f04e0ea62e04f2e250f419140c532380c4a2300f6e49438580e018d83c8e25275b02c1a2b85fae504e477e1e421391c2385a68160a13e59e827568de6cef0ffc4e4a5f85c0a42228342eca561d45c060f108f456258963)
(br 100
(k 6 11 0x3afcce05c485206058b83e950b70a3651a6c86d71ed532a0b0f3385c8431c067a672542e36522165)
(br 150
(k 8 17 0x6cc39a14925be15a232b14a6c785121a6b7c42cf14221011889c498505fa850b8f7d09cca37004060190a2806cf10c1ca89201c3fb612487fc07108f44f0ade0a28c9b66a6adc844e03086b62b1380c015930eb878268fd642d1a152f806811fa1c1155c020e108ac290b2a0a3e80c56593089c3c7c1eaf84510ce942811cb1ea29afa2e07e1b270bb2acc1e2d85c7e0ba6be805288886283538750c07c8151292073e13936fa3e9e97c28a192c32439acb6de4222a7c868700842be3e07cc243d79099c10e8a19f1652ba17f)
(br 84
(k 8 14 0x2a27c010f2900e039507805648900be9280190e1f1a3e2343cfacb2516c0faa91c2fd7d5f27172fa5900f2a274b01c037e04a0facad8597d9a2dc2eb4c2b31b6500c2fbeb275c361960f944be86c9c0b3eb29e86487fe7d1554247652b23078466112a8c9c56d79ebf81903f4162bd72185fa16c2d1ae30dc224309ea9841509c06ad0a84e871d37f91ca9c6dd43b5502131ed0c4309c48781b6589496021533c3a067a308c237230782a033d7f21)
(k 9 21 0x27d9a4f99e9f1894cabb456172a4de5f98d524f18948ad2e1e2dc4b250f02ac817550182e162516582170185dafc6c2e4e59575ba742c9bc96529b098fc02bf250542ebe1e2cd980b87d370a4d84c7e010f39f5c944e560a414c203113de9b2b9385911c3a15574e8d8223f252f878b24b2395ca9182c9f95d3a1fb34a83e830bb34561387f26137c4ec12ccf8270fe59a0b1e2b95598db2809e6b2482b65553e0f233641f35af984946c15dec0a6111c7f5aca305944e519ec4e8f1f5084a8e460f2b7f27406bb238011b80d724b050b93894652389efc0381496243f0980466dc8957e05e34b21d5cc48150fc0dbf1af208c1a038d0b9fd5c9c3df404f0b1e171b11a4ad7006b4010e82e2b072851a6f3fd80b2cadd5d3455150035a59e507c826378905c3fd8548d1203138ac4a1283566fc3c35cd82cc11bd5d720a252042bdc8ddca5907ca242b1190efc3df4158c32a3659cb04c0a3710c4335a8864450cd08862544e868f15828740615a90346321829c6870bfd85bc6c370f7f210940a0552c8d83e5925f12878589f030a85c8e0b9297c0a4b97c4f4780ffabd3e8f5523b7e592dfc9c279440ff91c3adefe0061d454290ca24b7f18a563cbd07534fe1e421b82c52118952d94004248dd0631234b1a2dea1cb8f0521ca20548e74010e81e96cb4d1703c17432782f96060021e96d7669284a0f0941eb2258b85107808540f250c44a06462163d967ca110a0c00b09253e1d0a91dbc5f2587bfbe9927d2f89c0f13c18061388414c4211381e3e83c927f4f8be4eaa21156f893d)))))

private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000000000100008004000400000000000000000000001, 0x118400184655d5548045008015000000000000000000) :=
(br 107
(br 135
(k 7 13 0x714d135320f7d5c87121c48fd3a4e1564e7e714eb288b4d55a85e410d0aa6994a948ac3150d5ab91226995c4452ba857f66f91422aba0c9c868bd5491ae6b86ead9cfe324588a362b02c862196b383c8407859fcfa01c5a7d079c6ac3a5327065aa453192a0f3fef80a0b3fa4958167506fbe0a1d2adfc7b128b33)
(br 150
(k 7 15 0xae34868f07fc437102d06df85508332913c62492b8b0ad1a24c7a284f0082ca6545b4586e492b448c434389341c07138cd7c67750e295218384b1fa9c8d3386aa2c97c4b77938ac0aca3383c67c302908d8ce4b06c9b9f15838b475068c747942921e13e4172a24a684e1b9f0716e1eb89a6b90d170a0ad164307a71e82b16c28841b83d3899671ffc0a9f27c37f)
(br 156
(k 6 11 0x189390c368e011fc842706d1c02052de584243638644e8c51c424f7e1544b3e4d086b40b120eb842101efa0b1092ad9724711c0a4a211141fb7f2725ce16100a8e2127894b)
(k 9 18 0x2ac4b32fe592644c949ff0c561e265de2726c28254af7acc6c57128acbe4d5687816ea0d82a8d83e6cbe4efe138ccae0feae5320df2a72b2c929359cc9158fc372d8acbe0bf121fd5591c9d32aa13dc912374dc32315613a18dce55b0f0ac328b03d464e617f06586433fb39087ec14c91b560090c841fb598bb30938c3273a83d7c0faad864e0a25237d2fd322d1a69231269582c2b30909a6333719d7e7f07dc83307f46c1fb79016e9a9c6c32575a1189ca39700257e93bfe47e39c7fb27f46d72ae3090e187e0947e375ab6ca1866e4f4e938891588416998d12b38569531492165fa1916096349e7cea211124e0b1584e2b13ecea2132e1b38db889ba3014ac2b3e9642b370c9286e00e181b255ba74b4474edfb282b594ac86360dc043cab02cfb897e03a8dfc0116cf8655c8391d6e25c3270ea468913886311b96d7e1e2e874ab029440462563f8c9086e47f82c218d09d127129599248609c0eca4a864fe4213ec8b2d084875ae236ce1a12a710791994940a2103c3e1061e476538a493e14471095ce21c46c42510506874472da70956e1986d2a0be103e14fa11c56a3959f5924ab7115c266ca3387f339588c6c8584555b8dc8e1183d6e1656e1e713319c491b96532013887928010f19bea7eac4702884078d9999c0042c86af914a7c230db3b8e19fc9c0d06f5b5215b242b5cc281f4e3850a172e15a5c14257d0572a7d2123388079fccfbe19c30992aadf7cbf251ab278915a050a4cee256b700b72791badc1a4e1c4056eba2893c16434a8257167215b4b))))
(br 90
(k 8 18 0x31bd8498f3d9387798e15ed1f66269c2c18f4285c7b478849d136b9278f0bb09941f22e4cb1e07ca65247b125aa65188dc431eae01c0721d5cf31e7b5c938d58f3d90c68ca990531e4f6f03f70df403f44937f8a785ee8f0fcbe8fc304516a2c96fa4e29022decf3326c28f8370b9edbe520103f42aa049cb247a4c680fd37e18b2df0c155295c892df652ce187fc49508a4071f569ec3724e18af4516a2cf60a4b23e7bc301e341f3db0c9f5408b5abd9fbf0aa60a48cf6af6280e3e1085f2767935ec211fcd1b17c24c797d94612115f624af9f442c332ab48d661bab54dfc492ad8752df2dd56df4509eb92354914df7b19895545b938df530cc6e4e020663ecb47a4a05beab362485dbe456571)
(br 60
(k 9 18 0x32838a29bc8d962152a9f235105fa06e1fd37984e21f4f91d586123e3a92708c236530c068b37b453e61270b1c42f964e24e654502ce27f6f5322c4e9f1bc96277f59803e4babf5b0b713d33cc60b4281f9439e81149c1d8cc2a6114e23d278b09a71031122d2a8318945526f3fde9520b04642ae5d4b22c5ff897e6de8349d52146228817e9c5c60ede1c5bc03864e1b8312283884071a272270d64188fecfeca00c3fe596d075e854fa89063142d088d27428429610868cdbc188fec11b080d17aa379856c8b01d085fc3830b3d7d0cc068917f0c4e05b2964c3469c611811aa5a92102de0e0322d0a9aa42589a0dc1668df86596156866551e80c45b7abf0d4c3fe134a60aea7badea92ec59021122a0d523fb1f425be9385b2d28a2d4c36930a1384eb32303fd0b289c68b45539529)
(k 9 17 0xfe516fa0cb69f708c4b227c494f81a250e148701a0c623fb79080e9f3f8c4e2030870a13989fc07831e565f4e34380c870c4d9180e07db783f07450930ebe379e861950fa644cab98dfea45197c1c4ae205a0fc63d12932714393e064fc0d4e184ead1e9fc08d85fd02713ab7842d6ada240686423644803113aa24172fe1806e0b7a0cc72a96c9af621985d594b237a2dea41bd9384f3e2fd2851650902ad4d12675166bdd086817a8395586617501c27cef85a318b7b395433e1ea7cea4589c063d0f5bc8901a860f0c3fea61be43531accf937d564f9277b06cfa3e750459a0b22516a63d0971fc94cb2cd27059f47cea1bf6f567a4b943fb5b6f2ac4e6f56b1407139be27c9447f24685fa27d153831243ecd0b82ceaada985095562a85f1147fe65a3ef2333c0fb05107db85564f967a2a7c8b01fd451fc80ea444d4915849c6537d9e9f2d935420e0d0440c0ffc3633c101c2741f37fc601c9f3bf1a8a008cc861fc99a5f2783539529))))

private theorem closed0_25 : ClosedState 0 238 (0x200000000000000400000000100008004000100000000000000000000001, 0x110000104455d5548045400000000000000000000000) :=
(br 164
(k 8 19 0x65158a40313bf866552ace732b65b4948a8f066a105170660a1d2398831053b0782e1041455a58046f4a0f250ac4a3761aac1573550d1560a205120a0f012e4820b415cccc016507c1f63dc93819184f28854ab7f2535405ecdb20155dc8380e01028da172d2ad1c94ac2b8dc0aab251389e3b07402851d9283d2c8c408cc070085c1ada5607b0495c41991c6e012b0781d94e409dcc520e3309e92290f118559c2313806470799734011989f24f508d1032793994143440cc70b919941694ee68ac9e90a0555c6e1a0342e4677389e81dd4c7069ad2e41a94aba13554b8e1f284ec0c0f1ea9416b640c13fd75ac3b1ed3d7bf8b205750a48900d132e5b2747e4b3b050729cba411eca23696cd69a02370ed4e89072b91)
(br 133
(k 9 16 0x1b42e05a260173250d0b462052885a874e026578d1f129f83a0524a35130b9720216a514279431382b8847a7268fd943f0fce4ca1884c0980486e61a2e7040c2c83e42cb98242ef2ab129f825792c8dd942c6a1e1f85214a3ca24e3303fa27149147eae14966ae10d5cca33c1550503b058d3bd28d413b78de831894807eea9581fd1f862ab8638ae49a3700c7fb0b1445a47d82e9a0307c983865e1f972a210cde0a4b450905c371595d12166a3e608dc6a2cb044f91be38cc5a4d08b66131f9644d068ff1d5c1a64e3719e1e08d5572c09468062b350bb3a99aa4f31c6a031b50c3725928129cbbb28116d15c7845408fc06521492422a6d715839479483d642b96489159b92e9d2e0a274dd4e4b25c11f9105e4506859c75bcb0b44950a947e430134e96113c8b80a2d1f8371c66521492c86330b0620d293b8291da18455c4a019175)
(br 162
(br 139
(k 8 16 0x5db2cd609645d204ba35170d4764616a0482920a175cf4a791a9649414a6bd10a8b9364602c1f2598f050da012907929e9cea51eb35825905c463105c468320d99121d20c86c12cd082cec2935d582ab8021705e9594171d8ee7a07b2c2e078be40f5bd702e6ac16c8351765014f45d9185d5d0c23a5086a547e8a4bf8ee2b2ac8e5a1889fe8335414ca2b3b9fd5c7c14955b63e03ec7a59a51d91a21964ab5738b5c7c76f607c3c76a202e6a2c8ed5c17791e85e9212443354691bd8023d358bd34a410e8ca476ba530509fea56505a1765c18bc5932988f265659d8ca3d0b965821e1f2501e90d6c3fa2af0d45c3cba12a6dee76cb107769b537f11)
(k 9 17 0xe746a247ff7980a5ff12fe635170b04cc20d42c777f572d33512812b8d47a777502c5d045045c20c154a82773f9689fd449ea583d0b3a8168d35090820f91a86a3a7e04ffa688d053a2e0b9ec24eaca0b451172c859fc41e89448a13608177905d04763a149686a1f1503a492280a94456387a16b6af7f0d42e1b9d9ddd4348109924a11d1acca310762e1f0b088a82eea0b874ac251c1a99a591ab0868b611869f82608e7426965a119cc7e4d9a82fa6814d3cc025916861329247f4b171846a5606c493fc328d45d120ff32c46751347225e60e91404d63714a6e8939d381fdb7c6a2e1f11a342455545095434a22e9247e2e2bcec7a777f05c290e84c35d4a704c6e6085ca44f2b0082f421a0a3a8351d3a8682e7e102021aba0a24507f8689a38ea110791f63f1f08d3501e234e2e1f1b8e6009a83a814953868a83a47d8fc359b8a2960a3b8dc54df1d83c8e1d25889882e9b804a42952958baad4e8fec2a101fe9d2ecac8c2ba74b2d25))
(br 150
(k 7 15 0x1ba94146a34c49829b731248615092733083e7541538855498d2c859fcb9354c45e03d9c462f02858ba490589c6afe7a05259053f9e8b61f17f5aa510b23b7b028bc2c2f57bf85e0973117910c3f590bd443a2d0a85a1abb81e17578ec444efeca53964ba1520f54760f85827235dbf846171eb2d281828ae979042f49398175d1392514cc1e964febb2d4b)
(br 90
(k 8 16 0x1685ca25081803293307b430980868666a0c4d25d38998ae1a0939002554eb045c62470022e12032c81a2d3d81408c0d13829b332700a02096880cf633710ccd42c0b21a5a3f048f94e0d051985d20a58963a07fdca278b79c1be50b56133905d9414209685c3a660323006921e39c2d509c9941993f442ee7552301250bfa23466525084e06337132828e717fd960a098c4cc064e834120301002056ca9cbb3a034d6020377fc69281f2051a464a029564125710141a127277a5)
(br 158
(k 7 16 0x29991c250147aaa120aa11428aab8d45c05079ec6a528a8429c955af1ac1154021e77250d41e130f81e2725470d0351d3641e4a238d554369c8501b0a9b051a9d4004a4ca0b172582e1a008cc14f4171a8cc3d34c1468153643138d408c44920a293d3b8f68d0b8bf11250f0f8182e350296811031c8745acb0252281948e4bf468d556130f00c467a170b67)
(k 9 20 0x2e0b01f6fe2345c3f12c5e155fc20280402aa8447e4700848053af08eada1a449240206520892c026d46eb8db1487c7e2a08233e7110300b3822332587c558455c9633393f8043c29c14a79d1f91c02deb32e8d1050eb5c4c0602874eacb2746e1a0283a12333f01fe7f4681b6d28107449ff52b655602989285c0b4624a0ff4ebcccca41780878752507fb40924ba4a572aa3dbd060745c3c008540a4a0fc304a0a1287d58688301088aa4d1789a552baae6ca42d1994e0a7f528bdb24a060b834492042fb2aa1bc14fe4493d548ea51502a674785a940a3a1fd5c57252a8fc040b99c1e02474d0ae6fa866d4a5219c0382d9529281849e8571b8150b093a9c80c1ecf22943d11d99c6616c3f790fc5b0b2ff8cd0c72069dbf872431f0cc16ec290b4061f0b3ac68f4d41d8a92cb200f571709168351c3b1cc76558d05cf4460600c3ccc238e94e17d8e454068a92c5233018f8040e85f6ee3672c724693a8d5716948bb441cb382a148742fb248187a142cf49409914de2a8bef2c130b8f4721f0f08e010f6c8348ceefe0934e4a128c52c7941b44bf34927543167d58184916844cb69038f052720c2275129e25113828742495cba029aa70051c1e89c148e620941fd4e84b4e4d293f9dcb41505c7e3512a8924370a8e81f8a929ec6a1f670d4248a9d4023f34949dc15008d59cf42417452224a012189c00929d82f4193c4e13fc4a0fc94b2673fe0858db14afc447d0406a4ff0bbb128550f8cdfecc4ef21e03c946a171240217673d0365)))))))

private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000010000100008004000100000000000000000000001, 0x4110001104455d5548045400001000000000000000000) :=
(br 158
(k 9 18 0x998e14d10b9d4061602874014042aab0d0efa58d6084c29d4e4089d41a76f16b9862304812d95684d942e8d384398382a07268e6798d096d01c5ce420cc88c2f4c90594699cc2ff6f004cb52428bcf6072389876804270adea9810656d7531391f2902e792a83974070284c34d7148720532875e4ba966b80e15d52a42ad722a7814452eb28472911c0a656f5b0b9b8ba22162a47c160445a1ddf37840a2aaca4721605829a55c1682d1556056305215452ad384b3ca78340d0b0e8144c4506aac26764e36068a49e690b58c0d34942f2ae3195d94835285f02ba4681407f9055aca03532098d270994117824f28d9b234519407069ec525d1985826f468c72461b13994b40147fb14807448c36008024772c134a385202c9d4a3a0481d3c5b228043a63279bcb47c4c2d1393c06ab84c2d258154209a332808cc2847fe46650d89c5a1980a9d1c39a64f2a73907ab11a1a412b8ccf20293c164eaa5600c2b1a0a839698257e33634182f924a2496225d0116c9e2652329ac262719474ac0ea9c92aa131982206161e00e9615b783a1523450782e9687492566d378980e330880c1320969394e131e5b24eaa158376546a285a5b09e5b2d29132a81e0b52e264707812071a09ec8da0345271f67)
(br 84
(k 8 13 0xb9b454110304cf29625806738391c3c2e4e41c06f25d05c0e45018ab281e1e81a963a13f6bf1441c3a3f0f11270f41f973968258480cde1ed700becf127d80ac87a545ad72b0062b0f2901e3a111680cba048cc062d9ac044b2d1cc120e561c803010f29650da7ad9816e317d96639148922901158d95e0b158a40c3c5a0743c56290fc3632bc6541c39470ad7ed903ef271f)
(br 90
(k 9 16 0x2943542794695c120f02457f92c4731b786912f211c4d02361b2921a7b0e41fa16c5e96075b5426f4a762a8248d8920d9828050d4c80497f70bde3e0695cc63b04a383f0906d08ae1d01412f2304366554d30be4ba1d28878081e06028a49ea505a84ba0333169426796479093b08e0fe84c1e96031d012765186c1206c3d06063e021caccb469acce4398f878721b64bc872120eca2a91d66248b40a0950f06a48e8b40a36169934c5e04ab80917d8929e0d8822f104378e1ea2290101ccc2641a021d39473240c6559968f85ac900e1a3e3b4c9331b4a4e6c93f22d2e814a707838922d077661b369ac160a0f05a0b5b07370baa13b519b41cbc43d2a68bc43fd248a4a14f0749f2ab63e6b01005862d00349038e8b42c0a4e016c9328ddc277a21b227cd6d11acc7c0dcba591)
(br 162
(k 9 19 0xb5db9597925384cba069772e5416dbf660bda02a753284496620102a0df16cddb697fe37e8f85c7384d2b9ab303a2d0ae6815667f4902651953f8fe1330a38621d074b01c2d89cc552549fd848a921681359ad8289ca33284ead16b6acc1c492e8a94b2cdc1fd8c1d492b6a14f31945751432baa54fe50eb8dac35203b2e652ed49ce125b58cba8a3e83010da2a1b73416f218aea0c446c113285fab3029b20302406ca01394966d0e8da0ae10140203652ec2f448c310a49211650184b0514444c26d2484e490e84497b21636194bfd6d01a3a0500907f854baca023282c9c6337054165d111b7f1b4060e84b7b09a4845fc4b0b2ec8e1f944441d3f8091832bb5fc6f265c0506c0a8d14808162902a34dc15239fc024e13a5c1613a9cba373fa51739c9201aea046e0288da25d11024927384c1cba16ea2a91cea11cb3b03f03ec3ced8c927f9e89f45e21b1ad9a1b17afd4405b286c2fbf148f9e672978fdfc473fc481888dc961b6c6492703f468b287bd10bad8a3c6324ec9d8474a898c2ea7b7ebc6327826e65d294182629096529228b1976a47c04e50f95455490c163359d9524f0e8f808925d3713f2631fa9c62222a098721f491f83a961c8734ecb8f808263f00c7eb9016504c0b1f3f9b8b244a4836c63f0366fcd59e4aa5b00d725551a711070f)
(br 146
(k 9 17 0x2642ae70ffe54134a93c5a522b98c00c6217298d55ef0dea9e9046bd0a008450bde01b0a99390e85ac945cb0621397518de4509c2948f82a552288a228fc932a01c284ca40a9f914450fc541a53de161443fd074c352021442ff27c285462a9491cc1503a88c3854f6f0023f3903ecdb07eb61f96ee6da17289cc280e6fd82fb1cd49458444248080203110245405422977301099c948110e87e12511784c1c091f8e4a20d15024261d470171131854a4ab0bed240c2c3c4184614c200c6c4da345412ee71bb6bf2c818784b87a048a370a355cc0a473912e072a167a2bfc630682c3e3d390ae82090882eded7cb3286f07dca3f9144aaf25596e370021b9ae6730a334e5675e28826162581c0047cabd366dec20084cc90dcb9e87bf8391701a9203824aa3f15154d751111b39d9ac905c414baa846cc55058021304a486d20aa99416de2fcb6510f34888dbf9d8348bb45070a95a5)
(k 9 19 0xde8d0892c7285c5e2042fcbcf4ad70d80cec75018040305bd55284614160a02f2e8912d303ff2c8f4149e632b80c05208086802053a85c0484c7fe363d79ef35c37eb8436753b0f8ea631d55c01b7d4a3d0882b5c3fa2f185b308a3f3a9b844632480912189043eae63ef10a031b1d85ecc54a440a0c34ba154a83a8147e330ab6858813a942052b8691212de069760e146c750c4261d3aa88ba66429d4043706ebf905448a22923ba8afdab1f87e2a04d025d85010d2941629088547e05e14041300a3849d8cb3782c6fd853a8990fc2b5c6c7afe722b45746e481b2a19b24332589aab0d64ca8ffca5ce05bface8c151f87a3f20a3546066f198821319a580912412020a8cc06808cc2a16c7e12db0a0fd3905c1a4f04b442b8042454a407f77925233031f00d126d1bce5fc3c17014093b208963c8542483da111b2b5a634c5fb029046da4051d8091b31025d454f31d805663a91c260103ecb0de42581c6e64a4568d88c050f44602475d01782804a46da423790a44732239a408804fc9e37151cc463d03fd7f207303fdd4265237665cbc8495a3f398527f56cc9e41ce40380aea450b17eea0b85826018ab9cd32a03854eaabcd5994d1872030a8070b4cd683c9c8a4b60e2603601d307730061615410f65))))))

private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000000000100008004000100000000000000000000001, 0x4110101104455d5548045400001000000000000000000) :=
(br 84
(k 7 14 0x184ba1c802073685f26fb0f1480637fa98e23b14806020894c66ad1d9c43a0fb78bd82b13178e67e030e4ba823b05406e39a018e2976699a71397b3d1040e0cd0e460fd88e0fdbd80a85ea038b54c3781ca60748ca6f6290f6bbd59be2b217)
(br 166
(br 100
(k 7 13 0x1737833030b862a9610b00446530184b2a48a310b0f8d94dec63378dc1b029e94c1705c0d4b92391501446173329304c91b324729b532c86139993b0c11750f9a9a051b00a819fc459501254441f3f9ed0c6db4030150190db42e3639290581403013b91)
(br 176
(k 7 12 0x1981d8295cc9182913838ac2d4c87e9416a6258cc7ee56484f291387e561d04e3f03258968e332300e29138891fe322439cc82911f9bd4c7c3c2b00e031100d3c11473786657488de2b49010a60e03a691f6c3c5a0984b01808010343238a4911490c3e01938881fb070f244663b537b1b)
(br 76
(k 6 15 0x70ffd2202a5253234c8ac29918ffcece20750629230aa3f2e94a1c86272ffb6bdc4dc882d0a71172444efe324de2a911c8b5663302a54f42b1f)
(br 133
(k 8 14 0x31589c392b8f8e63f07ef3576170669d13e983f52b75c806270dc8bf81ff1761634c1f9cd5dc8bff3827050c2b902c8836e63a1a6e6367f6389c4c69c88cc6f95d82f033989dfc3c3903e6c5de434d7eae3f00b4f823600837a6294d8b8173789c6dcccd0085c011f90dfc0c540f178e4f6172544e0f89ecc140e42c0636177f19216014ac06c74510d2213b9bb4da987615aac5593ca9c472171d83b699589dcc6c1c9da9946393889ecc1b298731fb24ae971b07eca605277f99)
(k 9 19 0xac4e432d8f41f90b9225b13bf8ba5a0da741b3d1d8ba4883cd282274e8467a02cca88ae079a532823d0b4af3a9a16c9211b0859fc4ef602139445a098ec7a692e828a6fe09cb4020fcb9837ae543060245214b405271733174662e9a40414808ccb4a6058821b170f1105cd2053c82d8087814f23fa846e4729a64f29f94911c532d132b4ff4e03fd3253571d1fc6389c5a997f010aee601fe532d5b8999aa827050e9420b1308c1e15ab568711e85ab4832ea74ae51050b456e641924c66113a7644042452de636573ccd6570b58454f355ab4cd561c3f0fe6b6109a389a33c7a9d514380bc87f029d81b3b3fa4448bf814362907cafc72245fc0a1b14dda6c7a2e6d8e4c454d25309004092b81fead299744607b3583a29a0c44402a2668c6022a008bc46bb16a8ccc0bc3c62048042a5d917b3d03c5d8794c7c5cad03ec571984486362303f7760db041788857242e7a0da980f0b8aafc34c5f2490f27915060215c823f3cc360ff7242c3c4401668ec36ba0583dd29b531240f010047e2f1102c02438315a02115d3d06ca6152d9103c1215249e457a7e42a83b303e6c46530045a5324802d37399277f03)))))
(br 100
(k 8 14 0x963d3905836b252a7f1d8d858e4672e134aa594c948e68c99002a2c3e4fe839cc282e6d4c27a94a476ad2c80737004aa031e8d85b2c1fa2c0636a5218520188c2c872b461b82d2a3f81c0d03964552381cdcfe1676cb1ecd81a411fbcd1206f3566448f47e0f46c760d4d0108a3b4a808622d4357030dfd51cca241f0d80838360180ff0a8d87c2e52220680e76953f82a45569e87e011e915e5565e440590a1d858de68660b9482ed13b134a60b3cab59a02c14ed972336648e4661e83b1be4175fb1ca41ce41169a022a148ec0153634e5e42c2d85c7616aa3631c6d1206c7a024307a7b291dcc8151b790305406aa0c701c6915e532360e05919771)
(br 162
(k 9 15 0x21965361e89c291387e6e5c110fa5416059da887aa321a6d963b7f12c3b23138ae713189e5d4651959021da48b279030680341d1aee182583443cf089ff416762f10c4e8afe8e25aac8a3f14611438fd5c0ca300fb1f993c8ae414b9442e894b1761c01a4946ba9b1bf2974144868081bcd092118f14cb9ea682fc9cc5524d9d8a2a10fa04168606009254a7f1d90c012286a38a8561b0a8bfba7318522b0da492ef218902264cace9c0b433185182d0f8e475b02cad2489178ada2c9a53705ed1058ae940d855338e47490c45aa52384c9243a69b83b5987cff321b06c2d0c29112271d1487626872eae23aad6609acd36f2961164e830998c1a9d44856633fc70ec5600d5c27037e21a24813f4d010700200d095a07fb1c4fc92d4a139710646e709ada4a9c3409c061f0bc6d1a98e6019cd3f20f9cc362b13cd11c0e0ac4e8e01137901c2754a491a3ba71555)
(k 9 19 0x573c9cd139a850e695598389201155500e61aac170116a490d5d6e0607f24b09925545a20cb8e5fc19a1f290a83843159bc071a5a05566518d5580abadefc6636590967f0acc89ca306d2e3b0103093b25cf1a362aaa0988d3b3f8083f62251caa39a34d14656790a8eccc03f62ba3513470b322ba24b308d18d9fc76064615592170586c39156ccff32156cd8e7f570701810f05330a0b3fd685ab731e64e4cc0a635672a7f270b9c716a648f7f2709cae0dd430a03284076613bfcc83932148ac070a89f332ad325467f00c762b235697fe15542a8b4b21785ade5ff852fe8c56a66cc76552088cacc73933007de9976a54da39118f82e6d4c3d996856121aa8b472034555960737321b850a94a3c9902e4eed3da0dfc7214854de59418c90b09f2c0b8f7f02e2a3c8540ece5c8c0fe2303271cc282d4cf41981c86214e447c2561b47801619180c0e2155e16368f8d1381d00213298cc1e946587c008392d867b85391182337f99a19586c070d8cc9e64c91046e0664e06a6458ec722a79230ac008683353a368b248c2fb0bd690253748331388c1fb2b09c5316ec9c81a23010ffa870a17d857a20f70ad12b8d999b0760ac07c9992700101aec3ec3851381cac09619ca180e01a0e5d0aa68ece456032a89c2c6f34458a82d5a991c8834d4ce69e83d01585271e84eed0b490729a429db7816220e4f69a0e44eb61f0707ebc1cc287d5f961b41d327b3b431b9771)))))

private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000000000100008004000010010000000000000000001, 0x110000104455d5548045500000000000000000000000) :=
(br 150
(k 9 17 0xb70185cc619169a4c7092b4121ecc205af212b4120205f0b5a4b13a1ccc25d6aace8735684212416701a1772f78136136d7b783099ebc84023369032da4106a4cce492b37015c6430090a9859c0b5e6e4905f2bee144f3abb084aa071c89cdc642700ff0c8757f667a2d0cab5f060be16040e9b82d97ff14060b60a5ff33aaa495bb803b199e0c832b484fa731d19c5d266915f765f4990e01088e80e2612348bc0a49a3e0426498ea484f93e8fa174996954433a028923a579244caf2495ddd026e37a0cba1107422a1492b4d0c706611e83a05691a464de138632742e5bdc1bc2a04b642ee099240a2112432136d0925ff16885dcba5601c4e7d131184f94116f34be10a84259d3c02c61f8c1a4227af7783026df0559a64ee9329cba194f2dc06b34c9dd269257224885ec313a441c6648b28c9053b97d5e2080a1a56274880a2eaa00e03d1029f644052ba104ca2638ae441a068511d0ba19e4319bcd23a6e0a029980a06422d924a28f0864444af673b)
(k 9 19 0x110860487197b5689903b5ecb877b56898a77d1389e6b13b0ab5048707406fa50d19855a0c908481304a060d4cbdec9b4055689f21060a8e116d0242daa8451e0a1730bec287b19068123a0ae3a1a0bd082812572e8bc2f0492985360642024d509886ec41610bec939d85a02494be37c2803b31187b0aec8b59cee133344a1730c2b2be8c277098c2771d03a2d85066bcdc119855ecb0501812ced60772c72098245ece9e420293c10413b24a57d85c4ca380d7d9c170c882096b0548f3a4f6f2bc4f0c875dcf657b08e5a49c610e842d201848be03267a1684506a10c834ad0319cee1904c06690280a1a764236832ee1682823a495c82ee6703069381d09a9cba4ae510a4a655888e2116a84df2486a4db41481179b40ad7012265d4f57bd94250a0434bb460776d02bd0c934ad4904fb2ad2bd46ad5f4cce95ead02904126e6b8f232b0c211d94fa0bc0afa2e99af2bc860c4e17f8c205eca97049848c2e996580d050484dea43a22484fd68f19843287f4424d2f03a83b3108280e99132cd3229cd62ecb3da66bd063c2798cb60a09193a2991940842050c8344db4589b4242625273b011c7433335f9602ff2d869b4ed520e81943b18345a260384d790bba4cdf2ff48f913ed8acd4ab2c25a34c996f715f2411ac923e9ec0b765d032bcd6d90d2311c06b3998f175424f35892cf408b43a0669894a71d40a6c07133f04cfa050d6d04cda815482609479b902221901a0a2f5d2109e0d2d8339e8121772b91))

private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000040000100008004000010000000000000000000001, 0x110110144455d5548045500010000000000000000000) :=
(br 56
(k 9 17 0x35425303c264b06826df0693c870197514060c4733c1a023d83c1a6e4303c0c741546a363f0fe856c0e1243ab60e95c922f87030adac640931834532e92c1e83104a6322f9104120f6b0e8b8a605da6a6231a8d98c410f1f906178781ef20bae8743b03f6c411adf8c819061d0ff2320e03d343a414711016116321c3b43248dc748a0dadcc550818b62e322a5094c3725c083404d0c3c1a3a228d4162a4382e062f039143a220881c2a175e206430b8584c5e3242228c92084f149365518420909985a2cd350f7521c5312c16f344dda6807c8d584267e1a8686984835340d02c5c6aaa2b876163521150758e2b0afb013c95c862e21258351c0f14cba0f1119acae71a924ba021a8dfa5d85c16218f07bc86a0b0781e5d1121ab8822877daa0b3349fada249547e410e878165096c8596d58f19037d)
(br 100
(k 8 14 0xd84410adb9a245b16c0512190d0b82206844840c1ff88e535b109aa0129c3819d110818760f133452e7d09a08551097e0e730b80f132e0bbe8480780c6ded2a1600d9af626c0ce6230b8d9aa18111bada2cee350dd168e550fd12771a88b1b3b87e893ba68d4990d8646b7e0e2243ceeab2e07a646afa0c95c2ff549dc0f14431dd046a238b602c2498b85b3b1901f9249d9dd620646a761f170821d248ab98481a80df8b426808ee5ac30e3b802c2430f07c1649124129e4501ea96338c745a8606c3e1e1ff8b703f524ec8a7702a490f8756c2e6a5f8b61c640f110365)
(br 178
(k 9 18 0x1587432133f3b832968700aa1298ee4c079a9048c7b62958d10b90c2d8a4f509f8688617a5a1cd101fe8b418c5db459155c834b2ead868299056c3445872d0b446c506c481a419903a6a133f4d0da0b2da2c2e8622cba178348aae192841af286391520d8a7713cac325a4203c44778340857a3c3c762e0ecee0b7b47c08174d9a905150c99c518b022d2285c0178c3f0253855145a034ec750cf104b54391d83c9b421dae88841b31d8742d439ac5c2d0ffb548a92ae017b63a2d02eec8b96d0f066b2788c1745010ac21c78ba4c7195c926b0b17879060fa12e88b280d04ab88a02e6a5fb66d0b158e021a8012335c08bc2b450e88bc89e6b0241a2322bc8e6f365334791d108438f07889d85a017708d32350d7cc35873c9b68a89490a6770ac22da1f914224ff4ffae8ee35068bb7707844110920a0d0c21e6e290e0ad279a0f169de6d06caae32060b44c2ec51a89a534d8d44d11968267e0923b1ba989742b61a0210c742e248d42e3b0c9dc241916b14cb0e2a3455e8127902928606aac120b88c04833582e350f5082445940088a2221357901a09653c8841aae416c5db16a2524640d548b1c87e0d4c84d978e4783c5c06884ac1ebb0ba5826452581e4bd909683018b49e0243124ee432e8d5156c1dd1405ad94158766b810784c040d6f80c75e44324802b66b04d2c171096c255c15402b61a6e118045e450a8b4760bc6a09030aa6857030aa082e431d1147)
(br 46
(k 8 14 0x2d80cee1310c851238c92061fc8dcb601a90a9070a9b92c10bb82c086b050d165031852c73011d0ba0d299dd0e5b0300cb6aec7061684c0e0ea04260a6f80d211d4083a6e03bd145be052da1ced07835523a6b40808960105a9c2f940a49580a21a4dbe051d194123503ff651aa98140ff2ec1801909843e1e35a4d021d369243e561bd30019087d943c361d0ad48010f2e81502470aa0889260d12562355b16cee068240e012b1798eb903f68222830306f1e1f3ba4c6a2e81968822a0eadc2a16d9e56830b0985703448ac1a122f2119)
(br 186
(k 8 14 0x77498591c131baac2e368ec447e05aac2e2f098c85c8284d2c5cc0a0c3a060fc0c0e32028bc441a86420142fc85f202212b0fc2b399045f203d390c743f2181e1b83110023f11358342580ad854640da741e4d0107c56050d1716c3fd2181f0f0d90444c7169ac3b07a1813fee436d30b20888b88306acc7e863a2b5e63f2e8d4042e80b560cae218687ed63206ca035a6ca2120c3510879dc068847422c2e68b0641f121da160525b28845c651061a8e774197)
(br 166
(k 9 19 0x2d85f287830fc1ae5041d885ed9b60eb60be41256871d01a07834ab7a1fe8edf88a0756c561a5a0087fa6b07fb42008353c0715c5e0d9dc5e15c98081cb4920340e422603436568e8a3b8151e4f078010f2980a4106ad82d53209269c45872b0140e60ce905cc752c8f174a6a9bd0a81a02490d4a605b0e1fe959091c4c0d3183f23f0fc5f21f84b0d1f83d6c7c132101a152adf8b48c5e8056ce6360b6f49615871d37016931d06e0c6325836351d0f11f064707ae8542e91c1e07830fc76551d0a83f444130450e02038bd6f2606e470e412d0687e1576c41bf0d438422a884ee3f0915258b56c64478d8ae49c7119c6a90ff4c60f0ec460c068fc04422d19431141da1844241e124ed52830280e865060f96d858b4568f5b17436b30b43e6b0882d040a9d4b03a190d904a65703a466a76a906d1e2fe96d14612b3597e0c95aa42a2212020b424edadafc054b07f4219090102455541e42a76a2b707e4561d2748a2120a581fe9248693478ad6c351c5c83278d46b22b182e4535ae8ba450b98ef4922e834b42f76c030634d8cba0be4162a45171e43cefa1c160f3bed8e8a75306906ba5a866fa4c7b2b058bd064785cd39b4307e6b0e86ce703e5cb92167297afc3c1583c5c3abf79177065de490d7444170b68a538e85a2e87430ff2f3039044400ddb0d755c39ae74c46c7174926f8e8556c57005259eb76b36caec7873cc5eb963888e687088ad1aa1a1c8ab76306972ba08a1d5efc5d2d1903)
(k 8 17 0x26cb61708836aa8b82a99119041b1211c5c6c837b973b4a82c1d2282ddc1b3b92af73dc981a07afcb22c174656a8d4c0300e052358c0a5c4d81afc26d50a8b514031700f23032982b120d1d1025d1d8548c1e0a8245c05299dc1f120385e2cdc08e1c0d16178a96c5a320063fd0bc640a152e94d5c530383c126e4daec059779110b532790145a1d572b4bf2d4ca6c8eba134b21)))))))

private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000000004100008004000010000000000000000000001, 0x110400104455d5548045500010000000000000000000) :=
(br 87
(k 8 15 0xdb4383ceede110de2a2d239ada60046cee033b4eab8030e45e152a8f229dc01338b4666981b9801252a8cc1e1500b0883e4641a0682025672d808546c252400c3c42091d0825a01108251584012380d01370281e05491687e4b1991c095107e45a054f4e89803049cd5c1b037b24a110591c870502cee4702844545a08202450be98140d24010183c4f7183d3a3ac201a0205169b80221168153d3a267a020d7b3824360565010670ba4a64bfa605031544c098174d3a6b3353)
(br 107
(k 8 17 0x31aa4de87108b48e046e60e474504a23070788401478112dc63d37828053791c748a30c75564702eabc94c873bb543a2d192ac0243112371b4b05f904839bc021e0281c8a7707825e40243ddc5a320285a967a0481d4d3c2ad986e89418c71fcb199c672783f251ab01e1fd0906ed71b1183d8764128794ddc1f894ce21196b83237bd298581b85b659419d94a6367d5506c7e3925012cc0cd592cda0065da64161d904a1e537703e67193c9865120e98599843070ea39d94eb72883f209168344b12e2d2544839540a337301a1b0119a080925198b48e9e0dadc078f8143acf378102c254386c16ceb7068b46d37190cf048646ca60e0513ca65a1294c761a118251d15240d10803994361abe3d12875cc0a419d)
(k 9 17 0x4e808dcd622c0422815b8183f1681fa6e6b0440c14895b8346fdb0360221238a70a07d33b82a6e121b93d3a0ee3e110583e4d6062d14c11030510821971e436002becaa60cb9e5c2cee109b83c7a41a046e010c9dc1e0540a427a07a3a7848bf04d1a1476731c81103058020302a086e1236019ac0a093d256318ca6151e42a6329a7846b12f9dc470392cefa620c1ec69e0a9b84806829da7037320181dcc2d4785dbc5b8cc8b3225408dfa0b47d48a21e6af3cac4e8686cc725029a65c8f4ae25228081532060289922808740ccc065e6456b030288822814041f2b92baa8010c8181455047d1543bdb3b8a81e0b0292e048a0a868810881f2062898c9637655307fb278181c8a3203c484a484599479bc2a1d0addcab830040613c770d4c008f45a4f0d029546603076d327808144f0335c18ab021686c6b030a8881d010040c964199867531286cb40a8a8200e0403008e8dc1fac436253b1514de4150d0041a0dc7e013bd982d923d20dac3767250f0961)))

private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000000040100008004000010000000000000000000001, 0x110400144455d5548045500010000000000000000000) :=
(br 86
(k 9 16 0x5b02cb68b40bb80613028d845030bc780f0b0f915968f0842a551540a921f0171e0f3524c6a81204841d6c048d5be246d05dbc0213078cce6411ac58e61681d0316890ebb9b86d450240a83894581d41a05123745d3bb841bb8827def933a50642108492a0ab69e0143646ad05c2c7202c6faa4901c463d045d212355b0f0840f4784c2c0a448e91e75356f16c2e03c04066a7b02be8163502c3e4c05124b41b02c740c179a8145d141093d5f960b18d021f279790493659f4d4270640914820903d062496b9926051b68a05c0be8c65d32cd60c0cb906c480a03009762ddd34204bdaa132107ec0d0480c82f61144fd6d08822136681348fd4dfa08b6bec28060eb686c5d06824c69a4f18c3a6e13210505e05210843ff328184d1b8348625dc772ed826d0fc28141734caf03fd340df4d4ec258244b04814df22f90caa30583d38fb0e318541205210347e171a88a8324a6954a2204cfb248495454091a9dc3510858391e7501cbc82212d5b17c41d1c982c170a81302b685a4d540d43a6c48ba35399041e1f50e02750788534213e9dc0ade338b9d)
(br 156
(k 9 18 0x3c859a818b48224de572f301f20536a64439ab29fe48202024f241328d40c44962085e092145b788ff07a6cfa390c212ad1686f56c79dc14268b213705c1a16e12731a87812f2871b6120d00b581a4839350281d3ab78b4324b2115a727d0bfa854190ad232060692e2d3c0d3a81a8259c2d6d3237abd1e0f1701e16351185c350485d9e4e746480a6303cce92571a8585f32858e74c75136cd35275241f2438355c8b137d15cc6131ab4cb4048f01a0c2297a0cce69002577d09872050e1f4d45e0621791a2a1e3248b6852892404421e225e834c3399a673091a83407cc43b39dc0f30b36bc0984835f472168dcfa6b05c0a12048690b7a690e73098ae410989a6a1dc349ae6021a9cc423708c2e339dc2c421a2a26b1c320d538df20814d2fa029042d24e61aa781aa805b0cbc5c412b71d7203fd34e61c8853c0c961cc0d0e138b33)
(br 216
(k 8 17 0x159b8657ef33c80a130debce41b0b89fb213a866ef398bec110a69621b790357273199bf38d601ee4dc66324bf72f3375a137725e0843572273219815044d1c8cc0701813ce33a301213448b5342b09dc86403d19b81fb3584cceb4150c832de3f0186e03090b406d20ca2496229bcb44c84ebae0ba026f19d181903919b9064b21dce74d629ca386731e623750ba3c56926b4d04256034185cea379d42e47ce80ef897c04ea6e36a49ac2c158380406a112c9a49019ac56370b7709054d637048122ff8322b0ec9808cc2ea681b48467701c3b914ddbe9d2d28958981a370ba749a024ac8c3727df8cc198468c16a72681a0872008e537e2b33b812be257c5dec1230920719958845c14030484c1b853b65)
(br 112
(k 7 12 0x493082cdf1e04e3c5f1b23c160e332b044de42950ac61379082ddc210b80b07490375e95479dd32020de1c2e666ff10acee69098020ea49b89217332749f062f8e4840b02fc6851586e9e71a48ea0c09416f084369b05612ca3911c5)
(br 178
(k 8 14 0x1a808370d34cd64b0ace67e42926b63484d0a561a1d92c1a2e02ca0bc4b4f359685e730a9c9087e3516c54ad2095c6a5a10a2c578a0d45ce64283a178f3b86a1d94729a064121117b290422c1af58a0f4081535194f06a0b2f97404227608aca16550e43990413b66b2eb286a9b17bc88a686541048b46a1045acaad1782512d62b4ee69194f05c39010ea68be4d994e6221d794903042552d329870e41134d63593f28211524ba87690333)
(br 166
(k 9 20 0x19d437cc186e4b17046171b478ad77861b8de1e8f088ed0639aec66030385c8c2b1d86ce68a1663aec168640ce68aee00c5a1107f49a0f9b920d7e756096215009d7340199cad0e8f0a806ec006fcdc3e2e008fc63419154407b743924e525863229bc04429a0312d2476371d184cee91d885d417a778c927886d9cd621d84926e3b150b08542852f9b6b15f92ce616ee1203fab12b1c89a01c1854e91dbb176560f4cb045c8f74a55823b338bb8f35924760f9ac92cede0f00576061b80d54661609e4d01c7538cddd04210dc3f0afa65d58e69c8853abb1d858065b1585c965e23ec3f398080c0315a4d242417338030f478ecce16058df6ee82d21da65760046616e64e8dc0e4386e09070dc059c02dbf2023353a8877349b93cb4ac4c1b3a8da3b1f013f57d82b646b11c89ad30be9a220601aa8bb23070b1d5069d1d81a0307a8d34d34e8c83e3b1128c726e1d86c1e190e40c1e4c0f5886c6f0dd787c7636caa030f0886c77262e34c9a5f1d8883a3936c72922a8b44c2f510dc9a3b11072b35)
(k 8 15 0x568d9dc6a00cd466be0df25be3144ae870919cde2604454065096b485a5b0e82406ee425c86e19019a8cc427320817afbbb7cc739848062d0ab4cdc985c83d68e4131c9a80c072f04ca3269782484ac21199d4213a839b9f0486745f5682ede05cd405378c3c818cc35016b1dcd10b8e536be9204c7e721a884121a88401a6849fec72bf5e1605c0466289540919a68184d2a84c66cf46c91ca6c3792c1c112d01857070192c245f1c8bc062d96b4912193a899082633058150f059021901836167642758500d6ec51695417ad914da460fd8d41622b2c760f213a86a10a89d48273260380f059b68c8c03352b46a261c87cc20bc1c5b0a01af8a22d13212bd7)))))))

private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000000000100008004000050000000000000000000001, 0x4110400544455d5548045500010000000000000000000) :=
(br 56
(k 9 22 0x1039555a4707fd51838cc110e84c1a03e4ae8e726a0450a005ac0c12320dcae091b368371a8380c2da21a08ae9293a3f0d81c0d8081f141a86c1af107019ac3b01804d66fd4280e019501af69d83832066b7b0fc494e8ec1f9c2c670fc3c366d8b60c9cbd83c1c2b808740c7c411f8d43a01c6c820d80e9a74d61181cdd54db28a141e35bca1c6b41104bb6e0700819078ecd2061d1b81cfc440904cde1a1f86c1232110640c116394646ad012505c2f91a61ce7078f8238543aa8d2d60e83a325d34889986a0dd68241b1788203230480806092e8884b13178241c0f2eaba3b2806e7899bc1e090890ad50993c64112f012d6191795c0c07078bc96110186f6a898bc64ba15c266f1d69330bc8a0d3793c0906ab474068e421ab3c374e89b7cdb6f93c19ef93cd40f9acd55c64414a84527ca9444d745e10fda369300cda0643552366b21692d)
(br 46
(k 8 18 0x140e078b88e3a0741f3a06db277248733aa2a934a682ff4f358088e2d002b6bd11d3c74dc494e8dc8303a92776f9be6144b41b586a498733125069d5983384cdd0e1bc161034163093cd60b1baf28c571b41c286d208343609611a8fb789d490f9ac9e772747e249a8241c873315c49359a8245e6903190048e071781409038750e191f9b9be69048ce93196b0f81b2081c185a34a88ba7e010e81605834d110ce2613c4c135499c6c1c9dc74def4131826aaf099683e4f098e8c81d675480e1a4c82b78d68b0c8325e61028d6d20faa4ce0f5d1121)
(br 166
(br 16
(k 7 14 0x24422084d6ee9f7ad07445374d89fa930513706176104ff2f884dc2c134185c32ed3515c9201c0ade428081605490d03445a1793650620925aa13010bae84fd368da09e7190dc5d330cc06ef108cbb4d48c0d1ae0c2e611dcd4690685fdce43cc799c30a57dcce1f390cd980b27e8ad498f041018be42c7c34f4c991e93350f)
(k 9 16 0x36dda17074d46419fb4d426f20220e0101a6c640ff0fd80233a323c5fd29c0fb77b6abcd61a00cb45e4121c4d744eadf6432104dd3a2f01c0601e902d1cc8cf2e84c5ec20b1a82e4ca887dee191f84c9fa0ec3fb25f0ff8d92d9acb56e0c9b55e0eee0885c3a3599866b72b8fc6477d9a8185f90b9b4dfa722f4198ea0c226b2fc80227e99c5f2c2208825f907483d22fe88f800a49343aaf9208b61b1e039a4024107e025eda034d4024117a38d6410929a6b279782ed2061e1aadc25010491c0700894ec610581e760fb00413390888a0104c160fb494d03adb09bdc94010c8e45a7e43998454384d5e0e47119a9b81304a841ec23666c7216351f0940612a08928e351448a5a3dc1ec204c983ec3ed6034746d8b63d26af0f9a9a43be3cdc92438cc0219af0be44d7c6c00a09246a050dc025fd08801378455e6b675bc18660706802035d1a45eae559a8fc640d53898ce3b19e2f67af0f8b87b0ff47e2f098387e0d208085e130e9051c830ec449200904640c3c34c220fb47b0ba4452d9252611374a892090c8dc6f53898d47c9e5e86e32a70023f90cad8af93388bd882672fb26bc050240a5f93d82092adc427f9d92f83e6ad636265ecd21684c0a695f64906d6519a44941898747b35acc366a1f0e6fb))
(k 5 8 0x196706bb42c1783c166a0101c4d7c2ff3bdd32a305))))

private theorem closed0_33 : ClosedState 0 238 (0x200000000000000000000000100008004000010004000000000000000001, 0x4110400544455d5548045540010000000000000000000) :=
(br 78
(k 8 12 0x2685cbc0d0b9a96e47d85c170e8441417692642a0d29cc247ad02a081ff3d90c2e6a3610c433081ecab4651944a06820b874220a0badc0a61814ea1a2f1bfa62502819a9182f6aa18144185c14ba19284bfdc1becd4122f0aead0905cbd0c6e1e028bc2f079d41207414350cd5348bc6404bd9a40a1d111b21022c2d1065b43e72bbe488535128191b3382a1d0f87b28ad65c90bc2f1b0bcd2170f21d7)
(k 9 19 0x1146b279245e690e464651c884f58a26a2c8ae9430ba86690ad4bd8612142a8c0ac51a48b369150c11c533c643d08377f19150c844fb5191bde58323d09a870b239a800a1d1864240f4c2354d2f0d505d4a3209284d2a53dd407171b46400a1cb63f1bb7c74326f8660c756fa79a806150c801358192ea505943d91ba4720278cf6d54f4e81d09178c8320397824dc094ed49083a0c8740c1d8710a05a43ca303f6f67501675179a89e4d358f20135934940ce416c06af7b5f6481625393d003010f228095868c461e820db490b279a46e1e6a1a69d231e80cd61c51bd8f42420974c21ca8cdf6f63aa0c9637004643c0245c7e021c935be062d3d2f09eb661209ac1185874c30e689876c30e2ba82297578dc20f6cea6a11f6c028236ceab65e72038bc6a08c9f6f568819b68c1d76c8a57c93ed85ec6d949d27a54115ebdc1e192f1d42d8c84594d43483596f60f0921670750b8643c6d20c8a4f611d5ec32ceca2115a1e1e86c750b99ce59534253382e1d079923d07ba91b309c88d9d95041903a360f412845ae62169004839754886ca0b3201894ea5f1a8145b30b640a02cce4803390b0064b1d009d4e61fc8750c9b56cbc3587465a4251c8723d26819a8a21b8d5be3a694192d843c3ff86d019a9a4e4371785e093c83d340503c740903433d2177))

private theorem closed0_34 : ClosedState 0 238 (0x200000000000000000000000100008004000010000000000000000000001, 0x4110400544455d5548045540014000000000000000000) :=
(br 156
(k 9 18 0x14de351785e1e3d9bc6a0092e5e17834d43c5f7765036b6170730b8d92cdc008cdcc2f3ace2587feee0692c011bbcd353a1e1685e2ed605c3c0905cc24b370045b3ace03d0a2ed67707d83a9d06c1e9a47134360b998148e96773903ce6d158f482084c2e0f0d029c9286306c4a321d0b8d4e41ab39dc3b83efd4a203c5ece72e96b26819b62d018940091c3ace721785b22ed8484501eda245a6a2f45e060786825253404af8ca550296b942d44e484a0a9d43c0a733a16c241a2d2082a269561c1a8901224cc8e393702401004df0ab6830d45e5b36cdadf894a90e09738bc0307c83d952e2d0156509c91046a89396747815ac8c2c2d08822433bc18ab3708a280fc9b98c8f17418a74bad55b78ca17118ba2d07c86681088ba5a96032f01d6f2b8a82a21cea8115616b3182302a043a4315054ea1a0b96c3d3406123790c963373034ce0f3b85d08e5c470be584944716c4a2cdc4c1520cde40a58289605408dc5e030cb484c1d0a82a1d09a19d40619094f21)
(br 78
(br 56
(k 7 13 0x19217024350eb081b35032b494288182eca7b1caf9185e1b0545e1d5b01d1317826b42b120b0bc0a97f49a45d7397c2c5c378441c154084c9e36c2358e41e691ac441ae9a18bc0c840983c2e1f0c25b1782c2e0e0446c1e064672098241e2f03c746900c2444748d82c548400c84022246a4269649946c6fde76d85)
(k 9 20 0x335a755a60adc82030ffdb29b364f27537d8a29b6083c11369bef940e9a974aa415b8f5355ba3cdf7b64606c5ff2d808dc3211f64a970705e0557af8185e0bd9c0c105d5b41ff0f96c6ce513f5ea1b19c2227e9187dd21eaf3b815c832e5b351f8350f9d012746e8e0508202133a8152c0da0c22c20d4047eb6088642e3e6d0706422012685ed6067737db28820c82c6637ad11c220f3049fa173508e1d089aaf82e37e844141b11c220a03b7c2605088368e9735266b50c118bc6c1bad0bc2cf71301a2e47089d46fd13f4366a771d41f2d9b40c26174365853905c356f0c86e190d0bc0c2f34814447506aa45e0b4b0347904c34bade190bc2e1e6380e0b8a9a4ba0f06b78646c612da58c2223495cba63178d26307888183a833a85c225d1d4222a1905c5d349b9061aabc5da25b3a82dbc61110c8d8ee2f0b878352ee99ac690c83c440cdf6ca18c9603ad15cc6831e40c1d0185c6c14651b82aae124380c320b86c140d00a4603571b849a8ad07028241f6d130e46aee861783269179a84c0b4b07413178c83a6e16c2eaf19088d83c0584c5e3243bd4266e2d8dc2e110f0741719088d9bec96cace420f8bf217ec90e27eb9c0ada8f0bf27703504261e05c3fe3087a3c6c00979040cc104c0a171b21c9))
(br 72
(k 6 13 0x1f2d84977ae40c6e3f5b87c4c8df2b95daa4be5e0b098d614e42f87ec6f17c73355b448642f033921)
(br 154
(k 9 18 0x2e75048be849e8b034ba8ba900a0d6904d03528322861ed3d81f5d2c4b568d4160fa2cba9d3590e75059140a1d37198a9124f3a8c28a1a0dcea1ad206e3a7513059a5e5bc450dc8aba15204bc16090243937025ada44435ceab66a7b45837f3914d4f68b059963c64134584382ae9cc163501435b51e2f0480e5d0e8f88f6f02c122f0cada25520286826578b37034f2051e62c13190ece80a0d0486405048bdb53d0c872f832375b0e495160309edb07e502af070190e6b110ea8107370c8376307e5bcbc6f44a2c4c036905b12a6ab8224337090f17c7e0384432308d83f5c3184454ba1901a8c36ad07b28de190ba960d078675cca260f75ecb30eb99401d787b481d23068ae3705f392c0e91803e42c8c64d20d650903b5e610382c1d595340f26874d211849b888b60f1921cca07c2ecad70b02a460f090983ac2de6a0d403650fd8260d0187ce465048967b30a89061d131bc567)
(k 9 17 0x9814de834c9066fd0490509a042e113ad49bd0c0b44c4bcfae028d5de170f86a2f09bb41fb96049693790dd42e827b1ab28363701b5b2885c83e337e9aa5725e6f834d4018ce8ce6171f074ea262d89d656111d3a17351349f46ad11c9e1f250434d130d1aeea1903230f06ee60381ac22e411ac82060b97c3ec52183ec6b094078a002064b12c1ab77375611a5c6e513f4a92f9a5b40d06bb28597611701c2e3e2ed9c4ce4613a8966f670051e352581f6e93690dec35179843c2d3483211c02ea1111c740c099296d2c2f008b9c83a110ba5c030e8442e0fb00a3a13088d22e72e94d490cc2e972f9540084c3215071991c7e72e96380f2fba4b66d1f9c929b85a099c85d07ad88a069a0d56cdc089cb08f8d8617508a0cba34c0c64260bfd04791721c192bdd8822f73d897c245f4e8c62e1beed04261e248415b0b81e0fe8cd346eca4ba150e44a74bc895184afac46c170db5c8e3300787ec3e86334d1136e4d4383dac0c0721c540143bc88715a31c93a038cd24016b0f19c191243c1f067b5ed6c83610b472be360f906d64934c647928c7d7f1e06ca0640201fe06176558b3ba5d4d40a1040a1a07848653c80d24cc0f2e85a1a9043cbacad7111ac079d00ece1b6cb5f24641cb5fb407673725230b)))))

private theorem closed0_35 : ClosedState 0 238 (0x200000000000000000400000100008004010000000000000000000000001, 0x110000104455d5548045510000000000000000000000) :=
(br 139
(br 164
(k 6 13 0x3617d9164841157c7ec1533c88c3617d4e72e61ea4c420ffc4a735a1f90c43465e219dca61d9e63d713941)
(br 158
(k 7 13 0x761db48453185a4c769a02655260b4f031849cc822f3910bd8883b27858840fd8859cad318a46a411782e4c64024821917b6bd8d42e8605705263d8a4166d5f02c724a26872be25350441621008ccae4d8cc644ae603f616821e60ab424c04ffd0b824d41906cce35151981fe0f0b390520f15c93d)
(k 9 18 0x2481e07a14396b0b72692eec61798c4573049242f4898c1249254f0c66b0a9c91442ce1a86a922f8d5142e160c652720b10b486da4964bcd6350f26a2f0be8c2f6d12a78c61f979cda4129787f45715ecd7ed341c30463b079a9a5562b41fe0fe9743973d303677ea98c64a6c9ad0e06cd47f2ec217f34d0832a6749968761d18876d2090bcb25f1a9a43b8613c5e188bf0c6cce1f6d0bc1a0bcd4929e34b5d8c1d979a56d4449368ec5407d261b513b4282c5c04bc85c795f1e4d40228d22a6350b95fcc2785aea6a181af9974396d99c94a425268522196cc3229336978b20f410a5a4954990bd802435532ec89da8d2a6920847c9cafcc61e522151111dc1e6d1b6b40f210bcae21824422f591ac88090b498bfa1aeb46ab33902c2feb187ef335a78e72e98ca4464494a9498766b208d4c68a0927616ad3b8d59c862a1a97cd60d4c6914936891351d7b1b4911d1b53cce4a1cd3c7653690d457250a9acb92ba4a0e18c82919fc494218c8a8433b5101707f93d667a910f884ceef4a13ca231219843c2e2485cecad2c8d47f907f4390b816791a83e586adf334d34bcf305ed519299ca082980f99345d0d9e4f32e979e682162beab99e659569341706492e331e7934d42d25f8cc603e4ff21ca6b98323c94dcc740131a0b48821f18d3c21453486a693687c42171d8c82fe82ec64f168aed272921d9056667a57733)))
(br 76
(k 7 13 0xbd2883422430fa1693519059c6b8410488c95b4e2161c48e331705d260a612902e16388e267ef29598fa473977109e80a4105c16951699c842d2b8bd0e0533530647a056c58c8602e611e949dd1c42128791)
(br 167
(k 8 17 0x60e9acc1a711e837227d09a5fc868ce0549b083517e66c0f254e826574d014ce967200aa62983c8c3435264ceb2c2257d13418ca494b2015141e612c9186c88089a7b1358e3f01169aa168c6f4f6453185a3202888fe1c053d86a910288a7b117a4d2133b0ee540422c24218c34f2588f47fb213e8a60ecce4d02a9864844a79894fa7e02120d404622d1f98469318b6de430d3741a7d338c669374c4023b005254eb625c6291116109151f5264e8c47691069f454318747619390d40afa15c0b7a9615ce4fa121f8761a1191011520fc97c0b621e9bc36968538908b8237d4893c57bd1085401168de1c488a95cfa1201435324cde85a0521036871115610aecf150f8dc1509258baa83d0d81422c2169a43d9d428452e311733)
(br 104
(k 8 15 0x8a6f0100d96b7aa422860bca442d223bb82836378de9a690cb4c1f3599fc4cc4716a8a08c643076599f4f5a4a652930d28e2329804720d253dace1f4048eee0daf4ec4a6a358364a2290c37694d410d1625890bc66b07fe968e1b8c494a5661bab40a72011084a0bf152185804a4cee2239140556b649433b0494e46a213b00a523bb31b02fe858e8860aa8ccf624d2153090bfa18a198c3bb680215059d877667d0991)
(k 9 18 0x760a360f338cc014e45ec900a163bad1b3b8467a0f29428572e8d8e562633b8f4392b9750434028727601524320a9ed8c2c471db6e140236120f4145a0d04be8362e948c60219004c613221e9acbf910142b8661cc842012d0985e21004d5aa050980129338d4b532464890d623d06c7aad6f08a433b2313c3adb4998c3b6f250a41e3b1c63b27f2827323cdfe38bf206f1dc64f690ceba770c60a770edfa646a69450106e488f9b69e022102c25293bca944b40ee441477028760522919a86ad2094dec601414719c866db498c54341a636d2530118c4234da55443bd8888663056b8d20577153e895213e925444d0714d1b2cb4afc1f91a544fa8e0a847009488811288dcd215290142a765f95c32470b0ae7726363b8540a18c8e16ad02b6804f46b1eb39284ad8339691c1f945319525d4f0a86a41690e80a630821b1a8151c3f206c95a4ba34974b4a419f7e76ba1d3843e156304c420b1ab380b5594c6a9102c4a46ba9e128d5a404499145e0b1b0782d3935ca526ce01a4159a54a5266b1b050820b238d9642f311ac5e2da900451859f50514169ac041307a383642ce14866211b1e8291a58424880932ab09922b21b8b43a6a0523870d29a872c9f47d1b49a2a6e05859856546d223498c04a42fcdc6cec009d8f81a150fbb926290555a7ace4a12028845e1cb24fa4a1577e912334c38870123854d26701526851e8476b94c880a93428f43b911525091161)))))

private theorem closed0_36 : ClosedState 0 238 (0x200000000000000000400000100008004000000010000000000000000001, 0x110000104455d5548055510000000000000000000000) :=
(br 150
(k 8 20 0xde068122b868e8221fec2447e86c184d09133b0d2da439505e916d0daeed728d8968872b3789d2a2f8144e7733a78b40ed0d0e27488280531378ac2426189eccfd18c62670921e45dc74b94e955220a249052b338c409e1a4462ee1d14492b70905a18b2970617a1d225f110dd22338261f87f42564095f190701c1921c14190e9ff227867316504cc219d805630899c1c17a5998b8161919c7d6b9ed7a1612c30bc1d4180e22193f0c50c048c8bc622187ff0722b218892ef598d20b4383feb20902721b1924ed7c74398cc0ff03a45f4b5dc3126a441ff338d2413082d22762e060152616916299c0d1fa84862e2d10c4314be99c295093c86673b4a9880e05198881a3303a822d17818c61d09690242e0389e9dc716955dcbb911915)
(br 156
(k 8 15 0x1222460c14350e2d19842251787406828a4ce33630da0a33035dcce9e048be5a86620728f388590e292d4a989c6168cc0a72b342a3c75a49112c4a17398bccc6469009171fd83fea1369490c0520c62522f0c99d0e5a0c9a4f602c24e621671d110645e8301fd2f3105e443e9842482910fa17648586d0ff42c52b330b3928ba3e8122e528f5f110e4420898cd2190622e257d09214929341488e8190a37a14752202fe7623f388614aeea7812863cc16129b8fcd96d7d0ddc4a12aa7b386d67318da430bfca28e6b9f40cbcc424a6a74d6478390b028a5b41702b8a54c4630fed0a8f1d691ae8f0b02a4429339c46e91170161c5a221790a2798c0c7e11aa848f131911915)
(k 9 17 0x3ff369dc1bbc9062d99068be325b9f8385f07028368682812ee3a0a17b0d4ca1c185f071921089b6770e9040518a1824ae069683f092f88a39320997e14221933106192f0e83221090221d2541030444e575b884170e9641c114185c3a8e338944e2a16964129645a06048a85cfc0e432f384198b57c3b8fd7074e1ab6192898260542ff3b670ffcda1d8b84ab2822f82c7e5ba1c0e170a985cc4a11cda157d02e1d3f01e7442761f9582710b386eef250abd84856158e83b670b0f87d049343a0e2d251303af62d41d90228f31098da110681141f3b18580d3141844840b171e4228636db46d830988e21a10dd31908948f42076a24d39908953a41570d00e4e332580706b98e82531117903a76374c52649274821a21a1d06313b6d992b050260d37f8831984df4140907024823a04b385e8c8c0ceeb851e6312a193f7084d1e59c91ba056d1f11d92188b2220e0fcba591103011633f7b81454175b4fc260940e22b23203ec6d7b811d10529ca2137b9291870bea3f444e3e3a761543a0d20c0d9d13919560c9f834941c130267693051741a5a1740e4a432cb6942132b8ea386d19188fa22d70e83f6d07ff06398c874940cac551daec0319134b25d9656211d6376412cb6968bb0589435420fc1c64742dc9028fbb9625d10fa63598c621a4a81a5d4a84f9eec14618281c126b18ac87616ac8c908053f5884218875f40a06824091080c740a7686111791)))

private theorem closed0_37 : ClosedState 0 238 (0x200000000000000000400000100008004100000000000000000000000001, 0x111000104455d5548055510010000000000000000000) :=
(br 64
(k 9 18 0x20cf3d420d05128ee8205e0901094be2d03038580e0105290241982895e5563b8143a82fa01fa0a250347efac20a7040b771f4b4d41c904ba0db1034327e5501c8235238ccbb2841a43138a5260efa0a284121d0fcbd0a0d7d0bc1ff00e4719b682d89266b8204fb077d8f035071d034e7035f4665629498285d85f38fa0a10df46a3b82648c6db2b49c79d91806148888c009192816a118206c65e1e0ad848a350881e3a119683b3e9182d98bf034ba16025440f03fc2ce40a384ed62054512c1a458304e0f0b19011aa8227048fc0f04e83238647f760e49fefa169303028888693289da0f088ac2b0798d1c191d8e40c940a3a538e4257d0da56450d17a0c92915f40cb42b49856633b599f63e44c328bb422178793441b6944d62d3b820888c6ecbe1e06034059255025f41e0e0bfa2701209985207a89dcb96a864acec159dc1fb3e83b01218fc241e0e218b47606331d05222869d83a51188128a10c6e012b06a8a5276024c7a7660e119982a985e0b2e83a0500d740ac048b765f2189a0aa6760491c6a05143220503819091d3b42c78513981c66a629ae8a748a98e81403f54c6322866446a2297c1401fa2b0905a98646a3a76857738806910f21)
(br 58
(k 8 14 0x1189f65f01a72c1348691125e11c6370a979ac110941bea0fd8966b23410e40a8681febe19804222d8c9a7d4da6a1e0c81e178d66c0407f81cacd211f2252b06a321e3a760b42ff69418be5da08bc351783fd6e010f3d002720fd9a41d034e335807bd5e71633d3bd5e3b1295bb82269044a4da038bc2f34879c4e10bc22353487a6a48d263044d21e07b680e5e2b37012c62b1a456bd0f1ea410480949d8d8365f15a690597f9dee767708cf41b2f8366a17e5cd6063d0f21)
(br 112
(k 9 21 0x3b8dd2908a8442da5babc01d24a4d6da310fe8552382c341a8cfbde40123e09180488a3c8a93291086f189483fef7393d004aa0ea386b2b6f82cb47241874aa6d18827e4a51eba22972202c3505b24af7a550ad26292183894341a8cc1a7383fee18f2b7a8a447c9790a8866cadf246cdb28816afe121bdc52720d88c124231915420a81f91feda39544a479448697227b80ff9582d5e28874869722ee3191542151c2a163228a4242b6489f2046bb63011f8c46e16059a838cc731aaa99322268547e3700886be42a6761ad42563506b4ee09dcbe571aa89cc455086a9896454e9e876115da527a4a07431091525aa8463b23eccc188677270af51ea1792b074be2d1a85735049dd144512684168618dda9838125314c0906ce9587a35182573a4a088c10b2b1d85ed25d23eccc14c66dff0e8a78e2d2b073913a5607f8f40b16868a7608447a964a15917d11e91579b84591708ad0cd6349445f900e51452913f58a0ffbb829eea3cad842b48923a2a101c4a374898fd4ee7624c1dab8f48cd792a30ac767205abd450e98c3646c477024a7a620c5a02008f52e4404a98d41df6cc23894ac167d3b82b058d8f526498890c3c9cbb849261382c6cee150706dda3db371)
(k 9 17 0x255150bc2a31608641cb04d57c0c4d0ca581a6f0546a22691345641178766d840c43286016d9307ac109f6a66a18b98344b03ed22290024b911cdd97e6ddc0aa8c2261299aaec24b1cd8384d0c80856244647a02489041e3b360825d1a90dc7365f011224126cd97d1c345f4d8e5222fc44d2aa2f83fe269b467299aca522221095808f248959a51c241a8254c1a0dcacee359b07b10c4d253068640dece123f1101198b902f0f07ca9f054c6a079e823220602572222f0c838d61e4a66b31698221d15a69a9cc15864026a1a1e8e4ce1900803009e8de311cd359c441900832ee3a12be0cc7e020c5b48c0d358c4221e150241d3b822d28e33009e862e11684401188d4ae440f36fa0c832823f108bd420f2f97e17f8be19096302fdafc3b22025f18c0215c32a633809557c245401330245f2b189a40f31812be691d0040a8fc366c6d1c3f008010d54d8cd22b12e323a275f0301248d4c1a02c615c6ac6190a8766c1cec7d0477d6b0d8dcacc61a8240f1fb18fa0f69150a3911a904be6086a410f1e84ff917d0302ff670d8a8883f55b181ed277489d87a3b864247e04a44224b20a38cc0c9f924a21b1e818e9723b5882a3b3e83fa3f351783929b62b5f8632f8d4a4ee2503002035bafa6c03d5a6c412f80959c8523b07656e1188226921b8c37631d8c4071758c63c2520ff83e6c07251b02a2d291c81e359cc6a179ac6a72be062f826d88c432522a1d1c804152bed360163093d71))))

private theorem closed0_38 : ClosedState 0 238 (0x200000000000000000400000100008004000000000010000000000000001, 0x111000104455d5548155510011000400000000000000) :=
(br 68
(k 7 13 0x34008639e2b5306d011f9141d7a320d0b05edf8b4ba8a110b01f6e900fb0b61062ba6fb21a4cec14009b43a18ee8880883ee0c249396c64ac3c5d02d26760e9bc06c0459128e85958781e00c3a1e5d068532ea2f885b3806c043a251f959e25d24b3858ca082daa47e0fc834749e560780f03514740d2d968642d958085b38db450513)
(br 84
(k 9 17 0x87192e94c248ed86a9bd124cc22078640cb69bfa57060c8b4568a020c8bc26f114d6c0c834f21fd16ce239e6964245e3606871191481f6532b35070cc070f24e66e60054c320641ca6566a1584e7d19068486af10c8cd0474069a88cb20f0341c0f158da38227b3e8df3141917b439009d872e201f23f03ec1c0fdb0cfa5307f8ace2321f8e4a2bf6d804241dadc8cb21b2dc7e5d192f01c3c1194c037611f899a2cf88d8d5040c5f92cc5060ac4c6a320d078351907888da11dc46c460341cd4b40c848d4db1aa0c322f174928a2213864b40c0b15812191b2881627159f83c1905a0d0b4b131d0d5626d1583c04947906856020ba220113c5b3b191b0bc12460605b547421c6276b11585a8d4c0b15878320c8086a3a2642018041d41f8904412584c621e0fa3b1d23158390081ac403f6806073b58918af64d4512285e532e88bb44b80276ed350044f6401f1168d87e010ac6c609582c1d09d98782b1d1383c2201790b402ba1186ebc943506c356204c0574010e83be2a3532161)
(br 112
(k 9 18 0x1d1090c8a730358ec90cc1fea308592077110c077310b1d927619884e214a7f592c7792b2ed2e5f14938216d9d86f93595c6d210dc021891d2c2695c6e3a31bf3b0dd0e0d0b4163b3521cfc93248fc2666fa238cc418fe1df41fe0cdf405f209430d3bb32b13863e11490c1d15443b6098bc6a09bf0261db13ea6d2cac2f884ad9236f2460e85211cb5b61a1fe4f21d0083a286d0d631ccc51e648165b0d0968716c1844069760cecda021081fe2d86a3835a10d96c020e16cc486010888ebd2484496211d790d4e14da74268769cb782864b7d2b0290de78393c88310dc19062604d7b834337862b74e83843a147284043426a0deca23307f8e273589b4661c40e366d1d08bc870ce8cc1df41d81fe713ec18765131144756ce4219f41c332782cfa512b06fd4315ad8ed07011235b149d9884547806beb69580d2b2310cde1bad9d838127310cb676423a1d96e8724838cc1b0a3b65d3b011d2760118c020e2b5b8353022a6174fa53c15086c038354c13aa542467b62d88a6037844e24a9838e5f407db746db4adda3860c3a60898623792f84021bc6e3a830962f9364727de13100868d913f5b6848c4390e6267f86fb601e15311422a10849fd5d0e5cec14d825918ac8593b2622281aa115b78044c6cec210cc36f7678df6460d9ee7d830eacc7d1986dee46560b9361)
(k 8 19 0x73208f32f52432532b17a1cc6208dc13c89355cdb5f0d15cbe7e02689ea575b15cac5553057318c8c4964e3f13044bc1317826915b59070bc0eedb3cac0731ac97d1c0883ec2fe49107398c5ba2236c20893c55208e83303809cd0e320ccaa07190e851489cc44c6f1038bc3a4913cb62b19db15efd640cc050e324f5f01f61b310302c5e0bc24c8ada89bd2641278640483278640e0c8fcbc05afc0ca23323a08887e06b8c0ff4960d91199cc4b616e91cac9e260ff2023f01a08e928320160832635b3681fd53bc56456089bc05a1c2202325e2fc2d0610e0d1b2b2f8e8c4db4f1321))))

private theorem closed0_39 : ClosedState 0 238 (0x200000000000000000400000100008004000000000000000000000000001, 0x111000104455d5548155510011010400000000000000) :=
(br 112
(br 68
(k 8 17 0x211139820892c4eda63ba3252211453881534988b49c012288a6f62a0c3a4b24807b43f0089ccf7a84e9e4b349888731112902a622e84f363d6c6c453489f2258887e1604c1a5d0a874024945054ba830e88ad9d80ec6ef41fc89e41c2a8a4893a1822192270a974c44564899483989d1422539a2fd15664f3b1b6104ec91bf4c42730c79b4245826931291b1bb1e4218992278f3680219b98626d911b2f8873411228450700823c2b67605226695b4353)
(br 74
(k 8 15 0x3b2849e6b088856eda3182d7d144b67b27a9c34d6564609a3bc12b0ecb71f220a128a6a44d6561a128acc6ba363683fe3e93c1fa36c88e436711f5eee90d2aa21089becec1635542db7b431d1abb60ff40fb6dad9451e01251ab5b97dec43ae9e41a7d9108e33291549636928cdf47646368ec6d0d118a46cac1662129e8520970e1fe8744401636d05215118f0345103ecc46c00b687403fe62498f0cdb41b7643fe764623c0fd03ecec6c0dbd9b774ac163d61)
(br 78
(k 8 15 0xc6088e801128c6bcdf6290a44b49239106c3fd6092c222997c1d41fb8460ea0c5f21128506113911c2322368668af784ac0ad663672c22989d25904347e46fa0ace5a29111811d11b04463ad8d8e6a62f4226247b20698c02258046d222337d9aa50c1a19084a4fe9547e871580e2117a15279bed90e1514821610353cc6de11bf21d2c8cad1180fd07dc884925109c8452d8c434c616c22311b31ae9a23921948b608b1a9c184908a28fd0e439bcc65bdb17b9e8636c96d9231cb08eb681a2985fd08af9187e5fef09ec232441fa7b50fb8df650b648e910581a5d489bec6c37d97c843240fd2b0fae10bd12301c2ab31b044962594c75060121618f)
(k 9 21 0xbf24e62526483a4e0249dcd4c72108425f4d8e58eb6333d09c4322139b687109ec4b1981cf6c2621d0584fe9cc4e625218874279b64aa804ab03ed1e3105c18bec917c854c730385f90139052dd10988740fb912b09ebd41949ec3a8609f211d13d85f4d008cdb4dd3084703fcf2531f927b89f64e1b804de432112dd211e45dd6d29219e824b68da86522105d6d3d8528f62e4ee8009fecaaa12b8da861a0051de48c1b76e3c84ae44218adb4e6c4488e4628d2df3724c7f695d985b4307e0dd1833d80943939cc2fd36844616deec789e13358132499894cfb709ec6b03e57edbdd3101cfc5ca1cfc5b42044aa333179094aa0082dca7e074dc866a18a0c5aa735ce869ba7b478fc2657846c30d274fc24c798838872d2699a985098fb9b416725605a3c62130c426832188f83098fc16988fc589492c863fa72d8383f1a94929591c8817fe392791b2584c4dd2ffdcba2066010042a22c2471e433d7d00eb552402270881a470089c23de0b2b5989486363971))))
(br 108
(k 9 19 0x11071e9cc2a3710c7e4e4b07a2204496317b07fc06daf11d0064f0e9185d033d0f4060c4f248ec491dc1958464fe84f03188ac221380d8c1c0129954ba3dbd17e02551ebc43a42327a92486370ac2b3b2490c741d0c84fb671daa4529e3130898871d3985406d248af5062452476018c8893c2a5e2892e27c98c6401a78ec663a31974a22215410546211045060e0558c0fc90c8e0e0a8c61c8c1d10e2da794d8cba62692a5b6218c6db291d93fc4f03a9e4d3f062c68e3b07f9ac48be86ca60fc83888116b0ff41a06b6c752402549a49e67b58d307f8025771208892ed3278cc7e3a1f90c9e3136da61d3188838c818de6913ec060d806df1a61fd4ce2206cce2306125260c622376749f2bd8eb081d4f478321fa1c743f4383b683735b7c443b13fcd633ca566a0325e41149061d089ecb95f530c43ae52f9181802960700c96e564b340cbe862190725c980643221380c87006822f31bd906be130117fa9b01f907edecbeda220ec04065f471845b30bd838232f04fe22f3989a454c6c072380e0e8cc11695fb6b94021540455398843fa2abcd043f1d19033083d8881959aac8323f09f6c01e697c1981dbc138380c6523ca3a1441c07488e8d63b278c4321f8bc6a0fea2218b94d211153741f90dd2272696d054318c85e4110734be0bce5cc442a064b3d25)
(k 9 19 0x4384c3a13b6c4239090563b0cc0e5f16b68cac918e62b104034b87ec56f6138841c8afdabe37f8a4c22b668482119b9a8c46260e449098aca7355e59419520c8e1d0642a470e919cc1506838661ff802be16464f61d21030a2417ab0c042bdd838a20d1081c74bb2f9e401afaeda4cc9c1119b34ad2cb65ba4227613b00ee60540e32390301c9c03bd91c225f1695b88d8450e98c1c51199b4190a8667259071c4765f07f8f321c44660747e81fe0f2023f1920c9e623ea2832491d3b23030320e8bf5f4da00e32088bf5f4da721b15672e201b0403fc0c52372391ac57cac2b069a64d1981836cd06b44da10e06321c8683a2af60ee601c442a1bec9207db68fa0d03ee0c15158eb09a87ebf6db9436228c974d20c91c5d349244e19030ac8a030c86968be351c8373c9586c4c6603064360d3f1d0d41247da9c063f044e61d791bc4e1a09c4c7e320e5488a320383212558fcd48c54941b7ab5c7b6681b7b66ac838830c4fcda1d08c1f945110c8040c4a918a8fa732f8ac064981c03063086cde2b01a2803588ad7c6436d0e221500819843688958b40fdba22017b071cc563951d8f6836070750e008d8831131033943ac2766a0c8c42a0dc1f959730050e0e8b4021903589ab481d4ab34e636039cc566a2d130b46a198d42ade82a6399548e1c8852a363e962e60a8db0897008f617f86c0272210ba732b9a1b613c5a628707f9a88805e2fa0cc6dda7d155a66a3206072248c848a8cc31977345e2d06422fa060a8cc110c81882d961918e92835238a8367d1a83a6608e6afa331103713d)))

private theorem closed0_40 : ClosedState 0 238 (0x200000000000000400040000100008004000000000000000000000000001, 0x115000104455d5548045510000000000000000000000) :=
(br 100
(k 9 19 0x1e8043700c092601450ed02322181fd0107f923f426ee352d0784365828d4ee2a09814250284cdd12611155cb209984866a3a42058c41935a787e6b0ca288625a70ec4d54434db5c7aa54689e811025d3502a2809544082cecaa2e9a5e8a54a45ea90c17c96c9d4583fc2c3d5d10d16d913470f43512808227947098218e8a8760f012943b170789d17ca5c222a8fd099084fd87404aa4711faae1571c022b91fa2e58b9c69963b3b9aa6821110ed3834241d269164f40868e61d3f10d1616f08e6399ab9c26508849a62b603674e28904cc4432e028d446734e9c4318915feb221a7370235282c423500814bd2d1fad81d38cbc4a18934082cec5a318b1cc217192405155c0b5288c3570a4c3fdcb868b464730a642c22f1107002350049fe133b468f4815287c6218a943fe233e4c9fe137702f5993114464308988865a0c844fc1c4d8fc42b1148f414cd8d3b82f03fc5c7fe69a40822194082cda76313b81609455587)
(br 160
(k 8 16 0xb07009ac0349d28b41908c2ff309dc130c9dd29880e0f81ddc0d00544070b1880c1b919dc54ec1f0c4324725858b8a2170f811841d019647a6d90858810fd748c210ff21d070843e06774a9306a4fc818242ff50953da1ac0c2a1e2e2273a2810aaaac8af2410b74a1f80c441c7088d262e84d4edb4a5a026511f3908e26490fdb6943f171d0264923034ba4209bb80959be3b9d85a370e84d4a0b404aa2308c4d2cb203295da1714ad8214b00b585e41109e4bb4e5610607a72da58fc0b03811421a0eca4423d01451621d90d09745385a4cf4491a8ec352ebc89f93d031105)
(br 156
(k 8 17 0x2c0864060745cb20b89fe01a8fd050eb5fc4050e8192cd893fa432d772100a029a8a82e23475508fda500aa5171181fd9544ff056b88c6a198f0ab4aee1652a181988713ba94472a824445a2e268fc1a4f00f92e9c5aaab1102e0f9219c60446060a09fe6a83fe160a0282e621977218300217023820bf4467b433b81877388451e06046060d0b014d003068c46e27fc784c2c86420a8a05c6e3a4b03a210b818c85ff588121d5784d04808a66c2a2e59110f)
(br 112
(k 9 20 0x182869b63964f20145448130530e5b3b958ec9e0d25eac9d453731114890e9b92cb41bd391f6015303a8a9340804fc2e8b88c920bba2561f9a6bb062211904d663f9a288a933b856d61154c6a930221c5ce241105146a0bc09061d03b3441a5d76173f389746a8a01c8382ab81431890220eaaac412c9d8c12ca18dfd6a958ee84148e68ce23b5d1111f60feafd2e63a5d3f28d03a83e63523570c42b9743a7e089a8b8971ffd5c6a4600a9bc8182994c18fc7628a6c766b0ee3b93388a736a5832b05b769b01fe1fee5c1a96afd0c35145b1312e04498ec44012b99a6a8607f58e1dabaacc766bca9d1fa062050c13559a8a74380d0d4c53009f83857dd082963501dd825aec6a52023b8f096e547a94045c0195c125b4040e1607d9dca7040b8340e963f01b34113543e702916959c50241a048fd0305c34040e44d59ca68a18312c446a1301f29d119046a8a811f88a811e64e89989cd026e4b07073c494cc47e6e2a41856354188982411aa289302060010317069a8dca6f2aa03a17499d8bb530695ab8567906a59cec73ca048aee204acb66e0686e81432a6f41d1159044e44b1b9e42b931a8e4040b80d140093fc37eee8d4871ef555c17698dfeba01bc834ac1d95c2e15c6e3fb6e958070376a6418748a810ae4ddc8d29d03422ba9c0c3b4b0684187f49b1a0d5d2040d2989fb5d31f1a50af4228404ae062ba5835641fe404370081fd69aea5834e51fa2288a4f288043a761683483169e41a961454a76ad86a9d0eae012b10d1645188dc3787531321)
(k 9 16 0x1c570885a17fa041c0c2399e0d3f071d0645883864071acd1501d3a0380d54714e898268e430ac3213218ec6e7e463e9305711dd019dde7158066d437b0c4190aa1c9862154d97a0718c9bb81d31590645129888ac1ca260cf20441ff3f19030745703470a8f8781e9b5284ff7898e2f92246b570220924760d389580c55d4a5d1a8c83d0c5280c08ac14a194d8e789e432871b50c7d4a220652855622d00c1e0d579aca54d9d87e5602294043f2988bc876777aa6d2d541c2bff4b9b00be66c9fe0302a51890c6b189b40ff17e021f0a8743c56228e2e4589b77191586213fe0903ad862a26a2215c2637db07e22098c9c8322a42ca2551d88ac8f82e8890cac06954ae111f8641c3f470bd0cec0b0bd0619098c401d0834327b57a19d83a3684c1a0209a38165a56b221d2c03876c5126e1880d093b006593b278c42e040d2c96c432d0e93c645d82c3e0fb2c9b45a2da78513b278095bbd28234ecefaee118844860f9b0540b2a4546403d5c2444963e1768101188b4228fda51721)))))

private theorem closed0_41 : ClosedState 0 238 (0x200000000000000400001000100008004000000000000000000000000001, 0x115400104455d5548045510000000000000000000000) :=
(br 160
(k 8 15 0xc46382bb8190a9c819408a896031c8281908c28b94aed0b969485902008b55f1a08b5d84ee6c9851a3a0821a022c9045e06da0e85e178b4824f6d030b6703fd27ec411d030742e39178a878ea019d46eaeb12583a4fd80c47ea5c569c0310231390250b96177707f90337b3978c50b078473104b3832694085a0f3112d3ce44c4f026044f6149a140c6049e721617052129442018069d0799c6e278bc0667c11bfd049701c87f524a262018c8be27fc08a89fb1d0911c1e67130b012160102a163d95616210367d90ea165f6caac12125b44952b6e0c2e751105113fc2616930901c085a75450523)
(br 154
(k 9 19 0x2e4aa1622c4ff3785a98015ea961c9615d72531fd954c440baac44e45370dc4e4d0b80ce4ed4311296274f7700c8701ac85c7f91d462b9cf1acf25f0bb78a66b1680421a3d920a2d119652d34408dd623f4d139ac2d008024f00312f626ae5457e27774b0194a750284f01088540a4480cd60fb0fdbcc6979a60371c4e3385c1ed60e814191531551f8be050a107c8e9d562053135dc9726b14c8a4305018053715a7006470a9883c013d9846e2c705060aaa4629c7502339d72c460502c1d770ff20b729e016752b8a81f201550ae2b4fe60e834693593ca28114e5e87a5c72c40107c8154a4b14a753390e354c4b39170b16f8f03c5cce469a120a95c0fe88f4b1f8441f9893d1fa81138e9168121a3ca60dd2c628135aa9e5bc170c43e393fa0358bc44b14d0c024ff096ee8f0b9e5bc4f18ae4bc81339e64feb4f2c2e0c92c6e4700806c747edc84d688a310c4349a6f1a41fd11bcc9a5c88de64d611124082aab1c0203570230b8a80606c426ac4701a9fd40aa88716bb816e41174a028de2405550b2189ddc2d67079882f008868e1d0628b0b30abc860aeecd00540d284801c74497ac8310b0f4d0891398945dca1204043a47094f13)
(k 9 18 0x99e5724b14a1dd72046260b4857231d1700f96d8fc8cd4b2122f88dd41185c2426350ce264b2d08c82091aba81605048b49d02e16e21a03445753d8283cce1723010a6166082563e69d06216450ae9d051acd54d121a1ad121d07b6c246b068af917f82797985988828a0a46277cd12118482727988de22810c514141a88c3412eb4e1a968aaa82e0bf79a5f291c801359f8354c893c8fcae68b391aac553899ae76c9641ffae0a6620ff8f14ddc450e21fd110a8a22b86454c40659d4a220149054690bfd027085fe02008ab382ff188a6944ff83fa591a9c526ee9e6f94a154f17f2078c5dd242e3a122985c310893dc59e5389ff1100bc88cbc591654a1744aa88d04110c5a50218955dcd193114f22f03f6530c2a6691131087553ca942ed65915d56531198948d6114524e8138eea4ddc2ca70488a2f594305030d43a0b92dd45e25817f8799c74130d43c96ea46208464f75028ce8a1a46aea1d21d14b4230242f9458d4926b25888a23087f652532b8d4920d810a6124106a140a8a2e2045c467e022bac4225c69fb0b3b9a4d4812995d05560142cae3536c1e3919c1e6a20462164305232984802988fc245f0e2a03e42e35c1f229d4c5c0f53ac848221062245d706b385cd5562c85c468214c5d9a59044921733b5cd449411d04907cb9d4e1fb117545308c6a430bb9c45738d7454e1fb47e85707ec443a0ff0feac140d3479ae45d120be1679029570c8c7e1d45d3417906310523669652c351faac82114d45e3f55a68f2b2b91ac629316822452e5742c863f050333)))

private theorem closed0_42 : ClosedState 0 238 (0x200000000000000400010000100008004000000000000000000000000001, 0x115410104455d5548045510000000000000000000000) :=
(br 174
(k 9 16 0x7f52cae0e036188a538ae4700b781e94240b009158108d281aea0581a0881390f8de3f076746200b68a2011f807316d4fa522898189482e348d17019b4d431059d455228fd3b4e279447e263a8b84911a503a51098ccc4290a889c8281b944c47e17109a826011a978a12e9e445021900818ae6b1ade43f370dc04242f0bc1fd539e42d26ea07f45779884bc0a6fde66ed73507ea537238042453a7879350498819ff59c04cc53a16750330b1792d442f049f822021792c1aab750c4020094899c8785a3710a264ed38d4ef1abd8287c31428055e670f8b8074b0640a2b93fe492e8092e746cb69ed66572e9bd28120734c820357035a66b05d4a5d1129d5696609985acea20c834623bdb58e21051983a8e038cc965a26468bc4fc84c1a0a028245c9d51b38081269898d466049b9f9c817d4403859f8f9c8048d275a756f703a019d1b8488d0580c0fca0380c7cbc0e898fcf6834aeff09e3369844063cb59c8043cac47d80d050add816a517b38053a9ce082a0915cea6a05ef13f6a72e8223f0ab0c262f1a9998609790140eab0120a1f0b95a598809178a8041fa0ba80e011bfcac6a084259c75009140d3c958cc16740df217c93c721131168edb430c6a6ff29750a40e012eb38ccdc0b259d425858d675b605835bb47e81fd2249fb55afce81382a3390fe7)
(k 9 17 0x6d064e53b97cda4e71031981a351ba389e210df211ab2883806330391cfc115785a6f03424827b2700d4f070667b131d01845c47c021097ce2238273f55841559f8881809131cc827e3a0845a4e852746ee64e848bc1c2c4fd8422d1f80ce3a66b01a090ebca2676340704d1d2817d8197cf22fd3801b9399e46e0903412260dc36ac6a422e50202168c4ee2140d58120d2fa8dde26e20a4e905a601835245f1fae69c03d5805c453dc9562717825ae1f1ab59dc62178d59d3a422e0dc19131786f0209394682fddc7e04564e098a2131f88e049cc7f72d33c9047c9c04ab5640303bcae45683824dc84745709cae89084e71a35552887944aa8bc6a0e15d4e21026349c7429c24e60fa08ae423503039f88810bb9447e1f310dc17905dc7e043f0bc6a0e222a0e83a6d569585c220200fd04f0b5b3687cef0a07f6b7265f816f26a7242ea04d3cd51f8bc44018345267393b02fb1d04e349e5617b30f))

private theorem closed0_43 : ClosedState 0 238 (0x200000000000000400000000100008004010000000000000000000000001, 0x115510104455d5548045510000000000000000000000) :=
(br 174
(k 8 14 0x87c121ac4075310862431bf4ceafb084cec223ecc22f38a083aa50590a459122f5709a1e09c4526c93c8a311b972332b83a1c0d058a4076d60cda98289e2394a4c0733b08671d808548e29914ce2bf52e31570701d0c5ca115cc221d2869c53608402ae370fc160ea601f25eab804013f072905052e28501a51430c402520ad7138d1c43c198145d127309954670ec143f4ad71ec15d0a0f95349828315333885ae260f0707c30d4cec520a1abe02e1100c4b383c5b458844c0a07158ab8df854c1cc9a0f9239c59c1f1216299cc177110a0c85dea171bc2188848510898150dce7616c071989814168605202ce0fe7870861e176b91c11f84e4ec07a18a44c21050d35)
(k 9 22 0x1dfe2f274ba6b2d338de3b99cb7c60271217c93fa17bf2095c5f91a8d2ce765f9051f623ecaf91ce04d29e1a228ec1681358486a7e04cc404a9e74622e46836c409d3c5805c49ab1c06e38c4160a6180b4a7e2f04ac88ad30fc0aae717901316c68047e11890e4f21321c3a9fd9d004863bf48635a35714e138d04826029d9245e0279088df1d342f8be4b3c8067405a19ff64fea68b8ae1a0bc129a0dc71ff9862189345a5e0b87731a5091a62d4bad00486ce03437a713204bf0ee41c0546f90683fa07091780a1d069b5a628834240f979e38be4536836c4f3178154a431701f0d5c5395c1a2b9dab564724317992d3068480211229b4862e9a2f8011b834148d5682c1cec0501e95aeee294bec6e4a70765fc9dc6e4349c686e16aeb96703b86314e887a62197c0b7e278bd1231258dee44497c1c0af22789fa03834ce02848e4dcae434d1300449ab92c168607404861f9b1265e17188883a3208a390516ab90e4ba72eb7876314392c4dcc84674d86d4297ce2218d02e3b290d252851d8bf4e221434d8281095f6015f02d0e2536338760705c71a8986e82008646e3527426316386405370d25b9aa843228b8290ff846942295cd60f9618895f07050426745a25865a51188980f94595d34e64133025163b90e69590121342ac90cdb128b1a90813212b8be0644c1c6a6100c4a2cfc1dab84c6a3f14c3f18c38a8cc0b1da4c086271b72875b1a83b98863b059166a090d0f))

private theorem closed0_44 : ClosedState 0 238 (0x200000000000040400000000100008004000000000000000000000000001, 0x115510104455d5548055510000000000000000000000) :=
(br 112
(k 9 18 0x4e85caba4902012fce874830b869585f3bb880f94c9c6e26abb929c1ac14694eee1594d4226ae6212c3a17f86ee6565a5c904d217c827bd3038c5c4b23505d026b03a923110dc4be4e38bca98275725c62e62b9c402f2b9230305f8d29dcd56134e873558b404ae3725ae958cd3343fa1680ab80c20c348202ba0ff62fd8b404f20f90045a3113534d074121522c1511310b8a1092f82e9d04a04042d4e9644e790b5124f511642e0bb593c041d188e206275f8d1a41a09289bfc18a04244e792e862a50dab0346a091bc024287de2962716c26344cab12c594e86a3fc1209a04dc0093fcde1de100c9f0459188135d5085a3113bd9452c12ee5602422ae79034042ea6a9cf28fd17c6e010c435bc37009124fc849dc4d4c841082201168181cac2880ca64d1a94972ba1494c460c26038e85f07f49ce253186a63b9da88259254a212b27133133)
(br 154
(k 9 15 0x230a098585ea62b0bc611b89c2406098bcaca6ce04cad260744c2c2a1e0899c52848ac261604c3a01c4c06571a2e54c3a5c874ab6c838241587c1dcc4cd2ce01c24d21faebe16804be370123a3e0c50a32a11cc0c011881c07bb448dc269417838323709162d9058f83757d286e3edacea61795e3b058647c1d939b6145c86e122f894594e13735f0f77074f2384742217845c4ac7900e1f2f9b95858766b00aac310d1b8ac2b804346f0a1e6a01207caf8fc5e01890137e331b8d6c41d0d49e0200e94b41307f4be35077302f13538746af2092bce8120131a0ba52b1cc3d35640310a765f528ce0f151697aac008c49a071d134026b1105f0185a354a620ab5c4848f257469345f002761f0a86216ae4d096194ae6a60248d523b92c5e3e0245e012b9b611b4ced33517)
(k 8 17 0x8e010985d12414e87e17099983b88c1c4c8d5397806558045c8e12ae0fc255613c620e26f213a564340898aea5178180d4f69ae40613f257030b99ddb980920a945c008ba36ac0ebda182d1d93c1d470b5de341e330089b8893030242243588ba6c0092c5c0607ca20abbdd8486603730fe83b85ee40c9d073f09a2f35817010a8b5deed0403d1a3767071989a9b340909c44a989cae12ab0e24e3f73030241a370bc124e8e1cd725e575599af9e20c426193f1f00c01b98fa74acbe0491fecbe9f953dc8192c19cbf724d0333275728d6183a9ac8626b338432f8799dc406805561e1194c1fee601f2ce175f8560e8041fb670299ff57face3e4615c6ef6e60dcacb6030b90c02e20e15ce2099b9180379068dc3d1c712baac2e073335)))

private theorem closed0_45 : ClosedState 0 238 (0x200000000000000400000000100008004000000000000000000000000001, 0x400115510104455d5548055510000000000000000000000) :=
(br 174
(br 152
(k 8 18 0x13bdef2332b89fd00ff0357d9ec0e1f38b381267a387c0e331706e57072980c14071243a4f0ca740b83844888741a620647570448ed300a748927d85ff49abdede407330f6b87c2f1584c03189b42c8717210852b148eeec0181cbe5249a0c7e170dc84061340d62f23c99958bb85199ec521995842330e889db68281b93444bc3a13674300607dd07fd03238cd7c016c80c83fc0d7c071f19b38014d1987c5c1341fe79031346eb10f838ae67ae00407127b6da180187f7656201af80e3e0f17d62170f99d0c84e1134ae0633001ab8cc6e2d6dbb4301c2217ec0c66088acf6e1433b05e7)
(br 112
(k 9 20 0x62188fc1a560f90bc128a6ff9a78e1bd366209a106f218defc9fb8d2d5303116a249c2d5f58ce92c139142d5c1d0ae04ddc42ba841a56e6034745338834e68a09e748a139c46e2b8344c7e3894e242d2ea1317902fd9cd0e099d2b12c6e5f55a1cc6e44103112c18e0a0cff6bf89276e46e11fa62d31bbc948393a842a20c9cae13804fc6e0df2c7c1468df0c2b959ac6e310d0050679e1802e70ea6aa08a810111a09070b4055c38a04044d4c2b0ae24aa18e2e2d1be5247e813c8bb3882c5c5a798540e1aae6083f0737c89a9a1b9d34d318ae40163ae41d9ad55721890d724e0f953a98022d134d60ac5a92152707c8ec9b2189d5d4ee21590c024d656710a939880e4d4483475e40ccf298a671399142b98d583873313045d2c35948be76530333172ef8d07ed62f101f20bf78aebeb10c4022d0d6f017ec6ac4ac4c4b1984450c081a2657ce4187f61502eae8a374ae964f00b4c45409b83fd91ac1574d4e8dc340d39bc9591ad90e68d34ce6370906abdda98f224db51ab13b4e9026f4e03a1a532b2289a180f91ad131a5f2721)
(k 8 16 0x2380ce2218fd4c52c78742d07695c43c83834760f0ea38990e34c9b02330c90c049d2d2386b2704eafb01fd55abae6ed624eb884f360e14a02795358955341d009e51c2447259ad3a4d41170cc275283c0c30dc49a5a0d0789881170040b8aafc9c1eaa1395d12e7125af4a0f0309d1c257c088790c071399d842a046941434ace6dbb07e6c9b2b0b29536c22e5283c030085c19018559ca553078594a03805ec9d1babc6af89e15078160f52af8562d0a87099ced5e0231218b42c2b6103c7c5cbc28432308ed290cf60f07016468245b3699c162701064b43b4a0fd75f1321)))
(br 108
(k 8 18 0x331887c0e1d3384318abec3f1f1a4ec2f2b1766801064020613199f8c40e01aaa7407d8063ee6b20c87e55188982b81b484c621506b9c68111708627198b8e801198b8a86210e3e011727062771743030bc1f038d710bd7220aa97c661dc2ada310042a332f8ba68125ca098411a7002121a5dc2ee60b95505240c00f9b90fdcd640c2a310c45c7d4c0b807a64118801398181d654dce29350870b570af722c8de257c138dee43b1590d5c1104e76ee3f1a0056572032685d4c1d27ec6e1a5557e0fdca1c6f1b4e13a69508c80a042a065023e43112f136023300d8e075ca24621d85ca6856909a02151f97ab809038aebe5543c6d3b980244ac8b60c9cd3c85010043a8f1a28ae4b90b531302c2e045e46eb26a42b3)
(br 154
(k 8 16 0xe89019cc2433398dc3fc9168115b78cc3144824446eae378ae0311a70513c16158cc7c19a681a811681a2d5ce3a246eae3c8dc5a03a7bb2e821cefb4dbb2f82ac42f719b40a162e0ab3a18378d6180c1a18a7503e2188ac1a816f38c96b9019725f0738c32de5e03862810c7c4116f0741cc7015702f8d2caba9c62174d01803621203414120301474815500c5a0502677c4718341412ded216864960119b9d2807e9e4e6ee0a2767927936ed0c016e4b2312b076621d28bb9b4312e486ee4f02b8d966d2d0de691d3443a0719408c4369401c02da2da56713164e3032022d772f01a021d15cb44c3e278fc9a2c95c040673099b)
(k 9 18 0x1d8bb0959138aa7104f72891a804bf9090b24ee62c8021977410307c07fd5feacc49c4b66a2b1383559131ec59350ac6a312fe425dc1c35308a81a7320902591fa689e1d04cb49d2b954fc1a0e009574e8f839c482731055454590c502a700486a74909134e65e5d002a721ac955040e94092090c6a5c80487f6ecbef262218e212355c8382a18abc00ab80cf2526a4155155aca5048d42bed4a52222b0cff2180886091a83ab8021103bca68b80617206be2e4ac863117229799c21d9cb44c358184caa4d413310c5a31ce7061ccb4bd1745348682426810d4267e0b86ae62d137cd722885e0473049a70081f2b21718dc93812710245e2201358095c8bc45340eacc4625e40c29634264d90c8a16351b856811885c5a1685d8fa6ae9a2715c5a138041b3a4d1b8c4030085e06e4274046e1398b894e5f59ab81681018c6e7cc568e87ead26b1ce20345009271bb0c7d4262f20e05d150203474f2011b80f8dcb41aae013ca284e37ef8b9578b09988450bf6be133181070c40c5c9c49a3b030a88df8623713aae350980813638565a3f45274ae0181092512b1d8bf12620e158d4e66b08874890dc9a2a630e1026b454186b248590c9c1f2793cc026aa7030063135a749c0b542920b012ba1856770f82c2693f29d49358088153a75924d0706ab876e31a353c8923fe8512b219c41669e19381385fa710700c69a786ae2bbcaf9a6ad0c4e23b5c83636945d54228d6493983e445572d0d623eda66b26a483e4c243ab8234a2e4e8c3553cae4874d07c9ccae62169444c310891586735d3305))))

private theorem closed0_46 : ClosedState 0 238 (0x200000000000000000100000100008004000000000000000000000000001, 0x4114000104455d5548045510000000000000000000000) :=
(br 100
(br 162
(k 8 15 0x4f432986c4518ca80277115560ee20e20206239c516cc13c8a0e6e760ae3a864521004323b2a4623bc3002791eb18b46245150d3731f80a9534a205d8c38b194476060290c389d631086c31168e2c64491c429e6e43acc631d8c48a7f926ab83978f2592b99a299dc3e051d9c66c1d8760a0f4397c709b370c9d90839389dc89008286c1c3107884761a9a0081d1c4c3183d1c76008c681228ec54a200a9d5a171ca6a8c1afcd4f864d570341)
(k 9 17 0x18a0e0305fa0bf6cc76be1e86c7630c7a1b568280a033bc709cd80305a302f07e3838b335978647606029a47a07014275ac33300c2e1300c660184d4b3676527213ed663b0fa94519640d4b36179309a190300c151ae600c1504050bc0a2792c284a3f46b64672e038250723816144c0993cc205250260e56814c24a56a6c6f05850965c0653921643e2514979043c6717814050f85fa6161a4f26cc8c012382e774687707a680e6e4ba39307a01006340c2e0cddc031983af83d031ec1c672e1183d4e4a722192e95a912e0e3d6f1d89b01fa7636772f8ee3bc951c9828a91d876ee2199cbe7729062851699db52ce5a2871309485028c6a707e44aa5d24760a0672d228c86363d042b6a9494be722756198460e5f18e7a071997cc72f93c62c669b152e332e57c2f60a6866011ea5cbec60f9538188d070183d4e97257309652a5218dc0a25c0b1293459a619a5c1f206e4c52a30b8958d4e067282e21b50c032ca79142ba2d0c9e45050e64b0c83f4018285d0da40511feb20299c6d338151ff4a43130c600818766333899a42d9a406ee6736ac83f4349c8bd0c3c43006ee5e133d21))
(br 154
(k 9 20 0xacee671e85c4b1bd081e4d5109d218ecde810f388b99c54173394cb43d1887b02454f004c343198022e259e46e0d1bc6ebe7622734832e41a5f9228d356c68dc8ac31980db4ac2e7708b5ac3086a51d03e512311b8680ced4c7a0a0054a67531e85c3d0ec14d20f900602873380a7a0294d0e76c61d8664b1e82952d2ba13c05125d71064ba00b48743c1e828b42a07a7730b402a500462031e8281eac6993805463db684f3b770f8761f0d034a25f5591fe2fc828662d09a769d188dc3402468345a2b862011b868cd2a0a0740a8ff77a5530326d4f064de7643074012b1f0f11aa6771c4020f689ec7d9c053d1301c27958f8eccb1d8760e4a89f6039d8f83aee261342b84d2c022fcc6b248a56953b9441d228571d07c0fd314b114dcec3b1505096319151a86a505170640e064b25626770f91)
(br 160
(k 8 18 0x10ac50dd860a67082061ba745281648388d0183694f618d78ec1404c645e5acee24ba54970e9d81783938adc415a55c4146c290c52639050d96dd50fc025e03f4391d228c414eaa2da3e1004e5c4c9b314829587ca51f85402008020682ce0c4152a0280b0a720ec3b7b6ef08a423f4b3463b4280a2d0098e6e1a4e82a9b9ec520a2dad72837a3ab07a52b0f9661d2ac1c02ce264624cec4e096824629138f81f711dbb99c149dd28b842b986c2b411d17807ea5d5e1d1d8c5dc569e18ced2a31150260117bbb88098e8bcac2a930ad260fd230f)
(br 78
(k 7 13 0x2253a0ac74260c4ac430773c1ac617dc25629451f0c523426e0e58c8a91258962617c26176315843d537a28f8a69748d0ab8cd850bec62973488aab18807c926a24c2265f372cc1d1cadc2e0e5f574700e3134a5c13189342a6e2948d2f255407e3ab70b83a8b2e2b9103104098c7535f853933)
(br 68
(k 6 11 0x9c74a4c36851483836aa3ba3922490387c0e040380c66367717ad50f8185277388041c714d9145)
(br 74
(k 7 15 0x86cd518d87b19804e4b7198b77b19a6cbe07c50d8f85f656017cd191f286568513ec8c17cabe95c40181c02563d1740152819725d79886a5318dc965d479b0a82e3113602472b4d00286ab077191)
(k 9 17 0x10ec5649a4521ecc22fb148468a49cae0f921345f0fb0cffa534601fa3e4389ebc2a80c9d47b2dda55338546138870701806941f6296ec88d6371a666c907e4332c89c014920506d6060d09a270119aaa991e146db043f8a5f5d8a6469bb4c9c15a941d5a4711a1d2b2de2a8e44912451b46520eb2cf6168f42691c063e0ff9ee44a65cbb0064b23a48dc9e150cd31b97c2e006ee43173d0370e998fa840701df8490081b58333735aa85a51861a4cda8f051a3e0bf42a8d228a5550d4c0b9ec1fb1edcb4656c94b918c50b8dc9c6c1ec2e1f55168f50c463155407c9ae8cdd2307ecad929709719a28f85c2fb1b0ac2e6281d772b0bcd8070aa1cbc8f6d98690cc9ce9910681ddc36139228500d223a018ee7a33836306ea6031e99600c0e4d7797914506c1b06c9cee1dd8c37220e1e87b220702861751c0b97da683010314c1bb6af82a9b92e968c25b686e1437fa3423555f92ca75f10f3674bf5580437558068e441ca728caa7939a44360e529b64089a39552c2d02d2feaed19a4f61ca442e8fc686d0d4a029a14e942ecd0e4bb218dc8db4cc35492dbc21728d1a1b0dca94b459bc1a26258dc4e83550a67be113808f885518a6a3258cd347d0c0fc80cd6258cc4e5531418f20d5e89633831f01c0728e0c04f24b8da504c5b01358dc1307f716466c550198a855ecd896136a61a021768d3655034d2dc638b4e40ccc8118aa42fa3d094a27850750b5e1384e37b9228021aa604c038aab9107770dc664d89d02630b809140fb6acd1a3cace6c8c0768a8d8a362fb2b71)))))))

private theorem closed0_47 : ClosedState 0 238 (0x200000000000000000040000100008004010000000000000000000000001, 0x4115000104455d5548045510000000000000000000000) :=
(br 135
(k 9 19 0x3100aa4a63b1525e3b408c80a84504808dc1f396893b32ccb368621686d79508600a9974ee94179d86d2a220242e0b44a942676323d210213b0b28853054680fc85ccb933b210f4ae0b030b407fd480a763686018062107e4bc12220a944cb210421b010c80557a107004b5171c3b46ac41d0371a153c8ecdc220e3d18c5a2e81443520d8145a174506c058b846379e093b011c476114760aa60225f368d1e8228af2069a45814191e8c54a4d6387fc454594654529152642973b25c06071ab8bb85e2d06e3b1907174320917808d901704a6593b2101c0237548858c2c95c0a019a9780212227702339a680cbd8b010ee9b17cb884642f048883277028dc19531783a281507108b4070a8a51422637e1e8640baa40a310b28c08b2290c85a3548ce66e018c8594514010420212191155)
(br 190
(br 158
(k 7 13 0x5c7a0f3c8d5354a024d8d1011e9dd3417008ecae0bc581436451505e36c306a3d39d6877162a32014171ad30a88662452542eb33d79030c6452b8dca411459d8458c634c71ff5146de4735f813058da24ec8b451907)
(k 9 22 0x25371c925ec7a01a187319028bc62632281a0300c6d0d4a5206a2c620917854a10e8bf2973874928a35a78097e0fc874024904817f83874029e27e49f1605c34310e8aa18074f1241f904a2d09b8922f124a401d5c3e124143278231b278944c0921a2c164f1b9a8c809adca2d10b9088c2fd1482d171acd00496944f038541504a07e4fc429a190e8d6341fb22848ae0d8a8d5040a22760a84486048396e3d538d96685bc876b70648616ae7995c32820610c2219030a84e2c012a81d8405cda74823d23002191b065b4370a98420f28a64d8c224a01b344a3964c36721fec1357e06379aae6c86cdc7be680fd984122f031b0a88cf4d44d8d84f1904c23c3ba610646e0e9058d17263e1e054dc32011b5c213078f4842113c8a1d014d064310b88444171a87642021204a4ddd6588c3eda1a87c3c1c010147a3507a7801294500f21010910d36211a83aad884a61a242e3501426b11a85c940d92838cf098143a9b230945c871a761ffa3d1a8187629588d4943c00c142f129d1edf8821fd9854e350483c414d8f41e35b100e0ff83d0d4a26ab660040cc2234589301250f8011b1122c9d370480c0d8bca444a5219e83a112280bc87e0ff2947e0d8164a062d03c76130f8290581a24241c66540f1081fa3d3586b098d4421e9e58a282e6d07a2c210a8488946e08841cdc0764c421e58926411e8d4421e9e468d5142e324980c3e17b31d80a210585c76b3a577))
(br 133
(k 8 17 0x290f8d4a921d900f734f548e605490ea2d6c2151a049e05770b649432782c6a0e93c0d812120734ec77498d40f491780d73409253c94210494c630688c533a8a2980d85b68ec941e4e83f21b2fc9b2361218762d21d2a2c9a528764bb22f90c75fdc9e43f21543a711b73095461798eccabe60a5b43a0f9d5b0bf28102c2a351d294355b7703f28121a94ec84a56488c361e41e9ea521a7370760a00b08496321818028a248ec59458b2fce61783a49450126c421788426316d03ca635a30e62128a044c053f4d136a6e286b65489a6e1b0745e3721a75708a523b0788438d284ada1dc2c27162f9190854a254a914688648492cd149d83fe9b5e473010eb084a7313406093980802ae1094de435712f11)
(br 137
(k 8 14 0x2cc712868bf1b2dd64ee211a83531ac928c8218c4a2378a3193c931d88a9495e42fd7f2793b98ef322a69466d5c555e81e4207928c67905a297a792983c07908940b4517cec8376309ac6278ef3dcc43490162f924a2ad8495fad88431442320f2526d49268a01e4a95216696cec443b05a4c0b490bb580876711522f92d8c72687aa524a93b884654a31632886a0f43094a61b1083c5f90a959a761daa888a82131092b68607894b66301fe8a020743c2a49884f40da68ffaf2222d9168c0f8c56c2aa50b89af2215747)
(k 9 19 0x3197cd9c4820b0a48a3b10a6c542f2081ec62d4081421452505e3629228ecd11d91495369a0d8420b0f4085d5b451de94178db5c82171ab35960514a19e83fe9daa48a2fde45300a520f79c5094a2425e29a08882f0290e6c160fd8d022a2500b3627925024a0b95254168a5caac35f30bf6b2ee07f58ee71748d927981f32a739ca6d18a926c5da963156ba5b24a28095626bc904440503cba1501054b50d5c0848a21885ee6cbc16178169e813185df331a29280b10b190c816bc305c152132715dc6414a298c16ae8fcc6b60e842010ba298cdc7a27988525b13d03c60421f16610b9b8078d42e8e559b0f61e427a008061b80574c2a71b950849e4db95148b0b9b9d89e470a8b4151685ca43a4a1607c0ab63b18c76170ec2e0a6b84a730bde8a42cdddc40a281552408a88e0f0ade88a3b964e603631348f16024306e1659219da09528131894163b22c8e2042c94aa238144a9a6e1896cf54e2600cec8b370ecc610a2c1e63408b50c2d375b35a9d5c0280a62524305d36204dc2c130082c1301654dc84ec5b31442109daccdddc0294884f6940be4843b8fb8d6c05b54ba4a061ad3c42772d190d)))))

private theorem closed0_48 : ClosedState 0 238 (0x200000000000000000004000100008004010000000000000000000000001, 0x4115400104455d5548045510000000000000000000000) :=
(br 156
(k 8 15 0x77b051b360d86a0f93028ee171346a4f698506c2e006371aa5658142e9a12208152c3ff82c8d1a817bc538588f040b19854625726b99dec106a1e0091f04a41a819be1403e48e9a39ae40c2c257c02416da36291986d1b658d40c0367cd3909a1693047019784c0a154d002bd4d5531d1357de1548d62c703c522a1480f927ed86be1300dda0a9b3609f71a05658a737240f0057953b68d835036719806890b42ba2018123301808b806336729007fe98c4661895efc00634be0f90aa6877ea695cd74e064b39036155502a16ad03c997)
(br 108
(k 8 16 0x8b0180192e4ddad136cd24236f6498f9b48b298cc0339904de0b45c9e28164982c5f9089260b33844548eb608c4801894b4583e18c656c7b498842b928c84832332984a36e611033916d1202d340c0257d1a168e864b89710b7563ef2600decec3cad81621084160243088544b928555cd91299819c9a8461c8231c93ed0ebe1f0840344af849042106606726b27ae0d91c1f92584a4700c48c6112b8640b330644d17bd9046a4a04a36161f1a9835a3c9cc6a6d8d97043093936cd84f358c8042f40b6bb818aa0d444792b98cd6320668b142fc8584a6a02048046e8e135b29)
(br 84
(k 7 14 0x6422494428ff03392b40b0b8075f469ab2617432116c2e05c2ca494bc2b81a8d04210594a290392898374b80fc43e170121101a2c540ff04d091503fcdc96098246af21cc6a2a04838425f12818c9c81909824d24286360eeae3709b241c063353)
(br 72
(k 6 14 0x39012721a82e6c0b054d16d54048b006b90bc12bf0187ca4091a95fa31935f029c82c1c5f33006335f518135f29066bed70ba5)
(k 9 18 0x9203695b13d42625204746392a7156d160642f93d9bc0ab61745fb8ba4108c82039b2a5c60197904e463448bc2e6a532600e4b7b230cb240fd9cc2e25c503f4dd0d231ed42bd8de0bffb43700bda17146f07e9c835010941ff31863172f808ae8e12128dc620084de41c5f030940607278c847254b290b0014d2a80e5c46004322d039e65c8e5225a24310c97c1c0903fd1c06d498505b493c62f6070c819c8032301462f213ec7b5ec281fad23d982052fae9e4d3964222dec6a171482e4d0c568256d163558a34351cc5e1f1aa4cd63103004b480662f601d68da68cce403c9086c918252132624c0300c311f0909949b5ec0335395f17ca101dbc5f4ab4e5828862a815a403b056d2ade4508c37638241caa731a87fd04d01091984f057ca42d4c71a2c05014dd5a23804256c111f01c661f915c00828bc660ffcd97c029050e2c4f349281846bf19894d40da19a44ae5170dc967b004220609b3c1c691501faa920c982790c24271a5235973903e938d0549e72170981417decbc0a58a34d50c0a97814194083f42f2f4651679430577326c6cd8860937886015b49fe0b815bc1fad24d87c0702ad8de015e50c331203c58988627e88d7a4d04c1cd46c8413007030553014324229a501c9b76828d4072940a061a8b92896db37b243256b34be569180f36520b88e5211d421900b6a5832060653d160e722586419679cbd8d8639566c0c8196c8b2f919c8d80e0fd9aa94a517530b3b)))))

private theorem closed0_49 : ClosedState 0 238 (0x200000000000000000000000100008004010000000000400000000000001, 0x4115440104455d5548045510004000000000000000000) :=
(br 78
(k 9 16 0x1d6c0086c480cbd409bc6c1e3088908365f044142a3316c2e3493c04bd2254d2c5b0b8c8b64f34b78120f34817ad83f203399a6354c0a2242720260fc9640a17239b2340b858bc948d4d85e03250c81a06929aa7827e93cbc440a008cc1b0e6031b208148c6b36a67203f24bbd0ff4de1926c345907e42418436f4f56f2345c8b6a984060fca98641ed216c125d07e4f66961458880fcb0b74691b0243269594521e1016031024a9713558220a360f6495bf70f82c196d85fe0580e0423ba008b9c83f6569646a1f0232f0983af83e0a0d66c3264888cf0fece4cc0c06a05073d854e4165519afc4a9948053dab89257334e81f4ba2cb606170691cd415c0abe59070640c6a00c220a3e3d99a981f90280a1b0bc1a1f9890220a062b46c2689844156c1150874de3e3a4bc5c1707e41a1640c1a15536902605390f9020701e2406361709078f2b90645c07b74680a1a0935214305fca04c2c5e09a7844e40a0150c1f610ba041287d3d168103ef3c3209a04c20b2786826730fae9083484e255a425f2042f94585b2c5767a2c0fcb496c330a8882c140ea188d2102a2d847c45866d20080c240a421b73c1a5b0b7753a5)
(k 9 18 0x35c2e2c8f4f60b814de50854266f54ad8b6034529384f642360e77429208be6ae335fab944d897741a96d37bbea648d4331be11ea780c9bc46e9e55b368008656c2db1b6bd4e41fa0dd6d12036d864f4843d0be437b1873018484f4c2bf56c8c6c6aa61e1246a5f078034d3992c6eb47a59cd1ec05bdc672e2dc2ad7059184606426a225b4b627dbbc6e2f9045e16cdef72f098669b6d0f395989e0507ec6e0991d86731797c8c5f56e586f6d044c739f18dd6c013c8187908d801f18395197eb525a4231082c24866b442d206d010b9b2f8d43d6c050597c1e108fe46a0f93c92b666ba596358b6f530071320825b407a7814a6690f846350f8155292060872d9ea90287e2c549a4045a050181fa236dae1e0e13fa5ea056bdead8426d1b4720b03af56c6d8b6f5905fe1b4842ed20180f8d17ab56e420a94d7a16b61c89e4213c8437155ead86b16de7a8659801b49bc3e1a56484140b2953a5084b21f1de427aa36285b2c8287cadc5528f41cf187d4a3d2122a983f909e72230e422f713f446431b628099753c875d6c3e610f05e17bd56c3f91b03f5c0b16d24145b2ca8c461fcbdc26ad87f26f3582f229bd6d2415aea6a529950de9e1358d160fd8d29fde18c7f2224dc0219d70065e7a2f813634080c4a9bc24f4e40fbe301f9391f0f1967200307e4f4e414b2a30c60bf2c6dee518d3d6487bc318d9d751a7908d43c390cc8a4107ac8d47c4f0b5377))

private theorem closed0_50 : ClosedState 0 238 (0x200000000000000000000000100008004010000000000000000000000001, 0x4115440104455d5548045510004000400000000000000) :=
(br 194
(k 9 17 0x46ace385c009d819345f2cab41b2ca6c7a5f3bcae29821b25d18ba17039369507dca24324b22402032f83c36675926c0a7a5699c361758aa858ee05e04c4a2d5de6b25fb10280e3645806eee10f1a4ba8b0243417c6a6f4476b0974de190b034160a1160a1a6d4d82799ef4d2c21647c89ecb3482db29b58ab7a54c1e7622d6e5f05eb41f36ab414ec670ae370b9d8381a094da685d286128b2d642a098260182426ee17de33872090a839470a97c3a6217ec2ae306a685bbd1c94d3c131281517e9562f0b9c94fb59c2d97624380c2fea7a2c1b96c061271978649eee1e3094a390b053d2115a188dc149ff0bf4c2760f04a17eab4c27736025ef2c8d83e568c552c8bc7a0da541e4b2e20795ba55956aa36171bc1a06af4140e098c95c05204ba9e55619b929562f22855cd8d84a0d51974a6262f370c8251b3d950aa2f1b1844b2f250f588aa5917a740309814f44b25970b23)
(br 202
(k 7 14 0x18e7203e91aeb8262f0dc026a25003da251b09f605eda0e030e7c565dc2c3e1e2595a02c126d8d4d9cd88109846d62cd1a90c2c3d4c178584f0b6b87c846114dc9544a411ca166100287490f9acbd5641570625301c942d2c8d66116035b85f6b2534304f070080c2fb72ac81ec51b17fc2c5c95414beef2582d96407de0f1b12e1e7246520a58aa6257795)
(br 154
(br 108
(k 8 14 0x13c1b93c9a131bd227b440c0fd16c018c90c4f289be548701bb9782a06928dc01066f46393da5bc07e5b50d6ca96d89744240c90c6206dd350b1dc16357090c1ef8464d14aa18167734a54cc2206760249e569d8f257350306a07e974352e9a53c3e06321e8ec32336f0ec443190dae9e3b1720e153506f9591aa687c1f15c3fa065c80d2a4a02e63680917f4eb8122f9509e13a90c6546377025bc6b189dc0206162b88627c9790e7703f25e69048fe4ec953186601188629e861f2554210c4cd2093b1fcb9c486dcd9348e1a0865901f7ca16777b35004063b698b)
(br 72
(k 8 13 0x1ff6bb655a391ae333139c2fb5c954dc5b4f0b01d00f8ac82fd00473390bf6342e0fd61b1004121316c056d4f05402054480da4070285fd43c480d64ec04827d97f4b69e161f1642e1ff01f901b69ce3796c26b2b10d719168117e5ea0d0b8c4b616774a0681a1529989125b529b85fa05414b2722b59c0a0245e6ee3a113662a2a56114a620681aa5312c8bf417528dd4c8b268dc2e298142e12721636a2c05298bc5f60092ce7a40929812014265d4e5fd0240a0b5b4f0245b458a21fcb0a79d2048b41b1234ad80d161316d16034f0b953d)
(br 78
(br 76
(k 8 16 0x338022e979ca4309d6b6b2c8b1bd964309adc34140986fb826c6847258356f1a27cbbaf50147c5ed09743213c1435ea170184a0d0c8bc2e0e67894ba1901c1f90ba04ba0b8c9789e0a13c14379c2ce107e6756f290cbd4682b6bd5ba1707462111f0bd075b8fe35360c45e055b8fe356426ad6104f33ab51605e50bedb5eadd0b8cf8d0b99d8433a044fb45c685d623fa22059cb6032340fc8ccb6be0a01e345c07dd0b53)
(k 9 19 0x11caa07c95c261a452e81a9b0b8060d4f0980818914020a8b098685eba6e459145e1326f4416de02d1426322c8880fc9459606ad80c14ed0a3ee3ff469a85c02b6b74ad16c3e8d35054224f0fec0d350517de8a1801691a4090fe5844f3482868225b898d41a098bd640ba21e42f396f054120537a28da613548e1d0297cb26e08f97aeda85b5bc054480c05a445348c8048048ad2c2191a814441fa2044c27c491a0a73a10c836a3fd6e19ad2fae8574e9cc4daa03638683f90cfbbd50b685c50b683f5a4a902fd2d20d028480e0d048d2090317e2602f4c585cd50c068e6056d74817289c96585b619bd37800b085c812c96dbdb4320fd0b0bf46c007bd1fb0ac4be0fd01d0e3431408e11b4f5c916b44f188028a2c88b570d6f164068d11050de03814029e17a151fc6b08885c1fa0089a6e6f039a5adc7f1ac222308478564b709b1a16414f77a0ffab8571f9c9655b4e86123681feb0a2f84e1590c8580fd10d8e875b06cb207360d80020a6f90d6d022011b61890cc32063690e2c43308bb4805039b7a49e81034011b02b08058d5c8362400b9ae407c35bc589a980aa697fe860b0bf430de9e60b1e79ed10593cff259269784a0d0320fd150900432018022527f83f5a40f96d42862507f259218d41fa0b131b06c7309a1339c68d8623e0fd06da2f50f97a019cc22daf50047c1fab2435367))
(k 7 16 0xa873824e6590b9c88c2c862fe59e8260584da2438d5697d4c0b098d42f964f616cb00552c23557c819378592a2fb59c1ff06ed2298d2e31881c079713ee350c0a2983a0716d3c2c9194d826e864d9e858ae188bd1fe028482dab84c9e7a3d8be1fb03ec462f4309431e976b785f78442c98486361f0287ae502a2dafdf96b195))))
(k 9 19 0x6380de080901b3815ba1b5f6d4de6bb400466dab2024f6b229673b0596d012daeebe1e0cd7ec4014bff6d3b0bed2a670dfe332c99d3617da54f417588f5ae0535164523d0740e4ffcb815de3621e248e4b29a6c41038bd365f04c829a26c4c829e0cd8c9fc6311b09a3b358516c8181c672fea6ae50f23294355f2554b36b1334be13b12734dd680f03591b338067a170b0054d894e8cc29c0e572f8d13c260b9d82928f4e6364ed04035f806660d84c3cd467017ac80e2466414d1129a0319afa6c072c8cc821cc3e6cbe1d9040d5c6c0191c1e36d7029e876d703329dd728be3614814ee5cd40d149040603b953c4f72878326d0bc1c96291845e5b018a43de2ced7028c23b2d9ca5e0504f3b77b696c5e1da6c14a427fd565f0f029e8b60a80c0a333b411b1840ad7352510415209294c128cc1cd40a2eb10b2339))))

private theorem closed0_51 : ClosedState 0 238 (0x200000000000000000000000100008004000000010000000000000000001, 0x4115000104455d5548055510000000000000000000000) :=
(br 150
(k 9 18 0xfa1481189480e010f9a44080d34620777713244e8380c6301a74beb30a910d226868086e2711a0e0daf5f2bc5f6e214202e201ac8f802f866cbe1cc3405c48cac0d15c6ead138345e830701fb4d2c818e309b36ef06e0e5f5f87e8cac16e246861880c02112fb2e54031020313af85a445c7b0b8160598a4506170089137418c4ac1c060040c44ec6906211348beeee213ca85862089a42cec058ec52be2e1b8ad9b1398a0c061ce0d020256159b46e1c4ac23363b0bc8aa80739378c64f26cbf9e732095806d2158ed0e95310885a09838be27038309c723d518b9980bc1c2c0eb4ccc1ab256419a462d74882cb786502310b8f164221908713054a8da0559af0e60d59384220a9e312b0596f0b418c45d6c93ad51b5bc140d02abcaa8724402b216563f9a11e0e8ccbe56dab26c85e5b1880d012b0b308fd88718341c66166e87cac07e43b028305f022d0e9a50c4f2f4750256daee066bb854a82a3cefde098062fec6e16b28d17c7c011fec87164ccf6811304da6c59c671b80e0d1b667fdc835441367010346e672598813592197c09068281ff3390c096a8f80887bd0dcae0e01771dcb2e333fc1f93390a5b055119c0d05691d22c624b1440b810e80c18910d3381af3119c61267071901dc7402672f85adeb5862673029981184c08145e69318c61d2441c645d31874cc0c188285e1d058192c1969164be31070aeb20287402814d2f944240523433c66d0ec8889d8091d00a441f71a445aee3498c219ce3439c1c5f25b21866e5c6050116f72e3064ded22b838e80273673b1721)
(br 162
(br 158
(k 5 9 0x3ccd8772ec5006eee10f7240e230b519461389a02558d4d847a30181fe79232b)
(k 9 19 0x84c706f7178281342a2349988285b6acc0ba1145b68f4c43181dd0f81a972552e1140d8bbd464612eb1dd6d02a09c0c0e1301fda78bf6c775b4810881c071995c91c255ddee89fde2d23250b9483e40858325b2787c09b1cb8080486a843203024058c090cc08e85e3c8c8c42f1f9383e973d85ddd0b17a78126d8fc2e0454010e8f20147258193f008bc1c248c9740c154ba0c825d5111062318440ab192e89ff40d128590c1294241012b80d8c5d920a0063486171780702051892c470181486070bc45c74220c860523e474050181cc431858024a5b3596604121a09e811f1287f943b1809ae1f110945c630985c070b1d191031a174780126b193c1425288069e22ba42760ec62162bcec830382a035584c0e7616c5630238a81cec2d8b022bcec4e6d02e5503858ecc5020a4b89a1a5d0320d0b0283f48f97b95617c96c2198aeb694e0c6bb0d7185824da0201c6463278655e260641c2c7463053b21771467701c4ecd6db1598ec411391e7b7282d4276a323004ee2c495369df9ce42da2c504c7ea30740a5d168641a68b15547eda4a9447e011ff86dc5775981d0880cab1a77029de480753844a708ee81794bb0285803dd1e49776a395147cabbb32303a4102b69425d9593250dd021892d02018581c5f4201c224f9678b4d50585b633b7b8e876ee32076022d5b16e04b70be41ff368c4145b6ca04190192aaf1a7b0b015ac121a1631ada230025b2aa92a418828bc26da234ac38da9550a0434113b8140c41a590c40a69b40405113b5d212b))
(br 90
(k 9 17 0x17c1202a043a01611070298a04a407374f25f035b8b4643f16814bed20e8b4810185804359615e26167b672502b4744c1f341898d02850302b488d09ca8038dd70247cee67190bc0aba169926707c6e03561b80556005b6c4145902b34574d4eb980a121a1782c04c03a92511c86b31a2a7742f907e7dc7417944871a348588819449e41a3725010040c838be347c3718886cf18b6c020609050051d008181c014193c12076d773b2100ff069741482472f80a09014169295c0a1605948381a5d473940a660f7370d348cc141906858e8986909014340286824529a0296902414181808be8101242938d02467c20484502076d432dd0a109d8635ee100a2609805cc0d090daaf1ff873b92ae2635460b5f01d1889f2b3803264a04ebbd8be2e51a275baf8842731052083205070840c8fcd80c04a33724205010951bbb8850a395c062680869e4039ee15624e538c502a101402b4eb51a0b1d33a044c09c6a3cce4699c123e325d05ae61d408244b00b0de210e0edca16f14404eda689828680e018b5645d1f02979083710a14f20d071ae32034b70d569603835ca06d58084b15eac022584c03861a15c8e894d35a7586f2099480d1424785c31ffab4dd8db3050d621111ac2aab98d56420a0701a0a1d9d1f8f28e04cfc8e2101091750283088fd42175070a3b508080310808c978ad008e40c6600b641545a3aae030500c2c340d5d412523)
(k 9 19 0x22198457c0108859c823a04bdaa0089c68076610611010185e2b1b0a414b817f4220909c6a5dc3ca176106d97310501caa00c0e7fba135d826e20504c0abb38c680a811751c7fe1617812c320832330dc66413f0b1d0827e51150096d0b819409788e12098fc6c2809421d4182c9e2905064891f87e011b84aac0a4185064822f4685889c9288d4080844014a9bc64810cae831c6bdc74624396c62325d1300c2e87051120e218fc0206122ac045123e50612ca2de950998828c612190040c013be41c348400486310d13048641d172700e031983222739041d131fe48070490567ca1f8bc82130b4b803039f84c2f97cb9c949d80385a8c3a2655710810108827cf088c974ec5a03a046213c03ae1f388b464ba26006b4250b005ece21242ce088bfe4082815472583497c91cd8805ef1702e3c0341a04cd01875022a4320c396900c024714f78b96e8507fc31318674401426c57c397702ac61d0e417ec680bce1d20d980a5211172527162190b01a0a1d589190d960b82d028e597cef70160d57a1b6d8bb9081dc16262f314182283118080d8d1d210a91a024e672cb251e4222d0eace6b382a2d2097cab324545a472a1382c467b17a16af0d2064e7b77713d))))

private theorem closed0_52 : ClosedState 0 238 (0x200000000000000000000000100008004000000001000000000000000001, 0x4115000104455d5548055510010000000000000000000) :=
(br 58
(k 7 16 0x1089c39534a81d630af6d00a6c0669278e8063241864067a418649c843c059551e34a2ca366008034935916f466e20a2102a093581ce431afce4963e13a37091ab19a4843c5c44b080c16391a44b1f01d5b0bdf9c60d8935c8927c11654c19409bc027269210f3b09fa5f168d213885e4ba29051a8920089c523e21532b)
(br 64
(k 9 18 0x1144321b138800a589c2d8a0702e8a22a1b144f2e10ef58a273d81dc4174798ce29323e58b66219658a420a285b6021d20a45021049c330197c64921500e323106e1d630cc88b6e29e160058c332d874640058db5bc8107457f802e35480c2a72c6129117210f091174d81a032a86245330385b8964165bc02c6194580df65021272008c40a97a18738b622e05215302a00a040c849625804142f04802c6310046fd1882a988101804843c08a636153019082c03009843d64a71b6164b408018d479640a83f40272421e53271b43f909914051a81d02c6ac41dbb478554c5d0c030b9bc32250784253590150e4cec05a0206070cb887722218325336944ba72910e38a271d210330081aea6cf227897a6375489625e297de484b238938a444a691d66712198a5b14a1e6c8721cf676c52113c88004571b9c8cd92be9113e285f27008342c2fb712c8854c14ac1685216a37100813408c4049c92d4697208e8a40301270a87804c646a3a5d711c4be591025e0302c1900ab849c8782a1d009841fed6472da0a804061e43532167)
(br 112
(k 9 19 0xff8163742e414d9ef1c072585f7b884f18ae89c123db890964049644a8a8110c1f9b10020912e8e4b01bb6f4661611c02d24e7b711d2cb45418c4cb1cabc87069881a9ed2188022fd21b2c6e39150966eab398043102d6d3d7484f4bb03fe2e8f51b15920a45cb227176da2b1c89c12948f5361598c34862e930b000958685417260e5260136a044e56cb25c50341f90a89c0116965966585d46964a1027aab0b518e7254d92d0e6e034ba82029a074024b25288555724228c4352600e155da2e0a1845128a416310d1797b100443508181a06e2e930d4720c8a431381de9ec0ee2418868a31258af431883ab6561598a39d334cae317308697e6ab0729b4eba79a1c2eb715219124c4092cc714449b92ca44e05aa40b1089d150e545f5181750abd5a863948b2419afd7d365505786a189cdabe64cd95a4715c44fb1838b2a09d5e395f4880227198e4138cc0e8c5c0e162b84c854c2254c06422b0589129858032e0b8dfa3101a44966921390f60eb69083a832297a73b18730d453d90c888a8b6596c2e4185c1d033953433b)
(k 8 16 0x12271079bc348db3487bd8ec640c0c819989617488f4b404a441898c031f8a59c9d3c3c2e2d05dc41c0fcd241170f09c3b55ac41958c08bc899c5401998dc9a5b37944332897a69198c93d06020d44a3a1bc86da03310344e320e0cc5802271bda491246f46a04a446abd71ad8be5b1e8198a2c5431748e4011a90c0e9886402469b8020303d78ece41d0c46e122f009e878016b9d958964b90c3c761692c8876030a372b77984a98b82e6916c9e323100e726e0e8540700b1865bc0380cf67217271ecb6030b84725008240105c243ce41d07d8170f29c96726e7a06fd6bb8a54d7139b8c896ba13e59ea12e9b40bf53c06e2f65f2b17c195b1edb52a17024e6170f536721))))

private theorem closed0_53 : ClosedState 0 238 (0x200000000000000000010000100008004000000000000000000000000001, 0x4115000104455d5548055510011000000000000000000) :=
(br 162
(k 9 18 0x11898fdb603f226db1f937740716c6307d8f4646e4b238e855288fc1f92711851271a86de46307e4a21d071447edb4707e6888c3a0c8bc6d8c19418fc8e238ead81b835103259e83203155e4649654e1d033d211107e550a4dc921eb7d7e2251311501fd26905449e4b1241612c4d6d4e270122704f2e213b2d8092416c63a124132a8e85b143b018040b63970056c6409cec9a1d4f310761949b7c76043084f9718c84ba76020ec25be5385aa802a20c812024f02c03b6174646f120398c76011d3f1107462010273f2898858a8f88a114981a4b1c89e5413c93ba6245088b62d81a8a2f409b844064093ca9495e9313885da062967b293583129a7088364eda5625844560991446d100b6a5422f08a44501258ba220fb3b3b40e65c74062b3b4ad9828048089cec0740627153b0b02802048e872d714a889caf050fc3a05168dc0f190b6302a31924b91f91cf4f379032587a4c443848296276584e3a03ec14ed1421074c607a0ea8d4211485342272f169066b8eac45a16052b17)
(br 84
(br 64
(k 8 17 0x661f8bc82ab3904709208326a723a0241113c22edf10f0c9c8d41c192d0a2122f1a87e6de11500fdf12f8f103ecc2172a3512c2b864021241030759eaf1699ec32ab31aacb5cac0c81c8cdb1b804c50781d83f60462722a0d1020b118a82ff0f6f258390b19091daaf2058481689a80809891b9f8b28a5e18d02020b03267864ac36a1079c8e8990816066212b2d8e87b769740fd0b2d137104c034686a135f9700b240a858043d660885fe7b2b08a130b03f94b96cb46a72e2520982402110021fd511687397048e8af0fa32bc521d01f7da6d1dec84b316080f4f1303cbc1c86c194117888740c070e84ccc098bc3d1cb11781abf39a746cb42c9501d2a360906206012ec740245f721ba34b9c878f20f03efd66e325e7812b36d8e4111b3b6127)
(k 9 17 0x1547e07f4d64d179e88249024827219d1aacbb2a0d4121e5d0c9d8790c83c1fd2aa583ff1c818120f2080c667a3a1a8bc4b13114894e84bc86a092293af2320e0b9b47e3d078e71e9ba9c226335406630e8455c1c9e8fc6424d5019150479199a8a82a195196812168540e231780e150684b785b1d00e545a32038192d03caa585703b548e1e0e61ebebf15064bc559e81d55ca9b5b600c3d52e6079f9cb481f944e43cd4440b84efcc2070f474070a81251098e85f542f048d51ec40f2e81a3517968d90bfd3c1c6b9b8cd425925844955096c5b9d191d2b01232330cc39192c8e832e764826511f9c9641c150e80e1d1b2c83c0f0d9b5ae5d3481889d90815168dce42103958122b02406178d41c8c08904ad463fe8062b00cffa36528a11cb41d06a841d19070b4cc450c8b4a44c236083c6203017150909e4aab89e220b692e4f3cb0c5e41048d8098e8a45e0e609dd131f8bd3c1c511893c3a2ca35547e06038bc261d470f00c9e07e456d378886e0d1d0916822048db48490e8b40d06548d00e2d55db1b4667b14bc414834320e360f1306e0d072f80c6997457101cb207d803698d0447e721f8b63a098241c2f09ac41f7ea1702609071cc82b1331b3b03a0da72122f2091c399c8e87818210d2d3d27))
(br 104
(k 9 17 0xe8511d35178383f1ee0a04221f9a8a8b41f8a8d46e330098d8501055ba0585f1b0b020481216930f1f07a00784ed270a0a078447a258441e778310f115502a2f0f029e85849878ec245f2f9200e723a2d0048e70a085a5e038ecd47c0d0378414ac384ac2a0692c66161986a330750447d43c0b4630b25264d828f52f6602a342f2887c1bca2723a01c067203f27217f9f95457358de142b8dce47c442c2b930f012022b5421505978d66c4e87ce6ad011f8d71d02e0419008dd8c241501b48a20483c04d4e423053b06f150e8dc245e933d210050eb18218d9b148024d828a46c1e7615c0f319c864545a05204031881c445a01c44623b0ee066d542c0702c1402077bb0a1f078d4c14680a0ff8d83c2e6cadc4319c6146201d52971146956552ac7f0ad21e0ef850510ee8122f0f2bc3e2081c3f1d388b42c288061414e4179c63566be560487c3f0798cbe28904742cec0310479b184454031d0f3d27)
(br 108
(k 9 20 0x29a3709599e9d358226fe12ec72098bc120ec68cf94093ef84ad84090bc623f333c8642cc48fc9a410da8d1aab550da4d091b49a41a0e49e8123312c660192d6504088646624f0ee964d40320b0d5a13199e8e83a4b0495c5e2a8fc5e226aaacf20d8fc2464dd5f8591d5706356326a0e160471404afc723a31408acec01018bc1317cb8049cd849e3a198525c0117b0889564b01e748e00a74bcd6092b8d5180c98d2e091303f2733192e1fe84a78bc220e07dba0fc9f882a25b882365946aa80953e49acb2209cc74f40c830f5062f110ea38593832310b6271eb19a45b191d0a913048c81247198e60956a543604b0c7c6a3203824dc7437418649504fa5463e02560191fa6cacd26303ecb23a167b0645485f3632f737eebd437e8fc280656c070a720263a0139058f83f4013d8e45e1a41d51e5005ec3f0a01263191d0b273b15c3e0f4743944988642c63059d8c60700865025e002c676953483f21f062d53d0d81d720197866d216e6178eca2630190eeebd4e4b26d0b35112109c42109a84ee65107ac618b4862923a084a23f6306e7edb349881f95424d31aad813b1502f92b00256c21c23ac24f0a8a50400cf482351d0cc6a1a838553c2c03f4b21f0907ade1913c0c3e18cd23a156d0b1590c983a074e68c208e8bfa413e8a4c15290ac1d13e93b12ca709d1c2bb63509c6626ab0b71)
(k 8 16 0x12cc56d0208a04dfe11502f201b493838df92c8d5ac977b1415217a49c09988ffa204267fdef04d0208c28128a4e52114ffe42139a44231403ded798a05c4e5b4392148c39139081daf35a85c4314d96452239302d26149a4424e05f7b39c51548aed0b7103b9e6903f26ef09ac8c08a845ff62c68dcf6af71856d2b08506010221d2337e8211327e8310e8dc037a0c52c8a011fe8722311248573c91bbc0c6423a31130093c22468842ce5b4069c43907d85ba5672bc26da5c136d92c9eda36ca21131429c949d8291b498841e775a22d4b3a48526adb13d)))))

private theorem closed0_54 : ClosedState 0 238 (0x200000000000000000000400100008004000000000000000000000000001, 0x4115100104455d5548055511011000000000000000000) :=
(br 104
(k 9 19 0xe4ac2a4300b02314694c0ccd97cac2c1ad88a7ad46803627a2714dea2dcd4398a849caf8bf01a18064c3c5d3191e231b0113485ab66c1c824d2162f6b2bc4e5f9d15f65f1580f426e20474020b930f8501ff01438641d0384431864042fd854010e854b7392bee6c24008fc3a288543206732204af859220b930f02416c302401c243c048705a180e235382ae7cf6205531f14403cc26d2b0112c6a3a690b002a21d0042a055b47fa190b01c3686c5e6114d420a1239818081203859fb184b51691163e6906a3e6d00a0f9398bc0ce914c1424234a616e9308f814ac04050d40d3607ab0318d42daa02048d4747cff84e40e6354d7a1b4981a4a61ff7ade8122b425b498cda2da28a848e0305415bb090468a2e83fe07d95b44090aeeda20091456d10a97e354d260a049a8fa1972008d8077480918c602432c60eb73480ee9074646e0d40a3e6d00574ace969e1390a2a1ad18c5f5d0a8280a1b090141c86c77a42ad20382406c77a5a4d50e1413645d26f078082a0707d081c90c1fc72228404721d6109244790cb74be0906419dd91013d53637150911f7a80a99baf51b0b11a1b0b50854725f07cbe1d30848730d8eb4c2eb83a51049aa3e2f8e602408ac360f0917da42c9cec0b21814aff7680b1e0099b234990c061b0b0f0e6093a5ca471a1f21c122bec6c9b0f0b0120303a183cd40a76024f25d1a8148c1e0099b0f2e8443a1635028f9580a026357c160f24cc68124c3c03c2c0a5d1f2b05ea102974ac0917479738d07b180563350245f0276022340ade81d7c0a1b09ab3971)
(br 112
(br 78
(k 8 17 0x746201a3e840304c1b9883ec03c21a0342580dacdeab07da889623fd6ebb062fd2c06deb541f6332f4df062625b3d2a07cacc633130a8e82a09607d988444fd610440d071a31e083f90180409111b0124f348980422da0fd390572dea93d429a3322c9e012298c4b23fc2ba6944c603198daec192ee146856030d0a82b4d0abb466da3a34837062222b2cb65149caa192a7b088221d18c1fa31390063a1115cc622d35140ad3474b6da950d08a95835d18c455d7b0aa1c888a2c9140457198890faba9ca2330980c74022884d9e2ba298c3a33830b68b2a861c989c2d94a98c0126c18123a22708cd0641c2a54be188dc0209a0c6e01093901f9a13196c2b418fa550c5f8f6f53)
(k 9 19 0x139b8e5061c8f52c0acac0de8d2270a8890e27348541ade5882a8d5891823613ded299de0a91ac50a3a6444e206f42b620dcb21fb8516283451b60411cc42a81b141918625e85502da8308c8f39e86f1b8056448c08744087614de615918e6a9c794216d46145174ca9127301b48da952d915bc34b8c9e161f11c9e5d01c0845061a434135b85fd34caad9c64f254b6a11f3dc098cb1349ed2a221d4d09ab1835484cf695045a4912798e070c2bde80d049cce43191f7a6a76145301998cd4ab68f2a927228cd8513c3fa257bb49ed10fde8111f515b01e58da188b135481fbd19b78611b0f84dc22849fa61059ce28d24e1343a8322d083345cb4318a3e8f09fecb54a1c888a23c758a8312d8a275e28a843325e7872418048aa2d12f868f8de33088c702456b0ccf6511ada49e141f2da749e6b1884d2d8e8c4dc1feca306020090c54a19be4b631359bd5c5f2b87c6ec787e44408084ce47b1229a6d1f435d0ed3d9ba1965a44f62560028fbd08b0c8c00de8442a72238049e09018008dc348d144d631e4d22204e7fbbd0349737bdd6d353a20d6dee7b13a7e5a18791f04d0601e11bc9e9d431382b869bd42791f15e06b3c7cf71bc20badaa9348d88c398d87f6284ae131f830e868250d345c84caa234bc3174f223332b7102234bd8cdb40490602f633175021d07c06c1bd8cdb425975060e868fb8a18866f009a564ac1741a156d1b0b93))
(br 152
(k 7 12 0xc409110c808b180854d2310cb986d074c50c010ec653c1900b483b07198db31c1a8888184d3d4642602310ac58668e7c474c5788741cac57009ec3202caa014f0306e02d3d7c7502279aca222560580e4c1d0c83a03faaeb711008181d08eb82d1e7b2b3b03aae0880864278c8bcd2061a474169d1a45e134f2b7385)
(k 9 19 0xa1287c5229b1d2f8044382474dc1391c0212de009583d18d0d0e01091780e634d8764444218e8071396ce6bf4484d0c2a62224065b1d6916da20719a74d21d0c606954f21c6716320c82db751e035e6d4d8197b4fc513d8600874240773272b20c4d0998862d2191364e592b6f018aa9c48d523d26854258607e462870ab983a3d84f9070c544da1d034581f92895c8888d8220740a1c2a0040ce92c938aa876d8056c240027e510d9556c008d80fd3681c3ab2068b11225166e1550eae2a8fdbc6e08808488b43889782d8893d1667a6ef466021d2441c642c2a8c8749a8707401f8ac858e228c1887010c81d022200a79780e0c91619c56b8b6b2630d8240b2c94474046e26964da2c8e88c8958160a25e560233025bc2b1782d16332618c3b15aa53d420e0658c0c93c365f2c8580d0b3d8bc9f520cc580eab1782d44aced0ac196307049d8081d3b05a24028b3704d09238cc75bc4c7c01c2c5eeab3db6432b00cb6d23a8102c56691113c1503934035bcddc64f130269e9d731d01c062b810ac16269ad025e69111b05e2d89a79d27b371ec511313dcc5e57ae06546262f0e4121d0343fd03898b632163e479a48134855ec00c24743217263184ee121a3c74273dc08634097b54d20b110561fcb49ea7b2a56e9e5113d702a12048564f130b1f3b85))))

private theorem closed0_55 : ClosedState 0 238 (0x200000000000000000000000100008004000000000000000000000000001, 0x4115104104455d5548055510011000000000000000000) :=
(br 78
(k 9 16 0x17552c4551f854f21118cd948188380d4da18046206ae39854cc339d39214cf1f05f64708bd8be22466be9d85059ca3cac4ea380cae031298f1590c3f6018078651199cbc86e011983fc2381fe732e6a1196c225d07c3c8ebd85c470ae10042e3125c0ac8ff7b06c7d0c745f38447638d8320cda0111850465f1f0dbd4278d88f842ce4230fd80203039b33792e202c26020703e1101188740113390590dab53426021350e6e010703a1118e4aacd811046023e018b9c8be2b0ac023eb20fd000e882d556e592b88f241b97c2e16033100c038311290361f1198e03088af06730a86158a442a182e1d2280524594d97c440c31e14e45255334722b0b0733531447b4785d1c22e391c6e4b0701c02030894d54c70dc622b0880e3562188a5072600c22ae37258fe680092c342a1729234c6170180422720b81d2a13088f61f03fc2a27e48fb6308ab8170d0a844dc968602e6e010f82e8a1a0b8dc222915b305c2fd05cdc0201cdc068b80b192c22044a4c5e65c2b20c3a571581c96b625c3844098092c4b05452222b1bcd0b91)
(br 74
(k 7 13 0x2cbe2b0223dc921c1a352b1cb6d888305444bea310ecc6e152a0816d9c8a8f6340e7b28f2c2f8c4e4432bfc9b2050dec2fde3df146ac6bdd0c231ccd98af63e56081bd0fd85acdee7b8f710119702281bd0b2cc78a402c54f6073110d8a29a96d01c11cd03e17431ee07f462f6378ae214802f64383b695829439591)
(br 162
(br 68
(k 7 12 0x115060313a044580cc40d1b88c4e8a006f43106a041db77445258040162c580c4e3613813a294c68189394e084e0140cd84e0109c6f0236a600d82521491c6c462209ca61145188f80381fe5d2fc344d4b977b5142d96e904e8a110790726a2a0f35462d8b5072e520db9a8a1104e0e032da0c6c1bc55343)
(k 9 19 0x1581c271e9042f86034a47a4b005ac2203e2a682f22a384e0f8e13f62b0e8c4341a958c40ef2170aaa80fe8c4b44e15c4e360b61a5207c89c9616dacb01c1ac5659ecac0f858b8bfd8fed11413a28c42211627bd1b0054c231e170b006278d1cb248b8f14ccf138f8585cac7b1ee5b883e7162d991611b8a36231f1742b57b682715a988d8f1b1185fc42c0ae37f8f9b48cba536295a18172197aab039586d1cab054860e16a050e2d869022a0201c03b68965c7a686480342432b448022e1a1490c54432755b1007b111f2ed03fc8c9b172b0dd9d18522e81c4e1aca44e0b47e0b24ac86099164b318049229c0838451340aa862ef07edce1149d0392ad1c8193a530042a22c507d81347f6e91b30c9b9239032a9e817e822810a87c2d463929029070185b5889c1c0601e37842d158aa91b4302fe89c278708ee859ec4fb688178a0399611c54310c720164ff0980a98026b0d0389f0407c92b6d59818ee8444e7b47e287209a041c89c0427ba31c0cf40fa48442aab1a162347fd3da2aa596830134d0e9ec0e3e6d2b4328482a906acc0d93b14270ffd8a8f8d18f1e7a16a3c92bfdc7340300d348b319243108bc857745795f162711c0211dd6d0445c6f854921d08b685d56c4769151e110b8db88496d0882a45a0c921708d8948f84e7b00ed7a28681d5083996ddbd793db6803804ae3db1092db9a1a19ada0e5e8b9ede42a22acc5a8311294397))
(br 68
(k 8 16 0x1bc922a4e39054871fa5d460fd7d47deb122c0633513115d3a8b1380c668a5209ca42297d4653df1e0c48e8715110a307d89c058a008984e15553244ec5ed09c960108b141fb8f710e418a05c20e11198e48c030cc1fbc1cd2f81891cd95bc217d97d5e278f06f9893996e6ff00c4260e33299be1231068a1362806e137abe3dc46c20e05c47d4cb204e334508bc83445038e506111a49cf63d9372dc403f69bc12f800ef5160fb41b88f8588300e518122ada8c9cdb960080c0fc9442caa08cb2168a11295343)
(br 158
(k 9 17 0xe116e6cbe690834d7b8f85c6387e0422038bb68d82f07c8240607c12a6690180e6901e58d938120d0b886811e64d2286c6a3840a5c2f7a0b96c5e1fb2291b469a24914c40ca305c5586aa056040d310b80281298f20d4337a283803e49736460307ec2fd06245207a55ec90fd89cf4188466c314d89c155519afab40706a24da5f6f538f0b0048a0719bb5a20994c66016cf23088054ddaefe117c464f1e0aa6d1b0b8e49b6bef06b24a9b442e29e49180061a022e13649579ada73c211a3cbe01b49e49c1a57c9ebe1413b855f8a2f88c23e1857b01fa0d88e0701c0e34130097def143781e340993f7861406deb3c0e2b81acdbd03f08580207f84700a84e46cf7362708d2bfd7c2ea6af467062e9ee04e44e13aa892bd3da2a98f817d9194d420278a9e360b85f64914dc38ada1ec6dc3ba2fb4c6993f55e116d04417fb8446df7b0b9b8db3b0a036ae134d0494d570723802064d834da5337b573c2fed242245098f233d55d3d845a0d5d349e03a58046e19a9b39174a6be9a37bda11f432b)
(k 9 17 0xc4a4d31891ef4152c502010551c06531e0d8b9e91a8f2749a8a112a8722909c7c634908af88a110b902451ffd182a1731964204a4c7ba438363c2ebe7a134663ff39a6c970ce6d542a81e5f24062122a8d554e9380ddd391bc8a4b0680f91c92cbf5b86a39b60d01f2f37955199ed8918130ea05a27aad13a734dd68d89bad1e807021e88b84a4391f3048a57b844f1e0cd1f5a361f2cc2a98896e9e4e6293977861011be0972af5f648aa4df785ff6e98a36c901114ce14249ac0b9394bc834479ec3ea746007894e9ff466198366ca44fb0bec4f6247a36cc8c1f21c8cd28d17c03198a16b2f88dec00a68cce1830a514209cd6e0677a6cd97c7e154d643977acc065901185ef588ffa77ac564662c9c89a07f94c0633a323352b0241b6149d36a308af255068090680d5c49554e8cc4ebe0681fb5f4b89c2f81fe1fb4b89fb6c5663646065e2e0d6b6acc3e6e9eccb66ac99a3617ef2b483335b45f1f17cce14e403e0607852fe09386e8bfad173a6854692296c032907466833951d689db4b216268cc6e7b235302e522fac4e5660a954a27b0186c9c1c9ec470a0b533d43))))))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000100008004000000000000000000000000001, 0x110000104455d5548040000000000000000000000000) :=
(br 98
(br 76
(br 78
closed0_0
(br 150
(k 9 20 0x12275002224f0460e3719954072ab29891a553285b0a090bb04a6955f40445e399b782bd40133c7e8d4f988f8db06b51f463071252202c45340c719f834aa6faf5b68101d8cc2e302c3409290b62c14c41197dc6160e89a555d8f43106f780eca463441786be0adeb58f0be16411d4ca411f671220e370dc1a9a17a355e9f4880c0200a69697a511b8a20240948f8f600a694444b90a4291f08e19cc82660032700bea455e17e9c63532aa02d0f83e1904e6090500abb0eb687ff3e91652b02d6a0903905dd248dcceb57d04ce393804156a029d475677d31cbeb148b286217cb594ea5e0c804ea124885f61f048bc0a07d64723758b285838ca00944de0a15122052f9899c2d3e4155214163d5787a62750670285ad5252202c0a2d1f24554c5f45916ab291271e83d4396c2c5a5531650b4aa1f3acf8186218828dce6148be57d81594b92b1723e165e0bdf67cb701ad40a8266ee2c8146f91e85e06adc14c45b38c620e804e61a33056f0de110503848163702d0e12ce044021bb680772024dc621a069b4c6cf4f050356e3e014db5e4687f75b322562dc333101a31596f050b40e912149102d78fec5f02aa898160501d5ede05b390a566e31a34e6038db1a3d188acff21685a0e314d0f5c6de5e0e56e738d488b50148995347a5f188026e12ee421cc2b719bc1412419d19487669f4ccaa5d8e562426e0bdc66f0500a2b8f3397c8c050145603328cd25c60ff0b53aaa028ffe650e4f5326e9a05ada0a9e1546e0d2790a656b227bad4fa559f7f)
(br 90
closed0_1
closed0_2)))
(br 72
closed0_3
(br 78
closed0_4
(br 164
closed0_5
(br 162
closed0_6
(br 74
closed0_7
(br 166
(br 96
(k 8 15 0xe6410c8c20e6f882095116808df1681eec2fb01ce4d4288a67c5edf03c6a0e091104a0e15036cc288a20e8f1567892630be4de0be4ad6e510d05f6335d86c2386944d44af24606b3c0116802510d1e5ca46520ac9e1a5d0a84416d4b7ca40708beb09c8f41466894ac03179cc0a2bf380782049a4324b66018b45ecf0c9746f1748e27bb0260161b10d869183e27e9bc13198047e1b37f681f2b34dea1b610ce1f0db0f6d1814e42569a0cc11b1580d0ace50469cf26819a84961028544e089a4df349a81a1df48f0362301c798beec2953d7f1522d07d44ce46044267f018fea40551394a8122fd96406828bc8f9c7a0f21)
closed0_8)
(br 88
(k 9 22 0x2f889ab039a90a360696a5f550359e5d47198aa33019357ae30c9ae0c79588757d006f60d617fa25251e066a130485ad57c35976711c6633a0c2205035a8d800b3a08146709253d08e790a947b4135cc2fbb037d1171e6106a06fabb3d0d851338055135548a83e325d25eb0b50c839040081d7c8e6109006fa09eb19f601858da7c8c83017ac236705f34da8299dd6cd0daa812470080ad69f27819e89705bd984248aa0cce028ccbe0333b48656a36014c21319b0a723667eb252700c09271968f11888a911ac5820de71cb78db2889ce446c20b00cd46c1fc8fb1e73ca80c179aa2646098fce4d51f610de6112beb04366bd67985e511b4de12460d20d056f4a9ecab048151e1617c58124ab93705b0d438cc22b5232581aab08c4a126e448eb052317b5a685cb64dd840a9e3380a136f016bc63b782d56029bc25ac053d826469e37a55cd54f484018c28e34929c8bb2f8149d46017ac948c0d2e8245e69355525115382afc513829b20562bd90801be81c4bd676adc32eb21352b07c5c8197d3a55036c5f53e044d30e43bc8d20585aface06004d4e64103562d2aa31d6d1635398417d2f8d555bc41179bce6660259c051b8245ed205e0a738f338b612de420c86ade03833d53)
(br 154
closed0_9
closed0_10)))))))))
(br 96
(br 152
closed0_11
(br 162
(br 100
(k 9 21 0x354539248e5d18c467e5e08a04d62d05290fc1f9c4a4422335d39248e0e2363f669654fa6121d944178c4a8678c213fa4c5d512497814f4e9498538ae78243fd06dcbc676278ec0ae20be4dfd141fe4e2c6492b8c60aee5fb94493b15c92fe12946fe358057425a71e4b23d492f114174481238842a3d0058c1b1e8fc42b70a9241f97f24c5f95a972b56307e02fe5a81fa9e0e268449e0903621095a8a8b5278484c04632796b989a548ec4c8c1255231a16328c42657f4a92e12965e442153b1141b930844514928fcec6b0f188c60fc98a597927888363cdb8f5247f952f036100c8e1ac841528819dac40fd365d8aa324e856a0e49be84e8be54e0e6b710023f23942235c92534e20e27160095ca7050ff461ba6964e24617ed325fb644c0b7218a042255c58995aae41c4e1c38ab98c7a5d1829910814f47f192c978183dcf094b206073884c48251fa74e34e18e9db2711305f2a10a98cbc21110f40131cc83d5babe47642a95ac39a2112898c5a12444c65e066a844c21db4526008fc769b923190ad4e2134a1b8bc8a4f009cc951dd2a24e70e95149b44c25e17ec2a93d53a4b2ee1e3593c2a7612a545e0f318c8ae5902baa770f1dcc85e057108c2a191e6d6d9997f0341)
closed0_12)
(br 146
closed0_13
(br 178
closed0_14
(br 154
closed0_15
closed0_16)))))
(br 94
(br 74
closed0_17
(br 76
closed0_18
(br 72
closed0_19
(br 162
closed0_20
(br 147
closed0_21
(br 167
closed0_22
(br 87
(k 9 18 0xb84c0a05c784a7f6705c048349654cd17eba46c250f0222e673f8ce7f791882e3606266a48a4599486018cc035395c9614a51e5f27cbe05524af867d00d5647cb1281f6ed15dfcf40b86cf429079283f3d2fa387992aaafcb203d54c67e0206c1e4a471d13e173f9e86c3d9467c2e7f5501efa953f86d9c07be8c55c0c27e54a594240d8257aaa07a38051b079283dcb7f10e3666264e0ad5b3aca80d16610f55a658f1b3e88f0d8a907dca83d1b07ec2c243c02d522a030f3e8145c0163ef41e01517d28522cad02e58d83dbdfc12ca9fc1e05b34fe13e583c0b3d0184b3908aa43018365b06c0c274f83e5240b4789c253290e7c5485cfa1fb598781b9f05c1e167aae2b924023713827430f05c060062e169a7a13cf8524ac61385c0a9149c160b66fd85749ec7acc140d18621270591d16363312898211b0544e09c6c0c259dc45b04c920a44c38fa7f0900b2a85079fc04bf83c0a4eca10f2a7d053383c15090142b161b9ac9e616b9af4209890b4de8b4484c96fe269940a2e421f8522e89224045b2100f9153f85c21219944f4e1385d5d130e006249626aa5684c4e9f2252ccc2109a367d0bb28369200bf9120d318046319fa870d8083416920a06a6003252cdcaa4240512c6509c42261a097f0af26c363c2e0ae204878034e814c27f14bdd48d8334586b3e909943414121ec149e1703034011693c4c060084bfa980d92b5c277f09952b)
(br 137
closed0_23
closed0_24))))))))
(br 92
(br 178
closed0_25
(br 152
(k 9 20 0x816f1b1c94c1b7f59800cbaa827f46e5d46537f910f49727f472731b3fe6821d091c349b0b01b420b1c9194cec4300c2e47cb46441600e72360b299d88dc44dc884616309ec1c86cb92239199194cec1be4ae392b734919b119499a9114a5ceceee2ea0a9e4013fad94c1f029fc5d2d19c381ff8772e9b0b144e40730a29a30ffcce169b07171a21f568ff50e491690677d8543b81fa5ddb5fd7ba4772d4334d4e2ce3cdb5e2228d223fd0d83ff170bfbb5d4f419140a8ea0c1ddb5f82a62174300f7e661476d7ed32c86cce17047e65569a457ea679bc97eba220db34ce712d0b030043f07e1e1722ed8b40780bf8188fb070023b439181c3e2edd26896c026988d98182a0e9b7f02936a7058bc881f8a8146c3e673973023e40ab61730b34b2360fd9d9dc72eaca59872d11bec4bb2ab51a089952233230b0f0708a4ba030a0b2b80d0509230a566113a9645ff0727501148bb2e44ec7f771e2da0085c3957bfbb8f805ca5767fd32879d40acb0f9ddc40a80c3703ec3c7616ce4a19c2c2319a1618d08da9e0580e25a127a49b8d2711c6846ff9554dbc14474491407332a8e88e07299681b531e41ac34d81d1c0633432b)
(br 72
(k 8 16 0x53392cc2a448d0070ac68ecfe03226f19cb8857183a6f01c3a9e1539006cdf4cc89672fe27948f83a03238ef55238b99cf4008e4a54a3fe585c28f38e71fd762d03f58c891689808f84e3d0b8a43f4a7597910060d0babc05c494171e9d4a607c942f530705c24a53a8b3255294c0e0f392904a3e2c9fd4c9c273a80f5090eba020b44eaf253aa9486294714cb2a5071f9133b280777c290a2bfddeca2771488a313ec7c5a910ef38838daa6911f65a52b)
(br 160
closed0_26
closed0_27))))
(br 88
(br 76
closed0_28
(br 162
(br 146
(k 9 23 0x36994be5a3c26ddc078e2d0a81ff52470540ff26d66a621cc847cccbba28ac0e888553b3b8a9e41a1583a22551903c463b3d4f50d3094c2486a1c96091f8dcc263298089257308a8c6763254c4ba18ed46c93087e68d858bf318683a450301a3f10c0caa3a2a5306d76b124836234d81954640a82c6ca65a82318011f8780f54a4915afe24300d0433457a636b15d848976b90c2c121a2defc96ee3a136ae556c8d8fc6c8d8fc3f0907258b426d8d72c72b91f79a61dd8b40c647c15869e40f533b85334f346cee8a8311f6630dd3a1a3f168c836038b5a6927704b1c4b1546c7e2d1941808078ac8d8e771d22a389806c7e8a0e83530a9dc145fc9660b0323806a58597f2630480647579b028bb2806010a82cb70681a3d0a85906c41b16adc060d1e83e1583c6c39035bc0914e7078f43e2e92054823ec5238b40a2af6c5a920081c5f8e81c3cdc09058540ff112ac8a0903815e58c39089940e82c3c1a0e2d028224562b5c569c1f8380400e381ce6a731c977e1146cb4345fe7847228dc34c6b70d8e815e44c20ed9145a038b42a0a81c243f7981b18068ff47c16771cdce022d131925)
(br 160
(k 9 19 0xa83c2e3b0ef440ea04ec1e3d3b914a9079cc4d795fb18a9239547a2d170b47eea810762e7540ec818cac573a0d2e153c838be45d1f875b622a480ac6228b4c7be0f0ba73754181873350286c1c3b22b8c9217f944256c451dcd4ea0f2087d0ac083c2e12d60291ca93b8082d61490ba8a750e80ac60282c424716de9b681229525a92b62a85502d60747a77078d492130757ec602210901a26a92d8730124b15aeea0783604d70aa2839b82e1b0c6377e2d84c345f8d9dc54d5408da77079a9b689491dd061fb5c3a835b6303169123688c8a0f17c838c96e4908e7ab70b6a80f1d85ae82f0f2e8f5f46b178048af21db2c363217aa47603fd2385a255e7a3b0f00c1e01b1ac492211900f5b3d1d876354103ea45424398099446008246e7f903cca2a2fd812450ebc8768312514641c441745d0219098d8321a1e6049e130503dae490c81619078840ab641d38e8079746c043a191134d7204c023af219071143a004928aee170c96a580f238b58ad720c8aba9641a040c5080884121d20d02061747e1301108b46764451c81a37db1405ae11915afce115ae96035d004bacf22a541e9235004ba21168cad86e030c832c54080b5dac65209742d8d83885af4e4987c03ec0df4820b106238d4361ec26d0c8070490584da193f5783e2f208646a6fb651074207d9b43519324421bd3548c2838a1bf437ae228a205035d112b)
(br 156
(k 9 16 0x6a94422ea051d5be8b169ec22328cb6a04028b433d2d1059ae3c3b9a2a117e4eedf5b20868ee0e93cc6b66b12d1651114d0c55e90c2dbe4f5b2252c1709471941a048a9d48e1ac9e0483524042ab67755016ea1f69c742e05d94fa02329f43a5dbb8c816af1783a7d599256c440c0b49899430cf484c750e8541dcd0bad9dc843c7d0ca211d0443fa1787e476509b3c429bc66b3a44b4c8e82e5a05284c619af3585a01359049a1d118f10c8b3092e4c3299579addc034596c96010ca7c18b6d7308226103fe4c5a750bc9e93049084c0a0285e050990e5810c751c3496090922fe8692cc61b12c4b06dfb293404a11796cb40127e4c20d150340a358d4920221168c23515551f40a1fe9065d1116c2e862e8d6ae3230b6c5a4374a65240e3c2486a64210853d32051b92415617315e4f4310f266b086bcfa3249037745)
closed0_29)))
(br 146
closed0_30
(br 150
closed0_31
(br 178
(k 9 18 0xb218ec66470cc4c1291fa1288e56261a1fc387e4b05c6a77098d64a559e42ae61b66ca0151708a84bb199fb6829ec0209878f25726954e601d70332b2d264fd94894ea5c7515b0c3a8e4e8843e5a11caaca6c92a084184d348e4f011288437fd94867503c3a7547109d88e1d2b35092610b1ba3c5b129ecac6d43050d15c2842a76ae13210cf508b808ac011b9282e4e9ac1d3f010683e40ecd4aa022b2b894150e8ac36fd9405e84322b3f07eb81af3c2a2b510eb290c7e2147092306479376b93a971e4dd1c9a2b86a059d0dd3a7e4e8149409878ad1d94150799c564085a6713029b864849d238850880b6832ee0f1ae264296720642ede830ab3a6b03a6a134d0f1285a6141874260283735029185c134d0113a2e1a8148c54ad5588c9594572e9ad06239344c32420341e4ab132c04c5e4a6e07c935dc852c012386e4ab11c66b074fc040f05d0216af15004148c07ff5537079283f64d0b80a1d1b9182a2d82a79083f3cc6e57211589090445e16aa8cc3f350d78618512372b8a8485a264231cb47e0965873d0666a738084479048c846b95d0e602b91a91cba0918e32ab23874190923490159e008447603f4ae3d35094a71a9e848bc0cc08cd048c0a9041e5d048c82b07e781ef341331e444331cb94bd95ac124643c9929cbba6009ac4a193520d02c2462e9084220e985ed6660090c1e33918840a9a884ba327a9e1fa9cba571043c6a1c9e86604af803c245ef22233009a81401fecbe739c0ff419145e0feaf9a90411053d234d03)
(br 90
closed0_32
(br 74
closed0_33
closed0_34)))))))
(br 166
(br 100
closed0_35
(br 76
closed0_36
(br 164
(k 8 17 0x3ac35580c5f46118563b22a08b9061d19336ad1ec0d698fb8bb4ac2e0fa1ecc0b82e62522b3b01cc61d3b99228c4eef66563b0ec5d4cfa14486173b008d2172927542369dc94823317d1c07105365f471980e06c19ec05c40701c76eec1b303e0e804dcb542c707cbb56fa561da554ce40dfad107fc9b436d0a4962b09767240da744a3323958a4e4ec094ed46520b95a4cc76609466414501c19989ac6e734ec39042e2ab1c07c95e8434adf48c3e9c4962e7a0a0f946b20df1c5f95581de186a989c7a0a028f45c84d906c465a078644145010ec01e233db09dcac4f46d90da08e872532167)
(br 104
closed0_37
(br 58
(k 8 23 0x26c561a301f1b398bc0403e024f219a46cbe33128630700b984a33ad3b8980c731186c072b3480c6943350c6020300d85047460a4cd4254986600c9b68e829818fcd41c0103bb84a4a898bcb63e320c8bd5634c3e5103410380e7b30794326a220882201218e84f3490c063a2588a0a38583356806b78dd7cd47193c4cd2e61f1d0ee5b131782f8e82cec6e6b00d3cd4640c97aad460e9a88908061253a4f35209dc86216315)
(br 72
(k 9 16 0x1a03b19a494be038e63a195b0cf6daf81c4ef5011284915310866a411d0304f19248181a03471ad0641ad80806bb4d8941c6d2d9a41b9c94d220d34988ac981963348c419188543a0627212e4520380c0a838747e13250d42a015f392ec190e92dcc0bf44fd5f0be27e83fc3ce206128155b090e20f1a8c8740ce4208c914a4f44e16d3cd6350965a0c838dc7e4a5f2b16c62590c456b1079b413597b0ad7c0fed7cf62b1b87b012f856c42407f8ac22ac405ecd52aa6ce288040b388fa1ff368d23bba14a857c24b6c4e566305a86068089c0bc9450ba7d169588e251f89e9662218ec9c88c619c9914258e914bd9311d0d6cc27a3c8240dc35143a4b188135b2a46e43004868aba069267b433b2b9110c62613d13908c3639589c18e2d7d07009b4ad920056c1383804ac33730bdd1762c83f4ec854c140ccc56e217941833315d0cdf4a703a1cda58a9c0ff3c90ea75d3b5990efa228c456b62791076565b36803b6198844e1ccdc4e637ea6058060090426163a0058c48938e4640118864ed3c3c191ba8c020f03afa7b148041783f62963188786a1a8cc063a0100c3d4c2c314be7b71079c80e512fa990b38258cc52437d0864b19beb6958863115ad942e2105f40a6bc9486e25d8062b3553672d1f)
(br 64
closed0_38
closed0_39)))))))
(br 178
(br 164
(k 9 19 0x5289cc2170735580e95dc1f17d901c1b8ccbabe1b808620d1373004e206b1e270c030ccb4264d41224574481904639086912960388536ac1473619844085ea49fb1b83a372097c9ce20a4a55abc3e33002ba375384c968c278546218b0938409a42f0a0177210f02f4a0ffeb226ab09c426f27492023332d548a5e9a40fd2289d5e860c40ca414f40823a150f519ec7db20190637f85cb47a0b660799c7ff0825e13a505ed12b4980ecef66798f1201f25f3a4eab8624fa115cfc1308a26412d34f1cae661ad8f3a25e18376d412505ad613988181a8713a244e8ddb437d353b9843c112b4f0c81419142e82aa1b89406639984b0b8ce0cd61f89aa85fb2b80caa330ccaa9e25a5e2cc403948065b0ba184a073719a29d8067a0a461a4cef138bb9844498ed113134621705e4d0a37055590904f56612c8a038bc7e1985fdd0c14c2154667b4305ce252da67078332290c148e7a46ea0383c2bf4ac188340695bb8f695644c010e84935d087e0462105dc1f904f41feaaacba41572ec563e868a22a5c1a5d209d902310345a4b00ce840aba19f83803431d92c0209fe0143388dc76074500cae410058e373f2b4d07615cac5745438718645573f11502021151f955818345d2ba241a9631d4e5689370570e970147e85769a04ba563110d144c31229e90828420683b430090e019d1f83884148e079ac8e639134e0e0646e0e0187597591)
(br 162
closed0_40
(br 156
closed0_41
(br 160
closed0_42
(br 100
closed0_43
(br 186
closed0_44
closed0_45))))))
(br 164
closed0_46
(br 100
(br 162
closed0_47
(br 158
closed0_48
(br 74
(k 9 20 0x146a6250b884a32f82f0290c2f53109bd6d16171b8500721af86c6ab66f18c9e070a832630e50ea46218c62cf5b0fea9bc84008cd8c3e0d500a6ad80d8c3251210494d630ca99bc071187a3328c84ad5303004062929c4a797896431a94d043c7b142bd0da19bc3c42a79bc3ea6d5528a41753ca26f0f14822032f4f6115b1b5287cbc53410790acb94884165421048db278480fd6797ad8433d91d49bc09314326f4f1881fb1b4484c24a188189bce78484a66bca16289ec02e34aa142f190153c39438f51a030c6b61fc9bc1612004326f5b3545878be614a97a278078d6c2e0189e2787a156cc217092095a0ff9641c872b1590f0bacc3ebe6aa6ee188a3350d84f7b97309781893eddc890f4b27703095300e5e00b549e120a8d42f93dbb86b178746486066e82cf64097c4a2c84534167274662bf085e569050cb30a17c15c26a2515c6a128d414031299d82825209417244f03c3602039752c327709e1e150ba3534de0685415570de9c013383ee13b9c90c3c24468b72cab93c345d0e8346d0c1447039bc9a729643e2f0b98424439741a860a2dbb9a9082e4da197c43e30071a172c89eef7201a28a415ce6b6030f85c71de8fc4d01acab58403a24a203590b855dc84521200f0abe6a41533b)
(br 58
closed0_49
closed0_50))))
(br 76
closed0_51
(br 72
closed0_52
(br 160
closed0_53
(br 154
(br 84
(k 9 17 0x7197c4613b6cec5a1e8dc54010b9e432114b23822711c42aa9188acd63206078630f590b8390e012f46c2e5f03c7fb0b97c2315a55440f113e2b217070183fd85cbe51013d530041c9646c2e0e320d0be2e812a8e2553700422ae05f3026b21c9e623582e024f113d0ece2032d98c6454242f9c6f4f202734e671391daf53db69bac2173b0440201874644e1e0741e1918b984d1b2db5c3fb090b8937a8b83ecf4010187f60b8372ae6a6d2102024721c96b29a5f354c20048ce6270ed652ccc1d008ed4401139cc320c919c4668ff436d707865641c4c072c85a190a88723017315423198c4ae59070e4392888db8220103cd77b073b03004e65900d9e15236100303f4761e7139171b222593680e0f371c41d16ac4e38abe566a07a0c2307886c50ac6f1abc0143b6cbe22565ae5f01a980e5b19068025b6b8a858712290daa219d8882a01a12bc4f9678ad4467c98d3c00b6c3c3273ae8542cbc2dcece20601806518b00206763c8066f010a918ac31072f00e465903676062b38859a835058c807678ca84a2810101c660090cd4741d0053d1c4c13008743b476264f390486807d82cda951a8122f1b391502a72ba4187e59cd074b20fb0bf90741857b4010340d0be10aabd8b2a03f43ad13b53611f)
closed0_54)
closed0_55)))))))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, false), (140, true), (172, false), (168, false), (148, false), (142, false), (102, false)]) closed0 rfl rfl hr hb ?_
  intro q hm
  rcases List.mem_append.mp hm with h | h
  · exact h0 q h
  · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H2.result
