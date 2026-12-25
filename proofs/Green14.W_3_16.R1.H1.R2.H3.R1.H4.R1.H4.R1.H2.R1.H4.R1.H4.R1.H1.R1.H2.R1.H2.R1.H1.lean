import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1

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
def choices : Nat := 0xedebe9e7e5dddcb4aca0969489888482807f7e7c7b7a7874726f6e615a4c4137170d0b09050100e30f0703e1d31308dfd11fec02d52715110604d90a0ceae6351bdb231d12cfe42de80ec919dad7d6dec1c316cbad2fe2e03b1acd332b253921c7261031a8291418c51cd2a21e62a6bf282032d8bb2ebdc2b7d4a5b9c8222a3f9c3a3d58ceba2c246ccab1ccc681439ed051b571b360874a4bbe9f44aab667543834c08c3c36309a4e47985fb03e69af469b5792c44da3a96a48b845859963bc738f8aabb26d9149a4ae7040558b665297686477865d769da159a78d506b75835c7d564f8e5365954290795e935b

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


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000000010000408005001000000000000000000000001, 0x100144000011d5048000000010000000000000000000) :=
(br 156
(k 6 12 0x4dc207c89a5f1465317818a822750516cbe011b1d466670d8985892c32980d492997c6c26057b1b2ea5db08441497c123f9088991819490298402dd8242f048e8668cce1fd)
(br 146
(k 6 12 0x31405aa66b3028e47381f0c8879f14dfaa60ff8631f0de2d519bf4068090c5f6fbb108da48739547cee66649c9866c90c6d244306198e40a3fb)
(br 78
(k 7 12 0x150a7245da0c0692362fdf8be03710525f37e914ce1fd034421b32437be10b548a29a3114421fd085c4649907f44907f4322a248243781c1a920fedd8d8520fe97dc4455301fd9b11b3b08431f5f884365f1b89927984023e21228bf10aed1654362af711)
(k 9 19 0x65da1982c73861085683030bfe9547eb9c951cd48fec590c8bef63317d187b8bfc220ad937c0f91c8060647c7292df10ec9182d8cb552423028e42fa3df7b0a4118be0c7c8301b880a07d82aa337df80494bc9bc661507a547c392d07c85d0832390645e21b68570c5f0683a32394a84345f706407c87434295d83858cff0c872073983f576038679ded24390a80700dccdfa92a6069241293118b61ca0d15b2190b0e4a67704865ee8c6c51bcc06c7508a82b12149feac033b86cf6e2178924dd54189224c186d140746c8692f651ef81e1b00a1fcb247c125f0db8858c802b894efe1602c8a1b1557be82ad5028e836ee23321340295052cc54435f29ca68ad50246c0fefc48c4c89134a40a2301d4985284261a9515089df0313fd8ae77701fd8ab14028a4467ba149738fb1c39028a4013f8a4727b1bc14540c555580c4a07066162226e2364ef76378543a06a543a0e048cc1a290ab9eed246d8414838050aa54ce163e371089505d507f61d5da28561fd89c4a1d1083a21d319002153d839bce41f1085f0b228892a72e24a8bea70681514ce096a88c4c390c96412a29cd772a124f69a6fa11b0ac490d12467a72f8e5c43b0381b7636c20923b15018947c3a5f1cafcb21b0346e250e96414bc098545e362100a5f0b2288c5e7b1c8e842131c976361a0684c36c20a5de1b37859ec278ecde0ae233461fd))))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000004000010000408005000000000000000000000000001, 0x100144000011d5048001000010000000000000000000) :=
(br 156
(k 8 17 0x2a74c270b0cccea1583f4d0099806d3168f5b49fa2d8049b051bb54b730c9fa190771e157085fa27e9021282b853f23ba75eeec6c4900c3301809fcf6363f842fa108182f48016b8a41f20d885c4e90349f65527e9e83aa90fb76e3651fce354adcac067d111ec7a321fd09042123f1b86e1ec34fa733a80af89e092f9d454b9034da56793e9d4a45f1b252366e8b5347e1f9b999c27d1b8817b0493f674611383733d71e576220646168054c858aff27edda7a81091e43a15428a419138dc5efada408bcf35b8b4f434660ecfe3a1b0bed24024f436923c888763233030ccfe0c1c68fdd511a0c1d119f8bccc7a3fb)
(br 176
(k 8 16 0x1de3e552b3cba42b1bfacaa4e38c9f1c3b3c8f2223c938e4de06064c63b1b1e8731d98c9c345a1280db42f330b4ee3680c5a367236864ea3302c8a3b8d9ce3e180e9d939e41d3f844b90e8bc04b4048288c520e8258c7c1d8546e093c8eaec0c3983ac64202abcbb0e8120a4e3e0282200918e4169e47416040fa413f9dd43fedd9e406071b09c5f66f491bc733180e0137f98f81a3903e021b108bd24565a0ec3a9209c706e66191487a72079209d9411869c8cc6e19b681a3305f61d630b7bc331c81a49f81d82a482404dc82c2902819e85a2b3a9dd0a29c9198667e3fb)
(k 9 23 0xcf580c21099760503015d230b384c3f68fd0ed42b72740a02ccb38210d048140567bb0240d241dadcdebb09c3164069d9bc9cce721189d056c84c810040c47be8fd1425787c60949c4961dd8ef09e304e92cec935c0e2c6115e13760ec27a4de0364f4fcb240f9378487a09670f2291b98c2a120bf2151b8482f483742b3b687486c14c612674b284766161f18f8961bf4e4024538d77867e01c9f91db2424de09cf26f09bb056275084f18186e0132674631d8e9bc37790040e61ef018980a828dc328b0904c92ce739bce714168e81d0083c7c26120184f143f672a8612b738b41b4b0704c7e030ca04722d50b783d33918371f6386e3a590904f143204b14ce4b3904c97c7926ff0b034664b3159c3b129547d2b62b9cce72009b4b72d386ec33e49e5ae70bec3a204364fdbb499b1258607e8cc06009df6df1f93f735c6e60c834198b0981301230061b490983613124041d03111382a32099b800a8436ec56008f78c37c525918ce1540e121b1183d247492d244280c24ce4bc91130a04371937f8580a1307e01290f402be46e638cc27333cdea83d02c08b60becc21d01278049e8fc7655010e8060a2a0044e4b30869643a0e0e86c32676f0b00d011281c6c71bf9b390fe8266fcb0daa2587f4673d33d027e0280a7a199fa4803169eceed54d8fce7247f6739845e1c87fd81fab35557e1f1831f3998f4114046c423f1c4c67a92c5bb07c461768a2fe339a59aa723d0fce6926a8ded5131e8e6e4077aa7e3942a5e480a323fb75)))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000100000010000408005000000000000000000000000001, 0x140154000011d5048001000010000000000000000000) :=
(br 78
(k 8 15 0x44360710b643ff02cbc3206c421ffa485fabe0c90a011b85fb0235e647a37110646c5401053ae1b991bb280b2f0053c9a651b87533768e23f10a48257c8c048353e7f291b89abe0127c0a5242cbe7a2f8dd2ec3df27c801c9230943a0f009f80692d8cfa95290847ebe852e53e02ea35d72924b8be55be3f2140fd8085285008fc9692eb028a29cf23b497686c49178ce043217ec66ea06d0a9f4d6b80486ca364ee032900a1417e80c6c16a485fda770915054360d9dc04860e94cef32be37f40f8090f7c014fa16041903459b)
(br 168
(k 7 17 0xcf7c16a5fb4ea7a1c9b72419a5d56474207ce2df2307c9e3d169e4a1270b41fbab090563d1d828f2f30e84b68e407fc48c42661ff1b24604a9cda7a0e4f725bf201e022d19a7e0429078dcf4722581f23949896760a920e8ac12164081622a4b2403f8d09180f7902a54f40e84a9c95051e9b818008a83f6d91090d1412dd4da279d5e4a54e33233f)
(br 174
(k 8 18 0x3804de1bd2c3a764ab68fe2fd93f26a10120f17d97c3a7a2306d0a9623d36365f0e83c4b6342c09080397ec6cc6230e81a0d8bc7466025a088de790e2953d178043465059e69c6c1e0a82614661e46dce6d01c020386938760700d3948f809108e85f61cb786d1d3c8a83e660613e168f2302117d8748d1e7a816ca646302a36024081836968a7e0081f24b18c3a7a9537036794a8ab72961393cda7937a9c210faa87a552d2e43e19279fc0c7431e38c61d2d1bc9c6f108fba80d1d89cde3ec7169026e03010506cde270662def3f87c06809fc54af3c8ccbfe1dba47e3d02b980ec7ce1b8140c230d8c62a1688542be0f8b442a10555bb)
(k 9 19 0x5e271687fc1b03c7c2d09d5e3b078b7bc3fe539558f521609d9a7a5989c2a360beb01e5f90a94ec7a96c87679368bc02abe847ad927036af27088bcb43ff56032562737f68da2703f4de1ff1bc2c0c29868ccda0e57633e70cca66feb0a61a6719aa9395e19f39663315f781a6d19aa9684e11f69d48a398240befac124ffd99b46c33e9c71da2709739bc1e94ce5b4660631c234ff580d6e1b0903494638c7d61203014cc9c050ac7666aa2dd3fe191e846096386cbc06da02c8c0a82cd9c855b56fa111423e4035bd0958485e033921452096d19e4e1879258f8b46629e85a633e44e17da9868da096f0bf2a9d414463e2a118aa251cf9c34253c848c62d12b9c63076d1b552a13ab7e18de4b18c7fd398c8dfe61ce4b75034036e367718c027a5a096a7f33e9b4015be1f68cca66f136a49dbf21f4f22d0cdb45e094b4f24e6f0900e6f0d2dd2c9e3e834666d004b7b79ce73c896de2d12cf2e727e49f1c4b198de0a12cf23375648bdce422d18de6070493aa879094a812a90b024df27a1ff97000efc082e5c5aa260684006ff7c0f96c8df1be426041500914861602b423309032304ac6068da320b4ac446376b0c9c07c94e6fa903093d370164b1380e1510a25d5028a054c67d45198448c753d02abbcbf6ea2b450880342a286ce41ca9b68523733c33f))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000000010000408005000000000000000000000000001, 0x1140154000011d5048001000010000000000000000000) :=
(br 168
(k 8 13 0x9f236a87253b37540a2b3308daa05b554c536ae4f180f2303edaa3908496390b3360a4deaf187f40106652772303edaa7e13ad4f61354847c89c26b2167a44bc59acf1783f6108bdaa05e9014722f789e839df1782d1d49c9ed0013799859dc421087c0b59ae466a65788605144f3786f813327f7d862281f20549d507ce20987ccd4e463919252e132a0481451c852d54087c6f9114eed540cf85239c9233f0493f39108051f4f89dab4e133d75)
(br 162
(k 9 21 0x3e8fa12309659d520346ce2150980ffaa58cfa37098ac24ce9603f6e9496483a360e87e2c6e05952a4ce1d257db8e54f724de72639b414a28a84c7109844561b4b230246499f2cf8b09815aa6395467cb69f42d9c6753023260864c1407a18860867c861e1529230db552d2a01c027b13d9f37c61f59c12164fa1d49953d0f4b44a924b20e0605825aca542c54fce5cc0d5996436192581ff7580e031388525cd8a2596eab527481a2fb0ccd8320196436190b39e18c6094d9cc0fd36b9c4a11f207edba9d2c49590da1603a6c6c6e03f4f49b2482ca81d39a48244a084752a07b7273541213844023a0f03696059501467ac3192863098581b0bdf1d05f60f7f1e23b2b6600e26020f128c6271d2c87a1302caaacb8961524fd615d9847ca2825542c272acd8059b0ac4ec5230ca9f1818e5ce696090b7459711aa7ac9c3b1bc74378ef784e4beb0fe634b4ddba4813844461a594acb82b4aa5d48124f18c74b292ab760640b4d824961a0d8a4960906e6c1c07398dfb8a92254060752a36164b0706a9936c56f0de07258242ea4e74c07fa7a1587c5a5f90b21d3d0707454241483cbe673d029c9bc63378548c328781cdc4d5b89a36370c61e069bc7a4a4601f3c46369ec6cde0dcd9c80a0a9bc6c4237d5d331c1a25109d202caa17d868773c0513f2161de33d164126edcae30f0d868548c070692c7ece26b35523dd512a4b07047023db7e6c7e4fd3973a1)
(br 178
(k 8 17 0x18c4f83c5f607eacde40d99a54135f13c379c77aa924fb4e578852a3fe9f49c219c53a15448846cfc854f843023f8b0368a01084aa270d1f47e9d09d386627249162cb905d500e4f7786847d81b8ef2e730aa8f122ce9389e613ed39181d57999d41d3ea869c05e715ea133129d4088080e4f7550d38bea759f391b9861539380fd63835921f87e740a4e91b55542d4babc4b86c525856036292f4ce7c64c84c5f278048c99d5023ceeb128cc7ea1368640fb085f69b49127174d9c0d3c8fc06f334c7e638b5cc2d1fa68732d4f01d8e06afb339a603abc1a01b9d5f6e65989fa0316f199f0ca1c539)
(br 174
(br 184
(k 6 9 0x481f323b1986e89198c61e19808cf1b9186672732700654fcd51ba740a029094ee60290a051f999b)
(br 208
(k 8 15 0x3a407e846e766340a580d3b03875bc592591412aa458fd0209ebdce169b0be1b4b168755403c7c2cf6050a11f0f484ec9c2d5509730b3de7d3fecc60d8c81b819b1dee26318d0c2f835028f1b389169705a28095e2139dca07308b434f48dd410b998c32c90ec2375729e46f398c20e4e211b04e89c24461a31824dc0d279d52ede3e1190c08210691814f4198f8841f108146e13423a82a63508cd3a467e00919309d81c9dce7903d3)
(k 9 18 0x1e908051f4b0953902093929d2eda5510272b72af389657d81caa259543c3a5a378dc7a4f8146f721cc9c040d0192c4e184a5124b3f3905bd2036292c1204a8496191f03700848f8e4061b804c64fa63a018371e848f837e8349672433f0f11496270cc964a92c37a63eaa02472952589d1ce9a54e64ea592aca37121cc0fb39078de04430b4973a4ab1496978159034124b29070b1f53203ad8344b2bc81151b1e82fb050682fb0cb78fb1c1b0fa026347c8de4b432d07a057d3190c8400434dfa1097e5497166b8368b1ef787afa0092cfab640b19f91242908fc0d5789c7a3f199134ee6054e8dfa1fa140a1b0096ea80b73258fc5a3cacc7e6fd39750b21903874f5163f0f46ff811147a391fae41106964e53880cb22d4f848e41c030f9ec7e630e5b276048e41c3c0212e7f42178046e392703c7d5418c7e5c723f2f83e3f0d824066ff1d0b0fc2198c7cfa2d04f4f8548a163fe140ce81a1f16875cc2fe79e85a57b9dcd3a032eea461e40d6f1849f4c029084e552d03875cc738327fb33cbaa84a159aa83a7ded1d475071ecc6a1236a8953c83b68ea7f3ea85bc073945f6733ef38661e03c3b4229f4e542331ba815547c378b41aea0f2a89f06ce8a41c6e4e0bec3a3abfa852a169bdf5720e9d407d35505f673378790cb8dec9017d8249c6c1fa61dba81b509f69c12142afb768d96817d8340e36c9e773399b)))
(k 9 18 0x3e8991b5401d9a750f231bcb86c769c43e137330813634a8290f1e21e46ea0280a423f9684c057b732548f3796c862f271b970ef02f10e211750500727f90d3f247c9f46daa1fb47e9da430281fb0841d03b29858d2b2e0190987d8c8d3a7b09a10a1df236713e4667731c863279bc139d1b3e2469510d1e5b9f48dabbe224153e5c90ce29d4a866890c884171c555bf296cb90c83df43f72e39750ff8afa901a61199541506a279c45ab378d5810dcecbbac59167b0eab5548380fd3d878638383dd5c7bc13f5dd5f407f8d0a54fc0165c125211078dc198a4bf21511ae53e2fea14054d710e28514a299c4503eccf3a231b9162307c886050883d17be3e1d40f918c247cb48f45916e6372fc2a9f06e273a11231cc08fa7301f54b4dd5158cda7b508a154828de860284c13c91c9bfd3e12363793d0237214fa8a953f0b)))))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000001010000408004000010000000000000000000001, 0x100100000011d5049000000010000000000000000000) :=
(br 82
(k 7 16 0x460f3b8774f8041f4a291184657e8b9c5940a43c5afe77110841e1194ba8f70e9d415a50d9888d360a8a6e4ef020f8464fd6e926896e949dc07805123e0fd89f233bee83faca7e08ccc1708c34ee1d098f0640f4d134cea7132058ea3770649a923b819327e33b4c06069d8fc3f2a83d34138241a76992d205463f7727e8aa02634ea330f1686609776f9d)
(br 84
(k 7 18 0x1bc863e1b9bc86008dc12ee5a5302a75c306a0ec687fd6679299d6041aa3532c33aae94e6c7513f1cb803f4bf21a972e83f6af13a7c2a449692e2701f1c6d2d27e8e28919a95bc9920575ee86373f0920a537186e0701f8cfc0c1b46a9a431b8c81e521e522755d5295e0413f56643489ed34810f331ee07c0a443a12196f13)
(br 85
(k 7 14 0x15ee4336108803090fed1a571907f6520640d4eb516895942902995fc912b8c5621106c03776515d62ff662e89c6e5b864d41fdb4d5d62f207f52208abac47f3b9686932ea0181e0d589ba4d32b645e343fb3f)
(br 86
(k 6 10 0x9a230ca3d6218ac5732248ac4b1113a8c4143f015fc194f86dd41bb91504c060fe884750f2751fc8980c1fd1093f4a47f06cfe0d98c98061b3f65)
(k 9 22 0xdc220903a3e19009a8c20a2453e21195a9ac0e2a07ba96e33fc122762024840675588560d1904cea2d150ad5cc47507c34770fd29c491270028f8da44f68118d1a9c77550049c25942781c442a010011b52c9ac4269afe06cba238f0048d0de8c1fc8feccfbe9193042aa148f8468d4fa9219810d4ca7d0e8646c24ae6206e8cce2e9a814074d804d667910442a19577703a61079995c37792441e570293802ea26108141899c6b078c77c7c1b0794c0c5b07b882a5a0a8a4864c1fda341200a341f16db888655c0dec9bb3410cf8039f47ea96441aa68469f0d8a404ea791b89dc8762d1d4140f290abf82219268ea0913b127e89f078b7b45547e84d6200ccc6a018627f2a9a85a4f13df4067f038acd331655d091e44e3f84cc21275972cc934e40a64351592425631a2490249588fec8d3c8265c5425c7c26753b885623fb0503302ae0864cae751b2050fc98dcae46cede389025200a25627722446ea6a19b080f2908cd524004e666673a83f53e2a089d502235a8a41f1a1683e236707f216c556a0f1183f621111b9983f4e02d151fc83cac6a1a07cea0388e44cc1a0c405626a922683eb511079ba471a1246726231d43ca44d3d830a68dcce25ae8d07c093f4670fec3616abb2ed34892605bc1f19954ee914f86635033743fb018661d148083cdd8901e3e07eeeb93f4078f955bd94fc2b0e8141aadcac4e051111a0f0a9f81562c2005f5718da7c3406b56506a1d2d43a0d1382a37931f652b83506b381a272ec6a8c3a7e0fc441e2902bf81a67b127e81a9fd947eb15493924cede1fd)))))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000000010000408004000010000000000000000000001, 0x100114000011d5049000000010000000000000000000) :=
(br 96
(k 9 22 0x3bfc3fe49420a15a9dce9b2215ae49e6d7d192566493de4a14c825d34e3e0284a0f272747ddc2b03e4ba7d0e852b3e725723fae5f4846d07ae5dcb41256e17a105009991f0390d725a1986f421e1283c0eee061dcd45324d393a493a5b43401149fc1e5304355913ea496e01298feccc07a495c0cfc049e68cd90bfc66455314e544c055c854028aa25560f0262b725a4f122dfa1146331fdb9c4d344d1344a9332284269bba339745bc94c9423fb1474a0d490141a2925098f9b27b0295d3a3b7247f60fec6b120f134b622ee24856a73d9be842981485342b0c53402ee0ec3a9a26bb89b88c83f0fee4536893da1413a70da070b9f8687e094281a290a8ff28130cc1a220285551253a890645452e7034fd6c131f87e0909ce87e521e0922a0d2744dce3e0a1bc2ae709998653a1d01e661d0fecfcb41f879c41104c22e20a5b0301f711aa141e660aa146a56890563b030762b156c8dc6a3fb1900c3fb1f8346a1fa788bbb080f2d948d41f05154957790c7edac90fc26b20f8fc743f098db2a1d1c47e6aefd1221229071463f0a0dd64a60f842e20a06eb2121e06221fd00e551b8aabacee929c6a6fc94c523fb0ccae3529cec1a320529ad7336f80e28a4f9931fda740f9912b9ac5b27964efee2b8345cef21eca6444538d4ac1bf0a9c45291a8887f61c434283c872d3b43a710a42e7101a925738f4cca1c662c991bc5d0089d64b67e19d92c31fd89866354e99c350cadc9e051fdbb8154e94cfcb419b3a8cc314ccd4e3fb8775)
(br 78
(k 9 17 0x1be0940e3e03490ecaee30ec249632870242144a7d244a0f2748a9706c1ba36cba40f228941ffcecba4806938784e258503c42de09f4c995da30981265a63f9c41f0f01a4a1d966c64b7d223e03108e27706e9247ec8c080f4e8f80c4088c96974c8f80c2594810ea14550ed627fd8e0303d8e0c9685a1dbf85b0a07b3e980d250e09d4901078f9dc06876b611f8520d1dab22707914840a8d91445779e96842860021ab9188a42a364305a59428a908297b8d8d442008a917a65c85079bc46ce10834e9592d86a813391827834571c4e6508d029d70a2a98378549e89c713cba5836231a99425bf834ce37ea4d184f4e97492aa0a8d584b444a59740f75b382b3a3384e6b870e7eea1b87fa8507fa4e428a8425d23f54606a5917d8481f27d48a55266c2907a2446bf21dc47a0061e011f429c50ed6429ac0d0f01e1a35149fc46e21b9b650cd45f54780d1f6b610fe807d8af94d3f0489ab91b1226b1e0dafd22710787e5a03a1fd090300c362ebb4ce97258b4244d1488cd49d940aa2a1d464b750c836875717)
(br 162
(k 8 16 0x1d6031d1581c6e488881daf1580c9c92158443a1a0a891119c82a390d4723fb450452a22844e46a9603ec564a9c9485b268d404154307846591c83ca54aca2e7e5a9363637488fcae0048b9a370d949364988dadae1bc4826912d8090ab5008e852435aa147a2e529fb287e5b5a89a391b86e91096b228886a2961ab03566afc029517529f824d60e37e233dc88e28a06048d803248e5c4360b9e922a5499fb2863248e4060109326e213026202f6f46292c87a560e8197e710bc889a072c8741e7e122e79a0083c3a9b03c0c36ae3886c7a17093903991709142c83c0d2eb50917110741e2b617f)
(br 84
(k 8 17 0x1a37049ce847a9726cae97136a5057ba49ec044324b02a4cbcc825050640b2e573d83e403e3ce665493d0e61fb17e40a1500a9209a31bc08f932047dcf6309ee2546194901342ae01c1e01491bc081a6d5192c1297771326982532979b493d2d0c4de4515c124f378de8451a98dc0b0203d3217ea49e8193657628911b88a4ccaa54b61a5ca626002ce376b4d822394dfba04f70e488541fb4795cfc734b922008f61e2052ca60d00896530f970021e67492fc80249152440d2fc854b45784d2c778390c2a92b27e0575)
(br 146
(k 8 15 0x7d8fe447f8e45fbea07a6647f93ed664f06c98022a96484232ce386215068e4b52477aa9f4dea31cc388a7d3f833eb538082d0d3ae9d3d4c24a2a54aa960e40df549d19264f5ba9974acdd0793e2e0b8041e3108ac2dd47d9fcac7b06b0e561983ecc7309bd2e4c1ac98f65493229ec649ee4e47ac258bfc935a998c66a27d3aa8b21300fb75e383f44e198d67c1383bdd28fec6b94e5c3fb0541a8a52625ae9e0f06635711484429150107f6350043401156f0a4cabf0792ee2430d51201154581)
(k 9 18 0x1f38a64394f0e2214b368044e921fd8927a2ac84c23092972611141c2d256d085545d3f99c4210c9b783d27c8560724b98cec33309a847f7360a8e4221325c971b0ca23d99902832efbdc0a36bf10c9a45242484e490684c46cb26111ca588fd1c8c40fda584e0d258fa6106884059325a46e449a580c6e390d9887223d9492452e1fd89c0b58453c85f96cdb8369e3d27ca640a1084cf6d91a8926f89ffd2ab93d301409b8c88371e4886d920365088e4014892d2624a46e42586d247262188e536ef02d7460d87f60da583fbc30c405bf3882333222585b22084b44eac5c970280cde090fec188ad389b420492e8c5c89b35ef8fe4347fa71a9a68a0a8d50e2e0bb7ce64b052b2e43e4a2934c12910c827ef8db26b8f1b01e1748a6ce65ba10286c07cdbb8187f11336d98f188da44d9003720f9b772d36491170055215a2e6c39c8e23502a443b91bdd2211b65226a05b93f85401695ae9a391bd58721ca681a9fc6d140a910d40a27722dc147237ab0a8b888921c8147f6970e63c051cc897205488c47212489dc540d0492ea10994c3206a9526e4057793126262487f68ff5489cc0f248c836725194653050081fd82a446472ef3702ae112a6a1d9364464b4903d5c4b15b0e94390d64c7ba3cce7293574b80f394ba59268f15d1e728a268ac5939290f79122b7534b2231b23fe51e4ff08f745fe721bf6725208c5239a10994db40f4464517f9c802232db08c60721a7c064e254e4a69c7f61c8d40f03e42609aa80f008d5565d86afd1141a8b4076e271fd8e64407f639458f61a940d9303f644391dd65173f))))))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000001000010000408004040000000000000000000000001, 0x100100000011d5049000010010000000000000000000) :=
(br 100
(k 8 16 0xa61d14ce11535562e228069415c381f6158ec5c965ad28a8a24b2346b6c3d2d43551178f0d4b1439b54e28a98b8a5063bac59c448e89404ed4d45c52874b004b50d43aa38f438b831151ad8c691a67db110d40fb2286a4b07444c2470214cda63b71392a2746928ff92aa35ae630704e2e0251a376d9400e3a891a8c676256f82c8e0c3ac9a462253b11e8a74694474f253db49)
(br 70
(k 7 14 0x534e8d14d26a5148b71aea618e21511e389c7107a445b4516c8ec403fdc9454788c1c189170d92022dd0858672a8590a83958088cb79ed91629a751e21e2d26ac44481c2a2fde785a9404c712afd6dcc30a142c46228e79ea5153d39)
(k 9 19 0x91d74483fa620f055120a935aea129072d8e503aa83fa278b42de525564765603b3cd90f2680eb2520aaadb20a83fa6fd81f2950b0bf4f1cf852149a290abb9e8dd0bfc1c12b89dc4e07e3ad98c44ec89f20b0101ce20fdeb816d76c85f27a1de2d98caf640403bf25f67580c2c542a5c72a6707f476d70b3d1645a5b6dcf05f2755499c438d45f254a1c1fd02cf41fb3bf0ca65613e49653eb07e875b307f45a1e8be7242b327ac0c1646b12bf516e96c7ada8a23cf5e29118dbaf1cf3745f26e8d4dd0b18a4514596e8a6c6576d1b46a1e854add606462e722a87cb64305c0e0b82e6ba2e1a97741703aa88a955287f4a50582ea50acdf87ba29a8d42c7ef1152aa50fe97e46f93904363738942cb20e4ad6c59a57502f95285bbc51038780733088e4512683d9f2492a69c170797e54c43a9c7f23950852020b9150f941f0cd44633559a9d55842b0887c27d84c6a0a81d2422396107f40c39008f2ce01f61f511d4d46f9ef05322e1bbce46a590e422355507f6cc12a17420307f4e4132da9416eb4e1d5dee1511d69d2ac216c22390b5294d272448a946f93901811151880ccc0acb6ea03088e45451088e6fc9308b25341d7ac661687c246054a2294306a036e8896ec8d989ac26ed5a5544e40a41f21617110b2a26f22adb6d885a42aa83c2fd07f22948a4d3a98aab74c2462ff49a17c92c46d91712d0e230fe8079304473e362978d)))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000001000010000408004000000000000000000000000001, 0x100100000011d5049040010010000000000000000000) :=
(br 156
(k 6 12 0x8111e0a8d249e825054886a51a30b2b952051302d5230864288055f8666a7155bdd4168c8456e1482f9528cd4c1847f8eb68388c83c52c225368740a53b3b1)
(br 162
(k 9 18 0x42178783e310ef484c0f8645e62cf063e25117879d642961786427028bc33562e3681c078b84ee60502db544814b22e07a1c0a5903ed7342cf41bc0e064bcd52b88451705cf50b89f627a981b8989c83d09a1c96161a8b27a130d40c6480e8c355a87f21317df92c2cae25c38b8263d310f9b82e1500e3102e5607bf033904b509a9650e39ab189bb58e25b81c761d3253607378186a871eb886a190edf87b4a16fe389441e5b168d4391d03b2319210254e72954d43a39270bfe21b309c32b2078111384df96c1928908b4e50e9446a3f460c9441e291a8848507ba5863e72964a7451ae28471a2695c070b079cc38252d8b464c25913b115c018c4189142efc5d02729329c13050a94205539c8d40312807e8181c4426617100ca63e0281c86c42c9ca4c8a01bd5fd4a313d95)
(br 96
(br 152
(k 8 18 0x14eb6b907f29a0f1d5ee332883d4c15057644d6ccaa15ee424485475c5385e27735998ef1a20c4e77910be358a0f906b89d939233341e19bb88419a9fb8733327066eb0a8d1cbd8a73aacd1aa227038a4dd134e4ab26c69eddc5c4f0183c0a919ad36011841c06660380e469b30b684315009acd457b642e0f917c80ed90be4229b951b85201930b14c039990a29c665685010cc1cd635a7a9859ca04deccc6104cc2a74e29c5607e86794a534435109a935112a9b4e2e728e483159bc757b5c80c62660c6310135944e46603b30e4c2750af66c882ce4c275532bd391802433505eb9538393cae510a2339105b08a26aaa3d85ea2430f71)
(k 9 20 0xf1088e4a30b3d8090b1784f946844720485852f6ee0606a326e2d8a49a8a7b1f107da8d5ba8cc2110740e831ba8c22088defc0c15a8cb4b63e752311f61f3a845c40a9d58eb208e44ee41a8c64b4f6420e810c699c8c1346469145a0917c182cb9392baa97209256fc0ebcbb83c076383cbf9009314f0c5b414330c919bf941ca5612eeb6049dc32b21c8ffe191c6e54c050a22aa6070786aed028a2d6598cd4c6d5b0578a0c9a8cf95dd8429198d415f283cb6321b81c661516c918ff81b0954611783292370925b197b528287ff0cd1fcc8866052883e48d4c7c088b81c35a1f28b904f2df9646f03944611d864a21983822396b27d80e515b0ecc257550ed65dc75948cca21a8645fd038cc9fe1a8cc0c3757828f922051c80c2e572dd521840c3ea20f9532712277051fc3f4e291987723df013368309c562524dc42e46244ee352891ef8c90861088bcf613864cc721c8540935df7707215770f88fb139a86ab20bc226113bb9986a1f1d8c918590903f652eb8f80307ca6c72188ffe2e7b52bb82802bbafc7f21d09ca5053ff9b8616d538a97707fccc515396432333ffa9846332985c7b1d85ca21d08f7c6484b6845c82d4a660841e11084a23a66320c97203c74212d193304b782757854ee6b4281c22192140caa6609c66ea192df9c511483c320977ef61001288ffbca3b87a7fcb7e7671d44a55065dc0cb08744a0f3b82442df660a15193ec524e1d193b1ca47c96a541961021e5196f6d00514d0accb22730888e53082d4c1ff75a713))
(k 9 19 0xc922d468e68fd00c4f4213e406053bb64018b7645f93663c033bb6694e3cf0b3d07662324ad1a3b153247c2b0f4c40a0f2d138059167b0c0f248166c84144c4429f02a589c4c0799a0a409945e8f7985117d08f4df262421885432b92847a8f212d01c0a1d8796e1928552738175f283279199dcb40c6687840f48be447a8f310147a2a3e13e42963c9685a1dc3519572407b7c0a96c30184ede078c4b44e0c8c2940a3b030992ccf4600643771087c777882caa218111f603088b4aa211af22490581d77012ac091e49be8100ce40f1dbc8d56a4092281230ffc0e8ac5a06350b10d28b53c9d8064ff98c3c1684210f82b6d0a8ede41d351e58e252a8b49cf46f0757247fb0d464e27066e072ee050f992420982c2239d92303b8e8ca39c9eddf098bf09e4859bb599acf1e243030f6ee5a463ff8dc01a8c2c00b9a1606720180663b93746b566e0188c72b20d4b216319b8590b232d3d084199f0282cd60c8464b775f83a166e262e1bfaf19b0273c7ff18a8aa13bb3e1c713b806168f0de150316f48283902d2bebbe174b814358c89832271782d5639873736466a486405931782cc4070f02b2a8083c530e053902f95c8861c262e1c4e42e931b8449750a1c2637b96b031a1004621717ca946e2bc04d6370b8ee1ce437358bc54099b96dbe152903c6a6b93772337d02137b57))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000040010000408004100000000000000000000000001, 0x110100001011d5049000010010000000000000000000) :=
(br 102
(k 8 20 0x1b215468a4d03ec1d871709580c6b12dd0797d14e1374620f67a282f5c462e48815e10081f61607afd6c0c5440e7fe82d15efea00b841e27fb763c0ac1fa0347a891a97342fd06c5b008027f0b4c42cfddc2175926ee9d2162a6e8a3c2cd8921c62dd005c207d8583dc45b3dc5f2cdab16c02ce8a0bf29a225444f9176696c2202fc29abf0b91118428a8049f291a5b10031e1514bee09e0e36a5150784a00ac83ca4094341c1ee223b17b00fae7b01cbf22ffc6a1d8bfc0717c8b82a3b0781ab98585cab6e9d80817e3438928773167d4a417ecfe151485c2e69ea2fd3d)
(k 9 19 0x44112901d0d23ed8e61013785402404224fb285838123711e090bb59ec042b6a2240e678dc242ca6ac07fa35289ac6e1612df3100eaf0b7f0460fd8467b1705e6eac591684a0b8eda8a4aa3782e015abd85fe1e168463b0f612bc56090ec0ed7cd1b81e0a1b214a23737bbcb45a808446e158ec1d07ef3eacd58361d1b41c1dde865eaa501ab2071df3e6b15fc2cf41928837070b1b40e0fe46e2f7e27c1c6cc202c6c12592901be6824b27b150a4366b111dfa29368bdf9880b724de7a1b0b04bf818cd118a887c83e948a23ab0a457ba01f3461ff8589e0f288b42d4d8588c5c610e8943fe45fd7b22839bd5e0041d5e22310b35106865644503f38077b5316419094d0c5ef0e2a16cb23128a28c20755abc19438a8c5ec0917567dca43102a8aa25b04fb638565981aea2c39367b2f171bb10162e053da24feb10f72ff87fa627f1107756b10894c88d60c82e4afa0d8ed845b81f354a3086cb64b2505c36ae008f42e13560c8bfa170bd0d578080ff868385ca2160a436070b3d83e1c0b62178ec1e051e9620efe429ac252b9ac12a53da68cdb10d99a4603ecf71e8187311159a0b136c417232c5ee44049581cde61144a60707d88561f53d4c1e620281c120f7f0371))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000040010000408004000000000000000000000000001, 0x110100001011d5049100010010000000000000000000) :=
(br 96
(br 153
(k 7 12 0xa8d437039290e9ee73190e2897c1a875302e6f6d818341451028bc3dc42b0693db6250e8d4fc318a89d0e0d0381a270d59c2d8d439f81a0ca1d4c1e05018d5c444e71a8350e0e8d4fc5081c949e92360ce7ee70d13)
(br 142
(k 7 14 0x33f8c423219b63b291f01a51e50ce4e7d1d8554dc412d1b6d8673298d801b688c15520cadcce0d3680793462bcfadb7a0c964590682433d2338241a46450d9497a1d0489e9c0918c146e2f44ff49a68dc2a272c93ec1f851c4fe8a1b5f11)
(k 9 18 0xb6a215048d4fe0a82a8b02d185a0f028eaf45d8ea241e29230537a86091f22c17f4048c4517f624450193cb689310d42fe938550c45028957a520297c3c02b5c5646171ae463787414052e97f23722a98a8ae17459141d2b8b42e05153fa68051a9147f3560192227f919acc48464f1014d6e9911342a469feec3182964d64d3fc893ec22acaf41c6316abc4e597d01c1d0537a1d7f3e83b1a192ff80a8d0f03e147c2b13cd66215079fc0e17fc2a0f1f0860a23015657a35bf0c43e7f1fc869c0393acc3f1a458543e1182c1e59bf29031115e1d2ff8243fd014120605c1a4e0ac74542ba71a81fc8ac02461284a022fb09e7f03f4140f9589e857afa06a8f28890a834140513834050351144766327d3846128fafa98c86231a8c325ff077ede864140e420ac6ab305031100c1210ef43a221ee2004b6510187c6a56038ec28a7aa83c3e592f0efd370380d2a97fc560f1f0aa575f078d5c4443515c655e55179649c070f88c2e0317c6c380f29158942a1ab6b242c874d467a706a48b2118d54b422ac3c69f80107e8b2518697d247d06a289e3eb94b6525fbd0d4be3a72adc2518d98115906d19ee592cc5959d0a8c3106fa83f459aaaf44a07e7492f0a21ad37a9cc8a034256c310685d64e56d89567460c5657fe159441a49e7168c85108ae834076cc4e320d5ea4a98a6a315cb25e55871b)))
(br 100
(k 9 21 0x5702b3411e482b31878ca0f4200ca547c88866a4242fc3f023d17ad424ce0f5b5ba3f0998c09c92180c0331e9928d3092e99c0c8bc248a673b04e1251975945eaabd0270cb168c246fdb38fcac041e85eb2b509070142337d1452531f0240a855e81812261e1624c7ace04a2cbe3fa30d4420f5f8a20521bc426632319f2121b4b38436bf1e97c05c7a44ae3f2f91d087e3d02cbe3d6702b345f2096465902c7a4c7a01cbf42131a2e099757a3e8351abd31928028d00542b2515e83826530b97ac67d4687cb81aa18c52d0a0ab3506a18560546111b0b91e6725b143506abd06c7b392c07166485f2d325848b2195ecb95cdd0f8057e00c0af91b594a3161aa4262b06cbf460348f9a3032d31fa4816ec2f939747f2e13cac028d0cb38cf7a47b60d632be2b0fb2e913380a11814cebd1f065027abe1180c7af533d58583d328bc2caf27360fc5c009f4a2ab2e038ad2e8b0788c1185a45ade2318ba584b1fa45263d178d87)
(br 92
(k 9 20 0x55b4c2fe81fa7d318040112abcde6ff698c6e53f83a7d253101aca513083858630b2b8bc7f1fac8163f12868fe070c4e2353d97d94076106ac2273f17fe8f5717a587f0b051717dbabf4296a0696a26af5f2fcc4442f8c845c42cacd6a628642d58db278c8b2554faea866c1442d56211136c3e5ffad594fe0e5584d5f9444431292181a2f889b6ca13710b0384e114d8858c949b6d8be4e188544963d48b4640522a4c218f43fd03a7c2d371e15650740e1a8744fb623120280e84cbf2850385a7eac29269c471650332665155f16b26fe021140e16931e9ec0198e140e51110c8008449fe4feb42af90a315a81d2624c169f052c8c9c29b13462e121c781d6a7b650ad58569f00ad5fc5c07328644f318ec23c74c7d4f437f874223b03df8cae11ecf8c6020541a01f56987b02659b07422074fa3c18efd442a9fe14d8b862d308bdc5848faeb0087c453d9f897490e92c439f2fe8093d22a0414cf8c844b612a19885f4482f4ce62da7c4317364482c1d03e0a6abe00ef41a1ec2c24c4810641a7a7b011fed9180a0d1384c050ff4442ea26049215313f95e4b558c4fe5aa3d5427259a85a552b06b296a31031c09ec442e934d3782a6501ab3fd181a0b49854970892d1e1080424175646d628ca676653081c3f0581c762e05cda5caa1a97c3f5598463279597c762e0d4342a516b4b87)
(k 9 20 0xfdd1d0c854141607c422219388e21a89a8c0b1e088bc9f27c1465019c64c3c1a874843f1269808b765178fa492c8bc04159087c5f1227d94521f9ae6408bc2b1f0980c3d80445121e1ecf8584f252fe41a9f5b8ac158e84c4415878ced9891a08864c59e064c59f12128ec1f3d8e81d3d0f84a321ea7dc4c42c1e884623a0e9a8351bb66d85931190136cca15c6393052190cd87d468e80cc0c9808aaf8865f8dd08a257e1ab2c78c726421500afb581935318ca193d064cae2288a24e0684f1d05f58caf8b9028f23c9f937c7a2f48a3fc5cc147a659058f4ac741a0f26ad4c405ad5e22f31014d81e0129124008282c423a2f151c4b2350597e993886a7a32079c4b5078e8528903651701aca1123c5c6a9f0a805aeac00869acbe6f218248edb914c4d75f9ac8a4251884d606189adc40d1ac8403360d4565e218c8192927818425a6b178b))))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000000010000408004040000000000000000000000001, 0x110500000011d5049000010010000000000000000000) :=
(br 156
(k 9 17 0x132699b4d467b0a406da33a982b42998741a2a19aa4d43b83ccc2b3f8d5b43b83ccc6a06009486c447b2d89e5115219322e02a66a243e10886dd42b068cd46a50dd229952888a567759d10c52170a867154ebaa0c4e8bf44634088a8d452331d49a111d45402168dcd40d1881c8307db885837113a944e34a148348d008a5d46af6044b67515038de75248d1990d32468cfc42e038f82a9a0d09f67332880cac9f48a4c41a896ec40b1b1f53a4f4693a1b46cc93fe23f9751240ff8ce8332b4ea352e9f0d9b8661f0da741b4eee81b281b9d1446f9224ce336d328d36d6fd286cdc6d26ad85b27075b63413d8a1851372c46e8606220ae349a2d8f10d9d3886c0a41f3a2b8d00e53e23f97508878e78567416caf614cb6430acea0c6e03277c4155f85f2f119858290700d763537d707c08d7113d23)
(br 174
(k 9 19 0x13e510aa049b267b4e8f42301f6750ef37d46fd2ccb350e69d4751d40e3b50abee9cc73af38764e3a8dfae950c6b987a1e93f23dabec294762b9a1b3dfa85ae8ea1442fd59a9d4b390025d114488d8ea11980fba50039ec7750f3273903c03a1e791856759c251c59f1e0f93437f869bc62ca1ec2abf148086213adb89de7d6ed5a25d40b5641f86448d9de994b9d0250e9d47d0216350540d21b353201d0f3c5f15759d2397076d71bf4ea37e6bd4f462814eca836510aa24524b92c6ff00c6aca61233735c0a48c1c4ac60ccb45206012593418c8c1c4aca1da9446011115e3a3b3a85f96c8ea0b2326b8836968e8189410cb49a8a02360b42ff268162d07ec80f148542c5a23cd052762fd3d022518f0a8d9c88b1e85899137862402360f95833bc463c9bc2881f7b0f74afd0c62a2350aa84f12bbf1c5a4e8954e550f80ba83cc28741c2d014a8a6114467b155d338d95179390b4fe297987dd400e38e507ed086b0855a94e764ea2127254612d138b20609c065907e86f644403f43f9278b4f6ea111d4c4113ab9c5a270d255bc151183a180728854e4075189463a10d01f156118ba94e6f138026f5fcca8a27518845e56c891a9453aa5118a4268c74a9d49b668443149649c2e8d5b53a5a167bcc206226e07c447201bbd64592bf43e1e129d56c4ace8d4727503aa8baa11ca5435138741f46b3034a584eb26a74b603f5d49d26875845b39238db1)
(br 192
(k 9 21 0x31b28f3231686ffb748d322d47fba95c798560c2e3883a1c7f3e85c51957505d5d2c08c2303b68560cf6874ba10b49a1501204b30681a317b750744a00ad5d43a8685a2ec26fd21c0e73118027d01c03ceea66a6361b74c7d1a802070b93966516f53baaa4290883c08ebd4eea17874ac682dc1d8e6737a1fccfe954301d933e0398e2e4481c2e8ff51145ba1f0940e1550c3c514f8bba90e1711130741a0f4381e23450b4650880ec23cdd44ede8ff178d04e2abcc2ac2111743d480ab4d028b5127ba85d5201d8eea33c915ee72712874af2d8d08fb3eb4d1a17752a8aa1f0ee6963085cf11291e1719b0844af39856040708c38610aa645e348e8451448c2512d5a96bce00d381c04d8eb5510781cdaf2119779c5132984efe73696887550fa46ea069d5946559a7088b90e7573b980e07808356e4510e4386a9d8c28babe8f259a11701c432fe4b45916c3b993a9ce88d31aab9c25aa87c942ca2808099e51aaaa7234940306871110ea6a12589d0705894252304c0d128748d2b1e1117610c70612e0d0f3e0393ef35536a9c670eaa45e3436c1e182e20e041647423199d420099823f19d532737)
(br 138
(k 7 16 0xf141874ce05c9f6bf3d8544a515b05893ec2f3a3514a45341e5b0123d0c499445c29b1479b82921a646b620dc19188f1fec49a291127101a9b2417ca57d401d1876a64b9d66c88b8b63116c040f258b4b7ae4d1343a012c4dab62b4a05556a22d45d6c3f946cde20ec570f629a2d86d2c2502a315301834504be2b123390272fc2a7739f14c91674392300526071b81)
(br 178
(k 8 17 0x6121dd283331442ac39cd065601ac23f908f397e47a9d4ce3f97b39cfa7b054b622da4c9cc07d82db30ee304c330347533368fe584061bf44bd2008eb26b18302f8d146c36844aa1e437deaf0b9641e33750c20e2b3a9382bb33a8ea66e70e3aa84224fc382b43aa9b49f2704f9c359c6718ec24fd21c46334f85a8715aaabdd78e74d374a0cceb13c53a650230a8911b0999b8a2031440e0d01d193a3ad89382fd4e8c2f61ff5de7b07eaa8032b03b6942035b8f203e74380eda05c1ff3da1ec49fa455135b4ef638c6b37aa1d54acb33690eaf3d9b407ea4e5989f66de77313a1ab309d421fc80c9fbc61ea079ab118c451b375b5544f11f3c18076d119ce6d9d6739)
(k 9 16 0xacea3f93286e195441b3b3e2a80e1af604c44ca276d15403aab680e5a0f0ec19f0856ba4ab0aa889be841993223e7758943303f5b20228804332299c5103ecdf3922a98cde37e83f5d6c4154c4862912d882e4565669b855271285c0d14ba8dc18f6512d866cf438d86a0d19ce83637c9ec8c0cc54b762e3438b6e55b8690e5b81c56a20d19f780ece9f46b62876d610c2317899b641a5b368b67b230eb3b0e3d00cb13367a74dc4447f86fdef90e6fd931981aba80e1e74368061c4a23199bb2d18da23046eb3a174ad5e1449a3d3da5574e6ab42f50c7ef27d8aa07f3549b430adc4a2721f9ec454b9d6e5b8bf44b63ea39d0eda1395fe8fb37e9f48aa5fcadc0198e7562c712958064e69a1cf6388ad6f63ce03ed0e5281f763eae66e8acb206c2d3a6623e4aa2af79a93a738948b6247cb6ae93a1705830f7faa77742abac8fb57987bd662dc5bde0d27275b74f8e8c6b98f9c4a1a9678e37c96259a944fb0699f1fd724791e5cec631b99bc1fa18dba47f9cd239a0602d4563b11b18e2531a8837ea88f403d8874560333f56d8339))))))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000001010000408004000000000000000000000000001, 0x110500000011d5049040010010000000000000000000) :=
(br 96
(k 9 21 0x1935dc03712f546f601d284e1c60c15462e1dc0c5401ad84e5b16af4a686034f24f0f9a80ddc4d09f94a60ff47f2e22f908c85a152981690dfc520f1f3e85cdfaea124ba3e710aaa49a1256c86322f0ee5a07c2fb7281fa922f0300c1a5f5337eb082d0521842fedd0a43e0f218421f15055840c218caf44e0281b888805aaf46bd54979adee0b3ace8ea2f2ab1c063aad8b42f88a9a4886299dc0cb61a945064ec706a3e5a2d9457c6413a68b49e120344ab683055127b7396801bfe7941a572e5ce5a46124dfaa6144247f5fc7027dd3f9c5060bf40525d42d0a8b623269497c442d2d978b6a3298125a2f089d6747fa1087c5229a1805b275294bdbfa13574432dc44ea010b179467524893760905a491f2f8247fa557b330326f024ab062f271342200464242f552d0fe2b398c8bf1c009ac24a22f03b3394aaf331c33e51256caa1cabb49d90b974249c7b84546ee0cad818bb75049da09270aa6a08865de8c0959a4968560353611b05ae13333895665118ee716804ff063faf4cea214874f22d5f0ec14be9fca20383090e5377d07fdb464a91e57b3a0300c83e17106706bd7f3a812711986d660222152faed4e9fdc43e796116e5f3f864a2da769d4cf4e615313)
(br 80
(br 86
(k 6 11 0x27409c25724eaf85f02b894d840284b289c88a21fc90c548ac24139d190c4ce288dc7f2432747a06ca16098046e1a94e755c168d70af085bc4bfb9775)
(br 82
(k 7 12 0x1b1b8482c86291d44c928b4324f1d0788141a4832139303502190984809271abe0580cf60e90c051a108160349650022fbd816290309468dc4426bea7c263b0a804640b75311120119b64a30b09cf23297c75741b97c0219a9810977)
(br 212
(k 7 14 0x117fbac19a97d09c320cd4b4c0c193501e31c31a8054ea91109e340853e7727189b44c05afc086d311489c1e5f9904c4e0f2fbdae831916f80a038057327020b4901103310797cf62b89c052105c0d181a8457f64145257d720a188b69f08bd858d90177c9f0b35571b)
(k 9 17 0x1c2a3e0f96a34ef3a09ce20359a482a275d2cdda0d57c52315d46b154642122e40e019107ff8c9100692a39d3ab8c66166c89da976af51a6e7681ea67090cc431079ec0e028c40f8732004c604332e8a84ce1939b46d13c19742429975da35815eb0cdc7c0c88605df4984908e67d274e67d990ccea86068a6ea1b99a35dc8d499096cb8c22e9f5b44e10b640a36442ee11028025327be0a22219310083a0b220099f520f87a7cb70e864c40f00b58585f064c40e369bc541d3ebc65de44fe193aec0ffa7d0bb376ba8753d8fe40a3cc88288fe54aea350b3c47991478649ae2ce1d5521605618c4da33b0cda31975ddece9762ec2d233a05198ca11548d4353eb0caa6f012dc4e195481849b8796197a79679d531300a6f8643ff063af4c3e2ffacdda6b492e883ed248cc330487fa06a5a92335f3b8444d31d9002be6b1357e7517f6e4164c3adfa648fc93cbfa358ace8625f06ad605b917cee0202ad45c9ad253c350a81c629a359dc064c7082532933b021ffd8e2915f2bf0170a043c8d4beba056f27bd9b26f0246602328653a1125f3ba8333d3a770130d06d919af52eded608a74c406a88eed73e093b2d6bf4f8bd06825ad3e869e0eaf41a2aa04030636426a98f0684a5cdc490bfad901328445351824929ef6163651a0c2f816e4d903809bc6ca9974686a048d5b5ce2b34c26ce1b426126b4899e0d1a15a754c6413958641d0989d7e6a1a908d6a30e84c4e13875f4069387432028d27d856214684c1c5f468fb46532d1157))))
(br 100
(k 8 16 0x24aef4e941387cd4fa0302837ee98ceec09fb2786ed0ecda150ec2b77bf4636c509a5c81248d42e37ddd7209c49810b84a6f4ca60b8efb11409246a0b262180465f309492a927014b42c1bd46270977124c40282c7fb72061982e0b0f8157a333526c2f1a139e5865319becb812051983cbbad45c661d029a881330e9724e020646772151b4440c4e0c6fcdb3832251347409c246467721293e4f6bf99469b04eca1905f6274fef2955b41f638a80507ee0d365a560eae40e1726c8fd375023e4916c9c68ba1dd4af492c3194af90b0c43637ea0c83e503b10fad2832a983408c383e5770ec261e15968481812819d3d)
(br 84
(k 9 21 0xf3752a97cc28d990c8f4ae428a4fe0f1fcbe0f02866640643d32053aa4bc4bfb1bc2cf47c610c9b4767901ff05b08ecd417d8144eb3a7131b4e507ed9e2b804d6331b06e5f0c359ec9fa7989f68fa3b46d2eca2f6f4680c89fa4fb88990fd358d8bd1a4e1844d546517b7819771681d98378986d9566a92a81927bb9a82889b681bc82e7b3782cac7d3686a2d9fcbe0f19154b79e4e03e4fda8d9715b3800ad93f4de550cc320d7b9ecb40a92309fc6a27818f61380c149fb460b6923e34c0b46157716d67da09c7c0f037116c0209fb466f051b0057e070a89813013ea365e0479138aa2a80603cc93f5740a92e30aaba49a907f6554955028f5d130f209938ac2fa947aea7ec598ad76349715927b47937476330ade4853c97ae99dbc18bb954810c878498f05a33d03666ed469868d3d0063640a3dda7a92671542d72adf0dda67130cc4f350b5fd1a368186a8d399c43a03491859ecc395d6495d0cb1d66a75481bc8ed699699d2ea90d4309)
(k 9 18 0x3eadcaed376b1c1ab7fc1ff3e95e579085ddc3513edd6b50c9b4f37d2b968fab64e6190fd0d5ac7a4e3e8cdbeccaa5b8b447d8e5b375b1dbfb41656158bf02f70b86f8e8585e642b0c9e4f6a412abc764e144d60b2f8f4863b5fee49c27b32d0f2de275c8356c79050340d353eaaa48f62b93f4145856e571389e616393ed3f227eb7ddc276f80d6c21551f56e6115e7d2fc85c9c4230925fd8e05b4c0c21a905a31b4194d85a4c139bc56ee4d822162786159bcab52068d4f363f29568c1f1097653132cda65a9e68c1ff5493801934c9c406058bf42ff8268b87c2cd6ee0baf82f731e2209c1f797d34c160ad494cac0b03810a613d984c2c1aea2054b1e5e0a0d4de1204e12110cc9a6c7fd970840ba05ac2a1909849682b811beca3d0b85437e59422130bc7c99d414a7da3664c1f653b1c9b4080c8f358584e125159968060046b260bb9034eafe0ffafe355f052cc0281554983)))))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000000010000408004000000040000000000000000001, 0x110510000011d5049040010010000000000000000000) :=
(br 96
(k 9 18 0x62153aaa41a2187f2de1688edc9a5116c5af54197832072100e3f917845c406a0cbca31908866792d14e1d1921106a30887b884842ae0a86f539644e92832f10822eb7e0b506665296c2fe918c83a2241aa4ba195184424310a8151683e48a224207c86a62f2a845c438a7446594941842072b87fa237e1ebd2673c85a123ec275074525b075ca5b1907446223dc3a371911844244c9644622420487d125715c6a1fe8888efc4d1795422e20ce8d04d18ac7d84ebbf920882a5b79024661a025ce5a5b1fe812116ed585e11591645a37928242255b316e542f094b43500a5554550939fb60c273c802555f8495c1384464571a9279479552c83f416ce85a0caf96d865901d543e93ce2a844320933a3265b25f0da25147d5250632a63bc2d2d8bdbc07e8a8de3b12e384e55638682d15119441d25840fbdb64155da0d44088a44e02955b750040111269eef46c830886a0769a5e8a0f4e845c4368d87)
(br 140
(k 6 11 0x2f83c1a2a8622586807ec2834565d14058f60cdc42058738f89c769b36360311a2f66c3a6d021b01692ed8357)
(br 152
(k 5 10 0x4a28d119d2a546144beee232286c44dc15201ef9d034a2270b9b88d4d1a3283)
(br 100
(k 9 18 0x17c3e0116b57ca363c0fb83498dfd49b64271692dba2f1a93a4b36855dc5c319dc45ac246b2488c3eae20c431f093584790afd4a1245110031e3084424ae4611811835d9474a125703083110799c24248888d9a0d42fa495f6445ac865f7c21b180b26af9447c0620d0c63008f86a33008186a51314e9181e031180611c6e6a28ee0eddc1e026303c8491004efbf9a6486a150883c4d078ffa3e92773cd8e27a30511fe9949feab230923e7709c3e7997836b06ba600e488fb068065d3a64934020fa334c23ec1a9a2b8301f6df0be696a4016bafd3a462a45632611689ddc2c119dc2224ebc18dd23c51255208c1987a4c547e8185152bb8550a1dc742b010781f363426041442aee12230d4023b06a761fc8032e461449a9224a8dbac2319b44a3b1910a1fcc783f623650918ca2ae160db1e76a4c3ff57c848b8351d97cca010917e86312d34d949abe4241f207d8d84e0dfa83b83e0572894285f1bf4761581328a543338ee3c2c2213069d3d)
(k 9 19 0x2ff4d62f2eaf17c35aa57c1e04ff0b3581d25060f997648f81d971a8194b6302e6a639b0c4ac3c9671c6d318ac9e3484172f87c51378346a07805063e2f8d422432ec9bf03cee1f2f9da1f038c66b21971945e6bc90bccfd4c994c5c4771364b1f5f1484951b37a4d63b84452515f21384c4170220c15c3c85b336518b863926b99137d21145f2733135b660441f4b3c63a7c866c2f1a060b83c2da6492a21731034175c95ddd7c8f0195c92269886a03079dd0c841580e0e34b412d247b8f80d3e850b03e9607c88dac8535994922d9b091ac6b42f99d59c2166c462a8ea460f3598866253a868542f8c4d6461507c8f82588cba151989c4a07094347d2401a27499b1f670d6a90aa5b25863789dda07a5a34d63e0fb883e4265c1f0c43ff4fdd85e9b570c477430be177e2fa152e01bc8a81c4ef2e3ff0b11f08bc248a01e23451f75812042f9b0250097a3ceb36ce0328c4e0787cce777a859cc0fcd80e342a878e6fe31132e60b12c296849ece8ae9f17d3e16005244b2fc02923ff57c89e2547a4c3f9682c35008f44b2e9317ecd80d1f5bd7c2503c281ab8cba4ebe07018023d2695caa0785a3146da9601cf83b5b894b40d7989d5469c0ac87d1a93a158e03165fc2b6990d1cd86f1f1445119770884e25368433e961449d8eaa4481ca23b8a89435289942a3d318096c1848422d892d3214d3d90619309ec0400eae092701c1cf8427b4d9340241884073ee6460ae25b18ca9a61511d8973e519849665088a82a3b010917004a2e119452519b0a88f5fec802f69d18a7c512123751b)))))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000000010000408004001000000000000000000000001, 0x110510000011d5049040010050000000000000000000) :=
(br 154
(k 8 15 0x1087c210195cb62239164ee0187c2fd151b9a61f308e5241ff006eeae2290d281d3b99e9442577b1dc03393d984ea4609a3f061ff85c1fbd07c462da30123e571640c0316a188892c211909d6644cd281403231c80f9798694721fb05b0bf40aee1f1188c886a1745ebb0b88cb43901ca4ba4eeeae77824234e8b4e42fe7ac0fb4e8885e11054229da32941e294e8440d4ab0e994629051f4900a27f8ce944d02894be4643421e5567b7787)
(br 140
(k 6 12 0x159541a2773a988a050ec560d10a986f0e0dbe8880345529c44207216530aec85b37818851408ecb98d8d9388142e84c90dc18b6837549)
(br 174
(br 107
(k 7 13 0xd15268060f1d00cc67622534c48c2d298ec1f720d87f3560f806091dd089e029df2876a6e22792848d08031a97fc5fd35a79929a4604f26c8d082922660dd332207c8a86e944d1b815140aaac9a2701f05198dc2a9f9a5a10dbe8883edd55844511b75)
(br 77
(k 7 12 0x144766f066aa0f3a86a361909e9a1feafc76010d13506e9648ec2797815bc3a93c643311a7150457a750c8d6013ad3988f80a530a40535de8044fa7310644ede189443c0cbd00c3646a7066a7288547d54139e446bd1b5307c1a330f07)
(k 9 18 0x2d0045b4a231d0b4064f2dc2857e81684b699118f617d8cca5e41ffcf604bfd08685fa10f0b4f5018247403149fc5e4d1bc6ebb0e8352ffb9f972405268bff4306252e53a3702878c82ab70383a0542a7452148d48e8c42a250c1e11af8a5e40a8a4158553d08d43584219486fdd2f8141a072342a24a5106354e8498cdc256f13572192d868f22f07a1270663501988660e0c8a8f21a0693c4eb70188615c9a707946d9139e40e4e914021ac222218322aea3a8fa0725048eaf3a7064da2572b1c4d1196c1cde4e0940eb60633fc0e750c96c5e5a3f97cb63c8d554272d86f387d792e9cc16bf97206094eabafbeaa6134f6892d1d44a510681d6c034a2ff9d918918512f9681c723df4b3fc3aad84aba734183f4255ff86aef0062defe52d8152d2daf9f79c7b058cd12232f5cc157381c39275d531fe8be1904844798b434126f271441d153f8c40ecc67fb9c0977b9c35dc81b743b275904e0fd3ab9dbab613a9d587f1a93cbff03f68c0fba894e7358943a5a519d555bc379d8740c2516b940fd1d54f1c53284fe35298fb1c347f168a65512939e41d0307611b0037a6f3e824f24f0940e0d1fd3c1e2275224b60f2c86fd302dc81e1d1a8148c5b119cd7a830582918bc8c64e1d078b684e4231fc15038f88cbfe590e43c440c0d0e86a7f0681c0d0385bdc257b37938465b0317c624d5cbdc2f15088ff4dd0193612b9ab1bbf)))
(br 158
(k 0 0 0x0)
(br 138
(k 9 17 0x11018e79c4303939bc133590c8a5399c26e722888e7942fe80dd6c70f2226f131c8280643028062b111c878125d1388bba35009dc79138294272aa1f40235772f19dd2006f30625158261d128ac5a42320379c4f2d83c770d79037779d1a958daef0196888b60a803511788db20f9773907937a88bc760701f95dc192d06a9d2f2305e5ff599ce0eaa374607655009f4c613454d0733b421a6728a9d0cd188c83038ecbf90e432be178e6e4b9af0180d2883ce5542b018326a4eee159087f2aa68be5d2d118677d2100e6b1bce8aa832b018d5dc461c6b019e45e55029a6271301ca15101c72aa050144e8c390be1aaf4d1181a0e338e53aab0e01a1c7221098785f028e46a0904ecd5413728879ce7030ac0de73cd18630b154c61a5f1ac3855870e8840a0309d388b885643e38be2de70d65187739c84d1bceb740a13110182e439b9ac0a068ad4e224201fa1a5d00c460d39bf31d0e0321de61d6380e9c009461ce43915a1c06a724c0445c4dd5c85a6d73869bb4e111dc229af75730e07572afd0b969c8068c45ff5c969caa9664ea88457c6c5f0e814058303542736e2a822ce0c828da6b0d877012d8685c0a72169544a06f39b57c108e99d0e13a72753)
(k 9 20 0xb58eeb38884a7a90ed37f5bb934721b81827fa6aac068a551b4bf3b87c44d6392300c6f37579542c17d49b4061999c90dbdeeb10c5e159b94e16321103e93f94a2ab079598eda1719211fca7190896eef36bb956425a550ace41f0dc4ff9c4642e111c8585a5390d5856f3eb2700e391680e1ff059584fb1cb1db4191c9381d09dec7758b4da0b4764e551137898f21c8197728969580fd16d3806de379d6ef08969384e13551b0e5ef03618890084d3fe3e13fe26770189ff018b83a2b1571324779d008d43e04dac8bde1e4561eb35506d4ff84c7ceec2078c21f0503826024e88dac0c444f28826c707c1964b63b0b699e50dca25b2a4b6371f10d095833d0a0dd20ae52c96db4512696c563b80938c8758ec5602f14b60f9a1033907c32419c815a88cafcf66b5b8e5e4212e85c7283064ec5b2abc939d65b01b78d601bb97fe09854f20706ad84e5d55611ba3))))))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000000040000010000408004000000000000000000000000001, 0x110510000011d5049041010050000000000000000000) :=
(br 147
(k 8 15 0x5a150282df51b01c6f138f227169bd76746f294651b01e3b03e981f703d26e162c8dc059d6b3987f55aba748f015b212733d4e73a162bb582d3f859cd8a616e80f071d8b4e612053d02a0a1d8d80f0b1d8b4de7313848530e9642cb73a3167412d77e0c43c9d3b2d81cc325713903e1d1d894590da341c0bc9bb064d3058ecc23a1642ce60e39b7c3a810ddc86f0b39808399da34c24e31169bc3c24193c832649cb1502bb0b5710c7b47a4c16071b1bb24721e4158aae096b2328cf26b1d8163b06e3b43a6139e43dca2d3787905378b46c390e67207454790ee98d8294fca955783)
(br 107
(k 8 15 0x2e4768f15497b26b0ee05345f0e9acfe0b060d814d66e3590636312311a4d03fe1298c324f8d230d8e912b90e85f9a1a8f5726e1b045fcec4f9186c1c0658d1a461e195fcb9352343214dc8bc8d5cb28d5561b2346f710de991cd9725f1a89f90ab52c6352445e3567e6a59b45913c684e4b09e346a5ae62f964f20717255354c8c40a2ae3d260523810d4c6318d64d22ca716b09)
(br 77
(k 8 16 0xbf237f8167210c5fc2460eabc3b010355e6f25365ac240d23ecfaaf09476deae02f9269d422390b7bce838150b078143792e0c1600c89889cd61d814b60ed7cd6652141d5e0512c326216364283c090510a165b359343ff078a41c460142c5b0da288c194d3598837a1584740e074366f90481fa1a1900fd810d864ec2886c32309fdbe5dd456744b0941a791db9c6c518488c09738ec56741d90d5e36074e9385e4f0391e6b048d823d30a9ae75bd5c214753102c543d67459d951f)
(br 82
(k 8 13 0x28fb0c3e8786cb4b24286c06c7d9fa1fb0b0be6c6f01c1a55730fa1d17fa8150e9f4ec1fb7ab996b14e40503a64250f579d4070a8580a290ec169b0f456710ae683178148f2e50a6fcf52858aa3c89cec4a3c834b20f3a1294681050b7946f0f1f055b21c9f4619749c3a1f3b09caaa32e8020fea16034b43a0b4d5bcf306360e40a06b642abe1a9641a622fcd9680e4d529cd9ed9062151daf81c7b0f0b1f230b437f8320d6307c5a6a9d0b3709)
(br 92
(k 9 20 0xfe9534c0f3a038b4f6010045a3217f49525b4c94627a8355e6d1d27cef112153ec20f3a160c9fc33ded36163ff85f207d9645e0a2d64ff5b40ce83781f7ba2f7b5292d1e9b07ec5df70027695f54080b57aeba44b4a9d20d3bf55727390219d9ba744a0728a5876b601702612dd3aca7f4b6b4d825d797e43b15004dc1406ce8d46e5a8346a376b1a696b31fc1dbc72a846e76da010a2353ebc83566aa0092968de373940ac2191421a4b053565db59b9bcba760292c27e68c960d5090cecb91b969bc940d308a22d1babee40d288dd7d549c971e41c4a011d8de0cbbd423a069d93e384832578dcf207b51855e2d0f824bf13fdec8104a76ac7b2886e12ca3c86b6a0d0046aae9db96b0120251002519d55b58026b9f1b83b6b7d04f6b288c674110c80968d61d9ac046b9d0c5ec7c6b0ec02129d10c610ea5c02de511acdc9c4e9d969a8580585e5fd0d03938163b3d969dea15585a1a3d98de80da736b9ca725874d60727075660d0340e51272d2bc6b0294462ca2fbd9773233bc5f8a49d8e2d9909f0b315307fe9902bd85a2a13ac8d6050a8f21a009f44fb1f5bca24e17f41a071882cbe5a460042ce5d4288d554f30a9ad2c5caac8a7f0d0a8291e17e9183a012595ed63b0381aaf03aa938dea33686a7f01ad62503a59683a06875ac4a6d3a5862ffa8cec9c2d1c8547619790983)
(k 9 18 0x204ae328294d0a83e4ea03e8d32cf0c82a446481f2d62143f6919b26cd60a219de1921a589c270692dbc4bc917c761d028444d0f1e41a2143f66b4b0749cdf2e0f90b09005af1351262217dd367f2f8a90a7f07839ee5d14151cec65f07a581f365b0a2e11ff81f2cf0140f366496cde85218762a010b4660d1496c020e679b858f6370f09819d0d73207c8070ab5bda440f0ff227fcb8586e151880d370a9cc62709cc2e5e040ec3a17b20e8a83a0a059881ce16fa64621e01e841a8063d9ae90946604dc011ba65924781c2b023da043c0ad61235a74a119178976b99026055c01d324fcf408c57a038c43407e9bc9b0d3d8acbba9180287ed22159d0741e029ffc62370902dbe312301b40a1ad0e99b9cc0fb0b093a9ac8b0299031a58b4242cd69d3357647934a0918101318430ac08860b4de0302174a408de021942ca463050d542634c9885a6f1523098301e1550b246e91003854ea16f71d40e620f9799459d95))))))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000000010040408004000000000000000000000000001, 0x510510000011d5049041010050000000000000000000) :=
(br 80
(k 9 19 0x1665317db21b18c181f12dbc9e36372fa0dac3b8c6743a094699d062e17c2b770dd3e621bce8e85c2c0ff42a9d2f8e85e24d329a0cde051585d0e5b0d53a5f6bb90ac15b9c354cce0276a34a63b814ac5f8318ca43c9f0c727da5b9c068d9d234a43fea3442be4a01d2c6e4f894160fa15184f83e842536a3994380a361080e0f0bcc80a3687832f03c051a8ac0e9610d19465d9b0840a1788454a74783c19068849d7e0c5f02b585f3c834eeb5834390637c9ac244d008d6132641a1c1d0c5340326322f20cd6518bc163c6c2fe812bb191785fb0981c2b373a3c53f3a6b178be12178a85c093213142131f5fce97c6e17237631a972aba30946ef93a2186e020527d81e3c37870d79d3777112b905218bc02368550e2181c031e9337c91281086e4435f559dc2f00842011b03a4cdf213060426a05091b854999d20c02370a82709c18de5c2fb1b7402531bc783e790549e374b9d0de1c9f61b8541dac0f7e33a1e21af8597621d094c050a90e0c167883c02370ab5818880540dc832521da7cbfdf14bbf02009b22e2a9885425859b8021783870045fb749690edf0c4257206ee0b9ad3aaf0ac9a9d35b64626c97edd30e358942f791a93a2f87037139)
(br 68
(k 8 15 0x2852dda778f4da4c11f66d28c27a64bab3f9563c8a0a0148a7f7bae63c2edf081ab051ab642c2b538b66c242dc29fc0a04e0443770b87c3c1306d1ed37a888ed71e9c0d184e2f8d146194d898bd9e740ace804128ee8d42091b28c1b469ad4262d907683810eafc362a06034aaaf01416d9a3258d836816cbb80c9c8f04ef9c83688848094792d92168d78807426b39093dfd30b86cd60b088a8960a4512c3a191337)
(br 70
(k 6 9 0x12c562597831775f9ac448d3b8644ff87228134b5194c0b0209496169b26cd6df14d42164e8cc38ed5093c443212004322ff53992c070a804328109a31b)
(br 84
(k 9 20 0xb85a325080c3b4627fd66010f2952b1d96d4c1e154120ca8c960907cbb81893f63f91d8042c5e365a7204b3854bc848986b4d28831d722405dc3581a9f35bba6ae5ae1509b3e6b7103cdc2cc71680c771dc6f3603530786e9632078718627ea9a8c3728d5e1b5d05f8ddc06638ab0e25671bc8717f4366b4d5fb88e237fd766f1ba845b360312874ce326999cbc19284e50e96132717e1b079dc0c019defdae0e804762a5a04c4ef5398e9dcb60503286050f039d6052a8510095f192c0ec049fd68c24151bc9c322986472020092d460f0f021680c7f42bdc02363880c6b3ffc8835d5c8a4c368128592162f026d60f1693ec550700a170a2589fb078589c263b0dba60f84cfaef0d93ed0af20281d18480303a880585daca2931b2f80e529a0c41c0639428a8b333b18a404ab05d34de1c444b0644c5e04dda3a1592e8c02671e4560305d2c445e122682c071592c7c5f42b881b0f8dd4c661c5f5190b0e0527c0b37028a1585ece0cc38a939c382444390c90f56811570e191c8883a2f150092b0e8643e67a1258020f03c3c7ec0aee0397e7287038d)
(br 100
(k 7 17 0x9300c1f20b87785c17635d00c78245ca8e3c1206723602dd2720a1302d420918c02a146a6c4a332e0e45e1c259c8364b438ba4dac1b0f8631b438c84c0642d260c849ac6dbe0b89df80a871c9ac050e4126f1749bb80b1b5f4d05f190b17d4e291724c16241b4387a8a41216451b3b9cd593831a69dc45934884c9387024721bab1731412876b11)
(k 9 18 0x1f6120a9bf145fe9ffc05c78c6110c4be0f3587ec3be91440dc59f0e169dd1ee9050dea702d54191e456eea7378272f88aa8487705c2d52a18f04a63552705c2a06721c85c1237938de6d9715f680c89aa48900efa2832170647c066f012390da91e4226f130b1141639478891c93e778f1fff6802630cbb44c2b024484502150024e19065bee4008c846acb90bbf82e0b09845164c160c0387e2426219dc0b6e054c6891d128c881434f8940e4e04c562519038137f55a04be220537c82d09a890a7f418950c0a27c0a3a2519086070284c08580b116b00e170e2297828c785fa050b2281706720ee9902c783f64215aacb4a12fa4c9c458712a3502c99782f02c79c8ba5872454387fe1317c726207074d6026ff0677358887755e38b925f5a9caa272e4b434e49f1ca1c5ca280af9724b00c5a2e0f84222390193e77811e49627060b1e00d148f050a81ff1f4961d09895140fb4d8c8feb90b938328113c3c98790f828c70358ef213968e895150f2ea6034a22f048a2056d0158c831c8a8130ac19bc5e7772158348f392502f1386c18380d811782f37e434de938f0320fd8291e9353450540638c5a1a319ac79c82a8ec1fb2282c15b2566f090111e0a071785a2f319c824091501a4a09b301432456fe84d8f678127215ab1726c0117864dfa0778f1a9d80854a2724b87a31b))))))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000000000010000408004000000000000000000000000001, 0x510510000411d5049041010050000000000000000000) :=
(br 154
(k 7 13 0xf1385f02ef81c6209c757212875cc0f224223d3706138218352c7ef9e8b241964741e060177c1fb39070cdd099c0a3e00cf43e2733b98a1739109c3ff3a23d22a107c0816bbc88070e909be48ca1a503a075ca4c3fe7a6e08d7e0188c0aa599a117)
(br 170
(br 167
(k 8 16 0x29dc6c1b3a01fafa6f284fae31d88c142b5b078d605394ff83d672e81f4ff826af7ace8e4743799c56e3d32cdb8f307de09bb4af0bf18a13b2c8b2f5719b44fb9d72b3e42b1ff4f2a10ac642b1d9ca7ff1c171eabc231307ec79adf8c6c7995984a13b4ffaa8d65b679422142d74d73a3591814865dc3e7f1b3a48c3a83d907a8939228c6466b1446cde15964de022e1b58e0f513190818552c96fcc57f83edc8fb33847de9954b6f21987467ef018d5bc632ac14d65f0d90f58563b318c63517cbb57675b39d606268dfed3144c63a01a05261e19f2030b69baeec6167a10142f90daf3319c994767a268e4c60f5dd0827dc18167aa19348e18463d09a05ea399d37)
(k 9 18 0x651e7ac8503d580e3b310ec4ade1e4a2611126c22cad61605b7c1afbc2d2279110e29ff3b8cd848c0d0a216171880e51eb06fbc4432068ed22d614476326135922850779142c764bbd2cce616d02d765d3bd85be740c8ec2c0b1702dac779f6746ab5793084a04474c342836d1b44add30b79b82b06a59f4112d8641ef225b799213038166b01e1696288a4b6f2221e84cf25f078cf581e0d039bc155fc9ad929100b0d8405af8021e050a2f26327974c48c324dfe6b4ff86a010026d2b3cf7984642b3c80a2893cc7df6edd65370143b79259bc28a596cba07ef0dfe7901c5f6c209476c21d8ccd8765d7193a9625bafcdac0d17e462c3379e60c6c7c428a8191e85974c4d6718b96e5b54814592d86a9e01771b0d617b7007cc0a465096eb2a9078160a3580f3d64d4e285b82f283e0cdc052c83c0e6b02cb70ce99acbb3a2781c0761359196c6b038560761418646c09878149e593eaa42a22f22cb94f20296d8427d96476159840e3b0ebb8371de5116d05bb0ee91f23b336f03057d6030acdaf2358d646ba0efd6032b00a4d2b1b258c9086e4f0296c11508ec1e7f02db8fa5b79144fe053c984b6279843a3b776d062667f6f39))
(br 176
(br 92
(k 9 16 0x16e0f4a232b731d08c7da0ac263ada358ec5631a84261913fc2beb2d2725c3e099380dbc12898b4023b0d4269754bb83a791d83211132852e0fe4869ff2d27dc89ff169424e4f8f552723ac4d5e3d110bf232158c65aa90d44c5eac632a9b4de15894d61331969886395a16846fa9358186537068c4053b10d3215b18eea47caf3e8ac3ff218141598c745a6e1dd482563130b42da9649bc5602194526e060b58c7716818d3656b31810b1564e110c8c631b1caf0c31823651cb5938ac971e1d6321ad2c1ac33cd998f561626058060b1685b8e2a9c95bb6a5bf21f4423a79056daf3ef1f4daaa578c42a21a7094b4511c83811b28e41fb6b128ac960236bdf508f5024e5d0b4642327da0b54e56550e884720ac74425516b1a642b521e4b41d16a9c7907a10acdf52061ff)
(k 9 20 0x4c5a7742b3f512045a6851317a281f2004071e152d41e89a100d2f0c8ac7c55a5d7f279210ac0ea401c8a2c080df965778fdf61a440a12c1f1e5fdc081fe81c7ff099dc0322c31ff8021300377008544c646500a018926bb80121b2a843ffab027522b020fa846a5e174a1283c53862563a028b6e44a318ec3c640b479560fdbb4bf0203cac4aed65270420576b7c3fe130740e0f02c9889e856dd2180e061a9c40607313ac311b83cad2e0ed39e4430283ba70ff80a435c97263221dbc9d786423958e0f2b030a24d711a98c4c2b31b683b07f580a0ff87c26771aa59b54e5a3223f7c166b0ec6601288d405ee98c0203b90957c292fbb5221dc2e8604319283c976b65371bc7a970ee2b1a8177c77ed0ff8516697c14d7027565f0514b2a064c890f90c51771dee45322424e0b75cda368c83d09a4503da4eba368f4261a92e1f0ac0adf98fdf0d4c61f02c88051b8f6248a16b69b24ea703244040281c81189bc8a4cdf012e57cdf255a041f6e8d5b2be0f0b03fe0500617c8985b5888051ad0a6c1ccdf299a976c88f43538855b25089c5a6e165e46074daafa15582f3706f58166ff80181310046a6d2f324ec6c952eb3b0b289e968153d0dc62070783b169589fac2d07c2d0bb491142efb2151891802958f2da27a1810339037eaa5420513910588f0b089e856271e46fdb904c4edd1ad58187a1e8ca64a71285a372b04d96445e0d4b4e21390c5eca00cf4eb36898c8591801e6aa42c7ff3917))
(k 9 21 0x23e855209b655e5b0381451078164f7c4f8be44be4483a42433d8577ce905127becf0f33c2a5084fd2cf09c8e6b98863b9c481435f07a7c2c7d03c765b17d785125158741e5b5f868545bc29fc1c03f5f7b403f5cea40b188d4738503abe1d948761e322fa140a128d43b7e4e2fa44053ea04f602df80a3b150b111325d5e6f1384a0fd84e251d8c816076500fd828540e310b1113711cd22078050ec0b681107988ec1a1503968e60b76938ffc91668320a934742c110705f911858c43c4dde74a10843ec63504e4ca907ee746312875d7da0650a631a898a131cbbac7c1ad0939520741f423e0784a3b1913899bfdea166e01a1d9bd086e05ce8d4b5dce431c297cc91389d1a89aa84fcd78293c3536954ca2b038e4de85520da19318e898b457660740e262d03aaf1bd09384f59a19440a223b09e79a1548ec50aa49e3bde2b2ad66a94be48c8272a87fcf23b54b084ee32e9c9bfc27168efd46c93028357921846650ffce8dc0d56a3ff26858d8362313a230b488dc47240f63f9408840f9df1b1950247dad6678a52277aa4de14898c322ee0cacfd148983f6e22fa7d52710980b2246210ca266107ed2e0b370adba3ff9c4e476938e46316aa44f21a7ecc0501486ca549cd58f22d610b1b17))))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000000010000408004000000000000000000000000001, 0x100100000011d5048000000010000000000000000000) :=
(br 108
(br 158
(k 9 21 0x2d8032e374539b6c4ba242c425fa2443629b07c07727704c674c9eec44210a2b8892673d3bd2a360a13c36135a8260271750141307f5140fe84c92ce1bb119e6cb1db5f0146e33ac62c7b1a00c2607f4932b620bc8a49670181f2089c4322f33d88588a19089d48621019de2c09cb9e8e20d4a8846ca4950092a0a3d1b6262f0c9dd1645670df18ea77218dc7b0b4bfa211d59e7a3700af806b1097451b019e2010f89ac46e161f4da376b84c2de2753d37c0f90dac62ca40059c3fa1b002ce7a97db02fb4933a2d620083cebbf1a4602884d7010142d0b45bf8250f5543fe8b8d01f0b1e91414eb860280ab12f8b6640f9c4428d45119ea840d5988cbe1e908da48233d0560a249eac4463fb64c8dcda3b1ce22754bb6c5e02a489f45268f56316425213d251a0c948940e0c3bc6ff07ed87c6125c6e6f645418d8ef07ec5fb3e87f4af06abec54859d78c3e85e282517d9f59c3b833d3b94e05f637e91446831ea4a9c1cee067233825012d9386ff2d0bf2cf1686912191c8dfe676f1b9363d0284ace2601b2e36030f82608a168b971b04f17a185b897f46e46618347ff0c8bc5394c3ee6377199c8c7a49db9d1d3320bf40a450fe84c7d3b80cbf1ee29c8fa23229367d46ac449051f109dc736289b38671c80e13eb0187f587c6368e406002291cd780cf459d780c6d260c3d87f40185c1962469ddba3)
(br 154
(k 9 20 0x3fa9b149d57207f507620f01e0bedce6d621103337b7aa02ac5ecb12e43211d52c5ec841ca866d26113dbb9be23db7be0fe8681f2b103c5ea158ec85f6aac435ec3d8240adfb65ba7b9725e845feedefbb918221d41daadb07918dccd6dbd82591cba14728a00d4529478dc1c1f067e08b62056ad58a13defdc9aa7b6d889b683153b5421cb4de432336d83f24f5bb4330646062c9d52a1cbb90cdd019dc1fd13d4e795795e4a03896ecfa0fba9dc1eca3a8c949ae0eff29028becfbe20383dd457eb81c07751bbb9842282454f6616a808884307f46e210f1e4b239070bfa17ecc2116a98c3c342d0183fa02124e40f0d032925aea460fec1a0fef54153d91ed800d27752a2129b93d1d58a0901ff9b00fff8cd9edccea3e789fb6c450e4a4f4493cb6d6e256281ce8123ba8e6c03fcea7cf2552d360fe8ea9b0f83fa25d5970adda12523b8847eb98503e1e073b81fbe0beceee60feb383e77054ee011fc0277ab1e949330a031d4fe0cc93aafc43624c80f1eb7c972eea07c9cc07c83fa9522d8888328dcefbf2e01c1e3f933e4cf67e1f819621fd238b)
(br 96
closed0_0
(br 170
closed0_1
(br 156
(k 9 21 0x34ce1813d806013da07a4433d857a61fd02402490024370a485c182607f492099f4f2031597e4242b37c1d8dc780cbfa0983679a6a900d2466068cd36068585fa0900d260d9f021e44c1fd01b02893c8ac66122167bd86105b0cf666a708524563fb05056215ff9842da3b0f223fcfb58706130ca0b9947802294f9bc07da920659d521d0fe848ea3fb3d1f8070fe925da619240f90d9982fb3b8ce4fd0d01fd329dcde3a89205123307ec490db7dc828193884cea11dd03faca009fc01dd13402ca008f6e49fa52148051984c33367b1fd80d0f54d7099ecb6436a81c9f6786ccc9f0781c426c82de266523f03c4d4fb88740b52604137511f63a0fe80af8567b0e80c02331f97c442b198272b3e9497c33036d17c329d51f652190be1d2fe884469c298d8fc1e777893cb707f4c25b3a94816715c85a3d03fae6775f010d231ec160167b06a48be05be130a6750b3d925841fd9b0140356a92035241fd548bf43302123607c81f63f14e0d8fc8123a0510ee4198fec1bb92d625bc024ac3fb02a1605346108892ea0d01d51aa566aba826f20d09333060d829e89f5a8e807d514a483629110cc1aea05af8df2f9dc6c040599824be7706b0918a80ea6c324eb33ca4a5c2609a9827aa09eeca6670de927a33eaf6932d51f9980d0091bab8e744b83fa1a3f09874054163da9298fe0d3afa1b42a05836ab0d3a3f07f4ac248fc67061307f4a6d503017d8769c0bda3fb37)
(br 176
closed0_2
closed0_3))))))
(br 88
(br 156
closed0_4
(br 154
(k 9 18 0x1b22b0a8651e392b80fed288cfc216684281911de4c028ea1402391503fb0e8563239b90df9390a815dd5e6c15a3d22111c87f41583fa4b5b9083c72ae02a0fb59118724566984b23196862b60452d5cac0fedb2721132879f89f0092237cc9b34498888d5c5a9b5965c009c844860f5a8fecc27eb910aa83219404fc310e43fb3f3d0027e212b9680d724a2e128217b0f07f62908a040421c7f6029f248a88ac917fc0fb1ea4c931eb847f62e2b7500f9b4915874963f0741a0a92a671189cfc0d1f96a4a1dd475168fca94d9549d0a26c843ecf462141e250ecd84814994061e9f254866c3fa03a254b0cacd454787f4fc12213a95c5e2c0685402ea02964062d934ea023adc8578fcd9d40d3f0f49142054ca1c6f363f576280fd874b94f8e4566c267435122ba00722f75d991128c6a0847e95550347e4a5d1119dd5243fb4394a953ba1c561d57006b693d543a0ea1c0d0a221fdb1)
closed0_5))
(br 168
(br 102
closed0_6
closed0_7)
(br 162
(br 140
(k 9 19 0x438fc057342c020c42c5d1e03894be00bbb9a552f8a80e01d9fb568fd73d3342a27f49a557bb5c1e7a813f23c5b2995caa078716c7e0f478188f07859e8142de697e6dc4e5264080e5f2fcc4078f01cdc650e96c376337f8bf8f028dc7a7230c38c63709808583fd9834b236bcc6e96054389a0500a1d5d140c48a9a011b8f42cae722e360ba6c4543934163f1506c7f1211536363fab14402d701c4f2a81c5536916b895341ee203f4de0a1b51a171c88a074303404bb148e56c0105114de443613c9f625078adf415218147e29814b2023a2296ea626221585f1100613269bf50ee21b530a64a0195f28be511c892e21e0561b100e0f43a286ce5298543601a552c9bf5760f45468dd2222a3436b6236316028372fc36b20b15078211531acc02130511a5)
(br 104
closed0_8
closed0_9))
(br 102
closed0_10
(br 156
closed0_11
(br 78
closed0_12
(br 96
closed0_13
(br 174
closed0_14
(br 138
closed0_15
closed0_16))))))))))

private theorem closed1_0 : ClosedState 0 238 (0x200000000000000001040000000408005000000000000000000000000001, 0x100100101011d5048000000010000000000000000000) :=
(br 166
(k 8 17 0x3c96cb2b5199c83309866133fdcf90d845e5684a3b01864b2eff3084c159280cb34233290b20e21024b21943164665219898780cacf484a0309832b2a55d3700c5e1c4650daa00dc5cac20cd28e6c40fc0672b21d04c2ab11c998083a36838cc076901c66ba0b213abd5219a43d15b1ca58401ea8f49e092f0c81e010c874567e0c806136100d745f63c60325fb7904872278564ad20956948cc39b100803151d83)
(br 176
(k 7 14 0x5622592812b3538e8d2291fac4de1d1913c7e0ecf22d25c1bb198720500e211e9d8487609c113f62192d3cfb4e3304a0919908338e072d7329c726f6089466a61d6c10f8c9e4256632424d23f0acc64a960653e9c4f1eacef4dca7054cc0e0e866e66f390ec9cbb398c81d82908e4050737a98211483c657a6e063189c723187ac4379a4fa4ab1330a53e0f198d)
(br 100
(k 7 15 0x1228c944b51a783e122b19098322b03f44f1fb24850fb254ab51f92a591a3d22ae84f44092e8ba33620f25fb09028f3a26125d08322b0883e81aacd2611109866c5641f13c274e0becfa25098d296030b24b09a9c07922f0573bd)
(k 9 21 0x4d3e60b340f911ea8e42d0500a337d098e401fa7261590ce494f8c2d5b9be84048cded6eb511f2b7308dfb76078bfc5e19164e68c3050c3c9701024ce7a852843086706ecf1450be41472fff0ec4a590bd3c25758f803894141e23215196a58c22a874cc451c83bc64bc95d022150c8849e5934f59c41d08a33158a98a0a5e0ec3ba315108760e22198242a5681447544ab328cdec237b6818e253199c98e6f038bceb2999819179ffe0a336d28ca329f48ce9c725a1e2052caf40ca70e82467d62226368cc5a0381fa3b09856660eb6818091483d586912818de3e5e34885766719094e43ff6206556a36084c2787444021283d567219593b074b23b0cb049f4e2c84c270c826594ba729c3a090f84c7fb4f0accfac2a875665c138bc2a2b331c8152f278c81c7d199b56412be8ec9eb70ccb24fba30304c3a0156456079b6d42eacf2a143a22094120e690192c6672278c9680a011e9f432414ce4aa70e93edc0111bc4d222278c86923029791362194b2420cb489e5eda0da2fb3e8392ce6f5cc118781d0a1f0f61e15039a5cc2100e062168bc9846669b103cb2733d8d06667d512e34291da3432420705a662609c728a4b03e3439468cc0564e301d6e1d4b01e34329e1c9aac116a520f009c84c4f0eb69d8da06330cc33390c969120119872b525a14769c0ceb83c69078d733f))))

private theorem closed1_1 : ClosedState 0 238 (0x200000000000000001040000000408004000000000000000000000000001, 0x100100101011d5049000000010000000000000000000) :=
(br 100
(k 9 20 0x2dc5a012b8027610de57a4a1dc18870907f8f22d1aaf55e35992c1368488827eb6083d94275e929081788d830e47573098214a392b483b025e486041ca35360e3b0ec2942984864a3483fd1c048b9086fb2759072a60f01c566b0781fe1596bc8d42dbd1f45a070083d640c252b83f953a8c56a5092c80b090096a4a5947304da572c8040e13b54a44a077e048121e3498c611cc3ad46b82174ad7a612d17a2d3960a35272e0fa0e1785328542221235361eb27a348ca471444ad2960ed2c022d091655c4c3503a34489cbc452350492c2f22934ae43112d2524a056594395ce44f53a8e942c12028e1d62b528e7be46430b0950e07690481e8d1284ab21c854657b7e066b8443b2caf4044b0f13024f40a60bbf390300cc70ed608e9e25395b96447048048629098c851471e84d741fe62158461701fad1418ec62f25e004b44a4b01e9607f988c89603f5d603ab270ac5e028badc4e8f4d9ad5c7c0242a8e16233487ca52c8d42fa748a342143af42646220495c266b1280f848a53d34512eaa80b858ff60347590243e1e07c265713fc8e125d2d1902ac5191799d4c471099c3984c248ca64e00c5a877294d1d84590c84c3e2f20e840ce49e45e8309f49cc16c43c964aea558ae8020715e5c46b18728c55252bb38ae5b89cae0e0c9421f0c9a91c732981d64ec3a4edb403b0cf8674426052c117067451c942b0acf24a07834b3f)
(br 96
(k 8 18 0xb24fda0dc667a382d078f9924256a8ccebd6485fe8e32066fe0ad7a5ff315181c0c7e72008cc37d9443a71151099e211988838bdf25567e6b089c86764848d472512f05e8a07dbc472ab0e45e2a2e288cc3a013923e472f1cbd817091a8b2388fe443a23aa04d5117ed9f6af45359cc2d778ccda391c7243907f82e7e321c8b50e2fd9ee2d472f16444391d0b2b4426b17f42e8d0ffc31109ac72ce461a8dfa331caac674391cfc470b11b08d1350dff00a3564e21bede4661d0f9ba2c93e4470b0f818481445402033f27c9ecd6720a8091aa38e55428848e4b41e0ec9e6703fd1d64643946bc4226b23024a2331c9bc590391e35ca4e38851031fa351c1e2361a55d)
(br 88
(k 8 18 0x26cd67f39198723d0903e87310745ec1c95495c4e1c81f651c8710f84edc4e4591091c45e13088570f9a592fe224ca12629f8713cae73260495e945c0e8ad46239c95c4e110905fed2876b146213d5471f9a69d14b0471700a6d95025588827f82a2191409229b27cb981880dc51a723d108443e13178bc98ca3955aa5921cb354a6297876215291c3ee613171cc3fa2960622e394d8069409844423d0b47c722e9b937f05a210989c277f9308b5ae82c95984bfd17164620ff1980ff872384c46ac8949e2ba35d659874b0546a2ec68e40ffa53f)
(k 9 19 0x452385217033910819473883c42d60e47a210f23cf8651d0b8bc2f2690817c895874260bdcd35c413811220371339c81db3e582510e6bc2616911e9ec0ff35a3988170f3945a5b31359946b471f0f417149cbf82500b38913104a0ff4dbd8896e81f5c76150ad6c5ce4fc05678449d874645e2a4ec5a130f31014029084d9e62079ac7ddf2170222f51079acc99f1a2179132427260a8a11f5605f2b32b129889e3b308bc3a097f1704a17c28844e9f8f0b7452b10c2b0a16094ac8c539a8e13cae8a05dae155f959ad0a09470572b39831456987933902cd70a8b8eb173d8396c0faed1a3b308adc64ba78b8088b8e8adcc314292a39fa5802cf0b8445b85825f13387a27f888840310a3465cc210985d14c4050b80aca03c642e623e0ec6fb228b80b2c9a45c6414522ba4b0642cd2048658c5d94d6062866b228545c27f914d21ab582e6b2c8e88986142c82451313f8595c088644691559fc2caee6028e2bd1ce2052582b0a1117e0a8057ed67b03122d6250e627ca459e16467b471acf607fb3914c4053d8e2965d7f00cc173075a4127a72064951a0221511c6ae87626ac8949e962e338b20b1d12c2826c69cc5c160215fa4f730087a230f4a2010b2152cf64503fc7fe1cc8a013d9b393fa5))))

private theorem closed1_2 : ClosedState 0 238 (0x200000000000000000040000000408004400000000000000000000000001, 0x110100100011d5048000000010000000000000000000) :=
(br 156
(br 96
(k 9 20 0xd456aa2d118e27f438aa051688e0c232b09c3fd598268c5fe0d41a715756f08bdb71ba44124f0a65bc502c24530d8dd4a8248ae8a8579e44a2db32785a4446be59954e27f352cc791ad288c8313e7841406c197447047e22ff03ecbb7a3cafd22372ed2b86b44408ada94a623174a6a5499a644f61a904a61aaa8861533ece2133cb84bf643e8b381a030995412906f54c5b5a3229a945b1c45f2a529462a32696ca62dde8bfc64230d94a82719757a4a2238f086e13ec4a791b93c443209f63e2d1446e94ba132223e8cde8354cbfe298822b25b304a48920d368b415ad1a862712196c467f111fc85da504a1cd249a950754a51694cad2084c5d3ca1ca6e214c53490b33a1cd27b16a18c83fc015e46e225b224a219430ac361b819182d351284a2d57afae88e0d2ec144611b556c5b4618f7ae103ff14ba538761)
(k 8 21 0x118242a07f2b5264e6471580cf622161738a4c2a360f06d227b0b826120208c239903ece6360a49ab4474a104cad225a3c655d49af4ae2e849a426a78bf2518302d7ec10a80d154d2885cac6d5a050d2ad0481804dc15c240491d1f65b4b1b568f20304804de1cc48f0f2ba8343af50d261515cfa174c827c85f208b4a1a3a4c8c0a1184222850462d434290a261757824d4dc230b814350d6dc121337015f17ad2cd6f824ae9302212050260414d2c928e050b52a4c2e0ff57e12ef54a3ff03fc8173691b7f06c027d0b88c26259741e032dc8a4dc6024ac1946571092395cd2411b9584f5b9591df52dc60796e1cc41b5280db1d3c2696675691da59a269c5660d6048213261aaebf847930355a05438823734a1c022f923988711b2395a05697fa3d5))
(br 152
(k 9 16 0x2be7916570f025320768a4d8b3142a39d6312ba2c82a927a5c6fa09943e21244c29f9baa278cb3e316902cae7236a0468d5944fe2233c242e0868c357f0248ebb650b18d7a07db3da714e602c0432578241ce42fd9f41508fb7dc731e2974411c9949a2d8e4115d0b091062b2ab497412a262059ec46591a212165b4de54a79cce5740b20802737a0f68a693953b105771328da3b4dab2893c20b1c6a176904bf86d069055c76a9278aeba2ea88ca411c84988ab2b8c416396966a9a58d89e2feab44157f984ba1185cce5703c914d175149122d5888aff2eb29092e1aa0d52e653034ae4b965045f61104322b0698c63912bb9b3b4885570be446bd390abdf059c8d809139050d0a10ea89eba174a7a20c89ced8cae144321fdd3182369049dbe81e01c730a4f15416536a98b487cac1cc0eae5d2985d035625d8c126236966e008ca860be40fb0bf48ad234d8b54390917409064862c3610daa67ad1cb4813626e0ff)
(br 176
(k 8 18 0x2b492c53049255c90c4e413d041a034d26253c54b8310ce4898160c44c1a4f69a54710a8e72960741a1f29524e64b0b1820518c2681499052cb562bfab848e6af01824e405b8811526338a973c843c50d0b0ba38248890472ae12620b84c1b1e0628aa5df49b48d85a8f88447cb156e1a4100cfa4e01b4de62cb74997a3065e2d3c0bc598c069062d147cdf058d8c949de898c6353281a65208f84a59b872278c4ae1356a2e4c3514c1913ee4cec278a3151e1d9e49e0eef85c448f8103155944442d36931185c11959fe06646c7212375d0641b5319cbaaa15a91a52ea4968c51190472363709b1)
(br 164
(k 9 18 0x9499109fd3c2333c1aca34ab445b484cbb3222be0697a0b3554a65c90bfda61426868ca0d4f1f4824a27935646a894efb412dcbe17229ed221fe8bfc25155aaca1fc8469417fe7b494a06907352e27845642c0a868ecb221914d29e4d193129464a98d4135dc54b8d81140d6520966662cc50a01a221720e7a4c174f9ec3c0a46069c43116c9902cd0b81e9f51c991d161abacda9f0d08ea3cd49a4b2826822147f172c9955a819111d50e2435aab99457810459a810be417e5a6711157017d524b2c9988511a9954603f40e0d570b498f805f5594af26fe25d5d046cb73449276c72dcfa4779084b7732b92434a20681b76131b270916c038946e7c1e01d82d51b23c2944252eaf4b206512e22b452cf541234a5d9a910b825aa8e1582c127d024368e5a625f39244123515813aa1158c56d203ee801fa6d354342c594d4a1bed0a0d0d49c4ffd5810974f2ba18948a320b58c2d3684b28d520882d5098b0824f8b5299c2c432f915aa790595c12c610b541e197d158192b311f085630baf65c12086b51132d58c7544c164d456043abbe0b11b18059598d5c25275615c160963311b37)
(k 8 16 0x396a8e9042752c368811228583181118b32647d5164c12c85c650d8fbb104f763463c8b42d0108d24c127056631a84c1501125ff56042d3958876132d98259023020a85e4c16560e42dc4c66227aac9a5b1f09c224f7f0b61fe9d93c4639b12c4b2158c4bff1cad544265a36ba099520d0e4b22f9c51444917d9864e1316e21018ff716c309918e5ccc7098929757f83e5a8be46eec03e21c5238b3551635516238a3917cd19b8a336874765642875643b16a48f6721085c9c3b25d1f2410b20d0b39c5e3)))))

private theorem closed1_3 : ClosedState 0 238 (0x200000000000000000040100000408004001000000000000000000000001, 0x110104100011d5048500000010000000000000000000) :=
(br 166
(k 8 15 0x1a6a4a245499d2a9018cd747e06d75b6a62e96c6d869454caa2eac809324704c5871332799c33db2c80b80d649f8a331b11c3e61944349e032d8497806553893c1e639b49e2f004641ea63f0b22fc5198af1799b99146d04330a60217191f8dff23abc6a26d6b1466209f43f6c530ba2fc529a28f33fea396c6d844594c2ece6d19834e90ba281e4710848733947c249e6919978b23f41152e9348fd9dea33613704353458bfdea0a9b83f17fea8a2c3134fa8b450e63faa3fe195)
(br 92
(k 7 18 0x3f963f289ce217077a26d111045ec90bcbe2ca291f94a101904fab61d984460c57a8a097091cba04e4ad9580906af4445e57cc838092ff88e0f1401ef4ae2ac1b45165416c2e64368457499a909db0524300859a4460bc224199058062dcc551448f9835306516731788c11179055421945322f02c5ef6e65d5333)
(br 153
(k 7 14 0x6b3ed8ccba372fa9c3336cba952adb71fd9336e254e9a0fcac57a56a5a2470512b2390d059f6cbab60699c333e99d5e564fe508233a98cf6c8cb20a6d54101eda546f208f8a2179463fa255062546e2370f)
(k 9 19 0x7c0e4885f60b81340722e3ca17152f06222cc88e448e221d9bc5e4e122a87ce26a13e442fb5f0da6f0920c0ccc01238a42e3891c4f552f51122227e048fc4714af4d221e50cc1aa61981a4701c5af40d538317c0219aeaa80d0488c546a5119974ac1e1651c3e4f1cc0154a384806665e005535a172e8560733fca7198aabf913c765903f4be9080e83488cd5a1195e0d1ab3b9b48e60cc3406d2472ee88520d1a8d2d533459f8889a3f06251470f8fc66aa0f413718caa6d1b8a75214d1463370254e0d298ba669a7f927f46d1b9f84d3356b44fa5d010fd3c2393403f4041bec0fd454d23c196d4cb20f034da2b0345706d127aa8fcbd2983c7f52832a13e57a2791c4f5d5e97fcae126e27647158767d4f2f07c3fd068a4865f1159a555e06d152e95b39e66f038ba4173368bec01cbfe1887f559d06fa578836601515510c4d218055ef6208a51c2f05e2a4367692148e69d506d1f23a08645c410544ff3cbe8bba2223e974fd6c004a2126d5d19834ae17fd54035b1441a57bd106aa0d16ef5040ff512332b0f80c863500889180e3b068cc821d9743251210ec822f85c0e432f05682a2e20ad04410c99a54a27e2babd2a416f0f1ffe17f8bd5e5713c861fcac2b4f05c6447e83fe85c7154103566d12eaf86f5ea097c475fcb68150d0df69eaf0ad7ac741510dc1a224be0f28f0a08a2570687c020320802e24719ad53db))))

private theorem closed1_4 : ClosedState 0 238 (0x200000000000000000040200000408004001000000000000000000000001, 0x110105100011d5048500000010000000000000000000) :=
(br 140
(k 8 17 0x3addb63e1b06e0f1f2086fd4e547c501d8e6f1b91c07e3c901c260ae9cbe416dab78d76698cf90181f15b6b61a894a22b32d3cde13e507daa63098fc3c6905a917645331f47fb59905ca0f1f4b66d208dd16078a5d91f6f44030b7030d3784d14895b866052081aaf54b772aa4de92248342273a08d801548f84c130b80c6eecc706964a227ef24921d12a3859a897c0ba386daa2a69c50837617dacc6fdad022825f852ee246905db16512039440c02ad80c66891106c2e6901a0f1a983481ee2061b2380369d488acf147e0524d083fc8f8270eb6d488e4f379c466023f1a80748b6c6e66bd2791cbe35115d)
(k 9 21 0x2f5294a7f9219a436232a4d213e317a82352edd84d0a859a54aafb00482bb068ac6a288d482290309c883fdaea8c7100d962a439933c7b0590e678c0d2097406208ff65a1187dd9962666175762f7199886072538d76330d1f4793ea88a46a9e08cbfacf2ecde02078350a013fa181a5b168aca635154149144be330ab2c138350cffa289c6336596ca45b288b854510abcbe885138f8fc33268c87fd0d010a67e692b1ab380f4290a6fb0a99837da086643008a868b60796c7f22f65948d7542eb842cd2911784f5d03e59c532d82a36922d470a4f60469a7b17ca8a940e238e2a6a51680855966594ae100c4a17278fe47c266923ead68cf2ea68fe03198549e41268064f850414f038943029474d21ad8665d3c96c860e1a8a55a4f3489a65b89a77c8faa3840fe243034a4ba119a808882503507744115034d49e0564a4f1fc8d48cbd69b84f2262d10402232f4662b1e4beec0c2300801808bec546ae338888280a417458a0606af45a3e199f94c2b0ac6b7a6919b38af5316a39b8677932c1e2d3338c8e6583cffa199b40ca4273c91d7c6a2bccc4a471a868290183f46a820ff))

private theorem closed1_5 : ClosedState 0 238 (0x200000000000000000040000100408004001000000000000000000000001, 0x110107100011d5048500000010000000000000000000) :=
(br 139
(k 9 18 0x36c0a94a240c0a834b652551a83c5537fca3124f1f0c50a592250aa636ecd6d1c01fe6dd329298531235079547f2c9445206ada39fe4069abb6a72d94a246a1b8781514a2dab6642809651c590acb20fcb0a4b3aa89224b3177fc21fd64b60d6da0caa3f8c60d274d2b44d5b298cb7f278a60c4f55079b60327c48f8627f0183cb21320c56475e949960f1f04fb030039145d189bf1109fd1fe4b2472d94966474d2151286099f4894fe9885915a245c52a2228130d3f80f9679f53fb66e900cff222d20ff49e01188568919a680d312187c9eaa00e0db64f448284f15a9b54020350aa6d50ac9eaa622cc52269a02d1c0717c21fc9ea60518c3e054d1bec4444958cc3dc4452395426218542eb62282413268572f8409658557d09d4924445f659559227c18015917fa06c927e2af47191cb65fd188de31f70aa4a98132980944621241fe55453338412338b1b1cdb67188f4a1b0aae607fb6cb64898a6c6faa53a95ea478b493f)
(k 8 16 0xa50c4d1e41207c8290886156b83c0c14a18d80d451146d6c318343eaa3c8356d1c13948982123bea44266e5380a5637f62436f94a46aa73194e152b492ea7f41640ecb45150da69072398cdc069b46637ddb86e2a63d514dae068ddb47d038a98d340d034524d538f83168a28b29236b67f916e151fe46ea65901a254d059659fe318956e837d01a596d3e98c01869be88792b0976cdbd10541a53915b00cc60d2a89d986a1d0dd074e0d0dc36c9f3aa374d333f0945207e94c5989c8e1b24a9868fb4e2998d3ccb16596667d0a53c4fa706256290382818c77a2a4335568866297ac186b6d7aa71301))

private theorem closed1_6 : ClosedState 0 238 (0x200000000000000000040000000408004001000000000000000000000001, 0x110107101011d5048500000010000000000000000000) :=
(br 156
(br 88
(k 8 15 0x199549e530a42e150293c9fa6f2180a011a8183351b8c0cb448999e49e056723867689361f27330fe01335986583e41fe53e10d0146ff5d866cfb238e248a4c6f7647e1a31cda2674cb2c710b47e4fd9b2b52a08866937ec6ecb244ba4f008deb4331ac98e20cc6ada07e83d74d237dd295a14ab4661e530cc86a32d0281888063b1690ab313a946e82049c40622211c47e3f83c6e019b0b48e03006e21527e9781ff78c6fbad1103c05078df6234a0b5fc8e861a1fc449e891790c4f1780c14410fe554d42782466064700c3e4f1f81f247117949)
(br 94
(k 8 17 0x293897adceb4194caa6d413c871010e844791dabdf49cdf38af50fb03466354110412af1adb8676d1becf6bd270573235490ac6a6f6604a5fbaaf5e904f67f1ba22561e579fc7f2158a45f90a9b415219fc1f4a931fe9c20e8cce2015e888980f1a8445e178085e567b1f34968523532c53c24f14ce62be4715f808b6ec125e0541c9e29568bb0fa787fa0f14df9ee43598cdc4440c599a85757868946d0a8bf29e562ec5a231feacc2a4f0321)
(br 108
(k 7 15 0x3f8dc5b1b8e202be0e2322f3c86c24278c81cfe1d0da2b0c9790cde3733030989e1986cac2f3886c04169986c32065b0d1501a3e1b108fe71190cc02bd369784c33690024f0b003370b1923290523689092522bbf00c6e672d8bc36d2a53d8bf1bf080669f117dec8c16c347c56bf01a99491b098a825042308804894453642564107daebf030ddee0e7bad)
(br 100
(k 7 14 0x511090c0d0102d4a692f034be22338cc061308424ae124fc861300812062246528270619ae8330680892572b1791cbfe2ea0c2766aa1595c891580506131908610efab694ae2228c641a0c8c4825d2b2ff8ba5720d98665e5a179545a208bc5c1fe288cc19038bc0c199694482561e23804238ecbf6e1a4485c7e475153)
(br 83
(k 7 16 0xfe2d0da68d4060549aa633aa8821b01a48a314a6976cc1b1fe85d04a696a38150b2786c2e16616a6fea51a88c4f0354c8e2f03112a57f0f0343a3326806474f0ec260d7f0796a186fb15af4362906c061fe8a90c1c1e4ac9a471514ad8d13b048d5661320c4d11d686c867ba242a82a65eb844fb5facc6aaa0cc3a1606a8d661fe818121fe8fc643611accd4b40d5b01)
(br 174
(k 8 18 0x511d804433691cbd1593c8e5ff4d598a96d3393c765e5287f010ac3a0d51b99b4013f97cbfe51d98c8bcb40688e1b169780d2093dc4863215de97fd545d134bc0d5e88d044a1783e4a41432f4f20caf44a5603f50a1a5ff19f672836a6cd6c01289744f5f0a8be4306854bc2b5ea090a410c8064f79074bd4127e4ac42de8697fc5f208ba4147b3531445e0303456b35513446048bdf4a2b64e23802e6bd0956c1293e57a7d5310a292185a94297b16978fe42921a942f218c84617949fc86821e718b63fe8cd76531d868a5728c8941a7fb154a23fe80203699756c9c4f03f4360fd3c6632f20ff)
(k 9 20 0x249a5b151fc56151ed068e06968a235031702e8e1750613320fd2c283a0d3da9412b3824a54d71010d81a1e57a8f66010e8d45a860691cd21b293ac767d41a8d66176641a572302a431f0084c42230048edff6b9689a43119f48e130dad8be7115884620126aa83c3e9483fc8ea88e64603fc26bd2b894e53b5b024861e134560fd27e98be36bea24760d531ccd7145101a02351591876255b6897a0faa20d2383531443c17ed44265f5567192cc321491d6c6a0f0041a3513c52061323c88b6238d60c1942accb6291fc3ef59c0f090d4b6418fc062d2d9883c278ac28e117048bce23619c5a5515010a6a2015d8d4ce462d8bc125256820a47d1b1d9a47f09944420bcecde5171034a464070f4d06dae049042f0cb380807f8ed060933978aaa85d5280a640e5a0055417bf87801191796a1817fb38a269a523330a48647288766d379448c0cda494ae1d1d97882430bc0e43670f032413501a19014d039e656aa1f91cba08c7c26470d89a5f95784ad938521485d1215515282a5515426534d1688c042d098560fbd04717fde84700866f5a656a6a541ad)))))))
(br 144
(br 92
(k 7 12 0x2c80ff15955445acb0548ab616f75121f0b8c41fcd5a1826528ab3cba0255884b6010050617108a8830d1891c4a3b2929c465d16a8a6862f7688317591cec06ba6595c4f945f48b61532cae0a8a7dc57174523806bb665f8554a2d0048e5b8b268ff421ac98c462d04e8a8b5bab1132cb6350c42e064ef1596b24741)
(br 100
(k 8 18 0xfa2131842038b2b8c8071df59042728c1c4a422203e35cf0b6a9782207cb54cc410c8998e0c84714130ff613128cadc6ae623e88424107f98e2fe402b77349084022484d93766a9ba208640d5f215c640db7f505f247c90c40e1f0980e2d18860344d083e151a978ce94518ce94cb10c595c689134245519581f66583efd0a62a38888505f3d34682fff05f42a317f279169965fa11aea527fa45128b18f744484208181e437e13231162a0aa6892ab1101518958d4352496804647c229e4641500fae6314889081acb20df8211907f81856013197986010849a22411383)
(k 9 18 0xacfe01cb18942833ebc81fca84510f9fc152ac2aed2a3892cb05f61a7305b4a8e1581cde311740e2e0dbf030562a6f2eabc0e4293486014480e946266199e55e171882b3c85a38666f0b8d463378681b88fe2290dd62a1a83cb627e58b57414a9454861718b98a94d2ac162dcb1182d2f83c9aba0555a2d4484e50e862010f85a27cb3ec3124b274c6d279343b21804aa5abb4a8e23b244c004a22f836381fe5d03ef940a8290f2ccb1448e56b332e9d34052e85c26cb5571191cd961698cfb660f14a9217d50dd5995e58e61532d341c13fe459655a693cafaa4201f2c5a73079ae89d51067305245964fd5210b22d5b9e5060e079881e2e0dbf03c5b0a066481a795f884fa333f9ba85b7cb131340fd0ec9e4239aac62571304cdf66587c26551901e3e85159969e0372c040dc41d568c41d2c9345a548d4ad2c82c055e56974b5ce951c445d1fe45d5108d669a010995e238149fb74a0c661f38816af5da5134e671cb2f0055e1f38966af5d65976421ff2cf226224e0f8ff607cb4d4b2cb41)))
(k 6 13 0x2e871192e8dd222f0bd9d5a410410ce2ab435354c19d24bfecd2eaa8ba1b8c63b190883a33ec2b114109ac717fcdfee11973492d)))

private theorem closed1_7 : ClosedState 0 238 (0x200000000000000000041000000408004000010000000000000000000001, 0x110100104011d5048401000010000000000000000000) :=
(br 94
(k 7 15 0xa403854e24fd37a342486024960e428444e3a2d9349e278841c9f0fad474ac218dcb1a81b30836ca1a37a3476611d185c22f1724c82650f7f01e1246e58ae1b65bf8d4b4196ec129b81248d2421381c931710bfca8578781d123e9fcbcca414a84988ca11598cc0da79a45ecba303)
(br 138
(k 7 14 0x354487e1c2a372386edf1b0021a3505ce2872394cad047181e968d1b85d04fc46c085e810e81d1262d28f1c60d8dd2a9603e54971a7e226082e35413047fa2905e019352a040e2a0781dee31ad0bc7e410b8750c874a85c36498541c021d117f)
(br 93
(k 8 15 0xca4683fd9507fa0601085c604010b918caf608c96496510d69021700874d438b5c1c9f1bec9519b7878ca461d008e22f22009fc35210a43c1ab05c47a1744854365e44804529e80c8995438781e010e85dfd941b0f8921b3d12e94de4c5494c972aa32046c666ba242e8d2f0eb4835374a8041e5a9e47933068d4070083d2594fc3f8945a069da7c871ec2afc3cd216ad44a1fa543e24892fe8f55feb0d9a0913e0391e117a4cbf17f59463c2a7cb6438f195234a2e04a4fd37a1c1a1e049f46e462d0141)
(br 105
(k 7 14 0x12a0903f91138c9866c1691c67c8108c281501869f80e1bedae4d335a852658705a1f32848f47d4101e5866413f0ca3f2742ca8784b95178ca4d17c3b84f7ad0fd8e41708d87a650fe4222f09171341e1580d944b2983d5acb611846a33469961709111d1ecdd4280d3eca155681ead27e83a8707ad5bc6f2d01)
(k 9 21 0x197fa7b0f13cb70a4315e1e6d09c744a03c6f6ea3173d806443d0a817033fec3e4c136b4892686ca6041b2f1342a9fd6680337c08085f934de1e1b00c09181b0e888bc2901469e83e954283504b5148360f378f86e0fad03dba150d8a44a84ab67cf43d8d13e1f81010043e1b716500e6fca7a247a2f0fa0d0e9052c67760e8ce5d1ad21fe4460121436011117904332081c850bf24fd2b03634330127c3646ca06904668d697b082038dd96b4423c834f402cf9620400a56049f223e969b0c6d008f4bbc603c4e375d20faa5c10c088c7a409042a231eeea9417e88e44d37608cdc0235c0302e107a08f5cc07069a40d5ddb81e823d650b51fe9c4b64a0f224f43a2549faa51b8084b2e22107844a7923bd4ba199ec4e9f11c340433104a60694c824fde17a974ad9c9f00c071b806e6ca0380644cc2b27ad4198680c7a21cb1183ca42b00835042a03c3466410a4540d368849e3de3950a41a8e9243806f293c1fb328dc27e94a6808742e6a152da9f2905c3a6a1a8cc25278d42e22417d0cc9e4116a0f4121c4f25292b3d44f19974ec3a6ae621d120f29208d5ec4d669c2494f47067120d2a5a22e1d1043e552c20a5a5c5a0df6bfd5296a22350d4845c6140904f6a53287896471183c740f03c9fa6f018d3f)))))

private theorem closed1_8 : ClosedState 0 238 (0x200000000000000000040000000408004000010000000000000000000001, 0x110110104011d5048401000010000000000000000000) :=
(br 166
(k 9 20 0x395086936391ee889b1f0cc0c7a0344e1e9f159097ecfa03c847ab200da633b70a8844e3a286ecaf0ec59333ea4f4b14490380e270ae5a7d8aca2696dee17169379610326034780a246217c53905c4a01411b2bc0e17ed1a5e608d466c20dff00f49ca34fc0ba24f6072e9ca2d8a16d051612370e1081c6f0681c0d820349e0317d85c32e7c1c02310b83c74cb07c8e3cb498242e6080c121d0f276503dee4740a3c470d8f475a20240fd89fe7a038107fe03adcb39136c3f523807068083f2c4f0926ca713603d2c307e583e52419a1d5679070e20ec16f0b8e2090b82a17e9c99639558d948870732c9fa1f010038b2ffd260ecb378e43cb70e9082e81248e6498f126649f03d942f1653317d1941d0bf5a27d1fd6a2a4da050e1a0b989c82a6f06884217d493f1345259279fca61c9fca7a27d16a1483454fb9603f462b2025a87f175ab2f44cb07c862fa3fb787a0ca866468746616e7d976e419533b48ca4105cfd3634dcd2a1d3dc3a7d1c988ca2fab09a50942e590788249732e84162d68ccad6185e2c7f7617ed96a119914651281c1e69a48bbeb0faaf440785d9566017d951645a328c5172ec51b17a94240f569a42e0f40e890080e2c7f022243716172f2d459016083d8b0f4a9a42e830e25e04063d390ba4556c587c723f6137)
(br 152
(k 9 19 0x843e11db5466260ad49a1f042525f16034da82af2693cfc8f694b16a822f18cb6154f885f46cd7108d2369911104ba111781bcd3918c8e189785f162e99890725fb69984d12e8c50d330487e721ec0fb4280c5d3673591b10a4526b46acca0d98860b089c5da424cbd5e2eae115346f93da4d9a7e960e2bc3e7eab07c84d23102f9366b9869668da649fa21f8c4d2b60e1786cc29f088124f53c284b092980c4b410bd5c5d8dc10628b308be14348851472570aa2c11208e4246d343f10a7cc24fa4d321f10a5918414b13f42286d1a969317b480cbab62e561f94c72611e8623f6094cae22a35a5343f18ad95a33608d2d1499395c2209122d3173907950b2e6d11f4dec61c81a548b0fcb5411c8b91617890bc0e39313b12c10a1704960e27d0a8b5a88704464d172b349b96a11138e49f8b2d5a4373898827a34cea1310455f6a2d8fa58dc2f0dc453e3903920b8a34f69662762e428c4ca05cc4e42225938383891ce45c0b97c5807593f5d07c8b07955507eb64d012764f2980d3f42ad88c6c932992e466e49b94b72a3e8241b1b86e6276b22e8dc468523c72094996c3f59075a87e2f1b9880d208b825265b0c56655540421468cb9a04a344591458bb4c59610328bc595c623e213705da21845e2cae2f02e523308b4485020fe8b208b813a20fd345ff63e1be48b119ed1b9a4d3f4b22c62570fc8210849f4625605e2c5d3126c2e8d3f55950f)
(br 140
(k 9 20 0xcb39029128dd6a89076b874e9ddcb224fc0a9f82406034fc0e09c90181374df0ffcf4070a8de040381e1a27650945234c231d84ca234ca7e4bea47690bfa372a83cd2820d42a0a8d52cfc1d02a1a56fe49ae815930913fa3fc8feac2102c488d13d1aafd12f74719742fdf73889ff227e238241fc9c4818bf312d8040e7f1b0fcf48f45391221b310f8f41b014c43e0613eda61d259647d07ab0de4f3ea464c27f90e34a527a59f81495875fc3544ab40a15a251cc5a59422958a4dfb4486c9623c895a6fd86c9691278b09e7e0d0483c0342ff4fcbbc06c92b0fc12030fd11761a0353194364f096ca634f954b645d129b48b342822e9268f2978e344ca3d4b1a0eb693d2c45028fe3f4f948744a0283b488a2383c291f0d9fe40206aecfc250e83cb2630fc6c5b088b8f52a447a22e147e1f0fc041f6e1f994020f1110a0f00c5b081e07e8a8504ae39371717e05e2d223e1b091f8050d848fc2f260495c7e1b1e9c83733028e41cda225e9cb07e443fb9a3403c286c3f7161226814a6bb2e82a051d136241f1f8ffe4ccb1f87269a48ff246e6f01810fc72658fe4c7ac222c2e090fa24030f1f8ddcd04d10cc826d1286a9c071f1f80c391bfc4a1d688153c43c6569ea0d108e4fc0383534b60f108f80f46a44fca657568b8790b834421257ab2b42e218b8f9b)
(br 164
(k 9 17 0x2f1465fd44bda3f2c4f7180e123906566ad41c6515cb066599727b49be744eb4785755bac83268b09348b85e34ace047bcd00a0e37c88aa517062233b0f0ecfe3144b682e2281092106f945e888b09170e42efe34a2ce615279abd1398492502425a13c5f6e41388da270acf25e1124c9a8b1b034c4822e216acfe1789ff17a2204ec822d0f03c0a1c7864dbe228df3a3963e49a3c128af6e15450d4fe594f09f62fc5fe254f417582a314782537cc9c69345c082fe4f948a2a3dee1bd113c36670b22ed107104ec18a28ed38b2d72ae45ef4a0e5ee7b208813da6a341deba053cdf3a3967e1f8ac658258c7e0e348d6241e088420f2dc822f092b86a61791f0ca1f631a9266504958d80d6088984823b4b84297dd3f173703482d110b4cfe1591a82104ca2fc54b875fc422e0be64364ca7a9437c89e20988b9d817310681aca8b209281345edeac37cf58e848fe410ac4462428853f4a37cb486971fba940fa789747a945e3734e14788cf66f93f47)
(k 8 17 0x154c40e5da48545e271c8849f1c8cff0ea5dfc4593e5cc21d39b03e26e042242660705e0e552ca8b070a80f57a2f2728df6850720f10839f7cdd13d0b51a7d035903ff0fe8b4c2a11908e80bcca0a9f1c8766c1c3985add81328766c7239aa8782f0f2307c7a23010dcb00a178cc03225773072933293e532d306606488f80a423d739ba50078fb28c5741f108f45e164622d60bfa7c721c4e47f1ca244516062117aec98b81bec720e156508416aea5cdd37f8891113dde59be468ae87fb688752e65209bfc1fd165fb2089e04ca5be88b71685597d6ee6cab0f662013f9c86ff410ffd27c8df257ea6d940f8eb4418994f48b8b1e479062c5c6c45409a63310839c8915be3e2107d966f9d10822f458f8845c8c313906fb18a8c671e811c9e9234a127568b171b37)))))

private theorem closed1_9 : ClosedState 0 238 (0x200000000000000000440000000408004000000000000000000000000001, 0x110100100011d5048401010010000000000000000000) :=
(br 104
(k 9 22 0x43a13fa1d6b9e801070e97cdad700e4f15708d8da07c68a15a34d1294797c8e07e8fc03ec8a930ac065b8f0b0be51a2e2db2eb57434a3847175688ed2bfd658d2d1658cb34a291c0c032bed3f8c0c40c9e2ecb5d5316c1b5688ad2a6cb054b6cb0d22a5b658188e9fc63f32c7ebb8600289073797c1b9647090598b81c663607da5427a55bc0e0b98c78bc8f1e8046a8d2bec8e0bca9fae83d0051c0fb6882e62ab17858362f691fe18170dab26f278dae966ade908a475d3f255a54e1c016882cef1bec7e5f0d83c01813d0520e1d06abec16c1f61606a243a069596404255a691c43ff1f8710ffc9f20b6908f1707db2cd32aa600a1cbc1a45c3b2a3f17a38d217c8fc06c2a0127c85ab47e6995658bf0c01e5a3d1a07e8068d1732eb41e93f2ef17db442e1e86cfe1d75cc1eb986e94a1198f400d2ab4c4be02da4370e9506cd2a61e97f68717a9436ba6e0dcd2163d1fb387a478f4be694394cdcc3529a45ee9628d8170d928a6c10dc38cd747ecb83)
(br 100
(br 142
(k 6 12 0x2ea39f447188a75c8336d74ad20ca8fc5c0334a121a2a938cd2a591fb2c04069964e12db0f)
(br 156
(k 7 15 0x3e1a81b4701a941a8d250fc098d074304abe3f17612672ee586704e58bc4a9e83e094892410c91c8901a1c7647468126a86238bca4c4658c4a49533a1878541b2f8fc2a2907c3d96021485fae1519cfd5a14cce3f875f17)
(k 9 21 0x5c015d8b058ad2883e2c16b202f1645b3ac939263d11d5e3d67408fd84810d85d5ae94125c0123a362c365e0da240266008b297062178d2a40d1f60d1a8062c97248344260a1c0c360c96e934ba61f40316660bcce2098d2d092e458d4030f8674952eb508c4a53d3b2d454171485411b2fa716a5f320a891643aee8466a57d57f848560d0255e0d87238b40f4cc56760d1160062e4ced2e17f9c38782913e4a8e5ff11cfa3fd85ff5df321cff046719a9c182f0b278411e8bc5c0e10998170c8c40f4233590cc21c58f462761e138a3945b06a105c9c2f6e90c524220c5e0e2c809124ca3c5f163d170f417218f467163062c02073114878184e2b1f2240e010d85fe1a904008c9041f207d86fd407c884661b2f0cd4e1d360a31687508040bc39784a0c310085160958360c5e9218217fc38bc2f12806ac3e124e8e23916b50680818c58f424941ea1c02129b175f21d1e413f0640b238fe1d1eba1bed4a05c4a4e1920a88094910e3546849753f61651d4c33f517d8fda2cee60a49418862520f0ed21280e46f5905641a1393eca410c87607418180d833d2907c04679607fd8a5d7994cfa3e89c925132c3f5c01c0d1a7a47df87c0f1486e640b93b15b42422a643653369a62e1c2a139247d990d8dacb4484996695a9443ea484aed0e0e1fa1c042b0260a0c431485d368779878558b1f9a59683608a9b504d72180712291ae421f148545c59014795)))
(br 72
(k 6 12 0x8d718cca43d83ed8a731b23ed832c6d828aad198523f0fc524aad0ea38cb8d0d8cc9d94832a01f78a05c767b4ae28cd142f7387)
(br 68
(k 7 19 0x23d948396215a9448e0a8d56a5155a04832a08e95491a8e81c2e457f20dcc4d5d07f03cce5ed87a9922998fc6c338fc049e9c4261b1f99d140d848fdb6cb9666825b65a0272c8eaa0499c7eb20205882958b0087845e28fe541f654bb1601490347fd32ca0cba3204855168492a830ea4b28c5091915506823db945bb6331b31)
(k 9 21 0xc47e19e2c7e8d010255a148b6021d9305e650fc78b8ff6c171c5122ea3c7e2e6266a641a89290b2a78f144b23f2d81a7c0654038a43a01f2521de90af90f0c81c0f37d817bbc04321b0ff0161e0107c8778c210a81c0789484214481c0ca471074b2d3070a808027f2c874321d8650243fddf61e5f3d8b0909f2900b297c8212502528f2080ecf329042a027b2b962251e094a679512fa3c2d24c547aecaa25f15a60714e1b42dbcb284b22293f24f957bc8e4332c7a9922cd856a12ffd1edb891d27c26450110c2b0b085b7122fa2c0494c574a845c641feeed3203a2503996662c8bd217da6331d1e6153da2a65942d41f8c66075140415db81cb4909f998b004e361898872c552d912c399db239382e3532cac353fd916cb594109086012ecf42b96c34583f8943aa94913cc80107ef2d16042c8ba091e732296e4955073018342d254cb28f2a5996c894781a945c49a0e9ec7858bd25743520aa55e0bd8b1645058796557938241c779f42ca293459165e270a2b25b29a08db45e2b08b8124762914093fb146629a2c523d23e785812432889fab2048cca66117ad808fe1c6c0ec58fc14d162c7a931fca8bc950be13168f39a1cba471795e4f128251e41179692aa60fe1aca95c51b0421503948fa025f0e817d868540e013e82a3a7a01e7c860e9e894160e854210a8c904150686605146c08424be490a8d892520a47a14d9ad47e1fb4fc09040aa285594cc7028a731b1f8cd04a49a6828d3d0195cb83)))))

private theorem closed1_10 : ClosedState 0 238 (0x200000000000000000041000000408005000000000000000000000000001, 0x114104100011d5048401010010000000000000000000) :=
(br 80
(k 7 11 0xdd1b9ae3f1b93e1ebd290cc126e9843c1bd68f405b5c2633370f29031ce7d27eb83c2a5b2b2d4069e9841319a04bfa151baf81f3306a7c0bbd02d7a0d03290101d00859ec05809983a9669bb1b)
(k 9 20 0x14333d8fe613989c82133e829ba7f3dd156811250e8f4074609c820a3d448825f521cdfc82334a8bc3885fe2f2944ab48625a651e810a8bc17f8bca41c3a0a027322ff47ab4f65cdd1d8940d0cdf52a0ef741c278981c7403891102fcb2b894a9511408089a894c9489e4d0083a070880e9e0f80a480e4b2f208a82603884261625447842a0cbd8166f4d9ec1d3c80e79d11300a0b8909d4cc8d8a50f0d8ac2d1d8762d013686822651d0ec4a2b03c56f2058e97c731d9bc05746d1b57407805f4da1d068bade9213a2407d15d9f6dc21008a4dd038842a0f94786e04273bfc07ca3c02490f86c1efa3e8e852210add8886fd2da642a832a06c2b520df6190b078041d1ff4067777467a121e82412877a45a760f80c03c7a6c6c0501c24f7cc2f17d5a7a850d8a9a42084a07b70882a98963481a4f249045fe60bf6361ff47cbfe2b6dd4c220a6b8ec05690bf52a7a70882056b85fa7a2f9bb8302f919b49f8b54f861950ad2b061e849487685448880aad9b344de41db90a89112e9850c9429218f4731d84c243c328887d6a368ec1fec95f4a4dd44912226143072a5662550c2a290b00a608a40b77e615298928f09830300a091f1984c7e026e418840f959490c13278a44a12826a56a0e890a43be30354a43029e4249f2081efe3b02c0e0f7d833d10412331a43e090224a330482a14acdc3e81da4863d3f03412198360d7a4f0244c2784b3cf46e3f0167))

private theorem closed1_11 : ClosedState 0 238 (0x200000000000000000040000000408005000000000000000000000000001, 0x114114100011d5048401010010000000000000000000) :=
(br 176
(k 9 20 0x731fec3c0a06cbf67f2f8c64a0f13d9c29034562fb1693dcc842509583a21f1d6c1d10becac1bfc3c0cdc1b9e4a50a6f304c64afa16b442fb150764f0da14845f02ad42b7d06d0a9e2a318eedc0685595bc743b33e4ce5f9b86f91197f2711bc1a06044746c823715012d41a278045ae6791bcc67916b280200aacca520283c6ef25e4489e4f8043ff1d1b9f5945e79b72d4609d8ba5ba27d2d41e3a220e248944e410781fb34b984a07139054e0f370036f20f98ff6a70044a414f77f85f4287ec799bc1ce6a710b289c223a27adc0acd83e43b760362fb0d3c84405f60f90d59874f210acf049c0f34a0a98dd42a9d3c66273cca683a2208664103539e4b307824021d1581c9df654090243a760243de49e16e53028515928068ec2c3a15051183c3b094c6892942814dc7c1e58cfa3b011056385a782a123a31c428a63884140685a1928d80a850958cfe0650c3e1e5a0ac86374a9284a851d079f8453e8254e318947d956a2d1e54e090f93c31b49fe56a2d3707fb2dc5e05bb39a781a2d1db18b763299299212360a90cfc1d2c208946c7e639044a8a670cc3b068bf67d0a88cf45a1272074540e249746510864754e8a6f924dc726296a0e0e81c1a7a1ff4fff005e60eef889361b6500a89129e8ca2867c868cc326f92689f410f5924444f1b8c8c782cf4606c84210c8e9041e25bd)
(br 184
(k 8 14 0x25118ec63095bf6231f348b232864228934814bd972503b983fc869642b2511a24068289516231f0c9292b3fd105e638b0dcc7a21644a421f0991878e4314146e0f2b0bf69a1598c4a55078ec842ecbc221a3e4103c56011d8411381a43821fe30040a11b14841f17fd18fa3731887af44371f444824f05f67da7198e349128680c9045e1e87c33d6561e8bc9f8f45cc111388d1e3d04a3b1e93adcbae6411309)
(br 104
(k 8 17 0x59e319e3b60f1e89bc1a7a1d89fe2513cdaa10d17c022a198185086864f4b5cc361de0e0137874f4448380e42b7adb5c2f9e8a98a03cbb4837b265c6fa90a53cf4e30329802295d0a63737a68a17c8a60b2b6360912be806daad00fd0ed380c54d2148063d011286b983d298683683834a6b61529c8206954561d53b69ea28ff4654531824a1d0a52a0e0ecb8587fe1d90512bd0e93c5e1ec160526bac1c3a0ed3af65dcc12399f91202858559a3f2d4b)
(br 80
(k 7 13 0x3193e111d0444d109a43350a196c6c10a19b928e22b2198c7d0990cc7ae52109c42b04e7c32bd2918ce2be1e02da2860841a1d0b1b0a82ad19f03ac6be04c2a22410107c4210e184226078043e131521e9f17874845f2e60cedcb7432ab4463254484e1e83fe4ab52b1021a5919809b826078950c41019b09)
(br 72
(k 7 12 0xd5eb3ccf1113982c26086617d8693d7a034fc0a0681c6d84943d0880a13a7198e83b5a1489c0701405038e89452c2270b4d9078c953884cfa16b181b5aa145516111d10d5a7102c6e220d8dd847136984b27d2707032861144b5c050a8e8b71b058144e0eaa25c4e8aeb1f80712a1a7c073f04c4fe8b59e8a813982836112181dec14c0a3c8a0fb0be34b)
(br 144
(br 100
(k 7 16 0x3f52422250860e0f550a4ec3b01b5a521545a14ac4a9141619ad31854028b1164a2f07c290c43791f0a4660e663cd0594a143c17ecac7602698441c0c3c8cc4a0ba513032c62b032c7d20441c1f4a034f225650781e22419501f2a5a33d)
(br 74
(k 6 11 0x1e42154300e7c0e0c68a4a1d084034087d6a111d208a8b5d339838281ffa2414520beba3ff03e52a0df13d)
(br 196
(k 8 18 0xb4849402108b43e0e15232420bc84943a1087c1fb071c57e034a074544a0943a0fb210bd6e06964441e041f01f6421505404014f83802bf0540ea510b3d0f341510842e24ca1cdc5842254b22be49fe810b4483bc4cd1d0344295251ae89071284b26cf3f9483b0ea54841abe05a42be07034a43c952d9646794964347115013d10ca9052240e1ff8bc1e0a83e495a91fe481013d00482192dc70525f90049c0d01888270d3d208980103136024da68281a430541a590133c3ff0f3d7b)
(k 9 18 0x132141310ee9ed2a0684d0c4990934a42c0d09e6f26858a8e83b110e8031d158907c9f03ec78afc7ff4a95bb22808862c92ce93c8acb3a25e6987c020325406131c43f564c82f94ce8c08bcb544db858888a99264dfe920e07eec2604c94761783a182a254483ebf10a6948424517a3c25068c8151310b2b8cd80c8456a5f9678842c2905b149d9656a1615111c49ab53f90c226985525941c03884261604c2c07650cb88074d4f9c4a4328b48a990985a19280ed8d36868a1d0a84b1be43a229b114c615650789104227b04f843460414be4117c8f6953185ab21fc740e26011cf4ac784d9281d10d1045514046c0f1bfa1ff9ec2f90da65121dab16c011f218222921804bf203d0c32810886c841d008a8593e29218059e076641d1f150a48621a286c866c0a86c04109799436524303c441e2c74d0a54328bc1f28f070340d10ca81e01ef2181a0737d81a3a8a285f41a0e83c565d49208b40681fb42972e8022d328bc1d56ec5d03c4a3241c7084520f1520e1d0797c42bb008894e4f65a31136e4117b783a17c1f237d828a4022a3ac9a078e889044c9717e852a412549a410ff82fd87484de0703e6fc2b4f09abec7b21b5c262dc14ba5b8d8380e253189d2a2fdc48862a86884261e224fe9f028bc1c0d2bec0445379747410caa8cafb4cd4b2451869e44c1d068b6ec0d3c84c3e5c1d4f80f120bc1c3a0a208784e65038bc06ac072c8ffa1d5187fe038741b42069085622854de21c90b4df76135d33c4f06aec444e4195ebd13d))))
(k 8 15 0xdc260701de42109d384a1a41014362101fa1d070cc3d0d13814940db084e6de3a6034941b008038a0e1301cdf4407074260a00ec1d1b70bec4e4124aec341d36b069d7aaa06f17d9eab584f25309af43c95098c20d251e4c22d2541a36591b84c1c430a829368dab47e0e3701c3e1d569efc74c1683494fe03e3fd83874dfe4f00e0d430eaa59216363f1b84a1d3f82e88c6895e8344f3684c740b548155a3f1b83aa868c59087c7e130f4b)))))))

private theorem closed1_12 : ClosedState 0 238 (0x200000000000000000040000000408004100000000000000000000000001, 0x114100100011d5049401010010000000000000000000) :=
(br 140
(k 9 20 0x2094738a4c5c2387401088a4b6474d5f858d82685f237731b38c08170aafc050a051bd686d2d9cc4f91f46f7a150b3d0a2d76d1341a6f208bfab61506cae5302e9a28020d8dc01470b0143a27c86c5403dfab49a3702824ae0946c0a9fd0ab6b5cc40797f42a310d8dc279b4fa0d3d56928741d154fa1d049e8650f87175f054039cf846c35c2a160ee20de4f5bde83874f4174701b4d028271b02df8588e31038147bae0295c540a4362e16570eb695bf92ed302ad46e2d80c948e2151dae3a0520e8a373d1cc2b2b94d14b60ac8e625f02eb8afd6b96d9407bf0a5565f3d1769036d207d86e5f0b68a371b1446e0769530486d2297c2d746104a34f7444d0b8f51a690d23d590794cdc4b85a297a6930b443a2b8552669298746d7c2141c3ada150555cd2fe27a358657099b0ac8e7316cde5f935b47f155d16c9a1464d364d735705f25769186a25b1b0020f46c785f2153d3f)
(br 68
(k 7 14 0x21d7f35cafd1bb143662160a8325160b351d7e23b882af70551c3623066e647713105a471eb986dfc240742d1c570ead40b3115dfc6d2c250e88e0dde95c470b4b690ec3a012e8250e9751c0e1b3da59f87aab9b)
(k 9 19 0x5f8cc5a471e48e6e3d033ebefc2e3ff1e85a4cf624d74af8a25d5cdc6c0b86e4dfc188bf67b4085a442e0e79aad0b0b8f4d26e0e25fb5785fb3eaacfe0216278b8d81b170c91b0b34ad8009f5cc8a3685304dd4c1e8a602009d8dbf82fda442c710109a3b1b00b5c5cc4ac373487333048d8019f5cc761617590c73e9842c1236fe08a1ff8446c6e161ec5d45048d8b98838ae091b8780826f2985da808becfa0f0533708e6e1b03a3edee7d488587d1b6b8b98aa8145a48e452aa99f56412299be8c38fe0b278ad232acbe2f877855a07d858a51c710900113fcc42e690497a3c08e447a9b0282da6f40085d0e8ea66e3342fd4987601299355c311bafec2c05d356ac13b16aaa0217eca2c101fa05b84d2e6ae415303c38246e0c01e0d9a170e24d535795c2a17e13d85705416f745173d99a170555e17e13d91e1581cde3b17451b5d873f15c5e01e823b0a97974614f1702a514f2be680ec6e162e7b2f0ea3807fe173b0c556076d4507fee63704d59548c29e25451edcc9f21622854171d12ab8bc6c1bfd145a871bb48a20f1ecae04a5a3bc90b62f1a5745094aeceba473f071184b67e561d170281d08a8e510e8b98ab50a05cd1663b1702ccd278ec5c691d7309a2e0ba0a38d87e239fc6c144fc5d07440b9f83b144fc5cae1d428173402c2e56810c868dc180b859a4c40a1fe68d281335646c1c0d02d649e573715c1449a8a2e07189f8146e1ea60146e709ec4e290a5146e0e251642973418dc2900e1617451b9d895a4ae3647bd4b)))

private theorem closed1_13 : ClosedState 0 238 (0x200000000000000000040000100408004000000000000000000000000001, 0x114100100011d5049501010010000000000000000000) :=
(br 72
(k 8 16 0x1328a7f91fa3544b6855683d46988ff6c3f5a8e8523f1fc52561f97c74293192812988fdbf6a58b6510e3d0f40647cd588a2c4e1f845028b02281a519422a68b83224523d56a2d1c94dc33028072705a0c224a3f827f72f51eca810704f1113b196c9409b280a37cc192fa23a144b60e25098742d1425db76e5f1bb2ad5cc6c3f8585c250e82e0b8ecbaa50ea623c5c277a1f90a532b0fd66b51d0fd161fa2c7f24a8e1e8fd161e8a51c0beea41d0e6ec23f9cc3f00e155a5e948c6ca8e5f8a47e1bdb41)
(br 68
(k 8 17 0x4b00a2db615f217489165525b1b29047a16558c47e2600a2c46b1a2c2a4205816924101c1f16173d1041e2580c820f31db9e47c2421444868b4f89c851f86231e3d45045587cdc3d311f822414d6513958b87d04c2a3ab22785f91509aa8087a4d559c50a01a166e8b43008c604938b92a382e074482241471e61255a38140923c48623a16a22120e2a4242fd458fc0a2e419907fe0ba38fc540086a9c8222ca29f6501c9c82960842c14a7336308e3302858fc4c6c39a4d76091f8cd951e1faacde6c0f0044a1b418dcc44b4c86dee6d56d582a20dbf56151885cde44475707d525d5d8fe9f00a385d37ad8b4d862250e804af9a8a1fc5c7a371281d17129fa4c3712c5916130161)
(br 153
(k 7 12 0xdd5a02c4ff0d9583d5f0a8e87e0f57d5aab8f2505c8d3d2d8b63d1b014703aa61c47a4d0eafc7af45f870ac3a1509ab4530e8ba390e6e8a778fd1e010fe2e3a35ca494be2388e3325371341d15a48030e369b8b)
(br 92
(k 9 20 0x134539924710ac98de258cc136e1096466271e09c068f8c4be1397c629727cb8d1536052483700c4a1421c286964895581a3a1c2d4c8723de90e7e1cc9732173181a07402e6278340216928e019b4021502e6e991060e010026e161737f857776e3c8742ebb0093848e6099b06f32661b8261e2c552c96c7d4b14e8e3707cfe8a25b04250a5bb71f4dabb27028138f8250e850b0f7573fcc190e171bc582b6a0e0491c266191c1311cff28b591f8b81605831d06d0925a89349e5b0a8141b424fe870b15e0d160e1460c8302838fd86471d8922c6e0508a870b4598c12fe3f0117e062655131c18051516a6090c68a0901be93c2b8693c12da04af42eb64a04c6d24848dc09473107a178f028dc8e155f0a6570b0481f63d7f1f49e53871fed888db034b657bb025378f4cc5848db272bb161c8b04a0c9217cb6dbbb8f02808ae8f4582409879b00ad99ffa0fd8060d5d16045ed9812c302c4a1c630aa7ce25b189140a12c2d16fe024c57aa2563f00aa622cfedb532b03eb5028bec0d63279f426aa1662c7e05150141)
(k 9 17 0x4584c450a1fc1fae88c2a7c08a090b1fa2544c4151fc28518f16455e089fe4d893108b3e3f5e94803b31f8a61504096698d0a295e83d26b84c50a18ebc7b293e851f939587e1f93e57a0f4411e8598c7ed8b9161d6d83f7fdaa83f412788b41328a84d342893c5c2a06a9c123d458fcac4113aaac8b2035b0102e625f3882e8b8916c7ad701026143105e2c0346a2cf57a1882f163d0d450c41b329322d3f5a4a089c58f33f4822ead23c8e490be483061123eca8abd43808a6d024b1e8700b0cfcb7088c631c09e90424228bafc8e3f5707c423d42a248e0107e624310c1c8e33f55a0216038ffaa74480923b183eda2180513ae0fb7170f4d731825122e3685c38b20f885823d07008428041c21038063c250e17020c6090b2c80887f33187a08560119f61e07118b37)))))

private theorem closed1_14 : ClosedState 0 238 (0x200000000000000000040000000408004000000000100000000000000001, 0x114100101011d5049501010011000000000000000000) :=
(br 92
(k 9 19 0xf64c97f62e0e894820ff4c4431f459bf62884f342c1b85bbe40081e2c26cf83e42136ad163daf07402b518c8f8226226649911070942ff625561fea1664388d5946fb0ff48e1c46a5f90ff48fea7a23c2f91d038ed34c4050ca8663252ec262a8168c046307370b04c313d2686e174aea4264c934f75622188a2058f0540316374988e7b1bd18c8b311328dc1d9eeacfe8bbb04f98f13270b2278f2a89454e295866ddd0aa52d045c240e8ec2216991921503c48740a1322c8b2887ec63154747662163bf5121902c6a17e898b8c50297f66ff648071dcc84c8f0084d02aff498ffc1307c9b8482b31928ec7d158ec140155e1337fa04ae8b0b11e6ff170ec2ec937096691c1b91f2120e970605523acc9662dd17096f8fd14249745fa0fd837f8c90427328f22cd8354338953324290cfada15015fc21859026ebb0a8067a173d9880b03cc9ec6e26039fc4a02c24c476150624300b28442a3b370ec2b760110b4081c26646e27063fdb)
(br 112
(k 8 16 0x16a590350443268126e3220eb9882ff944251e0ad587c8f3fa0cfc5d084220886574247e26afc8acd3da5988fe479344d91450249ff3e5a904224b10eac5184aad066e47845067e76012320df682214f9752cc40598a2c7f561887d16864a2e045561225419fc090fd041619418af55a0864ec5a95806324a6b95e59319285594c4211449a4a7f432f406093c8ec0ca0d045e2e12a1cfc4874630f9fc7946a24c23f598bd2d0625e68ab3f8fc5c7a090247a3f111d01a1609c247e25825045ce23d0fd84961416c595c7e092cd732eaaa341bab42c465b262684f141b9589427f8d42a515a86ea3315503eab5685bc534699b9750a7f590901)
(k 9 18 0xbaac8d3be526216682c7b59b347f9558b80a718924d9a0b3d84cc6712509fd37f62514c423cc42ee6cd6d821313d17914175121878174c83c16627b8b1b4bfb014ca2f2b268252086416624d21b89177e47994827b3e0829138f886a05cd3107c7a2e55a2e7c28988a90205d143d3e155d0ecf61304d9f6c040bd0bba5ff8d45c86056430d1a8958c052189cec2b561185479ab2d41a7920886325a039e46a3988e2f943b00317ae1e3e0bc424c878b81e00f885eaefc2180401650885c83562603a4c2a09476078319a262cf4bf0a86a86850240482c2e0a4d21b186a4d0382cec2b560ca2e152101c123546a183c2f0781c094590c4349252bc28f8230495eac4c0bc7a4cfd2d36018d446a1a146a12930a912268150c2a020b89a6523089fed8f10f038d401224f20f0b1a68a79192081c7c3b0380219208f8f42b0ec1e0744818f7c6fc010781e011ab282a3519208981e0703f02c68d1aa58d73d0a8090f83e0c471a13086232519a240c6a15c8c12118246626098199c043b3fdb3137)))

private theorem closed1_15 : ClosedState 0 238 (0x200000000000000000040000000408004010000000000000000000000001, 0x114100101011d5049501010011100000000000000000) :=
(br 156
(k 8 16 0x275783c6a850940a3d268bf614c98245f6e428a5be434d8d5e40320944414d33f42a0a97ec5e5fd23d3623498244c35214662f061530d208bd7a8e4a026a446b332865930590c369f5f9a8b9461fe91d5c050123e3d178d00fd5b8f91e23048d8920d43abd4c3559834820a40a163647bd2f50e2f1490f90d8cab82356de91c4e3313015f024995f81c22361f0441f0a150be46058f4124b0f50c5791254701ea4ab40a164a87048467919ab50e4f94cac521e5e83818122323c681941199a8b7230481233130141a068702d1c04c48704a32114691a4d0223976d339a052c44abd2e31236712cbe00d0c621140918be54c2585d360bc69186d5c473d3f)
(br 142
(k 6 14 0x12571f841139e41755ab4468e7d02cfa19571fa5836630901928ab2bb0d06125919af4ba022b804c095d7ac61f4b0f)
(br 158
(k 7 15 0x32802911d9329725caab573cd493399a9723841418ec2cae4711d64410f22cf46397678702b14079d81cae1b22c2be5144616218a4462aa0e2cae3e08c82168320c1c7636c60b8ed1c83354b)
(br 164
(k 9 18 0x6b974a60486c9a3f238896464c595c36821795c2f5d1ba2f5d5311d9ecc27f24515a8bf51f16239f80b43c58fc6c3ec230ab40a138c263149bec8e16b5182862907c525e112d4470fe2a4d845cec630491d5a0491dcc3f23ab624308fe44b9198a3c22ca6e61ab51b0131f0a238124fc8d8150a292b0a50afa338870a47630b06c4232b14122ccba38c2112bb18b83b8b4995cc71a4a2cc226127c59744d2e8bc10e2ead0e5f1f9745cec855a8342e8d1852eba4a0651d0ea7a22bd8d5647047161f23acc2b608a4ed2e2e2185c305e58c76190ac1a191f0c6230485e64763631a3c5928251dc7a5c8e7e2795e578b9d8ca19158662b6ec58fc948ea7063c9f45604486089845e361a333ca0c0b4397452572b0f21b1741bed5906628d06cfc1c2bbfed3e0bc5c53ba8d18c87161d81d1a45a350afa171f0f)
(br 176
(k 9 19 0x2250042e1a4b8891a3fd95fe2b06856014680dcc2b3186c1e010c436f30098c1c0f9281c030f034f6dd9403a443bb72d0843d82109e4aab71711092bc23345e48a8f911d822f0e0f80c363188e1b31aa8ec0406d1ed4943b2d4b52f1243878cd04931e80c214f8f4061212412760491e343b4399d1a23e425ccbaaa0224241238ba14474305c6f04b56081e5c9cb3307341182cbfe76970ec2326825540997124125a023387d0bedccce4699e1c9f3c9045a7fb090f036173b00d3e029707c4817c10691ac1158c4021b0925198b0c6011f0aff49198be4d06a1446210909417db44346a318861c672f16002aff0d05356850ad9263008f84856078fb38580fab2f8f227da5c1a3ec13041910a24952e8f8a1e432d7008f9020c8f8042c14365e0580211e1228bb1a672ec070bc682ccf0e7e01e013327c582c0b1fb3806b04ce5125c5568630d1280e2c7e8ea60766a2edf0d50d0a1e41a27f5cd92cac52085a67469cc647ceb4290c3e0ff4877e0103818630ff5cd1a0783e4f46fe99f49fb25f15923613f648b9b162c2dab09c1a2b1f2f8f)
(k 9 18 0x128ecafd20ac3c022b908232b138355a3e0bec3100b5cafd20062c8c2dccb7039e40f0c84e798d1a90cb82101c58790c8462c83d352021cd2285f376c50bc5e891c650385c760ec0e625f23abd091e8b4091d2ed307c22211e918020f8847a850b0060b17f8b806410cabf4849230acc61dbc8560572db8f82e060b88cf55ff460b886310870216465e22cf446660c792bb03b162cae379f4040698ad43e5f09d6a0d8b2bba419c53b044320b42c07970880207c58bd13147649ab8aff2be62c5c6c3f05728abfe9d271a1464db47a19e2cae5d59aa89f1b49e8e038b1ff28c227b3b354c338cc1b0919208b2ae1fa2d26221997806632b94cab6895ca6aff02213c20f91d1a5e44ae8b9d88b03e43e858f8ba04621b05e330dc5938ae8b18888ca292b8f4fc532780cb2c20e1999d4e14ad49e1153837943f0dac833930ccceaff2e8278b618bc12732ef29589e1b01a410b2b8368b05964fcbe322f86ed4b508ab44662279151a3eaa2987cc60e022181251608ac068d21c58858b3d0ece63c80c771a22868ab3b41298f8323d310f87))))))

private theorem closed1_16 : ClosedState 0 238 (0x200000000000000000040000000408004000000000000000000000000001, 0x114100101011d5049511010011100000000000000000) :=
(br 92
(br 176
(k 9 19 0x1fecaf269702c3b178bf52e9e0ec1fb0bbb0570e894cabaf50644a6520a5f2576161d935821d8745f92bb49c50740ec50a84a1d0341c4428e082eaa2d191e42219168f32b8ec0f838a0ef4a28863d578c64a0588caa3a478458a9b248398237f83a01c2a562d3c888210b2b8b4657460ab8570d1724248f118c30b4ca381f605a645fa1263d8f1197ec8e07d856ec5e3f01d874c42e3cae13b600e9b05e48168aae2b81c2a3b619fd022f104ae15bbdb0502b015988c4a653c8411293e4a23206884742c105f57cfe2f8acff322fdb458fd4c4c804831e4ca05fc3195c2527e3cc4570ed58588c0b8142c7a07934d9ca0512b0c2517038ae02028c48201c02bb1e2f94da2848411ab0476168e3f13076a3890085ac11ff851990b0944f23ec76aa12e081d1293403165aaf97302b5d551180e6f3ea6c8392008029e17319bc07182d10085cec0f92bbc545299ce1c0562d1c7ea1318247d79914761e6354f06c795c127fdb02a1f26c5a38e27f23a987d0923af413ed815025fd1f898e8a6bb03ec762f228b879a79f5b63b1780685e28bd1c74208ec9e8e2f6d8b8c60beda9958a6118585c412b1044e19648c6534bc5a3824947115622123f07007ecc82e1dc58b734b)
(br 152
(k 8 16 0xc1198242a327f0a42a5f3f8fd5ee237d844093692c6fb389385f7a30896612b8fd04472b8fc8a2f1508e9a8b1fb289357019049ea2608f4f6258324f5da912c4b8f37f84841c52ac5e965f3b2bd1e60a4d761212682475317a587f05a3d2c12ae3fdb170fe8b0be5327347816af17a2e295e663f13cb24508b8a33111fb28531fec7e1a4e3094cb557ab926454782cc4af2bbf81a0b651f8da2bbe93a5899e55dad50a1f5950ab547c848382e8551447ca2f8fd6c5d03f564a61bcb612aa39cb25bc50b80920af8ff6cfa76034be322f2088dcc5304e7d3b208563b0a8fc0ea6e6453301)
(br 156
(k 8 16 0x998f08416460042d1c4f5795c5209224094c91df4940844671479307ec991a9341e9bec964d470b02c2235892ec46159b1d0b8ef908c9a8e23da80923bdc2f267b27e847bd0c8cdbc0fb015f002434c85d5cc1598ac1d29a4824288eab96a0e8561692092be9876170cd1af4510c8820d534b477f00d1fecf28e34d1c6606850244942a7e4ac5f9ec7a121595e64742c43269448e2311c3f90e8642328a084a572f7b40c484d1ec795c068998f61848869766a3d3296168e07d8b87a2b84e641cc425a5d4cae07f27b89993f)
(k 9 21 0x13e0e86fb8f68c485ff0cf844fe4f9ffdc9f8f170348a791448ac24f114ec21064222649084191317e8be8b5f90d571e06e68e8b2790855e76046bd8e3b1206abcc263134badb2e0c4be1a1b4345a59650342eab6130482324a1672832e21bee6da211139165f0ff29f2f9888a238ff4ab0147fa563da657e9f219149fe629bc47a74d22cba6f57843678f4271e8b1198a78569923dab287a218f45f22f90d0a05998104f1daf97e41f5fd7876622eb44ae26ab11064ca3fa180a0a99502139922f4cd8aa22a5876d1c5144ff5e150444d431d8867b2fc98c48e82113e48e7d1fe50a51826961084c8ebabe02696138750a9f5d8f04cba4f9ab0b0ba9b31af87c2d318ec86246318d6c8e318ed0c473885ff19318445d2495904dfe620ba1dba5f4c792cf06b445d344ba2f9bb0512b0c5ec9a0d10a5a3858bb37164a458b55d45ddaa49608b0a2118d8a33f49aae0a167f1113e9907d635184d16ec5dd14dc78c524844fe9b995ac5b283842958ccb45f5b2c87b572cf48e90503492af5f678321102e88be4088642d3605f20be43f61693c50aba514088642fad967142c2a8e020758cf6150795d5d80eaf6e62473f85f25b309a470b49d59261b47cfebff056628eb509a160997cb72ffa5d14b71388a5f13bb8f650aa6a59411829e63368ec551d9680a592ecfae52b12956a33bc5748c841088566431088551e4d3fa38159907154833e018b1709))))
(br 112
(k 9 18 0xa48d012a80088862f52f0746f94f95f27a16120e8358932844c55a18a347e0588c455a5f328087e8b290044a653d830dacd3367c42658b0122f2253e239927d8cb68a05afdec0b19b1e1259ab22ca909469e6ccc40c56b561f8f334c2ab2785c287f558862c5f9ec2243ab3103212595795f56412d4a4bf127607d740aa258eaf0b11c59220fa64fe170a3a0f81a069132ecd8b048170d2c99b7aca0851a4d22c58c9881088a893d864c734bf16522e853311397556990b30c29285795851e14f855045c3a190faa9688b8762c26b0acccd308e8088c57fe430b0862f9b160c62456857b8f0b576af22d1aafeb04d770b2e1c6245aa0b052e6517428ba5234cf61a0b8a4ac7327a681721c7974530b1fb0ac5a190a22ec3ca4a7e960f71ec33156b74fe0a2cd7b03ec71668be4c42d5443228a15ee6a63321618a142510974412eb3926ec5e0042f0e0c50b9eba00978497a0e9fc090e894b6020082c3a06ba0e804170687933d03bd70a8f4c441292f482310184432020af098e88804414999422a6be1281a92110d4a6320ca1d04c42c8c5f0f84442ae21c8c7a33c8d0e3d0221923498f45f2ba04ce141233da9813578c3767305c3a4d48a9919ed2c0e894069e494c4524625bd805244100ab82ff48cae3d5d8d3fdb)
(k 8 16 0x110fa04be088782207864c41459d322e0ee784a271e7a144c426155b0161fc85ca2253108978089e87f2b513fce281310a87a2e289780805f6793b158c9944a1d310e2d726988a62c131780865eb26afcf843559097c0a0ec5a0bc9f93b168762d2ebbe5cc844d028f8c62667ab878421f18c3e5b4f90d331605099281f099883c5f0da3e16861283cbf3e051d2dc863102932552b84d041d9ecc471319ec3c0a5e2e96549cab5388741a8ca1c4e1110a357d7438ab40a811e9866540912af22625f0561e8d6bc782b988c8bcc85b958d4c4790843e3d099883898958d5948d008f44574011f46a628d5767db)))

private theorem closed1 : ClosedState 0 238 (0x200000000000000000040000000408004000000000000000000000000001, 0x100100100011d5048000000010000000000000000000) :=
(br 168
(br 140
(k 9 20 0x5b82a1213451f8811ea28fe0c00d383fc09998a47e051aa9c165b4f23309985149e279857a9a0a8a42e3ca1ce263199a4072905462a68a860c47c7e135dad8064f18471188199af4044f389855a19dd8b7213884d1414593501368a0edc426145a711b114c067121c613d0e86e95eb875a4aefe2c9542b2ab885bbf3881e1d5303b102e87c90560fd60a980607eb6e88ba3d65bcc4f17fde601ae8a88f95301d0e3d6d07f9c9561f108fc26611820f031ea3c3d395d89c0083c5fa2d9672454fb90c4f9352a59f87e4b0940ac21d690fc4c32bfa3c62a65717184617d1394c391928a81cb0702eca3929e186a331f92da4cb048fc840bdb80330cd9989e88cb18cf806fe0f1f8063d0bf43781c0d27961fd6a2a8f1ea6c627e720ff1820f184f2967e530fc7356048f442691f98c2b03885b5fc2622098a46a3f0212c8d41e0610d595d143480c9f3223f5699203558fc5c6627827d896a40cc20a3ad8657e9a4f266575329d66262363aa14a161f03539960a21016bf6a8498806a7695e8691ff84c04c88b8126d298b2fa1329c6a09b72ed8806b7d1112c57a3798d42121f270ac02859ea1c261f65b45844ba9c9d7a6d27adc792795c7cc2134b1b5aa251580b349ed494c17e94c02d507f8d2156a989c8c7159e4a24a133f37)
(br 108
closed1_0
closed1_1))
(br 106
closed1_2
(br 96
(br 154
(k 9 19 0x59126ba8e1f1a4bac58701e2d11814de0c1f00ff07da2512baa83e1cdc8e2481e471fc5855eb3fe47e3e944aa620f67d81655040796d740f2db540d07b55ce2fd95018b7f412aa1d95418b51c2781fb2a470ab2b6e4a974c402ca8de9c8418cb2425b95690593c8381fa120622ca567975060f17eca9f8d12bb54312bca8bd541e01aaa0f3723056072bcaa645eb70e22034ba7e06894de075b0fd561ee702b083f95048bd4a7207d0a2710bc9040d078e70d248884ff6101daa432a3920da72c198a46dadd51ae512d815ec9a2e268750c7b1d93ccb14b545e822a1b47fd936a92a77fdb96c028ce945e62220b8343100d68cb330e8a80d2917df8e6a96999706d200a942a0edf82ff17b4888195ad53481734caad82b4ab4ab5aaaa8e2f8943e01b540fd3681c8f6e02989081eb70d41a575b8cc333d95f850499528d223789989423349aabfd43113fdb)
(br 104
(k 8 18 0x1fea109ecb8903a637e1703b98186c0b3496c027b82c14f0ecf84cb058081c175b1f405ad8572cae2d804c2a603944da9e37c2ef78d1414462a6d11478d14170a95c2885514cb2cc3f4ff26580df8070042e07530b07b88152da9b48184916c9aba4f902c4d512d8ba57e134b99f80205a455a45713482ca8aa0f5688c2e3f002160a4293880abc9f228abda47ef614c9f23f0a386a317f0c98d8161756ca831170894d7a5716caea368a0c2f07f8760d4ecaab302e7f07e8c40e0ff595795e9e0199ae807faf49f25768ca8d85e1d9ec9e06d2a627f28a9a689527aeaa84f2ffe28a21ee217fa2b2680217388be483158ed5c0101c9f200ab8cd5e36ba7e8b0e27944ae33077d64d159ecfcc25967)
(br 152
closed1_3
(br 153
closed1_4
(br 140
closed1_5
closed1_6)))))
(br 88
(br 142
(k 8 18 0x2b904ca23c6c5390ac1d12fce58dc57c3e5ba7f1aa152c60b7557969128c428f24c6f562e222e9a20fde58aefe37259381399ccd941fe41090ca0fcb4981cd23f19482fe2083c0c27006ca1fc93f4de0233882276509c04d442abc6a1a93b2bc81e05258fd968f1d0f61b0dc7bbb9657499a47e3532d26691f818230cca49fa020020f7b3356bf88ed88225094091f8b8bfaca03534465901470367f659a40e66339a4fe6ac2029a2b336c3a2e3d2a6d5a44b3f244a607010f47e170f0fc4e0ff12c0a498961d07b28f3539632e6d4a912581fe7e00ff37ca6c388543fd8133cb1aa4d5a03763489a0103b6caac10799ab40a4bf501fe1d36cfc02934795)
(br 156
closed1_7
closed1_8))
(br 166
closed1_9
(br 108
(br 154
(k 8 16 0x85211c872bb08ca82461458f422668488cce4b370fa2260a187e972910472118501c18a7215a9063d2cad4721f4f42a3e88984732a0848311453485472960a5a8e4491391506399c8441e9f56e6d65210fca8d2371ca5948fc1c2f02241093d6e8fe063f0bd2a3d3281f5a20f92284e6a6cdc2f1c83906ad1e8e4210f8dce63931a586948420488cde7a2f5f428787d0488876869f00ca42930904230a0116530caad414693289d3e2f29070659b4c9490c7a1e095a54a3d079f8b5292945610868cc3c8f6c1f81a0f2d9bdae08914722a7a370e416548319865a5014241e293d1b8fc47b60301)
(br 156
closed1_10
closed1_11))
(br 104
closed1_12
(br 140
closed1_13
(br 72
(k 9 17 0xc47b0994dfd2c1703a242a29051ec0e29448554a6601ded4af5478864117854460a17b0d4a663ff0fe0a278bc82259711b982f45855a217c8df20b1ec0fb7301da2418ec5c3b2f45c502151abc2d145995d14ca2b96ce7b6431d8b83f2700fb5361074b344164529a6cce1cad62a0c5e0ea248c3e93c5d12194824a465e95ca60b17c194633fe445f8a6218ead148b8745fe05f22e1d8317bf8a6573becfc3d1fb3e340628a7b1756e79661d81d1306db888592b06a090a044fd0b9e4e18e79170e9f8173f05d3615854cdb25d563ff664c4529f04a1299ff9e625f10c748ef42fd0476621353feead178b4b094761d1f8bcab0948f08d59163fd310755a430a996152e951cdb08a1c5e23b5c862911ed45e5ff21c660581052c6354b086c7560897c52c2188622fab8bca5561ec28b2dd4687f2a52394a052cc2a1842ab446863d4712d8c5620865022f290a48a05030b0e756312f496d71e90c5929471e44720c4e0b30de8cd2d8c238bf63fdb03891f55e1b0ccfe6c6ba5a362c9408896c6568d0190e2f1ed587a7e258f4524e2d50d0a3d18d1e3d3f6111f22f8b0737)
(br 68
closed1_14
(br 100
closed1_15
closed1_16)))))))))))

private theorem closed2_0 : ClosedState 0 238 (0x200000000000000000004000000408005000000000000000000000000001, 0x100500100011d5048000000010000000000000000000) :=
(br 168
(k 9 23 0xdb6a14b81f21d83d67a54f6d28a00a8a3d21ba8031d83d625ff05205274d2ca144427429f467db651310a26792105e4a4f2dc103f210aeb132482b04c1234500acfb696608a4109dc3e4905608262d431110cb659191780a4903f2b1349362f0f924147dc163b3edb68260583f6c107a6ea18980c14928a0283e4a97864922767db09cc2c1018f20896c5e0138a299c4e1315208a289a185926c69c129e40cce72608a44b0929e0a25f31d4129b41c147c7d12d824aaf2d057823d2484fb16f981c19c22f5883ec21903f2509e8bc1917a18b7040339075708645ead0b2907e4734e0ff00a4ab50f41f908704721082a284207fda493622c43fe0ff00a4269258b1216392e3d253aabc4b0c8bcea390fd87fc1f16a4c1c684a3b1b49649619f4144b46d693c1487e35668558b043b8905f642ac7cdb48d0ea0a4f42b4a1908528d0949e3e272c41eb689c96528fd00be78634a244a72ee0f484d209eddca3fde0803660f4bf7b601fe5fb3b87624691e80e1d885b6ea5917d9dd0c0c1081472ee21ad5240c828e52c2c89414723d6d0964b825a13414428223b4d1e8288c05b125e087ab10047a8fd046176b4e26e625b6cf12342ff1787ec3fe0b0a4ca110bff0c8d05fb07d9a594f4831640ff1e8b506da4ba136c0fd82d2c4cf30c8db249d93c7a3e270ec5e0613a737)
(br 176
(k 7 14 0x8d279fd5e46bbdb43fa341472234583ea1168ffdccdd3706e4a073a8143f279a84222f12e16369f79d5e209d43fe251fc5156ef07e4ec05118e45ae6374903415cc92e3769588292c92670af1c3d268044bdb92401250512e4a3b293a843ec3fe1f93f9f5047c050c9d44112864a771974ea49f33d030060fc8283e93d20942c3a52cd8563d491bdb)
(br 156
(k 9 18 0x3d0d85e1ff07fb980a27406130b07e587320297c261b73a97685f463484dda2640fb1b28c1426ede356d885e4308416c3308283f215b62851f4f8841f947e8423dc2d842238cc216a50bf40b623d87e43487e50407ecf3860b309a51e119d1307c1f96f83e1084c5352162a43f205c33d24b383e03f7860b13016c22f0507e47b17ec750da292530cabb8feb904a4f732fdb5c1b7b4c83fea1c28f8a93994c1402b9ab4ce2f014f5fc842a414843633bfe396ea91e93a1d4f8f6cc25ba8f40a52264c9bca907fcea7a1f969970862167005ce93fe3e0fcb1c42ce8fd0183fe1302c850693c267709f3a4109814ee219507e5a65c0ec4ad2ce07f80c9770975b70c47ca8771084d5b2b2e7a49371a4411ffc3d80453be005f42c4c92ce03d86267707e4676181f2df139dc04432ee90a900a3d9f7c6e07d3f61633a3d9e927a29a5c061337e87b011b23)
(k 9 20 0xc302a84251a40e2fb0f525861b476fa42c76707fcc5298851e9bdceeb538986c6087e49e1d178260a9f210c2c7f3098de8d0981f902a7d15549d1084c8605536997751b5cea70144c8d09aa8ee054584c46929f426a7696771b985e4104cd22f01e8386ce0ff0a7608140c61209d44c030f9ce26a78a492e89a7520804c5008140ff298c31310bab24ba494539f1d8839a4a5cda0e6f25ddc7d03cb8ada4839a40ce41307e51a02fece8583f669130d8a70395ea7ef4289aa48ff0d924140fd87c928b02ada7d142dc14aa070d9ec2c05ba874aa1ff4591a1f3884c0d9ee75422f07a347fe46e6789d40fb0d28601dfc6c6f06a7c5f3a078983f28a0ff00aea07f804ea53a168b6903f22d1089c5e9f2d954f336bbc1ff07e4260ff9745249cf8c22859ec92772e40ff3aa74ee5ac5391dc4213458740e05ab4928b23468254683f28b6907f9b84a0985a2c8b09514720ff674b))))

private theorem closed2_1 : ClosedState 0 238 (0x200000000000000001004000000408004000000000000000000000000001, 0x100500100011d5049000000010000000000000000000) :=
(br 104
(k 8 16 0x3142b484703f5a586028c48f463483819624e238ee624683abcb4471dc944ff094a25a7a1c4ef620095cef0e975099c8e3d5d05d8a735f91ca721d52ed2ba9c06d6674684f2cb68b23181a344e2d2521c060e029dc27469b494ecab0584a5ff887fa35311e816d409e6c896e90e2ff1123fd9b0b770888dadcc737281fe59c569371d6975ab49c438d89a40c6e3c9f59e548d15262853584a59370ba388d0be38ec0e5a1dca8e671574b)
(br 100
(k 9 21 0x2f910ec4bd248b9c195a5fdb0c1fe00cc26a8d178692cb94ab22088945fda7288a73c3670b5249f36228ab848b4bb84c76031ac2657578f36391c4e916918b6627ca01fed21397078c2aaa2017f8bf5a4524610ad24a56abc4c3e9e70d5e1f5104cd7945bbb83211358d6fc61c1ab422574705f8aed2bc44849f60a35a1d578995d55b472b08bd060853caf2e3750ada2730d8ac2528889829240fa795c0647044aa2713a7124030b348446d6b8ec2609c1a6c471e7bb61e8bc369444c3f6209f63b770fb94aa130948611b1691a47aa1178d5620ff2bca822b5b4831111490c4f77b10ae22651ac6327f78ca88230cf290aee631d8195d03fc0eb2610eb59169dc5f626b351640fd017f9151feadb119328196911516d09cc25895d445e579a8dab34e5885db1038bcca196d064ca18c43220fc944450d6b1b0e2acd64a89c1d191d8462961358fb482c355398cd659084d6ab188d6d2148964c440f8eca4a235191a4570b88457eda89aee49c4c188d60b9720cd75661690b9680fb1a6541f9106d223059ac61950ba888fdb1841619695082a346b357711a35308e827fa364494b23b474b)
(k 9 17 0x4675915681f94f984b535898ee312507b72751ee24027f291a8e9ed5699e2f930427ed3a9e9accf4187e46d608ec267507e59c6085f2ee6787e4148ca9ca211313a91b4ed84b87e76dea73529ad5c5111614917f14adb85614f8cf312311483a50fc9ad2c27d93c6a31a35822221b09d4575133d2202e8a3f9678b2770bf26222909a826c88cbb422cfc10c4ea111aa4819598322f07fa29ec268c844f64326ba4f905fe7524d9e5e1f1cd54e92d9b269178be4419d644cf78bddb22e493d93e51c17f869c35ce096cea0a5821900928e6878a02c642219c8e86eb2278d68999e75052c16c9b211149ee459c01ad35899194a17f48843690c44437183feea6b1305db0428a179ed1c2f05e16ef9358baa935a3fc8fb68d87b104cf26312852776d1b5522b871447c632d8a226ea0420a5ba13484c18b04c213138296c3e8734a296f76759a836aa6fd8671131a8c671875d87d0c35011195)))

private theorem closed2_2 : ClosedState 0 238 (0x200000000000000000005000000408004000000100000000000000000001, 0x110500100011d5049000000410000000000000000000) :=
(br 152
(k 8 19 0x17fb389a20882560d39ab42603512180d38b38099ead6b190057265004d6ae8e57829068053c8e03192b8d215f855a8ff0041f91591d9c0fccba09b80f939b96dea0f83e8ec138f08da6ba09542af29da9d82690aa821a3acd6820619dc29b41609755c646182c866b37650dca21b8048e695f3286f6a0f9a50ca51f3a10ca4e52bb04b603005045d2919c50f60b9d1b0265f35beabc1a41104ac6d04c64d6419917d6a27dc85cd68e25db5660d1b5465541372746d84218049aafd17cd68e1b11e7427f97c47435a944a4208bfcd60a4ac0203b103fe4761a5ccff2eac55dc21323fd411db5c022fece8976d538da8341133711)
(br 86
(k 5 9 0x1e2990060513752e8bf0b2bac54e264273a57973719e626b091259f1ba64d6019d47)
(br 112
(k 8 15 0x4d1d1044d38b0808970d29089ac1da7c34ea29b935c221b26b280d2080b7d7e6b7703f2296ba7cee4226804c4ed5686e1f18906445f20afd8e79891c419218c4944d5685f3eb723097c2213208ce23fd3fd4ec772f8be222fb08e8ee5f6b05fa2f8899e863c9889fb9297569091b9309a494ee6b2e427ef85d4223bf504cf49b5af8ea6bb092282112b5225fd010d61dcf1b13e3b0cdc8d2d7890098819913292512e529c2661618e8553484625ae7638646e43b89fed79101379d15fa3714804d700f089a3727a243a07fcb6c14ef4827b93590c3a0127d86b0689c7687db3ba5067fb1157)
(k 9 20 0x67a760a7437c828983b8a6cd822a9d8fada260aaee26e9c704c760a226ce2ff2e9249c27d38340251031902ff2189884566907c569a0f8d67307e40e43134f0141f4f0310c0444672d80460898ee75278a2320288cc98376fa2895826992481b085b299a7a40c83c053a94b3ec13ecd22ff3a888995a4318b65dc13348263e6107dac0d047989cfa4b29ce83f210daeed6204be20b5fdb0c4e9a43fe310fccb90609fe4f348a4d60f0b619f674ae4e9a43f2260983f242348821f91952e0b3086b07e4afe2913e81f997e8992e258993cebb8415389808ac20a9c4c0cdc279280c1a058980e0f84d3ce125a8ac5d43e85a743fca255e9e4fda5c440d1240aea0200df47613124969ec26081486b1278032b09ad5bc1335a740a02823e90426709ec9608ce9a6ed62069a53c935888f9588ec26820212c2c0a697507c019d278865dcc210184c02ab92407069720d2e9a0297cae976f17f631510522688985253a83b19925c1f905fad20b04e291fe7849617e896018349371b))))

private theorem closed2_3 : ClosedState 0 238 (0x200000000000000000005000000408004010000000000000000000000001, 0x110500100011d5049000000510000000000000000000) :=
(br 94
(k 7 15 0x10d36534a84c92afb0014d8f97c2d8669098a6a90d9786db1178889a69052ee0bee3c1f9348983e690981ac5043285a95260c25b147d8e27398c386576707709904cac30dca8d41f92bb483e1a8bcd2161bcda8211c38397)
(k 9 22 0x5e291090427d93ca8a607cceab49507e46a075ca592b620dfa534ae2ab461298bc561a83e453210075c8bfc5e1293ec772a4e042a64b5f208becc5c7244961f96757d9ca184822f29b5e44aeee178a5cc4d33d6870bb94e64aa274ae9b5aba05f891492876441fb2b4270cc8895658fb9074916908869895c928348224496a6752c5330ddcaa57932445304191a94b9d6c8ba3852955c891a95c81fe2b41ff61876a576741f900a4c25172b85381fe6fd52aa5762ffb1130ee3b79b1c4fb6729827d91fa5724de6731f6394d9d5aafb05fe273607e55a13f6c31790a291d834324147f80c9a556914cab5a8ee119422411498e49eeaa8a21e239a4ab5a260fb62933480e47143549826160ff879adc4d1fe0fc83fe0ea3d983d2c9306059a56a0f1a447faa8d2ad5307a18916c97d341e2213c8e032b868a4475fb9225361a8bd9c41954a62ff1ca6b0b0bfca62f07e40fcc8b3b4b85dc570aa3f93295db56611021ad0b58978aad7068849b2259ddf845c0bcc826571ffc7cd24c9a5ac13b992ab32babd743491dce8d540bfda48ea6113ca821e148d627fabd94d22798625de761c5fda4cae5695a3991f72a90387fc16352b9ad2c0b0afb20b2f8841f913e46a9d17fa3c832a2b654bda46d1ffc5749816571ffe647cad098ce531aab4269fb699b09cd205cd6690b77274d213aee536d59b0a9c832a4e9a4d4ae13616f126ddc0f99d56808d2770fcc38d26d13c4213439a92a4d9a6b41f9410aa69410d287352889f934a0b0869871113c2632272ece8ad9547c302c23fc7c8e694117809c7a3fd524707e52e0e5c1547c2c062482d2c6ca4a395cd2871b))

private theorem closed2_4 : ClosedState 0 238 (0x200000000000000000005000000408004000000000000000000000000001, 0x110500100011d5049010000510000000000000000000) :=
(br 84
(br 152
(k 8 14 0x2d70c448b83d340f430ac0428cca7c9f6d5a8be0217e45fd4c9a50d84890f9c4d6cf188860fbd9ad362ff1449b149750cd64d8a404643fa1817ec2ddc5fd0bbd9ac6b06406bb32c36204d846b0c80784b135c5cb56096282132189fb0ff8bf4a4b135ab9864f0183fd1c70944b62eb1239ee2970bd9ac0d712b117ea6d1f32bb43016e653238082091d329a4f008b83f22eae42e05d053403862685b08d93e012180b734c8a46c6b470da608d91c3e8203579393e6b196501636289ad7de260bf83c1f9135720f2d43602512911)
(br 147
(k 6 12 0x950a607fe29cc512d9dd83c6044f616f7178eec1e31b2a407faec5fe75135cd88626b85ca562224d786697706cbab61dc4189335ee89008ba164436a60750dd65b358bf4414947)
(k 9 20 0xf8ffef70281f23057f60f56814419107ec1626399841e3a9249c5515423c60094fcc08a4c7fe07d98257004955e57b0a578c9c6c2aa7f407fa0b146fd0c21120dd8bfcea2606fdcf18a6c2cf620afc9a010882fd6b3d8f23223f42fd9b2cc145fe1fecd6eacf6235945e62f0286120bf83f22f02cd6057397094ae3d8ffc1282d3607fcbb99384c47e8514f87ed0a43d73a89a07fa6c2ebf3c40fb26eb8f93e3a8142c9f02dc83f226029d80a14a8b0428a445c3af7130f8629a0fe40ee1b2a3d0e64372ad203e41ac444a193aae99d63ee5f9545c3fc867ebb8df63e551357eb467a7edee6b690ba113492ceab12c666a47ff0a6363a9542312f61bec9ab5428528f78bd8b81b2ebda678434a67c4b10bad402322b426a69fb1346c3f61ff1d42a97f6ad2fac6a57413cbe5e75a9cf31cba59b3dd2ea3bac41312988c9ee17e1530539ab30a45e17b867cf78575074652c0e85d63526705ef2e1530bc3a03fe3fd2dcf85d2c2f298043fd2dc2b0c88d70ff9ac023a89aa33385fb6212e4437123a934f62e012911227fd892d6a7f358692933f41ab551af8170ff8ddfa08313484c1fb7760882b613edd45d33f0841f31384c1b75026224139bd42fb139d4911feb36fc35aeb04415be19900177d8a4eb9e1b06e8c3feb38ea358987436bb2e1483e974f03e974f650683ff0c550c38e73138ba734fb36649a088c5ad2c61799044eb60c296a60687c949e2593504b636927486d1ea3338d64d2fca22e86c9e4d6b99115747)))
(br 68
(k 8 14 0x100c3e13052645fa2e544510fad80ff1bec671aa7f50c023219e64261fe70413050346a3205face0541610511960e2ae8869267a0c0a491124f4300ae46709bb8fe4036384c6777197533c921f5820fc8d406ee00ddd0d72d25e3a4b63e3c8052a260990c0269358180a0724974844430c7994ef90bf45e0163c5e1d905764935974053481f69b2ef98fb1c3f87c140c05138326437d88ae4046cd0d722fdb11b)
(br 94
(k 7 12 0x136546a178d5cdb44b39905eca61295c82733ab58a907d8e607dc78cbea5c83fe5fc62649926a5cbfa16179041675690224d0b349083482c42ca111fe8d366061ac028229889d44c99348bc19d21320c3e5209ca9321e4904c030fcc83e137741106164c9c5c677418061f148bb031397fd6683e9692f0ea3e530188226c20189c03138b89a010189e4d1717cd75a951311b1)
(br 92
(k 8 19 0x25c7b7683ec09dcc0fb0b8d41f97b6c8ea2107e5ac03ef7c16f547f1a5946074be226b14c4f96f8a4ea0db900d20e195dc4224f2f82275b9e1930b92d1d36385266903ec7d8e132b91e0c26805b25b07d80ff30846661c1d42e644cb661dcca63dc1f61ffb67b6c40080207e5b23157cb88457c2d8441f9d96fdc982fe4a8f64305b08024d13d2a0307ff766b0b111c42fd30577265e11dc422269825b11034bca506c4c726954960963e03e16c80732c70b8349)
(br 96
(br 174
(k 5 9 0x60818849a3538dec41638a4c75f944d7825514c04511a933d2297b47)
(k 9 19 0x67ab404cafdc36738a38c4d6432b4049156a4d9e011fc807fa68aaad0ba888e26a25dd6cd62396c2fd6785d5b7248944be353c45f92685f20183f235cf4fea18ae1323808bfc05d5b525300c3894ae239571c2392939721f035d03e35696389e53304aabb29c1b3c257b4708fd20d4c7c8ece13c4fe512b4e28b9c12887c3560e28184db9172bee223f45c2157c6ac117ca645dccf43872f08709bb8d28e6b67d9120fc8bfc5e007cb4bb8048e0bfc8701e2cc8f738bb8064cbe442f058d2be5b44e789177388e226254ce9fd6cb481acca440213677b43132f1cf13fa47190a2031a8d2cf9e472f1706b0b0bf4773485c8e322ffad412ddcaad2384a0644c763517f8345e11c6a3b3ce0b953c7d099b45f5ece256459e0a534d626b0ee4034aa1b489a2f171a477008bfeb6a41387c4a03098584a4f6084f0c1fe03f41592abc3447438fa5f19b310f52da05d723fc81e5b1917f90e5f82a621c6ace9512b0e472aabdb4061380f0412a38070e32ba03fcda55298a23485eb59e67a191c5fe4380fb4858b8041f4310dc42bf5b2af9103fddc065e82c21359d5a29a381c86568082fd04fb6b2d859a44fe91c028656a45322d90c8eadc11adf88e09a7bc8bfc4d33d32033bc3b7c2fd17c86d2472f00c5f21804d70e01d343fd5f806b574992d91c912d91d745e5f568b8883bb3b580677431bcfa351c4b6264c9339ed2010b2e433a6d4c8e74aec8bd80191e65b237e299d0d7e13f6955c84c237e690358908ccb6426879e448bf4512385f2f62eea0252084c64c1119153134f62fd18f22255d2a776239bd9dd47b306b4ae955ded))
(k 7 14 0x34a141fbc34792441488f66b9333cbf9569166d74ab4926f69733cf643c1672e47b349484486366b5c24f90e45dc56ae9a45f950690554b72886402a7da1af052493339245f6f5b22422512fd3ecfb93d9ad2c3f2244d6ee4193f2235a58f66bed310a41fb25bf827d8349e9aad37852869f09ad729418517))))))

private theorem closed2_5 : ClosedState 0 238 (0x200000000000000000004000000408004000000000000000000000000001, 0x110510100011d5049000000010000000000000000000) :=
(br 152
(k 9 19 0x1dc8e2b2aa851ee138552009ac2ca3018ff601b04ac9760c1e28d972013988e01b109a016b1342fd3b952e201b19d12eaf5501982009de28d66ea88ba23588bf217019d418d88851155dcd73a67418c9421a41fdd1482ead54a8e66751a0786c0307fea45aaaa9e8cd7c2e6359633a0680a344eb9a448a16ae8eeb9512b190d646ab685cc5528ae977460d6baee1b518b8881f946cb8a7412e89d9c28fac7fb17f9744ec7e93710c020b2c48400ae8b82e6e67950aa012752b6a6b711b8da2d2bf1d2a03172da00da9586e6b4aaabb8c347831ac6e512c416375594926ee0aad68a9358945c40c6d68a770ffc2ee4770ecaa5a029d0d6a21ba68c66b9f1fc6e767718c045c6c730b8730b2567cec95b1418374ba0d9e9d31b9915ada4e4af25554060da54ce6d270757)
(k 9 21 0xbec472da340a011102fd02986841d8e6f11c1f92116c821110ba8e4412c98472218048e413b0441ca68041cdeb603e2145e339a98d808a69cc828e6e58803b10707d3ba3d89620a0fc9099c23d89b86e1b1708637b107e43617690766d00acc1ec12dbb84a5b3481867158eda59a8e72ae0d8dc31990dc361c81a643eae37bd65c1f1b8e5a4273a07f8671b8f80cf40aa379d451cec406108dcaa0dc44c3628e92348620347578b06397118b92e070eb984bb4888ce9731a084bb4a2cce411687d8d7c679d6b08f1b9713ac6991bb4ca895592a8d6368d1c73a1b2d3911fe210d84e9293cae21975086c1646957185a4f08904de0346c1692cb832971049e97316bcd1d4d68b0e8642a94532b908c9f22ea638641a06c5b59881ff4b8625f17e2dadbd5a379d470b418b597e3ffc8ab51c6e38ab9ca4a58395683b9cc9b04aa9709ae9265d1b0ae355c2b9346eba2cd16935d0695c23a124c912086ec4d6078203f437d717c3ecd1d358baaf2e0edba57f303fe5d6d46aa89e030ed044a2ec6a8d4b9b8aa0d1ab9e69ac17e51a08988945e518bc62deba0bc6abac320945768d37022351446a4f92fca455a2573b12d493cc5ab96383f23505ac779dd84f0d0343e5525799ae5d1cea574b83))

private theorem closed2 : ClosedState 0 238 (0x200000000000000000004000000408004000000000000000000000000001, 0x100500100011d5048000000010000000000000000000) :=
(br 108
closed2_0
(br 168
closed2_1
(br 156
(br 82
(k 8 16 0x3098bcbb4c82c271e47c38f24f99c4fdc8077f3c33dc9ec3a16c9a37dab41f9b90ea48bf45517ec7bb0d9cf647fab4eb9e3a6a4ce4f933c5fa17a4cce4d8369470ee134c87f18814bc2da41ff248ee24ae8e9cf2e8ce3ffb35ee5b0fdcba383a011b0773203dba8518995042c20a3ce60fd83ed323620a38661e741551c0a920bf36490cb3ecca161583f247224ffd13e5360aad08b480601a08442605b3a5e3c8f0589b6183c92051f672e9528e4d9ae13348581f860caec3ce9b84105194312fa4a3c2d5a022653ddd8af93749044ca310fa664c6c1d3b9940ff85fddf694723)
(br 80
closed2_2
(br 100
closed2_3
closed2_4)))
closed2_5)))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, true), (172, false), (76, false), (160, false), (148, true)]) closed0 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, true), (172, false), (76, false), (160, false), (148, false), (162, true)]) closed1 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h
  · refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, true), (172, false), (76, false), (160, false), (148, false), (162, false), (158, true)]) closed2 rfl rfl hr hb ?_
    intro q hm
    rcases List.mem_append.mp hm with h | h
    · exact h0 q h
    · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1.result
