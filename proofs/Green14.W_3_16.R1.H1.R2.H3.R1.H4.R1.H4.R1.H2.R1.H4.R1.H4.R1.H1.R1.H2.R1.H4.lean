import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4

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
def choices : Nat := 0xede5dcb4acaaa699948a88868482807f7e7c7b7a787674726f6e6c6152464537270907050100e9e3110d0bebe7df060302ec13dd150f21d104e6d9dbe1d708c9ea1d23170ed5c10c19e8ded3d2e2e41fcdcb1ee02b1c0aa812c52f282d251b291ada33cf102616d8bd1820c3c714d6c8bf3139325835d0b7a53d2a24bb66c638ca64503b224bad4156309ca0b53ccc3f43b9872cb64e98c2ae34ce96c0443a69d436b34da4622ea2b2afb065408c774a905a539f5f6771b1ba3e935d42c4474cbcbe959eb8a77d4948ab8355545e6b5973758e63a9a34f519b8185895ca19a575b8f9160688b9d92976a8d706d79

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


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000000000040008004000000001400000000000000001, 0x140000100055d5548000010000000000000000000000) :=
(br 86
(k 6 13 0x1f53068893c0065d1d93208441bf45c16118b0924c825d372191832c1638349e13cb65127f89fa27008064d7713c00f349ab57727a1849b6b758444248daec9af)
(br 84
(k 9 19 0x384f103fdc2550ca4d1ec904e387ee10b83cf115812620f83857369464caad60be7e3a783d789d45b2527da3d9a45b1c5fda3cbab60fca4c13e5cd0a5d17734dfe09c93dc12214bfe318caf43a5dcd0ac17073f10a075b4da4cde833d4fc500f83cece217531be3eb842a680cde353284807c9a8ec5e5a7135c7a0777a0f927e83d781ff10609c59301c1204a149ff5e35c25c20cc990a5d70aa81c428fe40fc8d49ff5ec5c7110123504e12010b8a20e7ee15304fb6f0ac3ff07c4e359bcac3ff934190a27dc791e6b0be445aea90908f328ee4daf321fc8139a5a1843ff41a3daea909012c20f6f07607c8795cde0e035e0b80d9a4704f2ec3f27ea622c221ff94665535e121554c6ee10ec6f5e70abf3ce635ebca21901071c2a6af1b95e38128f37aebb85af17a8048a6ce680657d8bfe7a004167a28e6cd8e6cd1e8c35fe8781e31016b8682e1e8b412633500d763b0485a37172b7701c0917e80927f81f5cc29b03f2335d1101c6fb3a4ba5f97088e39149942920ad4b4ac70b5cca022d3d690ea7f25c62d923cd81fae62e834092bf4317332dae682f91cdb2b62907e45b228a2de025af48b4f41681fa3f95a975ea8f31ca5a714140782c2e122ff4d27127934061fd644715ae0449a631dc064f837789c4988e28490620c25dcd204e2808e2313080483090daf23)
(br 80
(k 8 19 0xe1044b60a8b8253c091abb9669104a140896c550a0713a78f1010ffd1eef5fb21fe40883e51e2f738621d7087e2e27214022917bb86a070050a91af709b61d708a89c454cd58bd903531e3d931a2305444efb253379302e851086e93578391c011b8ec118091d0a3bc717bb857bba14c6a63711d9990352d5881c8e0908e6a291e8dfa0498e09572383bb962350750a1222162d5e7358264c5765de3e13c55922306a46d929e3a0ad40893fc4fd1b83408a096c3f8e0fe5aa2f11c1204ac5dc63ee87fe22638a8f87b838ac7fb1aa371c8f3241d9a9031479221a8bc7a4dad70bbdab6404da9040977110c51f3269c705)
(br 112
(k 8 18 0xba1129a2d521eb1cc38b32304d38e8223cc6915d1b38eee1df1f04d92443400b0389fa2cbc41ffb24fb17cbd5527a02f903fc9f7b27f735d0d937eaee0cc8239d765dca269835b0a37716aa9a4d62d8c40637ee283b848b5558a0c822aa0d6b012eec95b533a784911e8fe09174780c07fcd801adc89bf45b09f65b09c55d0d2e1c73ba0cc3820d434224518e341208b141ad20b434ae55008466d06d40fd)
(br 78
(k 7 14 0x2540c7e0d47ad527d83f2a92344beaba0889fa5d2316c22c94d9744f2e8e8b600984121ff41b991627d9183f150e88c3988c7522155d00e1e1785cfdc2018a45e3b00c7683070a6144f46ee1aa472407024baa2e10a99c462327b201834121f0e68566bc5943a179ac3a9fb2b560811932364822991a8bc4f818de011103e413f40f9d50caf5065e122377af)
(br 76
(k 9 17 0x730f931449fd709c246b8406a637ead9c27fd24c447c0bfc6fd9337255528d34825053600c4e3d3988a1f95b2441f933fd528f7ac9839ba8085c5a70c28243a0080c67f5708264c7c34a1553263d63a0e293207c852d56898a37e9c4bb0ab4497dcde37b3873378be43e72148647185070946e070dc64520b93fd8be43e738e93353d3c4de091c41f628a5263fd9c7dcde7a16c897972d10e41cbb74a4daa6a1aa7fb3d049325ae6851d03a121e8b59a6a913341909c77706a3e37da646fd0df68d1bb098c10a650af103e4b409f67fb7bee9eaa8a23706a5a1d17fa371c37ebdcde60ea8de15f19341d93c52227d9e24f17fd161283fc2ff0749f7321e83d7503e41ebc5d40f9c599930947221fa759951ec9e2690bf67fc9bfc4f1ead401069c44a0ff99c50dfa6e018d4cf5e834220b3941c70258af51523)
(br 60
(k 7 12 0x2545e0913c99040900e853d17ad8121e9956c9fbb20df1d5e41234f054049043f8e579182a8f1182b5fb24ff1105edb00c461ffa145f8fb20d7701d096e8df1c1b8123f2608835041faf1569)
(br 44
(k 7 12 0x2c80e8cfe0b091a411279a4bfa5c88427d8bf49e69a31a44fd411bf584750041227eb493c06144da4ff3488e283ff0bfac203f4b78a6e41802279307f49e51068da27111c4930920cb60349fa119301c5004166eddaf)
(br 52
(k 7 13 0xdc0e8f53c0c116aa080422a7834031384e9e8b06e283291279b83a09228fd781da788a12c50fc96c4fdb7d5eef1152a9109930fd0a954114526f52b8fe3837b1a17246ab24441542a7a683fd9e8d4930ab54354742a782ad7a4c41498cd27f8aa157fa0ed511375aa9164848e89e3f489781f90ffd1e670bfecd354895e6f11024df0a4703a9108849261ea7c9fa0e6f0177d9)
(k 9 19 0x7fd5e221ba780fd359160d6a98d321107f85f2019fca20d092da27119300ff03f55e1ff97f427d82299650a9a4172680c0b8396c0669650abbec2feabc2a0a88c5c9e38ce2b06867030683fc2287f22dc9cc5c02efb0066f1732a78345519f60f06d681a018b110040667279308a13a78441fe6937c0493fcd23d0a9be09031100c4271270a47514b48442f27006d263069e80c9d784fd08e3e298a3b804034c8bf4d20ffcc66fd0a8152798c62c35e0044f34d68ae2c980193138020ab864ebe0cdc0b83d8a3a238022e0d114c43d6e834e5a46a0e805ce0917f4d22282461c4530a930d452274cb98e65fd9bd2230cf9260c897d193831ab18c6dd16c783e41149d42cf785035639920e39e849837e93f4712ffb3e41c6a7a0a4041299731ba0f388dd266a0ca4ca73474074284ecd335bab717feecb9039d8fcb41eb34426a852388c1a8a4ca2e3b073550a1b83c9f223af1d08c7ad5374c6410e8b42a3d27e97a786a805c24ff378a82cbd17fc720e8513c070c93c469a850483d118391f7a5ff00e091a93fc49804120e85c9cd0031942a44249faa3a03f5e4f23e0c6a4888d06124ff2f01937e29e82483a22224c031fc71383abd03f2d610abd9caf2f00c5e17351399a8511090244287fe2237af6f0af1d0317806af99230ce3988c2ff9d865ab5ec9098302207ad848b445a145a1223c70b334dec72683a4d031bf4668e9446e224dc7e0fc7154e66f2893ebcb4931e9bd9e2939c2809af41b3838523763a3837abe4dacafc711912073387c8919074194288cfd1b8e6a9bebc0c93468cd17fc0f9090ffd1f5e025859c443983ff23c7290177d9))))))))))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000000000040008004000010000400000000000000001, 0x140000100055d5548000000001000000000000000000) :=
(br 78
(k 7 15 0xe74ca78222ac9127ce499b3ce22237b6e8343a868541cadc44033543a2901fa868566c07419721f2b8fcd51d4a8188d358687c9e4c08c99190a270380393fdac2a23b35e3864c610a8a34f21b264f64d97b4681a05f64f265c89f64436c849431d4aa34d93911af39457ea888342fa4c35ec8c7bddc504622c1050042a935d)
(br 86
(k 7 11 0x41aec46ee151161f4f3b846610d0bf4bac9c718e6e3282bb203b313c428d4991a322249aeddca10d11bd91a8372831c132888832d08ec86b111f86b3706bd9f5b38e42b0506951f4e5dc1bea9ed06e723af)
(br 80
(k 8 16 0x14231150b649e1bc76e85d5f829686c8c4a48fd3fa871c6fd3e8e81b3a0447a004f7671c2e89fb326905e10330881cee23c7d90680683fe7081f7ca59ad1b844fa53c705e7007c9dc7a5a11c7c906c0e371193693772743a22bf34b2414cdd3c9d188a7b2458d8888b298174cd2c977c70e599c70daf3646911876d98dc706e1fe874466ca74461fef39ff1cd6428fd98111bb953e236c8b71ccb5e2c844341132a35b223937b)
(br 64
(k 8 18 0x699cc167713cb277dfaf13c2b4313d4c772785462888ec0253953498a01349ca5b87c0253218a9ac4786bcf60fc0e9e693793006113bb08aed53b9f58b1613c9f6269849e15af1ba34088a815bd0fcb9cd7c327b2385335fba2184161c51a482012989c3bf3a6764f6628654f531bf4de4cdf2cafcad374683f684dd4aabc73854860fc1c13ea8a50d4ced03a547f168daf3dc98684c8097f44d2dd00193e70fecf61ac123)
(br 100
(k 8 15 0x1091cd66111fb8e35c9826684b4435d91c3a6eabc5ff2df72b0d8df168ec3d1793071180e2303d4542470ec8faa273eafa799ad17286c3ff07e512d4c8dd1ae107fe4634544e157169cc3b5e0e31c3255d781e7b5127e91d427d5f771943840c3c4e1700c863d03e4cd7c3b7087403c53843a2e3857c3cac9307152bc36010f6343d01aacfa248ddc2df46c98398aaf3da4c8c673d88c0e6ad79cc7b6294c72af195f11)
(br 152
(k 8 16 0x305f61f0ae11df33c6f917d925b51471068140b1481958cc45198429e593b83aa2dc9cc3417f83b0837079481eea331155c3a87868ed0becff313aa281c010d95c9a664a95d931a220e9d4aed5698568f0dcd8afded215d3c1a01a3d3a7317c6c45df1c198ac5b92e10950e868711d8b4a4113d3fe9a9e0d19aab90395c2b0f1989c088a411327842ff1f89d0d1456620685fb27adc4466088061104517b4421d95804111858fc22b33318b09221e16090c7c0899403be0d00d6b27009887c30998341f071589d0f140ac0f24d2330081c729a40e0601628a9b80471c0286154517ba64a9e8b44e0e304545a660a6613bf0e08fe35364c650e9aa5fb01b26693d98861c170a686518fa7c273aff164cf6be1b23)
(k 9 19 0x50a09b83e7649a341e4d928dc01058ec361f515d1fdce189245a8b3b1ba78da0f46a6cb24122cec348d1b8b70380fd49c6b749101e11ba98897e07e82f9479f45a41075ea5ea3d0c7f27369f63b741f81a3c8342008459a05f21fa16ee39843f8747e92bd01c064c4fc206845c21ff8053e0f8d2013bec3e27933ed08b27f9e731c20d0a2b740fd0922393cceb40f261058e2781d6959b823b3cd8acc2dd00117c906871c3f9a4838edd7283f45d0d8dc503f20821a771057c7e6961a1041108fcd2a3a161004560ff91c3f76af4ed2cc583fe1a07e81a19a1032530d1fb242ce4b7da504005748f366e878a08b9c2e91c1a2f9458ba3216b94fcaf1c146902502f3869f68c2cc6e4f0f837068c03e4fa2217c04764f1b93f40783a2f9e71bbb8371d949fda6871c27e89b6902faa3d0c46a653e6908a1d31c7a10158ac7434107a9103089a4820117ad163a7844542fc9ea869f0cee54a808af9c6f8b26f60681bce992385f328f42e4ccd869a67c6e0e8a57456ae87fee7c506d1606a097413239571493f4040180504527f1079d7c031b27c324f5d1d2549a237142f9e7004224f9965c70740786875660a18e1ae75982af8ddba0340532ddc50dc6dec3b809a4618bf66446ccc5b9c0680a646ef7260ea643f80eb4dcad4981e2c991175b8a3711e123)))))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000000000040008004000000040400000000000000001, 0x140000100055d5548000010001000000000000000000) :=
(br 152
(k 9 17 0xfc0d9b548198a95090f8a81611009ea3f12a48d425090f8c21554c444a93022c25b0a8947ded0d82006fd264f1c526270a988088ac9ad40c1fd8d918cd34cf4b90cb4d937e05466650105b266c610fec8c44142f1a99436d7086710f0eb8446060fd0c5a657086c464e071343ae111872f70bf4a2394e21ff6ab5ae40770bdc46e64ff698cacd1af8454d11786cbe8304ff3538994020a5c814ae5507fc123a0d43fed3737088d841d0a83ff3283e53e10e8cd15358293fe6c5f01c125f1d11c988ec8198ea9a4c00b58b43d60c1828a69b396a44e005aa123a3e708440a8d3d88c8517ec5a7b0048c0d97ec02077080a1105aa4cd237094b550bcad61521e9f00aa80235512b8480242a7d9af63516ba4079442f9010189907caf401cd1103fa5b0b091dd907b01004440108b846bcbb20d7647205093188c8a1bd70c2b5430d77)
(k 9 22 0xe111aca43112e99c7350a3446012383a123f036239f48cd83f9610463f04d1985ac8606c5a6a328190c0eda89fa5d0955032220f1099c7e519190dc326074d406074d407ce915486c868d007cd0aef0e497e651e84ae14526ca61f97c2e9e0b59d74092ba5e4f6d1a84fd279f8b4e1650f0641a11f0c68180b92a353f6427c9a343e432e848a148f08b6462d0a6b71a0204ff17ee85ba934924cdb7a3680526462894e54936746888ae280885d2b265b6993d9c4a1f022630e4345e0119402129eed82a3e0884d4a1816270b80fb0841671078681a0c8359416224482c22620669a259e1ea6c422202698329b11278d9183d0fd4e48866180432224f50926510bfd5242acd526318c64446323a78e84f9b04a8423a789fa2d6486c2aa1bb2a4123ace09c429e092506c2e2ab14448f645d824c7523581352e716655b50350fa3091dd911a55ddec770ab8406824fc9317ec5fd06e85bbc2078fcc31a00928b60907e5e9e111fd87ee53183f0aada4f9d1a13f97876714d90095b43394abdc183e770247e4f0524f6ad1b279d523a671188fc2054250a9a8a415e7054093541acea76404836a50c6cb3b352a8d06c98d646f7ae065953a5088da62a3598c2c120f4d663011b2913fa84a2be4714db31a1618794c65a0ba0c25dc69aa97432435f86ad93647a013659a14c2c32062990d32cd3db9264b41e8091db2231147ace0905ba8b903365d49935175d5b1cb921bfd76849f319223d364063224432a63aad85ae8010799c16aa2336025a66a911eaa4c60fdc505))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000000000040008004040000000400000000000000001, 0x140000100055d5548000010041000000000000000000) :=
(br 160
(k 9 17 0x1a4ab52ad3e84f035b0355a011b82106af43228c68d804471c1f33fcfaa107d439a0be84618c9bc4207c819d452025088ae81e4e37e8c110e85fd2fdb9eb47fd4c8110745fb075ab335b8eaf41c590611a9231325f03e4e26503a68063a0c80c030a8bc7452ba0c854c229a35365901fe14875aa6f61005ae8ebc15074333625c7d855427fd491a4f0ae38885f1d14aa41d4dc9d900237509421b0dc7e1380fb93fc6fb0e8251f9655e020b884ba0d37807343315914bc6f7a2a01c369b4f2a4440fce4ec801f126a843315de81b03388ea33012f91932a9d9c7430046505caf1b95a4af45f078dd7ac33306843e51b838923aae84ff3a99c23da328841e6708998b6bb0e90c1c0455323501fe88397497681c44540ff8bc2aba248aaaf0117455ac5d23d9932a4fa07684aaad02f9534c8fe01370042acd7d5b5d05d47cc855a63aafd9164b61f5ea696cadd48ba0d0a937ca137df445f20624d6c8e6bd2e6c8ccd8014db340c9ad935adc5a18d2018423a735d1a41a864d23f642da65742a2d8941a8b439bc705)
(br 164
(k 7 13 0x1981d6e2b5256e6e0881fa0889e910f818ba766f1af50c26b0a70486221da243337deadc3b4f37af0ef54818a88b2794456bc8c238075d8e07fd3e0765c0f94f648bfc070f45e2ac900c683d150ba773700c6a88025097c618d0f4be0713e354c7fd15110bc6e467487c6e279122f2987e351637150a51e035e0a91dae3087d299e8ca292f151183d9)
(k 9 22 0x261112d813c594c0c97c5ff17828dd85ae224f15430222add0096c8c0f144ae360f8cc571b2f8541c422706b1b1f0a8dea6358051a539b0b2361d59836971f03fc14b54f43a8f536111d90115f03fe37b20504f298441c0bb2236142bb8a68b054061941b5c310e80daea6861a6e974531995a6090d4c44510644574543b15c6a1e1714cfe074683c9fa0aad49b2d55e9517e09942a57a1af85345d7f4853afd31104a430e9cc3c8f3707486190b0e29f12afbc4329110c320b3ead8031d3988916ad2d8683519888475f0b3e83fe6d7408b4c08d98366ccd5b046be3c9aa2334d45e1d3f9d2012241e31ef458685a93fcbb1e7ff889375c2d5157411136d7170721fb110d2381e454e85af9afce05b285e656793705dc8b309836a0b83caf188641faa08af4e2773b6ba182efa4d69051243d2eb5cd717cc685d011d84514112d8df60eb71f11c2a1d06e2a1f3d074761f1b0548e1f0d836155494dad9e86179cc0e808283a03dd1185faeba01b572cd47754c6aaccbea66b1b87a2f1bd1d78a637051740cb2808bedd1bd78f42bae2200cd757aa94542be00ebcbad70ff491c111b8dbbece381ba4e38ba14d143a6541a8c0c27519e8dc1de854d16ad2db081e8085c2ea29945692ea1f5741a1557164395d0a81e38288c178eb5c0e819f436156b8071c526b86e0e1b0541d5e8182a393dc74f02c5f47d786c6b82ecf5f4903e3bb91793b26fd)))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000000000000040008004000000010400000000000000001, 0x140000100055d5548040010041000000000000000000) :=
(br 112
(br 160
(k 9 19 0x3235169e9360be4324739ad9547401c626ad117c75560337e1a221594c59183114c5ab42f909274e6e5a131caaaba905f203d66a554cfa1d8f17cbd4d329b662d6d5618ed2b6bf558dfe462dd4a8454354e8a49d148b48a8b2fd81951a2c3d73d93e8eaa724277c6541138e887f14918b72a8a2d0b514a280d2a463a0bc8a23034c40e6a5a925fcb56c88b9816dac2f907feb57f6b220e8527f0df7324615001ad06afed6466c214882f3756c60c80e922d2e5a6690380f526a0bc1271c37f3186a2f8e98c326c97fcd56903f24a23f43c5c355a9f4e23d09fa6717fc74c6063880de2b51e82e03193c5b2030788a01018f5245f263751ea71034e9cc123503c586f3517872257338837357884435a90f03fe3f8d7358c6f3d0d4060b23834225a97dfc74172918ce6d9095d675531ff7c15398d62c64058363c15a9559b43)
(k 9 20 0xe8542fca45b20753a4897e4c415d9572f364460ae3a19d960a453a2f90d7b28f6a9bc469d01f23b4dab9d75c2a7a0b88b5155df819010acd9843091aa9481524b185a0aa282ba23b88d3baa6c8558c3c153bb646455290ae192aec854fa3a061c81ca221008947611fab9492abad46669dce64705ce53ad911cb43c47e81d1a31b643a5a6e18449128ed1fa075b8b84a6e666a0ec6e4897c4a8fd3517b640b9ab042a9d009eba8a33081c5cb303404426b0f031d4475506fd2b3d288642c951e9cc35195184335399c4dc8fc85bf8c3189441d111b916591bad8221a2917a7703074a46e399dd9a235b6a115fcf71eec9cce2044035bb93a88b110d254220ff0bff5ab52fc220b1d4dcf4d6649f489a49f494698c548c0228fd079a8ccb7573f8ad0c43990d6441ecc9153a18cd6442a7a80f06865d6d76a6687fd0c2d4e8f43a157d16ae5431185552a30fc9862928cae2533368c3432d86416bfcf3ebf8b88a711aa553a288465c8b10c46c237e9be4399a88c2b22620ac5fea9e24fb7aad8b2e50fc98cf15e8b437faa4c68b6a34b941f91ffa181ff8be592157d66863b53e83f3331e3e82b162951aa4350a90d85e231054e2fe07362548a46531761bed145a77354e8bb64456c82ed9311d0f735450eb663c8f2f9c4fe7d0ef29924522e3b17a3e548ad93548a953d350fe3a0ecd4e2f13d2d99d7c7))
(k 9 16 0x1a544aa637ea349ff0063fed990aeb0badc6b8ffb66ad1484928f80f12b4a35428250b5caa4e8f40e190135cec0c808ec3ea24f08aaa1924c3e7d20a893d6e6fd1a4627fd0647fd0f93c7622228d4c23fe91cf722aa81c6cdc42af53ece0fed3e3a0be41a4125136020f4a819ed95404820d252ec3a9f67a911f420fa17011a9289b011e85c4ece095b16da61b1a78aec2e17c890c0fc9e8621112a3d199a40f26a12fc85d042794e4d424e29954fa41104aa2fa11b37c503fe352db5cc6431bf4168ca148203ff921b8d3190f1419f617cb05efbaa61513e2b2663a4c8f5a905261f510138abd45b5ce455c107a39350ffa2ac10ac2f9dd2180900412a22b27661ff1d0546fd46812df1d62b38dd530a95ad70091f0aebb05bb66430ff99a631e8563435468dfa155b18e2e0902536aa2902a6a636883fe39adc6e29283eeb904526fd219422a07c524137eee82d411a87fe431e9a285104c6366f1bd9a6b764886546632d9ce2885608a88e85d1054d43537a15a222430879215c5930f737e83b5456350aa846aa842ff155ab5e4cd564885f7dd50e28e9bec872d48181e37248b8d43733a34c25b03fc030dd240ff9355e983d39804121d06a8d7100bc407a75a0440237c51a55217c9e26eef931534c6b321786472b578a0e3b641d048dc0b08a2c8b090a82aad3720e3eb80337f8f516395a89f6398c4367f7aa85ae711c4221ed696dae6b8e9ddd23))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000000000040008004000000100400000000000000001, 0x140000100055d5548040010051000000000000000000) :=
(br 62
(k 7 13 0x2c93c73e38dfa4647994829f07c413f81faafc71ff81fc8df6ffb0ffc822687e5cb7a07f93720835ff61ffb94377d43a90b23721995ed7f060dfa4613a41017497a65069dcb5178e8355a1a84148f0af6b2d9a9040222c2e3834bd09c9)
(br 139
(k 9 19 0x7b90a6a630321f9698ae38f61542ec8363d854d48a07431b2f6ce46b9d52a30b20927fb4c2cd12094f69b9d4f1c9b37af19486af31d0a42a6ebc9eb2008635e7f279b9b28221889008ccd6a78e12f6723fa3c7fa94990c2a048319b5981346cba90391483c254c59b4dce6353a3c70c60784a999e4f65162146bb2431ec0e1e15338f885108040115c76da4c2a8254c2fd0be097b967a6a617ee386b3642c9ec926155f9ecd5431f07e2ebc2ab666cd906c62d9553f869a9b64549f38e768045118e38861f27cd7a4cdc743db26a428abc9fa93704801229baa4822b8f2a4584527f9898e3631d65268b410aa8bc759b74dcaf06c0237c749b7413b246035a1a8d4cca37afd91b2af59219266e8b234ac1807531b81ec1b4c093126a9807fda91df803360251f6a318743d531bf39f40d2cc537e9b1ac1a551ea98dd0c0fdb9c02911e83ae71eec83fd93e50ce9009be9812230097db204a99346eee8bc705)
(br 48
(k 7 14 0x639b904370ebb8343ba184842e6b2d3e6e4103b9a414fbb98e07c9043527526398e4a3f49839c742b2d27661ec947e9321d48d331a45962c9c4f71d266e1ea6c65d48b838aec86b38e93371d074dfa05a7b8e9320f38cfc749b74131a1ce5a0921e38dfa548a47a351d02526ce148f482435d9ecde933777d9)
(br 83
(k 8 16 0x2d170e99c464305c4e510be43a14c3fd55d9a188c24d95f94cd91190cdc451f318cebf0e46cd4a198f6c3e530910c8253078686e1a84834090247c3b371fe98cfe3af63298c142184b6421bbc25b2d608fce43d91c9ec041acc8fdce04d1a341d7b530ca1dd90364686638b0d4913f468f9b208c6bb21bf47f639992198ca66e2f86b1e3a8d4650fc8b86a2f14b1846416c8df9c1aa45763d8f7f10d34171cd93658e2f068243a162f572454eab80911ec814ae1e04a4db26c824738e667b0100a6a02c7fe86994d0d8c732a441433e764123a7608d52e783268f60510dfc6a49ab8486a23d927013b215caa127e8f1f00143053da4c6f1a8e8d6c7138149ad92337af)
(k 9 19 0x5715092981c178a8d49c3e37518374351a448376038ec6e151d09c6e395f87c212390eec471d364416ca1d4872950fc18b6a6937b164620e5761db31bf522431f8b82e0d6cc2a910a4dfa93d90545146a45ed26310554cec1d8bc7a0f907a7ce2454d1665b498cc0fb2532288aa9038a71276866e19867469359a346a4336466711abd8f8155487c1f375183f1bb316468d929a642a953512a6a450a9e9fcdc1b86af63a3e3673a34171509c707e93090ea7ce27b053498a98c192d3b38907966ca4e143de38d8d9391f9c422e389f23a866e0fce3b295313641d0a9d926431644fd19b55966f8e0ec73b212210f04fd1fecafd269527af02f6c8d71e2db6413d83ff26904861ec667fc71b0ad49f7b671c1c93af0a9b8dd0abd8255e4e46048e721905a62e462a71d262185fb72b9ea50612f62d4c65b2302e0f3517b9c2b8b83d0c7f728dfa411183c63de8b03c21824822eae4fdc7050368f41b2d0c430a978769e3fa0c654ea3c7a4fd05af0d)))))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000000000040008004000000000404000000000000001, 0x140000100055d5548040010151000000000000000000) :=
(br 84
(br 156
(k 8 15 0x362a7b3bc7b4f3b9d986010d81b7ba91103f2310a81c7ce2329140b2fc816111fc9de37170dd16115781edeacd45163ffddc5f21fc9480af888c0e17a92bca401238a4c43c0a948641e158c42caf18808f61700868d60380ba439b5af889df54af0df0c622b88a2cee760a0df607992b5610d050a803f2ad4bad4c434162d263fc9262302d4a082e1ac6e1b8bada2c6430bc40f86170f08e2b45cd9482a3d8cc520a2f010bf237f85d6a17e5be8b0fab4046e823340202c59ac3444513981aad6794432bb1e8082300b59b83a855b1b02e2d0571c5)
(k 9 17 0x17a071767e2d0eb29779a0fed426a06ab4ad6731104ce231454267bb0fc3c8525271946fb0e8621dbd1a888dfbd168b6db251f8322502d26d61d1bec8c04410040f0df637fc79f64c119247f2e56bad3705a7e0116ce555dab7e246e9b0340d72b28046e17994451c9959c6e32035243206865a62b650f0845652066681c4eb34fcca2a370dd9bd22d2ac4a0701170541ca6c46821a6206a374e9956c1ffa917a920f728e45a8ff6b6a135d514c782e28bfab395a7162b8cc73138acc5568f9b04a6d3f8026201804bd1d12a48b454124663206311482827f809940ac9fa0aaf45a3d1ab7818c4166f144782a4c418881c5eab9369337d927a68520c0aa203a4d3c5149bec5acc5403188b446216f4493eb5994e69315c5370a914818e71e3980ba45a7d05b500526145d4ca93138880e6149e28fd7805ab1b89223418b62b579db4dca11e3742b9585ac7c7f25591dca4d995ea35c78547c215cad6151f119bd4802418220627008ac9844aa5643c344983ea452850dc3a03aca2f0f5f748b41d85030dc2a328bc6f5236095bc8e096a43f9238e60fc8ea156d36930cd36391ac8c64498b21e256d44868086e2f188043532803aa1e0d406b6322905c520c6fb0aee527d8558a1bee84473664b95b60fc807acb08da4f1c99f166c3423328764c1537417b))
(br 48
(k 6 11 0xec37eb15ca094115217ecb64416a75ac172fc6fdc52fdde1a00cd9f6d552838e0b71d1e09c1)
(br 112
(k 8 18 0x3e5946e57239bf5576153aa837b1902fdb475506cacd5f0ddcc7bbd0e5d539b459506fe1a2bd4fe2aacafe57b69a0c6fd3d2b4ad004cb8a8304a28b566006912fdbdc022d4abdad85481f23748e2a0d56f647422f566410ffea71c7b0c3461506227d83744121537ea0d5e5a8246f2fe289f61fd8dfa0abdc15d19b7b230f4ee650ae39f79c776d9845a37d522a7d48ad824ab56a843745904544126f6c190666c2bde8b0d1f4829a8f049bf44d03822123bce9f42a0dd6c1ff9510445a08ec34ee5b8e00c62f603d6eac1525f3d15308b5ed6a7d4dafc1)
(br 92
(k 8 18 0x31484906019ff232bb007e818a46fb17e4138abe7f1fc7407c8f4e68330c3703e48d2b9fc1d7b65030dd1a728dfaa17b01d5f701f21bfd8a1b7b009a97b2fc85f03cdbd06faa755d97d7a37924a46a9d57a5f03af638a993355538ac714a0c447fe8a06d6e098302f540643a933dc5025aa2203a21f8746a1b007c8fef54361ef14123bee3d849bfedecdc122fede906042257b1bef14043d2293952c511d14d0af94fad5df2624c23a2bd2ca7c3ab57b1ca344241a35834dbd8ad13fc540a8ea6dec7f21947e2f1741abc170886a7b1d23818734e8fc8e8a2f270f68a2f3289a15248e80c9e298a9b412b4c204d091d0abd8bfb8a0db880de28e9ed071f9c09534ca9d2fe8122aa916526370a98e37008931d09a97b004ef7b17f5bab5afc1)
(k 9 16 0x17a19048071476d50ca01c504ca8c2d1006bcc5278ae221589ca2bb35bd045cc5bb2af5865a01ca9b9aa950d50495093f02f9209147d2a114624a3f022276595044b603188d85b4a8b4941e105ed76951b1f80e2822169aa0211c5c70653fe7146a320fb98032097e4efbbd00319c51db1cb41db08d82d0db9add34836286e54dc49b1cdc1fc98f262200fd533b28fc6a063db457a37da7c2f941c51da12ec8a1160c7a035f0d9660d2083efe0046e00a899aae9593af1d285263f2ec9f7fd9766ff2fa3c3d1a97c67c8d9051f8ea11ec5fb2fca283b00825ec0e8397c123f07affb35934dbd0743641805666a8745f95badbd86a81d1506b74a9baec7e3d47fb22a3c5fb26bd8ec9e88fe270092a6701f2831aa452b5e092bf1d14af1b1ffd491a187dcdd425b0f91a0bfb2a07c848f404f786e220d4105fd30969d9ee5f048de389337af0dcf65b0d9058e2686c2522025ec36ab95a9c1)))))

private theorem closed0_7 : ClosedState 0 238 (0x2000000000000000000000000c0008004000000000400000000000000001, 0x140000100055d5548040010151004000000000000000) :=
(br 83
(k 8 17 0xbb0e81cb34ca3b5ebb0926d2682019b9969909c8603ab90787ed7fa272fe88636120182c3624f6c241b3765bd9186d8dd8c8d36a10a6124d0181a4d23af041c90901ac6556082cc10a6b4f64104809cc8c3191826bc0123c2e1233359cd0caf2bc24466a9bc7145ea004e4ca0cd545c75aa81e39735e0b5c757a1fac786a416f0351f424d5f05274f50f41a615b97e42ff17fd4ce63703596090251a0250e2d46c2461f024a38d06ab2ce655532c87ebd423743617b2357a37658993084adebe4c026bc04b1b2dec36472b062c819097b2a5cf063503212cb268f74401995858e338437b6b08f1c041410824465f6085565b0b1d263704a1bddd80080d7d2e911a8f40f1927a15ec2d754d5990911983962141f2cd32a18d40a5faf1dd9)
(br 48
(k 8 21 0x1902eca74378ed6e04837357ce97338a743b57809347318eab1fcaa51e0d5f749e85f352081aa1554df52417b6ca2d662faa55f8a720050a0920bdb659c416ca14dcd91ac9a1820acd0def2c3717ce51420a183187fa7a73218dd57648f318395f4280aa942cd8250c8a2a90c6cb3cb015b26ef65481516bfaf49e8996cd32d9a01c7196069671db6135293196b9af499bacc090fec7c822f9041231d6ebee900462e67120a182839838d4bfe0900e9b9a3164d6abe5707a6a5f0f8272f64850d9b2b75aaf81ba3ed0a6a5fcb0dd1684b32f835a3c5dd1d03a41c795)
(br 100
(k 9 18 0x184050f9094c1d558c8d6ab5113d6a428ffab54368a840546a37bb27fe58c3008b253335f32cd4123a04ab54646aa055341086c649e092f08c0fa21096a0ff88d3c74150142aa9278460551a68e8b20b1ff50c6321e8aae28fa65428043504a152f90fe423fc124ff698be4db6f9ac17e57d526b618343066091a9350a4ffcb19e160927978c2058046d222f21e88863d0541a8a8cd4363615323447f9082c0239804493d5f1341c9fe0a30b2c8c3d154e6990706cd4be230af95347f84351b5886039a8b2b95f531186a09136b28929f3b04863e2181cbe231a8a6bd1ab9e293fc268386af7cd6aa1435cb3559647faf88d3c76bc190551adab0e991a9e19c3a370fa349fe23cb08f92a90c093508c6a3a4ff699462f8e8145f378084ff0911b0d7d99bac10a8144c9a8142a9a03e43539b7e42377f8c45302b4c9e29b140a321501f95335d7af8e8f6469ed8a191b0a8dc0a04d982fdaf2f0548d076ccaa230d4d653af27fe580fcb4c33038d433b9048e8d6722f8250a0ea78c607f8660727c8263d32028664f552be9a98922117ed7a1e380def4422aa34c838a26759af807c8ab2cd40ffd78193995d0b5e0081f22942bad4424038f6155101f2a3429b85e851eb393feec17c8f69a0e97b447bcb233446acb8393)
(br 112
(k 8 16 0xf115dd26a806339af13fb29c465006cb9a01cbaf82e354eb998e1095cc47f0c84673af832f1958e0d454668caf802525ef4a19f40e7a24add3a35638ae732f08cbe73288bfe7a07fe63232f8081d3413735225f39bd85f95fe8bee903e6ec03826a46aaf865a30ae2abc8f9c1e824bf525fb00229cd7480e5f4d02abe7b7a1348d1ee93543d735f04e0846650bf78b423a0a49af5235098e3ff0e8bf61fc06e2abe7c6e06abc838e615d91b195e61004e78ea1c19528c3a0318abca359abc2a57906ad163155e62c3d1bf2acab6f2b9548215c3f6078c53f71636dd462075980d560621a198bc5bf4302a41c117f5ea913e8be2f9fcf10ffb181b821508c7b5f2a2f0dcb357a895eae57b08a6aac543c7d3)
(k 9 19 0x351991464de5708d698ddee4d9c0f4dc12c2530f8450647aaa2686d26034f37c717c1ff0d48a6e01312b95bd493e4ebc411a80c0c2367f9ba918e934f0c9b89235af27fb4f14741ed3d54ae2106a67c504a843ac103a064f0380e62c3371ed8a1ff99413532609e3648a29b90409a9c79512b5e4120c1056526c77b3082f3993e4c15612cd782a30c997f663a124ff6980082442f63da7c5532415918c35468a906ac091083b5e0e5ee7e8c41966fc07fab4ce55578aa65840649a672893fc5482999b00c12125945e271502bbe0d49feca2faf144f69901002a36d826bc0751319307f1b18d19644e85401278e9246c8d890d0a45f5907908eddf5f8ce3e28185062a1d27fa66bc6f8d64d3634c721b8e0d456bf1419418b153260559eb327f8025927c1bd81c49ff6796152c89c3611675a2153d892b327f8082a631386c03175e092062f1511a2ae53d80b744f0ce38b2378a6e4622c30a4db44e5fd0a93fc3e390e48ab50fecde755095e124101d8524804824ff9b1197623937b08c54d990446097b0da069d446f64ffafc7126bb1e87e5a65b8d422a687fb008186c8c735e39acd2639a1472bb450744949a79cc27f9e9a827944ff8eaf27f91bd9b8090f956bd422792601373d91c182a03c024da88a819ab00d57264996404068049fed3b5af0c4ca010799cdfaf8b230924ff0db5e232bc2734b950978154cd79ec047407cad48b04919c90a57ba81c026e144313692435164637c7c543)))))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000000000040008004000000800400000000000000001, 0x140000100855d5548040010151004000000000000000) :=
(br 64
(k 9 22 0x63308dc2d8022169bd4d50d04d7a850c0dcd6bc82c6910516ec617c82400b181bbe21ad424012281400ce8d9bd786abc5949ad1636f8d5635e8489768b05e2c66e3041464058cb2c6e2918c4ffc1bf20bdb64636c8240c97e5ec2ff06cc91868bd9846fd0be594e825ec6fd0dfac23d8f7b661df0520919f455abdac00cf6121baf028d48f679c5b8f5220ad91cc3927179a8043e21a45b26c9b2e66a1f7b0c1230537e80b052badc1e919f40744bfe3f817f91e0d1fca19f4651198d23beb50526487b21f014726e3189d651a88d0cfa16ce49d32a64864cdf918495e43d9196d92350a09b63b208f8466ef7521ab2c0b8de1ef6430ae032180d78c6435eb084802416c9b95e076c9384c8798c1b5e4520c5c98d10916ebd4e8dc8c91048b46e0daf0513fa096590c076883f62a95d964e658f8dc0f0baf028d6291b82ccf192dd90b5861e83c34422f0395e16ce2f4b223af15e03b58276447a202968e53a910128d1e37e8159643a13f078809b83436cb7b00b1bb191b9592a10595)
(br 100
(k 9 19 0x2cc23aacd8ca609eeb4dfa11cdfb1e08e91ab9b5088c47e49bf5ac15969309ef60588420969bf40eed542f6be0acb11dd806121441665048cac916af8ca46f65581fc8b794dfa1bf5acb60ace1ec031ea617c0e0937e9f85f3f05cea3305829ec12025ec8c0b50c460a6b8e63a4d9619dad960363886030f003608296b2c5c37eb1c2d7cc91180605638dc864705bd9a98ecd5e97a6e5f07046d53397c0ca299219ce6fd091d0022640c244e2f919653a21d87bc70d6dec74339452c147e88086b6f73968281204b956e0b4300f93a82d0c5e0580d7a0e1ff0288cfc1091f22d00a1a441905838f80a6e01596370f89cb44609f2be1f968586e0e0f82c0317c849a80f5eb2c5f243214ca1f02c3ea25e8be406124c9ec6e0923028064313c861e00f450a16be018dc0a0b351daf)
(br 152
(k 8 18 0x3a121d23b2f8dd950cfa0a1a81e651d2f4862da64390fe50d7a5e8e97f43fb230ac06dc9bc9d48b5858de32a74860f19919f522026090cb41403a18dfa931ed96464f3701246052703057271f848dc0e0b1e9520321814436893816276887ec6898c247b1f9b8081c372fe8430184af919f596850c63523734d03c6e01e861246951b004090094d363f90ca3b67c806651a934763f91d1f)
(k 9 17 0x992f8193452018a5953a26d643b178822f139aaecdc6f0ec023a54dd87241c71f0e556bb090c64319d6424030d914826e17c0c2e1b10ccf5b0742f95f558411fd90c7f208ced84836410c606450d9047f66f5246f607556d103abf361ab441720b46fc5bab0eb1919ca108b89cae0be691c6e0088412271046f0f1e818b739879045c3d399dd5a18c26302c4e0fab1845caa21c7e0820e0b44328740c82d1630ca062f208ffc19238a2160185c4e1abe462f8fd6a7ff9bd92e73ed0824918f37e93a16a743c6e2b9ec462b9e80829048523d60b280f9350be82352db905b365b5d9144617f24461d2d4b4bf2fe1e9fc6a096117304c93517e742d4e83fa1d2d8475fc10fc82e291991da67b0325732914048e2d41e70b5fc0c16c1b6ac9a960c788a0bcd952451ac8be84fb7a812352f8cacd1a9cee5d22e2ecbeca731ac7802394b8647baa168c3d208c1217762f9d85f919a3cbe47010fc93a0118c565f8ff10822ebb118bdfc0123855231a86b1f724b81f3e202d7dfc0f0d0343c70c6c1233e83ab355954be9d1ab04319a8f50cfa6090d4282f63d87e09318e8d416abf4452fd8f437168d555040ee0be81183e402f63d43c74d05))))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000000000040008004000000000400000000000000001, 0x140000100855d5548040010951004001000000000000) :=
(br 146
(br 84
(k 9 18 0x61a3c8f65188620109d94e23d2f45e892303006ca31008b619bd1bd24013d753c45e65188bf689bd6cc207032f4923d14c7a73118cba8175b7fd30ac0e6f00cdf7a2d1726f238f4e6b7a609f2857293f57b52125d43627149bfa619c0d3c8c2d27848a873748789c6223c06de01a3c62561bc1f2d11dc503c5a7ae695c4eaa084721907e47f600d7c3336825a80637fa0d6f4c13c3c72311e99c6da3f5aa01b343683635bc5559180e8b61945388289c23054061b209c5959a76938071441ab27ed49b60ea14d1195b097b00727e83a6f01862030485c548f164c7b01c2a7b0da251ce28b918623d9fcb68f453880c2500c7a2dbd388b8575fe9ec17189d4240e1e1d4aa615b2b9042fd17c6b641369471423ad8475b2314dda573de687e98283d8e7148c74bd95c146d328f4b6a61ec5fd1ce28ea3d91b347a0ba6038e03c150a22c14022fc158a02c9fb13afc174d4d964f335be0a94a2d660cc537b1c2b3951632712a48c653908c0f91d0938aab3d4286282d259412ab42b78ca85cb27e8129e270302c4fcb28b1c2511e28046c9301a146511b141256253984e7f31cfe93534596544617a9457e5f802031d42e2e993c4fcb31af)
(br 68
(k 7 13 0x1246e381e096724c2f2a1d0c50189c0303e50627217b0b8a86d17ec126fd114def60eaf88b06c20a658030bd97147bc70f00304a4457164c3a17f14a41bf4f60a9f63a0918460e8b4170409c943b8a0ea080303c9f14c541234f)
(br 164
(k 6 11 0x19c0c7b2709c76624f0b8f6820189c27af2084f538a003af4195ef64fd09036b38c5ec049e3d83f6351ecc586418a80c9c3f17c523)
(k 9 20 0x4c8f5ca2647b6ae541738124107fc951780ec50b90bb47b4a904249f52d3150951e8753141e8a09942a0aa4802151d25454b18f5d42b8a0a292447a2c8dfa6348a8f14c5058d16d658043d6d7e18c63010de28b6910f0e29104e2858e8c52f80e6cc51bf5a2cb63417b03a51ef146634937e8f6d14c852993d1fe2827150017b6f758785f90d82c6fd1d5b2b556c3ce075168dc518a0ab945fd8b0506759c57b2aaac13815ec6fda39f1c46a273c4728d3d87b01e28dfa3aab051eda86fd05455974a946634ab440f0bc040a32f65a9a80a1ed8ed5d40d58d32157b1dc55b02e1d6302e3d951783a173e37932ea0d58d332f8ac3a6036451e80c9c838a1704a7875148f596c6bd00615897141ef60185ca474038247501c507b45658188d992f0f650051d0f0d8a81e5b1bf4621152ac6a36112ac6319325e3d4ab28c66a1508a3f0a818c6990abd80617291dc525437eb7474f608a9505ad2cb1a092a0122806752b828dfa1482967e29a86eaf8671596642b17a61251b8a06aea0914e28545d3f1c0285412162731412cb1a9843cdb62821629242a9d65878a43a4fd2789c0c0f055be99c5138d8920f3109e190e8198e83558c4158a298baf2303c3d2ddec4a9df57a61385c069b14d8cdfa2a0a4f45b2c0911a820ba452a8b00ad85a46819fc9d3d27e8293f1cc26583a8365bd9a20a107442ec73d1ec3d9ea0c16540740c0081854821d2f688275f0a9e85e950a98e0c14b3a645a79182f3f98846061d07eb6273d0273dd11fc06159522cc65a4fdafc1))))
(br 92
(k 8 16 0x8421a342a391bf71db21241658391d0e52401e28dfa418b1b4ae323610c2b8a0e24b641503e2a340481f159c827b933646fd234529331c066fd209ba413d8e2416cb183ff43c5470dfad920b2d060e1ded97bc71ec0725c5418d8f6d9198e20e1c53e9207228dd78c54503e454dc09fb6f5e8d4982f15124f6860cabc6d3b8a416c8c7d9628547431474723610b1c54120122a1b37e29050c5c0193f46a47208c71bf5ec352087f38a43418af5e366081f22a6e1e0926ef6091160f091bd78454980c55b20186c6a4186c9af6d94706c8e42afc527)
(br 84
(k 9 18 0x2f8b707cdebc420cba141e3a09cfc1d1f9b83e312488435248845f2388ac6a2f5ac6a4e1d53409158be47c6e7e078849271252246e711f8381e07fc760f6ab897c7766bc5fd03c1962f66af61212389c2845526f5578eaec2b22aec6a3947370dc4e3906c57c291db23a920e8e4847c850f94c1bb1d488505ec0d88fd0704fee06ce6a73c076738ec8423923bd82d1bb37664e0c2fec541ff4d80f9354bd766e0b8dc07cec9157657884740c6310a8e073741364823f83fe07419babc2ffbd4546c1b81dac0d9b87fc2e1fda0c239b895edc42157867578a9f81b4910dd9381fa68650a3e138a25cfc3a7b1ca6c26e5a144d03e43f039adc46638ddec80c1aec80cbc42875ec0e151b00f9532bcf7123db8aecec7b288cc5138b5b3d14dc1b94f64123b310ccbb0e81a842e04a6e6a5f2285c12e20c85c6e7b19837f1508ec3f2d60a26bed2ca4c66f73650e78788928b3da60fc9a9147c3da6c2aa1006f6b66e09c5c7)
(k 8 14 0x373b0249c82598bec15098b8e06cb13994827e19d5f8a0919c5c039eccf8b42c124c932f039b86509c79531cfa0f5364c5e115a67603f2c1c757a4a140c0791c42c2820da4c21638dc0d5f8a3a0bce285cb05c5e17fca50a0fb1f2d225a2341237154d00f9208cde72f8fe0cb44d3d11c5f1b1e85a16878f4ca07c93fc825e72038549a06cd72c1b1aadc3257af968b6af3881e57f8e4e38e0fc3c7207c84979282163e59cedd319685add02d5ea4f143fecb1bf79d824ff31d2665872376f2fbd825ba6327edd83d9be591c2d10a1433e71d0a4710fb9581b054761b4d37135962e0e02aaae70fbd86e2f38e284ff17c98e24903886bcd44d1c45a3d8d40f2d578559f24dc70d4843fdc2818a9171664d4287abc0c03415f1dd9))))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000001010000040008004010000000000000000000000001, 0x140000100055d5548040000000400000000000000000) :=
(br 162
(k 7 15 0x63f450f84de65399c3e7a7998c9e17eb2833a7102661f17ea8ce42669cb60379902b5019e829718ca057744ca0228a0403ec64b602651b01c4b2eb3802673d32426366507ba2730a1440fb36b0e9c2c03817c7a207ab4b6ca6a81c729e0182c726556958483ef703eb6228f4ac14810f9d52e51158959c6e4b0940e9e3f15)
(br 142
(k 8 16 0xea30c7fa17d8722d3285dbc0ccca3c527b09970384f3d8485f79e1ccde0f9d452132e104532e6d0beceb9f465088d6403d1d0ade090394283209d441428257457f83c821d4fa32fd8eb37250a894a91049d407b1c3e5a17d9499e7a3a8182e9c85f73275066492d0285f65237ad4f447124666da7a283c0a06323880e6381d953df4472481cb90ff49275c704a8ad87e769bc1d070fa8a650d8747a1f2081d3c6f51ae88d841f3d84aa882293d97249758a4ea7b1d471332792cb9d6895192403a48e42fb38818ccf6aa639da0713e56caa7b516b)
(br 92
(br 158
(k 7 12 0x890c92804f41e02a081902a0807410cc6744cb562491e5c0659d46630043c7e5a6503c0a971d032b546ab0983d33b1807ba02cce82ad4fa5d742113612db58162f43a5d0999d8c0c017b09)
(k 9 20 0x1782e7b0580a1705b0908baa511c9c2e09971241201079842e0bcf19d4a0b3da8867078182e7a31a09ecdd02c1feba03ec4c2881f69779cdc58c873509091c160b89f744705ae8c65d23cd824ac21039bc252702609bf7b04d3603289ec3c21008b8c6f32e88f361335824aeb4032e59ef6411494e6b398a43d1490574262e17c94a24e1586482512485c08de8100e128b83d02422640818f40981482129b5020ff105ac5e5c0f028fc511283fc3d108fdaca4990244fcf1c6b3084103b39ecd74e1ec640e0c9d59c673a8a5741658dec8302ad0117ef6813a8a42c208a48ac6f350b747a0a484be149eae93e880107894a4123381816736f1f82507fa0c6b81569e807c83c0c836f04a522f1fe5cd74033989c7a260ce0ff4d808240105906055a13d109c8e25f747a9100c5f4e8133017029b17d9ca580fb5f852b2ad051add32c8ce0bd105fe47d9b46d1cb0806d32c9b71e64333ac883fcc74882b070bff6c23ec3d8e17144ac25ad6c1c86c5ce20e5d60717002912515814320bc5c0242826632471408fd2c4a2fd099482901058520a0cf32133314b59e87e19a5c6416908e41e1f8382c125606358241288f5a00d5f7029b6379e4bd8e80a1d205ec2d05bcf74070599cad4ff9b095a7b3396c240b0253fe605c701c4e4705a5b287b2d09a29208827b5f5e98e325a6f024ce6f03b280e039ec84410bc4c0e363a2e2fc2e5a67274f))
(br 125
(k 7 15 0x284e4072579867128cbcc5e4d650a823e43c3e252d209f80e019091c743f142912098cb4923b4601ce42a1d0b42a1944c82726d0bcea7e2e0b81807171db39221923884ce1e11c75c4671c83e2612078064124a28063a3d5519c4a21274b)
(br 158
(k 7 16 0x18420b0e48a30184d8574fa1504a052d3390a7204f9051301c92390f818e81d249e9f5cc0799c723f033ea29420b00a080c887744e0541419f403fc053389dbfa0e850589837fa85053e833e84c663e032cb08e603ca60b131d2287c249f154b)
(br 192
(k 9 19 0x639221d8107c7a032c8fc12830fe0472960507c121d4524125006a67302055d17e3223e7842c723afc0e20b792849212ac643c17810321f5f8289c12a2199bcb2090845f6722605d2c17391f8ea391fb58330fa5b25ca29028fc121d80c0a1350a261f0183fdde04c66810f9152dce92091d0140281fe7d4b17f825940e89bbc12738e097a72d0bec4d937f5a09964170c8060425018047e006b50240aca58ba37d9f4b20a04ccce71c76a9f1c4b63c083a20815745dac1669d8efc195cb1c8e0737afcb2c2ef910496050a4c92502ae97e064ce9c3d5391d02028cf3859c73080e853b0484a4e9626063998994e3c8296ab3914d7e1b5447e7392d38f93e4028fc723e82ff74b04c820fe8994140ba943e0e104bb5a563a2ff23cab5285f6c77f4f363252c0abf34c28a5814a523ecda050f8f1312c7ca50f975f414898248e8144dcabf1249f24b814a23907fd68fa391fc7049253244933070bc7907b61f1cb582889f3ce7ed309a0cba39095b)
(br 212
(k 8 14 0x7238260ff416238f4165aba0a11c74563f79904253383e914f9bec251e944cf1e33ae81d073799c4d2cad3e89a1d52ae828bfc508a4f6c69f00629470ac2d744703807f83b1898bafb7e2f8ac96dd7994a25799ed7e8100c158183d6a2e3c05be8e65f31a7d1e03bed68096b54bbb1e5693e51696ba2fd0e48e0995a07e63d74f60a5b0db9eed14a0ade02fba2700415b64bee02d58bfc4b0280ff52a48e403ec32660fad27cb091e22ed51efa4b15)
(k 9 17 0x9074c609a7a12080e48bccb43b021bc56072d6881087d381261f3209c803212387613760f4320e2b048e8981d613596a1cc3acff5d633e83d6f2c80e592e91d8cfb4e0a4b41b5d0bf33730d80e2f148ea383e20e481cac32018a829689942a4a0a8c82a2b2881714a978ca215210a406feb684142be5ad161bec0ff61007b63d1071eb41d208a41f4ff83247610820e03428258f5b4219c3b1cc1819d452478e53ff02016d68b57c87c01f692562145a3fc12612647a27c82441c7ad0827514a2c9403459c841251ca7fdb6199ad1697678102ae88e6f048ad02210ac8e396e94ecebe03eccec7128c88e2b40881a7670432e4a019cc823311c27c8af1c135a81192f0ac051590a0401c091d7c04f191fe8129d026703191d00e4a031c84a19308b2610ed46b415b635b39e89a581d1289c12263f48854338fc0cfa0ac42ce19298ff6c254ff9b63f294b04a523b0a2d61e2b0ac4297670ac5c149728a95b633a95b6074711c12566d8c8f8079929d4a5907ab47ee30312c5e7d29c2b972c9ac3e267196442060a01d9c4201298fc972501f2011287ed8561332825d47fa14b1e594b2b407f8dfe97328cfb1527c83fd590504f942a04259705c0e0f330489832063a03f6973a82a88fd24198552c196d8ac3e0b0422ff6b3095a535a87c541409488147a7e2fb0b21f34c3edb2cd3ae8062c9944c23d381ff922899db67a961652f9c2e80c6fbc99114e961f09395b))))))))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000001011000040008004000000000000000000000000001, 0x140000100055d5548050000000400000000000000000) :=
(br 106
(k 7 15 0x1ac146b14858c4ea1746e2ac903e722d8fe07d6ae8e8992e03d3a390fda09d48d4a320a8fcda511ba943e9e092290b1893ceafeb20062e29016ecb614865e7335a0641e51ad07fad60b9c898230500fd7f2fd9b5054a4207fa39590c472ef28854075a560e44b1d130e4ea0314918467e150d1d4a63a84e8cda290a3bf1ff44c053793c1e462bad8b)
(br 117
(k 7 16 0x14c3e963cc3d79839bcca519589a752209a5a4bb541054082fccbf9185a0200fb2ddc928170383e9c844707e784a560381d3d2040e0fb2505cac9e76104624a470126cb66e66408141348a58568350516461fd2a8220b289a049907efcf8c1e3703)
(k 9 21 0x7a732d0f4e696769d0fae8031992a1701aea5b9cfa23ff8c6f174067a922384a29d46b20d0fa59e99e1f4aa2dc6497314a0e033e8bd32365a9d134063d3a4ad711799a1d593fcb28285d0b3e86c5d3987c36158a474ec02838adc5440da6c33491d05a3601c943aca19050f0348383c065a9d0ad7a963192e3d0196d68343e96b966f242c806cdaf9ccb45e692b52ed437a74d76a1e864ec2d03b892a84036d414051d8ff492a1510843205203b5210c96878986907100fba5c0928e2032b564d2002be514b31c08ea7575040fa59416992f24590f83d4aba0fec64bc91d3282b7543220e92cba41370964a04c0f95e94d224a760315aa745ae8347f1fd44062cf18ff46180d74d206ab4b40fb19a482827cae81fa1d8de3b51095b69d163e148ec3ab4a6c764a26da496490541136590fda80fb50a093cfc14969d49e330f03e290520a84ba4f0c9bc4f07e9b8a81e513f814ea4081fec0a58056689a04b47a89a047e370da25814b65105ba81148a8390271278151439c0e2615251252e252104a7a473a83f61fcf0264b0a9284a1e47ad26e04cc249644c130a99413148e9d81a6d28b88056d031a604afcc171987a2a2ca2c178567cb2fe3d30c62a51582c2e17e948cf0790862a20fe3fd128b959e615859e667a5c845e9d041a5a05834331e9fc744d34b28552471bce641583442cd32969c66d2ea2dda59496308a0a06a09f83c0c1896544da0f02924ea330105c0f2296c4b81330fc1e252900496ca9d7100c2fd2d807d9850466198ff42fd24d381296a66fd6425c9432379a54e332d416b3723)))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000001010000040008004000100000000000000000000001, 0x140010100055d5548050000000400000000000000000) :=
(br 142
(k 8 13 0xcfe128040647a701d74c212803a76d8c87a03238e8734e8bc6c060ff9918c128d358a26ba704f96b1869da504cf618b64b84a23ece706b69b63a70c4240a4269c0d824090fa75b510243f4e8940306a10c61b00824a34e3feb493dadec194b92e37d964a37e6b4d8251862f1912ba91a06144da5969290198302a3cbdf9841fa2a004b66b4dbd8065fa0c125b7b02bc97e1b04ae97e5d4155)
(br 188
(k 8 15 0x1365d2591b0646a954612449120e2965c846ff8584e71028251b8626c143d8592c06120fb650929705418a40d0283f9518bfd542f05c1303fd25460a06c180537fcd80b17d8cd2f6c3497414a58cc3f6ca20d09014ba0ac2c0a09a584c6b68ce02ef2ea09149a60c2f4e98ce20d0640d0cc68e425ec14a742ad263054d80ff04a580a15b5010ff23883f70601cbf8bd35a5ec058041e078bce5ee0c25864b4dad4fc173f8213f099860c00c0fb17a480601293ac3e0c55ca05c16da5f8a55a330280ae8198a404caad831b40fb134b59)
(br 144
(k 7 15 0x4d5e807e94864db9b6900415334033eb28d6d8645681fa159f9b63052b2db568521903138033486c4e2a630a4b90c85452033f02718326caaa7468d20084e06ac40cf9920b9b0c936ddb5736022fd63412fccfb2380ad0206c31286e6e9eafcc0301474521a1281fe630bc2a7113cfbcdac15ff4f1aad02955212882c1a199f09)
(br 96
(k 8 14 0xbf5689c0b007edf926d41496174aa6dbf07ab4041583402a23f07939480200935ccca068d8020b0b8257e05290fdfdd403f4d2adb501fe29270cc3306119752aa04520ff8356809e81e5699c920f830280f3683fc3269244c63c93516296d0140d2e4420fd8be302f722b2cc6dfda80783fd1b06960ad2e07d6865766c0c6d058098d078180f01b69949c7946824ad614d98898ea051482b0594b680abfe33380a013c9d40609cd879020c83c1fa6b8bab)
(br 104
(k 8 14 0xc29f0253ef25d2342c04868290d614d8528d71b0c1d0210bcc5610849442c4d2c8c606029c41a093a8583ed940d0344a2f1b2c934128a43405129ff3c562e052c2423d0242f4e2b068586fd9242fb1ff48467468a4345606058355406c6c0b68672d034c24c92c716347db2a74334b904fe4b3992e6106885953ada3193407b693415e49c06944513fd3af84aa504a17d8969d415286939022e9b9738ca225409c40b33895024a8b836ec0345f6160733a05b41725c3452812b22c922905a9441528693908422505c9247274f31)
(k 9 19 0x1b497a703f40e2c7a00d1a2d0d4111c2d3341fe7fa70fc2d0e81868189b67452f517c584247595d01da25e80732c9ad13e5a4032c9045920809fcd2019fc2d69a707eda8953a8a58c0134c7b4eba69194367c20a9407fa869c0fd2acc87f2e70c418bf8f69caa07e5bca092f94eba55c9738367c3f93a3d16cccfda831b93999467528feba17250fc0e8d0fdd53e1a0e994658c9d1c8cc26e88b45c8698b5a9c0bdc9bc8eb215ad6090696b9e7c7ff69612856a69104696d2f4026524ba868ad9f004188047b3e0303feb4298b995d1742ed69495a8201fada692eed80b038aca62c0b0d2fd5a67064e2ba0097a3a2d416d81b1cd80e5d85fa3d368247233a947a290dae66514bf9bd84840bf4724297470524205a3e787e01fec607a735824ac6155ab01cca0105cba04a9cc5fc1931ba96a990096a993101fa459640fd26da802076dcd98436df81c358c631bec9ad206f219d74da3311a3252338ce66651f8a4f4166185c346d93ad6d20d1958c6306bc974670ef98023f410a706969e432cea31ccd8414591c0219671ca580d2080c68186d0d1688402034940d2ca88030d0bc6a08828d1c9e5248d1f804390305c5938ea7f1165d0d2904aba9a018f4740112c923a9d41124ce510b7181))))))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000001010000040008004000000000000000000000000001, 0x140010100055d5548050100000400000000000000000) :=
(br 104
(k 9 18 0x1e681208ba15a0d1a4ac67909c3e2a1ca040d251d04b1a9b408ba815f00c3e812b6703416090a8124a8e43bce07894731b421cc09e54c033ea34f234a54240a02924f22501506de2a8940503ec7225139080a2507331e6321324d018ca08289634050143ea612c2158e40581de6ce067146c0b284d39c791cd61345e393ca5594328bc15cc242a09f25946b28de5513e51a4d2c8051d03410f81f6ea352a07b3b2a14677309025e5846b0aa3c7609075c4e60680c4e07ed86ce128f8de16c22780f4b93d04e40a048321ee6150e50a7a01c14e2411387c94250ac6806050486ff1eb880f12a7fc728d850090aad4dfe8f1e83b984b4ab6a6ba068e4066738a34039282dc6171c80d4c33a34139bfcfaafd4165814b0ce3dcd00d1a0742f959519cd1ab69646a6e647b40876ce0f0f8210540838ba3b4080c1f1a40938ce2399e5cce9c2507883209e4f6ce0603867814b50afcec258d152642a810d074334b45e470536c3e37da34aaba7972ad99c244701c161fcf5c81e0b01fd1792dbc0e06270490a342581c120a1ed0453b68d0d02c2e250f80a1a0fb399f1abac2da049840d19e040756b0867810b4ba03616fcaf87523848cc04868cc093961408946d40959031b2e3484fd6685a07068ff42fb630a8152b0399c060b28c0802a0c5cf666068382e121245c16bac242038259b4692e1fa7614f31)
(br 88
(k 8 17 0x23d052c7e2a73a7c831068d034f9fe9c822a209ec05a78f690653276bd99c25ccb9d0a1d6927868963fcb94f6f206d1a9479039841f90a905320d05ee655a3405610157f5a0d15a11ff5baba01a764a4d7199c324100e2d29718649a250fd9c1f81a441ff73a7c4aa13c97505a41514d44d620817b7c605cec4e0d009281a8b0ed161900edb3a58523305cce0b3db88527b3b3f87b69258f7c60cb3818e85ddb1b6f67f01d39c7167233c051e0683fedd2e9e504fa1fe41fa8b04a17cc79f5ec349e504339d80eb51656bea584ac920b6d1607e9ffc67598d81)
(br 140
(k 8 13 0x9d729a29134fcce0c9348a1b12edb481a3f4b032022736c968b7906c684a7602c32d20d05c031a3ca852a5f269f8320b1384a0b3f0041b1a3b8919cda0d3c82c3781da452511f808ec75041e9fc9c76010fe008845c56152f410fe4e3b00a581a52208bc22c1c566f4100c64b45d80c680b6d188ec85711043203014b672140180c89c8104e2036733148082c01d052c06393b1d5d)
(br 76
(k 9 16 0xaa191080426b78ac62228f49ae2fe9d3ac5f0c97816013d750ad5a2381e6ce200e01731d4ead8f8cd3e91d3a9545378181f5694cc6fe0b6668452120eaa67d3d078da0fc81c6323878180d5303ec6efe1f0ec5e03034069b6d66cb6f23c894c65b7f220f83eb6172a83453319f56a22cb36ae5030b65647128f978a66d1566c1f904f90c60e0b59531fc75149d80e0c12048fada583e0b414cf6a0fa5b483ffa6ca6ab0685a06a28ec3a3fbcda8280b998252e1fa76131014191f0ab6a1f00a6f5b2a8859c2cda86617d9d4d2b61e06014974e55042de19c644266635b3d1541e154325a3a522aa7d173629d436a9b0c95504040511e01733e80f5b1b1d80209248f97853051a60a6700ad896c20d030ce026d19d8c3197be9e800e99e834f203834b253005868506345f948243c81fe6bb54130c194de78eb7223cb82419064048e082a629192c93e84179bbfa73715)
(k 8 14 0x2a87262030bf2551b0329763748323f090f71080a5c6fa2379201c6c72030041a071f929a2688d85eca0321114d17b3445f764b19690630c838046e3fc91d411327d2b5a40134c791a0bea8ca4b178e868c6d607848ee456c8f4f81c25818ec64660063a6e3641938373f0792c24370d80e34753f86e5a5f8e80fd9ec6402819fd1e5c651681619030b5fc3a4202825068d11b4e1fd0bf6339ed1b4e677209e6e5f4aa0ab4fe07ed871247cf690fc1fa0a0d548347048820907407b64b21104131af2068a22fd8f206018d00137f92a547e1fb6d2a06d23b36d6a0063c7e01ac91e4b1fc525b6a0645b4e1b1f693e828062d178320a95095b15)))))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000000001000000040008004040000000000000000000000001, 0x140100100055d5548000000000400000000000000000) :=
(br 100
(k 9 18 0x15d660e86d4c9b1f08ed7994785372270e8547d731f54636769cc42610abaad8325b1087c6f1380d1c5d7b8ba7d45688587a7d1b1d57ddc1f4422a0707f8decb1f00e330a915f4425f1b06c3d89054becb1ff5f41e0a82febea653f963eef5e2eb9d961753d9c1f072735d2f5dcdd1c4f0de5d1f338bfc1bde99e34542903e4b6020c45c5b0115c32eb27c590c9816a5148df863683db31f8586ddc4b0a9f40740cfa16bab3020da643fd07fafa45a78920b0090205658331b83c3f66b5b77084ee2e91ef47d29af5245eaeb2c5fa9e390302c0b0301ede1b81bb83b034f7504a1939258361717596069e24c3fd2d864bd4f45039bddc7c0b0a87c1f5b1d427ce581c0ca48d8e53cf4931263255108180a2040a2f94595526921f25ab80ff2495dd417f42c0f0383257678f4fa0717ea58069324e64ea554915c7ddf0f1c0e948157d1e8528a5f77016e302a2a2445115247a6f1f124429f5e0f4ba3f8e2b87a2953810075b3700c984e1b04e8d295d2799a1b639d84e0263bb4de290f7551)
(br 140
(k 6 10 0xb0681c33f701d0a5d452940d099385cb2062eb88ec3b8342fee459114a1607207da2905cbcec3b715f)
(br 156
(k 9 19 0x17437af4721cd7c8e96b513488541b22874259cc4c7f6002923a451b856e4170d06ce617c836450be41b0afba4baae80f133fbbc1a37513042fd9fd74132c8348e962d4fa130691cbe96dfd02c1e0b8dcca92ea04c3ce5dc3316d64c27f1aab207d89b487f1741aa71e3fc380fe804e22e0744c5e1e179fcc5645d37d70513cba3909206011d8ffa248dc1f64f6f1dc4a3aad41b3a82984762615174720e6196dbc6d1da7998ee0328c945d191445d77ad0754b0e498a93d147c49a1d741fe8a8031fe88e1b21c323e310742c4c21128670ce2008682805775793cde2c771764c8c3b836642bd3d873229a5834119740a3729cca4a4c720626c145d29a4cdc16fe1b81a7f913c8c167a0a9449e3e1645f201e8fd6583b3292bd164dfd5f330620b7ac582ead57ac9581c9924af48c4c17a28342661998765611a4cd20d15a58465693ca61f09ac83b4f61999960d2b4975f3)
(k 9 20 0x2b5d3485c2382c6c031c92d742a07452ba0a574a245177ac76020acf28d43aeb69942a03ccc4e1deb4543e008430f90044269668cc5f2a70aae81e078ed9c151f4b5904c6d0f80c8e4bc523e138907cad740d4c8be26152ea846ff2cab46b508547d2c0f958066f6c05b8804aa0061e0b0f8be45fa15166072b12d391ab90e8ec02750d530514cee6b13fe4d1c91a1917c95546165ae3e275c8bf47f0fb5dad4e295d0745214acc39b88d6c069385c5b06d3a946d3a8a43c4786988165b069b42e834042e42064cc521e1ba8dd41fe0054aba5b128068d3a868b60dcf5320d962e90e063ba30f25f0db2865553aa341ea67585d0b2cc6b680d834030e8a57e9d74c41446a981a8d034b28d5d00e1a2553a70ff98982a1f1bd788c13c3ad4fa2926d4c129d832b905138761f07c9eb402c14c42ecb87068981e31058348c6eaf8b611bc8517c81c768315c62530b81c3e0d0340706a2c3e6277e601ad4d671008030742804dc371d87c020d8baf93))))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000001000100040008004010000000000000000000000001, 0x148500100055d5548040000000400000000000000000) :=
(br 174
(k 7 13 0x2dcf63a97c4f32c1118142c84996d779ccb0407c87c0be7609f814b4ca0581e5b0ac2c0e0a1f00742f28247cb204b2cb40b79b2827024fb1617f9640a5a11b2cc9c89812213289d3c9b2d8040b4489cfc0f4f15)
(k 9 19 0x39270187810dbbac3c0b09dd61e055515c1607f5b5ae584198a4461d388589630b1ddf2039d7340663b58392b8275cf64b1d06c0fe99eb9a7616df987ac8029c4525ad721658b70525874126f1c40a462c9ad3656160fa5a0a1093a6ca55b8d87c58db19838592b3ab3c2c0b02b1c251b0387c480dbcdadf41203dae121fca5b040b0382506250ee58f8cb610b72d659392416468509c1613b983b0abe2c83fadb32a14ac1d0e55fe230583ec70f4484988c28b2d8dc3e3986cbe0322bea4441a7cb5a3ae0a5323d8317c9a05134f8be738060daeca20dac12cb09e89186707f864ae0f0168987a1484021944c1c2a4e41a24891302732891487f45b910b27c8a1393f12458f638ea2afa2d9b827488482b0f4f838b6150b16e140487f514023e960f8122109c02891b87c543fa7e00a26910f0f67a0781446265b26858dcf36b92c0965a6a7c7c75dc078f8dc215f43cf62a118d87d449b86ce23b09e39127103ac72bcc9c43f7d419b8380f92105719b087867164e1186c2d32884bc2b9383c3e06178a84852576387e47f95d8e9b658a9ba2363885941f39314f021308993f6c2789c328a71370ac4eef1b813221e139af8c02fd13db1b83b1c9e0f8909c0ac849c4c1fd33c58665710824ce2709c6b614d89988db35b0a2c041c92cc24f758380bc74ca962603093053e3f1b8745409011f93))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000001000000040008004010000000000000000000000001, 0x148501100055f5548040000000400000000000000000) :=
(br 144
(k 8 15 0xd164994240fc92eab38d666f1590882be0bfe2fce8a5c17ff443fb1f4223050042e1f04e47b54334f420a029182b66ce11856815f00a27d10f87f4fc49f69542f5ba699412154150a0b0491c7e05e887f4dc61499543e11855ee8514878dc852b27c2449a07b40b0785c84cb0abdd3413863a2a8be6f1bc6c848e0b005a7612a8208b8290872d70361e2723091840a276b23ed8233ad38243183fd5bd394eb7cf210af5c3cd60bf227189091d8564051f13)
(br 174
(k 9 19 0x9174491216c21482e2cb20bd3fba59656885e915b9864c5b0af16d129d381c6f07c4eb9470088fb14acc76175287c2c010ad8217a20f82b5b0f108b6e359e88bf4aaba2b8aecad10b4ee5d0830b96908040eaed12dd1e9cb6174b4a528c1e7d5d688bed55840b01ebb71858bec0996d12161b0b8041301fae2fb550ac1c5b212d6b05015662319a8f960b0c8a2b91f20083e48c7603c0b166108d1c174085a148915954244c23ecae6f39a143c0544a042c6f1b0ae0a022777003039585607fa955c142e476ba0ab64489c2f268117e857665ace028761f9f2083d2337d9661d82a0664018f4760a234995c1d99a4c3e1bec0f2483a23781d42233e817660d76b8341118286ff6daccfaba19c3e32552b884de850900c466f1da1402f38f966230b041dbe779814e62331d13cc460642401f20ff09a14f9042d42f9b5cfbce05651339103ce2383f21048417425b2d42d5ecfb4cb66988a1b17db1ae828a9961505e2c1197cb57a0a2f48c2a8b935b9e62f093f)
(br 164
(k 8 17 0x378748a4bbd2149c4600c648e07ca944e7208c840e5f0f085d1373584272539104e7a8b8100d22b71394c3e0f9f4e407a956e3e751963e75191e955227d3707c1f9488dc46b3675b0a4291f5ba44820b8ac659123138c26b658ac8a0722c3c07228f82e0b8779c5e12273f11c0e9b1fb1c1201cde2ff0641fd8304f381f19acd8e2fd0e68e17659d4aa1ffad83fa1784de80e232388ea55b04938ae0487f44b118cc5d0fed996e44dc371985e8e210086f471087f59ddc5708604091f0123d2b2a87c0be41c42094b3293856470f8421fd6198856158b83207cb5c7c0acb41c721f270f0392388584018391e0c36a25842403ee5d124b9c82eda6b2df3ed88cbfb30842e3159a6c25c9c5fa17238b6713)
(br 142
(k 7 13 0x1e894aa3e26ab83bb325ba876520a4292d50cc816ea1487954557d5b0a52c96948a16b97873253d6592f223e7d01d54ea5c8cd6e0f8c95567878e1541fd1b2d8062f1bc5afa8e0b59e5ba72d5221f3eae9ac2a309ad542c0fe81f0929d664b32919d4640703fa6f3aa0892750355c777)
(br 83
(k 9 21 0x270d9bc061080c5291c709d22cad105be71f024a7136180e911923e38e8c71f2f88dd60bba83c07d96d661602db4595c8781337c7d998e153298e375aae2b8643a154711c11f616a65923c791e238a87f4262cc2dac6d2e45f1cacbb718045b0f0d801e30786c26416be9830998b45c521844c521fd28b1794a5723939225b0b21047f90d18164703528f48364b585427d91f42236ba0a4413e5de610b0be3aa9ae15258c2495514942d783105060fe84c1d5d2305c1601a84ea32be01a38161958e16153987f5b6471695cf86f13d3817360b87cd6b65512dee6f0f96c2b2ab1c5cf738d7fa165f2d056550f8189cde19d17d0502c02192b8541fd2d9ae23114474222c8c0fd87f42aae2b02c1fd55c73f01c61ac90516160af44964f020cc160a131aeb64700b21050aeaa468b09ecc4c0b0bc09680b87c241f04858bc42b2938bff5e8144784d9c589801330bc091e150c8e626817d4b67)
(br 104
(br 147
(k 7 11 0x4b028f8039d92fd63a87d6f6c2b884160aaac21076c415c82856552b8843c27c8eb580b07aa918eb1085d36960c9182f721182e062c13e43c2e31296fc573a9cc3a8592e4e0f238bb3)
(br 157
(k 8 16 0x6b96c4e03e885c6f01d8e470fb98b2360ad4c52590fe7842ae0e65a0e378c82f441437968bc570bec2b999781dcc1681e5bcce4191ae2f33571580f8481464423302466d702ab842d72b3902fc133158424e1737928d739f36508416250255c5c85c2987eb4b7ce12051908436f7424d61f65ad958b619238843594c568b2c9982af8e852998a484be0a4295b094d814ac27592b85b67d38c9184215c3e122516ee8425f6b9380ca996c925710b087c159615d1fe0289c0ec2590591aa8aa04ada9c4a238295cb23b4b20537ab96d5a399c5b65233213dc12231cccacb8b27b3)
(k 9 20 0xc9bc565708fb210435a2fd050560d9957e0525533f72f8ec9f20a328e4395b07f6ccde2ea5e385aa55385fa4938d7e720ea609266b93785a320b415963955c7049c639073a84ae325d86b971b28e433748464a0ce9cae723a42c2204824931cca57253691824371601d6e42097588e812abae946511c143b57e720e8512a98896b04ac8530296812058365c59582e057502321050154eca095727105362b9029a270bfc8c0304e971622dae3d2b409bcaaa619abfecc534291cde21e3056332fb46cc3b2daa8aad638d5584b710bac4610b1caf67160a161c86badc5ffe70bedf4144d96cba0ba21d7dc5615ccfb7b80cb4720e094b07233c60be5cac71282d4b0504b281c8fa5ad76b04a5aa80ec7124bad1056d05fe73fb827c872252d4b2e8ad0596091d1f02e42470f82d7e51857a3368941497018852c1cbe10b5d0a1245a5d8e0b2ca948ca5b905c252b2951c3e0f85c560997ad0462e3b1591d862b82896cc5391b1c76078131)))
(k 8 16 0x2dc020ba757016c2aa07046ae251855484678f82c3d555983e5519064a744190163206470aa46532281d5c450c91caa3e291d2644f94b094490580c740f2aa5c0f048054511824b55ceb678e63884b237a5966593d0c44eae290832302d64eb53033e9c846972b8539099876eab217678101fa7a14598d8e18c089b0559b3819a12f807663d2adab5c54598bfcaad31f584550089c198f0ac2a084aa4f1fb663b6d842b0098c9a0845c16922982c3c331783c552ff42c640c0b00c7a2aea7183cde0cb0857b66b1281642520a15b1caa0160107f8bfc0cea29811d452120e42c0b159022b1199c0ccc058a88dd4378782ca5640ac3caa396b80e9eb5d42751908a17fbdd065e1e2594cc81e2b03a8caafa15051f5b)))))))

private theorem closed0_17 : ClosedState 0 238 (0x200000000000000001040000040008004000000000000000000000000001, 0x140100100055d5548050000000400000000000000000) :=
(br 178
(k 8 16 0x57d71f46e03871485be182c3e6621c5436cf4e5f94c32c2214ce16104ce173a1501fd5c8553ace4e824e4310dbcc144a2b812722502c3b08981ff315c721738abc0fb3a7586710f30ce23387a08ec4c6eb59324c1b064ba10864bb9693175f82c4c03f40605e1944263c9860661949ffefc144ebd5a2260102f9803048142e264b411130e1903f4a743a8904dc2b24932417a9a7ce6c8c4b85d5c52131d876174b817c307f42666ce3dc044e7e31944ee132315c32af0ee0fc8080c0e2e0083b571585d04c4971fabc8f971f381)
(br 140
(k 5 10 0x1380107fcfddc7603151184c3b0ba74e22b05c62ce235d)
(br 152
(k 7 15 0x6d8b7db23052c80201c034e870509c7e13048e64c7c2702a091f938905b2c84c54e296393db5c41afcfadb0f8aa441f05bc84c460a2e4b6590993c8c3e12661721259bf310cc19c48c4a213230ec0607098f82cb205f3)
(br 104
(k 9 19 0x712ffd92410a8921b019042c620f23339822b8c45f6bf3950846151cae8b77103e4da572e8ba72671265d39046aeb74b08fb6708c6f2c176d0f0e41e3b23834c584652eadd825b9748c3d3c96e4606424baa143b685afc3c9bfc79609742465259e411b29b6256e3b0656e212b8ed042c329e52c070488d043c0d2b98b082812a102472a138c983b931c86d421dadc4a714102e96390961054122fd8e2969d1c89574873c828f8175c83c525d230fec07248856e084e2dab723878299e851d8942a3e03c0c4a1c9d96e552b80e473c88c3c620a1f0ae0a1fcf054ba01c843c621f0961096fd649302846171881e31cb3c942413eb04120ac2049740bece64c0a3e59f30b67630a74f2275742eb0afde67937f8ba125ba0acc2c614b9887c14072743204ad8aac21606824ad61310247ce526064baaa252b93c3c83b0c1601974e44ab6930f53)
(br 112
(k 9 18 0x15d64870fe945aeef06b6c71a24a26edb19106db632900cf6b520c9aee591ca085e7d0fae4598ba24661f38c675a37190dc4e0a8f972876b88ce27a034d1cc5619288343d04eb9d87106e463d9d51295d032ce172e43199ee51cfaa17b2a829211b924910a89c1e8e50848a22b2392207d38bfa8f1ec1f9039fc7f64b1507f2d70911dae0a8dc3c9246f22a86629239b6b456bf1baeac850b1bda1c171dab4962a5f8dd42123f81c96375f8c6c15fb5d0e155691bc83775018a4b22b05eb5776c2b28c777ead01868e2650d84e1cc64aa0382c5e2b18c32062fd06aebc80b1983e3cb2379130c4e0165e322b06bc9dcba29090641a0681c664917034925d2b0acda33048ba0319a487a76162e93fe4fd878a86e0b15a8a98d73e807041206e3d83776b9fcd70943bc9ae158653a1e15a74a47914a585212ba0788e073288ecf0f244ee774e2a3eb62e42f1e07954764706bc9f40b908fc4191cdf1e093eada240b1cae44e190b86d080b0d438a41896e892bce86a0ab48c230448aad45fa8223553c8cd2123824462a8dd9e4711bcadac8c920b6c856a3f29c64aa138642e1a034ae37412311e53cd0488e5529bc83446b61fd0841a1903c32ae248da530f0544632064389d4a9bddc074e2d955e5e6fa06864163708e8cf4ad1ebccfa4b295d61)
(k 8 20 0x688e6919d4e512bc380fbef37932c8931b8496449bca752a0648eb6410b198c4930f02a5e64bc4c6971ea683ce4a64241ee89952ec61b00f9931577082620b0da88ce0f20a79b88e39a74d23ba28bdba020bc540ed473114064f1513d953b9706461e48c511293c8e01f61246455089d09933707ef26927a856ab3ae00fbc137129a47e5083c54723e0dc24aa1f3b93c1aa1024554c271ccf2cd0dc184e0b008940fd13c061b3730d4d04191f05c8e4f13c4f50a69cd3fe32d438623a79e53f6248058626a3edc98323b5b03f0feb0e4c2584db5684e1a1bc99443723f3))))))

private theorem closed0_18 : ClosedState 0 238 (0x200000000000000001000001040008004000000000000000000000000001, 0x140500101055d5548050000000400000000000000000) :=
(br 164
(k 8 17 0x2a96e69032083af1caaedbc03419989a17041768ef960cc6a134e18ef41dabc90687510920ff328ed3d144109a18dcc5ea7770100f9348a9dc7f630312eab96418323057db53a3cc6023b65eb82e61944f24f4511f986d0082e72af0026968ce87834010989fcc030e62ad7690bfc1ff11f284e8a866ee03cfd5ef20d8301b061305473e7f33185647ca1844c47833e30c622bf30b84cc6037cf047f7b614e3aa08ee0ddc2aa0de7047934eb9221bc5c30c02aa57248bbbeda9c8de66e1b93f6ad55801108e44915618b8cc79b0624f24e37dbef09)
(br 92
(k 8 17 0xc356b18345582c1a005e4bc0b6b1721726d3b4cf89e6c199584d565b86d1f95858c81556835373e3a0681a17099fe40d0360cd3a64f8ae6d276c15354bf6911cae696abd5e55601e66270042a92b64480c8eeec7061789cb97909cf9ad64053e1dc8a415645914f7cf8641498cff20cb5c7235878325398c3de41b06b6cb0916e120b0d90f122bc250185f556dde048623181828e86255164b6098377abc228040a555b77a48aa0b578ea680b2dd544d2583004ab361e0043de265d7791d40950b056caa03ee66c59238b21729004ceaf09c16010ba48a4b753836b2556587adc1bb892ef23a79b8b9568af59132884b2c3bb6c273e07f85f213868750795dddba4f379bf316403f4b2ee4f8306bbde60695c56550574e5506ed89e6e879b41)
(k 9 19 0x13fcc2e1fc98c452a8cdd29f04d3e771b00347db8c44c0d37e0af866d103cdb331d63074ee67169153225d5c3267e60d91df421368aa570c9ac6fc3558781eea0b15050de1a72966ac0d5ccda7c09d9c1f4e871643e1fd29d36db7903f6a70cd593c54411397c0a261831f4e0df3690768fd548e1fd16eed554f0753ebb418fde407f4830606e0cde417927b48a9b89723c2e9123d384e1a05c6f41934763eaf20d221d019a43e9c0791c761f2dc2c952fa74069c47d82c5f31e1386bc8b213cb84d4a91e0f440dacb6da453138681e8f09a2a736f02f0e8a9c564a66602e2a475905834ac1dbd49fe57d398507b6f20583441b28cd9bb722c607abc76771aa2a71630fbe8283f011d9c4135bc912891d8e9c14dc11c16bf1e2b3e8980fb6cfef2910500798c3f90f9789c3a7f4abca44154c2383caa0fe0c5e3fcebbca44dd9613090dc1385c27213a8ac590f23c2c07d8fcdecf2382cfa3e0ad765bb837f8a71f3ff9fc5205986aca20dca556496dc882b5da42113984021a79034bfa13a15b)))

private theorem closed0_19 : ClosedState 0 238 (0x200000000000000001000100040008004000000000000000000000000001, 0x140500111055d5548050000000400000000000000000) :=
(br 88
(k 8 16 0x1bbcea7f6b918158214a4544c9938044485a573b936380584133c9f414251495c03166200802270907212659841c04dfa4c048c8b00e39989311bb9e4fa0afb726c7002079363c58140c558498e66ea006232b19c5948931b62c0f8e27031618b29c52060293918987816f4f3e26ab054583a95c13162651c70b0ca0116b092c2897ecda099f40c1303fb16163b82c290583c4cec038eb22ca2cd600f1c710481e4d06183472683494f12652c706dfc4e124040a63a4dfc933d5108a068913a7bb992cb01dca77c77d00c04855b525e4dc519e4ca92076d99672130cc2b8de3c2acb07c11f)
(k 9 19 0x2645ab777013f8bcf202c1ef2064f1dc9e361c4d2794d31cc40b5b93c0c373e2784e3b01de49a77933e81fd14406270ddf801db9335c18a8035386acc790c49fb513701ac2b3c714ef25148ad80d3cb0acca54c932159f1486eb783b611875230b639ae032442a4f98cd60d01817224706ee0ff0dc0a80c36ef8efa2dd5828772789c62791a26e2702d34e23096c364f33144f26306ab0049e570fe578306aac2c83349e556013320c9e3feaac3c653a814160d312f17c79a553ae432ef17c4f4b07f816bd2786e8905806fcdb3fe8161b0605d581918d24a802952f3fc1b5c0395cdc4ea4457ab4f81878c207f4ae124dc4e9e0ff3301acb6a9a5720639bf80ff3aab944c48e4c240f17e07d8595c6293232dc3ff82432a52d918ec140c96e92291383c8cfa2264c2483f607359b48c1b02e38786d13c983d8e24c9dacc425844c1507f4622706d0151279e4dc018082c245b804831fca1c6e008dcfe29a70509cb9370750f14c18141feab4391ad8292b9fcd70f436917d770504e39720465fb0520fd9d71c126d5b35878c7bf31051302b8087f49e46793e80ff118dd8e1e55cfe290fe81e27c3c8cfa260a2784c4f1ac4c3c00ff232589878046f8e12c2b217c964f9dd34241a2902fb198a492421e0b09a078d9940317e8361fd130a8346b83ff55cea1ec22b13091be3aac09d0f06b2c9706011fe40c8c13908346d0789d844c4501b1c0218a0c06792337938b02a960143b5c723682d6e010a61c6900a1c54144482cee29873700ef21fd96c121383377768acf23c838f251c14b1f8260c12535961d1c9d8bc06e513931f))

private theorem closed0_20 : ClosedState 0 238 (0x200000000000000001000000040008004000010000000000000000000001, 0x140501111055d5548050000000400000000000000000) :=
(br 142
(k 7 16 0xa117eba04a091877198275c4d0d8c48b093c3128e86e6574078c91c28bf91c74b79d7700b189c5442e7701bf80fd252f4652c3283fc662cc248e5d934f2311c20d0a28cc930900d3d6e2b8e79)
(br 156
(k 9 22 0xf803170f91414a20b008fc0b2f87f1fcae3ff898b89313618782c8c1a4473e2f1333279c80a4aa844c3e0988d425317c81fe828362523826121e26858051fa2387c06627f4901472018941e0105918931091c4a2611a7b0ccc576e04a441ff01f263f8f436a24629964ae19144723e3b062764a24d162e512b05c3e933309405c3232ccbe3d00ca256190b32cae0901c124238af8cfb118c8789899394286c099c8568b0b231f84d13178427ac3228fc1410a884a0a436b2090f87a2c4dc415d65452602d202613861f289aa66b0c0c521e3b02e463323808465b85d5cfe4715a547e16ee39d9a1883eccec062ba4c3f86c72d70917234f0240e11b9c2364b3ecda11f18280a7f099280a254985112899d804fe621a5a0db26011c83c07f93c6ff14505641c8b8c41f1603f42c8d2c0587c14571f4e40294c83321d2535c8e250c8520e1e048b40e391f15d0a0f3fb3ca20cc4adc8e2b0b1305a0904c1c159625005de3b459886812251da7b2831059fc8c5661998468a0080c2605348bf4130154a512c91a547e02928aedc170f8040609279c83fb2c122e1f8a43c130b23158158289b0c9e0f33c19d00476082c149b48480cfc1f25024a61a3b9744a3f0fc4a512d19806092c8cd3c3c8b0515)
(br 104
(k 9 17 0x23db60d052c87cd20787c2406838ac82f51a55aa701d843e419b01204a9d5c7feb70240ec332ba0240c95c255b32c21759b3245a84d25d059b20c9b96460787c1a1783e7cce690941c07882734e67129980d0e4ce2397fe1e124d611361e312540a89348592a3101ccc58ae0b5fac91b284a57068084322505a11041246c21e038ac12328f4827123052463d6b8ee54ce03c0c121e9d9c8587f440d2b8ac2b894c4bf2b22c45aecc8ffe0969d1613f74e8b5de0b0908b836db0ae4f0c8e56f7205c64d24fcf1bfa01998a485843c19068326d08f7f666603cd2192308c1c12ae290b0f8e82e5e83d9a0191da20591cc42e1b050ba42bf592302c8e0591c0c4e666589a10434144e592308c5632c8cba062733c19d01a0a250781d1ccf9a4669095c360d15a1e3ad109611666d0f254e25f6885617570b05c1abf0598c58c2b3927914c194ac2e124e2b85d9ca20ef6d7a0876d9ca20252e4f0b9ca9a2cc417da0c692ea159cda51048f8270f91cc2c33911c7401a39986d031989c84a70c85db60bc59187279138273123070f93)
(k 8 17 0x311385c177e4e8948c0b048547c17c124268855d45caba94c4030481f2750c91dfd980ad5d4a7f314482c310d82d5a3f7ea26985b96805aec1412330447420bd6ebafa15a855ad71f7703fe56b092c41569745107e674ca46209443f42d2059fc3f8ac4a07995d0d33e9908c0382c03ae11d39cc126bd0cc92382bb7e08b4e092b41e5a6557274fe69065570f0b8ba3fbad08c073fd0d390b082fb0ba6961a115ab01fe1165aae752fa08318b03feac05ab81705d084e46427501d5081c8c0c763497c3f9b3b6850441753f98b0868092fa64717f3eeb80cc20d79))))

private theorem closed0_21 : ClosedState 0 238 (0x200000000000000001000000040008004100000000000000000000000001, 0x140501111055d5548050010000400000000000000000) :=
(br 154
(k 9 19 0x12a13938809388942507da5ae93a25049e40f0d87439093e82cf36e0c80f4b09653c41e0e0a73a840f1cae8238ec39ac176cb72581c87158dfe6f1ccf25e17adc2c2b073582cd80c8053b13b3eca1796fd83a14b70b03c2d3c828490a539825d090517db680aa5324f2de8501fb1d8280a2555878e41c03eb92d4e391ce84ba12a62d866104ec060f09c060f67d838252d658741e5b710ee7939094b0ba4b831c81c0c8381867872db88cede1c99c25a4412a894da0f03c0e9b348060f4b5da3610378bc890bb7f4b53ab7c101f241996a75cca32896c4a873a9e96e6f7392d94144704b0e0ee20b414ec332e9bc294165ade19094da0e0a0ef3c3c1fec3a0aa2822b9fc191695c149e1239994664f39c707613a0b390e6f511d6de2b4185c4e0e8e41c3c12c1c8ecee205b82790f14c2f9390993)
(br 157
(k 9 18 0xad7c326b050ac58750b8a41bcb2591a84dd1c89d74018c86c4d3280d4279139ca9827230db0427532eac8735d048794b32aa86507251546431824baa66d02ea99b41cac4a21175bac88c156c0714c96853485c7635828d77232570649eb94484a4f2b9d84f0917cf2dc2eab3589e56dc85c47dad84908070ce965b1c84ed817ec4e825ba12e828ae1345d6e3247d81c4e0baf81241052309c6b0920924b907a35505f6c324b3cda33c1476d38aa27e856dc3a6b3890842552ea9d3d5c550714e4616b21393c2e10b0ee41724d682e36dc9722fcab91c5b08570315c570bcae5a465305c62e62f8241fb41166b95767865b453ab916321692b28289e650a83303f55c4a4f32855244f0c8cc6d018120fd572d1b2b40b90864aeba2fa9ee8232f8ae2319968e4620b3b8e36c1c2ec309de42fb02b67036185d5c4f1849cc4e3c72984e0184212ce01c2fd67298e84e8309d858e0562e4fd8b234193)
(br 163
(k 9 21 0x270b9c5a2463fd87225592941a295184e2d8b2c8178e1203f6294ba9e1c2924b5813f4163a299f0343fe0e4c627a325c3f6290348d76fc9d0bb6320969345e653ca9c0d9f06f90d9b2318e238721cacae52a8837ec5f656b7210b8b07fb03825c657138bac8280a4101aa78b2c9961268a088b4113fa59a713e41fe47060663616070e60a39090a9047182acc289585e3a98ae3f8944e0b05c27a35725c069fec4e2e6d0581727570cf1c8414257593cae0b0b8259c4101682660e8bc4e4d0ce4e57416e9182e8b90b1cae122082d0a0e72c22959cda512982b895ba94a6820383a793281fb614589c24108481d9ce22f262543a756382ae4ce8512e0e4ab32789e27149644aa2374090d01d75855c16ed8e4511c9b4744b13817096712cae3a8326005413993f1d265a153c8be2514a4c06951d2b3b)
(br 178
(k 8 14 0x5a4d2fc9cde00c2c4e7213afd6e3b512fd9c392dc2c4e6889f2d8e1205647d8ff48c0ff5a2464b3c8be3a8847fad10331c3fd688d8a72310d5858284e0501472410b0a83217c7530b4e6690a82b23ecda1aa703f50e1b4354e870b02cce171c8ce0bcb092091c182a3919d120d759183beb1380fb67638eb2363828581fd338bb081a2103457199b59c2b39298498ee303fa12671793)
(br 190
(k 8 17 0x31cb610f18364a6d16c1fba70adc6159685f649290ac573fd98e10954f27fb1b0fe83603fa29c75b8420fe8a55c753aba16e7fb1d07ed3a77209e5f42175954af9e0a3e9042331d064fd090ac1c4e8ec9fa7d02ae9c8b871a0ae84631cae12baa2166b904c75f9c8710ca56550e5662fd2b83f6c32d1546f1c3c9d9fc660e154390fde3a082c5c0b275308e0a75049122481fba714812c72a8c749257187f40e8ec6cf2fa07edb424909573c145c1744e466f90b61)
(k 9 19 0x570b42f7eba176e30b5b1da4c17c82f32415d390cab71707fab78755acc158e86416271489d1ce098c0d0b13aecf8ca0902e0b82c254eca960642c1d0aa5acd1713b68ea23858ac4f6eba019b7171490832ea2b2a918290b09f20e10d38e6713282c4e1382b6168e56e0321627330695fec30da16038345cac1b06ba918d607ecd6a78f5b9b050dab70e8ec6d19238a46d5585f6ae1615c32b9007f61c8fb33a3718e8b99c2936adc2c840b0b4821b3c88d1f60b82d5d5405aba240bb702ccc27657504a5533348345395c753a630b53e39ad2aae8aa397d1c52c178e33cab8e75108210c85aab8fc66d2b83a5563a4cae72671b4ae278cc2e6d6719d6e65109c9384b082b0c8ea74aa224295ffb9997c1ec7b9cfe7d2583fcb431cae8c4a6f3c85f959bd75ae79e90babfc61a12474c76531cb4f23606cb492393c8da1d329e4c1508352cbbd22aa94fe79e32ccdae333070e40c9dc7f964828e452b8c9fb0dbfc7410ac170680d1715aa95d4a75050cc1206612b6412b759c938aac714a552b9e806552bb2824f3662a8678c27c984d683049741a5b0cfd5bdb4d82e2fb036fc7900c26cc5506f19c8580e0d05f62eb39303586573ac0a394e9bceb1587ec891b0b5153))))))

private theorem closed0_22 : ClosedState 0 238 (0x200000000000000001001000040008004000000000000000000000000001, 0x140501111055d5548150010000400000000000000000) :=
(br 106
(k 8 19 0x132ee078fe0fb335a781903e4b405fab7177f148eae85e45125b401fe7fa535ccab4ae720c8965fd02e5a498cae9a49e6e0bafc9e660680d17391b9884fad274411b2fe8062920a587b084103a82eead2797f42081fb0b009cae82e904a2429d48ab82c3cbf37590a35d308acae2e0ce193c160412fede8b82cfc9d0d87c588245278049310954020b80cae1a4f3928832592aa4cdc162b93c9306e1804165136aef782d1c9c4ee820dc5d8f5c02cb5fd0e20db8841691a440b8c5761bb982e64a67102e5b22fe1897851730eb5c7d7435caa4682530f92217ca5bb838eb75cc2fe8b1786828a2611d9a40aef01e051bae8354c3b9b892a21a4b43cff260c5a455370680d693b9f86e1e1fe415042b86452a21fe51641051f8ee6e931f15)
(k 9 22 0x3744e819345e97279a4bfa1cca45e9d1985247ca75c436753fae81f2d5aad71e932466e0fa945616572d07ab5072295a2da98748bd8ed564bf1bc4652299f5827a6e2da947d1e8a5ab823f221fd4417232bb982e1595c8a51b0c8dc4741f318e52d7400c330597eecfae92d0f4467d1d11c7c5e459108c5ee61b7711f63f86447c66b88c2c1e91914fe2f05a3923258187cd71b776501fd618f4a269b5148b71cf88c4ca63d79d052b57e2b56d853e2d8128856c5d1231bf0e9332ab0c5df56459619d54e0ff02b59ac8b852190f059554c2cd24feb71707f216510a43f915c322328a3ec3ddc14ac8d3777d0ccaed30115c3c16d2015245506c0aba1d40476499251436a27a49a5fa7723979f4066e0de0a5a07da7c5b07f5ae19498c33337a4bb86e252881fd050184f907fb4eb6ba3f8047603b71f09252499f53e069e2a0d9dcca0af876a9909e5a3880e4cdc8c1f0ff492290bd261f2ba1c423ea1c42ef86118ed3c562c56f195cd735f8c76a66121d162f3f98869c60b35c962f00c02572d03ec3465056576199b54c3159690e011d06e0bb843e185fa5a390e835540feb0c690d2a8349cd22c65a56a2c1b7f364bc90d616a5542bd774e97f4052b975a7555870ca2618259bef0cb5ad7406e0bc15502d445100b4c8756b18ebba74140b02c5a3928bb9865130caa16bab20d30c1a06a581ac3490bf40c442570bc3a4f0c160f3bf4b40b0681674010320393058152f862b398b2303e31e9058dc0b0fe0a84490df4c054a8fd4237695bbb8053b3b80cd21a14494063b4d94e1bcbfab50393f6aa1937145869d0f5d1541))

private theorem closed0_23 : ClosedState 0 238 (0x200000000000000001000000040008004000000000000000000000000001, 0x140511111055d5548150010000400000000000000000) :=
(br 76
(br 150
(k 8 18 0x732f8bc3e9d1580c8a1c43e0e010e21a011b81fe8b0f80ed66c0107a3f362b9bc385f4e9cc5f2289f3376a2b8046f0e1bc1b087931978c1832f81c8ae229d70299d07a2f27e82de67c2a8c6642acc9bff6c0b4bc1eae298b274dc8c5c8573f9447c565a2106dfc88423bc62e69109d7653797f148323e1c48a531bbf8e252c2124b01fe530dc373d731480c1b9e8072e0782c8452e235c125aa11f1d)
(br 154
(k 8 14 0x8f3a754888e57790482b5596a742fd5e94812151d11c4a2b27f4eb1630d56aecf288561928b3d1c01054742e370aca61c6b96c5816c5eb858521909a722cae0c8a4a28b010481c156b81e1eb469478566f790f48a0b8acb415819fcde2ad73882b3a5213e41723d39f437f85ee69d790f4f3ae32388e61516e66322b2f164aa067d0f1e5ae9102a8a52731cc2ad73c83373192f092dcf23904a8c2f9054063904a8c2f91fd80125b04fa2a092d3d6847d1b6b9ae09711d5b)
(br 146
(k 6 10 0x2c1d9386c026185ab96c191382c07f89d5a0bae44ea6b6612dcae3afe1383a232487971d7573a9e8772729c2c389190864992da4816391d03)
(br 72
(k 7 13 0x7f82d220331fb63d455548f17c83d1501daa980ff3482fea3fc8aa2b0bda82ef51b40f07fc194e456413c183cea1d8a4555391371b63779711a5ea29090eae7320841609a707e4d2630a65b835686e6b4d9555b1e6906e73a72a8aaa631d6bcdaa1c739961)
(k 9 22 0x11c2c9d671580087ed86b679228c8de1b3997e15192682d1b22eb86e3afe1b8043b7513855010ec2c0bd116c88173ad70a9e80e85f77a6e50858b417d8b5344e3b5582a0b89d3a479710865e40b13eb8de551bd0e55c30ed1756558386f41cb8848af2c21243a2a277f0840dae48bae1925cd219619d1241e3b0cb9978010b998dc33138ac6e2a234eb5cf41982fb039d832298c4b2d7b97916dfc8ab8c3571dc8a76159e85b155e81717ed6d243d058c42e5b2206416173185f822a3d002be2f9902ef674c11d290ae2e2f138aeda6715c564d97ccc3cc14d84e310797e9b5cabe195a9bab8b1e55a232b584aa5b23c5fe1cf8b6d36a5ee99bfcb516a95795e91bdc19368ac17daf74d147d17a560c834ba48476ec60842cb73c82c56324d02c9a4e2dd6cf22e118c4562f2906416c30b66d611590878f67415816c6b65f8c9362fdb8c5ad12905e5323add6c3e440c571b8c41e1d14462171595c0a4feb2aa175b138380f370b9842a83c560e170dbc8560f1d4900c0eb715d6ed127154b61e292107a7f2b289542af5e1cc334944df291571841e5b149085b8801399e60c620b816c32ca4984321b8e837170ca68162b317f0b492152ac5a15450e2210c97c8c5f3a2b48c2a3a520dc755605aac76012f0b4a2ab290bc55bc854e7835a21c0f0b89e7c84c31908cfead69615709)))))
(br 68
(k 8 21 0x1df23f8a4192b8a43fb0627c5a2fb5e9feac4709dfc495a8025a52b64f814cf8dc559306037298c8cb90089c72b775837550087f5562ab3a94339f8643c19558fc2c138784e0f090590832451ffc3a1b23412b52c14e1a1c193f88e534e3e16aae5385c847e1912c7e1f17a0d6c55f5ae1d50432a5418da02cdf2ae759b20c02b63b97c5e890de360da0c06be3790858420957c420707d84209c9310c84e750b88212ab1d4ae1d528591b08d713bf80c64989d432c2a61a6d812592325b5c6e3a8eab73109c0c3713433a2ee2f9bc6fb71c81c2a29c6f90d038541f369fab1b6289be8a7c8d040a864168548c2d77bf375581683f4d62ad79f8300c6e0095c323786aacab0715c1905dfc8eee2d018ab0da8522ac4b288245b4e5203150b53a65d71f69)
(br 92
(k 9 21 0x2a091b9aac3065698855528ac2457210394ac323856921527294c2ef14b061707f858dc3736e942a0b0248e1507f5375a62fe29665061d0ac1e4190b18c79a09c1e2a8705804bc31938bf570796c3255834d14b3215950308a4d0905854171903c9537eb8649a5e4a83c5e268c81ba85dd2b5f95060defd5a2a36af8bf418ab95ae027a18cd206171a4bfa016192abf849ac19630545a5231818122c8420307eb18f40cb191c134ec20aa1d16c95289a293aa94dca73f96c536a5a8dc5216af41606c77f064596eb4a52c94aaaa3054134ead0010d82c3faaec30575b8245cccb50b22c524e42418ae195ae1ba8160fe95dfcf91600ab67e6ddc0e9242c168b82cf452c58bcad4902c741c58c924f2e3ad7d12bd0fd6e4a88572634a1896d241be42c645f6060b82d16610cba869462915c525b172a721758ac5203cd96ccdc661170ac5b17d985c6160d016ad4da9e7c049fadc06b8e7c2d86942153817d9585c58ae05d29340b7f294bc526200ebe565b2a85b2b67894aa524585f9179b536556157094aeea1f56094ae9b158785c570b0482701ae484022b87a6d7e008ae9b058ac3eaddc2b85c843085aa8040102d7a0605ef45e0b57310d27c05b4cb43601636b8244a5180327058846f6a8f6ecef00af96a548b3a9a75c36745b89c56ee0d08b048683c5756620c4428b3a869dc2c6fa217c5b9083f0d8c010ba5c3475040b09cc420c2cdc92591641e4d772907a29377530c6275858161a3acdd8736ae1f9bc12498b0ea6e0d0dc1a621b9a41a16008023fd8024ed20d15c2c15d3a1c8b0d319b4151)
(k 8 16 0x14e1502c2e421d6662b138b8dc835d86c2e16fe1fc5f69d0ac7f2248946e1fc955846705c3ba8013382c846326ba83c298589c1e560635c5a7ab7018e6960f4fa71398ea0e1c1781cfa323b268fa1e2a3e275ae4b3548e6f4881d3805b699dee24cb998293a8be0cac148b83c19a38fd38a851d690954ce0b5f8dc47058a436151f870fc1e750bd9c190b0dd1c5608ef34e5f3781b1bb9ae91091b5336d8dd8c1ba8972db1b87de5230e0baec961b6d976291f1505c07bcd6b0b483e9905caa190642ca3258f906993f83f97a9ccd23e5ef21201f6238047fab2d30f81dd2279d71f1fd8561c6b90e00a38a8fd38472a83fd59348aa1d841f29a0c5213560aafd0617ba80c75138ea06a6610d))))

private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000041000040008004000010000000000000000000001, 0x150000100055d5548000000000400000000000000000) :=
(br 152
(k 7 12 0x1c2a60986c1406c44e20886b254db31e0980c52011df26c89b24d216b21ed3a156925a4c08b489b5c240e4520fe8589821b708624445707f64e2c1106c8b0b018c44a1db84047fa08b8896112933)
(br 96
(k 7 13 0x12450d8ec02298bf422981545742f1746e7a7b175043b0283ec37708ec1705d57719f6191ba54fe2b8846e0fb02888a197078f5528b3e9fc8101ae8fe974581f6238a0ec5ce10313f32665a081434590946eba7b0dcf6ee111c30237102091b92846b4a78a175dc82c50533)
(k 9 20 0x1a4050d036662fc88c7a02b2f55dc659dfe06261b928d2113b84c0a1c894060d09a047bbe8283ec09029180a69119861339331a446e37a6989f63f034ba13b90229a95388a20d0884ca427cfa88f9cfe4989a465d090dc82dd47b9c03f50488d42022f6a6230dcb254ba13088a61a62204623bf3847d4124139f5c1075c7e62e74086828260304c0a7a7306eba5e770695e08020773a04761641ca635ccc6d161c512411cc594f2c698285e416bbdb2dce3e1c88d3a6697c143c4c87b2aa13e8bc06d75722c648e2b0b130461fd06f9c0ecb08ca68b06e24053b1903712fe22298140ecb1b42f0511014017b00446054b8fe6405e7312740a11eb8786b286e1f06815b20288a5b241882d642e110ec0785d640fb130113fa984f575c141109b2c7f0c8380611451f056cb7a97c426925caf4e27160887702e24c84c5d289fc26cb038f844a68b3314e06463700c26cb197ea4a9d87cd25984c8e2cef8f008de4c1f2b8810f8bf44fb6986ddf67840504c0a1fd50147ee223034265fb20426230b21311a05a65c07d80baa0f8154c46321f5652e0d4a9ecc83620ca88111b4a69f411b484427ee20aa4a61f5084cfacb3a082d27fad0294cfa1f034d22296c91fda61a4bb322f95194c113f8f8a1590f8144f841f25b84569d12e52030f92c729d818bc5)))

private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000011000040008004000010000000000000000000001, 0x150400100055d5548000000000400000000000000000) :=
(br 178
(k 7 13 0x2d03b646d17e0a084c494da0e029b4050f81c9516040521819cf27884a4078fee43e21030887fc0510a044c6d2040c3151834da26752b10d7e69518480a2b12904051f92d128112949d4254b9d6e4e336894251c8992d1c82cb9d4c4028b5041c10878c4726d1123)
(br 146
(k 7 16 0x6e8d0217708144d9fc53657080c53bd218b6041c120881c12051505d4dcca193e0ed08168dc22604b8125078fd528212944ad819b1edadc20880d4cc9a3124ea032a5ec151405164815e92dd6b42d249d452e1130ea2959032b57a072588992691657231010880dec070942611259880c032d0b675048c01c06464b0840eda09a88281921829f8da51e12b)
(br 119
(k 8 19 0x9f4a81c1e8fc16198102e2d1cc0ab46ea32b1948210c744d7c398e65c5a651f90514134f83f1e975a53e5a65230512effd3d90217e04321fb119ec147ea305b02da0c9b93c3347ed12812b334054144908189e450c88c6d5f1100649084447407191b15a231b82c2e521284c4682e202e4acf1462e292108918992d21898324168c8c265120bbcac6b3682c224c8463a2643284546e0fd09)
(br 140
(k 8 17 0x3da65c2a92088c538a5b420a89b4cc92023d90445310386d3103959d84b949d43e0fd8ec92a2e20283e0ed603ed912aca9cd6960e8940e86d3b4e5a0a215223a9d274863f4280e9e6c29019ba2d1e80dec8f2412e3fd314281c4b059243e050edd544856d01c054cd390c461189504b564298ff5ac53158ef7d746900ed22329b28051197564a65a0ea745a6b29f38052480d64d6dfe11444a86260f43a7b330f9ce1303a989a269e86c3e0f8cc19b9739d80544e4229958615bf02e01b930c2b3b00cda481b0a87c02ca0ff57e9761a2892b939330b462cf328b213e10cdd6cf6ffa9d68ea3492d2270905df2a70701ca2cf4b8afb4f9680e2971450f63a862274e3880c963f4159039188e213b47b47289b5c2239cac94c317333e3)
(k 9 22 0x2e8b9a3250a29e730c8541c3701b64d6212b0040e7086c8e371459e6d070cc0eb930b3d153c32348dcac3770aed09b27b239b26634974ac07d86b198f9f4867b0f63e914502f94c8497ce11b8a9ec1f30a293f53c067b5eda4214e95831535e8b57686b4248881c4a47022b879e854cfa4303a783f40a1679c4a090bb32430ca123219a3892512b2fcd6532f8a61907a70513a1d239284a00f423a36894e878168c051081c0301c2e4a662995f089827b247a0f93a85fd9baccc89a2d1655332f6164b5c22610a240a9d41132a5ad0882d13e52401cf0429d15d183a1b02a75669dec329781b0f4ea240a5a15896544c2540a2e031d026740301425b9172d0968e194d41e70ca5da31d674037384c1480f25ca9d32974149601708445171b590984b227c15ded90182cc2a51b802171b9282e374f01fed18b80adff2ba74498895290839e03089b69c1c8c39c8eb40e37056a170979d43225ee4db4f3a07e9be8f904f918cb81c7cc2019ec0e1987fc471284a51ad0a23b0b80cce9c4c12b7fcc200a2e012528f38c48c02924a228d6dc81c8f92b599b)))))

private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000001000040008004000010100000000000000000001, 0x150500100055d5548000000000400000000000000000) :=
(br 102
(k 6 14 0x2f1b85d3545fa659533482f2b22cc82893e5119346e59af016111bd7a4c467a038f8ba074cba44c2f01f543e17a243e662b3b24c420891c0ed31fd9)
(k 9 22 0xe43749bd864b5bdd78c105128dcfe07eabedcbd60a4c36467b8260d1715cf6770985c2cac69098735ac9037ee09449fc39af532b4a61f9333002230699647ee4bd84600b2ccce27705c3ecb128e726f5143f8fe13ce5f85e9c244c4367f7b0b868d909189fcf60a42c2e5607b30da4f768a4ae071137cfe66099dc2c3d95c6c3ebc1ececfe62599daa62e12436ae2906d66f61e14c023f3dca86d2216b20e402a61b43d6439008a41399739886671171f4ba131b0515fcf263d88e850d9fd3cba6cbb8fe076a9da7f0393e5542226e1fc249e0891cd25d4504c1c7c744169a4cf61f07c076a5b3253d8f85c24189da24e2511c85c1d5e09432d52b9ec241d66815aa7107148780fd0c9b2170f8385851af0c8050ffe3c2e416cacaf91e4104b2d6ed902dee21592b131ee09488910715d982905261c436f7059911b25743d06c7a2e214a4240f80f9acb131e9d83efe9e1350a6e3b05c323b00866ae2b03e18b2263da65b21da08dc3b290f15c0e14ba50a92148780a8901426d65761998589d428481c7cd90483d3ddc0760a9d28899ed5e01310a4f6410f00a1e176b49869696e23098df5b8ac2662cb08ebf04130851f720e40a266207084135e2301462af0248c4474692fb2c66aedb2cb092fe4a642f824c416bb029580513014346e825b160fa4c3fafa4c07c14b42e0e0b8be0ad92b1308c1bd900ee245658b95e769e65804464503888c115c78311ffab5640509c5a4c05230d65))

private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000001000040008004000010000000000000000000001, 0x150500100055d5548010004100400000000000000000) :=
(br 102
(k 9 18 0x2bc8a10e3d5a752293e44c84c5c020f57ac8438f2055eb203cc2273e4b6b02c22018144baa0d9fc2e9e02c36a4dbaba778feea8063d4f093aa228a2e50aa2259755e131c8585c07d93c2f266aa4c721e2f98839020ed4a93ed5e8df2be40abd260ee2488549e012057405c08449e51204023bcf04cee7108d7af8961e9c8391281328da3d03388064c6d6e80cee11279035e8a660f4da2883ec2c1a4f0b8189fc0702ba4f7101fe0b528ee2402d7c9eba15332b5301e111085d3c0512ea80ae210d135e9d028bf92785ce20537c9651457009645706bb4441600c4dde6204cae367100d793a0885cdf32646129dcafcf2384a472b8e35edff449ba050b8041311212bd6eeb4485cdb26660cc1fd6195c2ca91d8b958088ccae865367d7b744621811032193078b095af8b51965ce08a4c5fa6b2980aba6e27b9c8b49b089f20bf4724f098382e033b8ec2a2e94414224f451f)
(br 178
(k 9 20 0x22191f994ee0cd9e112f83c560a33c4a052f89e4fdaec842457662f865674e02e2ba3212194d3a9b3080a3e0f8ac8e23af8122b2126486532f91c252b67f92e279597c1f9f66a7311305f71051c81c8218816395f7b898661f03bbc0802899d4c4130f0260a221a3b87c720221f189cd9898de4c0d09821570f0ba5f25879043f25858050fd9b5ba9d111b8184b40fa92641194d0e45a04cb6644f238945a3fd1b04c3bf45c0a379700c5abe3aa4cfc224ea7826068a4bd131fe92422099a53e412d13c2272668260d2d05256759fe06892ea4f49e7988524b17a2d028695c660fe8e5040d0bf64c714f096571c93c74444b2564d941c8c0503e4d6e0c9dc0b199043f024083d26210fc0eefdf860c8dc441bc982b371f81ffba1bb4d4d3c0287868a8760d0daf539b3fc46222919972b776baa0409198292b198e4ec460f05898160f0165666248c51203a2492422557fa96222dd7c5e95158688a08ca8ac66231f8dd3c0b81030ea1a0fe8429e4a84d02a315bbd9fe109d624da058c41fd0dd3ccd640f278dc2227a28260b008249646074d014866d4e8fa03a192d3a07ec5fb36a688822661b4449e6e2b0ac66756785bb854a19a4240e0880484ed7504ce60fdb749e711b95ccc2d02c4c729d231baf)
(br 96
(k 8 16 0x3e0a01048025a0dc76af07a28fe660bff1e56096b086d30f8294d4200eef4082cd9043ea129a8ae8020f84817c90604a60a015120fb169f812410b4fc0a1e2991c0e50959b8a633134361354cf61b5119d4d7bb8598fa888259b494c195d3701237ed0386e661e0eddebe4c6b2991fa05026bcfe49ab81ca149abcaf1ba28147f5f15ea60f1fd15e120707d8af25a980ad602d68dccc4424c6e0fd198946253088235e14c867e1e121b075224b049da780a1104f310140c3195af2590441a1531da0931930d)
(br 164
(k 8 16 0x492b8975e0613dfc1a21112fe03393d84c5c7b09e2ea53d9c8dab93586f90d52d7988a3135695d5e6d3305c0608b2b0c06d790496860e48cf73a1e07fc0c40e76033907d99da6d03885434ebd53436adcdf2278a4adda622445a010fd8bf66d4e878269d04f7ccebd4c7100cee1134a28cc0203c235a12018c4124f275129177025da07279deccb923e54ca35e09e9fb2d23a746196c8844026184f0b8491dfc0238804060e00bd8c418b48137f5f66460ea453adf5d372947228a7fc0704ce47f6702145dcba0481c2d21bb413c749a730fd8f41c667226371f)
(br 154
(k 7 13 0x14a2789f632b98e59b82a10749ac928cb41d5d325ada44c05409b40993c232e27b6988132798e780bd60e7b1744a0b4ed447704bd8afb050893d142102f379e5704eb49b5f9840e458133)
(br 142
(k 7 15 0x7f158524b233d8827d2590c0511a746191abcb4a40561999d4f7448adedac2981e07b94876601a9a281c675e228146446220186c714a806fa1b1c41229598ccf6d277cd7806c13d80f96b234f0ac0da1b244323e4e76600c3686c153af06c12158250ded42599180a7f08d3c43a551904b43f93c8e0123299820a158389a34cc9f4875e3aee02b6b431182a8546535d)
(br 152
(k 8 16 0x4a7b1c93c067514813534b8a41a560a4acea8a5b9440407e9ad6eb91720d5980425245b89643b9528484f836e54d140123312e4525135a5cda21e30724fb9108536b598389e074501fb092389110e40d428b406a6b300c7f90985fca3d54cc24d1a66d0ffcf62dcd9900c2d6d4b430913c227b164133d8492dac8c5303abe9d2692c24434ec28064f2d453b51203759b41c3c1c8981fd01004724b0a2360d89ef888b2a577804e23b2784471098d89e061e6618829d9a48cca269a688964b300ea74e260cc0e9508b2a7d85258fd3aa62986c0a3dade74851da9770b)
(k 9 18 0x4c1ebac4d366d072282d00ab46516bf919d60e11b0c2e1e2553a393289bb422633e10925d6568ca2d992301e041fe02e312a41fead992309fabd0973c4c7b928844f1083d1849d66d3a924099d4ec4617311b42e099155cf61e0284249158b873a49455c0e1e0acae26160a45e8c2564251c81a7f27a28a24b0524f1c80c4c0fd090e51444190483a8a160992c0905123da095984c96018ff20bce1e07a954230e05421145014260784bda1304adc34220082c22a2be3f9ba8a099105dba7e4f31007f6b78d866d2882c41245dd2e05461ea45ce45049fd5c0bc082e2609009280ff89a7998264f3d80c09904b44f1dfa0fe93c0cc4ea2e0289d8100c4c0982bb8b27f6602d3859224f06207f828fc5c512c85c483b9645c160a30cc4125127928163139332b04c02050d914268988966050fc9fbfd6098794a9707d219fc4c14962527d399806a58440d098150cca0744c7e252d5f1c8729e620ea67b8ac463e88a23bdc904d32098d803e57c5e7700918e5533e03fb13995d1d0e4b20d6f87661130bfd0c03fa46133db0964243fcaa5ba7d7b8c39205c8d52549f5ba720ba0d59009181664236ee48b2004c43412f63a43410bb923906882038ce9d02261423a3f64bd8147346a60341282ad408a661059c4152ca515aa2c359b3c8e0982605530d005860d09b7504c4976793c840b9184c298ec02a34e04c1604cc055280a09a31a5cea7016944c0a20fd5759298141319839ba1331410f2d6b))))))))

private theorem closed0_28 : ClosedState 0 238 (0x200000000000000000001000040008004000004000000000000000000001, 0x150000100055d5548000010000400000000000000000) :=
(br 154
(k 9 19 0x726d4691a2528b883a3932a348f32b04353047f925469261ec2964685f22885f24b1d01d097ba5a34094d234bcfa4a823884a3ba31acf8063b26807db7a1c22530d8d4bf8420bd4e235e938475031a9c4825e258d43675388588275468d425744cc173aa4ad12816ba5b40f080b54f0b9e3407379680e092eacc0e81f04fa1c9ce127db333ecb46a8d131bec819ba81c82ba389d4f515c5febd4ba7223c97766d25b309131f5521d098fdc3b2374308dc13ea068d6659a348d09025df6c20494d66018cd024504c24b46a8dd9022036c9b90403f504a1bd885218e83aba9f7090a4f1ac3c2984eccba4a8d0ec255346f0817f3d1a35c27e1bfc5e5d37d90dc1b9a8748a37a37dd3c26389fbdeb86e1b87e4709d9051a2607e5c2932981f9410981f91b9d92c373f770ffa3b5b15)
(br 76
(k 7 15 0x3047d0ffd9a2d3e47a653e7d05f08371a10c5fe1c8d48d468d1309437f898bc036eb25b31a43549023b09816110793ec860ec665105c0a341ea696820c2720f43a5a7443308964f9c80d1a221c8ec061e2188d2a160d50c4b6090d845ccf0899e860883d848408a14c49a0bbd1308f64244be18941b4f6c9b8094f8dc1bcc8d82643b29dd7)
(br 106
(k 8 17 0x8641268cd1dc37078183463765fd4b003cd199bc4446170cd2692d84822e4a0e445440d496236117036ca631a2cc07ec06b67295532f88c2c310184272c7934622581dd8c211a4b68464ca18d878981e8d4c90c2b082ab520f089265b08919b856a6f62784c223b0031ce69bc44772ea30f6864c88c4d349f2d04c0be48e64bc4e8da06358d8884a113b09b329f0b950860441edac2624a90d3446454baf02c2e1110826278bcd46c13eec9b3208fd3fcb945fd131b9dc9726d4d7889079b94c26f62bd7c6e2f1143d9086623309b661b468581e0b08d13c98bd93d8dcd910cff668d4e91e962ddb2c97b279ba2c44c9efd7)
(k 9 19 0x38a98982f814590c8b1becc464a8d3a4fa2f11a26d70bef4842f17c94e93937b850c191187486e11b4f1851a45b851a2a2309bbec86a1343acf91fa184da923258337b2594c2a0a82a8611cee0a8c0c0b9556ef67d708546a01fe666bbbd5e037487b33f5ae4fd2f0a9a81d0f64714cb655e7b08c07d9891c3b2234510c06a636118970c81c73126181dfd04398a9ec7d43d9324a6364b77370318d764bdd226a92886a4d198337b71038be6f01f964d98b8dc37330bc2e261f85e03350dcccdeee07d92a44682860a9067411fa6a432b8bc679b2a2f61a9bf5c4353374f0dc26e157bb8d8787238a062c0b9a9bc1daf738714486c8639af07905851a3740c361746c5ec84523298eb0baf6043716ebd927b09a1ec8325f4aa047e822540db2e1578dbb8584d2fe83d3e03b9c9faf1d1bc1e8b51dda3407afa34966f41071269bc2d2f9bd842d03c4a186a132fe46e37b2954f00f1bec9050c3695106048136482861b4a92c2ddcec24c8d8496d70a846ae8703c843a93d42413525c9eaf1c4364109f2a2f268bf41f927c9b935227c0c36c2462093c9d27504433b0fc8a8767f5990d5e8f4b2745503f2876b5984f3fabc6d4def5cdc510e446aa9313c0e3a0e8a8a7c22781cd75e15fee722314f8427a6b350a3a361726a33038eabc49b094f84599ac6f72df3920a18460eb842a5e33469ec8764440ad492c220a80c3c76408b41fc68e45c3b0f530d))))

private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000001000040008004000000100000000000000000001, 0x150001150055d5548040014000400000000000000000) :=
(br 154
(k 9 21 0x3dd9a1105994282bbc41665ba85099ea44960bce25133e414228a0284ddc349dc150a8209a0b3213259dc0525b742685f1044260e09988780920836092e8c6346a0b3a26795823fab9762441dee091b2379a91c6c710396cf664157437ab81c7a389092c6f2891db2b71f40e03e0a092dbfa350cc0e3500a36356c848a2b73b0cc5c7104ae9289876450b8b31912a4cdd3c33dfc7f57238d415dc3527a2409484ae361aa0db8350495c6c6945711146e6f038c87968e7364e2452d0cba428914ee5a194b178043d0c80534141a896cd1a898281b13170092b28191bc6a2ff83de23fd0240e2b9d754e222379154414038b45b998b40e4a510c90e1347fa072d5701eb687470482b644c02a883282b64944c226286088e23506a26360107d5bbdf049635132d328e3222ebb8284a910290c2db32cc0ff27c80a5119899055996c1fe1467c6e056b59d928c0a8a6a9fc6f0c9450ad9648980a37770bc2f92d63cde4a5d3484847052cf645d3c4424735828040fd946d6ad5996f65642decc323521a9b642202bb9a4ba120b476269b2398878e8ef691fc63663b004bb46baa6f2ea993e4773797482d947372a4599d86c2e26d9002b78777812591042f0f86135d3656c94131444fb04f54661221c8e530ca8b0cdc22d98d2348e1127413651792874510996ccc536c85377b64b63ab25a1e2a5485a9d3290c14890240a352d05aaf92ee4686a1da34f3f)
(br 178
(k 9 17 0x1949ae4214998832334983846820c4d5d4252e53a1e17570056f10a1c8e015150aea930580bd904dc80a17048dc661b88e4c1cd56c350e53a052b0c81e01029094a2b0041eae19c306e86208166a9a8f3645c3fa07884020b618de011987f47fa15c6c2e3508f13b221077705c31078dc8f121b05d5ca32b908de5751824866c90cdc8d3c03ab86403ab865aa6538a68c4571790c10dc81d041ae492c869a1c83c928d1b55a0f210c8d812213123110b3251c90c0912a548221b90824a3931170f11b0512d046222368df25b199721d1cab8310547014642c028e82e6cc0b9e6b49ec94d0c0becb2a7432828745b5d865050ef88ff46c56f8a4d3a820945c0a621e261d905b25308c2349f784ca61e2542449e9a55041b3b6cc683710c3f37210838bc07c9266e9e413f15)
(br 112
(br 62
(k 7 15 0x2b81c06c820da3838678c7f1a9050f6e6e03f6c69d208cc36570b21cb202d04ca2b293f8166a621a9bc32570c45bd343065043c07ad8c4e3373dcf13c4aee236c17d05e3e8b4dda64d35995d17443208dcb65a1a824866520c78829d1b2746a4b4d771aa23192c8327f538dcb2d6872e586657680209b357110563f99842e22d1706d5c570f13)
(br 83
(k 8 16 0x1ce12e904b5511078cc4257010041e3b7496922355d0dc6f048d4745ff0ecacbeb203aae1911954045a37114028e5d0ad7e239fd90a4ea110484c2d11b0cb2368ffe378d114ae6600c48875f9bcb61953cf066392c8ca76372d07424ac570799486e45c5d084b42b968121603e57465458f23bf8964eadc96021046a5b372ba39740f2395cb534bd5b82e37393c5543f8b91c1e6f0595cb43f884bea23b0c95594110983c2f93a91c0bf19d1b)
(br 139
(k 8 12 0x127101c74ba274cbaaeb013aa379bd98c9b2710b2728737a74249117a7482d30100f0e1ffd3601331fc1f61ffc1fb4d82dc46c9d046924399dcaeab84b049a9ce3d9d0a239351b0a2be3b1a9c40ca09c7a4351b650cd4ae932a54012e8d4f4eb1912a12d905db2ba1b571d0253271268e209e92090e391b435506aaa7f2495d1a0667a0e2fd83d354ea357455d93fd8fa2901155ac1feeb4823ff871aba497452b9871044383976ec5146ba512873d34c964351ecaa83d33e4d486416bef21)
(k 9 16 0x13666d013664fda3ecbb049949f26b3a4552b904b4bfb27589f904c6a956e362d9d5d67f0385fdd96a7c1b16bf866cf1583875332f82d061c1b0ca64d97d27e4129982e3c9f232b8c7632a0c68b8172502d554a1ab6482652b311bc0e6b5295d1a195687841137a4c63a47482120f4ae7fb1b194251084a955b3fdb0cb45c6f238d43a1b59a345b531bc5cb304a6d5c3c251d955ad64cd6c85b957bb346cfa30ccd2a8a199c44c5294c951a1095cb25309f18ec451e86c2c0b0b98846636a914e222a68787a1b11af422bf8c5d4de64119895c5e7d0d84c2e5ce0ce8be3d748044706637b92b04c64ae7203e7dd2d90085fd938f79081607f7b3d34a3781c022288cfe72711c40242438acfe1908ae2996cf7d28d6d3098c40ff298486a6ec607bbf3ea538af56e011c8270474891083c0e6a9152b2e2386c4c1a9c5e3a6b51c53f1e17098fa130b7f02d860919ab94a37feb4ad30e96d4267d10948de3d0e8073fdb8a75ee37c882704164469f33748ec5c3d010de472b8d914461e148d4ae47914525521c0f957530b16c7d269aa54dc1d0d4272a4571992d5d))))
(k 9 20 0x13ceed3045a75a0b8aa2282279c4823f90d34223fa4422621dc9efe5681f222366e09e2e862746c62824713c5e410249e2e2789fa694d0ee823fcc9d46c1b49acc9a0120889bd486e9f1de07e9bd484b16948cc071a8bcfe0e8041eb210caf72a97381c429a0dea45c2401c9a6f127f410ea6e36ee2a4537e0f0d435bd5b8bcdd3c4f348537786d3c914493436ee6e34a09d88d23438ff2531a62f5343a74555914d0e9d4d13cc41fe8c40e366e469de77caaa08369304f37531184884821e222a06c4416146b311059a9ca344a23ecc368d0f0ec950b411314ce2590bf41c4a4dc2e3391045910a90cdc331b8bc4859298ccd462571b06e594328c2a331b03a76ae1e1881eb31c92c5c449c83c2d1a38d1a16b2260fc047605504ea291a9de866e5cb9d7a07530a6230b02cfc431a8a4dc4c8dc0e86350f1d770590bf4dc16a26d132591b95474993e80e37450d904374b17b2c880e6e4eaa7660b28f9ef374324c390e54c9e37552cc469319891104412071590ec91a1d01ff3907aee2522518ac3b234855c8d1185a45642d4c8e326251f4461e83fbe20714d367643832220d54cfa5e362ad9122c7466e529154648ec93426a980bbf9689a1748ad6b48c1511ec84a8b854770aa55b33f6626052461509b1c6ac9b202ba65560c3a8db326533730424cffa6e13157788da424911b8891b10eca7582130bb9d0d9a52a6e12b543c37a91508d46d90a21560c3a8cdca6132d415d))))

private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000001000040008004040000000000000000000000001, 0x150000100055d5548000014100400000000000000000) :=
(br 100
(k 9 21 0x1bc1982886e43c6ea10321e198588c0c184de6e0b0080c140f537503c3a8b07faea67a054d4aa31f04fd45b04368107fd3e0a3dcac322102dba2f0d9a8de012f4968a1b755f1f43b4223c309a7231039bc1d210e48a40f6964566f061ad39399bc1d11dc9143f22f98cb85621043023aa13748c05190309a35253ac46320dc14da252b751cc969f1ff54206afa73450eee8fe28a15b628a80f213e8f4238795e6259ab45cd53785c0f8a8615c5c6e3d628d94218afaba1b5b5991c7d3c6d3b512323fe83bdd0a91f2050fa866d18a26bd4caf11a8c0d8150cbaa6aa028314b9b43f35e532b87c6d02abc858ad62288c535d14d5ebe05b31106c8e15054ec229654253058dc3e6a1a93dd4a1072b88d741936804c52aabc8443298dd8b121350c144523f44f9188f94605b3115107c2fa98bfc460a6be2251af0fa2f614487c5451819300f965268f4372b10c967d498dc4b0f6f039144d0ec9ad56f728ac02b78649e150fcbc4460a8bcfa994503ae82a5d50f48259f5bc8a071500d742c051b9bc9e157482d1caf0288115028b8bd330a95eea16219d80aabd841f2579450c0a22be05c764d332288e5750a781c4636ee0bc8ab91bcb8a2ae11436810fec2afa3e0fa9a374247a043e06230d4170a80d5e8a2306fba4b5788cf53c1aa68640dd5e32fa7a0c95d5e5e175f5121b57a288c44d3032370550bea647daf4080a4b54a647c4cbe88d4236ee00946af2140932a31f938d)
(br 160
(k 9 19 0x1e8033997af8d2110101f9694505b2bf46c9626a91341f90e39a011247ea5a5f414252481a110513da61f371504a038f4fbc417e41f61299b08260e0e69432357f00dc440a545f938a1c15ba4a89cc839129a8cce24f02609eee98eafa995f0450e33f1bd0267f17fb8a867fa150e3603c0c4a5e1bc84b92b011b917f8c8341406c0a2f92f97eca117f4de132f80a2b0ff4bedfdbd1501c761f389529f129b4be0474330be040ae5d7f27127856660605fe595b4385e0302c09a6d5157504a6f050a835253794432ea4f1f08a282f154f8353893ed3f02961c85c02026773e011d07fd3500854228a1343a259a47f675051f2f42a451b03f0e5b40b8b9ae8b20303fe692597b34fa5485f7a2a7100eb66d1581e086940e4a0384544255b159983d4d18a3f545b439aa4a2b368a22b59174e71e0fb17ce63d274bc36e20a0c8444f0669e1915de9f5422a6e0091630b956c0e3207ea1c21fc4ad31050a9293c7c3fe99e6626b344cea12b8832066d81430bc117125a44065684c2238eecc82c08cc8cc042eaa66411433723)
(br 92
(k 4 7 0xff055bb3e0ffb3e996eae82a86af)
(br 178
(k 8 17 0x3fd37a340c623b04c222b2dc6e0b228ac743aa3464211283ecd44539874426200c42ff92b8fa2fcc697f2451b03a220748a6a0f83422e6ba1b0706a3e030643ad5258986f1f2b92ddc132586a381304c3c7d0b5306d0fd503edd407068c5d65c835b42fcaa484457c035765d5e2e9081e371580c1ab606a381a3b058457c1aad834226569710061f2ba18111d3499754048900ee41f10ba8ac5b15a1fef88f8c41d32858995e0d8587ddc25cb66ffae49574be7703fa5643894565b21c32bcae5d56a6c44cc14530681e5fc81f60d57061496f038a71a220b2bf943834bf207d8c422ea0285e8e570ee13470cea8de0707d8f822618add4c310cee4c57be90c0cdc8d078dc15c2c6e1f0577014446f4fb34be062e8ec4ccc269750cfa1b4f15)
(br 76
(k 9 20 0xb76ac15304d22b52974c7608d4922130b026bb5697e47f1ae68d8960bfdaa6a8a5a806c240aa4163ffad41aa6ad1d0ac16a907345bd5dda8e6968606d0d22258d59ad5450eb8c784559308bc87d32f4cff43b94b22ee3c3631699d86a73d54306daa7313690d28a1156e012196ab7549bfd651e5eba417c10057e54032288616310084754740fc8b28769298d8665b15b5582e7326aad4aa0b83ce3520849acd748b8bce917808b6a95a9c43d65f42174b554a6f398de0b6fca82e074d0af0e43d6808be8719864331da7f4ea43b68d8060cd0e361d0fd8446f6d02cacbc730bfcb2ef2989d1caf8067f350fd80f6f0bb68adde7cdf0694cda4b81ad6b31100304d1e5f95fc8cc3d6c1988cd81a117129c755b098586652bac083fc4ebbaec6f2189534b71d1cc19774e8543a3fb0dade257500a6118b74d42a0142b52137496ab661b681c741d09854bc0c039981f69d2747f675334ee1304c0e35dd234540c9e111b06ff11897832061b0886a198185ca2117527a2866228756c621129432317507402dd514e61d50ea91a490199836732f150104ac34b288225b1fdd43a0ae23e0e61b0f0ead9dc6103833866a4aa95fc870fad687c31fd8de07df1352b724ba4422ea8ec9a3b9bd23522a49afa8f25d1adba922971100a7d110577ab7430d8225e2add37)
(k 9 18 0xef90449e60a842f3bd4deadd0c967d00c373e04e542a0d08e260d4c9782603238be034f91cbc9aee17c0647771aa2836e9056bd6a0e8bd5ebe036a75fa6007d8640d3a554a8de092c4c0b7482a45748b9829a0665526afe08dbbbe84d0daec5c1b1557cc2164709d1b74999f5aa4d0f11f600e99525b92e3dcac21a01c42c20d8556638a549a2faf063a61a5d9c436a2a65a86c96b3552bc26996b1114da7de1ab4c326e549345e1e887a947af9f46c150d82a5e16046a41e2f0d06d1e8e4b77430227709aca7c2a1821574aca69c5a6196a81708aca7ea5f447966a4610d4364559699d81a2c8d42b762fd503c621b08835c50da41417ca4c2f4b03a26b55487a456906ddc098391c8a774b051146f22814446f1d86c0e0288915dc3b1e8bc961b03898a8220570e999146c2be23100c360e013a444149e81431f))))))

private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000001000040008004010001000000000000000000001, 0x150001100055d5548441014100400000000000000000) :=
(br 160
(k 8 18 0x11f25330832dff0678c1911c32c21e5fa88c60cc59643781c64c6a61bd65846b128651e73019bdf69c3593ec45af8b47303fc7f25fde491ec604b1645bc40f93328f5d025dac264fba7990fe45fe1591c661f59042ba6309b7d4e0534f1e636b1b5641fe9b4a23e4f934ea403929cca2125b43fd28864ac0b49a7f90be57fecd1354bead8052516dad5a1881cc2ad1f03ff7730b4bd3103e57e3c07911ad5a824789422137d0da0ee30782c0cc843eb66113590141d21eb60e5d528666b3b0a4063c2919ac84437fcda51489f56cb2131f27ca584a3f1c94cda113fe94e1983f4e2bdd0a432973a9244a1f754e66a3a87d44252451cea7303c1c751293ee4cc977281c0656b607d4456b26e4582883bc4e4da3f16c2e01251ff63c827d03b058a54564da3f1287d16af981)
(k 9 21 0x11e510e41e2517f899392a802170f92a440c8f43e2f9be41edd209c9b43b0b87c952386264ec020701d2e91310fa8a583ed301733e217c85fe59305aa450b76f1f058dc2b592af8be87d2f80d7a2ff0ae2da61f93c48a27db040307e45fe598f17ee63d478529719956e4731dbc47d39908f4b41c0c8791e2e0cdf42f9609b82c878dff323e4f905ff7d67f85f399841fe8b1bfc2e8fc90517c39388398f2587e462718532b3912cc61ce187e4625a23f4625b1b38d266d071715c6b47185541fe984aa0b8d456ae7b1550266310cc1ce46f0d87ae359510b0cc25dd0392c7cf10293452a24b405174940b57ed350be21b34994c960292e2dbc5f109ad5a932d9980fdab82cd6b20ee3cb2a514cb2d63ad6ca617f9652d260e258f87899723147a447b09979f40ba2e1f133d9a9bc3fe1891e2e030f82e0f01c623d8f4888a07488f9f54d2c1722ff789698d0b266e9e0f8760e1b3dd48b2769643c3e17a6b1e1f488050a5cbac2655288c4f69317f9c8a61f078558f0f9646333fcdfbd059f43e267296499b80e1b2a884eb2955464d60a22214037207549ec3e23d22961e14d66591daeb042a8d41f9171582d6c6f6a8649a2a8ac2bf107e56df4820a498741fcb4cfa0a07372143559a05ec0b05009520f073f77))

private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000001000040008004010000000000000000000000001, 0x150001100055d5548441215100400000000000000000) :=
(br 81
(br 83
(k 7 14 0x30d5c0e2588caa2b2dd5c5c03116ae4705489d2364b1d878265b95c3b258d49f20a3e14b66912f9552466008ec1193e79d728503a88361e1602de207550460a414481cac326e0292cfc3b1f4f1237b4f)
(br 125
(k 7 12 0xc59108c119f894843901c884a6a2e3145edd23378c52cb040ca6018bc8878374de6f8a6280c0f90668d2cf68a3e0d4263e5f3b03e062544944723b3d0d4573d9181c488f942c17b3e9b86a393b1b)
(br 142
(k 6 11 0x9738d18821b48972517125224ac0f80c96b641190991493ecfa0f66522465507fc14410f81f25107124f8cb8f5224a44958f1c92583f469119c55d)
(br 160
(k 9 17 0xbe03148cd5981014252883c210314adabe6652d220810fe41416b21a8dfe914f81c7d2cf46b2441fa717fa08991d81f23d4b07cfa0fc8e6913e83e5348c0f1828321f00e7d0d58e0414c30b02c3276a207c1f49056d014c699299f491410f01c324b00a7381109485217008f8811c9446bee47e80a0e4085c0e567a40a443e824aba3980e410bb8cfb326301c52034ba385d25b19f4de01f34de20af9cf8cda423196c5b6d2b12e594097cde96039bf8ce41c41ccf1ca380ede03958287a190b510290505a38643c1a9bd2c41398713990664f414079aae46261958b87c944c7d6ea844b6e942731ef480a360e33c72cfd2055b2e25a8564ac288e4f4fa1b50b782912d087da607c5fe8393ce1ecff6f100c0320bda940e28914562529c90d68b991ea453e1bd3e520ea55d0d6318e4ac7b46191f92e3d9c9ac8a4a12b8c7e298b1bf68b6d17324ba030b8643c40965ec2c7b1294516196796c3d5d0123)
(k 8 19 0x7284a39f10157c0cc94335a5515d028fb34989612b34be3d0553204212518c580a231e8646c5c258ccf47b19af8befa248c4f60157c466f3339039593d0c86c46a216094726f3dbe8d47c0f88c060b4705c177311928353788c855c0ff814990b91982fa361094526321e30c1c6a15d244201f95b61a44cc763d3ec78473e098640a912b9c81b48a4884334f904418b0fc8c4945c0703ab7c33318808ae0cca70226238a4ae08fdbb60c79f53e7a91050b0b6a6133780e91229f40723a44994890ad84c1438adcb60a130b928f81782a4c0311a944c168ec308c21e9178ec011d99826331d8bc6c2f25906449423598050b9782f0d5c21498c8789101cccae1e3d354323d0f80862763dcf4321f0b515d)))))
(br 142
(k 8 17 0x122451aa245e2aa1444f605096e9473a475dc632da3c1a866295c9d4f15687e4399bd724fba73d993187abb7d4883d22cca448c1ff055d05d45038fa25220f403fd9e8fd03aead850cc905740e3e1c8a41f126a0f8141e128a49e0f474280f88c7fa3550cca3c822b4352b0f82a855f60f5d1dc5174a1007e4ccd098d1cfa448bceb9e18a8845239bd1fa338a31bd819a10893c355d0f69e392f1d1b)
(br 98
(k 5 10 0x31ae9e811c5082110711ac8224f1fec7c02864457c5e07d2c827b771d)
(br 144
(k 6 12 0x1dc392381445208c4bc1b3d11b1818dcf8a46051b28436c101102e74cd0a2816b3045664fa904d04010bff029fa10b246a1c10132320946051163608daf8c11b2f1cf4285771d)
(br 160
(k 9 19 0x7301c4f9444ababe4082c065608945bcf40fa08732082cc827e91c0c3eba4f08a28099f40ecd052a41e4f2f1b00c6605389742251a24369e8a2e8668a117308147e98d74fa248acea710bbac17d02711feaefb9294403a8ca20a39211f9e9a83581fe4fb0fe41020ff27dacad9ba1b4143e475b57ccc89f4d0ac4a19e90561928a983d7c479a97d3e8e2f91c2c5f850f898441f23a253c4c98c99719c807fcc8fec35ccb4d93724fb01fe8b14c0ff4fac87e4070a4dff2b0c8b605e7dba264289144df22cf8139f0a66103fc9f732d7022648a9fd1f4b03edd1ff52dee810287fc0c8ac6a9cee5be2922adcc98c1ff04d7a00c4fb13050f6252c4b4c87a459f00c42f71e914da25f12e726063d743c44a633d07b748e066060e172883d7d2c0bfd5a9792a908821251c87cafb07aea093ebd73a241f944b23e1087d6d5f28112cbd41408831223a14ba3e1784c6e8e8474018b90201f2ba819933088108b844e4e36f2780c1b2d80fe90bad9ea5ad0f02e260ff814821f904c9e9931085324f1a699529093ccc220e1bc323103d3c2332132f01417252881c3189a69e9a81fc8ffe9a5f2e87a1b0441f20573b567c5914a5cda05a88141b4b8060102d6b5845046338cda0f12ae80aa52f02e050141e255d238044f23a045e131b6b2c998721b178395d170ac0ff1781cb84664470988e394d094a26f88ec6c9055d07ff4c748c4483fe0c8949e1fe89acd07188d8624f318ba7d318d83616732f0647e25450364a631ca047e230ecb929f73d358d)
(k 9 21 0x251c8ec3e4102b04c32f86c0960aa621a3719b4362e01cae0a034286c3c0946a474283a58f828c0815d2961ca386d0a072174b144cc9b021b42af858e8061f0d83a1b1185979f461902192b9042c3e7a2f88c7fb5e9bcbd0a1798d86cd11a280997ec8a4a26554e2230500c8a254b00a4611ea9c87a392298c0508c4e7c821f90acde73228f41c0503d0382ccad84c7c2281c033320e9ba4762f0f04d02038d9048a02adc0ae7552b087ecc151a8fd039e858423922989a8212b818a409806458f9938cae2b408ec468fd0f45621071718986130d8574a161ea7c7c3d2395c1086656be5722dd2322e1244c66472b858c45730cd48a3e721488c16011658659b0e5c8aae15c3e0a098d8c8780213124460fc8cc622e098045242118d82e41098f928e87a210b913118296412ba4520a0e1e1f03e3a351d23a766203a355319014f43e16a2ba0143e7a0fa288c332f864211ee236682b743eba0e40e23269f4157cf45d2f228c63780a16395d228725e366a1c8363901cb866013ac6a3e7a1983c0a2f210164c80d745d2c9182884131b5504dde1f2983e0f0da28365e0286d7c6474440507d472ea7c152d323f0fc3e0e1181482f7304467b8ed44050f5d74a140f00b0300ae80b0300cf904140985d2c8302be01c563f11f3d08ebb85f388bc0345af4744c2e8bd2c1abdd2cfa261dd2e8c7c51af474228745c7a3b3906608c4e4c7a72510723c488d350222f2302246e71d131b4f))))))

private theorem closed0_33 : ClosedState 0 238 (0x200000000000000000001000040008004001400000000000000000000001, 0x150000100055d5548050014100400000000000000000) :=
(br 162
(k 8 15 0x3e7bc507c3606da4a28e2b61bb9d62200a7554894a8bd3a05e743e7a508dae96e1782ca2017700c34fc1d8f85c1f3d9b8041fecbe7a2baaae92817afa558cf6556081a555f98a03ef4e1c44d35aa041e8043f2faee0a2dc5e02091dd8a0a06ed25d40f78ffa18415dc260ba5e5f289fc942205c5ad2244a3b0280b5aa6408de2cc308c99987e5f11c4a9d258ff54255b97d26213318b5aa7050f)
(br 164
(k 6 13 0xfe534d9864d0b94c6f1dd1ca6871f4e8229d952dc225129a18220f90d4c1f875d37144020d3f17f26f198424b739ec753a3f0f00e1708c4a74a927eda49d0785cdeba1f09)
(k 9 20 0x351c0636a85361305c0205491b7ac4bbbda5366612e043e0154ae928490441b734e0f8465d44b5061b6daaa4bf63a0309552ba7a0141201511eca22500cb5b4843353a5c0fb0d36a4b05e308ebf92880a9d2e90cf65a53998786d690d21f310583ecfc14889dc1106a04089b4cc773661051b4620b3f05c94ba13550762501c3c4c1f1283d5f23f05ffb047f42aa6f69a9c0fd15817f8255b42ba6e6982e4b318682a9912cf0147a211f80c7b168783e50a11485b92f8d4fea231035b41bcbb14cc440501fc9be856a6e052187e5dc9b16b429b372843d740e8ed444a260338a308c3735a07edf952ad03f45fe2b185ce313f889da0e9997f5a07e808a11692c7c3317e45a36893b03d5a166d55b360a028ec4d828ec5c36718ecc435a4a14a8fc0fd0febea11f8dd2a963bc7fd159b8c537ec2d3b92cdf9d52a107eb48d211078284b581aa7619dc110440c8e69490168e2102ddc176795cea1a3b94d5462884666a2202ede035f10955278c00874121a60b2e1a21c518a969b29ae84c941988452221481a4340e294c1605a493aebef051280e1d1be4812b9bcf44202a20b8bd1e8287402d217e5dc167e0052c10ef5a4973fbb8d2420a12c3ad2130b9286f0ea881c512e84c94f67a15f6d27e3e24b7d4e10c7d122b1d0747381c7b8a4a2b5101c8e2b0fbb8171f25e241f4e9e862071b5d0f4626b11378709fb77b492c0fb3141a06b141f70e0446209496d18a0d07d812da7e62a9c5f4b8666c15e6daabf916869bb36b76b49b3480a5a1a3a069dcfc261e6a9bc5614a39b8088e878df22b238842681338b)))

private theorem closed0_34 : ClosedState 0 238 (0x200000000000000000001000040008004000400000000000000000000001, 0x150000100055d5548051015110400000000000000000) :=
(br 68
(k 7 13 0xe94a9fc1a5f1b5ba6f2fb0806192f8acdf8a471d02456472f9787212c8eca9d2f0192aef1a0e4952f9d8e81d3b2f69022961312a22234441226c20691c3f489b8041352dd2e41a111ba75ec1fef52d325f2f5921b9a8e67f392f497232a259789aa94f819c9018d97c1a0c9a3dd1ca4434322234a38b23594ab46611011dc523)
(br 92
(br 162
(k 5 10 0x7b2fe29847a4397c0a06ca8f58c12f938a4897d5222c66ac12548e034b09ac69977)
(br 72
(k 7 15 0x1e6d048181c9091d03c6713683a190ba443c5f168667f21489c49714189c715442feb15221ab8a043419a4da40bcbed2c91d2118a3a1d717265522027781a9685c132e1901d8607eb480f121bd86070491d22fe8934c3e29b87fc524432c5372443c7f0480522723511)
(k 9 18 0x1885c14f63a059687e3d390440b1300b181e168660d77048b2260b056e81a028346213597b0242ca882d5a6105c3415ba18414e226d2d60b9c3177706982354e954449f1a86ac3b92545e5f4e81a6a220220b72023f8a451a90b03422088cc17e317829ec171331598703dbb4c9bfe15d396856f607e80526968740ac15526103f70ceac6997718c9a0eb0caa0a42ec60a7b77154d235118737044bb844ab930e6193084721ba041b0b078a7c940b04d21fd050be1e0fdba2e05870d0da0a409b4720c878585c4c4c92ac16329cbe210c9aa74146e13f695d339118b0bd031fa7c023a324260a0b0489d0d111ba6a13368ffc021a9b801c991951e23a4b8323a9dc908a693e03324be01269128145325cc75ec7f088121100bd89578cb8fd34e400f24bebb268496f8e407ba7ff1d3d014166a8b80a1b22864163d9f33c050e00ed4523d9ff2ad0b808680d050585c4c295e8f451190ac8e9f12c39b9689a2685e4d318db240d85cbe0bbd6b1d11c529d488347f399341b925d9341703a1c528ac329c3c1ad61585d0e0b17a4a0b07e834242917e4be9f179340407e986310ba24471592e0f250970ccc0c65c0efe051e864a5acdcb43d4e8732d4e8b86c5c8df6408ffa0de34513a17a7cf31004d644964379643e9f25029af61fcf6f15e83e5a66e83a8a5e3188e054e9447adfd3d916329a720d98c7e5f1353ebb3d8dcb4f12f3569c5)))
(br 104
(k 9 21 0x1442e11078530f12be9d27f03902ad332d43c3b15b243fafa3d6412620b02c05da86d93e22b01e9d0193a6fb5f3104c581a09052391d1105873b51d82c0b9de56b0445e8b016bf830e0be4d3d8e475d29dc17398c3117c161b0ca9db90278864be9dc12f7d0513e6eb3e7056a2d4720e3fdb183e3fc8ca327f60848290ca0e09171880c3d43a9c32160a064143cfebe4720429a1c15162edd108d501f23b5f055db743cfe17d0ef15b829fc1e1660a3dba2ca5c19096fe8f47cb45ab07a4163fd80a116f07fdc129a00a16175f3188f3fca04b5f40b9d98405428890a090b1444a030be3a2ff05d36b3032a0248eae0be47ab5390123e172503231091957dba1e5e964a836fadd375024a97c8e5e3d095f594178283d2c306ec5e0a953ebbc68213912a04168be1c14390291a162561214194085c580908c591a390484584c40eb78c4122b424b28b6b4693b261e24d84053988746e08d91cbc1d179e80ae50140fd498bfa122caddbc02c39859f67b2d1f69112716508d1cb1ce93a65b54091cbc01c159485393d17c5ed5067f81a757ce76a17c5eb26f80c2e59814b1326bb56900db5052585ce711d766f3db75a497c6723283e6780eda336fe85ed46fec08d273472512c075f4b83bb53d06c843986c14764add0ec9672a23180abb2fb284a7305c853b6a1e5a16af40196b8c72df13ebd268bfabef15904828a27f0074ff83f41a99d50143e215e80a251087cbf6b296dd1fd1217812963ed21a496761b4efbb50be1df387f257ead41fe960a06c160e3b7ba8c08e84a165769f4b4698c25829c55fae5817dc5)
(k 9 16 0xbe4d05a455f17868c504c8884a24dc93551a0917f28d3a9545515c125a45c90d01a5ec9114b00c8a5907442bf0cd6a341a92e3445f40e8bd82c92b8681f4598d5a0ac757ab211c954be8011d1787fe91265224fd0bf645045f7252c3fc8b5827d05fb2688b243d2f968aa0d628b4043fc8b654a912c6a571572445f565ca1f99b0f63ad34a8bcd346a2c5f821940fbc5178ec022d2ba5c08de00f049abe16704b4b5353246d23d39fc1a036fdca458ec13925a0349b861bc8a0dc96b9b116a51a85cb26607d9a60dc181637705a6fb7292d023d8dd92e725d38f64b4def8911143ff1e8eca25f2d244d6d437d88a32a76058ea4b5c9591921f906c2b0edd402621a5a8bc442f25b2444b2a7514084fb936ae52dc58b0b4a97717ac32d3bd8a961657e0f394b2a2113be492e9c2f0d057f91f34e8b0681f61834b794b3924b9bb56b6905fd204426a4a88a5ec75207c9a07c525b82bf902c3739816c5549bed7f26092f8c1c9702f99a2b1d483782622f8048544274721dc5636a954a90fd222e750095c3fc804aed2963547a2e6917e0868172891616c60d348bd5f1c9a6f72d07dcfd3630e4f12d6906e0bb8ae258ea743681c345204ae40e1b46ab83ec4b144c353997bca38b57330ef763d1270496420363b821b825c6350bfaca96e5551187))))

private theorem closed0_35 : ClosedState 0 238 (0x200000000000000000001400040008004000000000000000000000000001, 0x150000100055d5548050414100400000000000000000) :=
(br 96
(k 9 19 0x1dd661e8bc9f61d09aee2fd51247708f1875788847fb668608a0314d6d0822e66f03b8a034737114d50480a3718a1afe4fa02a846e0fb510b65bf19b43fb01feadd6c6428a280ca69203eca5d4140900413424743814dd743f8480c0e052e84c3736944f4132f0ae173f934240eee032afb0528a2a584b22b3cba1fd239ff4770885e034700fb874586445a6864812da2d2ddc11f2b6324d03e586298fed74813b058d15a135b9bc64a209a380aae0badca20eb096fe2890380aae028de07771780ca21347d50f10c0926e283aa1235145e3d0f51a455fc8ffaba3290c4c4310c4cec8513fa01c12966921899d813691b07d9288d3aadc148102e9fd5b9d5170e8d24a4f0c250480c4c49008240e924da0a0524b0e6eba134691a133bc50fbce7f02974260f1da890e3b3596d160f1bc8e513d96cc3352938ce72ea24fea202878e8a26eee660261c1e078ec5143a04488ff212af9254b1024f91247662a1c920f1dacb4828dc218d5020a0c86b019f0a50e4905c5074526f05c4a8a573c43c62927c462510101ae84e9c238075b9091c47c9b7158643abae828de2c511d8ba6f261b814930380832361b8b60a1e0c9dbb9682ca1d1612012d1e9f48600a885a0c9fc246eee033f)
(br 84
(k 9 19 0x19038953a09388322d3ab981219bac94f121274072d57c301b39e781cdeb606b4a290cf892819e3368da4971c39086a713983341f26a52490cf18951f14350c8090fe91c35f11febb8e23d1f994e6a210e491fdab864877511033e20715c320903c3f4038255c32cf9065d42eabba4eb666d134fad51d9680e1d24acd1c2f2e81c5a4d01c0ff51fa3569c7848123d03348ece4650b43a5d572781272a2048123a7d788b608419d35bf136828f136b77d43f93ea580ad2449b5d6331683878123eb148e2d134e21b09025741c2ed281c320ff1251304a47349f4d4cf2891d143aa39444b5205f3d1251199141483c0f27c978eec14c844269a2dc6c023f2d6a5f4629496f88283237097b02436653998a5343bd8b510849a405349d89873050e60ab3454749876329c9a53cc40103b14266285c94da7baccde450d9a44a5a7581)
(k 9 21 0x110f4088d8ee4b041b609688ac17703a2265024fe4716bb83a7d0886aa3d2328b4bd2e44251c9a446e091c3a071c98271398e6f65a350527c0d494fec17a9cd340be4644aca0309017cf39a424070a470fee71d328e45a8dff9a69739f414b412b29fce60e8d4d20a1acf9786917969d5cef501e7cf4094f82c094f9d8bddd2c4c3b87735f55a8bd2d7ac13151e05ca56d4a52947043bfba596896ea51944b67d03fb3a828942f4e23d2972a9414b53a1ac384b1b920d45e1cbbfaa5c08de4901469077a80a0ea4c1dbfa5a75031f5058d072e90f47f62d3a8623d713501634031e81d39b880dea5a77074b131fc327737874070c9fdcc913ab05a6077b45f3269872144d42e08bd05e5b823ad2e513095d0bbc90ca2f0ee29dd2e44fca928a1c238b546259b608644bd1a94512d8a7041ed98a2b66aba62944fe470e9dd0e194b9137)))

private theorem closed0_36 : ClosedState 0 238 (0x200000000000000400001000040008004000000000000000000000000001, 0x150004100055d5548050414100400000000000000000) :=
(br 160
(k 9 17 0x529617008e4061cc6a1892c083c1a8ec95c4710328c6c4c9d009da714e8040e76a75121b039ff43c0f391e2429d1c8891892116d274631d9cc2208ce8469626458d08e6f12cfa6fa3079a82f0e89a967d31730b5d2635ab28e20c948350d15ba87101cd4ea2d994e8649bec0ff4501de21d09ae8b4019563031a4221691c4d024fe4a686b12af863ad3f0344a89750899e250957fa11234ae5c2517ec56a336a5c224262460a4847e19268c411da81c424d250ead519108a44a4d0f159b50c078c44c251c80c1909432464347e83f6132467d219298cb82137868652e87110042547e8c5d46c14a356a3c47c90e5b2121e24ff2096644201efd6d5a10a1f9b9189b44aa33482ee626ba13a5203c91d6644b12cd70ea30c77eb93aad89818dd8ac03028a65c22421bad2304c1e6b12831250fd83105026461e1891f221252784a870453d8d1f7602959b50c241a6048e19290628e19973a846226d1a496dd0ea110d4b8848919050070d50d6cda0a09230f0da0f11b192cbb07b480a43093f0eca6118d15)
(br 140
(k 5 11 0x1b55e4c9184a030998826150bf29230c621b3b5b44c2a77330c4caa6160d)
(br 96
(k 9 18 0x320e1e2385828ac058289d01829580b67a5c02871982ab80a4386298190f0ae36160a148ac6a5c8af0cdc0eee1183227ee9d261e118d4de6e1891f6da221681d0188d0d3a018446cc10dca9ba789d232be4a60cfd5259256cda2990cb43c113bc84c41434279a41b12370281206415dc1a3b838781e051bb0cc4161b809f9eab513a652f5b8b40d889145e064d188ad0c1d14e54962f007529f29a78c6269ef1e694349bb9b86a0fc80c9e1b444ee2b09eb695368aea50c4b12d34c6319310c353e08b484822df69a7c3561004361786c0e3311057daf0d58225cae0a8f5d348dc5d1b8885d1b02efc11377d004060885c1e132649a1c178227fb936784a78560bbb8dc950620fcd7828dc449ea71a10c8436219189621803214b4a88cd2c35e176f5821fc8bfa698d13)
(br 92
(k 9 18 0x188343fd8bc57ad03fc62199655a175835a7709abc0c595c84f0c13248ccea36b64fd82f8b434ee7593fa3303e9ad9350c4946b6878020ff6468753235d35d2687ec2e8bc865f1886cd400a8d84629215c321d5d0dde86a134e97636ec19274265d57c6b6888ba5f159739e752da1c1fab9682197f281f245088994fde932beba062395d4a361583fac3310b15cea294e80e6557436261f90385d07e55e25d341497018d9d44c3c3480ebc874e8b804cc09a78955e3303c349d753116cee870c44c0d8980ebc2c5c95c74ca454e86c31018753b7609a353ada22004bc360c80a59618949e1e01014356c1886c149625078623f078949ec77602c1eae2d9848fb496d04c292b8595a1872a303bbc3b42fd1761518140e570f2ec1e6f3693cae22098142208ab99a1c6a83c05610d039b4392b31ad07fa2e90d1abd1300ebc0e158fc1e15d798a764c242b05a564d21802320a16d78ea3601a4d5e9e0652687010e75e3622046552c1aa68c42218847243508cc85b158c4d4c32f08d687127d6a4c0211875d37)
(k 9 20 0x44ca693b806115d02e720fc81e1700617650fc8bfc0f0b8ca1f94b022064daf435e91a3908abe54af2b95f2a578e52b12161c417f4acd4ca86255766a65890441e4208a24dabb6115e119573310746c131982c6e110eeba07924560d03a1c22eb19a18241321845342bbb864211116c3c0c2d038955e1137353981143098095d0941e39068744c0944c1a860957514b4226a099f42f110bf66d757331064b61115c2c47e8160f06e79b50e330448411008cc160d5e2c64b7703f340c0d0882376453104d350d9436ce8d48d2d8781a620b0741e191bc2df413399dc1a112b87432129dc260b0c8356c130444a4490986ad5733032570fd8253137e783ec09fa83fe57c906e2157804cca9c97d0d442773795cfa5a0dc94be2171d303442e3188644a37bb04a0ce26bc6292eb6d4302c6f110ae11038c57fabbcd05e1fdaa57fabb77091b05)))))

private theorem closed0_37 : ClosedState 0 238 (0x200000000000000000011000040008004400000000000000000000000001, 0x4150004100055d5548050414100400000000000000000) :=
(br 84
(k 8 17 0x2f1ac56324d488a21ff81f2250dbd59a1b41e2e9e11630bcbb2ed439227e82e194f1fc98c059883c4a260ffc5e191b9901c341902eec0b08ef89694328749a1b8f0bf2068b92a264d0d8fe419a5358232105b7b32a965c36328bc849427cba45e563586c6a9fd7eb46422c60a668f69a871ac190bfe65234231a64fe0321c553c7f11370bb15d68570e26ad9ea2a4a97dc41522ba0bc8a32a510834231c8dc0c073f8344387414c4061fb1bead230280318918d40b4a0e9145fd63479322fe91e4517f58c05a56526646ec033f83421496d02cda2518c8f1a8956d0e4ff85fa0a370c66ff232b4b)
(k 9 22 0x2d4455f5b01fd3fc94c4d095c50a2f8ae3c6f014644a7f3fc84d1d178ff20ba9452031b44417029990807128d6505a0a0b7a4528d170149a620b97b9899152c21488fc195ab7cb65909ab47f18a642e7309a24448ca680c42523f8a4560d0c932031fc075a6e09d2cb8fea11fc0a910a4062b6bad05c4c37948e41e136933017fa7d1472fe0d2c93e1b05e1e9a01ed605489bfd3e3f9e70bf3322285ff2cb940bb98e725fc261b1fc6206c6f65a35534c9065ed5a648196a86740186cb53a7b9527442910445a45179ec5c1317b9cf69a0844c221293492f61245a45638706a94c42f03652f522c92f8177f698bc269a0987fb57b4c989cec91b1fd761b06426069f01426655ea7c45669cf2436be1440a217f01852bac4ce6516b194d046558c37fa441ff5fdce9548cc8227f02ef40b08ca89a58e91857d83d460d2461cd44515a134cb78422b079b40cb4e231a440d0a4be713a846b6d6748c098bc467f1496a74074e8d45662084de192d4e842fe9ae60641a2604d1307190bf2172b050b2331333c712919828040651864448428a5414d2370cff07e54a035a84dac8c128b8262fda6b9bf8eae8fe913d86a84d36d47f204c0a2280d3a655eaf93a054db54a8f6bd1ec06113fa291b180a018bc5a420e894958d08c5a2f0f131fd5a0506a454d2c0884d8c960bd8c96b2530f61363258136325b594eb50e0d9f1229622644366e044dc272a0527f2596da9f81a134a9143f0fe426953496a694507e95abf26c7c6836632687f6bb0bfd3e474209853b50997a1307b5b18270e2454c26594686817cda84c5a23ad5d15))

private theorem closed0_38 : ClosedState 0 238 (0x200000000000000000011000040008004000000000000000000000000001, 0x4150004100055d5548450414100400000000000000000) :=
(br 98
(k 8 17 0x10881134d08da3e40189150220331a99a4034300e1500a1919f6a4954692cc954a542a4b6905a8e876667535019fd8c1743ad4032d85b6b92155306ff0be45e7f07fda6b5641fe43fc80667242ab58f6983a039bc021fecb514190439a011d3357a3fd968d96abb258545fb6a803aca29bd7e6b1ed4b4be8259f6ec363a230c4bc4b11ca849871192c84441402e2b3702eb62b33453981fccd156d2a0ff9cf24963e9e9a867daca1c8906ab754330380c3d4ad32d005014b4df66bb53e82b535688e1e3b0c807998b4151a3b254ac795a0f5395a9f91461f4c02a84a66a8725cea7a1137150068a3d3781c019d5375a1915258b48f008039a9994ced0a4a6986a31d1a992ce6043507a742a0bfe6f0b48a2f6a87a96b6d4d6460ed2a259b0b3370271435d)
(br 96
(k 9 22 0x451e90c019245f10afe446c69f0bfc2285c5e954fa1d8f4c491686f595f23d2c4529c865aa94a9f4c319335123749bb114329529c8aa925a54d4fa2d6f4967a9ad20a1bcda0cc7e18bc21148740e9d311d2fa129b41c329a118b4fa1854cfa7a7f219b5be2e124522e3f914de0d070847f07810c86aebc6148bc039b4a44a24ba9e8083a190b8342353c0892da0603ecc287103722533064560cb7cbc681a0a57f21a968cd6c020cc5ab601442b63aa1030d28d1a924148c3c16944da0a0c87a34461604a5b2e17948251728a24661a959e846ea125d48653438cc04dd740c8cdf552231fc422395177aa331193474870683c23d3065a50c0d2697805118c41a455108c3cda0ca3cfb1aba249453a89371100f9371f9d53c16ccd2ed3250bc8a039a6d2660b416d252751a4789841b8963eb6d4a6ba7a4d888d2f60a33cdc47c88f2b1685907695b0882a050c25c1eb60d1882a346f127625a352a7d4780b29fd06a9d2cd7024a8d3b131eabe3d4a89fa2d05f911ada7c762d10d1292d207eceb03a88471a221243219a88b2da2d118281a192508c0401d6d028653099d89e811280a23191dc6ae81d81d1f29d510765127b4942235d064448f2ecf438867d0c84a0119ae84453018453d241103a1c8f126e0448c660d48c66c211838ba19678cc6e978d11ca2cf06a8d6121aea786ff1980c267b2d0f1b)
(br 84
(br 140
(k 5 8 0x4b348a64a094a26a731d3b06ff3eac895a6e203)
(br 76
(k 8 16 0xed1212a289a15ac89f9cd0f516e47f1bfd44a4575006f50a23d1d6aac83ec341d82e9c955db1a949a5a2d83d726321cc4310d8f4e45b3a12a54561d9e83ff1b0e80bac9f46f0eb506daa1d23825352b5b2f8da513d452e45adf9d711447a6d0d80e5b368f4566e07fb98761b09a1735019b42b3d1a46c0da880cdbea17fe6a3d36b7e74070b9bd7a4d2946c7b9a0b81fee60a0e9cc76268ed44067217fa71268287105348ec74e61a65e8f369c4146c3c4d1e9cc07478d836d600ff531918a94ec4ff92a3b8f172513)
(k 9 17 0xfe5b2c94adf1259223bb17089ec2d8ea1c478c5fca4874921e9484350bc2647c9482c06dbc7226971d0681a928e324df8f5b358c8ca058044259069ff0c1a994f61923c7965340d0fd3a4ec7e19351407068ac424d710521183996ec872996514c4528641c729d01c5a0b0cb28043b52988da88a2528a476072d21c52461149b6a19976452d6b04c9a013d239ccca009946e3c03b34f4560c8a47637c4c8ec98f0bfd6c0d06c4c2ff6b07f8565b0c83229178c4a5438db7fc0714865448723a490928767f0683617f972b2084ac226ba72981fb0d7b1bc10818045217189848eb292da04c360b93e4668046c3f4ea288ee2069a4bc17119684a1d0cbee98c93d83fcd21ac78bfd6c5b4794dac030cc1c227b590359e213d84292da1e0ad734e711c47e9d3e8040ca891c6d6c72968641e471acb6e64b9e825438acb40219651cc8e074384a472d178db484dd4ab542f53529c253fd4a2964852b1e27fa94f00a733fa28025e0cc94fe28b59646da5ec03e57a2f691c403997ab241b69a923014327b1137)))
(br 92
(k 9 20 0x2f5d114d25d5f1141e5a9f0563d0d7321331dd8c6bb07e67574ca32a283b67c6e0ff9a8a426ba3a7b12ed6bd348f4521a4d53a3dad0993e0d4a93e37368cc1ccb7614a2968b863370e621042d62eba69a725ceb03c7edff250f4b2435a11481108fc73cf91d123ff98c6f6a5ad2f62e9ecbb3da567c4d3419fb7645633486a2d0a67432a74134e9fc858eec5d0983fb1b52f4ed6874d17cf865214e8fc4f96a55348a192f613148f6925a0d690841a81158533a450d47575643fb58e72e1ad0e5a7e6e620752a1a4d0343f7b0b44c7f616a5416ce874ca9545d326405698ffe2f1d01459e31bc1f9038ed21ad4487881598d3502cfe2ed1fa7fd39d5d05a4d0caa49ec66e07902b2960603b34ca9d325143a4e8d4266b6912d2a328d43a0e8d5a4968e6e2680e62108ac0c034a84ca5252045ff06c68b80a1e0b13fa753701a373a83ad69adab1ce82cb58b82c6e07818eaeb8810ca8292c0358d650e0c9bec6307f92a731e93cfee201f73a1d07a0a6d21224640d747f03a1a19055f110748a9d08a9fcd2d1146352968bda447e8c4174c898351ea967c5e66099b43ff179cdfc265bc4a9d35750c7329d0e992f10ee98193224a941e0b01b34d53ae226a941e191e226c99d2645e3a22ba1ec63348177512a849f32ba278954b2a2f351e269351e80cb53a6e36029d4221ec1a691e8bcea0a7e71019033482b2805349ed3e11d508432062d9d01)
(k 8 16 0x1d34ce6c674a74ff22681a47038cdaa31b89cc74368e9769517af9e976b51a934e63883401dd8bcf564712687f27d179a45fe5a0198c2d6a9a44a194a8f5d29a168ff20e98dea0b8fbb164bc2f8ea545e639f654b7292a6f2e4fa63336a8fa5a2d8643c37a552cc625279da14050155f60f0cc562592cb93c078b8a4061121713a49a47968445e0b80715c79682e5e76717300a4f0949e66b8adaecd424a94142e3b1796874f1509b67c95268b53f323605844424f8179f47e8a2f5479abc45a6901a27e85d9e33a336839da6d78cca7414810cc563b034452c409d82c22a272389343601436633880a710fc9a4d585e21983928591c815326a9d8d3d5d)))))

private theorem closed0_39 : ClosedState 0 238 (0x200000000000000000001000040008004000000010000000000000000001, 0x4150104100055d5548050414100400000000000000000) :=
(br 140
(k 7 13 0xfeb0ee45b5a16a98fa13a2d3d3989857a41d2487f60db4d531e149fdd46b04d32d38f4f969a6a929dc998711c8e6391d01d9e5a26153b170040d89a2d1d130a9d8bcc40ff07a529c4c6770da989b7c2a1723a9d130acf8334feb7c2a0ff0266a15750b)
(br 142
(k 9 24 0xa7498741b9911a19b508b242293a86b6112fd2a46311d27d5b5d88c7f60254d634ca548c0950d6ca28a4ebb8ad0f6f75350653a05d6c0207431b12b32074e82f90894476a8b8a740b93fa07357aa9d3ab6867a00e8636129887519a1a9cfe9d17731145607045cd3a09118d26b0e06cd47a4d4eb0c8709089c85fe18c42ead7f0888a9515b886c177330c221fd9a8e8aa66be88c25a70cc22470fec2d8c5152aeac722129244d24a883b860948e9d22a505c0b92a488e1e2d944ec250e8ee9c30c9456314ea8d29a8c3a50e8ecf4a50591c911e88d4a4d252a9496829861296864951681e6603944563193091866a2d11fa7317c88df2a9d290b47fd1a66a2d2903fe9a84ade4d0c49468bc494688ea42f010d402a27a5f8322b24cd81295158154c5b94ee5447fd750bf6009245285910a51a49009e80287e54c014d19113052617379353c4d2181d433489e2e313fe8431d6ced4d60a760ccd4022787492013783c0e222888dd46c54151a826da9a4d45e3494e1c0fc8a8282b038488c520288c441529814d25e1a85476053d9509e05d8d0e17c8284bf92617c88c020157202faa3f40ac9839fc5c8731911a472f50383cb504b89eae6169c4e60d65d6e4a0987434b18c34cab6a193492cd45e7fad438b20dada1c2d8ad0e5514e19692e44a746dd)
(br 106
(k 9 20 0xe42ca8b8c7372378e53afe1a8741c5309a4c2b8288523720ca441c3c4ea99652209219056f1aa7472fe0e5fd2a91070b144721149874379155c5309858043f208a5c020e66052b60d0b4695b06bf80d30965fe6414870915930b4d82c6a30a4292d0a6748c2148a8e1c16b417fa5ae627cd4e69977014966905a394a9b58cd366991d04fd2483f60b1d03f6eeb2261280d7f08828a43f8aff57c9283c4c7fd150d4331083cb430a8d6c1a2b08554748d078a83813390a8de730f4e826ff262e50a752602293d59d234280a2893c1e25291442e4f12bf88723114500a2d15119786d1349944fe450882e5e01ac2da2fd918adccd54a8e50a164a72e33499a897051083c4a52109784202aaa14444a914052d177f1d310028a97eda61a8e45a07e4bf60a8cceab2264e9cc9e522e0148e940d5326d0f0500290acabf45c09873a66d17950704c950288c52d33681fb36bbee4108993d3a8fd1703ab85a451dc39016f56e3a0284cb53a467139bf8320f18808a2572553a7f530b4d1222a092429104d848ce40991854b29129a743c0c4d0b95f2043724f391289e1f660883d924c8ee562e6498934140b82cb2278787fc2129ad414c14a8940fc81c77870516fa8a8a927ca9aa5f17f48a08654755332e24a85fe4b044063b0a9143)
(br 214
(k 8 16 0x2152859aca4884da512cdd619289d86a03179dce62c91f192e513a9ad4a660ed447fad199aa33a7598665106aaa9888bf94d8b61aa506ce6351459e6f19a94dad61ad996c4c069bde23fd16984619b198a8353a8684c3314b581961b3232cc0cf1a88a230a399932426d070f032b30520eb30ca38320d21125b43caa08c4d66231215584df03e4723ffa994a263aa6c271e2d955660f0c9b45330b95240c289556d4aa71b0b)
(br 58
(k 8 15 0xbf2a4d12a2e1126b992a03711d24b35770538678a686a3be910eae667489461598952c611d8874b36998e8b872353085a74f41d019787a4d318673a2ffc5fb2686f53c1318e94635551b1660d03fd985accda75b6a5684c1603f61936ab426c366870aec3a6c617ecb23d438562fd8f5ac135504cb20d04d54745a9aaf4b6648c01786c23128d983430c5ecc220d9b27e5de0cd645abf1ac8eb456b7cab0e56833ad43cdac8a22d05b0fdf4e617d15a0d87d301c5ffab9543689422e30697c4fb17c867a62e074527a5f0b5315)
(br 92
(k 6 14 0x16c0d55cffc6438883fbc0e8269229170096a4c89878ad2a84e6cd6010098edc9245c520f008acff6661bfc089acc84cbc57044745299a959)
(br 96
(k 8 16 0xff6a43609f47d5516853219f6e4de662e2d486c15fc9f45a330f3a4c22cc5c02f1630926d17009e263ea2396c1a1e2b83457248343c235a198c4237f361dcd449b7085e2c60895cb9f505c5ec6fa158be61c0ac5ecd0e5f8b4fab611ecc7514ad8787a57158de7f2b8b99b48a2e30f42cbd488164fb5b025175905219678ac4a2e019d42d4d5a0f022761d846fc17376a3bcbf6619d58c0f9044ff6fa0d5be4922adc5a2e03e451ef23954c2160f00c7f31aecd42ffde9543ddf5b8b66c169eaecbf25d986561455c52113b1ffa1c78a61b4680dde718cc4a13e51a2112b0bbc5c199a80c862d0f008528d19b8c46efab7be1cdf46a542d46b543c47db8c530e9f9d3)
(k 9 19 0x7aece2110e4e6550f50e553fab8364a17fbe55573f8883ccc4a8b4d4ee0c8d896c10183f6170d9e858171b5d9c4e6110db2e5f37c8e555b359986d1d5d9dc36763068d4e53999e807573586caa16c200f67860d2d85b36da998135dda9cf8c1f43fe330d43ff87a9698bb77da87fe7fb1106119ade98780e111c914b60f778c4353987ac23ff3b0b6ef439ca2d2b5d9a83fdaec7fe361c6d4df168ffd3a309b45c061b3d0b17ceeef07fe36388e8be711add8e25673b707ae6021147a615d9a83b2b1eb982e0b1e985a473308c63b30b481f6ae296860fa3ff6681d6c450d8344bada98ed8c7d31b0412b056d4cb644491cb8ceb2da1c1ae23ac6f33388e8ae554a80e6134f49be753490cccf43538886663e90968e9637a9ea7a7d770cc553b0e8d89a741dc8b6a873e8660fca49a8525b2217cea2f81dc410af944ea0d35144e4f443488ae0d149abba742b998bc6c351c4330ed2a7fb3e8bd5cfe3052d6a7d55131d110332d910115446aaa8c1fd332e49229e3158367f198aae317c38883991018907f15895220fe8b804cc171fc4d53c62f144251c89a44ecc417b183f217ed3a5b1b0ec711982e0d2d25adc88a9198bc763657430572f2d4e92d1ada3685ad5199c4ae6d131d0f590ae7f4e8e4e63b8d27a73e938872255d8f4a91578d7c54ad86a73e34538c526d07430d41fecb497c7222e3547d714e9cd6c039686a73e91338d37221e1c43a4577a4446abac8797838898a4ae927575a348d0704cea292b8782f954e62b971334a44c4ec5507aa6261b4887f38d57a45eb239c786a8d7881d2276229f9))))))))

private theorem closed0_40 : ClosedState 0 238 (0x200000000000000000001000040008004400000000000000000000000001, 0x4150104100055d5548050414110400000000000000000) :=
(br 84
(k 9 18 0x1782c8a3b891231855e5e1e331b818060280e5c66029b833af0c858d82208a28bc15122468a079dc0b132bc34bc0c0441a46054509e0d251b8a4165e621c877637a8e5424f0c96863af0c978162508af8d87ec0288c134d1b847352204c1f2299443c760b08c05578e7a43622855f2745fe905423634d7719a268f1ba4446990685fd4787fe99772f05152e697c3c160c4479a5f0fd844044157d223711cc8e942af8231301444bc234d1be09fec02a2ba412f49158c618c43c165c88a9317615f116543106704ee0d2642ec2370ed3cbf3c3091846051783f62208d8d32ee03a6078fca51882ca51882c5fe260880c0e3f128a23f15cfe130b05435648c2a53e64088c8fc4a2a6e0b2371897f6641ce68944626914b1d4ae0103f31e0d898c41a3f86c7f2ff4aabe18955de0d43908882805990a98c961f93cdc99028fcafbb908d1e63278383e408e64c65fd11e3109d99541796ec170589a1774a15227a8a846051b772e432594286806170475a370f4f0440fd03564ae33448ae890f11f60d09b8c5c59b094d0e5906e232f8fd3c4a628504416fe1fb05c17ad2a8373c9324444b20292da148a90c8a9b8ec0b8286a15028fe59258bc62af0185a9898160305fa4371d8142e5eee0d2b032252aad8c48918956bc07ad9542d87d78af5b230c42d6453498bebb4988c3c3453358fe71af1548d267481576656088d532a026310db1d788d265e2257a445e6e11e0a0fc83607fa364d592ad795e0b7f6300a3602dda543795ca21e3b2a9fc029b5201c98220d956bca21fd36a4b728cc81f261c80c2e569137777b)
(br 68
(k 7 14 0x650789408b28951a3287b0873a7c1ff088d2bd4a9fe8ddf608cc81fc97aed3e1084a5a3977d89a75848d52910fc251d823171da7b08dc3fda89e6e111848d143faec9a7e116a86e46137713c26046265b172b84493376106978252c8b82c2225cde5393379515)
(br 72
(k 8 20 0x14c3797e4068566dd810c7fc14e66113edd2bb34a68a63482968e65e5d81f27f06376e90624d3981dd20a7f531479ac23a2f1ccca2b5dbbc781a131bfc13349940a2de91a453029bfd34771fc42260506b9cbc55220bfaee0fc8347f9356a291e0be45e2d03d5e8d34b0a944c0a8893e44018e4446617468691d0f93229fe43100dea279debc1a9103f47726acd5e27ad85f90db50ef2200ca91afe3b9ceef0fcb092a6f262b52028d539984157a0b3f89807cb344c4417d940f93f9cc4c2a5a26826b0b28b42a26919515fad20c40f93a85f2ca7f095cc37152fc10c16907fe4c112dda83414909a407465d89e71224771d370588a22fe27c2f5d888d2153793bd27c6e31088bff2f844294f99952fe82def488fec9f318e2fe211b445760f1323)
(k 9 18 0x7b5b2d4ab056a64888bce55486c5eee02a54372f2543f20e9aac1951be985317f474ca4aa37044c1b22b04a99500a1307d91535a40dc0a22130147e5e170bf2be2aa6dabb83f8884ed4770d8744a05d844c52034d084fe22828957c1bbb89fa1312b04d33fc979985a92a292613951f8373f4abba78a8d54c8880c26050d97a7b05c7ea9058dc02034e855dc9e9a64814328e414a92a888e81e01058fe450d88bbaf830899097d2219524057b054cb7622084ae5f57888082291098587f11372a5329f2a34c15760b0260fbb0085c0b4d772bd3cb4135e9fc09a459407761c9ed7a0b4d1b9760b014349f4f1b9680f90080c329c4c407764d1b93e547a81f25a17c94b2a16cc826955f1b0728d2be4150e994939f0f7a82c4dde074bf21b111b819131262b3e374f2fc11fd32651957c0143f9b906949684c069cd147b2d098b8ca9d0e83f84d449e0dbb00969885a5f098d8050edaa4cf607b052d60a74ddfc391682e0a0b131fc269e2a5ec0aee9a17e42e4d0144d058993cb4137782bfc5c4d84741d372f6923))))

private theorem closed0_41 : ClosedState 0 238 (0x200000000000000000001000040008004000000000000000000000000001, 0x4150104100055d5548450414110400000000000000000) :=
(br 112
(br 72
(k 9 18 0x2b42f905e4d533e8172242ed55a7d40c7bba7c3d3eb480fc9554d368f4f9f4d22223cdaafd1b457d25f1c434710b02d1c8f26806733fd8c2171982cd40882c077638caaf9e9761e87b761631079cc9a398f40fb5610f72f9e8d6ec620f26ac9683901934f46aee1ea7cbc2d09abff1341ccc5b9ccb41bd2748c65f4a83888896680cb4ee1e06979d29f1785b28983ae93b9a45e0eeec5e1b2221cf57716dd8225e438a9b81e5a85fe9f3e95a7d8f770a67d47da888be730925567968fe1bd26198cb51aa0584fe1654a7a5b719b41ccc336781dd60d3b18c3ad666f06a97a4f4c66d071111cbe26969dc472f0f17c7a773d67c2ff0ff6cf653085898dc1fe068b25e0684cac9a35434133ee682c8b763b9348a349343c0d111d88a160184cbc0d5d84c1303e900b280645268ec1326915eb1e013d192227d0760b1e85d14222f69113864d196ec3a26e2145145ee62284473773743)
(br 84
(k 9 19 0x268291eb8eedd2a52d09432a51b0726da912ea64935a1cb26de30491fa2f1ba654bb0d893d25a1a19831532cba45e1a022c8ccb6334b4362c8acc44cecdf036d63d86d6e3c47748bcd6192a82d030de7b762f2ccaabe1b06dad4c4c2c5c87ed71e0d8c4aeb20079a2d9c5943338be80757964de475b35a94b46c4fc9a4575902ffc107ecb2a65e1a9f4461b4d1333cea1b33fa43a8d74cf7c6768b2466b2f0b653633d8f6d5e90aeb2d55297968680b1d8d934b3358ccb2f618abd247b248c4bc49358ae7b2d0d6d0f3352a3dbe82a35274cabd2d3edd97a0cbe8d87a470fe352d23988fa491b71370f4350999524071a9dfe87211d63b39af98d2ae237a747ab7008759a299ac0f33059c57c6c058a44c651197f43b54803a79a1504f04039ab4846038555415573f88654210c82a9d09ab955f6ec5f0d57acd1b0081f9151aa154a9f4c62327f84dec6f1988c26085656692da3199299478dc1f213bb4d01ab23705535a63f9890e7b698d97888da950047477f8c8ca7f6306abe95a503af74e81f25fc17287f0851f62e0a864be13113dcbe231fc462e164791cfe6ec60b9bcbe3f4e82e6ed20abe82f4327f5ff9197c5fd0eb19f40eec8f0c8a90caf8df92d0f1f45a8f5dc386e31bd54cd74a378047257329ccec6c3d878ec221e8cc466eb70fa3e8dcd446f65a3d85c760f1b8d8729d006dc5a3547d8a97b168dc463507ca68c65f1b97ac10d58c0c5e97c76eff0de1cd311d28d8f6354d2f77)
(k 9 18 0xdcd4be954cb05520dcbf2c1b501ef6b52988a1d3f8bcb50189fa2f53590d3048ab50d806d51ab254cc10bed5642f03fbc17b579bbb836875a96a992f110ec5e9513a5e178d5120fb05d02372f8ae1b2697b042f0dbf99823eca6ec812fd5772d40d43b4cbc0b86d94de035f268bf995110227fd50a654b5114117b595f0ee455a9aa6b48a84c06ccddc154d4a81a5d99934b41786ccca231010bce24d4f87814d989bbd1a87288584d0ffcca0223cf854b7910d9b81b0aa68ee0dca876ec51dd836ee952682d7c09faa64bc44528683fd9ff8c260b111b84880835942a1982c6e15f13fbb8012fc80c17197057c74030081106a4a965413771b01649528de55c4173281905b281976153d948a9590d4504cf677228f651a90777ba909cf8973dbb9ba689a8113f3a60b06e14a7dfeecb509a6bb8348a5ac6183aa2915319fc56ad48eeebe0787f114a4c41e0103d4a366e188ff4a1b0366e317b0b0ff861e8dbb834b4260dcbfe377114ee7f1add844055822959969b89fa916f5e47377708bd84c046f454021bd68111b8a805ec267a9a058045a352f69231cc023d1a97c07c9b83de3cccab6a4dbb1782f903c2e63058df046c1b17916440de36663a7706c9a0ffd86b7212f9685e0cc74378d934b45f0d9bd1a5f821e388d41ba729d842c4c1b0dcb582134d3c1a7318a8c164ac864e626748f4be1b5d82a1b60c8bbb48a715cccaa2a27c5472034894e34a6a46d5dcc19530431268a837225e07a29332a8a84cc10a9546c3fd86c16be3a2206d147abf4c88eee531dc440397f34ee3ac1a97d)))
(k 8 14 0x3289dc1a9dc0cd2513896804223d4d23b26875926a1ea844f3483c76ca01451b0a28e690088e01770ea717d268220113d3515ee771ba92648add0b3dd4f3b9ed1d5e19a1ffa84c6ee06691a5342e020380c27b19a5c52257a1e746c111fc354f2551cd2e2018f40460bdce8512abd84d179aa76a4c2373e461e90c433b04d22d9a763d229f1ee50b4a1a4443a94f9da783a3b00e4f4d5da453b121bff5e4e8740e544f1981c02d3348afb0c83ce601450a287d3488ecd352862208cfa1d88e9978869d54a7cde4f9bd145fe9789107adcdf1e5ea2a7c5e4d3b7706a036366a44fa9f11a54192798243d30bd42cd13e56a41d11cf889521e90cfad687691ec118c8321e223b771b15))

private theorem closed0_42 : ClosedState 0 238 (0x200000000000000000040000040008004010000000000000000000000001, 0x150010100055d5548000000000400000000000000000) :=
(br 160
(k 9 21 0xe659408331e251cc4a19e90320a915f4507c322b129e8065ff3122e6192f9224a458dc1ff48b848c8205302250ce88522526864de6a7aba1d85d3c51110293fb90a5025b03ec641925208409d6e4b7a2e13d1cc8a18f44967a03f45073cb151070a24640d9e7d12a28e2820e55632231292cf574cf33ca35a22020081c2202d597f1600e0fb191593dba0fc647080b72320c8040f9f42dd6113c57375a038ac4e2501d9c191f27ad82503934f496e117ac60433a3cf70c546d23e4a29707ca66111e98ce270fa7d78920cac4de5f350ec4d49039e8cf039474504ad0f83e248ec973c07114d45e4116cde733d19094332e2481d4574288083c44558c83e03ecf6c215ad2d9bc0fd696d4451074f0649e0cb99bd0227ed78d881c30a41c035d08832813e8d8f65d0881cf491509f84f7b57bcc22252e9cc364bb108f034b5d8bd673189d027ab1798fc54af01c25b10da7b2803804f74562f339850308bedbead161d40e9e19cf0644a7b33dc8323712b0e5c5d0c93c1f19a24128e4f6231b0647f3d72c297ad012e493cdf68a2f0964446178dad8670fe181c1f5b51174e6f33d88a2f568e6659111ad9584b91f26f4b2888c46bc24b90a24607dc59841f1497d6cca073a2b1bf0481f14a2ac56c051c824711e88d6d74ac2211fea35e1612abcb18507bb1729f5baca3d025ba85f3208f81f074b83e2408eac1d9c3d2082805634c824028941f44a17baed06f33eb28d81f5b4487af30d88c0b5e2b1950a3916cf4dea27b0b13)
(br 164
(k 9 19 0x35e8c0600c2e73f3579bddc1f11045eccb3884e893395e2c0a56c228973225c4890789d847089c72ba3f460f89c224f6b8fdc2a60c3125f1db2c443f5e3a5962370bbaafcc1c0327820bb9f93a055e089e66ee14087a7e3e1bcf482350ddc24b58aeaac22338dc4fde5306170c499d56235e3f2242e9e0e01857b08880f841103ed9c4e3f194278b47ed2e9e422a0f8da5b2b088577a3787ce42b3f3049613958caae46228fc11112077a5728865dc1b94abceeb51fb987ecb1c84e1fd70784f3757cb9a839be570ae17231115cf64e3337c32110f05746155b13c4f0f022f6156f6106bae6f8b13c6f11af15eee392e8447c8451bce446d2b9d49caf118e4dec21c8ae4e6f531137a151cbcd226e138865cbb1bc650a9846e6fb79bb86e3f4f2e9e6723e92120899c159ae7b91c30399cdc15884ba812793c584ecb049d6b75d889749e671f0ec1f1ba789fa08bbaed9471139de213db38fc9e1e30c0e67112e9cc280884bb85727408416982596c2ba7b230f823379eddcbace0f945160c9d4191ef7a588a1f7addebd862a2b864baaf079c84e17033125f0f3f1142357bbb2846cb0a91e23c20232ebcaa119085c070f0c31084860e88d79d07961e9cc1d92723e30a2c2e689cc5cb3d852caf23076713)
(br 76
(k 7 16 0x23630044e0add0987c0a5162e3b0f8382103a6c8b57171889c6cd4458b80a02569381ff308fd8932191486cefc207d32020f904262308cbfe6f075884e1f129a8771fe14b0211ebeac51eae550cb84963baac62ce410f8ce172508b7d1f339622e8f5b15)
(br 104
(k 8 17 0x3912b08235cb5c5c22308faf4ce12050940a0958c12ca11824d46c9b009253390485849223cb1661f13e536670cb0858db36c6d62cb610e439070b884061b028f8855f4b98c08960538c3e1b11ff6642a6d644427e4721f02b0b2c96090b084a3598847c0a0b01cb2216586c322c85b0a0624088486c4a390282cc6bc0b9090a429c92c4746050940a4b1ca0a1b2599d36162142d36635f1618d2c251cb2c7c360553)
(k 9 19 0x5b99742d70ca12b365918a6bf10892216165814028dd857e531535c46394284aa80501c48e4645191864c22f47ab1084126aaa19c9cf1f42f91bce619a12843d6b9b8eff429ae85bd67bb004320c956acfc5503c3e7e37118246088c0a02091d84464194485e8837db0685221b88541826642acf76d711b2832096b87c0fe59142a5f0248a014287c3fa7e0cafc14476208b42191502a420b3f119a87367a25362aab156bd3f1199f2c58d194c24addc890442b0a1b11803c2f42c22a00d9a17a16b9a8e2350d4fc61172533d9c1f391190a7828efc7c8405490442cad1294c24778470cdd441d9987af3229cc1fd11b681565b854dda6d3d9bb573610a5cda8ff1d4733b1c223736ad1864198c8858624530488cef59812a670d1c4839492c8cc1c8cc488d874ccb299ec7b29a3fd36378cc4667708c25370e98d8b18500e85710fc725f9604a28f40710877c2363e06bae4d8b00e149c1f4283e532a8d98a782202884223b7fdb35120f8fcde2309b124229a2c13a987d6c2c240b2ff44b6f5f012154b8507dc223048d81215448e6220feb9bc15478a457c20c83ea6293f11838448abe80c8880cfa2961b102a162915c7cfc09478892c96d22a61f2ff8da7d0fdb9bd2c7b23012241622864524dd11a854295ef088c2111b859ce11bcb77af0fcb72faee0c467d4792c3358962bb25b84e11f45e68afb71f99c2157a2c564f12335bdc22e2a28854322fa878415bb1192c1f70f98380bc4b34543de13389c462d8ec82508ab28d83e15850827eaf11a2dc21a85415e11fcb81)))))

private theorem closed0_43 : ClosedState 0 238 (0x200000000000000000100100040008004010000000000000000000000001, 0x150410100055d5548044000000400000000000000000) :=
(br 92
(k 7 16 0xa527938570906dc4bac66c215c58999619a2d12a51327bb9384b308493d6e224244b6d56cb026c28b289381227448443c1c632780c1204c120e220220ec608444268f144f37314963504812cb891ba4906d35bb1427f84b2c113596e4e677701)
(br 87
(k 7 15 0x24db2e426c45c83adc9e1e024e6223b1b93f142a0cc6e124fb33344fb4fb2d82038893c2a3e0a8111b90d24090a8fa95160f120be3f90914808608781962090f8130a429ce3cbe150cf2c4402420ed0c81c6a861e07fb12eb6b8f8d6210f958926e0080c152101e24b9a50f888486b6583c0c0483e5962362ee16809a58bf47c9e7b06b617b111ecc58adf67)
(k 9 20 0x7cf6264798c9e1143215a3e608a28b9437399cbcc519c4e8b1b8d68b55827150c13a328dda45d5c48d6731f14a264f1e90f041c0742995820cc0e2235abfd12310c58a372296b7d0d46921946a4f9e9381e063105ecb1a81d4ad7049380e249e422185f332b81c9fe0214e3d36a963c9e4e1f0de421d99c4e531ba78a89e670f80f03e4e26f8f27854b44788a285213f53c1f9f321838268b41e0e490f8bc4dac47b28085f15218d61521484db0a38ad61f074f10c4c022ff1aa86351b89a453297c6aa26f179d6ae328ca4d0f335ab1201f2ca4d21b1a7c4c5f3345ff2f93fda2130d4e6452f112146a1a8bc861a9bc1f2a342a784f5c2442892ca120184cb9099bc84929e1cc3ff42915ae120bc6a734293fc54675f110835e8d735ae121507b14b2e44e511b8129fd1581cfc1144819c187c4484458500ffa3d0c3c0f2988826115c95cda4254af52445419069a09e68f33b1a9cccb323e120d5cc22694d64e032100d24b41f22add126e04c9c8621cc8b7112149c8442a1a4af83b0184a7c8ad7089368497fdae4e02a93b6df3587c446e02b2708885cf9c0f928ae4db09c48d65f36c271e733ea1878382b8ac197257398480f21b98641cdf0247dde8b5100c7abe2f67dae8a089cd160f28addbc040f0f8132706a12064204a4842a53587fe358a8dfd2987e14be2200c036b07fc243984854a24e0f6200c1f5bbbe48492010384249038055c0700dc84e0fdb8d12a2373f77)))

private theorem closed0_44 : ClosedState 0 238 (0x200000000000000000100000040008004010000000000000000000000001, 0x150411100055d5548044000000400000000000000000) :=
(br 142
(k 9 18 0x5f603ad875462845a1d21a38df0ac213a9cce0f28cb43aad19c1e3f0712f7f0ac60d4bce2064b50a390eb3896153ac1e6a71890c60fcd0da7b3883e42bae8511582fa8618b5d6e6f6525d0af325d6e2a12e8627630fc560cbd2308ad3bd2b84a48c215b16246719a2423d71d389bc1c1aa4af45e991f4f28d124313c1feb7ef46a07e5d6e5b8bfd2454c34490c9e24b14f6628925ed1a39728cdfae124bbcd939603f6734ba4d98120703e41559b7d0c0704939bccf0a222e4623f4f0de15c51f13c635bb2c8c9c03fad4a2fd890921244ae462494fb303c17d99c2733b18aff449c41e9f8acb5b19c2fd2241e2d44831a915ae0571e1e6f6b8864b79855af761d11a383319278d4de7b6b8061ec0d0c4589065944e6fc307cae2741bcd1e430465d24242711d14519ec3dae110937c28890fa583cde3984f8b971502a3bae6b8123acb39f983bb88e4f01c8e4f830486fbb0bfc4fb31b4c125bb5df45fa01f2bd3781d9706d70ea2725b184d184e13b99c4a33906a0f9619d5461e278f40f91583c1c0bfd841ebb258a81e3e8f472570a33a642420de8e4ce096fc55d)
(br 147
(br 92
(k 8 18 0x13c7a13199b715aec60e091addc13c1cde9710e2b5d75962242e26ef01583e52e8ecf1303c580317a7c972d57f9b4df3304ced2b2a83e29380ecb798245e6485fa13f62c03e4b40e20825ce978a77b17cc0c399c4cc41070493c9c3c0eb0827b44ab8af361076588822115a2168e5a27ac601904be710e8be72ba0908e2b5c041682485624716a3d20ac7249f2093ec26096b7b)
(k 9 21 0x184411bb3d8e4310885fea9bf0d6470f448d66617008bf44f2385557de084ee4f238897709bb2a4170ff46f83772e8222f4785fa3bd99540445fa2ff7d13d04ba044ee4767d85fb06962a659045e32c848f7613f7d6814485c9f2e8de978f67d8070ffd3819dca24071740eda6c5fa960781765b1a14846fd85fa1366261dacc62275d85c852584c4eee084cc620f1115fe890260e21311380bf52d76121e9fe6c20a81580d1c421700947429380c421717e89821170a82a5727774b09c1721b3055e639018b0ac665486d019985fcd27f6a5939163308fd018644368aded8db36c216a9592ab12e0d7eb104d0d8c07d9b4368457c7a3301aaf6dac1c68ad5567a68a2bcc228f63c32411ca18fa4511010025ab1179148f209eae95205fa1ff91cb673db45a58a82ff588548b1b48e1880a5d5f2970a50aec2a398bc1121b5a2c06448652e264b9b4d53984e2d5f296120b8da8b0108809aa62c66311703ed2e6d1741233011bc5e7139a5c6623b6438a03b2d6659849da8b59824359752c1f69b17e8970ffe9f22e6c7a995d04a5aa714090b43bf47ad6cb07da6c5fa04e2f98096d8bf4bac50898a11012ef66962a3e45a7d2e6100c854112cf58c158bf42e5503fd2f83ed85f67b6b02e1f2d012be8a2387c4e5e9e15c9c217698402070f0fa25dcfc610f865022bfd3c010b84412420336b4584c2a2fd4b6f84247b1105620893ea57c009ef249e474504c220885fb52c5091fc8da331686b1e8cc5fa471f01ce6211713cecac089742ff4b115edbeb1711d))
(br 92
(k 8 16 0x844e4089d84890420717614f09f3e4100302bd27802171593db58c138a108ac0ea5104022e40a49541067c052fc610b2c123090458b1e2938983fee8d841262915ae412b0c54a570c714822bb176c5c408b80ae8651a97c3a429e1380444e45d0b804be0995c02471d1bcbc0bab91c56e62581c44328995c2244b09ec55238af149c3c0c662f63b43c1c9c02095101c1dfcc85021ac840e7235878b803cd724c6ba090ae56171327103de0200ceb21379b40e2e0b8043c1a8a43d021727c58b)
(br 167
(k 7 15 0x5640ab81bdaef432470911cdf0a0494d46274920c047c2b24844258f8491c0e039742249329cc7a4e0fa048602258ac0f138a2b83d662b1da6d75852975ab5856a34909238041342a5cc4d118b2d7e09151f07a08d18649e3e9b4083e038a3a15c9c320249c8a011f2780e970793c5f0380854138a7e1663e1289408c3239f938560e25b5c1f1fbb8129bc5018b)
(br 157
(k 8 15 0xb73989e329cc4c1903f9f380cb5ca76632bcd1ed74b090ab86478518a9b188452c1c59ae80a18038993c5c2f89818e619c51db8a025b994e746420848e33031d8f62e3982404a307893ad6e010498a3997eadda0e7b08939661f5189dda753b4ae715b97d7242470642b8bf41f13d1848aeb70253fb45d8d63e126590cd642272b7705c022710d12274fc510c6a7338864218cbb839f8171591e5c2ab51f82a5dd708806415b88e6a74b046d35bac2e0e8523898449fce76896cf62acc3f15b5848550ca58391c5f23bddbeb72eb140e02861b4ad6e010b8449e00617428a44c8e0bb99595c220f909e22038b80923a5e79cc895b974044f2be48e73c543211d)
(k 9 20 0x89458259644aed968642072982ad28841c124705c2f9699424ac1085cae2c9c2103a149f739ce271790c5fe83cb064aab33795c247c12d62ab7317adc9c55890422e073da181fd159ce17fa0f2c21091f3120409108f49c0f41f2bdc140a3c270495c76431885ecc3fe298245f228f4ac5f6aa2ca6cd528b90221011895c1339af48a3d2090c7d2cbd07e4862d93ee0daeba23c2ff5d798735d0fe542c9b10a50c91e0d857a6b0cc0e07ca0d741a84c2ff0ec7ac4821f27d8c25d11256008bc0b183e12963991c170cdf947da0bb7f1e292e432f9bcb1418f417e363a90ae209be52cf69b2140366658a319090756e078501f2435d1f0cd091903c480e4e2215c32120b838851d17adc7c2187c1d7255890121d0741c5c848e9e208f49604e97071e76f194637ec1c56388fb698a449d4b92b93fa122b210252ebd490382e5715938e21d28cae4521848fa78412104fbd892f48644bded8ae37cc5849140496d89db228494cac0e1094c30c5d54ae12450382e531e8a50a8b2b271c66d14ac70c1500f2c850a138382e45010042fd74b8b69e55091f773f))))))

private theorem closed0_45 : ClosedState 0 238 (0x200000000000000000000000040008004050000000000000000000000001, 0x151410100055d5548000000000400000000000000000) :=
(br 160
(k 9 17 0x374dd4d076c5421d85d3c4910c3a03228860e9545cf4214f3315e0f43284145793c42c26667368c221cf0ce8ff2aa888af8e6a13e84a42028e42b074cc0c8a3788af90610948448c450e88d3c4503c46063b195d1426f14844844372ac48ba71145b433e8a574ad1c888c8a503a18f4750f852ba111937e78662307a940e0ce9c075d088c8422511ff06076f5100c7d16dba08d18074aba3f35a2994463249f67d119eaa8f31987563462337964dd1197d624ffaf01374baf7409544fed2c89fd529655e42295550217578aaaf678384f47d8a56131210ec6ea266509a25d43134baa57d1468b7d218c8fae62f1f1949a1253d54e6a5004e6a514caa432ca3fd44211911374015f1cc4627da94322207ce535aaa4a79e8322502e258157844a207b9a4ba8d8920f9acb25f12496de4ff12449af1e9372eaa190f7433289c456a89dd43a0446daa1d894933a787d4fa842f3e8d93e3a9208632555b015d03a2a8640d249786018b2220d8753cdd0fe562a95793d021d432123d3ea10747619a489c3d24975541d210c8882e372c8853c6f1e87caef4543d0863d14a3e476750138d026d2054ceabe1b07cb227f8c2155516484322224954812116c64450f9d73c6f2fa0544192b5d0b)
(k 9 16 0x580a25bcdaca63e1f45486036594d54cb0a82aaa2e0746a1b1791c7c1fb307d927d728588f17ca9c544905acc55058cc92b7ba2983203148f83b9cec47e9446430aa583ea55181f0b03a98a652a2ba184cca2891121f92247dac658f8967d0857d86cca659a8d4e550465fb30d8550d8fe43d6abebcc1b8f530ab0e98031f87476860e292cf1f089441f3314573120e0e81c2a65210741110de87e403022c28b21338ec53075f0dc22088668b11a697c5b08aaac52411211b4f12cde5eadd0dae32ba49afa7489e1169cf92ec41349c1a9387908dc8a1a20615379356c2c221bc8a4d0b53cb0fa9f6b47b4403b106a490d43e2caa53cb10c547d4b0701c76051149a0fe8eca21629a65966b115f0223b4f3285e4d5288c84271d87f237218388a3d115969a3b0b1b77af))

private theorem closed0_46 : ClosedState 0 238 (0x200000000000000000000100040008004010000800000000000000000001, 0x151410100055d5548040000000400000000000000000) :=
(br 87
(k 8 15 0x1668d4be588ee7c464b12c5a00a14569f5e8b7dc21288261e21b5c2c22bf1e00803b125946f4ca25af7540108b546b9a0a20265431a8260637e9007a32133822014b0d65311079ed1ff3e1219e7d1e210f83e8f4b60812b743150b50ae90edd23708aa7340984402f600dbe88010309a7c6a0f08afe5804b2cd31317f6650d3e230240483e5033e234b02b05343545b321f0a83f2960a422020303e8b5c04cca6886bd03e53e911221e56115ff3)
(br 142
(k 6 11 0x4586d1eb32d8157d0b48889490382c55751540a4544a89f9ae833d918c26d378b403f2126be701f947954250d1291490b7ce08984fa8689488584ee705a44ded7074b)
(br 147
(k 6 12 0x4090881402431fd287b010388c1215d705e238b0b429661160e09a5429380227428f9d60319a242c5e47854120c8247d144de7945661f114b)
(br 72
(k 9 16 0xcd3e84d0dce910a949090fe4fa0700c0e85913b0a99eeb2882d133ea142a07a25cc134250a26518b211d66b510a4fa431ab9a0414b980ca3160e4e358246b04cc8f38f04a188f330555c1306418a41547abbe866290c81808eb198842aae3d149d61d5d6b208466d5438bb90fa2d8f5bc086b4340b7ad8430f01e5b12262ca7cb6130482fd1b44c6a2924c5a8858b7510179e490cc135f75025450c47f946249b2fc88d62484c54a189c66429094c24be0161b3110242a2900801844242ac2a30bf5b6ae049f50a9f131146a3594d1219824048aed5b5114e1535801d516a3fc09009f45eb7ce1d916f46b16c890686e63a85feb117a7e6c668bf5668b2dc08f8d6d752a1428b58f43e3507054260a89c1c4413a14d71e066d8660fca444415570187d151f010a28927054277a479350d22166ba3cbd8304ea61317ca44d7418bfa3e430955)
(k 9 17 0x19a1e11b1268aefa89194291a853d2430889ec4652f3e8599a548a43cfa1a9bd348421c187607cbeb5c6bcfb78ca32888a4fa35818061488865eec4019eec49ad13ea28081e15c526602b71a8ac6f39873378aa680c84836b865832b1a9bc2c2137804064f995ae16c1b12d1a6331945484de3b0062d0f1db5d22163289c6f1bedc2c44359f50d62109456e2202be2b9ec42064cc92ed229bc3ced37aacb2220b47a4589668f81ed637b5c1e89489ac2c6cab23e45eb72b81aa6b34425f932c32b72d0f35c17b58268cea0841eb7a33ae58f832b703d46ed0c9d47d54008188165908049e242a91fe8f94085345b5b2d22be75172cb5f0f9d4242710d622d23e582061f3aad8584e0c97c0435aaa2a247b2b81c6a163a8d42544270481e1f4d95bb45b9243c3e75551348a155703a79f873a7dae22125b2ca05964c827960899424f6448f42202c1026c27b2c8242ecc59036260102b08c113cb04aa8366b658a52697febdcb0d81c9cf30be061b6b658296b659349c2c51206ac04d1098b23)))))

private theorem closed0_47 : ClosedState 0 238 (0x200000000000000000000100040008004010000000000000000000000001, 0x151410101055d5548040000800400000000000000000) :=
(br 167
(k 9 18 0x37c80a37cdc8a60713c48dc1f519121553d30dcd6054cc6a370cc760236aac2d666c1f29bb42a088dc46362c8dc1c4493fc6e492981c241f23fc853c17ea6c0b5b0f40a1be516c421dcb26c4e1ac14221e1acaaa7274b07c0e07c142236920d98c4e05478d66347a186b270f90d2c2d4c1160a8cdf90e4ca96ab09c961d0d858da2105aac6fc8bf54eb6b20589c3e138a71e994b72a8c46122607e211f1d9256d36372241c23fc9c214b4acde572c8524dac8ceacce10b68580a8505885241ac9c3e965303c2c0f2309138b28c0a359554c861b81caa6769b78fa9f6ebbc6d1d1b87e6c85148cc6f7681d24112107c253c5b19c3e490a50a0b2102d3593ada6c9b07d383a586bed1585b6b2ca6c1c17d87c8415ad92cb29b0f4742d0c2fec1c369b0849c77460794ea612278a2ac869b6b518b60900a93162113a507caac56f96c762101e3e33090393f409686830fb5b788c0eab0bd25aca95ae6da60991)
(br 160
(k 9 19 0x82d0b720903cab3ec290a973d550ca451e8143a92ab13e890ea6d4d5666354b88c22e6a1425cc01d46d69224a5c3ac28955812b13590c3a05558d5cc4642078142a1c82fb02bb40e39b953a480a0b559093eef1b82472213311b78066329807004255447d94dbce46e5885539e7a5d72a63a173460585f66724a19c8a631d18e85431a19f4aa0ac3a60ac243acf04d0722a1a1412030799cab0bfebd3880d27543321b901c42712680722286c267074501c92390f8d594151286e0e7a2180fc8880c2a964d588e821a3319691221ac4746c210185bcd335587c25546719ce46e230d87c2a216f4f0ac0e73009834fa6cc273e67d0761fc8d9342f9cc858d620d8bc2c6f4297c33559a23f967838071fe89fa0447fa890ffb815240f4290804a6a3cc7aa5f1e858be0979a6cace40901c1b051489ab104fbb18122f8f251244e47884161b3193415f433c6672490707a72490b09fe42b36646c35bace492121274c16058cc222b14cc9a8ea188c528a49c6727c524e1e9943b1e6b0f8673d1388c8647f88838ca23218e62310d27541f0784d3b4308e68480890a7cce121399c83112990c1d7c019c50c39cca6a7c594780cf41f1d8519cc604918b28f0f9e83d108a43f7a671d02209593885fe8616961cc75e6398f44417fd9a83094fa14fa3e2acad0a66a273c9c1797ae63d4b798e431d8bcc7403e43c922912e110480c3c4d491491894721f05a0fca5bccc63a0489caa49856109cfa635b2104ec22d08d3fe67d1ba313)
(br 174
(k 8 15 0x44ae4892243e0109d32e43ccb0f9666c2104212630f03e424e1984247d878423e5929ada6c07f72c12270843d12330703c8b44ad84f367485ec613ba45ef32ffa9858980fa243cb6923581312aa0ff580e113328c853c5303c54aa218541527c81e536f8e41c893a9a93fc2a8acd81643588b659294b60e17c1695a25962c2c570382cfa36c6260a1ae051109ed8164f03fd46ef00c58566d07ac4b24f51bbc02b646108030f90924ae27c8488cd72b07c56079c42fb215c95492532cad83f36073f)
(br 178
(k 8 20 0x2dc3e2b1487ae4de374eb66210d88a711c8ec6f90e9bc7d241f0a83a8f89c245185fa3e6176908ec2727ee5ae6244d9bc7c539e07c242a13a25725b21330ed0ff2bae4391187e37c99c72aeb91db0a6cc483119b8052569221cb378f8384487e78a7679d49c2fc9c99c4ba94d657388a4bd1ab5c2467a1996149c091f4b0e83a9b6241a8cc525acbcf272315c66a5148c25b1be2fd2db58787c148433fd9e12b1108740a04af40a3e920acec2fb27ec3e4903e424911d184ab90183fa1f27852850e87c9e421292ce21d5ea4844909399c924605614d988860ccec6b248280a3a710f194421d4293cc44e231b2257a6713912332fc8c617a1b5cd50bec67d2f41968de360a14bcc9a6ae89a2d579e096e2f91d09b0a0250ccba29627c5fca2686f4403f3230b13)
(br 104
(k 9 18 0x4495c9213660220fb3090d89fd8915814111243c0f05071d61ce79b4eb07272480f4317d83b270883c0e490ec0e492b8923c15ad4c37908924fdacd4c729c874730e896c486d60736346120539d3e4305a17e86bd52f4183a6503a9f384a58f89e896781e8f67a2413d66d33c7c310d81c1b67878620f8933dd63141b2f7ccb1f490445a2709ca43336bb43c0f052e41e1204446cfcb10cdebd852f401de8cc441e1f0902a4d980e091394c25d66050f0f9d81e57cf0fe804a1a98865523e47f2218ff590ab31b42212971098842108143c9207b904f3b0883a72230947f229d1848840f12d612ec4121edb68c5c83c0e665183f6b91da0c1e05cf08412cfeb0847712aa42812753fd8639f66b2c203cdbd602a7c961b490cc27eb3683e05319962ff07c9f292a7365c9b40bec86cceb01ed61d038ef3c0a3e0843e0e10b88140fb33333c598492e330f5ca94840f0e8ed9e0f120d513d61481fd37fc4e890f33530e406250e8a6210503b4365a988c123692b62f9f47a551ad4c3e078333b138bc3b17f5e7a241f198332ffb9eccaa29b9d6d24e45f0d4be8ff13e416ea996053598d88248f2987c12b24491ecb04d99ac3eb658a15a203e0aa8e83290d8d4eb6318ceca478245e876621886c60932aa842318bc9a86671d0f83ed52f99c575994c3e7a272250c53090256dad2c550bc5f0eb445a4d79e092c728373ec6595561230b)
(k 9 17 0x90fcb0d98df907f41d53fa37ca19eddac2530396f0f009d694029947a2f0fb78866d3a95424ec0040eaa216129dca48a6215991e0b3ea196629e68280fb1ebb41e722310cf60daa88474970df20152402391be43bb6a736660145e1b5e87d24be6d4b824d99acb99736b090988372989c463937c81c32004e607b94b8495cd99086462c312248c50a8922475b9528bf5463a8923152a245c9883cda57038e9d424db3ab7c1e2aa6769bca323e40a6f3a80801b952a14e2be23e4ea5f518dc24096091862cf5c9240f05b3c62490501c01550ccb949310f8e84e070cc4a9836311983c76a18e88c6751855431d11d9acb0e987589047bcdaa311f2cf03c75cf0fc87d4c0f298ea27ee782fb6d6103c89679bcaa3e375b0fc8a1d08855ed29ac4570a2985fa088bec31759d466c25b17cea5bb08dc3c24589594c5337954d67390d965335b0848f87e1d074b63fbd2f4cb2a8f84c481f2daa9bcae1d118da48110444e27ee582209b9612d8867b1cb78ae75198198d47584441d449121e270355057090ea7f4b22c8245bcb55358b6f71c874ac5b1881f65733378f9081d1f14822a65b01d37954ec7c7687554473c0d8f845b43d08c48b65333074f))))))

private theorem closed0_48 : ClosedState 0 238 (0x200000000000000000010000040008004010000010000000000000000001, 0x151411104855f5548445010000400000000000000000) :=
(br 92
(k 9 25 0x3c43fed51aa32f10d41ff5664a8c7b9099c3fe1399c9f6bdb535407fa8e2c7a59029055696efc294b9d46a0b0391c030c8048f4e2381c0307fd6e480f460f59d66d41e8d426058669c4f9bf5699a01f89bef4c35014c3a61311c266badab19213d31ec0b1a85ba033ab6a01407b10dd189832134d91c4e35aac2639bf1d4be130b04c5a2b01e420ea5ad3515a56dae49ecf8613532502009283233a9416c20ff6383294d61ad3864bf032a536df83ff94379ac5ce20b1380f91294832114157aa113af81f26f238180b3514b45d4010186ff3190a944e0a604dea56b3dc91ac614086406a50b5a240a2cffe17fa95af260c018e4d4252900f4c01d10020ff3ddd22d4a5b35ab413a969d5fa27321d4040090a6c5c27159b4a2160084e011082c211bed76c2dd2d0eb380727008189098c024a2e0945c1e575a814115fa0384e3671029be8c1628c14de519382e810c929a85a491a8154a6998e8c190edf8180b4968a64034baac646796d28170700a5c74f4d333c320b0030b2d0eb3895850282aa0823914d29385c7699c563340938651c2733a042e16c3c2e520e01f2292113866192da2d9c27750103c8b5e89ca53e750b4b)
(br 147
(k 7 13 0x39b3562751f40c752fa28063a2f90c16210c8740e7a01d6c3aa51f1d68931bb56c3d6b588c201842396b0cff8fdf5b209988b4709e165c433990a631780d14013d05ba87a2099816eab216c653e3d1f4b)
(br 87
(k 8 17 0x19071499e2b4b8645c0641c8e01334b80d542d25d287309a867c7c0c95a14024744a94172080484c9509433e411f390810729492320b23af9cc190667c2123cb9cf1802810f8d507ca86c4010045d2c942b0b8160587a3e3307238049f4b8b8a415b452a04cc3e1c87c8a011482a998c87c567a0a0b74221052f8f42d2e3b5105f350982a146c1700ccc474b8b4b52fb3d2e213500859334b818bc1478af91497199140203054301c56252904c86411b0f)
(k 9 19 0x4147ac4b1bb14a1f009e80c2d0d866c4827207fc4702ce2d117afcc81923e6bc4e2c60b4d5e2d101c7835b569a3c1ff5d8d52d00aec474d5ff89b2fda83ff9afa2f4bfe013559b1e218bdf4213ecf80e8178a5c0383cb48642c6e60993235a102ea5d35087c879a0d684640b8648ea1669aaf80e16f897df41350979326311c1f22fdf0193521b45e2de25751b05231e8ac6848fcd2f8f10f0d84d4797f745345e20d9a9648a2b05f22d070ecb903a48162f3894b68f717e6d51f467a0a17caa733c49a7a4fb02b1fe85fe3ff8de5f6d3d9f005b5d3a2d033263c90f41da8cf43b4310c5f24fb8f006161f0650a470f0322f13411062603c4d0c5e17af87dcc3b2087d4a633d3903d3ef71cce256591a837a18f4cc041f5297cde8e15c28e61910a139943004f41c73209d4cd168c801039eafc7871f7418d4711aa39bcbc94271c8bec417e65628f27d8030f8c8f4e471398f4025f4292a2a5962bb1a82b1f0c9bc760087a940e96294a60e1f0084a18cccde0e038089d0c378b41c5fb008d8fa970c9484e27f801191589fb4f40c91fb9a5f1e84fb4b509f5142722988281aa152e86260150c6a3e1a8d832214125c01028f8d4f4a537a048e2b333951))))

private theorem closed0_49 : ClosedState 0 238 (0x200000000000000000010000040008004010000000000000000000000001, 0x151411104855f5548445010010400000000000000000) :=
(br 104
(br 92
(k 8 14 0x6d09ac62f50828997b029542909694577e12ad83cc24e0e8ffe0bbdd63a345989041e2e4f984325696c71e563508a7971345e417b158a25b67270da4215a8c9c0a1e8e4fb456225afd3438b1b948320ac4e23d27002b1d1a05340c2e667280a4d87d187f7560e0b4bed11353e27a163027633787947741383d765bca365da7c9fb11794e28955ad5fa2f84e52754b040945b45689bf6b7b0b)
(k 9 19 0x392c842615d81ec430d895414fa03a3cb2615891ead1bed63427dbf09f06d6e85ca0a3d1025a2f5294200d1d8c02be92f38194091d96c69c1f02ac4821246c0e1c8f9d45c83864061f4e55610321715d0ac4bd408b6a7065868483ce0ff8ed1858ab41fca7e856ac60a1be9d5a0ea386f9c1df2be93ee73e942a30668ee55a82b1d59422b2386c17874850a4a0946d0a0b0f03c8250a3a141672b2f616f9447158970d9bc15a9486b6fcab421786cc3ca815896c1429d06d53e17c84fb1786f94215696d021246cb6149095a7a4bce0ffac4470196d02b1015838ecb40742dde707fc768dac1549f6d61bfd160d8c8ac3d8ad64e61bef4d1d8c1b5d8f44201c741d1b5d98d7e3c0c95794471ac3e8f5b2aea9767a162fcff2019be3c1b47b1bea18b20f09fa72672941fee1e902d6560e32e4a51079a8fb626f0d4566fdd094de3889c5566894cc061f6e9bc840a527d905acc20bd2630b99c4a7a00627cac7a4143e019d876054d190704fb37a5c5263217887c672090c0c158d4b45b43589388f0182b743e328e159541ea511e5ab121876660e31a3d3e8e0c91c2e1ea7c1ce423dd29f0b8290c18433d281051cd9e2e660e03a38ec742b378df5b40999d59d7c0f9599c0ecd0949c061d076c61423eddb02472a82fb210145eb1084742a885650c3c0fb096d161cac9af8c431acf46f0f9c8293883885621f17cac75446f670b4b))
(br 46
(k 8 16 0xa9728d58c00abe8514cc9051421019e2634fa3f403b7964c69f11fa03835f17f641bd3d11c2703c760e010d51cccea1294b99ba2cb6e04ce3c4c22da9d3a94149b02a08ea583952aa485413d97c05a475ff9a8ff696428fd52209ce880a3f5f633446a4be74500f40af8ee647ff977326a064cd2ed141104479707948c67b20ea8e84b8a4de0142a0a597da21cc19d5cc074b4d4a94181d046e8413e52c5a1d40a96e6bb0068e27e94e2950aea354b27d84712ba8ec6abfb0652e3b0e9a7525fdc08e6bb5287e57c42bdd2c6ff548bfb0fe4061d4083f2be0e897c4f4bb1bfc57dd4ea8be689fec735d96cdfe0b88e616b2aaecdf61bd16046135a5ca64f9dd43)
(br 56
(k 8 15 0x132065d81f29a730f9760f8217338865852d04212889a075d929767e6a2f44ed1630be2ff318323f41094a40f354b4500b5e8bfe735096b448c6c1574d3576412286a2d1348b2e13664bfe1059c72de967a1d83ee92ff95a5b338780b00918d8e8d30c8e8bd210aa73356a8a5022e012d2f85f2d209143a7a22caa6b56918472a88f368117f8fa5cf8d6812be41f35ab504339596c9656929ad8d43ce429cd7645354f74d134827fb1bfc6fb004d64f99943)
(br 94
(k 7 17 0x73559847307f88e7300e0a1b238ef8846513d00a4b01428519c9cd7e46f7aac61cc8c145a24e08414cc3646a96321b5834416d4960e6393080cb4847ed17891a15aa03a14367ac75a118962307e2503602324611d4b1812b6d46c6460ff9eb0aa8ce55428ce7e1903fb066b4157a3a0e88a07d11ba1)
(k 9 21 0xb507fd0c2aad83fe1f02846b5d313ec05590141b119aa0c453988c0ffa70d5067355a3b110c20533761b23419cc863fe8032321ad8461f3fb105fe8b13e409486047e02ad88ed537914aa066a805409687c3ffbb2285f05e93a46cd4291a87d1687621486e0c9f6d62c97cd65b0d80c5fda0ea4e6155765d9c43ff5aa6b54890181fc59a6a4b964161b1383c0544aec17138784e0f0701c4e166a4c9aa2041f2275f832680abbbd032d12f021b354973943297815f066f40d140382ce44a03e5aa0bfef69745c0818e9027113e88034d0bff9a7302ce61380544050f12969021912b4514b511ded7a990f61e5a3a525d8ea168b99c320209cb5a23669838a26719f4c2cf48d8c0b472f61d4c9ab545488d145f1f89ad54288e641599da8e8169080a8ef6074a21e0e22859aacd08e6451160cbe0311827c9ffc864483c9fa4505a143b1764df123a2c16041ff2ed0647322041472672ec8c21138142b07f9480b22ac88cd40bf4d623593d0b61d51fb026a67149023d0f5141f2164f45235bd83634b01dcd3d8a31f738107335018fad86c46084024715bd88d066b0397b238108d6c00a283b9a1b056f61ed1e5c20dee04848c971088c4705af7026aada10b5067a15adac84aad0156a5691ad8450b47235589e29a4702f7a6102b27a454b63e71aa9912968d51d2284219128fdcec4234b1340f23864362f8599a0e5a7480ac230a382723228581d379cc8e19610f8386ec4634b350356046a292d23206c58dcb0604eaa03e576012d0e4f63ac6451070203fcaa073026710affc0f999634b3d9f)))))

private theorem closed0_50 : ClosedState 0 238 (0x200000000000000000000000040008004010000000000000000000000001, 0x151511100055d5548040000000400000000000000000) :=
(br 144
(br 104
(k 8 16 0x5cb2420f238280a08eb32e4fb1cb63023e31b6d54d72483c036b55e5846ab0f8498251b05f53e1091c078ba073c93963e8e43324d9b3d5ad609c8e1921428420f3185865218b28113b1ab42e420a0287c851dd9a059c6756848810d91c8416925b85d5a5896220c0b182962576731ab03b62250412fc8f4841485b331803a2527eccdd242490ffd1e5827390c89425558423214221721bf)
(br 140
(k 6 12 0x5524442d7620642eb327fbd541607f47c5409f0c2eb3158f07c0213a242e55058ac5553ab3a9f83b1f1388d44db0c9557eef67)
(k 9 21 0x2cb22cab5843e325ad62653188c727300a23339081e92371b03c86731bb5c7212379cc67ab0dc7209c911e586e0f108019b508294c371e8e8a8b9ab2487a011d85550891f0511aac72322fcce3727e555561c99c6ec25307c014dafc7205fbd1331388492373d0865f91ec2aa867273c0ea2564d60887e4e22476f584616b9af664204e9ad7374712442270b968a3212388ea337cb124ea0e998e40947ed7b321e58e4031396908f83f138f8f30a87e394114b090861210d4b22a9223ab050b08781d1cb5aae8c84210942506a437ffa65ac75555692231b1caab158923716875147c76d88ac4bbc476375515bb403ab490f8503e273f0c95cea25534f16402c54ac024714e84460a15d0a1e1da1ec25921064ae27090081e2159859f817611181e33b3671d4cacf2185642986cd9c425083fa56afd4d5626d4211bf6b0501e05b10a8242143ec41267a98872c07cd83702f493685ae6a3a06444d99ac84ea47ce59f8f89b30a4a14129105915808cff290d52150fcd88430fcaadf66c559b73e3ffac4fa168422ac18f610cd0822cf55a982b5c139161451acc0b6200f2c5a6a3a8b908d654d58489ba902809f88a9b0843c320b83cab0bb8c320fa91ba243709bb0246e7ece1a91c675e86ad133b063d3342090ecb50950aa6c4548243fea10d4beb1548243f3960857a91a33381e67a91beb8e96659048148d55dc2a8846f721ad660bbf8903eb73707e3e370dd1fe92214f15605a98a77e2a8ac3e2913afdac47f94e3c14051950acb1f048e84e893f1188e1ea455bde57377751)))
(br 167
(k 8 14 0xccce0b04acb3ed986a2b05f2ba0a028ec258145fa5d7d6589800d9c28654bda259ba1d89d9877e8a6acaa58a7fa4fa0a258d4facb08a0a3f13bb84e392b89b5d18539045414028ab2d6e7ef3bf1f14abf2190557bc77858c5465b041b59b4b41401028ad0f93e88e210253315d8adb59059746054820b7e3f1f8b07a56770091459004b28a2b014ae2fe85ae8166a09cea336fe181c3f0b28c141f0387616016b5553)
(br 83
(k 8 16 0x6d559ac04ab13e7d8b0bf57472d19b42ed64236acc155beb02a8e1b358edd427d43624b489f57524a6006c42583762915d909d41f138d41f4be359aea3e941686c0e96818d5754209c3b5afbbe8dfe1fc984822a2284c2e1b0a9f4036200c042e2723aa52d545305f65d359247cc21ac92ab47dbb42a1743ab6531f033622a9852e96cc350d804dfc61665807df5805c6162198424e18a986a3cb215d47c5690d2d06e50f80ba254d46418f0fb080ab3150572d54fc104ea0a16132d80744b3c2ec2595567)
(k 9 19 0x1b60a7585191d9642492dc494ce46b058b3aacc65d981d79b8c46cb3959c5858c41a8bff2e5b42842eb3aa14b120a594c9c2e06129eef3e587659d89969b3e831e366fa1e83fe864f8f5ba854b392c5ca0a3e7289617251f4e43a02d8acc2b10a1436138863e968386d0a3e599842dac13a981f2bb6d85c1725636582e30928148d542d85811d5acc96890b6daab383e350a88615bb04c2a1ff02c009e81636733b268153ea656c26b1191623ff398b13ead84c641ff9bc7a522656dd29a1cc2f9b550ac4547ce531a851e0bf4058ac0e7a9107b6aa148d5e484c5d9888416c65a2284ec69414108d405b12706a13050b1d6086ae8cb64d0528cb64d830b59626431f3905c9909828b50512904b61321d29d627f0d427305129462609a18547c740968c5c4e0b01358d1a6e2d660b55d29181f5904ce65284caa6f27e94a5fb17fca55f27d8be058ec4e528e854f45b3e06d1f2c81fe41cf9eac70f241363004e954c2c4eab1e910e7329f0b666021330c265295f72e07d634a554898d1e852ff83e139f271d85c940b27fac118994c230b00c58e65304dee459f1cc020513916c5223e72961ff5de052ad6c15442b1ab05a5675d))))

private theorem closed0_51 : ClosedState 0 238 (0x200000000000000000100100040008004000000000000000000000000001, 0x150010100055d5548010000000400000000000000000) :=
(br 163
(k 9 20 0x15c7c9e04ddbe61e060182223f3cb0efd62f989c6a1185314220443fe608e285645f69ee240c541ac8c6a030993837db7154a894e9388432a749c068b109be7cc342d354c706019e4eff19f12a5279508401eaa149c721f07d0a753ff3084be3a9387c17c460daa1f65a95a996390db9a961095cda331d04c22331f80ff8913aa6568b27096263e865c8420d033d8f2329cf284c8927ecf6b904cf256861e18d4c423f839110ff2f99ef5c4d09c06be06b289e0d3cd485cb15ac1a532588ca81a516287cfc098195c74543c84f6c13398daed3f90946246d90914a25609d85169d28cda8b2159889b6610889e11098340c3c4f36e291848e2690b4d2d70f32765cc92ce2864d1336dec2a09d6e0f2d0d3b044111db3e2cf621844d200c225c93fa8669616bbd8b91115090a212b7009018a6fc22da8945e29180fb28b14da1ce0c527134824a34a66288447c045984973da19fa6793f6c1b9a6f9042b31c84998a44f224df2ed1495d6e3e0cc956b9be43e22020243e660114adced247b2a486233d8886f91ac2822b71493e89b31537)
(br 154
(k 9 18 0x139d66b21b89cc1fa34d603a489db40f05ff0787f53dd6ae730900f8a5bab96891433f822714ba4a896211044529275844b1b757398222b6293c86140fe825b6a92dc098911cb0960e2d09a0e2da709ce283179c2f7f3cb043e627179c7942b9941c42863a58a3fca5b94244c1109884de5ae58dc033984289110ca0e85689f4f21fd288a273c509c6e0343f30451213628eb9f08924d676328741e07c9443b0194707cc111384d0d3477098449f0a4ae333b492f194112b9d86e36845cc79cb2b9dc1d14733793a1fd1fc92a21cc1d3a6fc50065713a58bc445481e7e6f34a3e4af6212d1a220e97b284c86122a1ac35d1c28b58209e5f98762a1f9e422691da2f3ff30990a6f098e84eb8121d1f8459f6b94c6617da356e1fd2dc36a9c49ac44091989d6908a2a8892248cca2091cca296d26fc501)
(br 106
(k 9 20 0xb45e4f329966632a2cdec504e5a17da352db4e31383d5c7f1c4ca865e9fcde971bccb522a135313cfc2d91b5de66e0ecb4278895c5eda1c88dbc6516b88cd2443088b60f289b8963f3ac3cce06a962584573303472376b83c7715531ddae7b17b48084f00a74ca2b9c8889c6637458a632b2c0269489e472774e88809d2d629d67e889eccc6f52124728d4caa4db4683f4441113ab8ca1a0895dec6e46089959627298c208c58f6762e4444ea6047cf145b559458a02cfd4318a8b236f1e479e50dc8f5fbc08b28bca63c9b8041107ab9566a3345af21509c6e79cb0ac0ebdb903c6eae7e10a2cae1d8a79657116280415a49bca82a68b17a43362af811069e6a45eb1bd098e8a962ad506f2b117cca011bf997a950a89b48837abc99479328f24f5743658b92295da4831108a65cd2f822011bcad48a84d2cbd22bcc5fb348febd2f1841100e2b2c2f155f3352ea52fa1906cb21d49126b528861e22888ce430880886750089cdd2c6592daa276d178040e88ab85b59a49bca91839531b8c52f057441117f4472b06b117a461b8aac5a42f99407e7cdddd2b11134a5c880110c48228b0554cae4e00998da21138d030ae074320e5727a18473a0ca74aec510808781fdbf60f9328380fe61a8c66d43153d9b8f60c2860e75c53b28d8a0b646a3799b83d620e9d10999165132cee513993e254a44898511cca27b0bec1f63f8915e946e012312a51230a80c6a732546a7313eb274d)
(k 9 20 0xa24d0980c720e068080d0387ec54df1b4040d6154967835850cfe270760336a4b3e241c27448c2894906f684e3b5b839895b87ec8903268196ac7b4dc22a1b4ae1cc49c63ea63444258fc117780c9a154307008781c93d384f966580c040324b84022a66679d43bcec1c06ce0383fb669d0060e010574d631274934235587fa79076249e064206504db6e4aecb44908861a062991f2733b008780e33934422201338b0068a711c5062d01a684d41888cb4d018756e2f77010ee466f1980cb6f6850922199808ac3993838025a7f13475db01ce285c900dc211cebbe5f986f429a46f0fda680c0e8183b7593ef5341c4d04411912dc5601950308bc691449da489e110080342936f43a0fe62a6e54a5436cd68b4b70888fc4e0609d2352e13b01a0732818986d1687ec1f8a92a2f0d2481919120f0880fb5c9bd94841f869340f2fc9f90d0312a27031d8aa18228fc340d113840c8dc41c8b408b98383dc26f231a4664481c926f199181808c2357681fe0086f783983a6b94892280c0203f686894925c9e1d80c1c022789e8a790df6d3489f50c5fea62a6e0040ff941c03bec21fbb4021a3541c5a3910c0729997845a393b04fb1f994762d07711b87ec2b19a24223f8da650fcdb1ec21251f2136b03dca11246e4541c12db44416855b47e1e4230b552a13850391f9e8641c041d1c4fc340c2f45ebfb589e4d22a2142a0e2d0f51292014310d3a7f194d00451009384ce116804e158b240c346de523f3c5))))

private theorem closed0_52 : ClosedState 0 238 (0x200000000000000000000100040008004000010000000000000000000001, 0x151010100055d5548010000000400000000000000000) :=
(br 162
(k 7 15 0x31470b6bb69c61b32ccc3ba03eb37907dde9c54011880cf21301507036e9245213c538879f5058b07c039604b7d66052c80bfe1be7830970ac566591c222018b6122e04c5148683884222018b06b089cf681cb23)
(br 92
(k 7 14 0x242d02ccb5fa94c49a12267b06bb445b92a5db2c84b7ead02088110f6d17ec6582445a69edd1d44d211b452cf0f06cb265678645957188589804ab04c7100e5b74961703163713e37009243f846fc2725c21841fe370ea1d3fb5dfcc89f3fb75ac1ffcb472dfbfab01cd28304424b151dfa044c1ae9d4a8b03fe0d2c2c8b20ff08c19ceb1130dc5)
(br 140
(k 9 17 0x348cff039d69c96df0874e2a214e2dd00d49b60982a158a273b46d330f83866db0137c029201c92f3bb4ea6057ac03939c415db7901c92276621932168e436251f199a40217fc360122a7f14054a99b3e00d7e3ec5793b8ad3d580a1b0092c0102bb80a71696e80f9a42c17d80ed38adab305f60082da4f677ab00ac1cf9d8053662f080e57008da485ec507cbec58f13a76b002a6dda503e71331c463926dee806010040300a7eccc1331167146d558ac0fb9a75a48379dd02d38031d804c50987c7fa5a0842c3e2fb04d8a1f1fa4806290982802008184c2bb88ec02160fdc47d0dac5701a1462c2984067938c7a584302cda0c95ab01736ee61006169b79074962192e6cf205c5158b0dfe05d381c884ac66b10b8b006a739708f827458ec1c2702d5faa92b0083e4b7087366ab3377cb)
(br 150
(k 7 14 0x19e9775cc8040e53bcadc6b088c40366210cfd0481e9d2e03b7daf155647adc5a09139e462823da2b839e5241101c12061b892dcf21a5c80492731e55d6e62398f2ae661e41a624ac48f2665aa64a8441a06a295c015cb156613e2c84cf7c4284889398c466a63d59c79a4fa8b4b61)
(br 142
(k 7 15 0x44a9acc6d67e85aed0a7ac1c5e8e4240e3b45aa23159d3b581211349ac1b72a88a63359bb8582b039e4bdf50ac073cb6fd70532005924f1987addf40581b3ca2270080f8bba044b20b608acee0701df63c554dbe1593c0e279d4234e0586c0e42d48fb58b95bee80e0b2b8b9b)
(br 72
(k 7 13 0x32664241607f4224f148222923c1207720d6220f830fa3e40883805cc23de532120b16abb680b2b8054cd64e019643e733d22c8b5902201b9139ccc45945b4869162b0df22b165ea42bb8599277010b20362a9a2cc535a9ef473e907022a730c5b4c784515988685113e4e6f58f1f9b)
(br 178
(k 8 15 0x5b7c2504a575ccca3d0fb0909e0d03412bfd030a9cd14c408bda62cf24ef878221881d9ea6131f0221f47895daa6ea05884120c89fb21298240f724bb3d12b910b98044f19d641f47dae55ccc449d7b46d359be40e0884ccec4311622d1283f6920d02c764931ed2ac8ac50711362d88e101aada5142c1e406da8a130741f62290d5909b8ab92c80c3e0187c3cae0e279240207faed03aaee4b34e1692454cc2143c3e063b0923119819c4761601838951fadc9e0675152b9b)
(k 9 20 0x18f0a86670a55d4a219844a2ee27f447cae427b606dcc9e01f6eb3b0e53d72ae13330c7b43108852793315cda480133088116db09442a1e0e2cc1bdb612c92a8507944441b70b6cc24a9ea91a91577066b903d38ac4c0dadde426a721426a7313a84417dbac023f51090b02231953ac6275570b185993da447509d3c231f92768ac9e311640e8f13088a22b3a8c4237f4ed62e40feae614c4895c878b95384d881ccf5b924a20143a153101925140f0703c13310181e92564a874360354d8cd86a981b04eeb09396f8021128db8b958b4c2c1b5b96eea3311a75304d1d857d5527909c22198ac02070f37fed9641a4c82bb6590682cdd58126123d22f5588ea45028469c45048443f3abb8581ce613d240e249ac0ecf573984d854c1b1254e3329c3c1c1308b74c20ffc5e42d38fdac3d428147f5617360c48f90b0240eeb0244d86cc7c9b092660d01a92560047e920e7909e09ffea9958869aa954cb0a480348a4afcc23317d8ca1b393cd487947a48342fb05f624959e66ccf19a7fceb4e5c8cc2613b609a6c5109a6dc2167084c61730701c922a3e0044207bf1720a710084c3905cdb08a7530914c540bec53361ab201c031e1513d324c9f51ec2a6a76b0161129804f35235d38b9330b2cf4519d48934ec247f8290d0a8ce6f7c01fe1f35d39c96415df01c0712a3f030da48b4566c1b09abc5))))))))

private theorem closed0_53 : ClosedState 0 238 (0x200000000000000000000100440008004000000000000000000000000001, 0x151010100055d5548010010000400000000000000000) :=
(br 92
(k 9 21 0x678c5126d2899eeb0113fe04b2c0a1602839060303df8031ffc0a161260c040f1b03bbad92e075522d978150d242f2d93ccc89758058275839a6772493c1101169d6d7078389e2a196a72d0d341b50d24c6cc0b2c816db6f964ac073b815542ba481c1a454122209a1fb4914a7988ae17d9724997eb52b081fd448062b2a9c4121d529d61d10d354aee15a7844cca522804e2090ea88df5137e95b6551b1442229279beb77582c9f72637e088a70a87e4d2e15c9e54b0675a940937ddf9ff61c03dd5247527a68c4528749e5b14aa28f912dfc381203028a37eaad62489c0e0893c62360081d12249e5d449359e416620189c199449e0c020086cd20ab68716018a44a2700c9aa50326f7501b58480f41a686611090a8384a155c81caa25c06297081d0e1c1293cfe12b6920c492432501849a7150df060790d341cb412a94193a80dac242d9b5da6b01b443f60f088388607f87517a1ada48d812112c83224afcb2ea2488a685219198189203088648302adafc6c07142e5541d1498c3804ea5135906051ac49129561c24361259e1e024f5b7b)
(br 84
(k 9 17 0x65a917e52a4af29064d39b1877d96caad1cd134ab2a1feb84895070fc7a956b859697a73134b44d639b26c490381f22516b7f34cd4eb85f43183b98d80e312ab45ae19851830793b7c07d203a69a69b139799a4d3a9f5ae9b1e8d88952e53187a6539808f2b90465431268458c240164be89ac90fef212012d0941e110c96ce6038451efa3f894247a378a59a1c6b25544f3ea28e98ca013446cb34e80422b57d00ea25b1e2748a4ee98dacc32b061cf25a2880b180663274e6023fa1ce621d6f4c7a361154a630ec6c1c03012dc56904e6b09019ae1901004f4e61942416e101f486621cd679830901978921d00a685b33194244d3eaa8b40cceb8406163d1b770875b791e4079621d243f65b5c03955b0884876251c874d236329c5069e1aa6ca62a8ad9eb638874167521c6b362209b52929e21d14270dd482b43a28d412b6a30a4d8cc041b26875332ac19846a850b9116b00a1c49138cd0e008b2490f0b5b0900c7600692a6393584a153656eef670b2d0a43b6cbcfa096b82fc95523063504ca82699ff2a3d2fc92a355ba450f7fa6428338f658186c452dcc5d60f0ec3637d98cfb36921f92b1e12044377a0e9e03f30601038ec3b748951fcc189ac6127517a2d4a98c24b7059ac223b1680536fc019b1afd633079afa6708893cbcf7418bc5a7d7081c6ddc110dfe630047bd16bd48151419ab9cc4599a88b4ee54a78d887d348c1b488add41824fa350246b2a4a8d41217a54fac3a600ef432090d98c5ea55278422c786dc336bf3ea783603a065935a2caa0da200c8b1e832d69c515)
(k 6 11 0x1d9c4630dfb67b6806920e019ec92751b06c5bc39bcf6021e47306034ba4bb8927b48b5da4149e4b)))

private theorem closed0_54 : ClosedState 0 238 (0x200000000000000000010100040008004000000000000000000000000001, 0x151010104055d5548010010000400000000000000000) :=
(br 92
(k 9 19 0x3c5ae61483c7f0b65528fc291a86629070a5561489f6b21603834443f5f8448965637101fb550e20f5b558442c2469114d20d2921c4421daf6d0d56091327125a350e109990356cf2959010d2152d1a426b10aaf80499054016b69450260f4089cbc2ca1d1607db28263d21a05b4813f5f06452149384b07c8da869d0f2d0fcea45054963248a496419978781ac91f96808012952cac181e099550c098bd2b064322b085e5fbf528865e978e848180e89088166903c9e1169b9cd279408fc540c111497c05b28fd149c0fc3c4e065a01b845a43092391692dadbae16921c15bf110106d32df8a831da8abcb243190f2404bf69098f2648042a69bf0990cb414328ff2c615649a47e3f8ea7fbf1f858041f83e43257d914b26f086616d4e878424b4a90c040c25344d5f81e4946a0d7e22271e80c6f84d0c2a9f58842390b0893c4d2712adf1d1385a09018deb64f0f6d2f1ac3d27e50d02ab5f866113ab3c6b1d466da030cceab681490b5561f0602364f8a5028d0020d0199279019a50d337e8159146b28d1649a8d24b0a94251605801874b94a94630a404360b0a83414a53f84897084a414023a02ab2527544bb4138a436150504cb92585ac29249a69ff049ac27028244c1111479032901fb1d09bf2fe04bfa50044e290244e8d5421aca8d4a9fe11bee2cf2481a020093a95160ff31)
(br 84
(k 9 19 0x8a35651e4bc023f17c027d1f8be152f190beca3f1681a152f0f1947a3f00ac6940a846547a7d1d0308a9d631d8743b0c84a193987ec0c8682c2607816f2130fda984a634eb686f69b12f1a60303de8e45a439bce6da37d883bcd54af4f40418c1a3fd3caf837daf8b5a46308d89ef1eca360a8ea3906df41db101328a6871a4042a5e3f0545201a4968f82a5e99552291d9389d2701bc4cabe28ae48b1d9381a87248a5d4068a9283a790a45a6aed0b453c472650193a03274068adaa51b0bc260a80e6ec415068167976cd80665128ed14acc4125957a3f5f294b42d1f0d8bec615ac48a1b317122c3e8f3e8329b4955fab1211e81a874e25f6365070c47e650386cb4e14e994c6025898c55341ae683f25b0083b12e6934bccd07e594c93cb36d47f1fa241ff4c8da5bcd4a8920fd88b186a1b08d88850eb699a6b17f4cadb612d866b691fa314db500a2dcd0b49e853169865054a875b42f8d83acd4d5b34c2f0bfa62d30fd9341d0750ad6956d61633a49a268d6c25b5accd88980197fb8040e6ea545f600d0e13094752a5e0743f6b131351683b4f02d621ab6044740a8f588fc3101cab08a85e1f29cc65fe9adb4449d8bed50b0fada5848033f22844761ff92a020fc2c651f8253c0217ccb2a70a78fd852425412250d08a99a861df588d5a401a5434031d8052bbe5b062486465334ca4b5f070f52219019c46f2cb4934041924a2ce21fc87e9a5a1c8d8730d8166a0d81dbed2d6dd3b31803df1581)
(k 8 16 0x1ca1b0052a4b01802951a80c891aa5a68353b4a8dc18527d3f8fa7f1489e0ca74b9f150073b01c18271953e71958305e3163057d1ac0a15b11c42f25c2d328a41f20671834b130541f03d4d07d3e5e3f188ada86c14459f6d50e9941819c4152bf48a714fa5bc81d1d9acfed20ec4e0dcab4c1ee9ca7d2c6448f318327110b940597ac45fa8b1b79a90c245988fde4020d8f435728fd8b84558fd16f33e0ab79cd488058d169f7dc9)))

private theorem closed0_55 : ClosedState 0 238 (0x200000000000000400000100040008004000000000000000000000000001, 0x151110104055d5548010010000400000000000000000) :=
(br 92
(k 9 17 0xb607fa05dc0e790983407068540c430a44d3403ec7eb681068c2810fd8f2690bd629f1fa057c1490aac925a06161dd1ab681268080699218ae1636195bca2750d8d4249e5b40c632491f6265380ca763589e4750d066da572c85ed64913610f016896d248da65529243c03750bcca1d43564ae26220d20137c6c45b606c452e750d01a1bc1a52d5acdb08ff21ef869248d0b2684a031b034360b6b13613101e1b37d81e5e0102fb211a5d405f679219260db43c1365caff2127468187132c1814750b0781e752c81b0f036d1300c2602c0eda4f1383fc02660673c07d8636d32bc86c892c8fe5cae0d87444842be78781d21528b61e920b20fd092da2699118d006570f088220f27ae44ccc0d89914134f9a5069aa53c834430e834924f5286321a95539a9d37d88823fe9d0c6b0291fea7130f310ea8a4d016109)
(br 106
(k 8 15 0xac1e970f81e2775335ae632f8bfb6a26802ab358f8ca1b35a54deea0f806c5dc1b3a8681e5a98d6216804fc3aee4f4a8a8a6050f8214d0d9383e665a8dfb1587d4c8fb124a60b6d35878980f8ea554f2c27058162719818da3e96112eaa644da8595b93c3f4ac4ba88454016d4845ae794d121e1f131d46ff878bfd01a3c9a1f13022452784c3c422a0898c0a02920da0c17e91e390bf58d62261507c3fd388e998220d5885e4d0bfe212bac414be21734be3a262795c262a27ee84a115c83fa0d5293e54c42fe85b988cfa49a0d9343f93c8943e645f9607844e22f214771e1c4c43eb5319e4632f5fe8da3b359123b4d274b61)
(br 112
(br 150
(k 6 10 0x6ec44e0089c3c43d883544662b04e1a01198a6452b3103c1a2103fb6206c0245731f81a42b13161184d68781)
(k 9 17 0x5eb71898c8a04cc4065a019cdc20221ca362351b0d60db689e747ee159124b12689d722b510701e364d188b71b5c91462a22b09b72e5248aeac031243c62078449a455115807d9ad6457562ff02f5f6a9cd2bea37d8364d5abe9fe4540f5baac07addb46c4e139b4563580c568a2c8d988686a9b5a81f0d8588401109f5dc75249ad44f30e0ee5f0b832c8420c9bcee163601fb061b070080b9b6984da58c0d8cc2775534dad454b19f5340d66c1f91b01a0da4540fd81e190089c0cea1d43d643405949640e0101d3f27501b4485805d40e224d2b70b4987134b2254caf715c4ba8568733f4b76d07f47d179681601438bec7c21038d292060587fa109bc022fb01fa0e3c9a52e93562a078840207ba89c37056c4185934012c456452d1f21c0203a6948d66a1589826966ac0eac56c7c162a6343851318a42d13bb99c54df797d1ac4c8460a89ad563b4de0707e8a84c0a8f8ae3900a885a495627ca6f25187124f20fb683e5b874d852571aa1d445426660f9b45210a1c9d1289c521fd6dbc842260f8098c08525900c5449099080fd9dc54b2058d805d41a1941cb20106f3cb741836d633c9c4a01890de1601337521c0e11396d4ed438cf7c84750583c5308ad624df1fac43fa92862c44c030213b6c588cf040b3986f944c026d89c42019340fd89c426ab11315c449d709cc041feb7c9201108426a2a4192e110fd9d4da450786a3a1a8662c206c2c18c850ef22a490fc4e630721c5203012256206c0fdac44d5b438a8f98de42702118d))
(k 6 9 0x10207b5c6c0ab8439130b02609a5c0a49d8690844c363f816bb88443f01875561d827b1019be143615139f))))

private theorem closed0_56 : ClosedState 0 238 (0x200000000000000000000100040008004400000000000000000000000001, 0x4151110104055d5548010010000400000000000000000) :=
(br 92
(k 9 17 0x3ddc864212241fb0c8589a3ccc84ca510ea5df97660089e1c0fd82fb02d99993e0feb5c1289e8c8301821039fb9a97bdb1349e132e49a0327a64273e0bc86448cd36e6ad641b139ec0992c0ccf759fc4f0fb6112f63a80eac26514d0e92e08512f6510980eac3c4eb20cf59074930eca4b658589cdb779b60766779064577288099ad9123c97c429d0f04c0266270c64b65802dab25e4e2261e014d295722b8781ed605e22da92013106d00d26cd4a222704401b6805249aa5139bee1d8427058860c6e54657c803b90087ed4a2205a24660177138227735bd80fd8460c4c0191f61e01f12caeb330f6b7758160c056f6c49438224e012d83115d259e5f9038443c2703c22ca24a1c2396310099b082216ca2160e8881627723b5ec26eb28a5c0c44dad84221e20c7f01cf84c84d607ec4ec346b2aa0640fd9b57ec312591242176baf6d560df29ab235e0c0a19bf0b1849e59106b32d816e4921637984b202664382c0a01778011161310c5b65b278d)
(br 72
(k 6 11 0x3fda6a259e17f81fb0bc0c761ee903c0f05a693816e21448ff27ed34872f1f264f28f0689c0f89c3e9c0ffa3d8c0f388a632a157b9a4e9a00c1b6ad12f61)
(br 86
(k 6 14 0x298bfb0a350623300c72220fe90a61e9b322f23f5c1103c790eac40ff0fe44426aa4fd8ea21078687c11a716e010f1989c853f00c9a3a02c02273aa9869e428d589e5499135b7b)
(k 9 20 0x3b8352207dec0ae88917bd52fc7c180a1d2ac1e154882fe804c3061d0d81552f6ee1fa78722acbfa8f0513631060a1bed52b61f09b52c941c3bc88307f22ffb1a3c14261e40a3e632c952c9d509adeb9566795402b608f937859540e378080d6c3ccf16dde030133003064d438fc7255aba549cab2480bd62d8fcc2ea3e064360f0b15d240b33344c25531438cf5f839250e3e03c7e030b43a544e332a90ec2f6f22544e0175254c4192e4741d95150cc623a8641e3b054a87549198c694331d1542a1ac19c4572fb961110040e870444ed6319e6ac0bb90354d0b0d8ed6e2707444540787c163fcf07ec4e83c54040b03ec0f495ba1c9513bdbcada88490f1da54229e0d8b52a157b8741f0883d7e0f89c16051bb705a0a1d688661f5f82d352aae00a4e116b0597233edb61b0fa48eb07f58dad84c41980d0a310d9382c6313ac40e0ff96e110fa4b081b270587d6d9435c2d8d6247b08588896c1b0b632fe978986f590d844264a82c7b014c306030f0946dd409d289e25b90e44f0a0781f72a5613101fb0f2b10a16923782c620113a886a983e552db5c2a053ddae4f2d0757e61044aa513101af8bed7063ae3a25076c6a90a875ae0a1fe900d359aa992fb0988286a6b9e4ca627200c624fb92b9f8c6b10c43e220d1d2f1ae261943f903c3e6ffcd6b8cd07fcdfe16ccb5c4c144cb5d62610f8993ce47e0797c161f1d1bcae2713c06853f01fb018787d0a720106ac6991d774db5))))

private theorem closed0_57 : ClosedState 0 238 (0x200000000000000000000100040008004000000000000000000000000001, 0x4151110104055d5548410010000400000000000000000) :=
(br 154
(k 9 20 0x7912b84450dfe0fca4582ee448a4947e79810881629b2c9ec21d89c87693cc08942a009f8f63f717099665b8a5a18733c9d87616210aa1c0f42c2a761b81088983b009a5c2b7ae0086c3c8382da2010040727f54c7e86b62ccae3f071082e040fc8f74e912455702004bc36210049a218f70a18362f4183b4efa07d8956923eadc5e0b0535607e5f56201ecd578302f209a4581795890c293c83d62c12d5825741be87625149d582bd54a6d5b48eaab11150ef02012d99c01089d259e309a2f0081e0486660b2908f9770ffea751558f2b15349870f29a453e8515b409254c1227940e0d59482f3bf42fda74909c38c121d59060715693023b790df24d1f475dc54b4510896c430b40801039e4a4070b4021b4902b4967c8fc750e1e6c3eac40b08f0a74e6d233e5629d7706c75110a93a6f348d5c27377099783223e476ee13cd06c2213310bcb213045513100eb9682a2d3f077565109ac4251d8b419770104fb09d8854bc753f816b05182a9148de3b0e0086c4fbb13e855ad49b067d053080d8060c14c25385f22722dab05dc0cca416890c829140c8bc140c37828ebc8a885031da0c0a32c2a06271da0c0a9a02d88761b37ac44e052f1d5621b4185f22702855f44c770a676037aac50626a94b9f)
(br 212
(k 8 15 0x2c48700d532b3aa4aad0d02552ac866d979b53eb728892ea551b01c15018ad945e3b5293e09b2826752f0aedf2aaad0d02061615c075608659573e9ec6c06ee02660260eb20d4780c53944d60e0b1acb202152d8cf59018681d89c1c1a0319acd5816aa861e09d34362cae4cc1627f476273282d54271d9246652adc6ce20d05ba80b53166ac1a6b0f1949a951382c1e5e22004b227113c8271787a94922c9a8696e1307ecf20d01a010d88ac879458f158264f0e0a9e554558131)
(br 84
(br 46
(k 8 16 0x7203138538326b7816561b0f43b734e8345314938ee3b0580c1a0d9ce75c2b602198c4079502cb40a8840e9a03cab0ab82a9d3886ce607ec26b308ab8111391454e60214d6cae1e1382c523b2744e22b985426c2623ff1c49d3bc186c05805d21bdf02b0d04c1e5d4d664c874068abe04c36c6349157cb413816b606b0a9ca90e14422a60e13f4b42a014d6501656070a8043c80ca20d0b13c381624a94312c8be06a61a8a4d3f1642b83854029a45004010881c26794d0b40e2c80da21a8aa76a1e5c4ee3f0a849771686c1d01af87b1bec540e7916ca8fe4e90da545b4a130543a9992407c89c930e15655b55)
(k 9 15 0xe5ef0420d61df870445a012ac439eeac1aa206aadd60d4c3895c398682e0c2a1f8041d4c3c108021109b089f7ca509c8a1a0561c0f0d1a8034ac2a662394265b875505e211d99827108541c3605484ea1b611103bab599beb36111758f6e13086c0666021a41c262114c0e2a55194aeb361358781e891398434530689c7606c1eb535acc44260086b098ac85b07fc2c223a93f6610a4eab66b87ff4c4e59017723bab16d540d8dfe162da4836650120cb2616b03607c91f6162703605b0ba81c443980bb81b3885ba40e26c60763616270ec520186da6c21989cc4aa222a3099e251589c4bd2b09896c921aa61083d0b088844f0e591dc260d08885679eab0a54a492a8f66ff610a4060d10b3caab61561c0b16d2461016309c22ab1533dfdb18cd60a98c360b00c52422683236ea01e3603532ab0888df29b1ac400b95ac0c6b008fa2ff4d16c9f902202a630aa8d64fcb7d6e1636ee1b4021e138de13289646c06a61a0ff))
(br 196
(k 8 17 0x1025fca9443ada04d6550470e438ecff66b04ca66b3ba487ec369182ab1118a423409095475121902d13234903076194688caab66b0b61c2aa99ec1a211d1b0b00fb2101e94761a31eca6d15604130540c36461603f62a231f4a68d0fe83236036d80998032485842260104c23705665513358342c02466201854f60de42165941d3407663c9f426aab106831729544c2a0d230f154260d08ffb906e651aa50070dcf863be8dc12c8344cab0e018045e0bb311)
(k 9 19 0x35ca812058c762d9561a810301d8787d8d859be8d0a6ac444506878220d311dad11c85a247706f786c790c61e054c0a2cf0fd84e0c3616491da0189d1f68979070cc0602018061e270d01a1e272354e0d5feb83fa560c671ab363ef1e5c216f06310d858054c2b031e1e604062306b5c2944925563041a13d740aac3b40864ab9e298ad6e69490fd8522c46625563d94d240c409573d1a6b43aac9236164795c06588061b1a4271eca60a041d119bfcbc2c8103f61e8d80c731577013303a710dc382959b59ecdfea51e604c46fe0acc6ff3d88ed80e0d02a0707d94cda3b036bf6b98ead665c99c3a2910bb809990e0106988a62f3a9ec021b41c034e1e41ca22a0d94cea030d1ecfaaa0561a6081fa2b5613230f0041a8d0dacc45643c8a9ac0186acdca00de56e010689c0994a65d40b7189fb4d7b6a5873bcb201268650308934b2012952d58020676d560c8ec2a038303bbe2d0c826d636160a81cda53528ec1d4798c2a161640655598aac404cc130d804c6067c810688c01a17f9ad6ead0255ef08d1e0d0a818039dd5884aa36166094d1e81294551080c04a707ec531b01858810180a4bb9980d09b1a9cfa31d5acd621981c545955091718694426b353955648c3c008553436220ff)))))

private theorem closed0_58 : ClosedState 0 238 (0x200000000000000000010000040008004040000000000000000000000001, 0x150011100055d5548010000000400000000000000000) :=
(br 164
(k 8 17 0x5f070fe436d2986d21068781706b68899c3f178cef5162a1c8441e351b442110f81a1e0887d2454350e84c1d742b278cccebd0cc7e921103a2e258883cf25d0719c1e1be604d2c0f09a07ce140ba492c1a37978174900e726fa15b52c672f8101a914b17817258bc1f332ab6a48a84f40986a20d0799c55942794454678505cacc4ec172887dc43699e0c21945da619981c92326d2aae8460730ccda40719f9808750125c7aaa4394432074f0646f03874ed744ff337)
(br 104
(k 8 15 0xe8866540a68962f018961780c3a863580e042c1d0726af8034e8079a3d43408d8951b46885692f54a4d688d9881a399d80d2c0b0a80c34fb8d46cbc8f3486c6a11028eae86a0a864ec0a1cc8715a71568c96ba03874ca793345e768501c855f3e9e46e067c2f12c1b1792da53206461b4a62a0c8d813494bcca364e0392cec72818ec2c328a812a6a4b949c173381eaa0d194ba32061742a3679259d8118ba48760e0d8ec624b0d00c2fb0e4c496ab46c3065093ca1cf29c840668c86360d03f4a15f2f02c070d3111a0da36501e191b0691ab4a70ca343e1280d07cd4304e1a07239b3743b2f81f3)
(br 88
(k 8 16 0x354e332c86e561241f6320583406de802a2251ba48a89b0c8350da6044d26ba14682e19a7568ab08e23b02c1aa6ad05231430a42e679457c290b80cf54c1c6d56a5c592921416ed7545092a6ad4285fd348850aad290a94e0b42834713f076da252f4330c2e030aba9587a190640e9235909999201d0a152b1b47a67ee128fc7a85451f02aba6e9e80ed329a157a52214163f75148e43e860db11850a698540d428be6b6360401febadd9923)
(br 64
(k 7 13 0x2f450df29b681edf29f1a4af4238d2581827fa192c048f6988616693e8524e33a845275128081ffc9632028b1f5d0030d2f0088d1927835d496650f9d84d1b1191406430674c370c97a431b22a796295119aae5430f52da41b2188c291393cfe111240c6721a75d025495ed09144f433b61)
(br 96
(k 8 17 0xbda64d83f22286810b6211287f643e6a1a7d426525b493e0321d85166f8bc52b605c164ff66a045e1d548424897a04e510a1c4acd40b499b537a86128059a9f54a854c37a2ef42ff73950286fa3e8c2a71a4b5d0aa0388d429e5d4328486fa3dc564f0e819158fe3c3f9bd03a188e6cdc06c5f302548290c248da430e195688d25c38ad3109cbc962f98105f23ff82f454b2354d6d741910ab4440add51a275d8b1f)
(k 9 19 0x348a07e80c1612808ff9a2f1b4a2cd008969c8714a25872c808dc0106e69e99a06d38f402d2970920fb258c8871f339766f19a34640a7c5a2baaa149a41e4e69635438f03e87eb198959e1ba883e7321874ac4fc8a465741c12e9f955065d5750e3694cca569223cca32219750ece03a793ff92d747c843d0867d0fbc8f5b46f2a94c191f01069435d0da84bcca16269a434ab4039ffc963e02df08492df6d01c026eba2e8422b430d68c349750d42354b8f6b0046f1585e1b751aa3c008ec3a1a8cca1fe3d2c356c478964a555d3cb4d46074526705834d30e069cbbe5506a491542e526987dbd335862250c8363c3d03804326e0cd880e3f9545242b2860351e374310e9410b4c1a8621c92864b50cca369eb42869d74f22b4d65958ada841a86d303f41fe2e80c8084b92bb4e2ad1beb086d328352d423c8f20352cf269079969af8f23621d42c9258f94ec4877d0a6be648d9f42c0d03892051f1fc363880e1da14d4fe36b12146a0345cd310060b0fa154c1a8645f21f09e14530f8586a1a8a963c80c353ca45143a0e87c32271b0642cbc5f4b90a871e6f45fb7be68165efaba01c9c761709c7662122da670c818924d710cd2e19489d862d2960742c36191d97a18268a5324b31ad2381))))))

private theorem closed0_59 : ClosedState 0 238 (0x200000000000000000010000040008004000010000000000000000000001, 0x150011100055d5548050000000400000000000000000) :=
(br 92
(k 9 19 0xbb2d9f68a082d00825ac1952ae8443a845762cd3322e81aa7529081a7a19349762f2fa84d282d301b3ea1a36129c1a2fc662d22691921a5f50a0cd8ce651954a2081face2e83928a3414d8835a092bab043be9f4689d9f0777c6d0fa713b3e699b13e82a5668362d2e9055fb7e2605ed3ba26819a71362c03292d07b32913fe88fe031dc9810dc416680d6e9048e7ecd1d32afa6440a840d51ee97f443fc842cf7686843ba3a54b2808262a664596ef38ea740e80834646c00702d2f572d3a441a40f6da69f008df749b41a4434a71a41fb48068c34dd19aac4fb81e71acb29b5f87664a720434016b11cdd04b416b448e4da308e0310b5a341b92a0d64690983ab28d56ccd384bd8e26100d9a69088ba2f0881fb3e2ccdcc8c3560ca953e05abf4329ffd3e53cd8199f065a5868c4c35c5965a69f274e23f1694ea93dc9810274e8666c4c7fd4c85fa1a28eb4bf4082d1b4e04e019fa71bb3ea9816b0ad4a86d241bcf59192bea90dc680229810d7bb10f432410b49d0fa31b41a00a2d4472019d4fecf020841e171f969c43f1684434112760dca20eb66424e50648372f3848620ea85a422991b727b42fb0c62d666021689a15c1b94261356f6019947e9f1ed4a6707a38342883ce2260e11b19300e1a3387a5d3583c98cc591899c93208b82dc4164a434ba2ca08b49c190e882ba8d034b)
(br 104
(k 8 15 0x254240e038525a4201a19a3054a8e4f74e0210903828679664f20491d4a590250aa51591cc4214291c320ba703f46ad61068429b348366574a515a6cc210d38341c81b37ea5e149fcbeb1158a63216584359461012b1995ff81a7a5f2ee68db3103f453c7b74a78b9b136612caf8af7da50c696e9acc24cac5562b0bd3ed6f61caecd6714307336bb021091c5d268ec9e07c23470a6234b9d940d13fa2b7b409944705ff43070c61412d2ce2eb9d0204a880d7b049759c65431d0ceda532187c994e6129cc3baf50692f322ec08691cea36e82594a6322561a18d)
(br 164
(k 9 18 0x1b4670698925be0103c32960f81a270aef8a66d069d52e04270c88b13869855603673ac9e0317cfc7472008343e6c18b24862d0d0b8fe07d805248b35a8976779e99430cd9045c19189cced9c9139aec3200db45d621f1d8e8a272138049e1b41f6b90f902438b55869ab0f887160d2d6709d4413a386522430f150703c0347b3834819fc5eceba06f290c697b1c8484fad6f81fb23a7c9e488789ea643368489ef60737065192993dbe7b371b4b94d8082e0c4da4710a5f6c55be960c40702470ca5c746ece1b91c9e7b0f07c470089ed6f6091b9c9982f18ae809d24cc066e1749e1f93c1cdc511d5319c2edb8b084039bb6d4c2e1fc5878a9862124bd8328c41c5472490ec4e31dbab0da270fb386d2981878c5acac851d91c470041e1d50b5f68cc0cd851f527228523cea96f868dc3709a3)
(br 140
(br 162
(k 8 18 0x24d15acab4ca2e89b627d5f082bb220364433289e8659cab2ad921526b4ac4fc0be556590bd92ba5ff3906d3d48ac9e40d2ed685d593cd4a9ca941df0acdb9b02b06ab2c574fab29f92142ed3d69ffc011983f361d8a4e2db00868027d2095a41488682ff8ac78051f3452282bab2961d8150fb104528e2e8ec271f814552413814052ffa3836b5572e2c42a0080cc4ca76190947a6501c28d82ffa5c8e0500d38d27599c025ff4b8a806df1b8b)
(br 72
(k 8 15 0x21a0c0173429326a93a0cea85008ec169f8ec4a520fc4a5202bfe48683a12949d52222bd4f51d66a450657e93e5fd150342a0500fd15488355a43a76b6907c5371a44e615052081a20a450a015925067dfa914d68641671cd0a72ba002295090c75a4f75d07406055315fa30905745402d38045d41a9b988f9201b241a1481c061f4ffc2c783a828699e2b4b9be1f5171c780672f22e9051e1523ce2010b9480b0fd82a6b6482a0a5d6d338e40c6185c0476250d8b)
(k 9 19 0x489eebd4c8950c0e8fcbe0f67fefea25439b2841416482f6070d19cd7ba1480c1d3b37d36022caac9a7d0501c7e912c9ac3a37d3e017b97f41f955a0abf40076e0ca70be43fea8f20d08a9a6416eaac360fcceb2338677473364fc8009ee6e9c3fefb5c7827009f99c6703a09ac4a1a86358031ffd9c76510f81401b39443eafd1501606f6a28679b2b03a1c5b480e7d01d0c72a94c8521f219443a394c8152f1c804cc57ee3ea7d7a1cc361d316920872d10ffd7a1ced83a2569435f03383817350a99178a202afb0ce254302868251c8be67d15742bf454388fa6f7487d9ad0c010e336051682a7a3e0bf486257502fd050e804a574052d2b28b9b0db13d4be0d06c3d730b6469cfa07ab33e835889119808fa9f4510d7d62ba08b369d0287644362cc2c787a85489f6aea41ad36057348d380ff9ed3ab2b1a9137229d3593a0535d4c7b487d311f8011d895a40a5202885454181d9c720614edc5e481a3f4586447973a8850cd582b17620be4826945af93e2f87ecfab0cbf8a4478289c7c210ca44d286239fd2219014fc3a3903070ba36a2c349f1fc78281a8b6d8942f5d7117f62ff99c7206560040e0a1941f6310d805c6913699c3239ab3379152f64d8145f202e98916b2c8562527fca29b028a832ab4fab21f151ec351e3d9ad1eab3fc81b422f969107221d814d2b173162e2913ed4e484fa0c1f9155941e7)))
(k 9 19 0x6e017d259055af515047b11582efc0e1ff068ffadd002475d25c1164808fe9c1a650a2390fc9e1e015905607158b1ea2a7bad00cea67ae41e677b014ba2a06c0a5d158b0d6900a15d3c781d920aafc0ad5f67d68934ba0f8f1779405c9a7593702e5d01fa904fa9603e6c9b2d152539b070483e0643c1c1201c6f36574e5ea0c5ad3ad2f5cab134869b60f815a48069cdc2b56d5cdbdee9ca0d048191f8483552a6df0048e4e986c456158042b03a2c642b47a703f47f0887e561b361ff0033f1c99d5736159b9ff50c73348590e8f9f4532b46aac820acc46e0120d68a8cea5358153f278cc5224a148f2e7b251da8d04828e4730aae80f154f1ec1502b287b3320a24047b12ee4fda464073d83a2985574d232064540e9e26c72f60b078f20fd4751e780a00506b40e7b12a255699f6c0a7b29cceac4b059eca70397415654642c21c9ec0fd259aa7d20bf82cb2895257e0735824969e0e91d42accda0c3e56814c21145e410085e01adbd0ffd64971ed2794304f9053d43603cce1fd6907fc969159019754e80c9fa51b4974cf1699c9e4299e8bda132a7126d8d7b610da1)))))

private theorem closed0_60 : ClosedState 0 238 (0x200000000000000000010000440008004000000000000000000000000001, 0x150011100055d5548050010000400000000000000000) :=
(br 92
(br 164
(k 7 13 0x1f2e54701824470780f2abc87f612b60132e011f83a7aaa750bc2235018789e0e8645e060cba95a17eaf45a693c9eb385e0267d3c5508a1e5c32bfb0aa7b09139240227c3c89a69100c129e694315)
(k 9 19 0x159a233f41c12d6b661115a49729cd4223d5d0ba5253cd8447b3e1ffa1b1ecbb3caa9b012452ed389f2b7320acc2c7a79203a1c2267112874bd29d495a6012388e560040de8ccb598466fc472e9ca17e80392111e8d8b6030891c110180da85ab1dfe983fc53ab40de8a858efc67128048e3ad4fa21d1a8c8ac191265d8724aa02e4715dfb4c3a085520848624d0c8fe454c8481e0e1286404aaf20c8894a0d99ab50900ccb58410d87f95a96b1862168384a0233a94327f18eec7a36d6d2860527f1a92b18aa29031fc3f5b1880c9c4ba558d3ee23493cde3a83f4aa8219a5c7e3f87e3fcb9a27f3477545a52a036b00c0660fc9253aa685c06d607d833253a866561287e192e3f9687eef0076a179fd3955e44bbfa0da5256c24431980a71399ad541642e05255b2ae7808aa7100851490942401552921d0092b493d6d7e47034cba38069c9e55411b7b0f625012383f60e85caaeb289d4a430bad1c02514d04a4f2ae784721d6955bf367b0f15407ef3c2f4e0ac224f12bd84a5d218aeb4792e90d566d24033985c17290adbe5543568554333ab58434d48bfadf2acdc38193d8758cd116814a941a1b4863090b44e1b831aae867ad2a46aaac2d62a082066fcc2c7a392338ac32ba03f532f203541cba69058c5106233471f9490412a685c5607d83c9532a4ad848830be78084aad83cd5a2411b7b25811cf4b99c567b4382f7e19158d))
(br 96
(br 84
(k 8 14 0x419340197944fc470cc82a957d88e1e038d59a363a018f65e01a24765449b1a4447c9961c122085f2a9e34eec3a322217e41b028063c82e53966c959319a3d78af58d26e504906d45dda81756cac9986bb87915d03ae597009ee1e1d80c32224f0dbe801450281e4a3b1244e85418ecac471b24c7fb03c061b35185ec0f0d9f4bbee15883efa23a0ecac454f0d406734b964765dbef290ea10ed3c8e377a6e8ac614d83c8297931969)
(k 9 16 0x325ffa54de0c89247038d8a71b0188e5f2a272a506090c86ef53c17ec828a2d03fa190d8325b7a3d86dcc3da084432031d6933caa111f83b4e3ff41fb094127ea7395ce1cc3024fd4de497138b433a29f45ae62ec7c741f114292d1add83f63d19dbe20a74241f4e9ab08c9723d1382428c18780c660d46ff41398741203872b124ea9d12e9149768644af68eaa888c30707afcde0fdd43fb607fb7c9f02474e639afcf4bf04cbaa8a11d398028e54b945fd81a44ac130e19792f45e1d50b946f03e4670704e7692c205cbcab0e248923a2f654f01c07048e9cc91768cd3a32257b403009bc6632220c83c0e9e769240e2442fda912ed412f256a7261982f862b1b44f075503a731f2145529089065c050095436413d0253d230e5ca6c8e4f0ecac1f07c755564538a61d4220ae59c9e191040a3b0c9592eab5a094aa5a2ec6684970a494172b1a5049f0e138047f91dc28a6832855a554386a5563973494e3e37a093c25ac20c39d4222490a09359131a49a119094de09d554f4207ec4b0e6d3ac3e6711436a959479709427429a81cde8d1561cf4290445342179043b0e9e0c9241913948fa413b50e6767dcb8028c8952f5aeb36c25ea741e754a8123b67188322e758acc233a74642095864f420824df4e20ed81ff2e3e348d50a008f48a096f30cc34da981ff2e0f005862b7591935d))
(k 9 18 0x489943519c9856e503208620320b88063b3a806689f47ddd4526d4926830a19c67ca25078084712ee9a2994183a91418d69d6c68a54fc0f66ddbc926221223bb4820091c8266128f4fe512383b0a6a091b032688d87447439ed46d207ec44c90492d0eaa820016304a282523b18246c7311dec3e7f6943c8ad823dfcd8173a9a80417733880e471b0647a353f9f40e291f5b28c53610faa82b0ac4a013d4bdf84a0117e92e1c733c845733c8e66d56cbdf92a69255e4173c87c5ee6b63992a52158aa2b73350f96822951d0911c039aa945b5a8708e07350ac12ea7f0fadc8ae8e22d8ad9e15a8819ad8f5ad4a6d67eabec4dbf897942ed65fc4a1296954fc67e86404c904ff129aa74e620924fc33ca8e064f65113832eaeb35075c4e72e0d4565b08a54f32e3d57f6e5509f86a111f8c96a311f8641743864aaf265cd0900ec3250c942072b0722d35398e23f20a682b352081a38782aa491c1d20f8cb85fcbdd0eb6971a61e8e53964b6fed202447008d54425398040692b60b806ec640efdcaa7114a0ea23d56c063292013d1b4305)))

private theorem closed0_61 : ClosedState 0 238 (0x200000000000000000010000040008004004000000000000000000000001, 0x150011104055d5548050010000400000000000000000) :=
(br 164
(k 8 16 0x4391886b38e206809fed90e2599d1e510eb4a080618af80ff41d0d620d3b1cc6221008b81e80f6d360272ba0187cca108345d138ede45ada2e8244e3b31224ea038cc6404011387cfc018452c021580443093f0f0e80076e1d56cf362a1be3b158304a6dec211994c57460241a378a8031520888e24e19fa2a7b078bb68120d20815090342a0938b681b362e4381a8215273f007d3318182e97689a40d26445ec2594358685c326303504288e4f45e415d3789609169067e0ca88d21e2a0220485360d27882228489ce2010240275549059c09e33f13a5d27388821501510221241393123)
(br 92
(k 8 17 0x12a332805be9b52a641a8bc7a7f5904ad5a6698c8ba2fa5bf17ea36d032b531dfab4041fe5fb4eac011686201b56f8bc0ffc7e06a946346c6879b41043590d8260d5a2ccd8b201a340ab7aa25c01ad03218d4ab21cd87864008441fa5d2a82f1f848349ed77e0442436a91d150f499050d47ae243008ba436320c2f28e0d1a06051934c4baacea070d98c1fad21a52d06ba821d811a41e2fd86437f832d21a6b06c32c64698c24a29c4360aea98c3c32bf8302e833f3285fb2f106c92185f54c607da487f7e120bfd761b6981b3f8156c24740280d14121d28d7e812f417b)
(br 76
(k 9 16 0x25014aada1c620c8ec1f360864a670fada1c0d807dcce6904b0b2b375227825429b0694c3d17956979b06b3a1c33c7835251580c3b3680565f43eb71a4da84a60f8087a50978d462760d55a3ed304d2a1c0d6681c02334342e0700b187a353b06f56aa8bc1a2b23818d43d6c142fd82b2a18804316d3181607009d8661f00cbc6a320a2c85607069d8043e7b804868285250821f0128c0a62a24e80a4301a740451916c41f0692886ce5e378c4c619338950af218c325f1d8290c350f9e494d29d0d5560795cda901a71139a8f4021f20831031e9059c0f455623506ea87a013b14602df19058d0bb1f41e485f2630190c1a730203f2b504a987c0f128040b0ba98cf5a1f1536c633d128bfa1c4021d9c7d4f406790cc1805349eda81c944bfe0a1e8d45e328d428024a3e0d5528325418117d06190040e7617144021f3903ea66b25434b)
(k 8 17 0x179fa54ce00daaa90f0dc69aab51d87c24991786c1fc7bd80d6913f40c5334a64030bbdea88a1b0ac7e476686c0c693d978781fb2996b923a1f0da01692ab24ec0b4fd76011ac7be828ca01178647e790320227068020047ad24adf3b8d1a52c0b834d42545a626b1e3d91c0e7509c6601310fc026517836340f97b69448f0f8542e0701db4b119809eea845389892c7a0098c960082a624b697d0de750d0087cbcec1fd1944de3907cc90a9880496fa00978e2bb64a3c1a7a3a02afab13d398668a6500cfc1987c054c3d00c1ccad11b1a4bc640328ca7428705d2da61aa8c2f3e83f2960be63cf6e7694105810338a87302760ec02b68138d4802634bdb0833d92c4b2ae6cf6ce339ec744ad302820943))))

private theorem closed0_62 : ClosedState 0 238 (0x200000000000000000010001040008004000100000000000000000000001, 0x150011104055d5548054010000400000000000000000) :=
(br 94
(k 8 16 0x28c6d0da8c3413b18061a33d8cc9ab0b3f04c228108a3901a39f817ba108b4e21d228444a909a537920e9f8bc9d0944e9d951688a5e1ca74fc06b21a62228730d954e23f1eb1e88d2c92d081e76909b2386df8cd8c749b2840be7816922fd692a8444f90a3421b90f506811087a2141cc95407d9d4c73c3564a72a895d1029a58c16914864d6381ab0120c5553b18aa8302cabbeb2124a84c354e82d0eb1829c434108685824d21b427514bb19f83683106339fc93480bbe022f6b031630da672898b0dac22030d558c63448a7e2f6b470fd02e709c661761925ac6b33a6eacde69aacd2ed0f0104d3e9d4aa64860990c3fe034d2023f830993)
(br 212
(k 8 20 0x4e626725d9e7e2f33c4a020d0343c2041b725b539fdb40d07d88e0d3f1b46c8112a8c04408955a69a70340fb12ab4fcc41fe8ac3d256401092df91f8621ba70d2545e1b06cb40e88e81296d338561e2a2fbb4724ba6b1accf800acbc87a2867e8cb61aaa0c4c61a0885fa0d3383d677c1384f913b6a48e40fd34629201068664fe81f60d09c5fcdca9c6217d8aa2b7f496d59db0165267078929f07bc84411cfd24cac30082ba74b99e793f9f63ab)
(br 164
(k 8 16 0x7e0c5cc15ed0d2486d0f3790269150692407f8351c0c1885cea156d1134672673580c854f33e7e138e5cfb41533055bc273980c660ab7878082a1c80b6cbf7681888221385c567e6980d4acfb1b384f0d0f711b5060d0ce99830fc0619c1f29d21c1855e4044acf93506151b4862f13171b4ca832745a6301a5a2f830a80af46d18a745c2298b3cdac37f690341e172480472031109)
(br 90
(k 9 20 0x1880c630c8289f588e8a4269094422030b84a8fcb3c4722b0e5c1a621283ad002470284ed8d14ab3c8a0b80d07ba12aa108940bec142227a72a83404aa83400c541a0a0e80c242755216d0842701f61d008bc2b9f05a71ff4cc01021310b91414773d64329fcaada07d81f06cd1f81a2f4182431c19543a050f0303cda0305aec0a49170cac601416ca950918c550f034d0061a4710c069964b753a1f85dfc4dd1090b48f06239385e2a8a238922bed141e1251814c61ae22c8c6067102a3f6305a905e06018e80f15068d283018487f7f1208432558310fc5242920f0c2f9e1727337c1879b4ce2c929980ad81a630085c063493ea906b182c081f80d9f28a4d5888e0b02dc422032fd3a81012fcce1b06344267f0541a752a2ca5c4706894a489678cdf848318aadb75020d0cac60d05a98d23463a31bc2ff0313e3f689149ac60a71ab)
(br 106
(k 8 14 0xa5544a7f1fe9c053580c3901dc908ca148b8465c6b1acb5a27e1f8c81c8b8667c0b8e8644c220101d19925d86d3e151d27c2a130344a52192d0fe3901b5a349f0aac84247448153151ad18c3a0fd4d074bc4ca2aec5e1b055ca19dfd16904a63649ad4652991acca3306063dd4d68b28bc0317ade5647128060fb02fb0b0a85c0fcad4153aca11db4cad1cd690a506d123e48033fa69763f8fecb5a239af4ff060180f034d1fc0776d107fc90a83e60c7f03ec0a5ed2433f00d064500c5a4567a0c4a2f692180845035db442fc86c0a5e178ca16014ac180bedb69d6a8603ec9232b340a1b6d990d5b)
(k 9 18 0x33cda290d24a040dbf23986491486ea65a5ccbc8113ec1396b442d1eb1e490d3429204b62710a68a809321fc803d65b67e5ac6019212d1ca5486164927e6563113bf32b610df8681a8d3783c4083466320f0874c862251ab6815585ef842010b5a76d0d02c2f2951836057eb2d2061a88d67808c8343189a248c965a4896786808de350a97ad8690680df8d87e2f5f82a179b4b592434c98d7e470332a780d63109655a2211d147e0111c02814d178892886a5cc7a228a3464b68056c22920090c8a3f328bc3dc45487f64d0de4a8437d6d7e061306fd43436d347f453f0926a01ad5340345cd1341b32e68982dd31f804011b004728a1ac61384c3606c4c7e0d635089a010684c069885c2c191bbf9f0cac605e362d9900cdfd3630d43027cada49be1e31e98a80080d2e1a51058e8a46319110155b408345f520caed37a6ad86c7f609436b60ddf18c1901adaaf4c61a380417c3f67f4700948cacd1780fb0082b0366804556d245b6d89f217e868a70aaf8bc3d642f3249f65086c9a2a0d1e2d60dbf9f6905))))))

private theorem closed0_63 : ClosedState 0 238 (0x200000000000000000010000040008004000100000000000000000000001, 0x150011514055d5548054410000400000000000000000) :=
(br 158
(k 9 18 0x34be812390c67518261e064b96c32794500c2e15229c49a0a058440f33884325b1717626060896d2e1793091860dad0b8641967dfaac44afcde2fb438ba050ad597e5b09030a3210c8299c44128440a32660c80cce0a46454232607424845262d8302a88ab6d46711c894f4042899cfe0b02b886c7f0900926813f818f25d001791294df8f2e79321865430504e052686c1c7f5a8b817d9483c921626b65f8940a49002050b128bed566709fd47e51207290f2119c03669341425338b86c058a40a2a71013d00c1745268ce2b16c4f90d1361edfb791c67f171380c05710d8bec2da4c35265db44936b8c29252884f260984e013fc9aad9c0726b1da3173383492420180943a6c5ca90d0528cb9880a9b4081e3583079069c6060efcf5319e45981430245d82414091a85812050101915e6ac013c91c03389e4861a3c8a8fe4309933f)
(br 106
(k 9 20 0x42174942b16290db4e3f06217db8ca49a42cf02fb759482316a2161953e0b13088559c251f86842ed368141701802650c544722201948686d21088fc2c19414c4060996b38e8bb018095617d80aab75651160a7e322c8011564aeb75320b2c6990682a18ffa130ba79b96881407d9b45617130145a4b24a641e2c1b42c2e1907ec0b0bb7c1fb492901613df17d847db0c5e5c1ff516320785ba83f55ab60c4942510a48188844c94745229c4406290d05c0605dfc06b2ce0fc024a3933815be0d19165560ff8924706a3ecad218df605148340437c340e8e06964849eda0b9d443153f0f0da1b128e40a738df631028689a0e8d84152ca8cb63381c2b0599d160fb2fc07fd640e0d044be696fdbc81a5b2c8bec0fcc5b680705836fcc44c1462e0f369091ca209858ad64bf1beca3174d37e5ba70d0a23912814ce088e45a0e1cab43f931bf8bb507f1d0cdf8b6114f93e5dbf139927c36bcc5ab41e3381f60782eb2da368e40fb8b13832fc5eb086d33dfd3a2c56ae1f202c19676513c1a793fa2436da1758cf26106988fe03d2c361fc98cba260d12e6104d6c649220c26ddbf8b0783f4541904d6cc26f87f7420643feba0b1a3390c1f8c4db7e4317132ab17178a4011c8c90c14260b86556051484c3c339fc2e0a0e03ec833f2b0274e3f0a48432004a5444b1f8e4063bf4323f07ec3ceab616d628c220601d0c3590d7e06176728b6872670b9ac5662084dece390c83ec558b80e9d0c90c3ca207ec4731994321680d5b3a2dbe03c57be670ba2cdf6229343a2919d3c295d3f90ca2136b1593)
(br 76
(k 9 18 0x847104d06930303d06c9548d86826d55a87103933243d9c27a040ce21ccb46c5c0c89c0c22830d813031c8e82c08e0a0607a4c9c340781b38521d07858440a81844e22e3abac3aab58a655236da5e0693a0d0b49a3a2e0b8ac23869d42e0a0681a1ff8d030034085d560a271502efee68a09d072e750e8351780ce6cf27a4a2c5c6c559a86c0600cad260d2127838210349ae4054f8eb38c900c36df95f0c20d40a1c1436421600ff9d0b81c3b16491c91526338740c24c558c9a294f05c36fe22129d45667074ea93038921d1b170df94b9153a1a224390ebf21068591a2b4f713102fdc18b462b57301a2117238ea160b89e05c4059886d18c58260b1d0cb395a838d3743c0c138f4349e0300d062f15114b2041a730c416ab02e04ab18632698322ed40f409b4ce422a062d9cc33da8831b4e8a40a322515751a606290bc7303260645526222043a19671d42c753398d6a936b3d19ca2257101)
(br 112
(br 162
(k 6 8 0x1141e0c8d81ffb1102ad0983f76c8156984df5fcc88b6a13592548a008d9343243a64b615b18b)
(br 214
(k 8 14 0x24dd8b410b18540c0344346225e426a2c615c305534448182fb02b76d12fba8c62fc99bc93acf0a89aa2223189423562686c11214a836a3920b845cc04358983516109449a250b8ac430d165b64d45855bf6f26180c52172683c293083c9a422fb1b63f98564d686068aa2c5b359868d25b4630a8346350a040c194d02fb50818540d0ca8d5a222d999035602036422206844361616c859e1e0696c5b03676ddf)
(k 9 20 0x17e7f0924700aed8c5e0d0dd684cbf3f84c1fa31ac41710d6d0292298700f0d81fb5ac6a953ac68c4912a6d02a3124da25d30369b430b0c8c6b17a80ddf40ab74c3ffb621a1dca4084d36bf0d0348e5610c7f61105e3f0fa9518237e2ecfcde253f81e008e908b97e019d434ad026fb18d0e15219fc1fa3f80d42b1218330308817e868ac4210b0a187b3ac8064d04a86330137cdf1d03686924d6d184c41718934fc5f9bcfe25408b8a427e6fc92872b084261e675956b58d2990688e5190e6c3fb00854bf21a2935645fe078c96337d83fe58864790d98c0fd01a626d6ba31306d922f0847a012f8227f0fd866fc273214834fe1d099c43fc9782e18cf2ad17bf09a6dacf86d0df881607dae46d2b310c4312b0da6f0b02c640201914550d5a4cc09482a138bce3030d078a4322247facf2e00ff9241e87366b1e46a0056e55a37e1a2c50c1ece1af0c360301f63f3293406494319751d4ce071bc32364d25406d10e8bcc400c655a0ff86cd888f52f0bc0c17c3a2d1482cdf47bb17df8971786d19893426874c45e362716149be109485f6da1f8040118b580c5f4b924ea7100948b8421c4d48a0e0b1b417db1a1c0725291ac424712a4854ac350985f67f1082a1880486d692294d06c7e3108b384727e44a59210948f9e678071591d8c2b5aa79b0fab)))
(k 8 16 0x8b6903fd947f731e81603e5764f3c835b41889e4c32ce1be32284fc6ad6d21f8d53cf21e0c966340c018a486322515ac25fad92c19936b1868e0716c644a018bc2fa9148ce9d1907fbc8088d030651a022202c0ff65034c4933f1e88a5103fc9a1e8a4259e4867e152f26c985e660222c2d2e0a5a4c6d67915f69705a451705b5f18020d03f60125c1fbc67224d920d07f964931705b3916594bc681c08224a82f26110cb385e8123c682f0bcf242da9d0f13194f2d106207fca868ce27148961607e92ad1075f19c168e23416313385d7c171282cce0302e24b93c428b0581a004bf635150f318169345486c906844046427018446b49311b)))))

private theorem closed0_64 : ClosedState 0 238 (0x200000000000000000110000040008004000000000000000000000000001, 0x150011104055d5548054110000400000000000000000) :=
(br 157
(k 7 14 0x130441fb0489c2613c425e75388185db465048327515011045ee74d8442f738089c1748271030bb689a581a1980a1536090ac1a358344e4173a9899c80277cf29610d7454f63c8de657b6fa0b681215531ce19218a808e81aed0082420f7c0d3e0109c029610c5c6a0c83942432b4aa06569d13ed802279b153f14d3a1da3)
(br 107
(k 8 14 0x7111c033891d2c9c271f05c733c868084e017b05c0201c56cfd4b8078b6d86955b44587dde4e716f9554405c05b456ce2afb456f6820903e33af49dc682032820e02002062f13834a3064105d3d2c3ac3b7c6929b699c1d21a09622f27c8342430901ce554bc8089eef3d869a921b38d49c0300e02036d718fed8fe6713cce513c8ce3ef28ac1a51ef271a83203362aa3)
(k 9 16 0x14a92ceab10c45e37a5c1a314b4104203379a404e61087a022e388de17458ed960c174ec1d0a470de96020d414306f01238376cf27301ad234caa0825ec1113812048ec3b3d42905b4ca0616c1c120ca97b638b340920a583aedb45c4b12cd6096d1f1a443048bc4e9679085949e109fc1a4f0da170719cda0988983c92c444e348b46b40a5ae8184e438ba08be793993cec4b0825d4b170ba967612778656f22d2ceceb378076d45a58da65271ecca22061d81c22419b07d8690c92f6c2ff864de4ff80e6f5d1a4432a3c9a4ba0bed04669b4b19fae725a84240c2e02369fc1d9941f6010c81db3ecd6da014bdb1f1b572173f807d84a1d0a1385d7e9c275e90e0776a5a783c889cf6d0a012131151cc6a271d84e3b650f40703ecd4e603804ed0aba138443d3ca04063ca18410faeb98770a33c6466eb1385cbd4c470682e1f0901296bf72a0b2822271d83fe04a0e841681af50a2f410ba5a2f1db9833019052c56bf0ad1e0ff90fcfcaca1d8acd286622620a05420ec03b60ada5041286f67202e01c0ae876031f0489804048642ea607d82e620fc09ef8c0d02a9612069d8431f71408321501510bc150108602822be4867b09006ba79000839bc065d791e4d65bb62a431f1fd72df4085d2089a059a0e6b3d8de022e3d8bf60485fa7b170fb28128701f67f04c2e7f6fcaf902013d8171321a09084179035ec43091531671d)))

private theorem closed0_65 : ClosedState 0 238 (0x200000000000000000010000040008004000001001000000000000000001, 0x151011104055d5548054110000400000000000000000) :=
(br 64
(k 7 11 0xf22d64b8c2f91c9d44170187c0429a0804e23b01a7927008ed5f24a02cec7e0311ef15d649e5ccca72438ed1600c0ff410c8ed5f2ce008ecc92e8bfce21d8a55f21c40652413263cd6193f0ecca033900c820d4381fad56769)
(br 140
(k 7 12 0x8525018cee22f8ccb26f1483404011d6142518934d2e228859d8ba008010d2fa5c8ef2593f0afb06ae914f2011d85c9465228590d2becfc0f85c01199c53ff0e4a43b7b4800c7af876010685fad2971c42e06bc8fe973a8031fb70e8b6741)
(br 104
(k 8 15 0x7a1d030fed1c35285cc60330c061761091881e39139b4671582c1a1c46b326905b0988c25b3d4de771e139c60e0b184e26209368b9a23d035d0049487f20a7d6506ff05319e8ec1fc8ca03091ebc83fc94a123b993e9773400cf413321fc9f746ec1fca940b5105c94029bc766a048e8f464212789412620785db40ba94323d071d54a2b62442330705d84259534158ff5e29b18c7f1bec3fb0bfc7f97aa3c4a06b084bc8dfa20b8ed1ee65e328e4c23101c12ce10e0a092b2ab680a470166d4407238f2f5090b89c093b251f)
(k 9 18 0x23f40d53a5c0363c9ac6ed5105c3e4aa62fa5c034844b76c26223938d5198b4aa2eaff56c5d069584a4e1e01844f2068fe0d690ed38640d471a65c07008646f17e406be43ca92e3b0199279216d01a6202e1cc60d6d0941a353c93b4b0a08d20063d74821b41c8e011f25c2a91d7c761d92b098b981a4507c9a27471683a036491d426a83f217f6f20fcaa61d42c28209e5ced15bab9867630c9e44705f8f03e49d8402820f8b4065ed27e069443edb058fc450047dccf407c8d51e3112a7363748730700862c3120316d7c0dcd790567f0c8597f3a868be168a0c4340d7a8b42cbc07cdf7320f9fed9a03e900b480d3d4b864631d8f431ac8c60d87790bda58445949b18cba0b89c451f87868bac92a834b56435ac8bfc55159ac5f328f43a1a2a96da825069fa5c019d4ac4a4d5b8b0acaa3f23a5c149543a2b070591c76b63ee23263c9a8b318fe668bcd47ef27100e7579650e9791a9958c5c792e8f97657e9765b079765f26a09c4cb32286d58c1f994bf771e2c87410afa5c7ece0691c3c9a176d6109))))

private theorem closed0_66 : ClosedState 0 238 (0x200000000000000000010000040008004000001000004000000000000001, 0x151011104055d5548054110001400000000000000000) :=
(br 64
(k 8 15 0x290f8d4ec82654a81fc8b482067e00b386a2504a1707e99d1edf4119c1635039d8ca730205a0403ccc940f390680956223f0841d8056cc3123320aaf7dec0c4ec020f8a4827f2d1a9282ff9fc0c4ed5169f81e41671049f96f8a4010f22d71018ac6a5201807be827e00c2ce2176709266351581cdf673b0ec8fb6f80d163f398105436651d905ca054ec8239861733a9980928292097d6407ad959f882a91d96d0272009cc3613804a4153b2050467bef69ff)
(br 144
(k 8 19 0x3c8639a05ac40400adce85b490c9f82bed6db61f2c8a9cc1a16c2c5b4906b296a0dcd0942e0f00864fd145b0c8a41094b699c590f0313a350d238041496d8daa3bdb0f9784a9b0b8041963d6c6419178e4a2653b034638f0f1b33c8e0507e46700a1e39339583fcf0ca6f5f17a547e078eb68e4ce1a07e87e3933a7cdb7c15915b52e108cd2ecf027283f2dd6f82fc80cd127d8fc1500a547e2ffa79b0ac128ed7c016f6700c021501f6be2b3f81ab0db426d814890107e5ba1adf6b41)
(br 94
(k 8 17 0x438d87d360d87d3637a3b683e210b57ca9178d81a4fd24957a66193864042f0f85c9b1b032b56377c82543b087e247f0d8bc3e7fb05a3310afaec3206ca439ac8b35a1c221a0161f6d33cd9844a3f9bfa47459ac369c5a8ac365c35438e6d1b521164c6e50361c519b1b3101c452486404bd1fec6a795f09fa3cdd9251cfc3785a676d2102c2e0219c8f25873fb0a6c323f8a427178fd9c328fbe02a54023f728161f6108ae5b54d8642b2f9fde837d9cabffbb4a804b46a30ad5360d0d87e2549004167f2f968d4c4540b8042ff0a83f51edf07fc32b7c9c2ab51d81a029ff01cbe2ac66da025e97cbc3f99f24ab787fc5f1565671b45e93ef6c5f96a86a067119fa0d07fc2a027e0fd77d63fb699c71491d81)
(br 112
(k 9 20 0x2d80e4705f65a012900e4b4a06a1fe593ab7e17c93ec4e808bc2f907d16030dc38fedac19728ce0acce0e1700ac8520b8b01c666c1599c2eb28b0c87f913a8abb17807163f95b1fd91601c1656db9b0d47e0666c3fbf1165fd6c290c51c367f458643ff5236c5f3a6c61093a273caec7a0200c320105a286c2b1293a5ff0cddb284a012383c320d4bff767f1e23a6c730b476365e21c3ee60211c321f731e86f35740f529aa0b18c021e05c7ecd1780496947f6679266c7619610b23f7f458076d5682b752f81c6b173661137166ba50ac2fb3a87e6a36888783f8f1d52e07dc59ac64751f8047a7f2ecba018f01cfe2e0b888c754349b308fc011885130c3f28d47e17c0d9aca09d771ef572d0a480dc38d47f52e55082f950b547601144647f377a0e602cd1f9756c0fd7281e29068ee6cb45403238a44a238643f0d05447b40b528640fd03432062950a28111b02e3fdb7f42aca2c808ca0c8fe452065396c523b0ce6b78b6672fc524252a891c5ead8c99ef8065d2ac62378d5ca5d0add829a70a8340603ad84caefc0388402c65d3585211d145e1e0608b630d15cd84cc4e3338841e7f17590f42ae51f19a7e5d4b8ba1503f47f175b055ca3e4f9006270f1db085f569ccdeca3f138f4224b47245651eb442635bb0b4f25f2cf49743989fe7a5e995ca0d4edd80c79a2130e46a0d0e744176fa9c0d6fa7e4071c8f93e56d57a60621f733c809a79a3f17faa913b4dd2ca23a2da6d174975c417c7e278f451bfe840691cc40d7f2ff5b5)
(k 6 11 0x31668bce21b1cc7aa542885bdcd17ca8b6cd1c4021f14c084c0d1d8a45b4085e3100b58fef6c94452f5020d33808e99a250f00c07d80c26358139)))))

private theorem closed0_67 : ClosedState 0 238 (0x200000000000000000010000040008004000001000000000000000000001, 0x151011104055d5548054110001404000000000000000) :=
(br 52
(k 9 16 0x1f89aca717484d9d0fdc51c020bd9f21a9c5f46c07cb9403ec5f7a60c8fd3a15cd1e6547a17e5aa1f85464991c8e9c479a57f03c9d0ab78b2bb07fc03238556cac01aca3d8c0bd9a95f55bd308eb2f2f60bd2a22fa8a9c422b4d7d94bb698d8021b3c9eba86813fc72be6f274e2c29b1e4027a1a1243a5127fb4dfcd503ec663221e6c62aa22298b21f8023f2cd3c78361a719b0be7e0da64f21ab7922f8f21b4ead4bc35cd0080547ac44b36028052ab52556c3a2c4bcd7d45418a750a01251bc6a3a42b38022f710e23d0ff9b473b7020d57a4a7933a3c723cedeeae827fb940ea9e990e9b115f3941a5fd8fc17e58daae9008843ff2a06d2ee51a87f7abe5e97a3f92eb76545474806549b0bfd566bdd7b04a5d5f0c8927112a2cef23b55e4fc139c57a013f109a6be4beaedc083f1297e543f3c97f441e5d1cc2a08ce14d3c027e1093c1a413c836471c47f920d164475f6fb74a6cd4ce9802c6795b7b0fce2411c86a1b3887f392791dc0879009f881635fb4c2279dff583)
(br 150
(k 7 17 0x7c1f637b28c47e067340c8962d5671c3b18638761d30ec4a12d387f31128f2db7183594020030ef20d61210bc53e31e59c647907ff2ad54da84feec17009343f672715432010650e55109cd9c4aba328fcf43f5f8019b25026091ffb3d893ab11e87cca313f90e4d58a84fc8b1f87c6336a20689d2e12b4d6227610f)
(br 154
(k 7 14 0x243a874dd08c4b1048fc191fd0802731b4021b1cd8a656c168e407423d9bc9064aa22150529723afc425b7ac3825e40c875cc0a8b69cf59aba0e8f2398d808c42d2281c02153f7d)
(br 94
(k 7 14 0xf6030103faca2f30cdabf30932cfb05f9a11ba7194d60183ecaa320380eb201df9089545b566cbff398259b30ed9f97e14efed49707ed7f0fa678aecbb4703e40b82c032b879510f2a170db996a95178fd120ff36628faa09f60ffcaad4310d97dce65e4049f84e7b22824041f8ffc023f90b52129826852a9b99c9136795f06f5f50b0a5484df0366d4450b2b2554651911)
(br 158
(k 6 12 0x370ef54dccac42a4ca3c134d2281109a8665628f1b01a3fb69bcb299a655a852420ec5e5c59479952f36623f1e5ea47834479731328fd622f9)
(br 78
(k 6 12 0xf4020ed09f5920fcd4ce1b3d4551c06decce3fb19c264d3db266c3b09df8b62e4a16d74f6134d81d4c150e8f4a1099782e0b08b287a7e32328ca120a8f575923f2b)
(br 74
(k 6 12 0x1b388e1b7b0b88b339e53a322c9bc2a420a8782a0739a6d441761934940401308ce7f15d385ff0d80e5906e9d84840dbd914572e6247a2c952f4e2c9bb793f)
(br 76
(k 7 11 0x6a715f4aa645f0a9e4c6062f8d93a0d0cb543a1b0422227730b4e6e94c9e4360d3d0126c1db98986cf15eb8c4a672f01a2104af80988670b8356a4fb438213134c6c2dda96a9b19bd064ffe24d631365b0980d8daa3c8e46a13cd8781b730ab38196317f5cd)
(br 48
(k 5 8 0x12a7304801534d8e76a048a53a035b1ae686a1d3983602008e67f1e1bfc2fff5a1)
(br 139
(k 6 12 0x18c924a8eaf87f1a8e9340d0599c0b679bc3d845242075aae95f1099c9a0b03a1b36a206b34024d3f9c40326f486cf430ef826d68b19)
(br 68
(k 7 14 0x2ac68f05d1e323a8243c360bcd42a3a2ffce60df609bb2685feca0482506865953a361707f6063f91c5e194d630196f128d9cc0d04a643a04a6b280d4d96d642ff04e6fa89a070484d74ad89a4e2b2ffa54032fa66ece91d8f0bd2e2eed4c242538bc9a14934852eca73124123b1b3113)
(k 9 18 0x906b942607a21bb0dc38241a2edeebecd0323bbb132697f57f60cb54531bec4fd42f06875ee18aacb3776a178cba6713c9343345e930e0d269683b0c836ec9a2f9ccbc7fe1943a1a8709934033c84c9b9a36439aa190d0102ebebb0986c07fd76f29a2685c0d098d9761b65cd091fc86106bcb4c250699ce6b62d8344aa687012b65904d723db7dfc0e0fc80f0c895ec16c292bf16d0ece128aead94078ecce1d1b0680c1d8a44d9d5f80de4e65e01b764ac7e185a061b26b2b697e23934761081cce254b91e9a0d6113310345287010621d591fe4321941f9098ce9731592dc78b2c28700e7b00ac84d562ff9ba70740633834940d2103a9503034c4125603ec0384b2804662c15864ff65d8bfe31470654500cbc3a4fd0d976f2478c4360d80a38689a170c81b3a559584d1dfa979326b2380c7fe265d8b6192f0b8d62fe865bb171fe51e1d5f115768b23c5f94e85de4327faa0086c1217898343104aff445789949a0957c5db42f228062a4e03a5e0d06cca0d17af898032f22ba40123a6bcbd8361306bee3c86ef4bdd3a600c36922903692f21a80c0e490d078265f673a45cb7341797c6c211f86cbe1d310063c0dfb87515cc368c44e0738ca292059ec74340d0983a2f1f80c2b360aa88e4ac5b038ac3f29470214ddd81a8a62171ed3401f1259563))))))))))))

private theorem closed0_68 : ClosedState 0 238 (0x200000000000000000010000040008004000000010000000000000000001, 0x151011104055d5548054111000400000000000000000) :=
(br 72
(br 121
(k 7 19 0x3ac0a56865022a831cc672c85d066115750418a9eb3827cf4570c64cc0f4151a4730885028333832ea2a4a9a42532710314c1a99418885a79072321114b99c41114c28a2490e99c4a02902dd190e8a5cc4585389e8f8ce8d078640300c7a7159378a41b0282a5)
(br 140
(k 8 20 0x7602e2714d182838982c338944db42381507d80c52333b3393e03834ec062e0b1302c760d01f63135b106d3d051f1d0b13d1334854b1648fa7c9a630f41c9be5c6607148e99c320b3b04c9a391a81968d220eb4691f368aa28ce031c876141509a271305092071726a140ac1c5cce856d04e250d03989d80d3b1c99c0a1f0e4422e5ee608f03fcd6d4150a14ed506390319a0a271c8f81fb573791e5322d3984c070f82cf4733ca14261da14f494019460e35f50a5aa3d22a16c40512bc8e99dc40de1a2b4281cec9a1f250580c6f1bcec2e5f178c4e2ce399c50a83168f47f4d2741)
(k 9 22 0x342981f3d4e05c766a25cc45e6f4139f183ce451b48ec7a0f0ec664e1b4247627108b929be3880e6c0d6b670032f674ac683b1549d364adb164d6ce56904ad43c787c271a2a29b6cb52c8b3762737d827c86b595a1e9cd6a26790d4be453c98c78121302e2615569e4c5541e89ef8078382c4a15c30183fc1e91ce6265303495b4143b1787d0a1707c2e0fa883ccee200e4a0b7101a3405b689c0ece7a01c5e766d0f892531773254298641c0c8185c3e161b41cdb0f85864a3f4dfef5711ad8834f424b6bd56a8f25ddaeb068bcd4f504812072b23835c4388d4f47c741341cde7f090682e1f46b68bdcc14b50984fb2d54e3c1213fe4a0346826174da359d841ec78269ce3c1c320b13e54e63068c6128b0ac1b1b6ab10500745834136a0a953fd685336b342573348289c6900c0b1f1a3e2a17d16cd0adc4e6268480d5904aada80953368f88d23434136b5a33806ac825168d0a2e305078edaa0d4c13fa8f803cab72750682da87eb455baf20a59e0d050aa0d050243f8c4906a5634098280f2a8284a88264d06f0555288ac1aa6671bc1a2fb00d53098299dfc23b399b68333f8983ec1441b6a0a9941805631305c42673359df5b)))
(br 96
(k 9 19 0x1a81d1483cc6298c86ab121c30f5d4be0612a846c530a492da67114947c2f064923e0f8a53a2f22cb5f46d0bca85ee65d9e5620c8c6d1790645f6495b75144aa2258bc4f224b94f33e53ac4b44503ac5ebd27a02018111a838782fb50d00c362d1d8223bbd670e639c08344ada193f8b829a70a4b44a07c8fe688706a85ad0217a7c07db6daaa133df985bf21570e2d2907d34359692902924f85c0e012f8e909a6ab7a82e2b12a6ed5427d01b0f0210b087e5cc41f12834ce0ffef40ddf1fc52493e829873f9842e4386f184d1ddfa88411f0682720c3c0984491d97c267f208b9283b4527a145a4167310b47a0ce1f53a3875ad0f8c818031b7d1084403a899cf4140b9e97a824a168a4821e021870247016681ffd24822e2b2510a5acf2a338060ff4923e1114808eb485947806d41f97a8451ffc032f1a8f2621e9e406d556a1bf164aa5b0d30e12aad6a022fd30022f6719caa1e82c221c7ab55e9e44f9459d42ede4f406bd1e4bd9a355b248288285670144a16d1e0a613389684823a3f52105ca2e0d0fa140d0990466760916a1f2f6999b1e0b91c162b0cbe8280b06ad9b43c4f102a2251da15720d3167274de814283e2040d1ca21f5aa7375190508ecf2a0d9765e9534904942db35020a95254e681209283ff7d3d018d)
(k 9 21 0x2c4f46a7320ce2b10487c941b1e812130d1582c098dd29cc9d09694068b248f828261bd626a717928c561f7306a5a9d1da0c081c8c828947602d29864f2b058e876730821b8d6304c2fd0164743876c4e609bf04d6c14e520c0b3804ac41a8d61a311a6179064243e4911a1a1f5b051522e19094721a878117c0ac1b1a0b7e0f0b5314e2b10b484a3902242a76946d182369d1fed20481d1a0ed8d1b08334697c8a852704cec35413259c51338ec082d58984245184b986c1b044fe7d7958824114a40e111340e6a3b790d80c2668b9875bf2be5298443c5a95e42fd8adcc0f84e054a73492fca4b1073465e3a420a429cc825886c1a87436261a47047390fd8ac24141583e0d051dc080fd9ac143a7f209d6fc054087faa355884d62e4a5f8ec2387ec178c028681a2b818d09c138682954a343bb43a558151970bc33dfa8c6d3cc436e644d62a908a4d5f3e8c30b08934c60d9d0710b29268ecf4212681c6364ac52476366683eb687090ec5e088ed024d0fc5807130f8627d3787c5ef292e60a1e4e623834b6c23ca8cb65e0a1e148b48a0a45a0a69174282d672481217c8e2092491c5211a30540978e8131b4299a7a15a088b1d8a43b6fd82bc8422c4240a1b10978bec0b828ac039620a267913a14830261490ed3a85208173b0489c692b6855bc47cbc114ebe8213cd88340c0cce9483e26f4b34f4190e885128747cf40d0f94814832f87a03438a614028e45e3e29732144a03198a634548e8a5c5e4a94e8b42d3c928c6671d418101)))

private theorem closed0_69 : ClosedState 0 238 (0x200000000000000000010000040008004000000000000000000000000001, 0x151011104055d5548054111010400000000000000000) :=
(br 68
(br 106
(k 9 20 0xd8d41b0b8848f321d49fae53185f9194bf6bb691352e6917ec7e01c911576c91b4103381a252c670ce0517a583f4892faad885f2aca25905ccb18503eb500b62bb4aa5b29a8050681c3eca730428285673128c0fa485fb268a562e6674b2d28c6c4c2fd87f62bb3381e3f03c7fb6965a9052a0a0ec82ce17188064101104fcb1338f9be010f690322603f5a47e43a7956cf43d8c68a896dd0673f2983f46fb2a8abc843b492c47128988a0f03f4760a01814362523cbb39128d1082d3387a1436413ca344c9e1a099fc1a7693cff9e2e1f6d04b1f65298160328c7cbb058bc175d82c0642448e40a3e954b05c5203c2e4a5e9512c1fb0b83ec5cc4c9503c4b06010bfd4e632f4feb14a8fd2c13308264701b2b4a342f051a4a61a47f24a8a07fb2382a369c263e2a1a52a05151b1066912a55940b92b680225ba45a7e9515795b)
(br 94
(k 9 19 0x4b8fcd50081e0a1307e8264b02b24114c5d60f050387c021a8ab67518280e5e9d1c070950a9608eca2f7b038aa784abb2980269328280a010591cbc012ec1425008d8bf444bb58e8c87e358ea542fc93d2c07e8955a6bdb05e1527c9fa7568db4b241fc8447414254c6f66b568292c256f823d3bd82ac898f6e53183e267fa321062fe750c8364b01c49b44744e79d6cf2382e54d14a80c652c80c991b69649080fb1884592533b5b65c08e7a252e649092e6264b68e8721b7baec328947267214bca8bc089652c744c340e8aa649f4b19c02795f4b827028a8e4fc7907e5c940bc3a0a088080d9c1525859082715468943e9e4699c0203f60a29972786b261c4f3c84b363381fb6960352e7d450899236150511fe4a89472f702a58982a03014ce291280cc40284c3e9267651949e762f8540e023c814fc755417b48222f4d05e4262c92ed923625c350e631da503fa1b10865198fc328a2297c8e012f0968a394160106a281d8d3fa237ded329f1b690843f0047f1af20626d9700956328a72a3e5412e8a546da474a7c96008c5ab1e3f00c7667b5691a41a05871d1581)
(k 8 20 0xfe1103a2f3b131fe040719c3f865341c1681aed321d0b653589ae605cce0d2d4a91a16733a46a47398eb08b6314f99a314f90831adacda82b0bfcbfd3f8640c1f1aa5804291a8bebd3f81804b4d11b01f2359569150c62edce42074398d85941643eab03150545a6a30a058c61130540f0318502c636d3621bc5e1f1b12dcc18f35322f4f8d8bff0db986585f4069099bfeecc62fb14ab28192cd884d4a3617c54e62a82c36263a0d11011d8d14fc966b920a0049fa4a804c352278452a0140c681e7e088c40f1ed02764a950b4fc950bfe4507d3ee64a3f0169019674a86c0c760aa8c720062aca3b4f8bd46d21c86c3f1ac227060ecce2a3f4080466866a5aa3b0c35200b49280f593f06c4a3b138379)))
(br 72
(k 9 23 0x311d0c6248e7520cad439d4523b0ba09063b3acf8a8040505f1eba5043fb051c916ce19c4a83e23f86416de5a0567f0e42c7f95f1691eec01f2bb16abeca70f85827cdaf4828dee9019da08e8163b0c80c721c814f4369bc5a47051d4d0052d0e869adc44189c0a1509c3b4189e9c2aafd4101476850aa68568d428182fba435043a0535b8ca80d25338e43b02a3dac3a0a818826f4718cca351c99c2cbc8909282dd319c474d61ad7ce2853d1cce93d429942a7f99f1300235149fc330312e3a678b0ce8a3d8d4120c3d4112e2d4f92a283a063e018152701a09c44c1fc81f29f7387aad1344de737d8a83fe1f9055ea2fe8bc6f0987c060053603138a9bec051f82b9b1e8e84e3c1ff1149a3f17c6a0882004951a2b076a4f8832bf7c57a12ece2541654f8a8e226fa02a0ce27f96927cbe8507f9051d0edcc831508a6a1303f6b83029f455a4054ec52264500868e257eeed882fc9551a3e338c4cc1d1051402650afd4109c7826b523cc6014f8ff2b51d171056a45179883ff0a9eb6a5a9053eafd054b12f20914047cb51cd1d9a0a8e82a752a8c98c150042a415a8e8ba68284502cb8257f1480a9f0365cac17120ff80d0500e6938170d4f81a1d0ffd6a0ae22691a3f329c5765ff4d8fa17fa3c26b5f501c4703c69a87e973ea289a2f6f0de613183e5ba4b8fed5041eb1ba51a208647f91f934560c0de40341c024aad4c6821f18cf138a3805f5e5635207cd4e20fcd6c56a0dc9)
(br 94
(k 9 17 0x38348e1956a0f8085c76d29b1517c3c8bd7c17afbdf558c6147b4832f28bd840ca7f95a4bfa7d01cfe0c808bc05abd59693cda85f3f80fde76500f286901e303042d24f83f30e36c5c48a828fe19389065d9098804014635626155f094020a82be82a8a1d81522b497cf20a2520c2a03311cad28301d11783b17a0d3ed32ace07fc0267900af9ced41415e763194293d8080c2f3880cce26d20256f69178a84c1565004273efa3a03caf936d58c7a9501c6f838ff92bd1268d4795f254bece3393402d11d690f43bce2a7e1a22fb56e9baf22a0285c4c9a07c2e5f25c9cfc010ca54fe5f6711c4da4053880a130b8f205098bc6c62cefa1f9e43f0d4a8ca2513838d0bc2fb50e80f2a1e9bc1083b1914faf209fa1fc8da3f03650bf2171ed1faa0fc02f2659b1be7e54992f914bc0b239145132ca9a80b0cbc80d00b187fe3faf63cbd030f299650ffc6d143f13206cabe0c8f48f3fa27d69a9)
(k 9 19 0x620d45bd26d009e86c63388c532010d8e84a3901a1d9ed1994ce398305a07e535828982ca2ed4b54a9ef4c143eb10e65f069d8f13b1cc2e1f4d14a7fc273f03ee63f0ca1b1e91794143d28cdd88d56526b1875a413018c41901301969db4ed8033a9fc35620ace2a1384ce21783eab0ae2ca432228bc015eb4a7c3fcaad1627ca6da87e731a8148d58e2cf60bfe3ca31f690fce33e18c520e5f0fce28a0f60d4ccab197cd43f4f8e989576392038b4be8f3343fb4d22da46311d367c4c144d1c86452671fc1bc80d3b3c80c19b5436891fa4a2c320c99c0c010f4028925019d8a9b6257244517a2c541af20e29f9c90ad882c680db4c684e15130768b22c4e359c6d00835637909a1d13462d2bbb5152c41b17b59844c1409a1c15073efa1e91435630d4013d32a647d32b4cf6c6d20bda4fab13780234a7c33a2952753562ca1358d627d1627e8f26a39a8328bd8c6492668e8d83ff0d935627d7179a9))))

private theorem closed0_70 : ClosedState 0 238 (0x200000000000000000000001040008004000400000000000000000000001, 0x150111100055d5548010014100400000000000000000) :=
(br 164
(k 8 17 0xc3238bd68d4b042adb9be35e401112796e4f0e95c35754900455ed0b4d50cc3188bfa3c9dc9e1734d4953062a8fc13e5dcb52831500a189e2d008448c5ce1c2c3a8c774a83f4aed8dda44187654078c44e7e210c8328d0dd3f6d3a21947fb6bf522f8346e46b4e08420c655721aab3441ff17f6391fdbb9e479618443c8465d22472bc39ba18692349f94fe0b0898ee138642221c355febd8910c1a112bfd7b7246aa506d221844a26e132302f23773c82e3b3c9ac6d46c38a8863b91a8cdc26561281)
(br 92
(k 8 16 0x9d05c021338ead8e8caa9b036fc078c4a255ab066c70206dff795207e834472f86c128698869319dcfc776783870340fd55098890def0ef0f008691c2e330041fd2383422aa1886222178706755988ae1c2e6c0bf44403f64e9b779886936d613bf11c16311f8020f0882f44393887e71311de4e0b029425e3677afc1611694187a4505ce8d4363564175f9ba010d85c620ee6947636edf816732a8060e1cdc250681b061fb04d616a8c1ac18303fdde084447e0d09b05655454a8cb20d9be8c694e370509)
(br 84
(k 9 19 0x49b9124f3f0680697e73c6233535b83f96e8550f0fec44908b70d312ad082d58091982c23724f12e4f13ee554166f0e05e1e1083f6841fd81565a13caaac817e4347e06b242ff7282d0b7463df0750105dc9246f0ed21a4a637b70d6d23729a78d24fc94c6f0e4399d647c358ff3d2e1856e1a973125c7e0b511582b2b864623f4923aa879953df4413d8cd467560ccaace391585c0898c34f26247b249e28bb82ec67953871e4bfb4785fe4fdda909ec65314c2e0b9882c17619e462565187372dc8e2891c03de1f9441fa0d33c0f31198ad641f84eae152397c6a621f80d31939e42e111a988aea4312885679d1309bc3b480fe54cc30e4bb3c0fd43bbc56d23443f9428112f1fa14031f0ee56ed4819b38c4db0e0bcf23f87a959028690290e0547aacd26137fd089f62d0dd3487089881127a28af44473b8449e5e916b1f9b0c4aa02c027eee790f82ff2c99c3f360044ffb3c380b548be1c7d36ef6981)
(k 9 19 0x2b86f904e423107a762434143f0084433678466c0fd12827f9dc3444908d11c8ccaeee6f91f8fec142f4dbdc994aaf89b7d64062cf36d20c59d12111293cdc3e2b8c44e5f138704a4f1dcfe343e0449e6e1f87098010266f95f2b81a1523cb8770999908fd6414088284ced541336c4ff68224f35371dcbe453e8226e311f8284d55ac0787fb455439b97a27aa8644b1a01f65f0d0a876a28d51a1aaa0aa60c8444f03c0c220843e256987037cc692e620790868280a2706a1c4d642f4b8fc191509c492a2504e423115ccc1e0b6e02854550fa482ceeac010b8d46131bc8c3212b8684c54b04bef2133102cc6570852247a34d8f2690ccaa5f0183f610a35349c33379dada1639847d908df2660d0356f1a01fd27731146c063bed01b1aed890b42a5f1d82cd46fca344cc586ac131f8340526c27770b84c55a207fcd6340d098260d21058ac130a98d5956310bd4866170982606854ce1321058ac0ce3f9b1506b084cc4210b8aea6ada41081fa2a028744c05eacaa0a1d7723ea5f475034c455330b8ef9155560b23bb834560c17e81a0baac7ec6ee1085c56d2469df230d555602a3875dc1a468141fa2b42b25e96446816193bb0d58a8de1d02898f82b790ac621a06aa8023ea620da49ff0161d691f8781))))

private theorem closed0_71 : ClosedState 0 238 (0x200000000000000000000001440008004000000000000000000000000001, 0x100150111100055d5548010414100400000000000000000) :=
(br 92
(k 8 16 0x594d85cd14a844ee12b3ca25a358aaa8472ba242e598d0b067ea6e1de4226200976ee1111266510d8129b2386cc61c74049ac0200adaaa6c43a381fd012b50f86619542edd00a1d6d371a0c61ca21613d371a5abc47a153b84554020b29186b63d11ddc22010c61c7534619e4a21155234aa4d0b8c4fe2b9544a370e0185c04dbbaacc2d4aaa82b0b84cb82c02ba84e17090d80416ee128ac16a24f5b4900424b0c256c15008d6c35b7708816274242495425dc364f5b8d0f13c8e11faf2279a60cb772a7d244f18c8aee8e063783dde4895ca2791e4a27e2b3488fd3c8fc2269a9870476377bb856174483e0d6c24088493dc407c91cd25720e1c0fd10ae6717dca256e0f771cc2a09110193)
(k 9 18 0x1f41686e9c024aaa42d4b5ea95a3550911c5609637934a856c3101fd5cb3d1208a0cef9595517a9e9787598c40757b52aa0085fe3ffc3bca2811496787d0e08989a81ede00c369ec30886a22add3c22d201fa87690bfd067d798d21cc33d3296e5a2a5e47a3c93ef6543a1698c6f1a9e40673951e4ee3a5e8a4064bc398651e560e884424db15d530e078ac4e477727844bc895b80c9e2f14eb701b48fe744f044de0209bd10a97552795e553434bc8443a0e9a53ae5488482e4f25e549c790880a2912972b93c1381f269177066f7d50bb9220f1be43aa11127d69d8aa0104e91c3009bc3503bb06af23b3b804bcbf1da1c029a0048e87791a4e62e2f6a56a9a018bcea7728e1a2d9c98a90a47388045fd0ec0651a907fad1050a8b62884704a14ad6ddcc2111242b5b30a7b5818d15863c1af8c2a0c308d4746c3ef880d062730a14331d14a3831aa46a92054182409027249ed667d9b088807a4818ec36044ffa1f9950a1b48ad84bb8096ea54fab65bd9a142d42436b6b30fe158de5544f2482a24b096d0a24a146c1b5da6ddc42a48540db052584122233d856604a143752f2aa1f86d2e6906d0a719b25d22226209f0ac33b82c2b520250af2693ba0d6cac15a7adc3f3893c4e835b51870625701b889c2dc1e9e0615cd5da2b3b1501eae020183a2797f5149a0183a3107a2936a6140ba5c1e7ebb1862fb3a83ddc5511099343))

private theorem closed0_72 : ClosedState 0 238 (0x200000000000000000000001040008004000000000000000000000000001, 0x100150111104055d5548010414100400000000000000000) :=
(br 154
(k 9 19 0x1662d81793e8513e9dc1b06c0fde50fd44010d8eddec60422d63082ffa685f224a369c33067d0ec0c8764ac23f9f16c16858201e451dd0828293f895566b05138fc3b02a22c41b7d064bce92ccbd3414290189d0a7e0fc4a3ffcf9bc751942e889f01d9a1c7401138fc115dfe671fb0cfd090240903560a8716e0d53825883fbbb408fc760cb5476a92d44dc168c0ac41635e467110650a378022f5bd396e35a251a07ef8e18abb54567851bf77b28010b089619994362450119194fe51668665e5216954de23464de021eb60a19e81e30082c149a7e3f9e4fa078053475dc540d4ee2f3ed0ac5840fa5f02d60a2603b6a91cbc27567f051560a613f9a6340bcfed20b620b6d57706910904709daf8b4410b348ea977152a93f21f952b17709b580f268a91eac1feb44f5478fc168fcac0259a76b9b204088086cf2078a4363b0887e1db0a7fda4e23fb830aa266b154260135e69eaee830943)
(br 106
(br 164
(k 8 19 0x1a4950ee7e3b8eeef9c958d8301100cab380f77189f8ee3a328bf6d279a90ca0134b38fc3f0dc1041aa43b3ef249558b82187559882f2e0d0ea2b2b8fe2779558b87f954aacc41ada1bc5c1a830045e650b8892eb91595c0117c315cce342b27522de1106a24358e8d2d100a7d82799da9138787fa9004ae488781e173313bb862010788b041a7246368bb0eb295d9c8907874270d388c4fc1d39044d40fc3ff12f20ac3c3fb13834227923430e665e52189895a91fddd566d2543a6912ad1a979154d221ab07e01a9776700631671f8780605ed4fd2a6f03f7e340e6659f2fed89468d1b4ae2e1c9e67c8ddf075a7044c0c42e7e0f89194e2044eecb321fa5c3ffbe394361)
(k 9 19 0x12ab58d29c7497e45ff349649b6a1fd85f917fc3fb5501e0bb50fe4fe225321e0bab2f0ea54150e21fd40191e35526943a55e4a2184c69579068ca79a9ab11ac63fc898a90fb147565504fb8d2ab6c7f60a87b136c3a2d58c881141801db08834267f95905c16056f866ad6f84d64538356ab2db6eab46d84426b2c69113adf5969290446634974f8fdbe3f8044a8d29088341094853a24d3b8eebe0d97dba44a7eda6a61c05909440126bb8340b0c8cc2e298d0ded10cc4eef060d5513492d20ad8616271bc3c1716e560d328583d242291ee42e1291c062707bc9981724c19060b89c8a051fd80de41a0184297619241a910b89d793b8fd22d1f5830f550e46601bc834891380373b19a5dc950580c66f3530e37f04d23fc89ed8921d0589c520d05c37949b6ab210b8d0c38d05a4835d421001b98d75330931a871245cac378c60aee3be4069d13bc84c030d8420a6a97ff53561e01f12011fd067f963608273fbbd8c3f91fc274ec19fe40ac11fd80fdbf83c4ba496e1f06ee418684d55656c8c03d7fec6d518d4ef20d084da39154de1f521091c1a47ac44903db47f2aa0a00c92230f02eda395b849369aea43c0f3f770bffa91fbc81639068009fbb8943f05bcd4c3ed8b50516a46055502e2b050a217a95577ef1aac655059ac4c329ad6c1a87558b6328a61d57be0344205e6ffb56f8344c57128341fa1e0795c1a6268a3c227923d62a94184a0f6f8927eb63f955056143))
(br 162
(k 9 19 0xd919f42a0586c2af2110680a9e49aee0db5018c2f6a92191506bbb240113adc1a01f306b33ffbc80d456d552c6fb031e25c016309c36040bf1816177911f722e47f633b063de447d85d7205f352247df1533068c6b160a3c5b93bb834010b491a6c10b135b29c2a0d0922e0d0aadd6802291d84eaf6c470d8b607ebc8442607a04761a8f08e2763069ea0685c47c91c9c664d6303f903d8c2eee01f065e1747935e40d0791e084d6c3b077ea272684ecd77a3c0fd1d8762f1aa6b1bbc081e09c1e175b5fbb846840b96cf211157db500fd06b1854fa1305e3b1be48eee09c5e150f0b9181a272382e151d88e5f82f23bbe81e79b116e07d9085e7d812a88eab2c48de4cc0f135b1fd84d15098343386b0cfa130f08efac8650da7e405af86e8417ee847e350d4322213632d4be0f0c88e23c097a7f274dfaa3f1ad08a96a864dfe81b1042b91d866242f6a8d46f9a12d81b2f6a8be6b9ac6ee2a0d0476997daaa4aa6f4a81abe06cdeb9148b84e01332dc360d318158bc8a15396c543363e05e422137d61)
(k 9 18 0x49078629a170f27335f7944226607f4ce33598028f02e3366a7e0cfa2ad679098341531811d42e108d1192389c042e664486d5888ccc2e023f6b25d861705ab13e8085ccde4a213068490d074f209db4923b0d593587ad83f114cb5342814f9f415054d51d83fb1559a160d89621fc89836248c4026b1509888340cc7f2b15b51bcb086fe99c8f06878ec8ec20a8343b308787e2e475b0c21e11188b63bbbc23ea2a4d99fe230b2ca175b358d91ea50c213f8548e0d2495431127b5846f1bc1692290297947da24cc0aa571f8bedaaee2f9bceed16915a103ca2310152b12d395caa339be4cc2b00844625fdf3e02a273088c3d7211212381e6b239880ff5122154b0a188c2bfcbd9e035b769365b710d1d87610842475c8a8ed6ccc09f2252100b8c5d86110b738b0ab8348fb118ac5715834ecaff0f002b666128edc60d15cdf207d8c2e3cf31495901a0057c6f99f2a918b70d05e0edb56f83076a05de2216358854ffe2c41af26b218bfd6c01a25319084d6cae1e10a6c2e56078260d5b102420292b20687715068aa864482d6e3b2bfd6c2c97e4ed3b6fc8ae0da70f38c2247058da0140999480f010595c815b844024321496107f8523b058ac622a82e57098557711ec684a584312a816189594ae66c2503f49b698765502aab1272898d33f420b6149dbab))))

private theorem closed0_73 : ClosedState 0 238 (0x200000000000000000000000040008004000010000000000000000000001, 0x150111114055d5548010000000400000000000000000) :=
(br 140
(br 162
(k 8 14 0x1715a135d25854fac2bf15b7f1e2393457f914e2c21649c0a52bf1e4265d19014ba45239965215031e4fa708540e147709b2c2930a4a14ec7c0d338ce8f3319efc0fd0927feaa4351e2e1308d74570aafc2b891645c6606a5c26620a3b81d0a132e84a05b705405ab2ccb8fa080fe854c2f2b3288ba57f866db2085d66dfb0e42e1fb67e184c8532f84ee4c411484a5f4b9d996609dd7e0a131d8055fc9c8947c07eb0c7107f40fd2ff84c191b170141c867bc0a155700a93016706c0e1517338b)
(br 178
(k 8 17 0x1443452cb49854fc9324d15634e2090d0a5f16606ab14d2846f52297e4d9fe1be73c068148d62a52119e5f37c81a1314828cea55115894ec5599cab210314c4c0a51026032167bac2082b692c2f10904260307e801ab9fa98685814bc9dc54a65d12633e5bf6f21fe8e43910a4c7e5606158d2210712b880e77126d2192b3b0ee0c05a98ba771280b860e028eec52c153b8ba19051f95619031a52ee28a3e499154ab1038a4018a5a44a7603fa65288a84ca65d0ac723f2281892763e0083e0600eac842e2459039b5664987c1fe3598840ce21d80eab09c99c82496446ae130d250044207e84d9c5c1d0380a3225095de196102c321887c0ce228b3c32020c9ac0b55b082d2857010f8e42f2601a4c936701494a7512133)
(k 9 19 0x1820bab25a3c2607e857c96446c21a0fc27d6853a806072e1030ce19e4c3131ff5866031fba85804e122492013f4b9880675188941c8ffacea31db14f62993cb25220b56288ea4a159441daf914c414340101c56893f1b4ae0feccdae13bf41c022e2b8ae1d70f68ac927085c1a512b839880e1328b842e2b3393531953a1e81c8b4a3b9e4a5470ac54a661e59f86f919acce49d1e8e4a23f1245275454d128539f5b87ebff7084f23fb10387e2d458514e6b3b8a81523d3847776b55a941927ddf8d6a601fa03f5226529a752968133d1cbddc2912281d7414773494c028e5e5c259099dc558cc6465a5428773f1c8efa838ba1989fb87e9f1cb843f7098872053307e8e8575275c2853847336ee8a062feac29f18f2ab6d128394a2ea9416c506361745f265aac9748884a2bb4a6594a910d81d2e291fa9985250a25c276651128eb881d771281cb5924a2133329ac46c6a81d9a77050e894b43b8592c2a0712e588a25853b14c2e57055065fa0ddd627ee13888e3951054a2853b931f196e7259f894ba0505ca2210ea4a13ebef7c1055301d84211536d0a0732cfc45051f0145a4304e01db029294694135291d58020aea46d1714a1a623bb8ca23e7e239300b0d056741)))
(k 9 16 0xa75e8a40d861c99e340399ce49c0bab82e896721a8c0c8b8ce1b1ac201c12392cd0d3aae2b8e4131a750720e2e17c0e3d0b9593a98c3348483436de8e48d1a15d6e42e1068b91e2c338b8b4a52782e42514699c24db2954c4e0e4733084c230d184e1701c2e56a60b94e2c15aba944e23513685ff93c85069da9f08cf10ed84316ce6261807c86484199d03068c1571cc3aca1b40c2e3098b38494c177102e127633872c2532719a2f393ac745303a2c421ff0cc7607e134a18789e092cc122d2eadca600c8e6607298c953b3e70ec12b769012aeb74309c8eb3025a5940489d34760700c84118531390248e60974ca0e182a15e9c83e8cc44fca3d43ce1687fd9204a18e8323c8383a775ec29a2cd1359ad173d8e5826b6c29da0f8437f42fb29812853b390076169e0a84d23be18d1f))

private theorem closed0_74 : ClosedState 0 238 (0x200000000000000000100000040008004000000000000000000000000001, 0x150111114055d5548010010000400000000000000000) :=
(br 104
(br 154
(k 8 15 0xbe432b083d1c60a845f68103d4c540f0e42f9e71399f2c0cadca7c245b389e140aa143a138bf59c21394682a438e89615075a47f7c22dd7a671d468e4ef42ba289d235398386f771c8f4cf0a0c99c3a3903e580f067622d4a138391d9dc42d09acfd39289b467d86765399e68486c2329c60dae15ce42fd2899c432e87f69ed70ae920f3687fb05fa5d4f309ca9d98e70f097425d2149e33f41e4262734627884661bc9b82a65d0cc2ecf1a0455cba176cd9c33ed2c5fd1445e395d1d69091ccb74b16e230a37819098d6520c220903988190761a14ec9f5b9bc75f387946115102422da3a0b4ee0e75a39bc121985e359c2142982a31889c251a6f00633471ca1483093790f1ace2fb41)
(k 9 17 0xba6520c44111d9777c43a7c221fd67ab8da4185dbfc61745c176d892bb38ba3295c6a726715cdac305cae03f5b4893933c188c68ce1b59c722e1fcda232b8bc199806176f817c19740c2e0befb38461d0389eae13d5cdaba86270f28c4e0b995541167ab8dadf0b8eb1237abb38eb33a2472061ce18be213f9bcba15065127267178d194ce5703ecda0bc69982e36ef8cb44bacca061700c2fbece0ff29925918744f03f43223570960617df4313cae4d270f610ca07e8832be59db45d4181f22b57030e46717ec1fbdf03206c357179946744a342106b7d1a0fd6d110eace3903383672b079391a6903f5ca430697423e4ea422d6189d5cda2f160ba0cba08afd0ea309c225d69350aff26a8cd4ec071393c720332afc7f4493c4f6932b461d9c11974ce2751abe43c47ec5c17892be50a29c3a2e8939224df953a8ddab90f05d0a1954e210e8b834e41729d0cd6a30f0e4ce761fd6119c0d0fe97e2e0b958ce271585ceb0f16620881fb2b80c1d6bf2ed7a5069388615c489cb92b88989c91e030eacc1a270f46a98e3df2b8e317671b467084db06231a33a341711896ba3b13ef817db3b6c48392b8b872570e49d74cc0fd80d9603f6cfbe61ab9b4672b93b080e528684e57038b8754c1c80d9c03618daea3386888ce33adc842ac30e4741a2e035444a8355c4261c6934446d068b91c5821419749ed734b9f6c03e0833049393406174b26f9d4d160e8442735c5918a6a50e845444aedb5c1a09d3d72178b67310844e0d2981c121915c030babe4710bc58c59c0bf406ce531d09c272780712c2310bcbff65a744e318b230f41))
(k 7 17 0x36c76228d5229638804fc36a34fe708e47a913ff9ac0c1d012889c2cf85eb86350e804e2792886a4e1969fd038d4b1222f219e4060d7436bbca3c2013c8fc0670aea349f83150540fa580805c03c7b7521384e4381fb161f7934a589f00a37bc325ba5c7c54fc072e9dc020d1562e4b468ab385133a34514b872341))

private theorem closed0_75 : ClosedState 0 238 (0x200000000000000400000000140008004000000000000000000000000001, 0x151111114055d5548010010000400000000000000000) :=
(br 162
(k 8 16 0x76389cc96851484c13395d0a8fc3b9fadc558aab8ee0a8fc4fb58a68a43b95d3452ba3e4387d62232f81fc38f8562a1b79310982a0386c02295d099d847c994760fb28807dadae8c84d791f4f37eb103fa4fda8d741f3ac3ef21325c32132e8853fab90049d5ccc55afcaeb91880b38284e170096e15355dce503f22aab1f098c24bc384cc4015187ccc144a0ac3e274b004f22b87098422eba036d2712f8085c2e4420a0209b2efccd9c00a880c2e83559dc0a132341)
(br 92
(k 8 15 0x108fc6a65971b55c15099ac10abdd8ae363f2282d4a916fc21084ce6226356105f70e16274ca62020264245158fc2c743f10a5d0e0b4907e23ef0c134d217589d0d24813a321311567e07d8cc260b403ab19df9885d28714b8027e513114406172b338251f80c351f80c14264e01210cf1f95c150e6249158060b5560a2fb1a90cae4b210d50ea2161285e9f6909856575d3b83fab3b8bc6619c384c0fd0ba541)
(br 94
(k 9 17 0x37c97c760eab99e2b6d1b78c5771a5fac2ba9cbe972d37bad246505e35ab2b98bbd860305f2e36785804840df2c301939080322af8bcae734a8f23a621084dd6254be73006bf3e62eb0d43f1d286207d81fd67aadb4310840fea0de497470e131f02381e8d755613029465309814c47c0706f9694b9a914340f8349c03f40aa7690107c5fac2e9e496052706af805179b59602835945f068d52c9c2ea1cf2660d0104b350d008b909292e87038acda0b10eae2beb05e0b15939c5242fc84a175faac1fa0082d840300d19c48406a99350e2528c0186a1c9c030b05a502af23e1082ba32fcbb9f8be2b11c622ad5c0e1601cc4ed132b8e69745270502cae1f1080ea50e82cbe192d010160a2ed1a1c2121974274a661095c56a50d4263ae21a86f9051294abe970c9d80e0ac2a576a81459ab1e4c4349c0eaf80852a50fb89fa88548eda50e79052e854261da0abfab438580b330311588704b45e43835369605bb82816274a1767)
(k 9 18 0xc475aac421627039bc0ce617e0ff98e492c166a15c35ab0b1b03635772f89ce706c606aae163a085da4b1a974e6c6399d817d875aa4929842a2f22f8852c2c270d874158d52a4a85b1875e42d60a598898563b0693281b18ec92759a9442c04eda67630edf988a87eb109974021f8049cae0199e017930d0e13653980e9a0b2101480d849c846a2b0642c5700d884c016b3309c2b10898d5241300a880690bad6275b0c9a0300bc93807f819d68303f44c2d2c1dd18c21aa75c61a4903acc29010ac262983f66a330b791c4ca23fcd41b2f1744ec4168998439aee0a598d282609994a6eb030cc867601001108c68ca959e4c382f060d85c4c766e84d06864a5890687cbc84d7973087cbebc8fec7d0d8a329d584cd4e65a2e8a5329c4859e317908e01690fe96e1c01f60122979b4e362d60a04f0e835d21cee09be564b49dcd4fa5a33e43fb39a9c6af20a09de40573428d4e4358289c1096c95c4a626a227f4770982b2dbaa90e6350fec732d051cc943e808260ae2ba084d287316584fb67ca8872863a0280ac3428e4b44e12e58390e4b4144e3b4286b051d80c74bd1d80f2cca2602805ba398024a055d790ba0a6d770e60a2710a65659689dc4328299f26a2e8c4fa796589d1476a20e8e4289e53ff0e12c1a1a58ba3aefd0e03ef8c108420b1596bc8c5b40c8ac2d1481f642da368cfac17db5ad869793b96c3fb0c87f5560089252350a48a2b9a96a88289c54038045af26b1dc23e4e6690c755e4ee65050be0c5445433f1f))))

private theorem closed0_76 : ClosedState 0 238 (0x200000000000000000000000140008004000400000000000000000000001, 0x4151111114055d5548010010000400000000000000000) :=
(br 184
(k 8 18 0x793a925561a7701aab3cc1862550fa5f183127009d4940d0170eda2502c2fcd581f6a5138252f1f751d41654e984552b1b045a7306e0da7562b4c141d58683f0b178fbc98856313321fac77048e0c1a86ac41996ac9675cf265821b12cb45193e5e5a6621aaa0a03d0b7517cc4340b02c762744aac13a59e4c435543e0f89c073d4b928984e0154a0c1f2b8c41a4b938ed2c09d550e750d0f8bae83e0c5543e76011981ff4884c270082c60a454662058c626ac34916305066020576bac011f1d0029601631ab0d0f829f8ba05868021fd9dc13a743f61a33058751)
(br 154
(k 8 19 0xf7a68d5241a85dc3ebca84d21473e10f391ddca93e8b5d247152fa02f26623862663f74f186f60a8404f70d4946c23b4a7dee5a5e0d85f61826621790bee9c921d4423f693bf18583a63cffef2694f8d277008588e6a455102c010591d3ef2970e5511caf93fa0c0b02efc7607e8289a7e004fc253681fa0a1d2fa45268ea31d11782c3954c31787e051fd8023f02d5a1e35e446c491dc6009b5c60b139fbb84f87f44f8299a361caa9607eda2534924e31fbbc38e80ff91c143a09754363f0e8094e8d02c7e27ab790fd56008589ddcab07fc4a1d3b5115007ec1871004fe0d52a26e92c2e3f793bc38550c158ec2e4a05130cb2703fb87518e2b7f70e8087a4181c6aafb5ba589655a90370eab0993a6a6f2f255d)
(k 9 20 0x5c2d3a9daa33531758daeb3ac0fec7b05a52c211596e10ab434af864d0460de31d8fe5727170798f575f9981a2628c9d523b05ebd63d325c7eb7790998c69a60bec2e27568aa6d54070846a01d19882d3617e81fb4a00816757902500a743f6db51a5cc46f2bb6dd4340f4bfa7eb0b0dacf0b2545aa3010bf6273b3109c6a19c2f040198d1908171221f0dd67500c3fe30b04ea343909d4870b330026f90b434279706abba32131a5ab0ce1b0399adc32112212bafe45707f754461a333a938770d3b09c687681c34c42a19e7a21ed378580737855e4260de304a23310c7b46b12059980bf561fb3f93ae4761a13378ce35558433988aca24189c1a2b28d28feb71fe24832f836e73f855dcf22e15cf27f0d5b988a4618082e7ff28adcce37bc008b416084c1790d80aa84ceb2a82c342ac21707f84226c2aea2117042ad248be913b09c5e5f83f62b3b69050a9882c3a80c14c6430a82c17198ac490b9f99c16eed35518d82002cf0d3386c0133637382b0d19e888e6aee26c361a7777862c20dbbcee0fd1722e3103f4c20d8919c2e010ae17057733150340bbb829a48e3414a5c34d2570142a2b89156ef0462d46954168c34c4672a9982d4423004aa2a0b5d0aa1a25118ccae3a88474b28bcba158d2340aaa2e1288c1186afc2761551945e238d311542c4c1488a430fdb3c9c027504e1a153082c4c012899d740c402170534854340a8b8982e2333aec6a582b039b4c4cf03f6cf71988b9c616672ac0418a58145600d19245275518759)))

private theorem closed0_77 : ClosedState 0 238 (0x200000000000000000000400140008004000000000000000000000000001, 0x4151111114055d5548010410000400000000000000000) :=
(br 84
(k 7 11 0x10a071a90a1524a2a94295bacc320614b884e530984b38aac9e142e29250da06216dc2e4a3a0960292850c84c0672052db3f1c956791d8a4013f1c8feda419fa4a591f8084ae23b4b83)
(br 72
(k 9 22 0x8ad118c38731aac5762a23d92b51d689f5c20fe3c2a473516b1e8ab1e92dc6a0ef4ac48a16f205514a50e80c2ddca329898190e935dc589691c4c013bb8695ac09a37f9eb54fa2aee588985a0e760a50ec12d5e4542627d9625a5e07a15b1050bc3a8f003853ddd0a8990ea3299bb62f20ff5a2071345feeb17722cf8ca91076274d228a8972d0765a7a0ec7a5a471ac78768dcb328544c358291dad83f2c1150565805178a9fbb82614a34aa0a016945229c14663de60c0facf9077abc8e1798fa904c167514c16751914a9429250a93305bac0b1fd806477505771cc3d3305b8c3d398fec3d39ba84e01250650a388163f85e46a8a4f4ee731a9d28d0c8c416eb87e819037512b84bc03098b1528085c524b9603884326a8640e910111c1ea4a94e63fb05429c8291e829b44a188081505128b6a907004ffa029444a6a3fb1d1c247291c95c0e28a144a39273843a39619442c272d95c5c0502c8e1902ba87472061e864e627014519e07008a429804f4e61509f490ea52d8582962f7149285b0e84c1303fd5c14bc73428049f15450188a012707b2285392d5d)
(br 76
(k 9 24 0x10a7d1a8954a3f9c81ae49546c78865d76e06e1cc48d0cacc3d3f8368fea4c38555ccc7f1ab37a4a52d8642c14029994d6e05a0eae1e414c6946d3b948368d0a9de140c3e8d7851a1d4a432a52dc328d299c81a0f2c0f4a4031c8e32123a34a56c1953385223abc8e4e7460a87a525a0a270a603051b0f49407d82c718581803518289c4a374a5e4eac47a2f3981cda8d05816734e9b4524ff03e4734e8feda2a104e1917d8b441979269c83db1254285246b0452b64d128a82b9982f54067d148da5e4d1449a72244cc94b40402c6452ae07cba453149b40c378c8a4044e004146c0ffc5a15668041596274d128b80142d89e59215148020aa49cd4a1915c02190b3a80207f9f44aa52f0511c2acd2b9ba350a8bcf24fc21496a0a2542866342bba4020a25170629b97d9acda148081642855d433c2061349fe1794e9432728a7087a972d84ae3830980a911e9d75694228f40e532b829484a07a0b565b09abec0500f482d341493804eaa209ca49a179d41426258d1ee8d2785710e4390b2b8c4593ddb4b728e8414720616eb60a5139a14a1b1548083e8f42a16475082804bc01004fa2f1a80e85140138410f08e40c035213fc7fd098589fd508544a012f1b003b72b82816030102ab11a82804bcb4073f86a1300e58025e2e00405e90142c02f482c263fb4fe8b40102b84bc3151711d)
(br 52
(k 7 14 0x29e10e85e384369dc10ffc6a9a3056666d50ffdf429d1795081ab05347ed11d29ad11dda23fb1ffe1de448bcbec79a207fe198086cbda30fca0a7a48e0b0d802070d837c3464eb847a708dcf83f9100545ea05e9b01911fa0dc235776bb1)
(k 9 19 0x9d2d468de7722a0c9bd20b0fd2269d179017a7c17ca0fd07fd83623782daa379785a8f4d2445a1bf3576f58f1d5898237a7ca45296925a6bb2282da31f06f202c5fca0d8042f01948749b8229704a53becfff627ad0bb8495589f29113ef049113ed06a115dcea155a48768df61c0049f67a1b1b4021b22c1a8458f2c883d0d8d41b1aa460d4362eed61fcea0a03138623544af4a7194eab607e829d86403f5c60a921785a495b803ec5a5219a71df185e349c66d00f48ec60fa97d3d087fcda955f4a1092662d2cf54774e17c82d296a80fd2a8ccfd882bb8da5560b3cea210046217ffa4ea36979480fd719b5de1949125d22f4d02f0521e7ca43a82ea9f85e4d3a8de8a4a852ccb505fea6fc13e828ebc832122f5a7b529e840fcbeac43320c5f2439f52562f20a258d1de72ad4145f3c22a199dc5a17b580671028540738816c40b80c73eef5588bb17936c5ea779607796650e89436713a8168c3fb13becf876710282f398e4ae5a470e4aea57d6b658560c4c1982c5af200694564724b8c1ed28a48e0e809985a00d28742e1c0b36804361c436d150a0ec4b1779170b5814924167d0102c520a43a6631a7bb0dab7331aa6828ae7d1a8a453c19f495c21d0b701248289b12ee760fa02654e828943a361cad27905007ef282dab2c3a9f1380bc28a2a20cec0a1d815ac2a890751a05711351)))))

private theorem closed0_78 : ClosedState 0 238 (0x200000000000000000000000140008004000000000000000000000000001, 0x4151115114055d5548010410000400000000000000000) :=
(br 163
(k 8 16 0xaa148cc0d6143876990771e97b606acc68c287b32e45cab8ac1b1a69bf1851a5111a518f7934be80287238c2aa4880d35588aab1615d05f22d27605c768d30ac82caa935604227170682d557e8d0351a269f57e36518e9d89336260074bdfb0bc944260040ef20b4d88c21008fe010b02d9c4e8fc0e6932cfd887f9f2361aba500103ed9240161790bb4e26528a5351d8df2030746627135d04c067f0e8ec34020ce95da161680452b13f14406293cc8aa8023b162ba63018df2099cd634e7d5f19fe0d589f82f018682caadb91ab04a92b98753)
(k 9 18 0x1d6136795ceb4a0ad4a6114aaa482b8081e953471842cfe93ac9d545c870c89206f5944c31e80dd61717dbf86780ecc42492a81ff4a5b752b85966384ea130b008970d2e159c6290c8b86d543a85b8c4ea502ecc02920eaeb0b870085c0e70c390f5520b171d09ca52cca0155cf01fcaa9fc2dd67551531d4a24d05217c3058d426aa7621d6607a50ad867514a4934553aaccda2e618f42e03295d42c05f586c1a5514a973f8a4caaa87cf2889a2909c9366eaa605884040d009dc485330bbc3d0cbc4bc2c022dc26167500819340fe805c2511384e0b02c3aecc2dc3decfc328cfc381fe1e97229170c85d35a469432510b16c2a5977a8c4eda2b454a6ca488910a9b60c36320b1234a59290b9c3195294a1d7903015533042160583fe3ffd88baaa170680e6f00c366feb09dd40b03f60c329e67465710dd89d61f909187911996945d670baa9da2703a24461a0a9dcf8e6e5588e6155506833a55712452a306ef80ba5b707f86615948ee133b058010d81fb0049a4e7533c662b308842d8c07fe7c01a34daebca845d2ff8d06474bb605802aa0d0aa0d0581a551b5d0be9202e94aaba6b17f83fc0b369ac09f4c05c1aebcd2ed81ad1034c675af8cc1fd28581a2ef2a13e83655b19f5315c0764a2e6a3d0a84d24465100acd582b44a4836190040eabe306853d22702167d5b8584e32ad9e072774aca3c26922e2bae40e6d1076a2d87f6bfdb308a4044e2b55613573a954b60b805471e92660555c528906a3a8dae8a4ca1d4f452ee2e15c5255010383798496b101570b9d5dccc07133b8d))

private theorem closed0_79 : ClosedState 0 238 (0x200000000000000000000000040008004000000000000000000000000001, 0x151111115055d5548010010000400000000000000000) :=
(br 162
(k 9 16 0x58a8422ad4c8e5636ba085709068d3d1411077f046335cffedf107a609379042253de2b9aef22e55c567918842230608a08ae0b138b0c4ea1355831575315c35db1705d342b2e4629713ab9725e2b84c362ba9cc4352708eb802b94d01c42012b94c6f91f8b0260911eb8c35fc88e2c2b9e62d72b13ffd18472317b340187c2c22cd6f4b8133548b04f26f0fa5d5c02520255c049a8ba8c4e117786ae899d71486fe0eb8589c148b806b406f04bbae2905c4b5f94858980910e09555a97490fe144dee10fd80ca41a288344f9490b07fe392686a13490560e5d2917530d40637f85c3b9742b058254f04966f7094f7865b7038fc0fb0125d3b91caca47c07d804ea13086dc018e5754c01108e2560fe8f85d139591c1ccf16b66db8c3f5b9b642ae5515cfe5509238e5210b842de092b94852492dc62ae05a386f4d0becbf0b21b916e29239084667c89d720bec135cadc521627211fabc582203ec2caa89045bd0468a841689413785d72e1672e400af89cdf27286f9b95187f12463d0d61)
(br 188
(k 8 18 0x24ba82e38dd4feab77bad243a1627112eb461c6ea2b0b8b00710a68a65d068275cdb723a9480b594ba091febdc81733619485852018a42cb9330102c9c0710d181692aa35bb4aa02a07048859e56596d2247e010bb587a915e9c66d0591c12651f805e4cf718ad442b17750ef4880f05947e0063fdc10aac8eae317ab066cf01884ac8ee30b856aa23babb94822874bcca22948fc240e00ccd1c3cb84cce238cda66e9c31d5943b6e039fc4ab72dcea1d211740232db8a5c7562e0081cb7149082299b8c13aeea5189a30452500d1c5d2dc6cf212b29e2d101d7024017938c54a5d4013991c031f944adac6b078b1f)
(br 196
(k 9 18 0x570894c0b0eaddb546ab37c88b674485cfc1755cb80b37b3831110b99e570b1d1281be6ad5a5976a5cc40b6d062576715c942fd89c67128bec2535238b0026d37ca5c7b7283d60669d1eb394c531757066ae5315c4e17094b094ae7e15d9c2507d86f903ec06c308a24cc046fd9564ac3b30fe6f08b3858015889d0c0b4116e46df598571fc78250c82f21c55c38ab93a2407f6dccead719990417860fe2db700b0c5c094025751ae88e7ccc4fc858160141ab21a5166148bf588905dcf69c61a07ed9c06c12ce3a291fc805909d67e5715c22371e19aed62270908422075d224369437d9c74522bae42fba31306771c3025c666304fda61622824e67f5d1cc120260854188fcd41201046968c4a535604266e30fe54a972f88862571f8587182d947f4b56131668c02922974c675295cfeee55bac44b934c44c42495d2e211118f18620f4452ecf1200886aeeb3ac37cd288998ee06c4ae42c15d3e63820492c0e5f1382e844c2fb295c1233aed2c422f8842c7ef282094a40b2240fb128df3d69725c6f92ce6cce9417d823d7720e9dd2e1be52e96151f87225434153550a609098045c520b558267955845040b2ca48135587ecf2ce1f83fd1b4df235016022ba7462252fe4df26fca18df9088bc7e01234b82fb3d410b8682e11448ccae4b8fcafc644d180b530095ecceb7f14c944115c12adb307fbc66721053718b8bc220b5d50946e523208a601089c616337938c4a92b7aba575)
(br 204
(k 9 17 0xaceb0b089660b928ac16e35d09c225123c2c790870c22059fc22690167f8f3d07ed477ca60595842eb15c561fd0853f56111cd220200484564a05a88a22509c7917c90c841612bbde230c4da0895fe27ec5c164bb6848168fb1d41fd67f183d3f95c3a3f0b19c0b1d5b85709719d72f72627187fab7751587ec0e43fd5be084e6b8270522ba63465caac3fe31292eb71586f96fdc9883aa2158029d12a95d4a2baa61882dc64115812a0d5d56622b15d443f612b8c5633816a2e329d28110bb7e43137c8eaef786812175b84251048a2af4a0044a2dcb486969c01239e40e0908948ae1e4ad454a7512a98623b81cac331792831a75ba3cd8b700eb84291009147a17d942916a96d887ac106c7a0bb115de402739f01e6ca618804e3158c55cda172916229212ad1c331a9823d389e4a491006c4f34a5a09f38279368c46f12a94565eea2256ea52d3af187ff52848d743461b4847a01238fe1a8275c4739f88d6b72ddb484b40aa8c85af423aba3e1295c3fd042ae437587fa12071be42511f8582133058097233945bf6131107e05db8ae0b1f89c07ac6708a5c08b3a5ee56e622895c5a0b2b0a216671580b5708eb9d631299be4273fcf004530fd8ce1128eb831013f15a5dd434a5128573ca8a98072b52cd84425210ac51db95c627d23ecb73aa8a242242748b4ae4515cf2073504842e3ae528c5126f95d1f8b)
(k 8 21 0x1d56ae666b9747a07238e2a205b69596651b735cdacf1fadcc5242481cac0fd5bc580217a3847c9940e49ab0bde44717bb95a08d66d092a26d3c81caca44a19adc4a2b750da3f3a8ccac4a2e24bacce2b289760115c58625e759445667271d627ec8b27369e4c5046949124ceea6f909ca2591e4c4573a827159880d062c51493f1e972d10ae2c5e3a1a2480e471582a775586c5c226619d65de27d8447708a48a49c49368a41a3bbbc3e5d1e8a5ae2e110b55154ae0105c94128bf266270595457de0889cb906ba82c57162cccc014b94494560a266292d03858f87f15a8954172500c34a6834a1882b84505649c1605fa138af055f6c0b750073f5702dd4b92e4df22316022df92486f93351cf8b2860684700bb998da1682aa1d4442b0ba523)))))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000040008004000000000000000000000000001, 0x140000100055d5548000000000000000000000000000) :=
(br 70
(br 72
(br 88
(k 8 15 0x7aa3c83264db142ec9809261f3b04fb931fe5071c06a181fa0a05c62910d348f4064a80c45e1104e5740d20e585fb1ff9181d4288c8e0390d3e4c00a153e4705fe234f1dcbfbc946c9b171c0085c5fdc1906c942a7b164e3c148ac7a0793638a80e8d08d3d39b364d8e2a1ff80ac9b1f363c47648d1d43e220bfc1a1f4f035dc7b8f85fed23700d06f7cb589aacd0662b038864d3c09f60ed6efb23241b26d9c70340d3d018d6c71ff8d501c9e5918778516b141a03b1cee02d90013b3aa3dad8e1886869c7859343af)
closed0_0)
(br 88
closed0_1
(br 78
closed0_2
(br 102
closed0_3
(br 76
closed0_4
(br 80
closed0_5
(br 62
closed0_6
(br 139
closed0_7
(br 83
closed0_8
(br 48
(k 9 20 0x1461e80f0552062cd451cda9fc47d8181d3b3dc703ae9010ffc123c5160f1ead66f1d041d04aa409748746ff413e81abead83fe28efcc69b06a34121f4252dad02e036b3eada6e46d495e5c7c5072050e4364100d6f9c0b8940e6a553f064191b028fcdcb412b085561478296dce0e56d8dba0a41c324937063b55506355469bd1e021b191484e0185065ee6314eee887e1fe89ac0a9a16c6e052dc73d0327b48b4c138e9b1bab520b0a6d5448b1b1c330ccac8eb65505136c60963a84355be718d8e91005035f488f55452018f4c6f61f20d487a0aca13fd839429120fb8d4b403e68f534dc74375497c338e8fc82039bdf87b066980f9009bd777e838f93072f61e8bfe07a19c53d9baceec2ffb86eb313f6ec524a599437649907df9c7e5a1a8c537070d4073d66f39ba070cf9c73bf727c3d0186a3d1bed3e41f77bcb029371d8380d344c99f23ba95f1d4fd90471d4e8e442996b57ab8914763a39370741f95aa4d97b20ed665a5f54827a91bbb32d05ecad6c99a1942a856ab6f53ea4c710d9db37ad8dc1954829bfda61bc990584050142b7b47c984421ec7f2d6038f8160754c59361ff4d97b1fcbd4fa4103f945afba45a398d51736410550d681fb8e6380a1b6c9b8d33d508b25e8b4f62f8b5856c1ff50828fe5160f4d93da1405429ecdf63f91edf56ea45dec9ae4e3c0ffc0282710923ce75f8a33596a6830044e37d9c406d8e5153af558490406d3f6a797522ed8b8eb75082e757318aaba11fb1d05521bd7dd274b99c4823a2a71c1d17e405d22d3d050d43)
closed0_9))))))))))
(br 168
(br 160
(br 102
(k 9 18 0x5687c1c5e02b785e01333c876034785397ed7a55333781c560c130040a1f15591b6320f84f3e3406899f43e0a84d1a450855a8d338649b013304cce0b1bac91bbb4ebaa509553a98aa44020fe43e153e84c146e791bcb24d14e0d53568040c6951ba8a40cc3e4523e0bd0659038d9cca64b1305fa6531552aead88f06f322ff0f8030faf4766d74d2f517f402be87c549f0bf6990a8ebd44c75228ad1300dd4717f2b0859e2b0fe26a5ad3304c4289d0faf98ea1e9fce24f094764f13511245b33213cc6e2107e805a48ea14753b2b59c716c0f268ba0d07fa2e0d3603d4a364b3280b07d8aff44b680d57fa24c41e062606e64260ccff32135dc705d835296c1fe6e460c90a190b13e2f2f9f46cde1f45e068a150e83a527608c6d3a85399e40394a29389224bf80c3a290ec5203a37121436144a50b2ff1a68433038ad1aad1c8181325288e4068d3b05cce1fc561a6b2e93852e20184c4f89af8a45d193b166345f3e7022657c8310bcc045f11a0d421611463d391dc89c0785f293426382dbc4922855071eba369062a554f03f9992655a1ff3418c711a697d3cf439aed74caf30e8ba17d92c3e2a2e858ba0252355eed34fa0d157a0db1c96651480c5f0a86cf53df419639f4c73e85246ba29ce63392408d82dd43e9cd4332154186c162106d8e29232fd9)
(br 100
closed0_10
(br 156
closed0_11
(br 92
closed0_12
closed0_13))))
(br 102
closed0_14
(br 100
(br 162
(k 9 19 0x193387c56271b82caa03ecdb39118de4d021385fa768850326052ae1e88423f07cae338143e20b95843fa6183d6c7e020dcbb1e205748c7e0e214be5d0feb0caa161820a37bb24d2d160f63607bb258970ae56111b2bb83d10e89943d7988c0f0fb75941f39070c60144a42071765118d856af16e1caab0a083911e899436b201a14028db7446ca39014ce23418b0b130144b65127a2ba0144207d1328985302885747217614023e194ad12165c81d12593717ea88251c8c4391b2bc62370710b2a79ae374c6ca0bd950a5d6b9c9861cc5acd9caa263b80c76bb09802ce11958022ba0c0cfc33c784c6727e09ede6ca04d94e64c4513f6591889c1712046f706035e12324992a91aec13263783d0730884413085a2ce55e2511899dcbd2f9ee29a13eb04ff2ca10deec49a060de67a0dd2cbdae156bc0c9564c0a6e0657a6e05d512c7e051ea159df46509d1ef6122150601179fe586e8120d827d33954fc37c782a08b6512147a4b3700c0323cf43eb60a19f60f02255d0fc3742c986dbaaf04ac20b95cce0393579082eaf074f15)
(br 167
(k 9 20 0x291ab954ce0708e2b38c022b5d057989c270524e053ebcc9e41451da58760ca360ade2612c4c7e7b0901412ab2d804b35e3e23abc0ac72e8deae07414466388d749e82229bc76239581c1d2588c12ba4f29076274910825ec15838d62b3b09ff090280adeaf1f024090fd9ac3b2967ac8af59b44efcc0fa48848e0a54c1c9c578fc9898782a07e44652410560a231388ecb1da166c1215df898b7270081e0e052564e47260947e5621810840e408ad6e4e4f03cae760907c06be2c25053ce122395abc16c2446264100a4c0e7b0949e7b290f0ac096b0a44639070a41eaf8b6193c480a138f842f60091f64d10ab82365115bd0a1d292943e6f2c934ec120322152948f4aa0a13904aa814b08c397db35d26cb66d2bc249a1eabdbc390e40a7a291547235a58396612194720adea62245fa0fb8c09ab109bce404d9abc523a0497eed64af2bd5d5646263e87d661488c828157bb829af2bc76de090a4274d29c12ca46048acbf662716165d8b224755ba961f411c50a23290a472414f08412470780757530ec815757ac8ab592995c2c09028f898461588c4c9e1f2fc26dcf6620f81f53abf1d64c707d983e9357a6804864c7038bf4b42fb165256d742288c3e0a0f771549e2d2e8935a96ddc9ede5282fd24ac95c1df40a51facbc74282c0e31d65669e12416230544bb9e986491182dec57b1ca4ae2cbb4924f31dd64f6f048f9edac4f23fc0a823e9dd66af2788eed118ae0eb7938b37)
(br 152
closed0_15
(br 125
(k 9 21 0x5c3e043267b171387d9c47379120e2bbd9b88e373d924421b727ce373d9c84497e4d6e192b8a40c4e7b1b8e48c3c3d9146d0a3b1b81c941098c8e5eb7114a6890787e8cbe17c0d12177b3f11229299f8940181d6eaff448f4dc2524cdc62762240e5949824de6e3e0bd6e7e390987e390ca28ae931b919babe0cb787e385f0ac53b3768de4c0e0b8df1cfc54033e84c7a138dedc2387a2437171907c0e7603f8e6e67128d6211e65bc72293f48e7e5e1399d7c371f80918ed98e070bd823b63d99b8db09039f84ea7262a208bc262310514760df1c0e7a7296258121b1707d221b25064149bc7a320d97e383e93472b88ee263839b8472f15adc132515ce207370dc8cc47b0dc262b1192939121e864265f070c4859d940365af522150d81cc73f0fc727b4999caac215c7e2901e381d26678b08c8fb04726cb3da68e45713fc0e8a2a9064401998a5668bdd0d99cdc4763817f89914ce065f0840665b886c5c56159d87810427d25a491c92c41098b8ca9a09b88f41c411b4280e1b80d478e413da298e7b471f1d)
closed0_16))))
(br 162
closed0_17
(br 140
(k 9 17 0x73689456771c81625068982e0101ce401d8e2685739c8957c03929465c3c858040e51191fd9816189dd3e593f004062724574e4850b9cd222289c0e1a4a3889c1a3f794b1c5d6011c85acb229749d10b88055c57b8c56a53381826e23c84e16ac0fe835565109a980e17d8275676598acda7d1d8d5338eeac3a0d030cee253131c4a45cc705806429719cda0b7724c642bed95fe01af2bc67973cb8998190b3b834761701c2e560e5d606338b8944c53120fd5e063899c262517034ceaf01004a441b444c1a766316059540d379f42d5b82edeba034aa2e51066175d0104c564e960bf3928271e4c42e710d739f8ab5d3d80edfb1d4ae3bcf08456539243a711d858162b63816e23b315112a2a23224ae7110616310151089db058a88d8eee7e0a88c36c46f6512a80bb92cdb17d72514b0040646ba3b67591ee6f5d0b55d276380eab68bcc05a417f8be3b171bc6217798085701790050a7906914be4e961c4161ac7136830d6398807df18a8010d0f26927db54022a96a33f055e6158567e13270e22bf32e89c26ab0b03fe76a2058192d3c85a79f3010ba5a7909b88db6184c5c791d84ccc210b4b6700cce2d19cf30e98c96622bb1ccc040354a2b1fe85f64a2b8a49a9d0086c2b1fea8939c65101806ce330b1446613399bc011d49238b41)
(br 144
closed0_18
(br 152
closed0_19
(br 88
closed0_20
(br 104
closed0_21
(br 156
closed0_22
closed0_23))))))))))
(br 156
(br 88
(br 162
closed0_24
(br 160
closed0_25
(br 80
closed0_26
(br 86
(k 9 17 0x30aa741245b65c21ff853a4b37274121980cb4963e6c9d83616ab8783b0796a75c2a22fd10a716eca85f53e10e4332688f844d2cc464a5a2e57944516527c2b11c5f0858108ef846c0e090f1c20e091f14c3f3a261f4f65317e8ea3925a1fe153e9c2263a9df2ee2e38b6413093d8ca4b43fdc28a071f04d3a236e97c8a4ea2ca6664c8d878af0783fc226769e3a84c46198255e1311de809951784f04bb367b43b9c83914534ab64febe0bf4277a06c2fd5335b644f8b14b5f122133e10265f3304a540e1c6549a46ca4b0cc0e4515110dd0238beba59a105c49a773e8cc9f45bd1c704123b8e4766e87f911a7904ee9a1c41c472a079c53ebe5a04606ee7108824fa410fa5e487223098dc7baf57c3e070a52f6aaf57d321f8102ffde88918df841ccc9c23b45c09052d7415c3b531725089445f38894127e22ca6451481cbe2f2588d79da9d01d3a651b0f0d)
(br 100
(k 9 18 0x1df2d68b0797c8b70a28623703d14be3a8c4ae3f663e91c765122c2984914fa1e1b9881d0c0721417ee68493e7d451f15c8e4207c6e12450f6e4627d03c8c9893a300cca7d27cfa01873267d27ea5b845fb420a4aea1173d89389372304d37484361e7dd3af02e421b0f8bb23299345f458bdcf1e1fdd0941b0f29821e7590fd083907cb55833e7d057090ecc9f44a861c80e034c8243c46e74f9f42fa67053e7d0baf130fc0900d2246450f0fc1e1521802291d0b01211d0aec9a3a4507e59509348c3d3305cacb79c289f85a2323878383a10c2ba61310d3e3a7d0f0064d1d178fcfa164baf04f090387adc464550abcdc0185d7c372b10c1c8bc2ee225661b0c47c0c848cc0e1e34c9f2092597ebc741ad44620e27abd7c4f50a288961333901201210d918860715c89bd15d662fd530f91447c201e2fd090a8235084d981cd6af3711)
closed0_27)))))
(br 86
closed0_28
(br 80
(br 102
(k 8 20 0x14cb224add0a2f5d174be6515a1321dd83ec088deec02453317400974445d133303ec5d0f590d53a6522988a24500522771dc7f61abaa75747c0e8e4c3454eae81c5c653baec863d4d11419b78ba4a511f268346f174ac4a2fd20087f1d4e85e6a3e3147164ee371bceeba0d5741a4345274ca4700988ba374d5505066570d4226e130044aaf15ac8ba77489945c453117cbc9a0a548940a332784c7cec4d489142697d9a8aba3d03e4d072e89fa0de917486d206a3b88995d2301d8a91d0c6b120a90886210280a354777015423b0142c4494d64546e2221a4c05d30100bee5e9dc5ff0e83a5e1111cc88afa1a8851e7ddd5d11c1502bb8440b010ee0137cc85574a9931fd9)
(br 146
(k 9 19 0xe445ec8f430475bde130082636a746c1313c3a07110098a982e1110c8c3f11f782ea68203a2d7f3a96a6a430095ceb4495fbc1307faae5eba836752baa482a60ff7bcffc6299ffa45c014e8029def1221b3900a983a17119c4372a1c99402170d4ca01ef3894f8c654e86c014e8f555aa3ac1dc7a45f3f884c444392b88c7ad538804bcd31e8e32da3524eaeb1712a392089bbcea62760a183221b1a8224b4e8a83a2608a1a99de0da75231a53410655f4115d14455fc8bc4151bbc8c049a93a862f09b881295c6d3ee920a9bbcb4143c4505a5535173f84402a906cbdd20d85c7a1e8042e391d00ec60942e3907a98996a44ec27ec7f943e994c2605091a4354885c8c260aa9a0ae8d20446bdd5d5482286822b8ae95389b4442b11dd44211310501e822a0e4ae0a6d0149405298788705af138b)
(br 144
(k 9 19 0x243894a8a9fd3a47388869d851129e449451a556183c332bc3dac44fe01046cf97381e22e22189e479d429fddc6c228d82e2b48a34ec9f388aa49619fc7f37b68a21e3622229bc769f02e727f1b775305a1537388ec1b8a889dc13cb63d7e8d1cefa11179bc886e3378abcb223e4b2890f1942a1d0c889dc6c5ca7abd0a24ac91e00423a75e5c91f23ad9aca9a4d0c0f0890ec86ad5085fc6f42a54dc861bc86b3b2218c50a23e5127f1d003a60089ff1f2a372750a0f0c8da9843d9364761b0a8377fe7a908db21a88cfe1bc908c567c1ba8e3d8ddc6b608553a1bc44fe5b1fe5cac159690908e251b0b947b21f839550788ac92265218aa190de46e54d04cf3f82e9e1104f3f889c476d918a881237b3cdc3c740ff7644f3fbb804827e06a3a361d96a1c94371296e47313f8b63109691f13e22108785fa0b5f842433912966353293e3a431f13)
(br 152
(k 9 17 0xee9b1e9f348bc533b0048c135943ab231058bc4d1888822b88d53e4d0996805a41e8d535dc141577aa40a91468e41509814869a1d83a01474cd74a149a86a6266902fd9a8e53c02854e889884893370dcb23aa4e250c420151a0921a7c2c16f1e0a0927c8791259a243c02a3f4c45b2151ac89859531b826008bce2230eaf862d60a1c9aa8a1646f72860511a4302a954c1c1500b5c48260900d18650a90c2f67e8c7446050bf43d0a88c0b1ab242223e83f23ea28bc2f8e9f74e440ea18147e233a4fa4d179142c231655d1233caf222102cab12669301122be23028a69f26914050a150139a5f084a6059f1d1124451052a2b90f2aa182a22053777d93644487764ec431ca1472824150a1e2c8c4894e99858544c2304814090298b742c848ddb44459364dc2200427b312050448401006244205bd134573aef1616e8b199bc4c14b21c50a864f6c94cdcb70582d279a9d9d4c44f09e3a248946a2c894b4144c2511ba83b132787feae00e5f051327b887866052b808663521917362322c161fb008a5532caa8a2216b14c7d1aa65eeb7051190cdc0283f6015914442d62c87253630a93faaa8d11ec92a853680fd0f75111fc29b642c6f4293cd96496878984309ecaa5920fd8b26b6d3374c44631ab484832eb038cc230983f66b08f64446c888190557010fe33376c9b2898b0484c6f75a9858051c8dc228607feae5e334b4b26b130f771b)
closed0_29))))
(br 102
closed0_30
(br 100
(br 96
(k 9 21 0x8f3187ca20a01b168f42df4a70fc8291e9634c147c2dfc49a1f050b20a1fb30f5b1ff4b3930ffb423707c04a9a59045c96516fa1f2092c0be575520ba589a2973bead829dea11ff40a6e21b9c96411b86c1f63c3e2ff2c82878e9049692c0fb2a412aa42858a20f0c9b9fbb8b7372882597378c48922974dd0c8912908fa631646609370de8b2cd9908786a369e0063b049bd0c3c0f312583a420d4434781f22f009f92df53eef5e07fb788fb7ab71e9f27d2d423708435449b90d3f140f1088993358320ff67343936e8e926961f370615f17a4d8c93109f52ebc0fcb4c1444370f815a60ed820a0ffa4c6eba4f07fb279e9948202889781f94087d26a10893d14055082063d820afaa11bae93c6c40ae8ba00a2e05f552411ba844b428aa024f3f12d523faf778d)
(br 152
(k 9 19 0x5f814b1d043199e9bc5296053e8711da180aca1d2de904681633ea7c2d0497c753412d8c321d43119f4bc233e8d83b38994b72c96a185f4321048e911ac8867d032243a169a9f00c0517c25258258d0cb47d0b2f063e943118745e6538d6e7d0b1d8d8784a850282c461d80d0a1e058a43fa01502a693513124c7601c1372551994485049e21d031a9bc76710f134a2550a67626098d466721443cfcc50c199b8c56e36168750a429e0020f12370280afa02801299acb20abe01fe7d27d9a590a5f1b81421566e41d350cbd19a0927fb56a49304b5911b183a680a5193ebfd5510f557c743eb18ae593581cdf394310c746c2cc1f927f8be4d1d2e4be51379ca186d144301d6b433988c24fa2b9cc46365e2208c0a1d5f05fa962c9780eaf8bd0c47a72221453914082f910985a586c0a3e8ac7d2164459244fabe01458bf41204406125e6abdd352d0c3e88d324b4f879d2234f8593cb42184416814b029a89102207438516a584dc1050d9b8a2231a95c2887915122337059f8128f1a8018782c9fa815f0a2408583c5f114b02b367c9948aa7a440a580286054d1d77)
(br 106
(k 8 17 0x1c8e8fc0ff816b318abe44f8f3183993114305e9374aa43b93eedd22f57ca3664c65d910fc325b1287e43611899a7718a781c0316844ee3b97f38f85d30a346f2691108ee1ba782f450bf5924a3f4605e4625094748d33d1a89615cc58b96422088382fb357f65d074ee1ff993183264a881708b3e4cc68f3909ecdb331a3c952d0c169190c6c1905886f45d8e65e39969dd2c7c4c045546e4643265ddec48c48bd132108d92360d452f3a452c266fb1f11e96d50bfd0c130fa8c0f37894846e27a44421f512244256d60884ff8e93cba03b2e912e92b58f8131788e846c0e8987c358cc5c2246420843646f616c3e6e1343adc5)
(br 84
closed0_31
(br 93
(k 8 21 0x97a48e8507ae273208410bfc42811ca5a84322e0de7a0a161f0208287d2d4266070e4643c810298c8cb408dd2960e47104421905ff1702919681763429ea680582b74056e91a8483760185c1998e050a163a0f416c6a14d0daf83e257d094464717c8e1d118586cbc552b8842331a68910da8a144211ab816323a318364ff4995c968a1bc6d66932f11004262d0f8024b40a440a463dc0e02e913e914b50af8e8467b5086cdc82169ec36faee468bb371c85e8a5a3152cf68e3e8230a45238b4472f10a7a45238bc892dc59104d1a251c9082abdb1b9c1d3705e72138d1b4f)
closed0_32)))))
(br 94
(br 96
closed0_33
(br 76
(k 9 18 0xbc1c654d26f04407bb8a3141e066924444912450f8631269ba58b5bb39a558c8c118cc23318108c5fb6298c4400c086cae7625564de1b0b0f81b188f6043788ccc046f1ea54022104dfc5c4b1f2503e0f80ccdaa714b0440201b5878b7a58d41f21bc033236461e11f2c30dc39b8e9320f8f50a2f0ff66f04ad4ffe734b46856696a8427f0b89806b702ebd0197ec56420ac746a731ec4a452c0108ee919c83b40a5804628091876210f80c00e2a2cdd00cc80b0d80664bfa73233920402990ec629d934621f814b118e2488048cf711c08b9280e6f04812d20640c1601316448c3ca70a2c399489861b8931c39b968a36287a726d0781cc5919bcffa0e57a0b2307818950217139d1176e0ff3212968d00e742d4ea34ee3ff01125f89fda51a9d2f0010b9692a75528d811be080300a48dc0f0585c4a37019a84a379d224c2198d06c121100822012ca2c1fe72354fe730ffc5c0ff058046128864dcb4f104271089a8b47fe4e91b8662844ffa25370082d1a9b89402d70e1c4021ace3ba3fbc51fec225e8488e43836f406958f656242d314ffe1ab5c882221cdc22036f5bbfa58c21143aae485f4b549ca00e9ff2b80aa61c171453fe1f532543)
(br 84
(k 9 20 0x372ca042515a04c4a90b49617cc46612bf83fbcb20a1bbd81fad63dc988a93508f8e375298d254918aa2301292e96d128280add39170da8b0bf4595305164a6f6930f0d0a70dcb9b81fa3f10a94259b82daa090085a4b0265c360c878ff4454a8d40b0b968323601996b2c8027101ce201171cad671009889d6b009c46da47514804070085c01b0bc5643c34e3128e4f14b8a40e1f162f81e7ff86c2fc87cbe1b5ff88a22c3b5b4b242fa3cdf47b4c3e9823649a6d50e17da594963f29c0d234d90e4a29da432a23f451a4423f9dbb1360d4385dfc4b86818843e45984a692da5381a3a9fdb472b234834da39062176901c3b5a2ca6560a3774c2d4d8021707e8ec3b00a3c5f97487e23454b698101b2507828e312a2ca6023bdd05cac01c1e1b236b3722c56dae603f4134041207f83725de0c835a48c0a14e8e17214d8022907868ad02b2531b52e536f984ddef141fcdcbb69aa5baa21bb6c38ae9b03fc420d0d297e32f92e5f0fa88846f0e254be7f0cddb58be43dd8bfa6aa15c430eda0a368841e510f865260a65d226ef60df4e970c8054ea4564d67b51164d67b24878a223390d2441a197f22cb27b08dba4b328150ed23de490e28881ff9ba2c723f01f2a9011d2635f169341697f06ece3368aa47289b8d6160dd823987059ac45fc2fc3ad5766d15f891e5d85ffa61f912ad6872ede2633fe0b4828c20510eb21f299843f22243fa0d1544457e278ae526d25b85c8e2b377b0c6361f732e4da518177)
closed0_34)))
(br 154
closed0_35
(br 178
closed0_36
(br 160
(br 106
closed0_37
closed0_38)
(br 76
closed0_39
(br 106
closed0_40
closed0_41)))))))))))
(br 100
(br 162
closed0_42
(br 164
(br 102
(k 9 17 0x1718847aedee286e227683fa1b445863730ece5de603ecde55510221715cbbcf147c171729eaf0f9dfce240bff2c2a4f074e21507c9961f7157441d785c1e35aabcd7c2a860e0547c2f5760c4f1ff455de0ab2fcc5d51374704476e90e486115d286629eafc7b2c23f4078aba03e4e61116d16eb17e8a82af30efe6068ece0cc5ca2086031aaf8321f5dc51dc73e6258a9441c8f021cb2d5e15073be312b8793c312f83ceedf0cd1619b5acc5596078f4ca3962e18b83379d78d60ff59d6e750b96e1e2a192ea8c352e8f84fb2e86d615680fbe2b8a220c82a3e8e420cbccc255015d16d678ce431c83886b310912ce661543f120eb3a28afcb0cfbe3930e294d7c44110521d7315dc4cc491c83886de19d97a2a30fa2ae8ba2b8f59c8c2e8fa240e670ba3e07032473303c480f979b7d9e0c468b5101)
(br 98
(k 9 20 0x10685e699419ce0247904b65303c0f5aa51b9524b8508c025314d5a7a7b556328d4e2a97ade573984180c670c0e0eb995c9fe121146404ebb4cfb5e670129cd1579bce6578c49fe12075f025be1f0799c841d2583a5f29f56a482249ed141ca48b163c933ddc2888c64b9bc39e75c855893a98a0c24518498cc56779839466505607a332e295c3e429e1c8722327f946b11ca0c86654f3244fc8387350e49ec00918bf5055e3dabde64f2184e2d58010046e7a7b6323c3e26562291d1b88ccad11ccca62b78deda2927f848122fb547b5241026ec148ea2c288822b2848b53c5b0f4df2aae51217ea9c449f8a0ea200a0c4503a0cdc0ed187b5505c1eae7e03fccf6ce2e4e6023f03d5ebc0775ea47ff2ec222f4b3700286139f843258fc1e035ea603b44f38303a0ffaf1f09772bc578bf57e55772d93c1589ddc9f46192830885f346d74b114235e3ac5611af79848f89e210095417eb18241bccfd3db6aac1204cbb389e7fb63db8c27e9c897c927a89be8ca337a5c41418bfc12462781c17db7d6c16b6d1a14021e1bd0c967301c76bf1445198e4de15c79a593ec5feb10fc29d6a50fd4aeec50e53c24b125876a51d124a21177af536b0dcb111a58bd045620e1caec07241203924126e08dee6f4158a0c07b1ac41c8696039263f1437d7162094b535d)
(br 152
closed0_43
closed0_44)))
(br 102
closed0_45
(br 152
(br 83
closed0_46
(br 140
(k 8 17 0x1a8ce258c060514ae43a27e40b4a01c2852715599e76051ca716b1f00c5a050ec9c3f1221bcc3226ba47acd119387c0a660e31871c50e814627692038150a3d0c63b429c4f4ca96f33547a8f1d1185800ac64d8b27429089911d8a0cfaf32192c053d8e8582302e280f9388e21605530ecc683029c4cd2e0e1842c9262be118740a7d1b025a321c581d0a4f8f4e22c56aa671433d8583ab1218f9622331cb)
closed0_47))
(br 160
(br 139
(k 9 18 0x675f4b8714f37a28a1429c8d89e6b0aa152e3704c1bc29123747fb597285534b4305c81d843e926742a78e88c4baf8280a2301eeb49977328c3713a485dd66719c046b338aa5c49118054a674b8d8ce3722c282cf4ab4b8464fc9ad52723725c12015252c6e8947f8374fccdc881f91448334480a5c14b94b85c161984d460bc60f2e4666e322e4050da48e81f62f3a9bc390081c5f3984612aa12414aa4f448ed192e4b9bcdc3201154178cda6690cde273a9543c02a450aaa3d3685e78271b42824ce0705f6ed338049e4d9e97e4b02b587a6b279ec3f4602cf49ea608ffa302b5c8a5c1d0088cbe9703ec1612aa1362fb492b4aaa632a207f2e6511482c2930d681b218f58554448d8c83204864b2a2058164f0c9555a1ec2465392c462a93c661e856737ca267195b55a0f8141f1ab58549f900b7c120181ccf0f11bad844bd1df99d54b9191d21)
(br 96
(k 8 17 0x1e2071280f9a716eb4bfe7bcb82df717ec6fb5907c1f0b89e9c9f2338fa675969b1ac5ca5d85f210c3b7ae60dfebd22dae698d02019d44529a10f4367316bec786af10a48436b105a6a3a539542fdb95ef363eab43f027b3e4f98c820fca5805b55090a29633e81595476d40ad64b012aa8ad24df6a073d0c9b82fa9038dc4bb3c561385c82425e3d8d6f4ea21bcc670b81e6d7cfc213683c0e191b86e3dbd1059c3f2ec1a586a2917cba0b59a5f350b8d86a038949258b917213383667471d4f)
(br 88
(k 8 14 0xe55f9ac1d68ac47f928d561b6148918474c90c3fe239b29d7ee509c4a371591a6eb427fc42daeb13fea22587e2e0411aee7c9a73a040c5e97e7c4fd3a0447a27a2ad4a7a0399264dc87ba087ba9f3d86e7bad40aa744be007445b062184fd393ecbfb814b8f0844a190393623139b41e8e0b87c470c9b8742725d50840e09510dc7e3901847329f20cca033a8a4fb1e0eeed08621b0a1094b11b083e8f30a38234730b597e7b4790d6a795a094731ea85ee9c3eb45624fac4769e8f9d024ca04f630d88bf3e464313)
(br 142
(k 9 18 0x292442467105c407cdea38ce1f5ea468414919047b0624a44468323904640e6f432148481d14e21d1ee882d23508741212a843e3d0707c0a329a04e036b47378f43203924072920c3e0e8481cd459379eada59e2555e8647a1e92e3c8225c8a18238e82e7120a0cb65d22208240fa2129bc823223f4f40c8f73482863614241bb1a8fcb4193880f9391f8726a860924febb65d14de2d17a58312d2303c663a188a43a1933b29ca2bed2c9a0fd0c72351dde83e3a6f070148647d2e8522dd374912f0ca1892076511848aa0659e514907904f61eb8dd85a463d9345e324d45f42431d1b4f01f1cadb996421878ea250461e55b5970c866724f350e4430f1d0ac46129980f613527b88750fa28d482de128a43e31a197255f1159ca6737a7a4433148e2b26f3d07244460c40f9263669a9f47d399050c1a8651cbc25139442e073d06a8ed1751b0e63e233390d222288c869137ba84ae807117543686258e4377a190a4061581d0c74d11e85ea29c7449a8614d093682012912cada19052c20a286dbc0f921487c8605686ea1f2087a4121abec590f37a58863d1d1cc323d395d85)
(br 106
(k 9 20 0x29cc6ddc9098131ff29ed1fe91026723f06da792915b0e6ba910d85e8fff6aa11f488b51d48aa9429f09d686a3762098fd429100c137b85235a11f8747d22b61fa44510b83c02d75bcf4607f74076f9640187c868c4c478c85f603a07d9c9444a7313418529708e3bb686422eb25077a00f264428f384758928e724008264bce911cd19747c2965cb3ce832150cfd6c0647c94da56a0c867e0475f07ff263c3c391f99f6cdd128972cf38fa0e8d841282d7a67398994d2204db617c98e3d0c3eaa1798caabb1a88faa64af4c6be1298f34070b8e4a23b33b282e3a8bc7d7a5f33a2a7a58730e8669c1ff05842524882d1bec6516b0878fc3a424f0de19bf0991c96ce6ea446fb2b03007d18e9758c1617a132e9aabd672d32842671d63035534436ad750b206ad5184c1b837b23)
(br 125
(k 8 15 0x134740ec745a82915d036bae532d881f10c6a4e7e651c87429aac3e19491943a1f1cd1c282ebb1c87c32214289c8e3620894da67149da1c87cda671d388b83d48c2ad2d82e1d018fe8c3f328e43a8e44a44ce0e9c59e2e0e1281cce1905e721626a2fa11d17138df38b64febb4970fa240c52158cc32670843e3f338b8380e038507c7e8e4291cce17274b01d1febb45c52273d82d6713ab4e28e094326f1c9a8f4133d96cde423185c8e67271b084cecf0723)
(br 98
(k 8 15 0x103327ab53da0c8209742a0515640c250e57e7339eb4aa5a8220a587b2d258e82d0191ba472d11060d52453d632a4074da081ea281f9d52c62dc1c78e94b2aafc378bfe5da3c3cb40da22098c3ed10e937d28f0d914f7741d1f83c0f74abe48216c0f239045ff33ba3a80c73528608272035eac7241ca94325f0308e0625f73986c6aa9477a67a7d051a6bd2d2f82ec0c37925a822f1a64100c2da3927a38c19181c9e95a55410fac724a723fcd7ba96435d)
(br 76
closed0_48
closed0_49))))))))
closed0_50)))))
(br 152
(br 164
closed0_51
(br 88
closed0_52
(br 142
closed0_53
(br 160
closed0_54
(br 178
closed0_55
(br 106
closed0_56
closed0_57))))))
(br 160
(br 102
closed0_58
(br 88
closed0_59
(br 142
closed0_60
(br 98
closed0_61
(br 92
(br 144
closed0_62
(br 150
(k 8 13 0x889c4a713386c5b37c0d26519440fb6f9061d17823477e03ee4c259457cac4090257f7462c4b1392c796fd9c8b08a898816170c50e6b49a896c1e25430746a2fdac42104a689c6771864ab51b0e181a2c40c274d630340da32d03d464d0901c122d176501cc217934170196df81204dd8bc9a860ab6b3e8b0fe2f9f5f84d58430eaf8bc12c926a09f95a0d03afc0fb558e604c12d6abbf0366c4b82e756b0d4d955068c211557f56ce0441c5213049ad44031f9d43f9b8b3105)
(br 94
(k 9 17 0x30b4ba59458fec4e078340d2bec2c4ec202c0c1a8d81012a18284c961a0c8350221138591a56128449e27670521a1bc141a111b5184c961701696434d6d2f022270d1be496d139082e0b068842d01a9c42496d13b48647a14bc4291beda4292f9a5744e6880c3a7a19006ce670202318751ab19a53abe2f0bf6bdd103255c92f90c8e9a02c751227cc6966fb12d061b024f3f0041f81824034ea5dd40317d81ff110509627efe64132e0889c845a23818984b46b95740d4fb49029d168980304474861a870b576030e9343fe0a09c947f06a1c85ac5c8101a0ad609902c6e52192c1128b7e57cab019f88a137f01d3c17da1cb20d05a39056b035037207ea703bf77a1e2c859c08b38345204f462e513699c84513694622470145e5c7eaa21dad9e0d33ca2339441adf95f08f4e2917d7247148189dbf06c15fc84c9218d4037fe88e1d811c9f85806cbb9574036903f030d2a8da3528cda03835469c7fe8ceb5ac1234c38a2250366d0c143890a740168d1a1a7104cb80c9e26566200892df2a91c56da174d202ce10c961a03a2caa67015112a61719893e2f0442e96816709c4b0898935443780c0f94b0f1393)
closed0_63)))
(br 164
closed0_64
(br 84
(br 72
closed0_65
(br 62
closed0_66
closed0_67))
(br 76
closed0_68
closed0_69))))))))
(br 144
(br 88
(k 9 19 0x11c3221b3569dae75f8ef3f6b0ea8509d240ff4144a6766f25987ed15ba0d96561fa2bb99ab71fac87227020e5674e4114cd611c22799b34eed48d6a109829a23137430ccb120a85320a0bfd660da90a2253dc8a0a1adb598ccdd798105d1215ecd2e4f05c1fd0fe783437c87e0d2fa5c143e62408820fe82a2487b4a902f83fa8a1a624910a087d641082cb49e4555c143e1e5ca0a530f9280105d3a04e4cc12c20222ff2080ba71f3080282c5fe028fd387e66c7fdef29d661099d1d583f08b1e7d1504e2ba2ee13348a6f2186050084d5d655619410320f052c9e4d21a0b8cc3e8ae19e4a213124344b9240b4e428552f665909827963e0a89f94d8ef5f41988684d04a720a6c028c51279410d1c7759757031a03d727e390b84ec30882108c4868173f0f089190f3903ee634571c8ec8d1c888ac0cc495c3687f12065607ed871a1e04c62ce8d0058672113303f3161869d4720f27db0050a9130c1e5483de4d734d68442423bb93c2215c9e8a2bb31500457278ac27009d457663115056177972ab42212921f8048e11cb3740c98020b03c3f3f972169582c37bc150217d05bacb1654e12b18d0621a7f03d1a3308f388d0d3fd6aac0f19dc8ae4ca3b31dc2226424224f64c9accb26b3723)
(br 86
(k 9 19 0x3d6e0240a080c223e11a0781e77dc6e0c983f2b516c7d844c01bba1956454084ecc20d54625300cc752b30fc88af2105ee9ec308c690617228bc414d2544e3512b868af24bab40623260d4063f2b2390a0fa48668e2987a78850d9c4d5e4ef0490787c0cac1b019d43e77179ad4ad99e319e5550e3898b090e6b0056e0c2d9fad4553a833a907e1e852b23adbb8481f4f0d504b71b03f6a3f0527eb5793886d6d440f16e6a1acdaa9fc1222018040300f7a1c1138806a4820185cf27161048820953c18010f5bd6c9a19b87903e9e79a9209b83f0e8f8e2176fea247024ac7104aabc9bad802090d4871e990249b062a88c9eb952229c47524808256c0f009544d01d9c98020ac0fc4129729e0e1c178be41f92fec4fb31b443fb025529a878d20cd1a905b1700c480ddee320d261e7e1345e23f6a424372e0d882ae2bf17709a0f03e0c831a9e5b93c07ea9d5ab3971123)
(br 80
(k 9 22 0x358340fe3c2e318755822f2869f082d134855822bbcc381a0b688040d1490f7c29069ffd6c9f2347e0de75887e6a18bc82b98b388d868d1f8571f8bbb8228f0bb48aec379870f22eb610ddd364c1b0d4862e1890c45ac3511904860fcff2f219afe2e224f91f2d3565a8f21120aaa9cd6084ea55079fadac8491a5511ee73e8d85d6d263895c460f4d1bc020d935a28f1ffcc32b8574e07e89a26de89ba2b6a393090a886d1dd7909fa157486dba430de09c18f01aada68c4247649a086d44934f6906c860b009fc09012a3558703f56601931102a7942ddb44b2450023b04dc9fc5c469550ab6367485b8d43db8bc87554d772146a49f399479348d51a2a41a137079878f6e82b10466ab0e6e0aac1138061d4f1e0785512c39baac3f8bc6c159b8fd56f38212b6a6089e4798d358f2238042f906aa93f66b60ac801468fca64ee923400ca8723f27e9e42ce92a87868010781eb246ee07965a56c0791ae41fa74799f236f90d22711719a2f388048d22223b2a4f24335930230900aa99c1e0b0051c560fc231fba41eaa870921c6de4474f02c024f3b08e098d6903f7917af29131ba5dcd2394a879bd2d274f211431d41e2b0b9a849143f0a334cebc8d4248a9a0b424ee4cdc728392180a7c3f7906876d21c8c444608447987bd349b84c994d060c3e9380427ca1caa5168a9815e8b95bb5282238048500c39ac68a1f2b74370ec3fd10fe50c2400fb3e8ed22f23d508d49e6e38b3dd81245279c5ce8d3f0ec123ffb4c18568537a84fe4f0ddb6b30080342153f1c4954c02416a255305423ba9371d5b1f)
(br 94
closed0_70
(br 184
(k 9 17 0x16aa5368613c899e2a5b0c22a47bc8441a0230a0430a1a04340f408094e6140902513f1e82a0d4095a45240f02d020d2b2a81b1287a042e0685cacaa01ef21a2ff07f813e59e1a250f595bab12416079bc34fa03054c20d03586490f2dc2e360b7912645622482c061383c321a0881b1906456c4118f06b0d0c6800605e4fa009650c15d3a05ac14058acfe5515416f2b60020f3f9540b790543ad9844b0612cf8aa147c33d544f02846343aaaa35063f796d87c4a2a30a856cc3278850a87cad2455750aa5b0d8061ccc1f0583caa0587fa1589e1c2a559b5103c8755009d4fe0b11433708dd3150bf28f1fd543e1f87ea506a73180f2b5886c9a1f2ad591a0e87953561f1579049372b3a894334390e3a87eddc1aaa154dccf00bb8f8363b268cc3e252ad581db3dd41eaa67d581e111ba4807816a5543225330440a621f614309)
(br 142
closed0_71
closed0_72))))))
(br 142
(k 9 17 0xe7609fb846f9554685597348880e175b95c5677066314711c6c02253b9ae6c22758ac2bbf3086661c30ad36613fbb819b7efac4694eb12403209abd5dc54cc86dae20b5c7f68f1ebc89a6fa099e4909c2a413f7702c2a091103622793d615543033113be08244ac326cac797a866eb0083fa0907bbe0ffe6c45042aaa23856470fe89a2b5ba65e4223c8f48e3f618d094562d692330c5a0df386791ea4437ca44c6fc2202c2a521d0be417e63c127d0e81e9483f7d6ed536151a45aeaa230af86a31e92e911bc2e1b5715846fdaf1a508ac220ac1629c308f5886759fc56f20f88cd98607f44aaec34aba2eadc5202f0c9a1b0ac163f5b8252e862b8b542970498722bb4a159e5164d2ec682b91cac6a86b700e1f0b15d2cda8812290399c14aeb586715b5d746b778b056256b9ddac596d0ba17eb5d1aa80247cee47059ff5cac5205fb72ab1a358531b9e1754c290182b33139de5d5546924581fb14b5a3544671ae295d2515916b751695b)
(br 88
closed0_73
(br 164
closed0_74
(br 140
(br 178
closed0_75
(br 94
closed0_76
(br 154
closed0_77
closed0_78)))
closed0_79)))))))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H4 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, false), (138, true), (170, false), (148, false), (172, false)]) closed0 rfl rfl hr hb ?_
  intro q hm
  rcases List.mem_append.mp hm with h | h
  · exact h0 q h
  · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1.H4 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4.result
