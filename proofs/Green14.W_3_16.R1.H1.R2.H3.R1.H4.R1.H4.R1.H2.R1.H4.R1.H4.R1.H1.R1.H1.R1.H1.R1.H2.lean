import OMAReductions.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @GusEllerm

namespace OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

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
def choices : Nat := 0xedece9e8e3dcb4acaaa8a6a4a09c88868482807f7e7c7b7a78767472716f6e6d68613a3713110b0904030100ebe7e5150d0807050206e60fdfddd119e1cf271f0c232117d5332dd3350ae4ead70e1ddb1bd92f1ade31c112e2282b202514e0cd29161cdac9c5bdd63d1e3924d2cb2c2618d810bbc33bce38c7473f96bf982a413243d4c894b3c62eb74b9a22b1b0ad51cc36cad04d4c30b5a5c44446b2a2c2584ab934ba48b6bc45938f6c4e693c3e5e9e6a599766579fc05faf4249655abe605c7781544f9967a1838d756b4056555092628c5dab919b6487a953a3738e5295ae79b890a75b9d637d898a85708b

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


private theorem closed0_0 : ClosedState 0 238 (0x200000000000000000001400000008104000000000000000000000000001, 0x155100000055d5449040004000000000000000000000) :=
(br 82
(k 8 18 0x6b1aa0c6c1b28a4b7db64189e84389ad241a8da840c3fd05a36013906c7f0d9cbe8272981f66b7f3882e5c541c8045c5bda2b82c02a76f8393b406e735de8da49d81247fe4b15199a8c679713d0a75a11899241c89424269b00ad40924ce8934e160094e24248fc2d2c285241ff1f8a6a1090980634a26e008ff60053c8d35358e45746a3e74ee920d634ee7e76258c601370ee922b9dcfcec9e4c5a8e46e3621046361327426ae0da580e341292406791505c4a3937010dc423f6080c4a86cdc0544ef03e44917608922a030b0d4d62ee34031b1703e46d80c6de4224fa12067e019f454ed540f279e4c6018164b15199a816ab710d49e2d009ac114b0966a013d38a991a131d94435768f52c02717d024520b3acc6e23377d3)
(br 94
(k 8 19 0x13fe3fa9ce4f22280442390aed2091b6084f420b46272099105a45a75faf1e8275e884e2726080d5e005fd2e170befed7151bb58136d369150ae942034d70b8d46db6a103370a6127608449129bf405768c5f04804033b10a8674a155b043604d7d46176b9d8261698cee3d1a8c60634a218902030d4588b0480dfd74c14e97406e203a60a9742dd31e8bd032786556262487ebd4e9bb4d440c83302371a30424328d559086e211a8c421490426f151b9f847691894493a64e9601fb73a0d60a5c5a4e9c8219d138369c950df684b12d974d4e7a02496422981bb4d33d81e53bcbea71ae9faf3cb048460848ecaf4691084767201201b5af768f79439371248a2485c84a30d804ae765ab946e17259d55)
(br 84
(k 9 17 0x7280f2605824f42a9e249180b13868654c2e86888ee4fea8cba153f012bf448dc3b1b944fd5f65fa48b84621188016955abecab00534d64a78a6c6c4b0120b8f0bec540e92096afb2728874121318a150ff9bd06160492c6ca4510cd261657a6c162a073f0db7f19a4e8c13b64261a3f129241f940e974d637eb15b74676061d82e1501b04023b2100678a9f34720f227880348a68a4075a80eac2b3e1d87756bf14995ca3a920a8d80b83858540b80c2b82023b257901ceff0de8c119b81cfc6283bc8a3033ca3d22d5e50dc25909446e520f02c02c3478dead24395fc246c00c629aab4906cfcec2fc657281909342c36171b8f20205cdc06795106671033b259d08bae092e823ef150a6232fa8cba1a3f249081513e41cba29cf42a558484c845cf20ec0e8a111fc8e743d0266b9117002bfd6cce8ec6b000abe53c1db6bfd6c9080e09c1c7632237793a5)
(br 80
(k 9 19 0x792791410858048a0e2d1140652a6c26892590c98fe03a0594c603a04250b319088ff0317f20041c96422d3f11007092116836263784fc43a7a84c451dd377112130705806574b04c049c5fc89d025322842d34d829abf54f421b69c088b7c0d1fb180d070ab4d4a4f7749c189e0ffce912064fcae9d318b20d011307e0ff87e5022bedbe46490b13c0c790695f65924b349c0d0241316858381a79810c6f1008482613ecfc2e4c2d49803bf4e09c482d728586419094b2108ca619228fe072d3057281168345c17098b5e4541698c3245df14c2619138125a01070353bca06c098240c8855e416e0a8c078f03d37102c3301f90919f892c2da70340f3350827c99f835bf250834944d5a4200c26124500e067f22d080667a622a6c095684dfc0e07f9b92d1fa6d9a4f0b151241a17d80c032ba9844452b9f8621969a5939a89d24c2caf4ec6944241d44936772c93a2d2108dc42c4ed3b0406132707040bcbf96ab9a50d0cd120bfa07cab252bbe98031aa740327058380e836cc08e23572c9a58c619118e2161488c9d5c2bec365a450b484a50cbf8ade8d3252c9a63600e5a970ff8a61a3f9f939a6215134c0ea349884057409009753e9d254593c90d3879579080c090be9a744ca306c2e064949a74ba3a573b)
(br 88
(k 9 23 0xb21626ab2fd562e2504e3c2435057636eb88d64c2b9642d9415c4e45477a23a0d7a53270714a9b4aac813354ab9d06bddf00b0700884ccde278599b53af40fd66b7cdcf31a1bb7f45f55956024b1bf20e1f2608c9ca20116ae85f0f01c2cea370dd441b8b8092857031b3f027374d0dc16172b80494251b08412ad168dd1f569201ceaaee4e45bf28f4d821ab4917bbe6a80d6a6da6c3484e4407bedf924c99f81624804f36a4a1be50030711a26dfbbd0260b036aa39440495a514912c9d182b9f83fe06d50e49e2d025e4863c0aefe7e49035d0aebad71b291e49e0480c966a3fae8b29b070d896492b8b4464f4203e4710b9dc1750a983974532c9751e07a614cb22e015195c078ff6a34d37eac4a925e8578fdf51a54024aa99dcfc498180449575d3b)
(k 9 17 0x10f2bc942532488409da782e2fe2aed14d7a793915c4e388070401bb4af907e95e53370b802271b80c1c3b9081c028d0d4ae1703938bffbe1fe4262509e8582f3720becea13edc44e5304e06716fa9c84f2fe0ed1c320b1a83201039683b17d8b4fef20b5e41a06ec9dc8c031681a79d94f1641a72a35460f4f01692252cecde83fd88c4bbc83fe23b901ec9fc1a4e106bd069e484e2165c9fc9c19419dc5a020bf63fda540c42973b1ca164aa6732640a4c9e3b9c57a17d8e2ef2993d7a0e15408e2225e9f818390e5644a03026723f0fe9c043f139c5ca93260270522b901a8604098e24d4484e3ebd0207d8abc8892b81c16d92293e4c7f1a8167f3f5324c2a109a9382a09877bc6ee57723415498581c034993b96f4b66c40e98e47e2120442175c80701f4d2f229f0345cb4f22a012473b94c1c432e0bd47d89c341c762e02c130d912d1fc9d28621f8b4dc422ba9cb23905b4e1ca8b8a6c328540c4637ca9ef400c35364a59077f37cb24b142214b0dd2639572906c93531c8ae072d0d06ea12d49059034b838b54e393f2708463e3003714d4901c3721169f84a1b135242481e0d1808a6db07fb5abf9dca74a03d300c0353845a606924734a02573b5d))))))

private theorem closed0_1 : ClosedState 0 238 (0x200000000000000000001000000008104400000000000000000000000001, 0x155104040055d5448000400000000000000000000000) :=
(br 162
(k 8 23 0x491382302084448a318e424541785c12210991e0490bf81c2f0b8e4427b03938a9a881152c99c0e4ff022a4240afa74393dc9c180e0b8557c7427db237f93d06034d98c2eda334490815b056506788a9080c154f0f026892105e1321c1488071990bdb481e85524840b9c8f4221e4123012420309842720584c1c332b85dec46520b5b42a0aaf85c064a0545203078f6564e5728ba868ea8d28894169d0b2150583af8c7849d0c48309268223f33a746783598d0133d8a86ed991fe7b539fb3a04827a03818682282d1d071a071ba513d01868e91a89139340e04a25640493502413d018682a67118240ed51d53d334c17038ea6dc257a3)
(br 148
(k 9 16 0x3f328ca813fc81feb6244e53fcae4897288ada9d4a3284207d88a2cf6f42fd8444e08a888af77f1ad047ae2055948e1fbdb94b419ea9b42f3a10906c518a315fc8549f0b909229f0a836b2fece0843609150560444228b67c1126a9566025171314363fb3939e8a51540b9572820ff140c340b6085a2e0e87117134580c8322a94ac167a004922a0301ac645059e867068b96456c101ace07f85c2c4c5e42e5019a3a2e6432024900492523482a560b0ac2a0141ac898325e004561f5b1e8b42ffb741f02078a8e8d93e911a8b30648de93e1a3305eac52e500c020d2c9945206898d866131d090549708a956c15414edcc68670b0a89c150042e3355e78672233c484e0b48979080f8f0ea445e44a44b68b0102c5e45949222b1799848d89db933806813de553)
(br 178
(k 6 13 0x2af09c2551d3853455af0010bf096c629d5503fc2c01b842217010c416ad6f2704e0b02f64312f0bc135eab82058c4af1e7f)
(br 174
(k 6 11 0x4a7c02e13da5c4f9ec955aae08c9594130067dc26619d02022508d81138b5be3e67709c8b85232ca467aa9f12819128f4245e0f5fc7fe758f5f)
(br 150
(k 7 17 0x18805c219554a85fa6d0b31e2c96dc3820d08206e14a85f9274022d004964414ac83401a7c10c1591312c7dcdd85d93838bcda0080124fd5920898dfeadd917e09b6d4958f364e16f178a6755402e4c9fe478bf4015ab85549d0b417264e805549c5ad785aa74e806459e9fd0049d0b959b21)
(br 158
(k 9 18 0xb2af0c821499569203fc75c5061ae0c1d07493ba11cd62b13199a469ab191a4a5c7c4ab24b143f41838710bed4ac683088b29509e396fe8445d5e7e1091cf4540e9f9356683d9553d48e6d042ce81c500c42be1a58c061d26e086b248c49a0f22418a49a348a8989a31088b4af0be507845f02e15392fc884971680ebe54340431018550a989d4088c484ad6471418638318c92e20fa4f645be220eb4626311cc622aa02418233a8baa965bc124a45a4c97c493d310708e6317d9c27e2d010922d07750d27052172136a448a18f98921913031c1954923fd624964c7b229088b40c95a490cb1b8a0c3d1c90502030d18c2283188f55454063449157062d01004340099924ca52094ca2d9318842328b8c704010e81f90ba5c5a427a0e16000ad695542e816d03618034a9b45c4c63099281a5b00ce7054061ae2260e0b57)
(br 142
(br 186
(k 7 15 0xfd53a4c7a2d01c026f9d0066c0d4980caaa7005b6164540e932aad9047b6a04854b403dcce859b54e9b21ff8083ff53a744413148acdd780e0f16c823d3387a0f6a3387d269b24cb6ec070fb845cbf268964288152ca8b3f4fe124a2781c026b6641e4c92ac846254486898124c8983ca20584c342a0497948aa096f8f)
(k 9 17 0xa4160d619bc4a04edeeb6896482662504f32525e208b53a0bc1606b555628030d07206cf3626379645105c48f55926412df7e1ce127f59379285901e1b7e16525a944540e4b6125513a2416062d07eb22c82c0c2a7a9d139f0bc125f8bc951273998bb2d8cce206d51316d721ff81c11afc240c573c3903b847a038d4aa8917b840c5a568bf64c83d7e2f7085669512539ccc7581c5fa9b678e37632ea95a0f1683e44d6406a0c9cb20c94c3e2d2b708595f096f0aa830183e2d09ab384125f03cd2e14d97db4cc065075a061f4e81a33c31e8b44c75b69760316f084c9406441907cc6ab091e31278a24cdc255b8da47087c24a404630ca0c1f41b7834b20fa77845f0cc1a910f9bcacbc9c2caf82459678541c09224048d008e4341fb88cd060f599107f55c2264bea70107f31203c667e8338c522fdd6accf8985e090fa88aa2f1eb844ea9e4dc2811f0b01ec684a263c1e86d3a742a869ac0d490c8382d940540f3e0fc8026f0acc8519f11df8489d07d85455038563c15d500e16096a85f2df3d13016661355b3e25c2222e0ad64ab1483d148cc1e222d0beb23d4186859442403d7d561275b2da2293185809590a998985603ac8cc99559044a13159657cbc590af094e289285c513320c4e440fc87c2fd2442d0898e9c1e290902586ab2accd060f1301c1))
(k 8 16 0x1d40c8767d7cbb1fc0f903168b6da2240cda91073c2448b644bf236d553a106b2267a70d98729d1dc5171547a2bfd8615368b5aabe17fc5e541998f849a36888c46319b847704046d6089a330cd1cc42698b846f2369004dae1292451e6d0f0241e1b42d9344a382366022e16268bd82198bd7c18d071249172f82c034d6085ac108b0c67c270844be7e026184c920b004df22007865413405e60be11884d01495f0f17c174917d822a01978171975f09481157f845d1e18acafc2657f8704292f7527))))))))

private theorem closed0_2 : ClosedState 0 238 (0x200000000000000000041000000008104000000000000000000000000001, 0x155104000055d5448400000000000000000000000000) :=
(br 88
(k 7 13 0x5e1c0eb90ccd53c092d26c0e514381e233b5720d0e1aa1d64a34385d5c2107fd44a401f4c6e030b898069341a1c3e099726ae3173b519447437698d80f6981a1c0338d44623a0181c49819b94a8c42ba1ab665323995fc2e25a8c2e3710c6a6c3b0ec6cfe215d7d)
(br 94
(k 8 16 0x620d128f61b0f6062d0688c1e7527438a8122c855b45a1c81839090e4067b1300c7b1c9593868390947288260956a2e1c84093d8a40f1b098293a95a1c9c2fc8320d135694412422e2889c092594a1c1084a21350337a30441203108428120ae4411fb3868120480c6d5a6a0bc3825899a91c3634a1c424b157f0427714912626a0184c3409a38c46a9687270f4036743a8e98210fe995d4e1508404918843429b4c7a21810c54e3910b39a8b8b30c94d9c3e088c4a3a61503439d8471b8344292e900c8e1b0ca5887210db6c5a25e984346377f0246ec12582934d2eed8346a2458846e033b5d)
(br 178
(k 6 10 0xe11f5714494198943a3231384ba5a5201b44ae2b87446167f071fc1b0bc69442d0182e0303ec9f93d2d904374c0b80d3c5a22afc4ff2921)
(br 148
(k 9 16 0x767f351fcfce61642abe1177119ae191485d741f81a210b13b39fc27f916ce7f19ca27f1953ae82115868740d0e838edbe5cbb82a59c683aa67711b0205ee41c34818311a2ee69e7b2e06896a625944760b2cdd85f9f2cee4468ac762310af85fb18e2b3ad867cd0971a0bb90d9721b08856038e9a81a4689bb0cf9a596d3d39818d90be4f50e510f496731ce34a62ebb8193e06af8848d044f06904c627074b217349f82e6931bb81d5313834820d4f4d6770a49c8953591126dcd10b4844accd16c425d0b070b211019581c2485a68563615964224d038eaf821155c81a08a985d0aac9f9048b2c8a5dc2c19834e75a1e88446271a2ca8849680b089e80c334ac963d0ad9cd4826313f64b43888243f056068b352d03c83891e99d0ea61a8ad06091984ece87771500d2e4b0aca4089594476ee09024224d531d1f)
(k 9 22 0xda4f1485f09a78271907cf69e13690269e5d83458a82a1062a390b3f9440f198dc353e6c1983c2c6d6a84d82519b5d8ed6408b48e4ba098936609c18f633079d44f131108c4e722a3d8697b04a794812368cc1c693a8446227d8ec490f19a1f351ab22e01db93b073d9ea05945d45105928ae757a878563db841ca734b91380daf6788109c7fe2a7265399759c595cc984739aca081a7b3d02a110ffe3c72a6058555e0a835120a879ccd86a5d01a4e2c8554c08c79e958b815bf3d8167b3d0e6838f1c9ec4c6e2582c2e6652026cb32ee1959c339f96c227a0cc99268339974a62eb28466c1c847582c7786058e49657333482a23068f42f558c4ccab0c83908b20b2b928565725874f6569b8f6331e859158592c4c844a0a8ae4e2119132624b0c9341ca42096c54761db44ae4b070761a573901c743d7c41872da67153bcf60ffc54760b60fd35670d47326735f1f030a4a73d8584c4e00c726a3e05e286fb119727b0a4ea5707e68e49c1c4f8169bbbc11ea26250166a0f902c248584c4eb2114588e6739c11500f01c7974f73e071ec0fc11502a0e3753cd868b260848de547b3c54e3d9b0e41e3d82c126af3150039f8f1a41c2c98945ec35b4370353934858dc594d83c6e4e516d03c7ac505616071b81c78ba1508dd949084e07074ccae17a2c063704c5e3707c82ada1ed25162f8f210da42e13f8dc3615250220eea01c9a031c8580e4e1b0f5f2d)))))

private theorem closed0_3 : ClosedState 0 238 (0x200000000000000000001010000008104000000000000000000000000001, 0x155504000055d5448400000000000000000000000000) :=
(br 82
(k 9 18 0x8ab6350ac421b4f13456092d1145a2b04818030893c0327b3a1c4c9b3e0b44c9a05d8c7f0d8887ec4f03f23cfb3c194a8b633d102118338818084f17e5be0645054472788ae7810300c446c7407119173d0125b990638806043f2d9027320db2bfd7b13ecc4d0196c1f60d4b78a3a7a760b9b67413c5b1a168589c544f38836f67a0f6e2025e806e217021e874f645824162b0e1c4c6022913a26c1148486a3d108ac0115b9d0645df31838a0f142a020a85b3a1dec83018153d43b040651f54e91603291b0351b33a1dec9a4f3e02534366900c4fd10844c6678143a74ec0646cf5cddc0489455460a96d826fd3b42e0552cd6c11ac6adf967e89482ce00c39cc0307b050e2f044d62d22cd52c47014489e354184806e6360c80c3a16c227aed388370e022781f91d094e9da983b0325cb600f680c541a844f4170d43f66776bd8ec1581a2c6c738acd6077a0046af6090d82109bd158105113f46c427f97877d)
(br 88
(k 6 11 0xa66f001035937dc8b21644c132203ec07db683e45d460e1745d5e875c90e7f5306e34108ba1ddca30bbe94a6f8f3b)
(br 178
(k 8 15 0x5d01b04169040c1681e080e1d86aed581a22975340310c194833b28456c1ff3e10834222e9940fb10844f43f1a802ca07d832ba1173294ce5a2ea08b9061107a221d92402e50a4259c0c2e36004e2629da940916ab47e4b056019f6bf283f1d1783ff091b1db3818424d488022b0300497ae108bae83f5992c26aae7dafca0e8bc12363b67af001471aaf48251812e810bd80c3a4d01259459f041b3d7d)
(br 146
(k 8 21 0x15a17e835834df731e1b0fc0f38804424a3167021a50d00cc48c012c801b93fd280c45750e186062490d98e617d99a3153b90374a6194198cbfa4776b39ce95b40fb064845c210848e12b9a045c06084074b7207dbd800b9a1cfcba3601c9f72a5113d03427a506f6408848054c25478fd9c0d3b8394a2104462677705fa08894d236a6ba018041b111886fb33dc79e9a2076d5b00c560488c471586b1a9580494011588818db54da044845c0b98b34018046daa6d0b9bf4215d3d7d)
(k 9 20 0x41868ab56bdbb94c13593d22c8e5d04a633d24506ba425d8d846a7bd86c8e4886c323fed0657423189eadd28b27b043227f5d57801594593795f402c547d016421b150bb2bb4ba17fc2fb289e898a20b3d8043cebf0424947bab1f5cae9394367a7b0b974a42955a987a8d569ec029a1ce42473d0b9741b9126d29685a013e92c0d64f659907ac8f4025d09c02c17d1f446010d1309f63f30434027d29345bc8f89026ac3d564de01130f4b62dbe80707942d8343a5d008b6942c9bc4bea1f9482fb530f04a122d0991b940d258bea52d3d12d1a011a96641118484a3f89d825201471bc52231d7d1b030546abd3991e655d854d6a5009ccba0638b940b00dc888ad08cf97c3d916084a462e4f53ce61234a4124a0cb21105c944c10c7827d288446264709e264b1f88c3e45a55605cba239f72948293d4cb97042c3f3888c3a730b64116c898c66734d1080869061d0a801d2c89cd344f104934a1aac9bd56830529e01158413d5e97b48425d1696c8e7e2c904442ddc0f51c5cc14d1082eab11c422f11b486f15c31a50659119482e4f8548704104a4542d27d9fc442d4c29864eedf209cab2019c4c6730124a688e2d6084432960892c2c2e0c4b408c9f732ee269150603532f2707)))))

private theorem closed0_4 : ClosedState 0 238 (0x200000000000000400001000000008104000000000000000000000000001, 0x155504100055d5448400000000000000000000000000) :=
(br 176
(k 7 16 0xc838b49c1607e5c23734894096afb709381844164f29210120617558b42f0594a88554d8223a4d134ceb60e75b64113193c25eb2d84908084912896ad05949085aa216c6e3903b940c067c00ab604ea00251031e848e49642fa0264c2281339f47c0f808e4ce364045c019ac05f455737b)
(br 138
(k 7 12 0x1a22f344de25088783308d5c3a1e259d01731019686516818c4a425878ec2375570449a4b0bc9b5ae11d862839d6f1335633268a4649c27aa974ae26d765b2b989685f9b5a85cbae1210b02291384cc4a0638645061137894b73a019482e0316e74ed1d80d86d6d22b923b2c3125765b9d4d01)
(br 102
(k 7 13 0x25944161a5c20957e914a467b489268bbe5861f9010bc17318092c12de1bf40f96b83e0ffcf4bb8a2e8cc4a5b09a7a5dc5b5012533a4046f0f031b03c7b268d3ae07c8081a0b478ac5edeaa109341e0b0d87e333dba425758ccba11748188404cb17b78b80201986922f1f1d3b)
(br 100
(k 6 10 0x25f59d5e930e830ca20617671b250ac297d0eba8c4351b85e3723948522f31b78a241708a4de124b17452e10b21)
(br 94
(k 8 17 0x149086c1e1d95633e71b80802ae11c04619d4f63201371f0ad1d908041f0fdc684fb29b0241bd24680d01079daa888524b6886a19249bb281f816b97606f5b9c36d9689a26e4d06db26f2b3b0846e6523808766d26cdc6786c320fbd812d4daaa5dc8a8928de016d86d2f86dfc0f9109d8dc16fb45e07b48846e76084edb54b0e9b9d067031b0bc12423387c363788c1e21034e9d8b812848047f1bf7943d8887fea50baa87ced364b3d0ea7b034966721276d83a573b0bc3b5725a880df44f6ce3b210870c210f015d)
(k 9 18 0x6e12a24b13818120b0ba353c370492c7085a7949a244a45a23f92f8aa9f688835149b462522b62f8693e9d0b8168908b8c3401aaad99986113480611319ac34b64a490720323834240b272ed36954f89e83994110619e16b290109dc20c98c23d5c48085225018525f55a1c442496de04844091783dbc164c81a6b6926808c326808e843935247e0207ab86db681f203012f95c5e1290e7ce8012a8023f0adbc946b1f0073c0c579d9f0d137928f43e061c8fc1df75626928083e256f2ac740c004de4a1d0881ae83fc68929344d128089a3a1f55bb0e9c53581fa1ffbbc0c010c446ae1d004af761ff8f86a1ff87c427a0040d7403390749a24928bc25bb10e78316f1a5e66b2595173b09e232b9244399caab63f24808f8062680856048ad3434942507e9d01aa94c0456154f41e1a22135860d24894041e57690fcbe0d0b9357603567390fa7586f50322928438cf8412ae0d1320df6331f018bf0a7c09470449fe025214bd5864b75371b0bc0e45e9305c8cac9603210d2ed2e148b8440ba348e5b677083f60b83737c9b42e42471daa8f876171ba7c0c07edaeb52e81bb46e00f6ceff1d87607f3b206e1108ff4e3248ec1b6a2e076491f2097486ee54e11e80c6c04018cc04740a45c47c224ca44a063b577b2ed3e3d0dc7629b64ea02570dc3655650041600ab928423d2ecebdb5520888183976a7ed4061bc02bd47aa95d2676045d6390117a3c8674e113c3f11219be5))))))

private theorem closed0_5 : ClosedState 0 238 (0x200000000000000000001000000008104010000000000000000000000001, 0x4155504100055d5448400410400000000000000000000) :=
(br 190
(k 8 17 0xa8a40f232685703738dc9a108261fd67492417268544926bd948c9382ee12d854339edc22e152d83b5e70938181f95381af622065ec164c932290b3295c347b09845367e49691dce1914da68098a370dc07821548833818f63e6c1343c021d1b99842010b8744c0308936ac01268dca44a0e628e6215a84d0180894dfa7a5a821b50b9cc0446190851a6ecef73e24c7a020a834e60e0ba3d2d8a9262ef60a8f4da07d89301dc99c6e2e02a1b4a37bb0700642e95299dce0fe8de6cbf22d976151b908108abd8dc1ebc0fd80dc2374dbfca8708c8931908c3d5cde70809382e163866c841b8baec42f6722eb052a2394ceebd39385362a751b)
(k 9 21 0x2c024b08a5b0fcca4bc1305b25bb9af02cfe1ff94c0e3c2acf4880ab6974b722f6057069c0d07f58a6e42170d80307893019047ae1091b92d6403cd217ec7a2c07827b2ead4a4de3d8c66b1ebf8923d01d7808b208cba2625125a4040b4b048a90ca93e2517924521cc3489532b88c1e4893f452623681a5d15804df83e5774a2fc3cf72a2a0a94909340d0278a0b198b89307fc628bf4b8844aec5f14f40ea395d4cb6063d83f23f00e544419c891fcc88fc922e1edc21a49956926808427308b349a030535ce68bc9a045ce6844434e1faf46e4d08a08e608a734b8bb86e42a1a0ba4ba6949c1c031b806c1951234a110e8a439a4db41307a545452424d01f9098b885e2911f82a5d41010496920882220bf59a6e2e089081a10a4d2938386c0083e46e0fca6374a81e4c84374e255da1ffc781dc3cb360d41c351b6080f2ae52045b024bc3fbb11ace81352fd1caf13a04a7822a019dd02769acd81e4793210e901138d41c3f01bda4c5c52b641c2bd9d4e7e5b124969bc15a85c210f0d8a81901d2b955c071dbd39))

private theorem closed0_6 : ClosedState 0 238 (0x200000000000000000001000000008114000000000000000000000000001, 0x4155504100055d5448410410400000000000000000000) :=
(br 74
(k 8 14 0x710881a772c8048bde6d045040b08904e6272e4cf5e3700d553982cee1237958f174531fb39dc22129cd021171125e2c107f3e264b306443c1f8347fa9100c49c81a399f99439bd03ff3f5e994f48f20cf4ca8911194a64f15fb6b3315823a1a174725777278af662f83ce6550d1ccf52452994a7b6f12785ddb11e90107aee5d0e463d2730c6941a530a63d0d07fc8a730cb28ee069dc6e5931329f883193a94c7e224e0e25d7c0884c821e958f0b8e41c8657c2fd371b)
(br 186
(k 9 18 0xedc20f00e7b2515fa092487afc540789c620eae015310793839480e1ffabc412d80136839480ede0ff01c767b2580e03944163b135904e0e77369486fd678199923b3c1cce0209c620e3b17405bd543b2a809bf89c6f933a9554ba0f760b6febadf6dae478bfaa87f358ffd4a45278090d52ad8b6825d6715210233bed58226fe270022627af528da07078f4ec15a26fe1a5b2e8ed9c18a6b5c0900928528f6372eeb9b49c1ca4822a4fe819109bcb23b188131bd68ec9c7738574043387f57297779e83dd80ff2e5fc010c48cece57c231bb85820722a27caec95c265097393b14afb96d46c2aa5c7a3ff19c6713e54a932ad78ddcb6a5a831578859c07aa8f4e614dad2938e924af94a5f957808383104cd25f2fca3c1f3c5fa094046e1eae477d8f5725513f42505e2a5927d8aa971e93d29d83833dc9189fa2997e42705e3f07f9d85694e40bf74a15391b8d8de31026be490f03c02271eae4bf22fd17)
(br 214
(k 8 16 0x6624d98664d6b084dc371e0c57e6599854218f0d83f73c05f62249668be7a31011bbd8310c75d6aaa6d125727a0aaba83498ab5e03b61183c15b55f8bea5668842917ba4592bed8ace732d8315fa555278f0f4aa27db7c92591243c6b01f25217fcd6316ef48261a124edc27bc50101aaadf4b9267a14a5d26e600fb27ec7b84769762b381a710c9ace65fa52717064ea5f8789a62e1165c26f17d060d398acde263d84c329a03220e139646fdef87e0d248f44c5d1e9644e372901fb31bf09a0787ec4df3bf0de760ffc0e422f904b20492c0e1f90be0e9a1e662f9b641578fcb607210c898130581b5e07211b94c78838207f231ad0841ece099340645ca1884c6e5f004be76e57b9f)
(br 70
(k 8 19 0x107f96aa3d03231058259c1582664d6ba3d8f0845d07a6fd5c975553e06b2cd231128b80bdad45faf3b09e167082c2e4e7711c324485c04135a4f85ce6cf5f0139884f9a1a3f178b9d8211d95cbeda975cbd972210045c172bbd82a213d95ef5224a721c8ec3902c560108cbf6764ae1328d815034be5fbad3285937854b6971e90c882e5591912232c81a7bea1a4a62e592514c312483f65f170f3b1ddbab34994c7a2dba4dd1091c35542fc85c764a068e4b6750eeaa1c8c8f40693d5432b340a0c725d31128be28aa3a5c4aa6b91af064a60f2381fe93398f43fc81aeeaaaf65154e1217f0120c8331062022399aaa7317d94c3423b8afc39418c92fa42fa5c7a1a73499f8ce8337cd60d33ad8fc7a73652707)
(br 190
(k 9 19 0x1b226aa4116ebc6f1e1eaec2ff8bc3311ec8422fb0891e1eaa379641fe2a9640cf325d29558b8e9c21d37898ae07f85534132c9cc1995d55c382fe26d7808324c98896e12e8789a13013c4290796d9c189784d563c01106ce7f21178c7041d3c22f551be6a5c5c551bc985e213d3c4557f4b8622f23c5c7e7fd7327070943d139189fa1087a0b8dd9c94252c8210d12964246e664c924b20e152649212a655612198587c79d98225083279ff0554e6bb010a87e5b1e80118f48f47e5b67271344211884cc005748caa27e8385525558ce3cb6779e748aadb2ec999a973d0a96c55af06237eaa8f52e419747e110347e213fe857349c00bd5c4460bec0fb5c884f4ec82f609d9ab90749b84379c4940f1e0894cf61395c02532d9ed263707fcf91a4f6c8c40b2507e53275c80fb2980484535e93c31129f9db38b9c86e0a6465b2515444ec9707e4ace0fc324a0137391b)
(k 9 19 0xc1071bcf8edca0c51e0f13794760e7a0eee5b6f60db65825ebf9ece40089317ba41a4e251ecbf94980aa873720e037eaab14f67527071d8bb3b2ea5ce63f3437c8894c111679127b03e5c219b94278202338ce73298b6221ff0681a5b65270fe262f3d80213328c644542f40e27c80f025333f7ad90236446fe4f2999d6e44f67201a1300d68c41c2d94d275a721659665938041c2b4fc3ff6739d709c161c81a0e66498f44e2db38b693391302c9467cabdbc1bcef322631469ec6e0b1c94c785201d2c6e4e8d059dc0239c19f1a26f0ac88538219cfe4c9bceaab22021495618b7c8b049c67026ab12a5d9e4526c1390de15138980467499c83b95a251cac899bc3929991ba263c39c19f27c0e0b21507910e63c4c49ab0fe0e390aa71071cc794e7dd8122503fd2ec112cf67a9320955b41edc80cb7df9a492332d9b65b0905aaaecec84668e4551ace72639132697b449083e43d86a0ce61cca6ef27cc9bd54725dc511c024794f3c0d313287503ff364ccf17a45de0694d9d26aa13259313f2981aca113d27070044a7a8260121cf0040e395f83c1d199887acd25ef3b022733d1c8d81ecf092aa3d06808e46f1983cecdb0e5b6deab0e40f761d81c6209059780ebf55a487a3933926071ac7fa3dcf292123c3d669d8e4ce9137d872361fb0ec825d046cd13e5b6672ee2827cc98bf25d1d883399ee2808621fe8539a7327070852627cb14e43d2e83d2ee693802252e48cec82397b9f17))))))

private theorem closed0_7 : ClosedState 0 238 (0x200000000000000000001000000008104000000000000000000000000001, 0x4155504100055d5458410410400000000000000000000) :=
(br 91
(k 8 18 0x398683dd9599cc975b37455a5739fa780d20a0cbb826d1ac7a416da054e2e0f61a59449e81b6653334834e732ecb85797654da2a2e954e14a868f61329172dd28087a47d282e96c34b22b2efe53904411f9665d4a4e23c552eaf23cb21ddccba409cc347317f54e07fa048703fc2a1e522e97a53f92eb6c1391747a735ab3400f6a5d4e3d438ba3d553f2d56cec0f728f433728167a260a8f472a2054ba0e3d25c7b5e4bd38087a731c82a77398cc2c8592efe26514f015609c8f5c51a55013f9b)
(k 9 17 0x21505d77418082a4e3b1711a3b44815f197013b8dc0baee26710af3a243b6bcdad18801ad0f6023b226b462226b41c5dbc05accfe0e39398ec23ed1a2e97932087b1717f2930a8d4936e8092efe0e0cd0e07d9559d72973b3d067788541d4e2e709c9041c44fb0b0725a34027b3600e667b3947233290b1bcb276629e01c72621880f5b2e48b8449bb45c0c944922f4a48e6d68085e7b0c45c0f42c365c262a064635a2f0bcb61da2c734a03c76391bd69fcbb791807590fe6c593902736b90a8336184e442a37010d0161b81d546a058e4767e4f9456d642a60a5405176a0a8dcdeb523250b239290d27729310a4b24a558cc720e52b2e372d9280872870cd7eaa5b0622e973d3b234de009f1770e40f5a2e93872358d3f178ef346466b78c40100424cc1ce6d58948d4c17c55554a5b0e617dcb8242f2a259ca9224cee5b19ac8550652049646225149f87f93687eb263104d60d83013f8382483f092c058a87eee0d13122123702e920d1bcaa8841075380cd8074d8f51a7e5b27c5464036e42a5b004134b2a24834352e9065c4b82c041a4969072365))

private theorem closed0_8 : ClosedState 0 238 (0x200000000000000000000140000008104000000000000000000000000001, 0x155110000055d5448000000000000000000000000000) :=
(br 88
(k 7 16 0x4aa030693acdc4c041e2fc52266f298e99b2a8ec3c1a87f2bf07438c8887609a4c5541838ec930aceca937850143a315c07033cc8846193690c1613c1c9315aa8aa2b430101601a914b781e2300ab8026780d5536019bc89281e573104e0e5a0b404de1f894b649219da2490fac5a3a094045e136fa3210b4063ba1)
(k 9 18 0x66add2a09b280e8529904cd1ca855232522847295153119ab74a856ca532a4f64129a544404508a98b483903c8b052a3b0f214ce951d8e56e7b608bf41916b0aeb072a90a551d8aa5b2080a1816195f80ede7b32cc23b0f10c0175b3cb71b21839488d1811f04ac12395a8aa8c3483c0403c041c0e48206023bb51b18a840c40437808383c2753821bc627b010e8a41f46865a9821b5a9581d940050cca0e07f8c41187802234dd18c5420a8c704ac510e8a49b53e3146c10f35013520a506532a9bc041d0445e40d9480bf4041f0a41b56089b3dc8b0426a1a909a291b508020e0b2198515a979006369b0884e5115c6cde8c9160a84c4b40bd84b63942c88024880714912f027470a3b550a855418080b07f80c759050b521901aac8841852283a01b5178830143a3214da54a1ad4ecdd418645542f2032af469500a440e5a4a01e7f36158045e55b2838b4255d954627287034521d1bc554f0c825eb0301a29a6ca50d2e393b52eb6031101005d62f10cca00b2c522fb526ea422aa260790c4a078883301248e8334f249482b01178185d18430f0021e0b2a85a5f467903816d1ab02d0f013907206a33c8f3d628d5fe01bb9e42aca2d01c0269078e44d83e789beb16d18889e08522f01c0f7929f5807461ca4c8203cd98cb4070b42a260394aad946211956ca310b03cb203bb8b42a39155362da3112721))

private theorem closed0_9 : ClosedState 0 238 (0x200000000000000000000100000008104400000000000000000000000001, 0x155510400055d5448000040000000000000000000000) :=
(br 72
(k 8 16 0x359ba5b20ba4fc5f68b0ecc712b2749ac62393c1bd552e07f934958c52aa9640ff3faf1bcb220b34caaa149940d1a93ec17eccb665f91713c5a6306a829d278b4c72217c718e210d168ca2b029abd8651f998cd5563c10b10cc60c85219233748e57face947f901068fcca1aa74720d11c7e02078ffe31e085e38ca19182161907ca99d24905815649c36efda237895a6640082c96cc252cb5801253300d2aa18957dde59131a463552bc4e020d06ab335a197e168cec329995fe32d188c4f0086a6b532d5229d39c77f)
(br 78
(br 146
(k 7 16 0xc51ce207aac2a33188027500f6f0a8d8f8192382c121f172518ccf880a0c8781f63d3448e202a56023e450e4228a834aa0fdaec6c01ef432645e5925094863a83c6d7c5c0ac04450d1ba3130140c63f4183dda022e363e8b0322a9d51b8b58023102a8d01069545f278120a809146d0d8c06404122e1171b3)
(k 9 19 0x31844b2068fcb263dd748220636955d203fce955dd039c5172d18c45c4c91f844e9290b34422634c886bf660206d35a35a9ad0c012f4b25301a8e862c94d946fdc0d06cfcd67107fbf802330c8140d2289f603007ac3c198935802532d2ccc6591127094221a5ed2a3e090640e9723eecc193180d6631049983211cc65a4112865edc4064a5ee241707e44cb1a0c7ef61ca54e2076b0fc8e821e5991c861c8196347eb9c632ab9d1f631d7863068b4b32eaf717b024662197d8c6f04089ac5a02c102b4c8bb180620bc57cd6298d4066b11168976b788f878063a80c72565e3618c728917d8ff22d1145a35018f8011f3f18c6a5916954442641e2b6b1aa18c8c5ec9c17c8862d01859138241d5f358798d347bacc076e6603ceb32013585e32afe0814a46d52fe0288227e874553c40f90eaf81859279ac15d28a1f0822e1d090d4c6321e2f08e331043292e70117cd20af71a02d1581c143c4a15894c1074a8080e057517266a44c0f09813322f0c433608ab3231017b511500466271664131808b4cb22a3608114e9ac121e890ac064114406ca2d0d0022205338ce59018f88a593582c0aca1599482010f84c6807f945945a1685afeb335ac84902b28b56a330098c131a46a745a3e3a138eac1017da9d1f019593a1201531bd3))
(br 148
(k 5 8 0xca710bb054a1fc1fd9d1d96d4c1d3586846715981fd5341)
(br 146
(k 8 14 0xc707ed542a90d4a3999264d647de880f17c9455439935df89922acd12aa4eb6b493a07aa9d4ccb50881164acd57bc30c04b20f37aaaf898387c1131863ae5545c0672166456384554062f3a11ad8aa9d0548cbd4e8458e788a87af80ca0c04122e17c84f4483c8be2639d1f1b18eb3099983952a1b186a13088e417c844ea1743023b73b120de113350c5c0ff0948611a55507a3)
(br 158
(k 9 18 0x6911ad4158e4aba4622c932c6896903c32312542f337e2f948cc0fec2ff15b2c3c710c8aa1f63992a43267824b99c977b9f895411c80ebc631481433d2118675521e2846cc432ae4838eb63b250c7e34888b40cdb85d8e39338b43e55151b0c7ba3117c724fe948aa39132ce2f7e330593590a1bdd2e19c12d8f1218456c1c1545c0e56a31b1cf6e27f81c72ed2196b680992473880ab20d16801fdf7edc425f1b5040559856010dadb38449c51d66034119d6e945a2d8bfa711a8f8a82f90d41a5b1c8386cf15980846388bec0f6567005520bb38dd472d80c5695549c8b08cea0f552c8345a03da43783854d2aa59051062aa08abac3206655a40d5f054325a02106d205158d01c3e16414022d5f0d26fb038da8cac4c03d9c670faa964622087c220f9041b323116808aa8806aa8aa8e2d070b)
(br 178
(k 7 15 0x16614a8ec376aae3814b63895e4755218aab603043e71c4aebf24431c48e221900c97a4074828fb5553155a25f08d9809fc01068b4050653233618ac041a2d1317843553385a1a9a2a99c5a5b2919c9d08aa835bc618165e01555327)
(k 9 19 0xce4c84713e910c4b662ace8e22521b38060ca983f07e57fa45f10f0c2283b347d8be554e80411029bf0caa9b57c12bd2b367cb25542af1a54e4bf2262d0a4028214aacb20101a11551697e6949c11c4332130eb6c2319816cd4aaa2d166aa6d6fa0859e2059ac94ca2d194d63582c945a2e4e8deaa106a525012942c5ecc2179823b95280a0c88384d010c88c010bff0c5e00828bd5b0680a4e069fcd53a1a82cfe9d5e8248d7c008346aaa6b5281a01058649c0d52a0af447379fc16a7d60757a530f348665211392531d59ba8750f1181409174111014b20d20b2875008357c2e06a29681302b4808aa9043c0f19acc0411c0469054310cb4011f39172640380f32da9b22a5c3a1e1687c5c008799db89a33098b43e0f8456efe5f9329a133ac5a1f2f277501c9201048472287c822e2683edda4b516824bc3903cc94800cc98c829a0466516bc665664e7f075f151b05a0519c3eb3170020567211503a4d011380b128044f1cb3a18fc226604e131543298ea1902aab281103f46f9004840105b3aa9fd8c0b12804e21105595041f041396aec335e88e430102c867f35a9ce88608e4538a46bc5b4a1a2288a0f953410e413028e41336c10f889956aaa46a332f86a2f388041d045409904be2a3180fcc49bac93b5951c2c7114cca1101a1b249c07f82c2f4a0e0cc318242c4fde0f3a37b248e0510c9d368d3955c7)))))))

private theorem closed0_10 : ClosedState 0 238 (0x200000000000000000040100000008104000000000000000000000000001, 0x155110400055d5448400000000000000000000000000) :=
(br 146
(k 6 11 0x348701656de0d4f0c9125905c892b0d0309a89d312824b2039d028863317f61f19989b55c0282c92468915)
(br 98
(k 8 15 0xa8b44854a411751882b1a06c2a17291880e0f8debeea05cda9a17c2e6a3266855d4a4624e7f2d00cc63182812734383787399fc7c7f5d1b00e461127864170fc0e15230fc9ec6870513c70ba36c15105c360445c6f9a27c9038e638149abec20150c2202ae58411cb93f1c5a0300c6100d1223bb6a9771cde74429260a4f09f26863e0d836256d49b1cb4612ece832c70300a57510989fec7c1a3)
(br 88
(k 7 14 0x3a89e872ce98b58e2cae8ae595d93649e383b4c4c0e85f4c120534c464f02c3805c71680c87d3138d08c0a014c6832380c1f1c268381fc838dd2a26de590b90feb45260e8d570661c9c29e9a6c3f1bab98e3769b180ad3578dc452ecd87c0c532b80cb30254c07a646c2174144a312143e59d351)
(br 154
(k 7 17 0x1f84d97c2e46e6049cc821198c148e5a160307438263fe82d0fa603792a34da1a4d7402b042f0e4488c0a2a1aa1ce68b44b4c4c279cc470ea30b3f8f88e1baf317a99242324914ee832b83647fb2cd8382c8203e981a1c0a9f88c063ec200c08c64ae06459b239fcdd0ddae0bfabe69518982cb64c2368844191196a0902c20e870460a0bd327)
(br 100
(k 8 16 0x34291c3205089298557214f60c8174c1f170a898c45b0af1a5b08826dc565f0280af60742a4d050d8387e36ad8a61d2c8f9740503224daa30398c12410f8be98591204c6d5c7726a8c499cc1d5c230de8d941b0ac2946c60a658d703e47f20c815a415a907750ae2a625b97c82a36b9b43e0687cee42ac8bfd2081d0c5f4c9c19028dcf3059326e4f5f0676d2e8dd18a62731b7cce5b2e8351be50a6307f8fe9bf85d0da4e8c230562e1a59d351)
(k 9 18 0x644601c44c61394466144907444c62981a8d3bb34631fcd991b08920503a343f1a9962236590b20d298db144a492684a783a289bc220ea98621b668217db4ea230c86d51edb7c3222b60b29e0d08d46a21913b3846a37300f46118243abe5197db46c230c823275316cca1a593fae83a1131964288e9bc64b3058cc5185b298ca29f0a118440a1f8444c16271cc261a0341ff2db3a050a9e1888cee110c81545050c2caa58243cd08c689a587cc0e9185af8575f5b02cae078500ac20b2b8ae4142e0a56dc02e981c69814370395eedaacebe058560711a48cc4908d7eec2ba48286594ea28aec320df4cea4622c11b00b4651928ea1b0ead24e0f3606acd49053a844dd0c8be524e2e0611a0a25308c4a21a8436b1ac6a4e8d05128c4066157a32241121c0a6321a780c6317770c80a106eb4f18958243251aa414740501a2566340c959d406050742b41b2a250e162ec0c324e0dc0a892d8185d854f4c7c290d4ea2b2b81d5d4d96c142c0a5962ef305988151208c1454ab92bdb0875428b8984675088380e0ae0a8b4d37a24a42b8b8ade60b310560769752715))))))

private theorem closed0_11 : ClosedState 0 238 (0x200000000000000000004100000008104000000000000000000000000001, 0x155510400055d5448400000000000000000000000000) :=
(br 100
(k 9 18 0x69cc42372e83a59468170a9f90417e56e0fe8df22ae21b0822a738d010baa520808c40a1b0b951049e39905dc8e631cc44694c9f87e2dc55ddc4471f9a43481338d6112198e14264568e490cf4995c439c29fe2885730064d7a045e34a4345817a4c6009c5046901129b709b14040a23771246c2c630586402ad9161b19a48e67e24e58084606b0aa5152d9b44293430011924d29ccba9302bb9487e35248dc061a0058c0a2306b793838275d0585413ec5f9b915f22fca042a1b07f493126ee1138abe65e940d5d0711d478a0a9745d07f57a86a540a0e380a5b42e5b5fb70d884b70d944b71188404df2008ee3bb19ac8231c6c9d24b70200a8d8e3710b98031539878db8a8dd643707f2e07f8a9ce3615263e028321f0540e43852143e7e265d68915c90100a010f9c6148503eee4155b10938c7952fa8c0f99c54be2e2608c8b10b240455441c45c42025b00a86212d8a81f29518db68192791c5f9019339)
(br 82
(k 9 21 0x51b0822b1b0128c0645463491c4d2332db250f221fb6085c2943d18248ca0d0d0e199a402a0cd2aa2a0f99501125821652452aa1706722a91258d2a83150b2105bb72f86a390e50cb70a00401432dc283f60fd1539818198c88cdc260544c14412a8945f34925824239a4c626e02248364a9090422164d236970be4d4542f1c211b9c6192918946376901fb51b0484078a4182e1243f62a4216a219b6ecb2f96e046e32c923746933992ac51c85f987499cc848712ea58725c54fc0506d0e73f10ca4c731b9fa49929743c72701d31c08ac59871b10e377610d12872c8dc6edc4f44d180dbbc390c1b4387ec31905ce8f14599de04820506483042ee632da78291b11018706421a798c2202030ca360a4b8ad6e1634773180124bb9661c2c008dd0e0b1bc70633b808c9bcb2730872fe809dc44650300a378e149bd46864fa66995497768a98e1ad258e5b20cb60fd15518dc0c030ab4c44d38700c3a2b2361)
(br 178
(k 7 14 0x882246414999c51391c649170ac16495554d282917871c4108cc56028687d301a490102c511980834deaa17638052ab2c1a33288082d74348bc38de546be389fe6d0741a23e45fec7004ba0d638562ff07c85980b1f6cce638685fa2e0090c5b23e59edc1d11f2cedba63631c9700c461ba6369561)
(br 90
(k 7 16 0x18e412d80ac73f18e0205110370a02c12b0f7482aec906205b7059a95455a61cc2e5b608e95f6d96d820fd814b80df70ba04bb0a0e428d81561b043702372a92e1a3f02f4f1d943703835151b86e1482551103)
(br 148
(k 4 8 0x14301a95750e360b)
(k 9 20 0x13d543232ad833cd3996dc42ab2ae8ca82250865b5f0cd224c94b04daca36a64941902b49f8b673105956606b8b24ba1dcc74add64aa8882306b98230681f6aa7308b8af45db3334e7260bb040ffa7814464941063a571238aaa5b31c65c439339d12827e160988c6b8c88ce67e5998d2e5d3988938869748a1c15170c46d1743a4544260867e1152886da83b364a4c1c43a5ce273a52da4caa4e72389ac1ac5398ca0fd3a4ca5f5b20c9e68b145c365b4b9ace74a05fa550ed781a252a9c6661473148949abf02b490a11835d26b65196cca566b88445f2cc0b6e4aba0be52c12aa1ba40fe8caaacd35d280f448bc29cc432c9cc85552d889382ac14a80a938072415b32d40128dba54271bafc28b9cc15088022dc5c6e878a3610c4a0f4a72063ba9439a180c0888c9e1b0aa180c7702af5942c11442ee1139a1b36346311436154f06844474a36d0d9a0fb0559b0eaa00f2ec9a54980ca54b80d271a722b9cc57078ff2348ddbcfc4643a4c92e2032aae88e9301892ca370cb2193039cc467ec90654f52a48425703814465208e94346564888e61506a5cfd0e1606b1539a1a4d941b2be4447e0ad299b0f1a8201f940aea182f94a55be394303528e621949183449ae904ae03f4644673072415d033f01c04c14668e52731be8687399f8893e38021d0491355896540e1944b2a0763024af83f4436f0117c9c058d188c9f87e271a8ca275520a1c34ca85dcc17c4eba4139b28e44ae21743a7395158056c8c23398580a009ca1c56730a44a2db28b78a0e1e26f954a94820e730b4f67))))))

private theorem closed0_12 : ClosedState 0 238 (0x200000000000000000000500000008104000000000000000000000000001, 0x155550400055d5448400000000000000000000000000) :=
(br 90
(k 8 17 0x82451bf47204a983f570bd029ba31b1fc522f2e8830d2b9dc11609fcd86a3fc94088a9226c725d3f08de8973f9f8afd29bbb283892763183f2031a9140a32a4c0ad60289cd6bd6485ff532f126013a8144c0302a4c8a711d3f15db663195221b33ecba06113712623008980c926b0d4462f099ac6cee7405b88057f2088d0e03b8888537f3f0ee5baf775cea6273fb246b099466e1b92402115e8e9fc82360611c0271119fd4e774c0d1f8be6a251ad048a068091b489f82f76db2f83902722a07f48dd31ba4487548df2d3499f8aa359553a3673030dcb2030531d82bb40637a6220058cd6872304c2223151f)
(br 98
(k 9 18 0x190a8491b659a5a26f19a24ec0206a7e55434e8aa7353448643e2d0c337ee8966caa93109aa29a1c6cba73129f809b8013fa1b25260182302a188406769120c7e020fb14d262197084770e10c0280576943e7605eae012a9a4ec6d0e21a36b3257aed02b0c0327864aa0503e4dce62d04a0e1b3b4eec30d24808e855399b8731b190050c9b9ac6cd45a1d49884151da94430f1a15c8e71373257a0d358d48e06b88387c53731ac0fd6b908910085c1c1a73930847306a9aa83f1be5260137528861c23295227e1f186362234ca83ea635ae4b4549c050642203351687c070a9024a03855bd460a8787c15870126c9b5739854aa1f0e66e07634383c6f040506c0ebe6901e1923a2c14173b1080aa5870a9799223bf88e4e0ac68320152894427601d8232350a8be3b17ca8b5bcfc438543a2d1b519489327b78688b0a8b55c4207bd13)
(br 88
(k 8 18 0x2ea1c00e8c1d0e9a00a4e01070f0ae1b04c38d22504893239b81dbc23b78cf2c9202348846e1875e0923839745a360cc1c1e268d7f314421bc5fe1180ccc8e0e87270c6231a93c2d5f2483859f82d208141c1182a1d72071b02c4ba8c36fe0e09f46bb0d9de1b51a0c6a160e87084371aaa265d007e41c3cc60a310c40c63358b4933fae9f8d637248ae49059991a1c9cbc498387423278131a0320c6a0b169741c6c0d884826f0583a1c9cc33780e36a9132905fe49199fc012c9c4591fe89d92bd529de7f53072acde910de634b8fa2c8a331b8701e8f4c0289f60b935e8263e08e4c3f6a2b80a5eba2788c0124b591657131740609351b3b)
(br 108
(k 7 15 0x149a4546aa410db13caa0cb909cd36066af0104ca86b471932ae22a22e984d2397cdb71014460cc689ed4df25789c855407fcae8fb4992ac50dddae88113abf4dce944d9b9a47325079bc9b39e2842920363780925dd3c05830658e34771193836554198c2c2b83ff1de5cfc4cec066db37cbb8de9832210e9046214b4c24c910694198de98087e4e3b111f)
(br 148
(k 6 13 0x45a36081acc6e64701138b4174600c8d2806b8858e671270045d040084cec452700592fe2288a095d02e1fb2f8edce9404ae8050f44a8dcc490399a08ab1d8045fe331f1b)
(br 178
(k 9 19 0x82de1f248c1330b006a57883a4d555f13492896901e4d248a4742d01f22d7313f49752e4822e2820298c8382160e370042380c7401a95fdac09412280503a1804dd545a731b066ad486aabe69071bc98cb2f83b04169241d342a88c1c070293436e65e0bce671d4afc2d1b05893820e5206c5a0b076f270221ac16941aed018171fcb0406e65781f2821f93c57232f01f2172d11c5e450648a822d1b112860339804822716e58b57fc30715c32018683507c11372c570c9780b07bd01d14cc498345e330705a25bc4ced4987e271bf413358f8dd0c80c041205551b3b32cde0cd965e193483e46b1b905aa3a8a4663f0689938129f8357c6624b480832018149cde0181404238201a15d5fe056584e5e0f900c1f9c1168022e2600c345e9a11928384e658fe1a2f2333084d26080a192f136f950010322a1a05b661874ca09864921d1bcd9154a0e731b0e67e03034066fd3b5d)
(k 9 18 0x3228df217cb15525f10b346b0991522a90462f04edca97c6fde03502355ccdb7c1b044132bde822a734981a0288c2c022eb0cbf2497e1a230115fa118865586290d858e80d2f5540c436480a95ac2a91d36866e0669e050b00cca366306fb031a49a6f015d015cf04008190c032180417de9700a1601118232ba1a5c067f9238c437f5d2a8e616ca3bbdc2e10d1ce2aa454d9ce945f11ce21b0b2d1308e1960a1a940ea6d7ce65505f923029cc5d2202e081e52b98739548969f858ae491185f13349ac47d8ba45821a5f8cc46c130c66cb609544c9b2d305bc4934b59f80c984760835064d24b486c731a81a23389693c29869cce21ec10144613f59326473f304e22216824daf4bd5505fa7311835944d9782301b58dc8a01aea18354c1fdde0f211ab74a6ba7e11d82523f110ffec929b7e5c2b922d70ba05cc8b365a4887ff77008862924cd9cc2314b29e6295306b041300a867316b58dcfe4c228261a5a19089247e7335d282fb24c2d9b069f81a5d169cd4c0fe4ce246c165304440da5412707)))))))

private theorem closed0_13 : ClosedState 0 238 (0x200000000000000000000100000008104010000000000000000000000001, 0x1155554400055d5448400000000000000000000000000) :=
(br 174
(k 9 20 0x19d363907ec628bf417e90b4a4e0e0054d6b8bc5401072901fca68085ff0569b700a011514a850446a6b81032141a4c9322b13470103c2c1c234e9010e80c56147c015146e0e1f01acb690581f362f0174ab722838aca8216046e068d2f09a270f91c0200898ae583510b4a1f810301c0733472939170d26d0ae0d3691cc62364899341c85038a808e9070a837b95e9141a1500ab9361f1c91948072287d0215630020eae237501d4db705b2705f88063a1f89c1603e4dab626019a8268a0e9d0f5f022abb6a6c141a750b6ae0d4082c1e8c098751c37868094a41229be064e0e83441033f96c6f0583c4e63070041fb17a3a01531f0cc56895b8dd66174c02804ce0e9b26d4acf0527507818440f798082c1c5c03b39148ebe05e980695c0f96ba6d02060b0715c0e6f46ba2640a8915a8c7c953773)
(k 8 20 0x4285f853ba38ca0ad2b34f1e9710855febc40fd17f57d4b2626494d36e4c8564a69092c30bfc4cde155fc509a0f331281e525f11da47707e40295ca5a60d6bc5910a40f712380d14f89066c0783f90171936657da60333480897c695a6050a474ab129cc4427d88c0a822e134520d118cc74096f2bd19a6718935f1c42247952497e4662e2616658cd2a990ea0f5706d59a65e379a482020e3390a4020f759301afb353a49ae694570aa28ae06b8e2899cc050781eae0d6986b57318576b4d18c3c0644bf068170d13a30520d175182a0d228e71482124320f068b899e241019b0442e558a46671f10b270050f38ca40ab8b241a0351f68202035361eab379383b4c3e0cc5100b585b0136ad66454e4088dc34726f124370d378de4ff9ba321))

private theorem closed0_14 : ClosedState 0 238 (0x200000000000000400000100000008104000000000000000000000000001, 0x1155554400055d5448410000000000000000000000000) :=
(br 148
(k 8 14 0x5c4fd81ff414185633238b836338d132881b108bfe06e92331b8d3889944a600a68e8226518804430e80d34349447e36159c48c3b158888407108d5d20885a78986889114694c5103c2651468891f2eb1d1881a4442c4e010706d84621a52084a2030bfc9907e5a4f71c636e69d01b67696e98c770a27ec0ea95d10afa1843448081c01438ad4c4283904340716603974e8db08884f0c808150e1a415ba1909fb2b2f852519909808a63a891b1f6f)
(br 159
(k 7 12 0xe9703c005520ff5f07024026d1481c6d0384c76be428614c04018641e36875f1782b0c81552e62dca908f8be2f023430d80d7c020e0f90c8674038ecc2039755fe0081c7e0d6301a0e3b231561d7c01239340a2134987339629110843bec0456093b01c2c30c9eaa76052a5c607109b4072c2e2788c0e05e54a2061a2925)
(br 88
(k 8 15 0x85360721a495237cb0881d89da8c57e1e5101cffd2e94415878cc8e3104e59280e03328c4469a1341f0a2149a1d6c21c46611b2a8f90c2da2594860e37188c25b05804955c004170f95f8394400abfd86eb130460e1e032cb0f07f2022fb2c320175078508402a949126cb07009253411218856c746d264da2689fe996911838666e24d066b2183ab996238d824370106e340883b084f1183858e337511d29)
(k 9 18 0x444a1e0e2b1b8512b038922b13211ac2f8cc84766bbf01a490710e925b1f20a681a410bf42e194842e1949136172101c652680619696b492140e112b06e18423b330ac66494c847e85c155243a4e1e5898cb069d81a4f658fcda42857864fe85d96060e1ac9e42191ac0ccca24a36a54dc04090ac6e6649618053a90f0c0500a0f2c4c132bf49225bf12485550bf5342fdf9c6cb4d862ef90660385945556c1a4a2d42f2a7565834c34a82c1ab61bff6aeb54b2ccc9551132a4721949211d0024d1384f2c0e895842ffc30bc6e660081b808bc17c6da0e8159e920e82c1a092f70c2ff0700401339b8021d0b3321290bf5114ccdcd0e268a4008983d94011ae1a457988d5257e8bc2f2a4a328a4c225009981ab81707056530b839046eeb010046e3a0985c5e835fc020eae074022307759996a3b1bba8690149c4c051a8253415809249a3337650341f90496c5ff899444295fac335838243cea2202804721105f30a61014ca0108865570084574c3ae005945c012aa6d0a2e9339e0f90b89a356509a3a6b1b888641ca40186451e357249345f2080a563326808023324832873088d5c6bc281949d40442e330586614acdd1183d240f0bc8c132f88c61439f828322375573b1f1b))))

private theorem closed0_15 : ClosedState 0 238 (0x200000000000000000000100000008104000000000000000000000000001, 0x5155554400055d5448410000000000000000000000000) :=
(br 148
(k 9 20 0x2ccd3322365088eec62cd9d4a9d06614632ea0c1a034c70a8e367308cc318d24667e2cb8a77145c19a1845bd220884cb2c5418b322632503fb992fa68ba693183c8e710464a29910d82377488521b532cb281e5f16524fc435483c9a22164e86b53319740898d7cbd29ada94ba230d2c8dbf90a83239240a1240a2eee4d1c564012c8e2731748904a41988ddcb2de66a44ca1107a98432e8d8693801630788cb2c9069aca6008026f230cc0859a50d24605075d03880ae965720f3a066bd06bb5769e050c8ba439d07007fb6a19740ee70a0481c0d4f19ebb2fae802cf730302b0137b9976cc0a9d1a40ab50157e1409028deab04c4843036140f4ac62c878460f005750b3a2236760d25317f614ba9d5f870040644c041266893188a3b35878992f83e40b318dc0b02348029fb2c8fcedbc0082e04490495606890c814036e3a0044e9d170b35675008a4bd27e4ff3a6309e2955f19d4a6591102602591f824098082444cc331585f2b6360640b562796ca47f2c865ab772d83ec036e008ee009653f226b3299dc386f01678022705f603318325313b58d46b0640a53010488c08131dd1263811580a18d8021900c9e01005bc6cedcc7c3790423028e8d85b0be850f8d81b283a411d81c06233f7700c621f0080f5f1d8063617c6c7622de0288c23378cc1e751b1d53065739048c5c08cfe855f0781804d59bf8c0ac0eac1f6e22363b0d61)
(br 88
(k 8 17 0x3080a0c23e47291f80832d2196022707ebbdd554659299422630cb268331acc141105a4da299158ca71238443cde19853322b32da4940417e4e21123949642b01045bc452386446110f270d5064524cb3e942b184a650f239262cd267e2f25231544622c20e2888c02cb2f8110117c5eea2c9284a662fc6623008250c22250f070575f08aab08020081459552e9144c013a974226642822ba554d1b0becb4f2cc724631a4cae3f1917b79d89b651c87c0b80644650b8d9d2d70bf5366295f365d61175fe5c2ecd86c22850562e833580836fe9505cba7f5fef05c5b110523f9b6552938385c81fbc0fd550fe3e367606009b6ed4d97ca4eb0e02c3301056ba11498229749a18010f1584554bf20e1f3bfc9587004ec0142c020f378384901879121)
(br 142
(k 9 20 0x33559cc1743ff2fcb2c387513348ccde7797ca41a35db80f319bd7d6f8a03cfc5e492188c8306846942c299a98c4601b5834224e0fd94aa2f83dc566b71c44603c501e46cd0b0143207a4d7dd610d7c7189aac5203656727002520b599660b62d288ae80784d94065355002b329aa89d4abee616a521e2f41070540ab3aace6ef288199244c1e02272fcc390609951f09c2783ec320313847354a00c32ca0b08a95742b1542c6505ad47e551581622262a854a55d1242c73275fc59b0158f845cc4cec011db3c32098262a731dda996008ec34cf399488801158573c7c3b3103c2629678190883a1c9c178a41f8c07078fec76be724a8a4ab149e6ba248a556ca2c816830298c04464a0e0942b2f0e0a5441eab16e547c1899aac6b03c4a6b070a8082e03513991)
(k 9 18 0xe2779b032524d86aa8bf0a42a6ce43b84abfd07ed281a198e966dc11bdcbecf0d16742976dc265f3f2538c336697c264a55b486b052907b296e5f1183c4584149d44735f98320203f5556e866117c1a2fcadc32ca3a83d7ab711270571992b0996038a0f8552e899345405064cb23250d4320117c1a012505e5f1500df8785e0680924cc66844aabec20e004815280434b24a15a681a2041d7c4c0783814bce42f87864070885f2a1f2f9cb79d80282c32266f5b808730c9c80e9ff8d7d6a490729026b50c8a8f8441d0c9cdd61c8f84416ea099bc8224837d40fec9aabb56ba6ce6ea0546a0d3909c6e170084d1999073a948530e8140272450a4dc7d5c08da4f51b8b60d2308c1aae2602ab01d6a491b9cc2689ab882511b8094b2839379ccba02751ccce611f089d82e0ec7c3717133797e130642bf10085e1509919567357b52146e3b1f08ba8ea00844ca993a8383e61039b94998064ed6caa2a09f6be06da8555a974df6a57f1ac04bd1a835675f2e95413f52ace5d1727070528b939fc1c1fb850542faf41d74e6419b354d510a076739d2da84087f69517075f3903a95851f18420932bf2b0a16d4a9b3a5757c0209ba49ca56b3083b282689d2abe6b0a45fa0e3b0c2826b11c74040712a3b15038757c24391f110f1b01e99148af663785052411bc2b2932b31b932b3135660214802d64e029bb28be2fc66ae3a86db8d6b33783405e9012505c6e0bf6d5d6360e3191))))

private theorem closed0_16 : ClosedState 0 238 (0x200000000000000100000010000008104000000000000000000000000001, 0x155111000055d5448000000000000000000000000000) :=
(br 154
(k 9 21 0x2f0d9637cb4f227f47d962a1662c1a51049241656944321b278360a0b3c82e2d1f150f1e4061501e1d2c91cee0a07059378bc15cc06075f1b8d865771bfc6e2c48e0a033c838544ca20a8081a1780c6e2280c8e710af99388e023f8dc2a011328ae998d70c90cf27a2d1e4869146bfac40082d522e3e7363244f2032e84e8f058254c4701a3014120be4dca201144023d3f9ff5b60d94c8a355c88a0283ff72814b9be1b1a88b727fd2bc0fec251671df4153c887fd02f5dbe39ce3de08aa6be6b3fe968264d017f3c847e94496011b0f77ccb0da2cb47c55f41be18f24a010983479150040e0c80ebfb152eb181249034922a1e0dd4c521e9dcba039245e371b0301c36f200c34260980889980fe974773589e043e45924f409790a86602371b7d0064591238a412019e562410da361003009e77c7fb12d204bd4188697350915f720c8b6c52e40bcb882d15039e51419033d00d1a85ab2374184a2c092494416011bb8c88160682054b4f21640cf21532c368a1e64406825327d625129a8cb4244b6586c669201f26dc0819b805f406c9302063fdabc771f6f40353f70d48b0d9240d5e00beeb8336225c64817909f6067a0441a799701a0b0962030a6191fc328f9813d06409968642406822047a07208192d62c2e7ca1783202c5b24ff60fadc3f6658bd0407c2464a67d6107c825d041b1050a8dcbc13f424050489af85e372880428ad50425f47d2780516470b1b0120b13ca7023d9101b624373e587)
(br 94
(k 8 17 0x4b178251796dfc7b9e4cbccbe2f03c5ef22502c9e010fe0a028446e3a8600a010eed9fc1fd1f57cfc380c6c09025564214424fc036791c2613f5ea534df30421271298d4dc214b14c451f93d5a40dab287f620a9cd90b1e9444462085a2591305462666f4b14c05e794058360b0516916476289c5ace87008a80c010f4360d59c9c21011501bcbd801b7f40581a45161e36ba1c46a4320abd7a01905e44d01809030fec6252af1ec04de219bb38830e3de50f9768c0b0a61f3b91426040924914f471944ea521b97c5e4a6f1fe8124b379b405e287cf8b1538f55e1d2284bc83a374583aa2090105c9a6052e6a53091c6532295e15f70c73c25e403ca36a1c492ea1c1e3a150f42a6a457b61)
(br 158
(k 8 19 0x1598b0eee36056322d028d8812b25a1cce4e01ece852d278584a8b19808a90a06329027a0b40a3620464ce2d270b49e870b0533202c5808a87ec10842af27152142a17589fe43d0192c32abe04821f02e0fa2c09162140abc5a37cb397edce318b4f4540d53f2150b8f65c3e0881c2c689672854043d210186bc80124a2c6c961f8d2710f7382d1601248a847008572ef21a00a2c9aee1e89f93cb16040d841cd94f515a44cc1e01e28d85417ef2dc80fc8d81ed74b0591602030876dad1388b39bb8d82b028c99c9e2a27a1c2c8b010187ed0c0d1681402e53945fa17a3)
(br 178
(k 7 15 0x1bb3f2904ba8705621169346fca0dc8a9a2f07430b803e52ea1c162133e0be504c060e861729309e4172897443558ccad019e4341d0e3a279d53e31006919f0b82c0e8189fe173c8683b79ca06e4219e51d683069083d580ee53a899bc034d01)
(br 150
(k 8 16 0x120b590a8422d510083727ea699a1a202123721ab379564d0bf59a21530241601084569e3701e1224824dc9a5a5205804030c8ad5eb110d627a01864025320e68867c0491c326b45a1994653a8a4f46c1c531ac8503ac43594021a94c6d1040c7a562215804b4264261bf78d0084366351c46a0c8d605043fcb3482831c45a4d20c68e21100851112090822b7027a1aacc421694d66213d6733c370a2a065022a006054e6d030230285056da36673d042593d5c86cb421b10c45a238882ab91888e5ab240a98056c5faf22042fd9f0d8640d8563d9f2d8186806018d93e191118b787967d5944de023dc11258bd5236f29f1561)
(br 106
(k 9 18 0xcedacb299fc1a1d1792c711283ca25213e2ff288798c4c13178a20f17db9984d0109a2f299e9042f7bc29bc9c034e201099eb698c0109a190288e627ada6315096e67c17804545c339ea157217b107144de038582a030481cbc2d17d58561f8af2b114193cd6b208a983465088d42414859b9132b288a878560ed58832040cde1f2b459481202328385664014b5149e0cb580700814744694e140e12220e8bcde533500f561517869982ab11e84caac25622f6d0d631b11cd60d2980457868043e1207aa6da6306ae4199ad64020d1b0b83c8865f703a6d26805c67c2e0a82afe030d1021a5b008960698ccb8a1ee65c581539fc03976d3d0bc22078bd06a60103c8a1a2a01eacde07c85447c894cc0b1789f2530f0358c7479a64a2ab114886a8e45af1b61)
(k 9 18 0x13c3ab1058fc82738703715a99d47404964063b6a3fdd58774882219430ac3a654439a380d325e3391c56730a8140528a442a5e39804240e854bca296094a2124b87330b42f150320b67c82a5a3a1e034ba02b3d3205fe1a7a8636210e66663108473d3298cfc112f94c4ff09aac649c630c505f68612210a443327a6305e2ae29e160444f17212c86c1b5c85c324f25054ba3f164da758dcb90c1d331dc644c8b4d0107e1985338cf721d442279cc9a66ca8671044e263204251b37a45b406a66e6bcf6c41d22844d60df621b69e994ba1a034ee86113293813129b474040c1c530260e4a05403b71b0063134a180601530688a691882d625b6f07094de3e02803132297fc2f937c54329a2884a190a83aadc5b436b3802f528814de360706b180acd251670889874be2a125165b0aafaac250e84806562c914560ea18be2aab1f1b0f0fe27a5986053b8e854c50c80225b79b617c814741fd113ba191a77631f879f16cc63b83cb219c0fb53089dc86079947ab121b9c089e63064c611813f8055582c965b1d43872041d09826870e020988fd2884c4f0b0f178a8f84e0b0885e0b00ae89a053789c0233d4f9a267f15114134711664e623a2c8a0aae5fce67a863990d3f6237818387ecb10dea6b14f8c84a5d36d9a676d6781808a5b79063a158bcee51128a8cb5e55adc2a2f5d0348113e52ec50f8e8ea2f3b994a332048a4ea51178be1fe8ac963725331ac27c8e8780706945b41e333b8ddbc0c4fb691c121320d0e6b01237331f98d621a192503a07137504412a26f011b61)))))))

private theorem closed0_17 : ClosedState 0 238 (0x200000000000000100040000400008104000000000000000000000000001, 0x155151100055d5448001100000000000000000000000) :=
(br 179
(k 8 20 0x141c7fb72a6427844727731e48c34c8e98c660240abfb07fcbd16493518c4935930220364ac98e1d1998c23cee631ce547cf81c5e121d2486859920153c747283c223fd84ac80f1fec4a2f0934869ad443184fd35bb97956162d2aba747cf84bd40d0898cee0f5a04ab2152f2b1a41e052731c3ae5014441471c4a2b630e8fb466399b942c7d094a21d6319b953c5134c58998e09be9cc4f3504dca1d558883a8b0542d633203c2c2625c34b0a3ca2728c978e0486b461a4fab474c705014cc1d258244be57d37)
(br 184
(k 7 15 0xeb519781f1d2c41a630f9e49e5e538e5f402b9aec067da30bc27b98542456ab0f0b0c6113e84814930381e3a5fd8aec6b4c703dea317355a88ad0782c3e0397f64d76038a9381200f8e161d09c2a8deb6301437f85aac12661782c070282c74fb462b13)
(br 98
(k 7 13 0x65ce0894ec47d318281c533a83aa04c59df42c19618167577132880d41a9677e5811621ea303dcb3607e87cc6e602e34139e52cefca4b814a20b0f13d8e4f1c019394c7e1112c0a0b288783f0b4d84ccc0525be84e0eb2096eae77d3c9bb920d536fa79811f41e028ae3416ce0715235922b0057d079ab260464a98594715bbb382637e503c56c9932d)
(br 178
(k 7 14 0x14cea075d9ac57bea6e3402a780c0e03dd90cfa2651006fa1326a477d06a0d9ce6070b0963705a040aca49b191e513482c3c05825943f2083b240d113d0b443114180f9416b8eb55e130353f2c0dfc49d5e0282432261680d3c4f018b43e166a0c412db357dc7)
(k 9 20 0x6864c6398351c731103c63e702432571a6186419024dff1a263e82d9f1fed8e122b510b48231e4d02f2730d5ce9339acd9c638aed8597639833d7cf8df631090452c4706858ed8936639fece64301482e5499e4ef672d0bb4f98e4dae73c70d5b61f157fcac5dfe0320915c907467168f5be1f130543a166a0b77cafdb3c86a0526fe028adbe1f00ccb58e1a8b64d78a96203db3987c2c2b2c43ae75a26c0516889ac1ae6a226c54e60a9cd727d4d968f407022345a3dc70976f36db0f93607263fd0d5069b04f09a582463a7859a9ac9b46a9c0f538f90444540596a2cd609cb42a4f1d53ec7168580cd46b3cc185a9f63e4ac8050484cc60b356480f266349e0931c2cd40b83599313c024b7949fb1bcf81fa418241614d369e2de531e3b986237028bc6302e382f0b153945626099bf663859456212ee1e812c70596812f202d3c5a22031d55a3307e5837f83c0b2f28acb68e507cf82f0f3180f1dcc340f03c546e0d63afc96288b3160a9788b59028781eea4e2ff8f07c0a025f69c73a0c0a11458ea8ba94b270240a263e88f91881423521604a2cb43f8fc6a7a1107e34b1058246f4e3a0b5175a18a2cea4e53875442d0ea7a2ae53e85ac87a07e90e4c9f0641fae62c83f4b0c40a0b59271a4ea590eea8bff3c751799408a7cf4548e99858ab751309f3dad09d8896279e4221613c7162113d138324f77548343d796307)))))

private theorem closed0_18 : ClosedState 0 238 (0x200000000000000100000000400008104000000000000000000000000001, 0x155551100055d5448001100000000000000000000000) :=
(br 102
(k 8 20 0x5ff460192c589953c2c0313333186632124342ff4589409059457e19fad25f1792816261e0260e4b01c2c05838b41fa1f90f99822196303f23304c4e0b0704f26431fa39532d5a51024962728ac87401858ac3a661643a513b87515df8a23a9e160242c3227072903f32f88781c07752c49301ac4fc3ba0914925906a4c47d83555953c498cc0f8e513b8c80e6703f472a305fe0e83c92756528a7812325215d68df53818a232223487e4fb3ccd31ab11dc4ea32b25968988609e388fc7218064312cb44e549301d4e956381aa96251148ac64bc4f188623a05874324fa7944a45b57cacf)
(br 140
(k 7 17 0xa363812510254e9347a09f47d58aa82099caa7e7d2183424563a80d183a0dff9655348492c638497946544c689d603464bab086a9a356cf8260fec220d2394404561784f44ab1d392d49f0865ace218b4ab36218d4aafb462a9a3561310c5a532780c1a112b3911faadc729)
(br 186
(k 9 19 0xc4c70b0483944dacb1b5cac701c2fd00f8e2d2f0b015444ce7b1c7c038c4665e120129024198898c9eeb01288b45f8491ca22706612162f25d385e1d058a8794e14da8c40e2f5f92c3b560483e048073c96f3038a928f2191bf60fcb18cc1d24aaca22f0652cab0b0a70b03fa85ed201d64490b3fc8039e1f916a830f2c4320e2aa0c96cb15e0bb50f799bfc638394b3cab2ab48484b93c1c5b8ecf0bf27f5507e89fb27fd9e65954cfd348492c9b4917ef281ff9685af2a74d8630bcce5c860e2a03e42feb1f1301210cbd8e2a522c98f7e0282cce028f90c543c12d3d1fb79f28540a01caa150902f5809e5289cac6d2291984f848fed961e2625c24fe4b1e6483486219e90400daf49d8a7849aca46613c0a124a006ac52008e92c7594858a203859780364caa430907e4fb8e4903daa07e4343ba201243c7070feca47d49b3c660227ca1fa3)
(br 72
(k 8 19 0x658792f09e6a0fc9c42c750c89804cc0113ac48f00a784102e8b5d186fe8041af212a780a1f9e53cf432c60e82c0b010245e1d00e58310b51b1c0480a8d1e3fb1a89e690c874bccc7989e3a090b13815a0d4c7e6bad01c860315859797e1e19809481e2b5078e004338ead1d2793f4190e805fc31cfd3cf3a24f827ea09669c0e8f10d8e722ff067f9ac65ead13481fd8481d169f8e2bf30640e03f412a303808f34d8ff1c929e663c83f84e3c78e53619ef68cb42d27e78980e03ac8b2a35525826011692d978eea0bd36524d9dd468f638bc7f61587402178983d540133511dc161d178127717a7c62278c52e0e525695fe79034ee7927f58afd0793cbf44092dabe5)
(br 150
(k 9 20 0xd1a4db5a5113c0424008e5ea151118a8d8e160ea58aa7892d654604b2c9e0227164d2a200874550ea58c6030884858d4cc8f0390c7e0fe014f568486817f8e807712090cb26909bd1a4fa01278a8811a8e9980684838d40e9983a2ff5525a2c2c0dfe8f7a9f8fec68a8e7c3ac73510659158076409159693604e38a815098f19c2f2c3f0b67c2b8f17f9e44324964e43c20c677e0f0b0392432ea164fa7771034ee153c8e546c75551130ac8303824bd0bfd0c2d3e8fcea49278a81e4f1d043bdc7679268c278485407ef00f8f465115a08980b0393c1955c71680982f1d2c0e2b3901691c7a33480f1d033331f440b168c7078b44c676251592f0eea2a34581de60915823a0c0c122bb1289788e19798b41e512705e12048786459048ac039e1d248326c8b42a039796424ea4915f985ea22628839bf338dfeda006fc7f6cf0241e6d28d18d4091bfc094f073a80ebf0fec071f9f50cbc0bfc34c703888129e1fe472418303fbc73a9a89859480f188482c2bfc5a9e27f9dc27c4c72075ff59dc2c04960c887d62f168c474a33c9dc7237f81c0397806b44e510bdc6750b29ab)
(k 8 18 0x61b2c1334d185fe00cf25e278348e352c962e2160d474ea0e8c89804cc1305fe0d3caaac58c00a44e4009c89f1f868b2881fea7f0d3231cb1fc0b639463c243a13ce4be5e03296092f055638e506960738979383c61f583e259c81cbd321d0443ec70f31dd42c020142c5ea25217c625ba3c242cc70ff633db87d8e728f038198f0ace40e4e5e01cbc31d3c625e110283c2c025206429188597ba8742f0081412a2661e43fb0fb1c67ecf848cf67e80bd40e2b259291663051639cbea7cc70154516c63183858ac2b1d6128f1ce381c319f4f456f25e6582ff15996173e05fecb9f63c782ff659c8783e67798e51e0701cf22d2f13f62f2b331315))))))

private theorem closed0_19 : ClosedState 0 238 (0x200000000000000100000040000008104000000000000000000000000001, 0x155111104055d5448000000000000000000000000000) :=
(br 94
(k 6 13 0x64c275064823fc91572812a8f3288c8053fe03245df0d95645430e2d0b4e71c87228e54671234c25184818c2639ca1c03a301039c70099d52610336a1c05fa37e8e604ce0746527537)
(k 9 21 0xbc9a7b0be44d3dd48c23d8610ce7915dd8a2f5503a130094bd67c1ff4c27f55931cc8603535575a75008ad610eac402f7539a2a99e2b844deaaea01a30747abad48d84e01348c41e85fd1be765573c2f90df2db668c45f26378bf6ef308090ed6a3ec41610c220ed6bd80916ad058477b0107f632535215dd43a1304cca11048c4a402378aeea6d1889fe0943a3792a5460328756b90bf4de02519842fd7505fa364d9d43924c535295012d370041fc89c274217ea6c00bdb3c96130484b12c9cae23d1584c42742f22a2a91c7210cffe571c522098d28446c47a8fce483299c5020d22d186929b0a9ce6120621ba8097f1dcc683048c6379fb99c516319ed883ff8f4ea863900ca0ca54cd73f3aaa8e46c398354f5a15f66555408d8a6731f9cd886ba4c34a445752489262048d4eeca19126524578af4fd842f0c906ea31458ae316f27030aa45358e46d267b873351c9ac7e26860a4de13318c97a3b620b4f0e27e8b14cfe860746c096e9e9cc7229c748b53b10dc9cdd155627ec206048aa311d39b5c32374a5ea413aa2ec4169e220e278a87a61208e41ffc65a2538e474930b19adf9118d149caf1c41b620b4100c7f917fd161d0dfee32f0c98d1e498d432a91fd9aa3fde884fd41610dd81611c888194740d26c2df1390d620691504f41de40a84865ea474584bc19dc74ae1938c9e6e15130780807c9464d5e0327fc03259c9cd1e750086a194d87129bfa6d5c9675a3142bd6b9d443b906a6c0fed443601508ff4a139a7152dc7))

private theorem closed0_20 : ClosedState 0 238 (0x200000000000000100000400000008104000000000000000000000000001, 0x155111504055d5448000000000000000000000000000) :=
(br 158
(k 8 16 0xa4195d0455d458c814832e078a21b12d8514b77a8be2c3492c65c5f40092e44b4f203c2c0f459380fd86c3c6602064061c3506df50e45550041e1705b08f8010d9252a060c40c8a0d935c66b228bfc2a0bc30fcca113c869127d45e750307e8a73f3610086c594885998ae30d5c9c6617bcc19799985eaec27a8082dc4059a8051d167b85e2a81f2df919322ce293b16307)
(br 94
(k 7 14 0x4b04944ae0108e711f07d555e160bdc8fe174ba6c050c8047c7500b0a7fc610a5a44531116e24f37d4845139847d22024ae324f69114c5345e07d3d2e470b11c014d17a9c38317f508144907fc7c4707811758b389a916a672154ba911b509840614454ba270266c0203588ff40080b1a0d9498424912e898058d1398553430e175a24fa12ad1ad4033937)
(br 108
(k 7 13 0x31a2701200bba78022501417bac604b08e4098dc04445450c985c0150824638d190ee3e9e09e0a238085c2f9138f812dd0be554ba2202574163709e7e19a14b84e0282c02ee391f25c3e395307dbea11389405148c942a6222a86b1)
(br 96
(k 8 17 0xc4cd46712fdd5422b98dbc538e462a30781c14071bab925340c9d4de6e694589857329d40ce201c7e322d0ab4814be314b14ec54d9687357531bf4e39150eaae710702fb299d546414983c0c8e153f2f17a3f57388130d96b34543701ed87ff088553ff92665330307035069966f19899540c1e8c0701c0c2f94ba4c2a72fe19844c62d05f605088b6554250d18050dd365b4e39155106f6e93038a3431046c132695c1d16064d9680836a10342e5e8fec49068fdc43f9fa043a661102f9a7f650761)
(br 98
(k 8 21 0x1dc34a81838543cde8644c0380924e66125061139aa99d402193b8fc0d21ac4611902806053f733886f0982617ea07d40c0a6e8b0a8b55ccb2b9558613218e6571b03f218b8c3523a5c88f36113c32e601c306f40b086275270081ab8014dbcd4e35138182dc4471a9e447751d402ae7113070a998776e865cc8e13c145a6e1504eb10c814433f058ddcc5a79458555e8426c3e5a1a8145a862a1e43363266139807152b9cc0537a16300c632bd09568c6a8fe0d1f80859a45e570f)
(br 178
(k 8 17 0xd5e03594c65715d8684348c416e609d840318814326a3ca2819736b6f798037317f8260904c02270395006c24f3cda44d03f4c44e0b2c40669188044f9613c7e6101d0a480b099511e0b090bfca5942f0c8a4031423139f89a9142f0fcb0871ab87e4139e50c826a6f130080a470b332c44e0b074411305998d2eb17e5866690580b88db049fd7d4202864f2029e55c020db1630a68a0088ab57f2512e1720a2826440b84d08121d2487e4d06925a4298d57ac2272f134040c06d794d020c9e422c2409ccbd611d03504cb1984c06bd7100c06c405804f2aa04889040b139a8551345433d07)
(br 157
(k 6 12 0x862d239c404a269044693887cb41f531553c2c5e191365a1f30a7fc308c24a1750848f25686c2212324f135ae270511617050b8f)
(k 9 23 0x4917874161bf606091bff0c2ff092ad1a83c597a0b0528e1fc82c3b2a278040e2a0d42af316260c9866ff92d7e1d45898d43cb08a8190ae19b8123701251bc25b7944266e1506f42269445e264945922c36f1909af50594684261507e1907790170922a85e5ea399b94516de49854b5a41e848c34ab0915260d9bc1bcd4b28338bd54f8c532c9c70c1c0c2a039242a8b398c82a8f2d2903403fac20d030c8d812de0ce188a4ab0ca41aabc6d86a1792f1bc32d209bb25f1f868d42c61098c2a7588d94453a128464dc47bc8b454941a9dc4e0db0b0c61378642ff04dcda40ce2388a8b5d447d08640eeb2e613ac4bc0c32066dc74160e1fe46a19150651f166201c0ce26b024b516021fe4aa831a824b5876c458d7a9cb432e68b0557284e609d72aa0150825254329a6f5506806c41c1fe8b43080a79550de120beb1f8f2841c548f1683abd058172feaa81b620e7a1543e028dc163ff0b41fbfaad38aa4ce68602a19509d41c0a8b79054323739814fc152d22c0e02aec6144c20115c0a0faa9846e9c2b8640c4f0cb0c16730e3b70d8bceac23a8bce24e061392c5e432085e360b793500c037927b0c9a1f902c02de0e07e4de2a00d7e6a4d00c9e01592580e7312649a18b43e1505055d4fc3a86f99acdc07a9e114323804e20e750b15cf22b9e45a0a1500a7931838553c325e26069843987c14050d8ff4c26e00dcc033c9a864351b1e4f17181b09bc0197864f2261dc142c733280c16af4707a133))))))))

private theorem closed0_21 : ClosedState 0 238 (0x200000000000000100000000000008104000000000000000000000000001, 0x155115504055d5448000000000000000000000000000) :=
(br 158
(k 9 19 0xb00864b3828040500a1865523e00b081b28828948e0b3888e710f0f8b82902904042e5b00287c2a2c9c9651058ce2902827829343d928bb70376e2917011f09c16050188f8283c368b270142ea6841f392d0acf3057384720be8a4e2634c83eb4078c55a850d9166319f38287d1edb97c6935b9c828d85192705d440f3e81fa9259f4c5840f116b671ad08a1e252d8d6a95998b0916310ba8ab8b2195f862ad1487f2177acc8663132e641bec5d2e0536aa447b71881b1f832b0f459043898e2c31318c63f2fd87968189351f2571587864239b73cc2beb602f20c64c326b15cbccbad0571e83716dc6cc51c4bf9cd550a15fc994aaae6d064430c86d5c66717545938654c988bc992bba9322b9cc66117555132ea36c20a43a8b1bfd4ad75991955cda33010ea31032f954630dc58868b0f4066217062630d2c8cdd43d192709a1a592b9947e2a8882a6d5d9886232c20360c7e4f36916c60e854cc75570528e8b0c95dc403054dabe575b01064de611b404aa17eb447291d03269277395c02b10198849b1808c4b2438ba90aa6231c585c2c470581b6195d84e70c93ac5d42291dd4bc03239881ecc9c404b3176af20ea3)
(br 144
(k 9 18 0x13fecf008964f3a91a8b0e811f3390e955b10c0cc3c5e2587408f84a4f104ea37019b973097ecf07d4851050f90e1f95308e45c07944163e11c3c4a171fe83e4ff809d42b1b9448e458096cea3a89a37009d40a8e006dd5317360be1e630518c040545aa7dc7e14635380215c640b376e9fcf1c968028fa3c3c1581e2501f632011f03fb2184b6c28051f2dae63c45948945a5ebe09a5607874560a4c8648e2b01288090f1995cbe16dc4b42a2c4b1f2d80fdbf8050c5a0bc4a26a3f4a30b6eea00914111a8492a2728aa44702ef87c021a84db8b800879584d0f07497322fb7397904e1b0982853a1c24142cae39308fe116bf7c369b06a0a311f0d2752eb7c1a0f23858ff4131382c0506c1b472b82d169b6e18c14923197f47e141d664ae62250d87a053aafc263785cf07aaf96784f9a9b0f80fad0db380f051882cea270240902859144f6e318fc28fa5739172d0f4ae348283c47afed9e8b259386c37fda44c4a25b7c2b190280a5a01e4b2b988147b5b1a0c81e0a4b17938ae1787f22d87c0f1792d0c9fde3c4b0f43d852b9888e190280afa4e4c8144a379f6e33d1e0a11e42b3edd3426564e2e3389a811647fdc0f06fb092598d485c2505f22bcb988ae1715915d4190985610aeeacf06c4e2f2d00a5657173979a11343aa2d6cd632d91c8143f16c7e051edbcbaa4291543d2c95e5cc42e713a942978b03f6b6c20ca330c9891652754d10c7e5e1727098c6130107)
(k 8 14 0xc40e415cc51d1571348d1595c7516214fe8d051343a628b27da4b6a41d188624ff014620d57e2d0518a7f4c2b100d5c1b37462b80c326154862a302a1c44f15ba1c9e5dd17d02fb313a82508ba8d8ea065d46d3e8b270575a5736b446d1dd5c1a3615f167d27620e875b7332bd48ab1581499310aeea3a95dea62c23a1895c7a568c5dcd60ccaeeac215dd40a4e5e2e15d62ea051d49bb1bb308751a9bc740a2717a316436189eb4412835ea3a59689993eda01984624502b455c268222b33310295d17521a4c4750980c75a2052bd182c979e8ac2259894b2111c8640a3a0b177907)))

private theorem closed0_22 : ClosedState 0 238 (0x200000000000000000000440000008104000000000000000000000000001, 0x1155111000055d5448000000000000000000000000000) :=
(br 80
(k 7 14 0x92686a794480445808c85e8a2d1315e8a350c801258cb99026b8021fddd89818d8e6913c80e8457bc9f425010863222bc8d86105802260099d7a04093cd0ea8e23fe9840d040ca58af9739a080e8c438715229191a9e447a5a9d4c41a84c235d3410a1792782e3c84049846a4f0d95e3c5a309e46ba68a10c848b0e168851e352a95d2a877115)
(br 72
(k 7 14 0x98fe1201a34880fd13e59ac251a44918da10212aa1a449f1e478ff4db3ad891e03052332a721f8ae92410a47e0d04c240e067568809412103406130104e7157e80682a94d9548e8f540102542464692cea494a804460f9002a3db50a4424c687f62f20a454295bb039d)
(br 88
(k 7 16 0x16aecaedf900dee2d228db7c835e91fbe35410bd4247a86bf6c515091c0ffb6ef524af23a180f913ac41c016100d36354ab6c8600776260e6108da82610a8804c2049263c8ad555176030e0a62f9b9308ee1a9dc0e8a21a9ea81f21a806df47de81d045a1b984fa4a87d3)
(k 9 20 0x526f0932cea2913104c2213994e97064e4861fd03ca83227ca04fa4158a9e44126055e22a5f140d07f5afb2c257a041c834651d08811fa84e45e8ffa36a148be802a7411f41a2f508222b834927d8d1223ed18e75f6413eb97bf90586ec12b741aa04266b9732abdfd8401ff309e6bd941fd03fe7953b94106ec26b2bd054efa218bd090099f60fedc95e81194a67940ddbe8b40e0127dbb370382cd61afb26e0b35bf9047f2097b08d8d938c020ddd09d7a19298bc36fec22d219068c771fd0e9836228447d1687fcad0ca3dc69c3f0855a19cb5086d0e459b1e4e310899a94e098ddf51e1644d1e1b06d4ce5fc1b5107f7a650063632c8437e313508d635042922836322308e6c3969a99e43ce981faa743a0b08394a968727946cd8421a86c271a517d01ff1a8f2261b8d41035a13784c84e21b271e5852ccb2543c364a92b96698d91c5913f43c4c4a0208c6e368f3c81b5b884fe37b529378ad293c886fc870f2366a30a45044c233c84d4413e4484211cb64e2fa3be35e52c13128de4202aa53a3cf2350a45e20bc9f54e07e818069b18994f2018c69d1e8a0985fe0067f90488df4f2a79547b88e2a130809d086c4fd03389a894255fdf5365a72ae2f5f45f84c536a031f4668f4dcaaaa84030976a1369806471b7d0ca0db4dfc0d844b0980636aa6a21d4efa1f487369e1553d0606e9d1ed3356521c1a613f003e31b5088a08a13a8845f7e29284428741530b15))))

private theorem closed0_23 : ClosedState 0 238 (0x200000000000000000000040000008104000000000000000000000000001, 0x1155115000055d5448000000000000000000000000000) :=
(br 148
(br 88
(k 7 11 0xa10d81c10a86ecd4375092c310b851ff607caed850e1e5bc06e25bc4aa643038086d018d82d58849be85dc0c4cbaa6b9111a6b4202535163714c04de1b6128d226126ace1c09509345e4b6d7d)
(br 178
(k 8 15 0x224116290d2c310b10c5a452f0de2b27f9422937af59c1342447c60f158b4e60e2100f6683109774211044b4c2791061143d53d3ac2f022c26e7b1b04faa2d3980e091b8859d42860256d8a3d134568904c2cf81868b6364441a652980d298d90ce30a5b1090a6110c6d3e8206310129e033d836c2073c886227a023c84f9154cd6e9db628b40c6e6ca5cb6034303509370d48e21b313e4702fb23c6849443538859493e65146b45a364482dbc37048081b387f298899cca0ff5e2265024d4a645d917956af1a914f462c2877d)
(br 90
(k 8 15 0x2b6e9047a00d0635651948245118c764453f12c121e44619a13d92cd44454038bc1fe9f2d82209178122f812d8d8358133d09ec0338accb3418124b3512b2879b322902098520ec906033f00317fcd27b2b259a888a8f2cd0a90409b3fc0e351109a4a1e4af746a1565589e8686a191e82338c08f40ae6b28fc651ea044f90bf46d4206b17709f2bb085409b87fe0b04e296cf236a127c250892c6d42793d0c44a110084a36018321217e44a1bb33500d66ce2aa61a8bf665264926201652566f009284a129787f130dc1277328dfb3033e339240209791b11214ec959de842900bd84b00c63223fd08c036d25d08a8164b025140125a98220698ca277049146cad5e158245e7b353d7d)
(k 9 18 0x2d91c6c4266adcde1b3d836865b0b4845405a68946e1b8fdbcc5851bc093f1344be616c28044cf326aa47eb620adcb602cac02370355653097d1b0301526b2a146f26948dc0f540d5991c5a5b0082d428067c4312e1a590bedd4e6a112d86906e862d2f08c296cb24e011b39818386b1a836e459ba51a6b408bfe0ac9c6b5ece5783fa8246d3be80beca35a5a83f6bb132b03804290903c020ac823f229ad644c5e0def3d8d82627339048d1a82d47c6b3ae43de5c1e45b70185e048440c4b049141e04db80db553de8f850045917878225b09411b5f46c55e427098b62d39852ad09258682b25d689cde595316ce6166356212ee0dc47138d13964ed5104eb16f86b6c09239ac0be8093c885a4f6331ee3c110d2454b15b693c461a91442fa0844629092d0b2b3148492d0afe2611c45062159882210ca5938a832ad08ead0c899394409938dd5a517d030ea231516c82b1418fcee52ab15e856d0188e8301a176cf2221240c964a24894c42e8401e689fed52c4066680c322d139f0025985c2809a79bec021931bf8d95e4145a9c0089d4e1abd4089162a04351b0a0041d020341026da8f1503406417d1b792c5b2731341609351f9dc2102c54456d130546d0aa1ef813b6aec54b45b2149de403ff021a1fc4302155983684c86077cd5f44294b4408858113513399581d084f00d5689937140c19b1134b67cb1108264d4596856060a94cb22158a5d0886035b9622d3b838d84e59824065b138d9c5e59c35054560b01a78b40a80c344515abdf5e479168323f168a85a0277677b3d))))
(br 144
(br 142
(k 7 14 0x3783fa134e5b678310fe8f4b5b702c975e5b47ca82f4fafc265bd4aa8f41ffa9e5c137d16cda1c18b791e6605948469f89d365b2d13390d43a0d5980c11018a43fb3d1e237e160693237f8263d2a261255a690650d2c06d1098bc9c239680c1601ea8961586a5b5a030a42db42584de63ce4bf4fc18122787a1)
(k 9 20 0xc221915f482069acb6228020918d3be99ab72dcf82917ade0cd67d06401312dbd862132bc5fd1aeff2e1bed2f8b6f0ac32217e86721882046bd86d67cf63a8046a6b62809b503f46d0ffc8a3bbc65c257be2c2b096edc761d9d56e1ecffbb53aab58417a76576ab71b9ec7b1d8092be82217c9ed4e552d8b7652d41a8511611f6545fa362fc270a18be81194c2fb37dc284fd1f874d6537d215d4023695184017d4fa5494e4078ac760b7d04c16c28515c56d106d6105c2a9dab3e0c635a20b95b7a100100494558133f7b54137503354ea0101db8020e928060f094026d01fb81f36e078ad6e292c8049689a904dd44a87824ea0c80ceb6e6dd501e02770a128ece4b68f00107ab818208081d98111c8f482024b472fc856d0980fec955adaae1155f0a672a843852a83fc260d8a4268206614aa06ab81d482500fa83cae0791c06db6f2a04a0f2bc295425cfb78f2551e07caec312b258056dec019a59e316d6aa3c308ee3c6a666a8f637db3db4a457048126611b48ec275342f20221947228d802005646e1b7f3d8fb2a42cd8324500655e41fe452df1bd384d48018566adc57008036e360d8046e01a71a700c8beca818017d1aefa25008d9ece4914f8dcf61315c264e1384dfc075de2f04c28dd9e7badb7a12d))
(k 9 18 0x250ce2a32b914134445ea1532b57a8d05ebd38969a9428a830d5855c334b41c72a17703030db8e46c19b77574e851dd960d42b0c88a27b047433930948f7d200d3d889951fe991b0ac82870b4616a55bc0c04d51055e06872a8533ba0c1a724103f54e11a3c232795a272d0255f62db262b67c0e841d00902008364c06d581d00ea89a1dd802438b4367c0e805b56b360228682b10010681b3a1c00d68b64ce46d9b292ad1908a11688c84325088d0cb7098ec564d288362b546ed52ae15c72363b5308a261aaa44645e928d72e232065061b2915c835983a3627462ba98083a42064a5185303fd845a05fa0ea701edc72362102245bb0d9061901a302db11d9846dec0dd40d4ff4242a73d8761fe8e42fd8d6e93f968bb353583fa108686d351f92af4e43ff0d6e921de9c4cadb29c0d1809010c8024a0d494ca1ffd1c884ac517994971ffb0800c0b6bd8129a984ae840df4a95a8aea10ed18b7a3cd04c36075a9690c433b95444064ad01806239623a44a6ae8c5a023fa441b06cfb46b500ea1af499f6a40d1e27f928fa00c068c5a2a4a644036f47ba9269b0e5368f552544b159f41f203a109776d191219d)))

private theorem closed0_24 : ClosedState 0 238 (0x200000000000000000000410000008104000000000000000000000000001, 0x1155111400055d5448000000000000000000000000000) :=
(br 108
(k 8 17 0xf88a4416053ea38590e8dc872e8a032278047d3f756120047d6205732443a4739807ec53e7c821202bb42c473982c0cbb82c82122689a11b627914fa278be747c6c3105a2493429104748917b4f72e27c87d86ec026843762df528b152a08648a2606d423edf30bbd3e3a893d83a7b493d051192289833136e9b8261fef1a4e30047eac92b7bb03a5105a244c63424d1348ec944cf87ec0b0988b0104814263e0040a131f1194d847b7d2a5ae8b114111f1b0160a4fa100236a102aa576177d30a08a87d61458ec610c8ec24db30b7c0574176a42e245143e0144998ec6c29a34fadb9704c7d620df6b0861414fa2f7ce60fd861910648a488bc3ea54100a0b1f1d1b3db5)
(br 102
(k 8 14 0x5907e0d4130d8a9477588c60cc4d7c646529b148647020746e17ead594a707a8c24961a9dcf40c1f6283eb12085e3b048f63fe8248c354f074767b493d8133ec6e2e0f54e0a7701846033b11ceea20e8b43238d4cec6e027f5d1847a09974823d1bda8a7038f548813dd504e232f2b54a5d003025d13f1898861237308b81eb08185d62432e82e1a39d529a03460e0f81c0743d4e2983ea8183eb10c3aa4b0307482176290c064606964ef5e2d3d082593b80d4e4e7f5da1)
(br 96
(k 8 18 0x2ad16471b038c51b035184bdf1b8972222be89a01258194b02a191647228b4074e2a2180c7a8b0706d4e07218011ba9c6c0ce2019140e7144c5a09386201802d2b7558da8801b93b1ec0e9d1148e23194a633225193f2db030ca0336d4e5c1a3f416104c231165f9611875562ff52daaec5eda914ec6e07c86b258dfbedc5e9f4024607a9d765917cbdc0f9031681a598f00636bb0382d091b81c341ff6d425f716aedf644013e85a0f909cfac90081a468dfc2924832133ad1cd60a89065c69644c59ee191680923888f44d3a0c8ca2306964fbee2d277f0418176a8c0fb1ea982294875160a037d117b2471f86406eec2088267184d58322334e4897160351a1)
(br 90
(k 9 19 0x45974087c7d13804898ddce6b7d07826cafe35b9c7c820601804051bb7c021748802f7037d9d01e66290141e03064242e6a048151407d832173c888ff748213846738064e36fe4153868060282f126f357d1502512e73591245208791f3580cd454050e735a2a2c146f3a03049b21f018f203451500c95f4170186d087d251a87c32411067d1a9275d1e061704c9641228510082c4c92411252c0c2f762288afb5e3ca347945114d446198a464822a228122a170d43a0544cdf1a170511806c1a581d09e8dd01906011180f64f43d652d6c41c8100dc49d651ac2e46448dcfa03c461fd3583a011d82c120e8df746b4b81208183eb90bac47f02f97f0f83eeec1fd9d1b2241f994660a3111ce80b44c0a748207421141b228f388f3ba2701e3122a688c018917b59db3e411505c8a50943aa1fd00faea16a85ce30235c3fa068d54207810aa58e24501a09ea980519054fc050f41f01805f46fac01c6c0c0a098a80a7a660980c0e09208121d2085c4b89f607811f9040c6c8c058249aaf0abe864060480c8c0f92474066637a177)
(k 9 17 0x1384e7703f44d3fae036014f85f5fbd7702b90d22f1b489c4ef3f0091100dc8bd380a090b8fe961fe442e7fd05afea7389dc4e258254f728a115fcf612c7e77a14b8f607b67935142965100928a16b8069c062d4b836173cc0a9be8eebd418ee533ec08c96faf42f223f9a832c927a0cc74e4b0912c0a5384c6afe51138f6df62866e5141fcb52f726a914c917478677cf2e27a0f20397488b5a45e06d9612030240b7a8b024d43c034483c0266079e407a8a28f3b27a2a4bedb3c8d80a0b016ca06973baf46b7203fe8d45ef9e604690589cf2019a83685f4cb01806c56d9e6e5c5040f017123331888166a1994dc41902c122e388d4f2832e1a9dce2049ec262e00a09e82e0d85c1b5d85e44f65a017920ff8166bae17536f85fd488f505f47c13dc80cc92c84f07fc064663771fc2e0fe8044ea73a81074bb4b887022f62a55a86a772982c021d0ba8f545301b22474fd28a81ea303c3feb103e2c328aa75146fc8b8a080300889dcc63f95fb213ebc5a7e773650457bcae514061a0483a49232298f240fd3c82450d4580c912091406ee01acde8162709e05be41351235e150598cb281299220377713d07)))))

private theorem closed0_25 : ClosedState 0 238 (0x200000000000000000000401000008104000004000000000000000000001, 0x1155111500055d5448000000000000000000000000000) :=
(br 80
(k 6 14 0x2961c5a073e9e403aaa040b2c8081b1a2d05a0e8721c051a1261d904c691fa89851409026054e62aaa19426ca1a462c190bec422945a929e0ca981a220cbcb8836a702d1b0ec51f)
(k 9 22 0x1164519389e4420c8b47950b484701bd81faa77d1995a4710b29423e24b8a58321a9ec0ce2189ee2c871f570aa3545238f61e3243fe431f052d412b90d88ed2310f847bf1286c574d490dd09348c44f7e6b268681b123e9b831bf19a0c5f894de8e09e709f240bf3b247cba7e0224936cd3ed381fadb036228b4d692f6a7433c82ba26b57e1b8f5a824790ae19a102884215daa5ae3fe9e5ed0d4aa707e86a01bda9d42fb5e0da84dfa71221f7d0da2dec3ca9e85be0fd8100fd4795d360600497b6094d90a9d5423914360c88685f410beb58021a008340d084a43212230f1a258a635419e45a362287ce211dde3201ab8cce29603c62531fbc83939784b29088241f438291225d0b2c9cea43824041a4f03f57238b516218d07f2025a8042410be93e1c270f690847e2581c5a21079393cbc4c4f01be4fe5e9df410a3c072ae22d20c7d351689e7d5aa3d25b772017df0d37cfd425a054193c1ca70384f03238b46c279aa9c49bdb90fa19421b489f4914f0e21f1e03a24e2221f8113c662d0922f19af6e40c8e20ca55c449649e1a835e87a2c7d168021e650893c7d357106c7dec097181f0950b24e29e05871f4422fe8fa35035489621431f4862794d36a70321c0f225e14b2a42430d03502109a89a1292aa16015344a0f1c48e5702914871f3489e87418440a2d0b2901e09011081ff0b0d0ba965721c4bad37a391425099a424bd1f3f0851e1f79066de25914a45707916fc835e8f98a89020656eab86abd64dabcb6c0b0d83f46b17bd974790d6ca11af2997686e5363f0361))

private theorem closed0_26 : ClosedState 0 238 (0x200000000000000000000401000008104000000000000000000000000001, 0x1155111500055d5448000004100000000000000000000) :=
(br 100
(k 8 16 0x2944f950ae5229f17a2738dc8b973361f09b1a5d17a842248806a49f7f05c172f8582ea20117502451b9b1f4056fb1af47c7fa29abc4527008971ab6421259dd2e350ff8fc211aa5c349c811f8ee270d5e85cd9e427008975e858ae4fae9fa507004011deec86b90b8022737ed297401952037db90bb7281a53fe84707ee29e41b1f7b172070a57e130ff978fc7103f43cb8bf90cc9299b253a74d87d0ffd2863c9433cdc87e543e88c8e2fad0382c6a2feb40e0b911f4ee271f93e3e27423253627a138a94f21387c867b1f684f3023f1739)
(br 106
(k 8 21 0xce2093f8523221098768b0484c424a358640e895301f695108c2953fa947215c128103ff3dfb8fb0884139b03a965e3c26e3c421f03cadd82b9023e371ebb1fec186bcf60607f68d570087fe3f2a4083daa7c6b008423901e01c0bd8e55c92091f52a6c333d84d545c09a5439298188754f6fad230d2e06214f9d657148f786333bc96576194c9a330cdfca98896070951acb042fa5513984720795ef1d845133592c721f12c610fa991442071380e452589ca8720fb0bdc7835130e55c07a3406aec22708a36762e5e1d86c0f9f46636969f045cb8fb088a1bc3fd1754887744eaaa53ebdaf831c305ec2894b0ae451092cbc4c09afee7c0f80d85ac6480d7281ef0f9c8dd3fc089c8a0e05ca621d57da1)
(br 94
(k 9 19 0x9eee3e113885c4e0bdbc664d01161092910e636127d080a47388049e9c06c526f8d091d807c4712380dac049c4a47e18644a228cad3a5866248cc19da85cbf5bcda4409488febd39ac058bc5f2260482d17420cc091987e9e554296421d89caa13c6c0fc83cc90902b08173718a8d39424f18884d11d82f881e1fa8414ea211789837056b04c4ff89e361317c9a139528d3a5a285e170bf24d20b93c0a010faaa2c3314aec3e1fb549121b084bc051b948064748a943e0195cbf6613f19076aa773894ec20149f92312a8841a1f9014f729c6406c2871f37a2bd85fb489c9ee1788e249e25a5cc20305217c8189886445aa842f9172583e07ca85222657976b408e484cab721424d4b5c8283e4603448d809030f806094493c6cec89119d5164508c2605b561a70fe064b0280ac30a4d223d50ec0189f1baa246c420355c120510842035cd08b9c9ae1084d2227092290310a442ee4051ba241f19018d82e4501aecbec2f66a178a1a70da1efc294d006c2f61b9a430eb8dc76be2b944762e14e3263018f9bded141300abe69179d9ec3daa4becff37b09a8027b2125036176b85ab4024493436b92ecaa6c031fa5cec3e1d87e090b13836034b24436048ba5e34bcd7228ec3e0f9b8762ff18701fd46aa81fa70f458848d1dbc46e2e033900432051840262438e4067e2f6b53)
(br 70
(k 8 15 0x51248c5ec0a004340a291101d0e1f2f258a94d83f57c8384572aa3907f85e4b1183c2f1b2485e3b95dec1f7e258bc1e893312d346b4393c4f1f2e944a46467f95c524908c221f41821232386878918447ce2470cb1aa80d042f67e55013f8ed74109fd550e979b05c128b109cee8d2514780527af83b093d91ee8f63215c0bba1935a48a46e9193c343b2f2510f3e064ba1f92f0bc4e522447ff4b91c767f13d3868725d4b0fe0123aa8e50e5d6b53)
(br 82
(k 9 16 0x95108047f009292ade03c6d2abe12a241e1c808032b960d42c4f011c635ec09238e42602908255f8cc8e6e9f0dcaef6be3d83202134692a4227cb870cb33212386c4f1917c6e313521d141a8e40d0e4700d153416af6be313313c02314d0ecb2d28904878766b11e3701bfaab7d0e01254925c8f5491e231c8daa872d54b86a77551161c331195c9a8744842135a0188c4fd438844e3400a6a1941c78da5d0e4e00a6a36956fa1c87530b290849a471ac8a8722d8c720d928ee2ab5a9ab80b7f4684c9e12019c49e2119a597813894428dc9419ca9c199700fea7816c6137701384c3fa4686720489c461e844b00ade290918c4c46229a8de0b0088c3c06188572c9543dacc6874909a23c7eae52493a92c6446359c4962317fd4cbc7686b2e7e1f88331c69dc972e26a245c4b53191ad0e4603a161)
(br 90
(k 7 14 0x8a0c0e7746a11bd04a15ddcd435420765139b62703f4d60b8bc1d4e047e022770724ed8bd5e3f3c51a57ec975148f204121a6c975247fba3902c2052f43b60d071c8fd4e6c358e5246cc18d51a270d5eeca1a6499497bb2f8ae2315c262f98f035060f08cae0f1b072e9ba9b2e9c9f8d664d7914725ddb7f)
(br 52
(k 6 10 0x23f7c2ff835fc76b91ff6ca60077cfeb92137d4e31766e4fe07fdce5c914fe4e776504efe01114a201df1de48a26b3f9176c0103b350eb95343)
(k 9 21 0x3344f468110bcd7bc0caf439b26338e690e4806215314ef40349ca36e788e5b65319259275c8efbc0cd90840f0c8be6806ae4b12c1410a9994db1c9f9240401de9dc24dc88594030888724655e885927ea229c027b03029d81bec2e33034583c439a3288c1419198852d0f4286ba0bc261782e3c0b02e9c5c0e4886f1417c8ae4bb903894cd02ef45caf13ec6fd628d83f429c120ffe3e548607db0be58a09a2f0989e6b2ec7d3cab342f94fe972cd07e94eef038dabe40c23018d64bc51bf401ed54ea9ef016010717cd17c5e0b03f40b0484c28878871a0fd17db02300dc63d2a17656c82fda180ec5cd3f7b0862f3dedc38a7014f6860e7242aa10811032857a4201a9f786a0fb02cfb8d8841f8be41132fbb37bc0c0fb22407f88422deb54769fd57ca3c1fd03ed421b0476c1790914b72b42644ad5aa3621efbd03ec450ffe4507f885941c7200cb37a018049c033a964427f9286ba07e8d64b099d4aed909f227da980e221f975b21114d9211bc4ba4f9db06f17bc2987826d72307e81a6a974d70be4db4feabe40c035a81c021186a98d5319776cfc091098c44091f9c8d90f5381c7219b5c26479b9ac8cc611c48da18a729f7aa73555fc130c8fd42110851e11d097a217f047429504246ba8139432254214c7248879549da25ed5084a61661b9cea620bc16aabe07ff12914bc176ad5098d8189f0944806bb13174bd058240c325e2e08a864e08a064e01070469c13a18a6115d14ee47e720fb0174245879b))))))))

private theorem closed0_27 : ClosedState 0 238 (0x200000000000000000000400000008104000000000000000000000000001, 0x1155111510055d5448000000000000000000000000000) :=
(br 162
(k 9 19 0xaf29a0d4681b11720fb08f2562359d09e1ff1f8355703048323f27837f864d2219c93f54066a0d130b4724f318349d274e60ec407e4f13359d7f0aec9006826a3e109dfa318b4060df157cd9925880d0c920d390d408e3ce59abed1072bc3e0d55c1a528a4e2b9060d1dd23aa1f77d846abd151931f51a470476c5181cd43535a484b89199f7448322906451cabc680ec91a8966b653e888186b0e4971ad10325c2355e0c6a0605db3448a633f9324d624b409f4ae1ac2870bcee5924834492503e6f124221fb298905e1f572300e4f050e41a072300694f18c43a0e91ab8a696189081eaa1dcc11724ffe0ff9cc063e8d6593788ca4df208464939b48e41c0cd7c640a9d3e877ea18fcb27d114b2713a46590c93aa77d274b5fc1941c8919e89f40d522040c879d11615d)
(br 108
(k 8 18 0x7ec8522610a552931fec432a1b0942ab24051a5739b78197690d872a1bab30843fc831a2730ca80a6611f21fdb0c62020284b7e584213c66735b9ee564d7c950732adf279143686ed0d07e531906c8c9e273097886048dbe81f9530a4892184bc93563086ccc0d2b83e61950d822a2261fb170848a279568a71950d9566f471223612095218d1d828c2125e184452bcada86ca42aa889cc295499d)
(br 90
(k 8 19 0xae495889206996c38f095bd7b6278b24c9248a6c95719cba04cafe11fe3292925fd92b15e9168c2f2b8268f0d1c9ce6c06aba24ef1c9efd48f224ae321c8270c0fe8fda28a7b290db1cc7cb81fe0feaed4c6e94d1fe171d91482228653641af0f8ae014dd8d1ca867d9ae3daa02e1a2947faf6ec590810fe9154d621a46abc2fb4d87d627eae518a46c94fc43fa17331b030283f0946a39718a7443905dba35329fff6ce606319cc1fda34661ca48bc64891cb248a6b399ec0c6f518ff2090d95931947f40f786fcb247e732a1c94c39334d8d9ec8120817c93e64c6d9ffc233746ba0cfb03f4bb810b819768cf6fa14aad1a1b128e2474989b498191c031a7e110bda2070491c492b90639174a8ec0c0211db9d)
(k 9 20 0x3548e7b0e53a11a754e4e3b29c040c8e49f62707407540c0d48a87aabb3e88a27238b27d6d90ca45e3f0d44e119b9d0274d81a748d124726c9b194eea9cbf892068323f7f28ab896ca3b8f096a73d80a8e091fd8fe9dd19100c42cb09d450493fcf61da6d4e42910040c090af865314e6c0ce41f61d84e131d957c67291108b7bd6a01b6c6f89f2fe3b209fa6c3377aaed421559bc273f8427e431194ce80302f181f637ca74e754b74ed48122b818018166c03392727432088fd3a71397f07d8aec3049867201826dd23de3b8f136ae3b008023c66c823bab19908ff7472a1989b089940d748e6ab5c066bdd81f2479d17ae74d87ff6cb2819c42c95eec873a0cc0c8e953900d3a3f93131cea75d4e83439530343f4ebf8bb9b262d39d7a931bc366c414e98d1c1764cfe3ff90e74324e834b40c9ffd05a28a1243fe4706b893801868b8075e1cc08db668b8720d31a38c65709931053a01a782502e3620e3e812472e9f4bfa5b9148e7d23c9e2b9f424334ab891e75fc18c8e86120460baa1700ce8f93a09e0a710c8bd884619279310aa82d9b1c8f6712b81ff068bd89fc01c5b2f364105237c93ec82b18f00f36415f3f839970857ebe5406a88040d4024e770d03ec921635f1e173f57123aa7b331b1043e1fd09c922f03954fe03b541f63f5d2c43e5ba54365a2b8b4574b838ff4ba0fef68ca1c919ecc601aa62423329ecc6be2e88e1c83f4bacd0301a1f834ccc62f627f079373))))

private theorem closed0_28 : ClosedState 0 238 (0x200000000000000400000010000008104000000000000000000000000001, 0x1155115400055d5448000000000000000000000000000) :=
(br 94
(k 9 18 0x2342d07f21302c6ef64d0a48e23318fc7724b31f8ac6e270d2081221134f647108589cd40c5ed620a09288ba18421d0466b290d8df2451158681d5993414566a060026f3307ecd13d8dc12cecf2101fd3feb3dfcb608e2f905f2b3db111ac9f7a289f8e95a37046d2011b268d2773a05f2420b3d9664113a5c62ce91170fc4227588b3510586d63b67f024160e9ec164543171bf4c518a34473b421488421279147ede0106c8d58d989efe3a05ba45c7e1c9d0d451c32383c28b65fc440f288d41b8d5fdb3027b6508ff364d61fd0ffc8afe271f067db2bfcebb42e360f88e0b1a89c656709c7c0c3115856463701ced0b083f87c8bae3b81364772e28824ca1144c3c5e28994291f145bc75b41f1711c1f3503c748af60140b04abf2492328c75c740f85944512b448c5bc233f87c6c09115ae961a80c4c31018e9488e1f01bdd09e9a22926843221708f3c2d2ac2f1dddaa4a20e9045a263a8dcdfea061794556018740245168985bea8e125a49622b088b521e171b1042705886a5da07c80c2e0183c2b1082c5a0329a38ca31176708c07b6258226e4d4885d447b058a4062361a15d)
(br 139
(k 9 19 0xa23661038c4421f0dcd60d1eca651651185f3d945944f2320c46149f0d8ec2232934221a0e338ec221f73031c4b6bb0b9ccc21b089e46d268380c04db4211707ef1402e814bc1b093c7d0a360c4641f1b738d00e4d399d8240f8d85c628710e36224d1d0de3682a67a04c8904c7dbc1236211da8704476071882614749a44b7a9ce89a030be311d379341f605f1435740c63a273d8f8ec441a2301d631f1d8fd1c1e944749a126b036511d269acf6536aad8288491c1f171b03b9e6d048ec86746f268198894474de420a485ec1d5b30c1fdbd9ce536f288d8561fb5ba4116dd98ea6f26a98231b411707e671587db4f4410f8f41a11037307c0a0e9ec088e94c5c7a417303aa20b84cec24070a33b6c2e098293784c76ce0627f85c6c210742e3611735d0995f18866223a1ac741626044ea3a5209e8806734d0743)
(br 159
(k 8 19 0x35b749a3120c33d8985ba363111e1c265611fa8a2335844363f1a88fd6e9860c9f0b831b1ad06c063a0a6888e1b266c4745256184ce309d86c1c56d202908462b489862b0317686171d90914bc17f8db4b12a615b42da6300c3a6a1b05ea1310d84c5201914422684c460c3b0880c521317934d4c60e1a0074f11a1d6c8e0301fad0c054190ea102a98f8a115a98340e5a10c2e074d0791cc51216688bc2b2381a24089ea76c444d081c362f27166dd1a8fc6c0ff61058f2030520b071080e83a240d74fc61589448e221a0051d068d836e6068701a5b034381e051a94c7d9a7a9d8d4b)
(br 99
(k 9 19 0x1345636a88980e2b1d884171582167bb03918b4f20bb0d58e30bf5b40bc1c764d1ba1db45ccc26b699c08a18b9664dbb08a2ef2219da2e5a1b49fe674c84d09158ba7d085a3282461790440e5a5141a7e4bd248ec6e17aced25a348dc8c5b110461e199783a1804d98dc22074310637088ec253c473996942f22e3604813430d839841044286da6e3d8c2223709d99341d8761ee60911fa511307607430867c04c1d0f54f44b8382ff26b9a1c422e145eebb14431568449febb6d43044163117a14f01ddae7529cc371101c22733d0dc5cb41ec5b421b17791d00bf5341e33044fe85568e83a181dd1024bcea05a5ff8783874e62b048988a0f1e8b4560784d5986271e8dd138ad9e1544f636558dccb16876248ec744f561ba6839ee7c04a0c0d49f7ee3765810be4ce0446c0e33ecf6ca0ff01f158438d86962b8f0ddb42b133d86e569d49a13038e96e3d074a29fa3774206026c30796d2c0c2e0901fef20367a1704cc8963715822120d8ac0e1684114f8dc372496c269e1f9048cbd27c264738fb9e842a1ab4223607938b40c3d139db0a2e0e25a441af32961fd8d8182e9a0b88b986e830dc414f67108461c56bdc1215a369f5095b8c11568ecc9140c621c4e6224d23612912c9a2f2ac1e330b8b4740190cb61e059084ca404cd2962f308ec6e065b1182c09c1ca2062d01dfd0c6c5b168360859c9cc20742875d)
(k 9 18 0xa1b4f5b31884462d2083e2e862d904c62788cd4f4831e87c5d81f3de4b1b2781837454e93a6b0ca3aacb615b9c5e1f09012ddab3db9c0c258d886ab20d12051fec5d3baeef07f2dd3705f545d8db540c2ec0a063125a24d44d0896904b617430a248ec8a13108dc62ce914b63d2592464460ac44463f01245b1208b8f4161c711882373914d6360602836f2232840c3501b29e846033fceb08ad27f818a784c145a0891884cd5613c266609558b84d27f966360c4145daa06d3c5a23a1559e9246b8d8255606e63453b6236bf8091896dc6189bb6974075a0ac174fc8d81fe21edf5401223bab11b372db0871ea80f0c2c19838b137188282d34090cbd4330d87e4600d320e32761886417331db08769a11c1c2eac0620968b6974068742258dafe8d0cead3e360440c1773389428a559351c030961106056893685561652568ccb14d0a14f0bf43689434b344244d0d85de60a5692c06569f012224d168cca43c3300ff0b8149a83a10b0d8225b169cec4509c5622e1b25b0ba81fc6f5c423b33158bb02cc2ef4b1b012360710a18187706018068730a75fc216b372f53)))))

private theorem closed0_29 : ClosedState 0 238 (0x200000000000000000004010000008104000000000000000000000000001, 0x5155115400055d5448000000000000000000000000000) :=
(br 102
(k 7 14 0xac524b0145a3b015dc1b1e5f2dc044b0680441fe2ffa39d808d96259164ee0a0fc467602871700511119dae80a3b0ca4fb31352c7e2d0d16e9e473286404c3742da271d82bb8171923884171686d40a1c9eee411b1f013d03e7101258c41f5cbb81a5f23611643a3b1183d77089047623012583c1f6103)
(br 108
(k 8 17 0x26119f49c9e046190b63622372cb6a19d92eb161036324f05b08a384c42b1192784276863e064face0b9b47661184442130be8551c2f85522616d5b0edc41b08adcfa6120cb64085c42b13a8893c157d431f06c1b0c8ac58083eb88093c1e3b2382a07a78f85a845d0c85bb34289e130d8a8624e3e8c6c4174216d3c322284c4216c649c162a3e614b0b1b341845dc05a788e341a0f9d88e369d9c4c202b12b6cf854823b1302adad7211f08432612ec58082a059dd351692036da9e5d4b3d)
(br 90
(k 9 20 0x474580c22ed0b831673288ce218889665b6b003120f1e87a570603c16b32b24b18050b8ac7d1454028444742388467144805b41bd703768564b388791c175c8462a018d8f2ca7a3a569062a030470115bc97407b21b42a06a11b9e483238ac6a96ca50914b762124022a5d2bc0c6e7e0065d42370181e2b1a91d2c443417c7a079a388ba151906cd60d0365588c323016015581b2ac4c4028a856376305514c532a15b61538818f8ba03118233191414022a7eee0e907f4f26b0503f52e064b2e8963725008ac6c0f0f8ba2b3cac5141f0e917d82a5c0c966a11c0652311b92d0abc1f38804a15fe83e2ef71421f030ac3c9602c59a81f18829e5142b188049454013692c07c6d1cba0f00a8ebfd2b09414829e44a17158c684ba8a3251aa77482924ca4b08ab3748d2176ff83c15122388cac97426a2283e2e2a7a3b86a7a4b06cf21594a385c1e0ab88036b3a9c512490c4ad14e30d40c02171f1d7d)
(br 82
(k 9 19 0x3e9620107ec67177850654a2d2c84c71449052c16a5cd41e0a17f4cf916ad8110ca0edc2ff098f27132a252c654b9157a1693cb61e0b02028b48916cacf23f03c141f70a248149e078521b159681634632fec5a99770b08142adcb4b611990d842668920cf24f0898ca7459e4410c844c67981718d0e25b10b3a2c8331c685a16ee0216914050587994e2793398c631be44402878b4797100624653359194e231c287eceee4e19802362d628522d2d909be2283e46b008dc08cd2bec9db25b6481f6ed084962b13c8fb62858424116939b6675383eddb0342fa2a0082b55d0a782a0ac022a1d1989014d64f05906350c8759c1513cd44b11850f0996d76857422a15805dc151d0a17700b6827191284c9e0b468ab380297ff42ee010044e508bfc4a2b02c66d904afb002366d10827278761b0b3564ac441108a85e859df50c01234ee6b169144eca05879ce45712241e0b3883ec1d1a82c05d4d0805f4150962b12590091aca1a855dc013b82dc6140c278652c7d2096c145b7911a6a7d08858322107ec1bdd208080a2b0d436fa3e888c67d10809384f1f8d492029244741eeac44f21776d3c8133bb24569e631347e3bb890d92470b0c64f8d04d162131b88089cf22ab5673d)
(br 106
(k 8 18 0x6d111aa38220d00818064b158718141168d29919ab4813392c6d6c2dc683482032dc262d208845c0403cd482a503fcd663851696c97670563116c296c0dadb3ac831853386938a862138c45a67419592c8515b0a4115018e813019ae15126716806b6b203cda2b85538ec2e2d05ac436845688e45018dab6364095e834200a319757b39049c022afa19422411691456258ae861447248c49a1fe54a83271502e5a310195a668b6624e01150d9ce2d42905963441568c44e017d3d)
(k 9 20 0x5a528ca230c8b644b6ba16e02461904619212710c812eb7e46146186f75be4302646192789484f4279740b4a820082cb40f0992c0a2948c321b259383602b62a5298610c14027d032dae9d86cacc055f15096599147f8a02af8aa180a5f0300a45150196c28d61106966ce82029355a028df11c92b54e4d258c6cc2d068850467109f8abe836050be2967a7c1f5a2b0d8262b0dc78aad85a078292c23829f83625efbe88a23098b4130e9355a0a2e033d042ee3d1f807da1bb61411c1eb22311c6c157406762e854d60efac8c0d89f2ab2cae8b45d2691df4cc055f45a8a232d91c067a379a46ec65bb34425f748beb207e4b21aa6be8780a08d74822906965942e854de59df111d642b33ac46211daeabc5f11994620d888abe8238a88c150601447be227a2d2b05466050d4064490be83c5d418144432964e2183c3be2c2bb6c44f0685c4b119520aba0a8ba235481a2d05626285c065a22454ba47019e80ec928f917214580df48b23b18068b1d4ac1a00d752c3c2e842d2184a131193c0505878b7528056d0c52c8968a884088151c8a5b3b0426a0d16877188287e378d5884b0691df56eb6109640a5a5996d050c830b6ee3b0d8280f10a7a59e9ba3b5895a9604c764b435880d7e144b0b774425f15054b231054b2217702158a1b380c2a316f20c865b2081a8308ef8be3103b7d0c90ac462863d672b1f40615188ac33194b27022fa2d2080621af11d9c4c81c28770fca644701be8d814db8459e211297cfa07a22685a8503130ba16d))))))

private theorem closed0_30 : ClosedState 0 238 (0x200000000000000000040010000008104010000000000000000000000001, 0x5155155400055d5448000000000000000000000000000) :=
(br 125
(k 8 17 0x95b4ba89090a8231a8380e2b4497cf30a03ae8881736ac4829109052791081e64462148e12076d1369024428947c58224f030a4591d13c52260546da20a5860db0d1e8947c9a819ae77c86a0d6bc4b4b381c5b3c9122306c533e8f030f2d75901b4c2825130bae90a4f0bb3e52ab6884a2d2489458bed2290741456ea03e9e631e446144708c2499070786824cfd387a278247c4c471d3513c65119f51e07a7d9f48b6829a8448e060480c05ab024d516075d4d)
(k 9 19 0x9034cc0926948b21102b74290cc48d932790460514a2c25a43f9014844c032c912a64484cf40f9b95a3a4d050b83fd9090dcb23b9f5162305029029a98c46261392165d2dd35a24fc35b15a5ba217731a38dd1b8486b386e37dadcf22c8dc063a165a5ba099983c460a029e43a292d8541a9d0898c112d854526c8e8344c24352da747e14378f486da1dc52261d17314868f4084b984fc83ec220701373da7d19c3e7a1f91dce1b81474209ba24414d2db78442396c42ce1120bb89a053b89f051d089ebb42b048ddf5b6c43e82807ca5dd94b2633e9b8155d9a994323331832450f82b6e0f67c867d47ad9cc1534148a9bca60d2cc49381e1b4070a73013324fb13b2974731186f322eb1bb86e2396d0a732e8480c34006b63704e4b685c3e472ac9a2745aebea8805354283576091440a372faec7fd433ea04148e813229f026ec05d70dab2913493e6d051b1645905244528bbb1340a158fe47d088fc4fd91c25a4098519d0a3eda26134149c54af2181d1e425778a8924b6ce9cc895d8271f99f5cbefa0d0d88a8b1093e2bbb155d7f))

private theorem closed0_31 : ClosedState 0 238 (0x200000000000000000040010000008104000400000000000000000000001, 0x5155155400055d5448010000000000000000000000000) :=
(br 96
(k 8 14 0x64aac6a238d734363b07781611d818564611cc23b033ff186a53119fc4a2b245521873c77a95397fc0c17fc0dae7f0f1bf68e166b826031d09c76516f0862fc8ed8a162e4264806ce0291fad0e152912ff86c0c120ff8c42c472587403e44c3f926a46a4372111bf9561d51006451b00c46096700d52170ed580645c9612900c05119a804f18580a4ea62509c6251129150429218b)
(br 90
(k 9 18 0x1dc25090160a251189856d74ca58053b11a245c051267c051585667513b00ad61122a58e381370345856051dc57d9b38d63e063287c2e57b9ca6e36d364efd033d1d2cc6a195c606960b134243423a34ca1a44c96530e8ac14f44b0152e6e891b55e671d1ac3e471a8a2158f6a6b41d61888947fa13532cf25a241fb8101fe0fd8f92e813dbb0ee456f99e052e338f808affe7d2f9e0f903119484fb0c2e9a4b0e9a89aa600c74961dca23a4b4fd894ac4b8b18c6a473b9da241487ca20a4b376f07c2222c8beefe0966a121fec7d94d6079140f916da6809b3027648c7b9de042f90f818a6450bbc8a8161d265222aab459229f268dc2e89224d6531d293104607c8142512370362303e5aa194157f75ee3238dc74b32cd62c973d7b8dbc46994e9351f8288ca40554c58968b039d)
(k 9 18 0x3b058dcc62d87c7437aac512905bb87c053b93909d6252307d3c148520a42095887c9e2e00a163725964fc0ec56a24d0505939940cd777b34472688e2104936bc4415b7c8222632794d943e049343f319ac7446014ac3ad57919c7e0285a9885fc41228464122c4938aa741f14852366492c12654f0ee3313ecfe2913ac9bc8473bb91ce735846cc7e0446c163b09ab5a3923a1fb64164a299021f4108a530505bf89c422a08412e7b100fc099d67b6edb1430a89c5c314d28a5b10b685dbe3f8ec24960af43048dcec820feede4cec38b64f0f89e2e030749a69448421202813663f08f9290b4b154e8691102a2412012d20a8a210a4263a06f6cf265b241d29815300a4217074a60510b59dcc6ce8e2689a15108986c76188e83a26874553a314b1c61724a788c2ce709114d20b90a75061e34e913ec18b6a06340b1587c64b642d042b0c5a443661df481ff098dc4227d93818231080d12718bec80911b6803af11c2d1b67920136626b1905b53c0b17fd73d2134a516e91dc620ff9582d724e860791c42094b12c1213d9c7c223487c229a0f47cbe348491c3397fc3e06116513492624492c991482409d78a4cdc6ad0252f2c059144ca63b8193c031165089694c8989e4102c9609670fc8a6862d5798d02c2b1302f44534d0ac16531d118da316abc83a42fe05813054d10862964e2a6a3387e270b88e870dc5105ac44e4258a78124b4d23b6b3a18961d0491a81209e44418a44ce97ce2084cca2784d5b22274d1504e530a9a8a7af09c5653674b0303fe411351442351155e4107fc4235813d0d)))

private theorem closed0_32 : ClosedState 0 238 (0x200000000000000000040010000008104000000000000000000000000001, 0x5155155400055d5448410400000000000000000000000) :=
(br 88
(k 9 19 0x30a1d346e8f1186d12e31d8cf36c2a1c8571aac7a873b01f207a26144b87b12e8120f44a1c965d828c4461e87c0cdd3f97687051194b08e80e8703e42b0e8286643a79744c1b01e865308c2884738c58a1b2ec3ae4110f8d6149a0a2b01842b6abd3c060e760842f0e0f1740c8573a7a0d440500d750687275913c118120a03188e8860332ace285b1bf409c51d379d89e631f02e0ac50d90418829246e4b1d01d6d0bb2415be1c41dd9061971992ab2fd896353591c12523ac31a369946e8851a51058721d1a27dabd320309f6991ea8c28374689c1406665d0dc123322c065b23024c50389e8f31b101c9d34a44d1599a41428385646268ac8e050fb186f0ede0fa141f2d847923188cd50db22116c42030fee81241248dc1f08cac924184c2c68472dc6b66c4ba4190c055b511d77)
(br 115
(k 9 17 0xb6131e9740e6a2108885d96301ae488a15747a8735bf856210382c9c558743b288990424e6214ba414337489a4094d02e123642486823704462491b9586b430f49e120e8c4ac2a0485ee80e0b69b30744483f7462764d098dca206027443a3701222b11b899a276030067a6551210d13c051493c160626c5816371a46e0bcd3780b1d438d316be024763a8b44f581d088482cde8b25e313412b31ea145f61f9340689058aeac036e61533986cc2471849f9bab12b1a8683a370126fe30bef44d20242c761a479983a2a2721532142a0e9e86129a147461218ecd64f052888f90b0302d622b0263a4d5f7582a42328815d053a9041607b24290416370f5921dc38548420884342a6909b30121501898dc9b16288640e8df686b10505d1d0aa181315afcb848130ea7d62ce3b08b6c845d035b184deab61a646e270cc7416510742e7662ee2cc6e6b43768e6060c6863b62074df2e2b58b08018eb9a1d042657c626535014e67e413d0117494cc2136604f3822e610424dc099a81868c6184140c41308f40631d94596243a1844d631b3778d)
(br 96
(k 8 16 0x89048ad0c54154499462328c4b6c25f5301641096bea62a09c768631890b22a611d99802d053774a24b1d9bc610ed48780e41199cddc0c04948ca13150d90e3b0583cc6860aa24ca0f3b818a6733b8c9f9861d16ccc2b0c2bea61e2da2d0e13a2c179a863b8cc27c6f9e86538919bee1e0612c0e6fe814ee531512f02c251335fc64441382c4407cf818642243b3e371d818654c330ed0e226301865dc840dfb85712109980e4b0f0d)
(br 112
(k 9 17 0x3a6b0d629188eb09445b06a9c836b0f87e6b41b09452c1597fc522fa99dc4d248a744e60e26864622128938358d1592ca6211523a4d29c18585907159ee2127c8763489f2ab81d50ac264b06856ea05f24f0d27e81a523a8c5dc15bbda2adf527ca4ea3a3083aea0694a4dd842430df777522684a212581c8a32b9ac84bbb718e6b213415ddbc428be4255b97c6d3e1d9086849299a91c820c634761a4fa0c25a199634a30a0986c1c057309ff718d80a76d5611d6d3d0d23b718649c131d888116518864765361052111591c331a238688ea6618ea5856c30e9d4de17121d912b23082c5417d4d8492ad0596534066a46d86d5234b25214b554c741579b443607185aa3a4d184ec343c1d4886205271ac8a1d61098264b096e63992e0634dd02a3cec32b3cee1bd4a3e05844f0961a59209339e158f5f056051db71b33)
(br 80
(k 8 19 0x4190653353998c2289bb8ec132d8c4163a4380923c1a99ba15299023e8520bb965722232ae5ba8737d8a434ca1f645ca1ad8ce33aac493a8c42a097787043299dd5229f1b6b39ab247cc60f092860f81f610cd54c4308868d8861a86898a759a187c9f13d57f03e37e854660f35066261d6ebb886450586c2a2289a583e335642a0a9cc2e3e2922898290b1d49074ae34014963eda17334860b0fbb99a970486a88566306ea1b683e2e6ab21b5cd4c028ead8669f1d60c224d1762e1f6f02f3eb202ee61f4505f66a26ee249dca6bb4382434ec02504562dc190eb33996ccfba6519c825fc9f868675b8d07eb367208188e82c685b5fc8cfba2b20c183572ef6210fc6dab90ec221f0581c0b08c08130e2e078a82e9f5c8ee7306f18df63313214f)
(k 9 23 0x16c2a398b87675259343c6d2c4b61f73330567377630b6731104504c6028b8c6453582ff0ae249c318846a671a2a3292cde871ac860f98412330d8a8e687e33fe8091555ada2d4c25c4ab42681e210488cc8a803a9a25b42e0955814088da34dc74a405442b70e3502ab66b1a99829091db983a379d83a26099ba2d8ddc6428ac8563729bb8a2b10d03b958fc284fb4682d0c5c4507fcce8d299fce66f0be0a4b29ad96e5f850de1d051f0b35a6949068734d0e80eacddec4243e411704c925f18874362a0f92ca60d359b8a60514c544904bb8becd0fa085c38a70d3781f3b3b434de2e150244fd058a60dc314ac534594b05552171522b860aa37442d85948e8786e4681456abad01d42b5ddd9c62873b12cab5f5b8d826592685687e31709615d68c5aa3a4d098a9985614474160b914dd288ea1855dc2b438de358d3c22898dc3a493a8ec099a8155b87235cccc593a9acde0b258163a1e054be5b43188b666a602ddd8c070481473a2405731d8d00a3a3b01426c637772250ea6320f8bb851cc0906cbb6a18ad430a91f9053a8b60a848152449299d8de1c0701d9d0e1738c54cc1b4ec73538681cde861505416314c8e8b2961e02b0ae777634f3f))))))

private theorem closed0_33 : ClosedState 0 238 (0x200000000000000000000010000008104000000000000000000000000001, 0x5155555400055d5449040000000000000000000000000) :=
(br 96
(k 9 17 0x1289c7d2ac2c4e06b701492d904878bb3ead645446703c152c8359c0c821bc0ecc59458082c1220a74328a0e044320ea24054c09848688c510bc1a7723017e8eadca2ca1f82f90d4bb39982a1d06878192eed9d0dc122f0de4b1784c1e89d71d228bd338188c95f58411cbf93f13802450288c1fb35c74cac2fab7038314240c2a7d0092861038dc12063081c04748a1a3b714be7d01969de17a65079bec0c340286fe2c99cee632adf4028451c04d923053252f84c746a0137845ab3781201257d05fdaf4751e4571a18c2bd11025ea4a66298d499538742416050f0308cfa3717a4a05078bd0307af8bd030797ec74030024a2c8e9bd7d4bba01ab44a3f1ae666f7d350097d4312a2bf9d8a22ac74a267334f80e29966ac3c27d0c54de04bb8c8034ee06c28b09449184455a999c0e84919d8761ae6689118ed583aa261865bc1d25015b)
(br 90
(k 9 20 0x2c03490f03c0f3503c0b20a8888bc340208c5e124b0091c652cd8c1e3283c6e061527a1203078dc4457b8c2a12049782c655b230d250bc2f53289c6173a8bc34020be12370d2585494cc99689ad1a3c8125991c44f40f179140c08b680935819d8dc2e11979286d581e258bedc625008dd560483e5e018d00c019d44c6e891156816375117806331b9288c34a40f0098c158046e061d8dd1d162220c32033ffcbff531f8f80b4183cec6e0583c461a4ade6e8f20f3f1b82a3fb65ba060f238887ae71b23f0397ad04ffbccac23e7358180784cbfe6b3681cf8dd945bb10027a01b28540a8fac423058187c68ce198f2252303078250881ac446790b88a3e7a00f8d3e7915531d00c0547a3e32032f06433037502fb1f81ac54417fe2b3d0b8fb78358194474ea46ee0564ff8297924a2149bd863a0f0a2262382c13b273a35b302220ad7a3f2294c02ebfad178681324a6815e84beb17fdb43b0499ec896372f7f11ca6e740b5ba4941d1ab647e0e8946ad9670a6275582b64ee5181650d93546995fcbd3bb9dac7f271f2cc8ebd44824093a9a812a60040a096d1d27c7637aac5ec31482db40d47492098125818ee023e2cc2c1db46cc245e04812350311898923a1aa580494094a60679025121d47c93edce75653d015be0151c8a7a1f17194a2170910b89a643c022925eb8890f178af250948c0a01d71fe9e455f48935a3411cdf6225f22846831b928bc030f025da2f2393e1f1a3a179441e07e17050f3a945940188cca56018a6ca1201458dc95f43b118dc1e8920d16370dd7fe3f8d06e4a017d6f9d)
(br 146
(k 8 15 0x4f008189e534b87ad85c019a9e4533f1fca6592d8ffc03369fc6701a7703bb40e2a195e796f88a943c8478c02813391c1e2e7a024b6ee03e54c62b6acce807068143c6f0983624408f802050ab128eb18d42409039bc3c6f4502246a5079148e1ada861e714860950c1d1a8151c0504878868ada7a52ad8861f2996512086da4a51090943e1183e56c0281ccc288fbdc2eb26f0f9d85)
(br 202
(k 8 16 0x192d0f8493a8e852010c9d41c2d0ba7c091d4bc1cf6ac4fbbc570a253a854a2344d1a945883224a51091b82189c1c0cb68b2f230b4461f1b9453e01c75a29f03a2f1b82ca206464a1647b3e1fab6d0243fb22c1357121b43417850ac5e917f2882c27e81fb91124750b854921a1d990f41f9d59290447a83f2d1794f8122b17ceacd58782d42e1a451dab0b41a432c9785a0507a58024a4c8bc2f28a5895120bc8e031d2ac96d46da910b56251783c5de49917806172d1f2243a0f0ba0412078a8ee251783da20907d705a053cb3ed53a1f0c85c2a092d40a09258785ea2259133)
(br 210
(k 8 12 0x273fa7cb6008f45a1dc2c32319e47e6b01218f8b822c53390c339947cf2b981043089de047cf20fb1e43f76060787f0f21898b31227ec125e2888a096301dd80917a2564a6f33a04874160d40c8b018c9780a890e8bc96ea510165946a3d1227924c97fe17d82ff2d024be990f178124b08a120573bf85a177a13f616cca351e8913c981022512647cb3259d4f4592f8f791140a230e8792b0287a09a90f9f15)
(br 194
(k 8 18 0x20c0c04dc62b230316cf2a9149e856e354afc28a53c8921a2620c52163a0ad2c023e0047dea025e4358c0740c260f40c1c3421a9424548cfa4a05fe46848140e0b130da9623b440c228533f1a84e140c03830944424340253292111344804815242226044ce1f468483e04c689c4c16060945645133d44c2ac9f42fbccd60e11f2452b0c8989907291d0f2cc3e27d8342d0da1af27a26416052652c13f5a44a029641225d7e31315510023744b9c7c23073e801029689486228a61e69070f9e81d028644e013d118dc078988c05158e8563e719bc29f40dbc17b4a796d3d00c12bd231bd8c1e144027a008487c37ccaac74692885813123c9ae5b2281c46de319e5441e0f954865991187af21f03af21f0f03859d)
(k 9 19 0x114b422093d0951e2d279ac3d1212c82271240908b6a7e4f413378945e1295f73de27e6440c34024f4061a8d01132060f13fc2e3a01f32414e87424963788c054c048093289b443c7a890263c44d60113d0907b683f09248a70f8d1381868b902ea40c740305c1f6b905e44040136816b1008742496a69fd094752b03c961d9928916093f84b2084c945ada172f01202888123e1e252881e130fcc8320f2989512b906964565f1e2a16d162647318369e88c34b24a026cc8e5bab378533d1a2121da90f05e5a11cf2232f0b42c54795694c2150c5a065b2900cf3561bb286826b20782c830782d4cb211114060545bbb7938632555964ab129b42fd5894da631188e0305c074a7bae3a0212825098bfbcb217a3db5e43c89717ca3c255f156286804b20346bae8f3cb28181a59328a63a1ea066607bc8aad9323cb15327f9176b54892ae55e23de45434031e4230206b3a99e90a6f01e119f89cd6da1197a8f03769e96c3402378066f0e9bafa181a06abcf6946d3286a32966154c4701a45ae033afe01ff0ab35c8ce5f209fc2e860a5b52e173c8bfa41529fcf4b912376af2d9b45eee0883a1e3d539db107)))))))

private theorem closed0_34 : ClosedState 0 238 (0x200000000000000000000001400008104000000000000000000000000001, 0x1155115500055d5448000000000000000000000000000) :=
(br 162
(br 167
(k 7 14 0xea1c0a0e8ca139202664466917874d46f028772d16026a5c6750ea46633ea3e46fb19858de37f892050bcdff1e7d7f1ec02845ec121da903968568b24a0c5e4e04814160282cf79614a0c834b8b95)
(k 9 19 0xba1c32234f9ec09050c4562f00cf61a2cc3998019891d069609438faf61e8cd0e832da2c16fc4c94d964181516d69609159488b4abdb44966d71924ea3d88c8e7d019785d068d41d11230bdf4c60fc330c2f310f844f63dbe98c753dae89e433e86998071b53c74d249158561e75049480297406221e9913c0a6663239aa08e1e22056d7dbf0b1326b8b07907e6bb0c41a9525859bc11c780e620f15924178616525c66f3326456e3056058f2fd83c1677249480a014fa2b0183db7cc47418150e0c5ed16fa3324a581e3d319f42efc2b2480e6f14823492b2662def44190581e1947b24cd209f4d4ee479a51c16060787c7a878301cf3165e4e0cd7ecfa70c452f6049ec5207df9967b5d4581c027c5b26663298063d113a9a81e333d88e5b110bc3bce1a16034e7ad058838a793e87dec696ba2cbc9cb43d338fc3e1f844795baf07d6603fe9609c91ec38d721aa456097d1e87a0b4e349f51634a0c3ff1581c83432f271b23f318892e75299182ba7189d5f42c0e8bc0b02c0adbbe0bc3ace3e0584d396bf8799190e2253d9078fc15949dc12fa0bc2b02c3f4f6da5a23c1456063e99c1d0ea6a0d3f9b298eb92199b4fb663e91f62d418f858637b05b790887dec960a26416777b25be81e2b34918f6063d968061f118ee6941b6979383a2f3d8028e8bcccf616198311783c3f5af64e751739))
(br 98
(k 7 13 0x4f90a48d18a64035a368fda892158149266199c43e5233ca40fb3cc7ecf1a4c8c43c948c4310f430920b07a180cd91f80ca5b49c339fb9d4477878f0d202c3098140f2f014a4bf1480500bdc0edb6fc62e36aec78b5d76ce1f3f144660f3e9497a1f5b2d)
(br 82
(k 8 16 0xd4b214b88f2492c8280b87a0cacbb11924144c389049e872d9ae7caa3887fa5b07e2308cc864b66914aed7c3f63fd80fd96cf26fd0c6772cb88c792ce1be4fa6d0526995171dc228d1e59d0d541f20203cbc6925aa492279f554fc31a7844867d2487e2f8d0be6d670ce4f5f0fde2df85171022aac67d03fab540969980f90d4aabe8f0aac94b85d3d062d95290b19cb61b5e6be5b0fd86a2f2d85f020f91245624a550e832883d6d962f1319c0a5b098ac5e4b6f23c5907fdc40c8bc3f6711687fa17c9a9985f1f604145a870880a879541948235b359c48e357927)
(k 9 20 0xb61fc8ac0a4b2fec01790380a17c0eda3696cf22fa48c85b3cd98f26347358fa170b47a7d31bca4a2e646b0f011e52a69511525a050c402495e8fc5f079b52a9e053eb385df81e279ac04054b05a056d0b1a27a4186664d60f25532160e029446a4f1581c02f2521956d7e293683c27afb1834352a85a0d3b8a42a9fb2b881b661600fd87f67e0d5f17ed4da024b158174641e495f068be2d2e834520fb51545a3d6d658092e545b078a4da0d070692d5f36d9424ccac9f45511fe55279e9057a653eec81a431a974fb6616ce0fec32055e86317d5664520d012881de4cc65418056541ac8c77e2674466bf24ca8a494f5348955a02d49532232c8c9e2e5d968d2249a404962f07f5e1fb285ca866830798c2f2183452178b858380a6ffa54961fda0d32419a45202517913057caea946b178fd050c5d772c834a55c9c4ad4a8343c06b66288d54111194bce71169e8d631ec85e260145d33098379cd6593f16c1a3f2c9540ad6c8c4c52ca10665e62f058195ea3ecca96105acc48aface36422aa5b1a4d61715be89949419442f54b2c3c4c35be9c4670f2494803fd9d552e02be8b4054a8af672ac7ad9984929079a552331540e6717f8c5606954cf9c2d7103fe97230b68665158445a267af22d8c4118331862028c48c05758c5f59c2d91ca23f18b3b7c5a4100a319515be8fa31088b4f5e47d1f40e223f4b6f27))))

private theorem closed0_35 : ClosedState 0 238 (0x200000000000000000000001000008104010000000000000000000000001, 0x1155115504055d5448000000000000000000000000000) :=
(br 162
(k 9 20 0x495c1e1ddbd160905179ec090bc3f93d8dc0b96571963a5b179ecd41a66044140f0e82447053dd48e6fcd109b179ecb0eafc6d54bd94952173d83a2b449ec8c1d68afc5f03c6956cfafea42e9a0a0d2892b0f0a99f4d05191b0c44de6879deea2143c29448dc5e3256215ed6e0d87b7d5be4a140f3ea9cd5341403e6c145ebe0dc6d5c0500a89694c8797c5e7510a6263448645e428343c648294f9a283102c290c72795d83c57214fa2f3cb6afad8be050321e3103d5cea05a98b15c5b1b014eb921a4d4c63908c9a37318283f91c8374dad57851f27006776f5f824b68b0669e4c88c662203a91051c99ba42249352a4ca7d24a386657bf31006d9024441139045b2473f2d8b63f2398c7e143c5f8ccc4b61a0240662019ec0e470f5d03a7b2315c12070887b173931082061a8f83ab60a5211c074e5d1235223af84e911f8535c3a05239cba8587e0337a2c45b48ae34f334a2c2c69228247b4717014471748f5216ea25130360b17c6a0b1396d76a9f111752bb1d15a2744d4b580a25370d75236aa4d6792fe8f8ea270a15892431bb487f91f8de143fd0126a5d0b0dc0b67e689f22c914d63e621a8444e323381d26d48dc130a568cafd382f6d397f)
(br 158
(k 9 16 0xe229118fdce22b645381e8985529381a19babd26874189342d1c060d4e21e4e450d08fb3897a710693871014717c5f174a4886c2e8205a2c8a7aee01452035f2d4be02b6078048e1fc8bc054a98dc656a24c6053ba5404162e261881407f8ee3f4298d3f2a720809140102914051f878050b11cee02389041752177d07feaf91b522b742d2ca88b26a7c056d9c2309836ad2140cbe0a239351622dc714388a54a8e131703898d1d16bece1b8111f607f8d63f2f80fc43f7488cc71b0a024299c8b050a467c531052e2bd17a14278280cfc3c2c01c2b24428185a88355485c6c7103fc73cba9634633580fc6149c7c27e9ce291b8095f2a2503c05948941e496d1a4960b11c05f402804a463220281c4f911a0b2ddcbe87e544b03894bed40b00a0b0091a6512523f178e263188151c013887c4a262e61452c28fd0c3cce2e7202657a389e649a0231116226b1a86abd5b430a462194591659219b271098f6bc9fc44511c62452cb68689f9228ac590888e0f4fc88f4a029edb819428fc4e02310fc4635051f255765f5b8d79)
(k 9 19 0x1a29038bca21441e0b2f12882a542a9c4c0f4d09a05d2a9c3e7c3e93e47e434689a62804a36f0b365b81536035345f4a010e83da86e9f348562fc26ef5bf989fb964aadc9a0993f41fb29011e5cfa6b4426d20570b3e11cda487936474592c56078081c9400a68dc4aeb520145e2503b680124878024a0e8bc4b4e17eae490f15c959c058043c4a0e0fd8990f1294e19894766edf5c42b381c250cc9a995f8ff720cb487dacfaf805472282f29128049b0a0bc0c0a01058744a0e0af1a011fe85e8d778de14ef178066d1fe914028065c2fb7859b0741e545c01fa0587e0b1785f26a3fa351dbf6a17030082974924561e2503dd402bf4e0d414b67509a6b459441429078c9d49c3f1394cc66b010275b1fa9c5fdb500c49739f8cf6e374faf8050f3a94ea5fc1a95c7e9524804461e0e8dc02320d43c163614bd2f43fe2ff80a0b178ce272880416892296f5c2501f66d0f28cfc2c08f8ef374f8045e33934fa19cb69a27ed337e158988e1d04cd69a521ad35243c52f78920715c6a7f4a81e443cbc691d4bc02bd25b506e1d09a89225700a68165e250151c4d01f850b448bd2380e1534a4033a81dde472f0f173901e2554b6a2c0f0ac94036e5b0799140e396b4d04d692f87e16a43c4d25ad5441f139f79)))

private theorem closed0_36 : ClosedState 0 238 (0x200000000000000000040001000008104000000000000000000000000001, 0x1155115504055d5448010000000000000000000000000) :=
(br 108
(k 7 13 0x11c9e2db8f543b1bb689e820a51422c309aea0f948d222320d00a4d3d9d4ba324617e0a75d7679053c3b028349e751192847ea0a64462bbd87d48b6670f89c9617934f63b02c6822fe6b80a0f3a9d8c44e8a86049bc5e7b188523f90989c1d0b0771969189b61d0505b084e0b17e40f228141902a4b0ca88e093917)
(br 94
(k 9 20 0x12ab4fe355fd9669c3075946547050744a3b5b8c80a7524a2c3c02d9d729e470350cc402c6b241db685f3b654aedaa0d48a1b5f410be476ce579abb772062e44ff5f5487cf2d50bf19d76a86cb703a7cf15c99b705f3497ed2c5661a95d83361afbccf32b5d26f0ad1cc2be798ac6a6179290ce1b4315abe2b0864e817905e7bdc7e02cc2bf76d202d5ada749ace935238d62b3784cf24e0ba941050a913ffdd76029a8c81f40d480d8494950d4ba15914323b15c0fdc0b1589d06a43c6ff8ad05868d4c2be5682efc33c2d7cc376621d88c230280a232fc3f637436d0dc472e828942b0fa907c56470b32c292fc94d2454597e1f52c3aef61a4140b0f3a8da4a610cd57d3b3db6dc7fa0244a3167308760a30858ae0b3083b6730828764a311fc83b64a3414621f0c80fa9846344fb0300e6c1f4d9381ff05a344d32805698ddbb90763e2518b380a250cae83b149145e1d1905b08ff4032466d30818be8e0a7a8ec1613904166101dc836ad1d82c06cb690f1acca4703c8e564a3487f2b30f8955c052b47f28d059a4690592534c5ec1b04d692382ab42b619a4c44af60eeae78ae2f18d741205213676d1a44a311dab83a6d0b65bd82ba341792cb7bcf951703a3b7787c4a0a0f166ea0318a54a7aabb6b823e482317ed0c9c1277034c4c91f2b129dab95302c0504e4ba4432702d1d360acaf5a09128c59c079d44a0b27d85994c140c1f1a27b9351739)
(br 106
(br 184
(k 8 18 0x1a9acc2332b8191c3dafbac66491edbda434a6a3c5e34bd8e41d179a4f61bad046051a4461411069e9e26bb909f672760d4d6458520ae43d81b64e4671f0347b01d043e2fb4dcb8467a4e409143e03e06b76c916052e4f91ede2411ac7c1f4517db0878056ec2835060300585351907a0a031193ec72026635986446997b573792419cc8e857b72f08cb2191f00e768f5b9ecad8494471343c32014449ae147a1f03ce50c1af62683dbc9c8f3d9bc8a052b81d84a41fc8441ac2b4ae4228fe149f6428f40e019020e05b3164a63f0fa2b081e3c664ac9205270ec8e1f3975)
(br 90
(k 8 18 0x4d7e4d57995a40e89ff5e0ef8a2cc4029d92c32310989923188e8ae598b25074628b132311bedbe3c6508ea94876690acd28fbf0d20f164c94878dd1eab83d42cb8df36677abc635796c7b76d51d10206258765c0741eff2f0a0ff5f03d520bc62ae8959c7807ab6e36845025b0122b7f03f41113e5720e64a344e3fbb4d70a810c6ce3c07948942f25f7b55b4f1468fcb97223f8d5f025b1d41a8d36acc0186a34ac018c63f747f5981c765d7fdc166062fe844ff627fcbbb427fe5d9d761f1a41e6308834467a19c6c039503c3159ed4f83fc0fcb806812db69e776bef701e1f18cb8a4971189fe816db77b214b6088340d8f3dcb90a59649b4f622d728f310ccb81902a355cdb026c9e81b1d4c934126d0fa941)
(k 9 19 0x6a1588c0a230baa1f678ea0f0b305853a875029fe41d3f1ffea9b57c679e2b30e80a3d112dea8ffc0882614526d67dba18691186a268288c1ff0acf47d48da721175a2501ebe5705351f80547e8e444088352e7e7a358452e014d42207b5bf8ff02391f0182ff10c3d0605086fe830fafad8250cacd0c067883d32255f03e0f64d35432c8284a5611850232bc28f41532e3cf0d47e1107a903211851c81f5bc28f4720baad20ce641f903f9b34c822351c611851ea1eaaed7dd4ec69158ec358e824093d95918b935208c8074f66a6bdd0f258e4046866a65853d8e5a415afdf8723c4827b0f259a44d0ea3ea4ad47db9a998287b0eafc143519074d64f0cd69483d0ad7efc090263c5e39331343a3f279498c691615904329a07d34f615b7bad16d22d8ac3de1847ebd8e4acd20a09a566a46418f66a6314dac6415964d60a390ca48786dad3d85f2588e3f0c6b3d8f6fc1a83534cc4c9041cbcc41b0663d1254adc14194b062895491cbe4125c78392e03258d6921a81f64703d32392fd924072318a1835eca44b26896b91c9124b2919c785e0d778ec69478c6191a9d8bc9686beea4e04520b5856c6d2250513)))
(k 9 18 0x1b535a44a193a8b32982894cd122bd7c92a91c878ce3e2e8a66a6b0685fe2062298b26afb445eae0b63e077b6511623120561719574d69a0a268bcc47b1d8bd7cae462d8865b051581a15814d51fa359188203614835e2e904226b068bef752a2c9345eae3d974e43c08d1257995985fb4125a680e8925e5ba9383325afcaebe39088ae33750c40568af8e407e42bcb330c664ae891717c0b762f8c5b411188bebb52d22b8160c029d48c0292d7c2275334495ca4651596cae39174443c2c577388c5b2715cea0f0ae83e9255300797118d54d662202856110ac9c1d77311eca62ff864d64a1af74320ea987b2822173b81fe726c91fe0f15c56331f83c9a6229b2c46af4b9747e4a449641e2203a5611f712ef62e8e85ff16d4dd27b2cfbafb2c28cad9428313ffb44567503aae1e1a119950a0d112042fc2879751219a0e40abfb81fecb06399b15ebe1766a6c9705745c1cbafabe14854bb35ed04391a831b30d1d4624d8e43cfc39531142b8e8bc6e1a6494cd4d64a0e81e3175a3c34d6cace00ffdb04614b604a2f2da155d17066b07d99e047d845701c0a57751284d690e8ac66572b476ea29088563b25a9130d43e6109cc26b0698864293b8051498474c433e20de0c5fbdb485fc1b49643a33310c49a53028b635451c94ab9066b082667b2b988659441c7c481f6e9a8e4c26b05661069aca4c4324616d0acd30af9064f1c8f8166135b2852dd215a489392b08cd26b0c8650f8da24ad2475c18747253570f8d))))

private theorem closed0_37 : ClosedState 0 238 (0x200000000000000000004001000008104000000000000000000000000001, 0x1155515504055d5448010000000000000000000000000) :=
(br 108
(k 6 9 0x2391466b3b3d0c820088c1915a1dd8321d87a451645a908a320145b082519118160f82cac3c2b3917)
(br 94
(k 9 21 0x4aa0ba90148b2a12c16011a8da559adb08a2feaa54e351b811f2086d17fcd3ee34eb81922c09556c5a8bc0c00aef5d6ee412cb856695b67086da0b10c3d164506fb010028e19128757fa350ac8e8b0b22db84a7603ec7fd416288b228161e0f937e8f8028c82c3a0e8044b1600894321ece004d2c32b8c9dbdc11dee0a764b45955f0d25f17d1c148101ab4a295114c47c76124646b798ac2fe80cba7e0a4a09b2e6d489543e312280d5c232f8be760a08caa36561e2e1d20534a46d4d52a1a91c567103e9529658780a4a2e720aeaf0dc08c85517f45697798063a57c147ca515164080a291fa2a2cc431028922f03f029753fb8c856e91e80a6b318ac7c623f450f00f6b088fcc6b31909a2c5f348f49a6b0c83c191f9889a768a4a0ca2c1e311581474137483f0f828c45982928185f165b8bc1ae934806260cc4879ab08b602bcc4a01548d916012394a06250a44a039517f1a27159157c25408aeec2fd8ac8a250044e0752019140a2515a8e455f6dcf09686031c94a5513fe54cf5f09456012d8456d44a388aa52aca8c2bf6bee1ea131a4be612945238281a4147a49450e84c56c24a2291c4504cc2456d2b1acca432abb47a39570f172b462016cd0c430d81845ace5c86ceaf2700c867603c0a49158bb09a82b2f828062b2d8792a696f9892e4ba196c0196ebd9aaa4e2a84457175116a06bb014179)
(br 106
(br 190
(k 9 17 0x2338b09324d0de3f9ad017cca471bf0c24a19330de17d9c476196d0145561b5264671e0e93f2ae165846924964944e139487a27310ec86328b86069c4c68e0ca0c9e111a452194720808da008ac8a0ce19be640a028dab7451d804cc1d98414920123f513c4d6901d5ae215e58046917f80083e883f26103f37f2a269252aad13cc263238080c1c47c32954dc31a3e601290e3a2013303f20393f6c07e4ec9a128cc9a41db7123f55a0095c7f603e656fdb4950199c018617127d8763a59dd1245fe89a4ed140323f49c1fe0095a5fb0fa0d48694f8c2271f0ce183e0318504e2671e1e5f8ec1e4d128f1409be584d134b9c07df8965c46061d80483762c80c764d5f806d62c0822fd5b93f999e4707b0c4b5a2a87cc27608c2b3887e18c43b2199c94de1189c1e1592f2cde5203f40fe8bf446413399c784779b38ecc3760ac944e12b484f228288ccc57138ece37e2b4cce257154cec2139194da8714d0ca2cbb412c8ac030f015b)
(br 196
(k 8 17 0x15b51c8a03f957061571fca562dea4719828135704e240fd1981b4837a2c0dba25693680456461e6461303368ac8a472903fd2fd924261f478c6190184da42b4695c291da3e55a1a98c0a220eb44264a461e00d1646095b426376fc26065b426062ef5458082e490955ada1f0f255a21123914eb0f87802265332005a55a005b43f90fab43a520183c3a45bf0a43f903c7e3cc401308accb23b9c3b2392a2da4159a43c2b0103e00cb955a44722f98f49c658780cdac236330563e013d40c0c938051c0f01bcc6c0293a29ea696129b7)
(k 9 18 0x343e5540b0928257acc8c4042305fe5e0c8049facf15c0f32520891a31129bec7623ec465b2141cc32a2b6573c81016920c4fb2b8816113a941a859728932590325c4a2f01a381ef52189514018c8144b9e7a82319b48293f62f128891915808449ac046666d41ccc8ae0d2c87f20ac3f2ca2d21586903078ad849419028946a4ce780a8e2b8788e56189a44e8a078fc1cf561889571fa5caa9fd229321ec25261a645e2c8bc3c56028ad14ce3c34e193203a180ca42be19989419038e21112c286b191f115842f188044a148973d9ed400d84364a4701f3231190b21e4b03814db25456d0144a311d95b70050fdd0084c132341e252c828b320ab584134ac698657e928e55c2530aa8ae2b819ce069e894aa61450151edc2309806e2e304e34763e08f13eaad088942602d211c110fa08086d012bb0c23808fe4264a104043d1907924a66438924b202891343fb238bf248a4e29a0219c7c8e1fd9249c3c6590c4a26a0c523e02261c8f4146b30a29581f01878324a14a1e060e2b2f1711c32050ff52a4508c56619706747308088c7c7a8322f32890140517188cf36cb93fd14258bb7bb)))
(k 9 19 0x2940a028fe59602948ba3213ec1fd00a860d228c422b743286a52d9743c593b88c281a22446dd67c85f60f43cd0d48ad932a9554cd3ba94d6024e0cc263f24918ba272a82ede89caabe0a0b0f008ba01005c4014ba495f0f009980d5d232500a490f00e69d9044196c14621485846762f82cae510f128713b8c93c0427c87fa22af85d6e010d47100a7916141fa37416f1288050c6b3b93cb70b1d81737ec6c083ec35916dc01118c4beb607978b7292d83ece9089dc14aba2c2938f8323f4b85f60c87f63f079881e010c88881171d0146201044943ff8447fef6e0d48a08834622e5b89477f71940d111545f62fb7039a57a5d1a4192e6aca2e9f8455f20022e17eb696c85089acdf5b1060b0296e3c2f1182c026b1707dc08f82208c08ae0f1ee1f57078fd2eb6712ea29d2e76180ae700a655f6197a4d24a6f8315e35850e2eb651385223738748b0a555725804357c32a0d7c5e5b628444ba7d7e14655541610293537059a4572681f171f83ecc4022943a360bc17862c93d7a110f8eb697e13308a4ae05008b8781e248280a07d95f2b966b085205012539))))

private theorem closed0_38 : ClosedState 0 238 (0x200000000000000000000001000008104000000000000000000000000001, 0x1155555504055d5448010000000000000000000000000) :=
(br 190
(k 9 21 0x609012f27d1f1e6b43a00f66c31b8196a0898de4fa2d54c82b716020ae631187f54fb16ea347c48212b2fee415485c430bbc47c746978802270e8ec7a551840ebc6154a0130fb8f65f55525f8b8383abc65fdc2e418f05fe5d3c9641d5b0ad140503a785cad49fb3e0f3bbaa9547a0a64dfe0f8ec3a79006648c0d490add605fb2a53874ed3ed547e8174d4a8edd66ffbf02e767bafc123b00a8f172e89fa0b0fc847af4e0684f0fc97f6462e834278ae7c8ed596591d00a9a0ac4fddd4a9bfc4d490ea0998189e3b002053a8ad3404f480dd64f009d4577f4e2680168caa08ed330efa1e01775b4c787427dfa3c4fd3c84fd3c984ec2b47e9ae3b492641d0c99918180495d0e550fcafd17aefa1e5e03fd523d12cea9f2383c4b8fdfcc27195c1e3b0a3e0ed3e0f57c7adadcda0c90a5b8b178341754a537ab398407585360f9e5fd9ea67c6b875fcc20eb6e894e2b30df8579da9e7e3c53214fc22821e01f6d15acfacc6e339166e61599b5340379cafc6b53693c748f308ecbc8c610c2590f25b381d7f00ebfa7fdae1ef51bb3d48af1d1fcb8c548dfe1e05bf13e410f8f330335c9a4105fae54934bf26da9d88a1d15812467561a700a4f0c96ced6e0292c5e237f8767be81d01b3e42fb00c8efae305eb3030edf40f119f4f23ac22e03e0ca94f068143319cfeb59f790e368eb864249a459bbe809282b6d0cbd5278cc5a3cea07fa95048187cef947803cb03837fa3ed40e9b327982d52993a936fc0feefca94c9d75c743c3092c7d7e071d46efa259d499209d41e3ef25e2fdc7ae8f08d84025b85e1d61008ddf475792529)
(br 106
(k 9 21 0x1a5b6030996c0043e57b5690d45647ad08828323a0e84c27fa940e11f2ad4d5f82911130302ff9f1f369582985208446884a247607eb136b5a4431387c1fe8c6111f368ec240a07db256456108d5c021d87685048183806008ec1aa17541f66d1f75ab4e46d1d8698f268f80f958251f332ad49170f001134fb689f0cb68cc06d204c240a4627c47e8981d7e56125ac821589b480e090ec0ec201170f04cb60f048e9283234929c613071a7c141207079d92b4d4c58ae03cacae728f1322633128322b1da2c8c1c9d84c520084c729a2e06ea0640b1e29778120fc84c823903c03322ea2078d352b50a29a4b0e9284a8968ad7bc15a66b44729348027d132698597075a266290f132332b88cfa694d12a7ed426cf8014d04cc8ef999716a4a450cbbd45b7dc1acac92078281e72094d778bb3edc33778947623c7f66119ba81ffc5f21d49432eb24ab413de3fb1d918510300c3c270f8942656468487603138ac5775129c8550d6ad6103c9fbd1e060e2e38c5c96b52d42e03cc948327533b72f)
(br 112
(br 202
(k 6 11 0xe8290154517aa02cfa44d226645aacb06baa68c3752f27c9f6b984d70b984dc74a934e88ac7501fd1fcb457a35232f25)
(br 94
(k 8 16 0x1788c8a0d0666c2f1a45e2b2500832b60adea4a0f028d45f27612c9a4a1ff9942ea9166c91f87fb6a30ca2092554b39d90c6b1be4465a8bfa7f110bec7f0fe8661a9d88e35458df27f1feaa42ece07f6047c2eda87e6e9c298eb0c2b299a87c5b044b61f17ca695a1f15978567f0082b26804ecfeda952502fe8fba41a0512c081a0becd435028e8950c5ce4b33fa04ca0465e4d25328ff5841344a2e5139cf)
(br 70
(k 8 18 0x2a914a6826ea2f00e5e1d99c02038694e075d42a6c9b412d87e5b2984fd05f65e2917394307e8f5eb599c82832d8f8394d178ec39208f8655a921e026861a01b7e070f2f14c325b419861a52ae2095c161782c74563b9442e0a359dd365b0f8c86b289341a2e021dd750a0e86ba9992a0f96d0a070f0cb9f03879447594dd298bc2f0f96d52462f6bce3173316a76d1068ae5ea2046729baf2e89f212f5c760fa1d496dfc570125)
(k 9 20 0x1581fd3bec4fd129a72c1315894c20b049782fd8dfe9a3b1fe89a757ad691e6913c760b04978b93e3ba9076394356a49d6038ff522ef23c26073b07ec393a802f30289fa1ca48bd341d1783a2f67ca6c96d48c04c3a736a375487e510082f393381c5d524a2687f35aae0ac02d64f3b96c07ea9cd646650a6fe170042ea9556482b0595c1ffa7064ea129d4ec5c0fa9352db393627c97a830b89c0ff89f26a11a72daa60407d8df2816102b049244e1e05a79aa0c22088221fd339fd4f2a17f56a9f54b081e254a914c2835b8510c5e012b81d1787f41d17a196db46d1be461e26fb07e8bed2a862e08c44da09456016491bd40a0b9acfe536b02723e038ec22411241a1915fa230884dd534071a40e0ac3241b50bc796baa9a0ac4c11090b06b03daa6a541332039aa99170cdf81f2e8e69cd64100e9b3235df8072b2089e595fa5aab43b5693e46b04a147c8503fd5a1f39490f1aa9a0909a1e13cb0647f207afc262683ca6a62c053a80e0aefc1de287d528fd0be595fa1e6587f229131d01f861d0c8b93387d04761d1a4645d441d1594caa0393e482951ac4915b68247cc30e8eeb41d13e476c30778a0ef17bd0c3eea1855cd6322688d32ad198163b29c4e3b1f02b04a9de93eb43c322e5e2fd))))
(k 6 12 0x44121eb318421a28ce132e56c891c14670fa78115111cea9106a6832232f12984470323ebf0907d7e13cb244bc3e1cb711dd44a05cf15c1f4890dbe124739))))

private theorem closed0_39 : ClosedState 0 238 (0x200000000000000000000000000008104000000000000000000000000001, 0x1155115510055d5448000000000000000000000000000) :=
(br 178
(k 9 20 0x8626ac4c2060b473a2a210d6eda9b354395f13c26159ad84a3769b0310c1f1a81968435b8bfada4ff1d2e8289845ada3e9d18474ba622a414123101c512781a766c610fc6a1b039681a8eb281ab8065d13fc34942324c1201c5e4a4d46818288509619345e47312b834ecb3178ec6a472e8c46a84d3b42032a86626c86265d28d0828e85c841787d0e470ac0a475501c347442ea035dfb680c0e02a74ba11d06814d81a76c41a8d1b2340a45130060a31611d2b8961680c1a455751a12900fb3b68ab268bc2e0a05db4940b8288d3a1236844bd7489e043e9d031b006571b10ae9d80a414420d270e81b1a06ed084450d8948d7f6d87042a22f1440c2288547557403005510f81a7754624bb6b084236bfac40561a9a17d05d213a86d2c514380a2522a185c4d4f81fc97a0c144a06ae4380a872e8d81588c9db6288c4421a8fa1caeda8742030ec1adb0faa576ed188062e7543b0bebd8551f0b9f4274db567e5f06934248e0312e0ba1a3bb56a03ec3b1b033ebd8da18cd686a90bbda748455934950d9f49a26dbdd9d83b4388d0cfa037b5d01)
(br 94
(k 8 16 0x511805b472870e1745984063aaed7405c428b43872e8191739018972e81b0bd9b69b1c8a44a094ae7b188a4648a1fd195663f234249627210a44a32b9c3e27210de37d6894b73bb64a484be2348d355ba7e5be871f09c3e0db17b01ae73797f26b2139671ac4e0d28862291689d920d2883e43627fc1a760db3da2211921307c86e34a23b06443aa2892414829a8344a196d39152977b0ffd840c5f0063fda701f20330bd84f0e67a1ca701b3f555242ba14485520284afe312888476ba619da1)
(br 162
(k 9 19 0xae54bac57b7198a2334f1d15cdea9691642fb31674d52ba3c8c330cc3e1aa3d9cc23ba934b55bc1d49b68110e94477862c874575c8df6cfb727a2efc28ab9bda6ec6f28985ba1909f5a3a54a3c22190ea0cd98822c59455cee17d1586224d5866146946ed36448e988140e8283b9a8f448644d37bbdaa8f5f3d99857619880a0cd88ea2c1b5f8c5448ca483068e61961099440d378ae6b15c36c4a24606984995112552f6ca0ee3dde18476a4cc94190069d9f5d84c14033593d0e1113c0f901ce9cd640e9050dda594e80d165f9bc21b699a749d2ec39d805188edbc9c6f0de8f399f4ed8a99560ca1d6208c32471d064a4e482ce568ed6257a1c193943278418739ac473ab260c83e63954cae6740cb550d52ba0ea7c66730377049e89c904249e188ac0c188ac0dcc2b32c8d74343922c3a53a7f40e9ca0c82ce06ed04e51310a6728644e68a61d538fc99120319ce84ecf3f8354e28822a7950757f5552bb36420eadc6658d483a618ce8549d684ef3bb2140eb19ba93119c4e514a81c45dda7cf627f5463c03aed0a7b79a3c22620e95c66a405139bcf6be5218945269f0380abe45bcc52130dd4b48ae931771ea24a298744fe998a256420e976954d944c40a0c81cf62f1b0153ed21788aa24a068bb4982976623a1886dbcf601a6cfe3125a900ff675da6c393d88f289ccfa6d0dda01239af0e9ee7c091c80cff3726423b9649301b4884ad2506c5f8281c26521181494bb211d04ded7db4052460a1918938320c8c5fca22107cae83e028c65c15eec3a290554a2d7c9b219d2d)
(k 9 20 0x425540906a74ea190284087c947faa97303a868f02805742f088ea011f034ba1f5f33030412f54db80701d5e04820b91ff585b63b07d8ff48615ce6c241172b144b08ec7fa43c5b71141a931dcae3b1fe81a739a95170269883c78da01b5017db089c1a623b2ddcd2a2e1322312db83a54268641d2b1252a99f059538da15523986c2f25171cc04a96dc990db47c31046624e12814de293901d5a01015625ee60852707d988ee7d7c379b59e19126de2e0e174659e2b87c7611328b8d8bf417c043286126eed93f17bb45c008bc062b1705c060d19c1a033f9373000476b53f06b3caa180d742fa54aa864f0449e2e02e394f08b6b990eba0329211d4e6131391c38a2c07262e40d17627320bb821013986c9536b155e8d58a14373e076704767588170be4be0ff0307f526e63e5c99c028d392d7b))))

private theorem closed0 : ClosedState 0 238 (0x200000000000000000000000000008104000000000000000000000000001, 0x155100000055d5448000000000000000000000000000) :=
(br 156
(br 154
(br 108
(k 8 19 0x6c425d2243ad32481d4483c927e77230dc42ed2e8881a490eb4c269e2e1b9a62621d716ad3891a73eef07ed5ca15130e8ecf41fc9243610b4c8e2f3a2782e0a974172fc9563751e284aab27b143484047676e98d3011f076d727dbe813d7288eebc23508857e1897c3652026a1190aafc85a628d7e4215098dc8c190da8c26417d178d11a2e1ff8ef171a6df0a9198e34a34a46a6c7cf432c4b46132f9f8a43600b4cd3c507c6d422f3a120e47c39358348c458a8ed3ab508a363e5d7d570552e0f8ece53a7327526698f80d0124b89cd3dca1600915498082c7c07c049e2ad37dc1)
(br 102
(k 9 21 0x3723944469a05804948d05886ac073f8aa473bcd8e531bb85a4e2308d04a726ed17c4e049dc0c00b282c03d9299e246a7213d1ddba49b748ca6110f4b44e2294c0b518e44f26111690d28684ff893c8403f24e411ea8c0d2c1e9dd360d030b88c1cfe1882d01a08e403353b88c8422161b92c1749018fd088e1b0de37f83c331a121d496830c4340c460e238961aa113288030e29675c101e4b4f3a9c6fc2d7280c4c8422230b2937c4e32a24074dc9904dc16234e3360dc8d36508cd4713260a28d05818664caa8ff6f9362bec4a8ff6ff6847fc7b7c970c912060e7a422eb7d263d074d64b138022724c2d1fedf07a501fa3924c7a011ca3fdbe37018f8530f18a063d0891ff46ed6f97489370c4ba170082c1cb403a3c4a419302d57d89483268ff6fbb4a304e061ff8b41cf794071680e328a038d2475588c6e898f0580e1f16e08fe015d0460faa5186c2d0b17045da3fae954e5bcfc4f09f22793238a2470189f27707f47a3e08e4d4eed29406533d0d0119ed2884351a470dc4f9930662e0d5a869188b9768c041fc87492167e760ec034a7f0a64613fd825a2e96ad52289d28466ad2b045a3a1f84cba5113a59e80e1ac080efe3f35c76010ff56a8fe3148e29625c58186a833b8341e974040ea60b59a7b1a820b4cc92a1259441c4f79c8fa1031fd3)
(br 86
(k 9 19 0x1427909e6e8945854240326c839308835022d371060d936085484791fb4d78d63b9fa740622485743d0183fe497107709449f924792e93c1e4c27c99743e6e296bc1538b64f4ba08e5c071ba3ee4c3404048b43344888a80dd9459e81521124578a892293d214f10242220691b885f9518f80c474195f7b3a01fa235286a75061988cd439de4463c88cef4a1a3c9a89f3a0f26161ac7a06a30d67926c540c7b5e055267917a7049508fc7fa0d0f8a968ee3711cec68cad929a6d22a729d1e4b1e40f54a9b0884d7a3c476a1795211b866a94842a470b2e87a1500da83879b9528ae1e41fdb451e0f21170b57838de4d542d0a8342244237470f9f93409a3a4c349202034542c2d018447e93042bb3a9602c223f1b8a842ba23af4bb3a06c993a460e4e35cfa038dc7e661f45a437a4b81d78037665cca42518182197019180190daa788d078d62397211b80cfe4c79149260b45842528e19807c9091c06166a138fcf20705dece89e2d6b89e7d1f65c5a8d0197b3a427bca2945297229e42406024177a7900dc84645008380705dea0c1bca00ae81a532853cbd1a97766044180c55025d094924b03c463d03bd8b054814ba9c4f3e8ac885f15030a6973cc880cf4015d7111a7a7d1fd3)
closed0_0)))
(br 106
(br 94
(k 8 18 0x2f56462092ec94bd81391567645aa40a74f4056fe27af0a6fe01811b024178259f949a1944c092526ddc8831b54248e210d095ca09bd3d06e774cd3150662fd300cb2912105231d3e55183d2a9663f410554c32a3090e9340704811ea74d3d5488a615609a66a10994620a8e43415358d305453a13420da84422a8c49c1b4aa2a4e513d728d315484549740954061953e09a6df3d19f9405ec1b2345c712aa956606ae1d237a619078c4420068d4c23884b2030d0441fbbd3d388250be53a310310a9c727b5502d81c0d1f28067b1ed424a0f153b)
(br 146
(k 9 21 0x18c72836186c662e02004922e1ed34e95cb92a95c2a09a03994ea4c0499179082b016999b0d7e00a0ca2072b832574969042d21e2f9a11fa6b6a74e807d856055e7a1e9087a1ec0c3d210043c0e1b708b96d544411b946cb200924560d0f4a702150cff010b3039edae1171641ba60673c367b005322f05b6b8554a74ea4cd279b3c027b349640dc20e1573c849406dc807e87ed9eb94e8bd54ae6206c4a078710112f89ca9c5c4209a69098089425108f12b824e45f20ffcf47c981280874ae03fd9a31ed8be4395393a815383ec6c5d543d4785c1b5303ff4c7c152a8391eb843e1b136180d1c95f341c4700c3ee20d3317037eae45f341ee68987c85560196c426d04c66709c8150310c7e682a3e1e078024d03cae6615c3f6cf5a898b8010a8da4c423ed229c3e9d01d543c554e87c218f711021b010a884f41c4a6120b108791888e10180802a60d8688f990d85626d21c40442b20925ff7582632d20e5ac59282f1e95d553e623ac62aa390a82ada15c04aa3d5b07fcb888c043a591995c153dcf7b5f027dbe046c55bb478f81f0783fc7a0d1e602aa07110deaabb00929ca07c1aa555031eb680343eccd1c87e4d567412e06023107fdab84331546d86e1024dac303b84440d498640901809289d1f7089403088387b4c5e8c0f0a964930ea9902472102a7a1a34a0c620d57a1)
closed0_1))
(br 162
closed0_2
(br 148
closed0_3
(br 178
closed0_4
(br 94
(k 9 22 0x2584a87807bce59e9b0f83f603cd291138f80c5ca76b83c6ff5a846190014dd517896d4072abe0192e01096053a7207fc7c2a04a75033917370b62f16c13d692c2604a885a02ce09ca2622d4dc08bb288059c940caaed39438733a0120167017b4f38456b0e551f1526d74068640231672a81a76541b948bc3e0fdd9241bc68724f99f0545e0a84c3e4addc6848b89ba70f95619c2a922601964240527f3212032a0a41a8653f0226550aa59ce0908420065c0c924dac1124a2293b8650f5e0242179502adf4b8ac85da37054062e0bcab04be722f80c2fb3bb406957143817c421083e404261fb0d85d2a2a109ec6810b7c5a0317c420f90d87ed2a2a109e938fbd8020492c0082502c13903768f53a421be500d2988924042b0c8053a0ade73f5af53d928f63e38834ba26454ba132a0346c663b8465371069540c0323a2c970188ae81b152efa849032b806115d6935d6a7b2a84d3495e5574666200534115d0c80c72025344b8095d740639950f0cd0fd976d43e033d19c09009c96b2a553d8d70c80c6d2a2a4b80cf401203af2e035d2509431959d5f00c5d249550e029d210443e0f8485f9086ba46619934b212625704f9394e83eae1e4ea9c1f368064fb2b25173b)
(br 88
(k 9 20 0x376f8e26309eb26f553f2e84f169f8bc2d49002635149846bd1f2a106622d2ecd9c22fd8c425319c53d54e49173a24527537874b20cd06b2420b24731708b88404c858a25176bb84a4188b8843c2c1c98cd64f4a8b44c4a4d0264a651684719977145cfc44b14ba2fd20e935c2525b0117c11a0c06315f0f2b58633750fcb6b20fe25c2212680cb6021781f6aa5e8b421b90bcb2014f8266e36e28b9482e210060ff8b88555062d6f270700b48898664f169f96c5697805965b6f0bcaf9b2921e538405aa9947a8703f69524b850e025213cfead2f13a1dbcb63e254ede953a347d220fc3b7d72439d44abe36009bc098dc04de2e03e55010aa31014d038b86cc35e86ca2870f558c64a922e83faaf4397c2783c36120705c42de1d2b82519b6c422e1b01553f0021d031086c4b721b41cae4502e320b211286cbc1b5b3b)
(br 82
(k 9 21 0x22c0275a715478e4671ff52a11e52be0fd1c86781129d4026e061f8633a83c2d0e15918985b914f9965f2d86424966653849395296e05165a25254208bad40f19f08f58b0e1c3965f1739608b49b2ab04940593d169113491556c048ad38080fda0c8f1c8cd06ee1602cfc920179e7382090102d6a8b288de54957f0e52a04c79680933e4d6020dc126b017583c4c0151004964e8b190247243b841ff2d8082aee3d11290a44ab846e2e0cc8e870a8b9c8df22d5383fe028f0c6c51ca9c04fe2d25854e10a97847ca1c6e2e2d29132ec5a555b0e6222d07fcb62b1792c9dbc84354182e0fdef86c0152ad53e9512aa85f0b948bc17dc981fa6e3ac62230b288644e1c92217134589470b98e67a39cd627898b81fe330a88ddc0b0c8e48e838d2a8e6ed1e889f96c04418085416694a82e720d23799010aa0c643d1129004c521eb98567d2a2e7e5b0125b79098a1b02c429347bb80fc362ace2959dc4e6930109f67c50d95c696bd83911aad24b62496c555f7b0bc92478e57cc4557a94c464a1bc245b49854e43c39458c5129a466f6a71ca1c391991cf6aa7e5b0664711c66122e8709e2e5e5b6f213b)
(br 100
closed0_5
(br 112
closed0_6
closed0_7))))))))))
(br 152
(br 150
closed0_8
(br 106
(br 162
(k 8 18 0x2291c06ea25098661b1685c245f17c9cc20a0c97c75239388c262502b1cb224cfe116131cea82273b4fe4121a4ecc6503044116113c2868ca47448747f05985278e059bc2a1d0771c8c1946d7c56c71953070832b148d81552158145c23090122b0b89e1512b202cd44e0746a8e0359888b4071582215894ca261d35c2892fe05c1eccb363874258423410d016b39977474ea27634b6638593add3496d8424175daa4ac048ac821a35acb6a9e98c71b0be526298640a4e08cce8901db80a0fb1c5a4e2e2a51390c66d0d828c407158c42a0559015eaa30b8262a598d0ea2705838c42a2b4986bd9e2692c8c41503a7526463a8c4cc1a8e4d70a8d63214869308da63185c2ac24a310d3b)
(br 90
(k 9 18 0xaa8de2a8e8b817dc9a756b465913200af83fcb237906e9015aa740103550ada20f2f4b25594a0edc0f029645e7611906ea3b36af8b8136d4e9d62f0280586006a5bd568c946e9bae261af6cdce2e220b9d625c5e1434b2ca3c4c6aa977b8141fd3c4df974ec283a0f0054f4c068774c0a0edfc0a5523078537f73ba856dd07424cc15404561d2c8f9d40f12222c88cea2da755e579b4340ba6ca362f80a1107ec4c9ac945e29b717e2903f48a379141eceaa855f0701e0609d9803598296685756505c0197018f8d8a8b5489c6ac2a03998ca07d542a0a011bd8617931303606450b8143e012743f46298064dac1714cc502b29baed017862f261fe42ff9fb4f241c744b807556529dc81e17d8041a3f9341c70cc3a4d418175f0ab1869651262e0a9bdbfa7e11018cdd5a6044be1526808045541c3ed36319ba8a42d80f4c021e361fc1a0308a2eaa0e2a8a82fb1f9964c1f8e3a8d12fe3b4cbc0285a3c1164830288c597516474830d252f71c9342ba43c12b1c06aa41428c70d2ab364c5f607b0c0a590eb67557563b28b25511094521f00a832b01288da3576954ff612802536e0045c06006dc0600d98882b05651b1882a7758d06025bc16382b2303e0a1e388ac045983c6f92280d55eeafb72084933f4c6017385f641978525d6d7c54638e8561ba6f60171c252f874c63111862830120bd80a2bd2e02051b8595)
closed0_9))
(br 162
closed0_10
(br 158
closed0_11
(br 154
closed0_12
(br 176
(k 9 17 0xc2ae3313d16b7f50e42b9c984040ab7293a875852eadc2e5a0bfc065f0ccea5f31e79cc3321837770e9fc5fd632c8a61e73945ce04050c8ac37d82c740208bf801398897f61c0fe8565907c09b40a0a41f70e01b714cea32812490f0361d326c72cf214ce3e450bf7a8780a0114db9d6157c544182bd4ea1b1d49cc2418ba0d0ea9a6f9943010a602277104d098a4af02e9011748a77174d41426bacafbae96165022ea0148822273a404750089466dccc570cc3acb01268bc0124949661908b78324519b2c116f13a30940617c410ba780d0e8c012786c199936a8c0a0093d0a1b06c4e0b9904e8ce6278644e82054301b290a0d30b18190899c82618171d3070540e0ccea511dab19f2aa328c14560e859294699199b407028e4662ad300e0605048b5a6ba0393da6c6022e80115399cad5a61e559440a97d86511b9280801150f01e8c4ba78140102d1854062d0f859480082c01cf330452e3569b18383c07e4490ee58a41ca3460c924062d05b9e076303f2661f07802170343f21fa3951321)
(br 100
closed0_13
(br 178
closed0_14
closed0_15))))))))
(br 176
(br 148
closed0_16
(br 142
(br 92
(k 9 20 0xc55926646605010d45571bb20c7d43168e42d0640e97169399852169f4830c978151633265249cb73c81d0619017b1ec122f51072fa331305fd6188bd453220c92f60901251027f20bdde4a63d0f83f8ffc04ca99d7b5ef2194305601794abd85abd390f1500b1501b2a8c05605941ea38303b1a3d0383934814f62a07335184bad0e8794cd4150ac16ca2c874cddc04814162a597d0f639168a81d560181d466a1a075944b678e409058abe80f462880e12493b868f20327a8c660f35d1a1004071c8b4f2670b5641a27c3c7b73432608864009dcaa7e11018e5ec3382c22393f8a8368574192c84a2c8243a1f3e7b7315407cdc8f443670742a1a44e0bbb35a10a4172a7f1d4a6148243b5a652acad2f79278c4058043b56220e2c40925a2cb59c0bfd2a1ea13dc7a5689ca2862af2070aaf2072797c7831eb478b45e55952265100c0f5a3a0242f1d03169f4491881c2ca4751d764068c1e4d49d66bd058b1af018d93506a1b38bd310893e043e854350602730b4020d93204e69307004a67d5539e5)
(br 96
(k 8 17 0xab1594afc1e370538e9f1c8cc050c83aac2f3db98dfcc3f018b4faa30b19e7fcb1c0fd3d8e45456a20b4fa2a260665f7bc705b3c11394d84a330640a330ef3263028cd1f6f60b28c441c042f00c32691300843028059aa9c74b80219178381fa7d4d8e455fc0cc3f25e8b5585e1d31c246ea21c5ec15070b01ca2029f4554e261b89c1601416ce07aac3f2f60203a6c8b0a80313008381300839468f1dfe548b1bfdde4922c5e752487e44b1ac6e6b8e0d26472073183c518e40e978e15e88deb42d0680acf539d5f4731100ae708b7ec0c2c75358ad440c9f45ac663944334606857acd10a8759e66a702ac72705844e44c4301efa9b03f487461699e9c0e0ab1c640f3ea6c16d181c344419397fa1)
(br 158
(k 9 20 0x540e161d0c819153987664014542d5a2b4540fe6c62887a8c038a8742b5151b68318b49fd35cc865e499391242a8b07011873261b19b40385b1dcc991326506924adb5962a4a015223900eda15cc8bfc540b1381a555881c86db8638a882f0f42d390fb3ae4543c0d0bfe8ca41900616aa2702c4e279557243088f401e3844864e6a1a4ea11596887e4196d0713c723396b2c493387d942d15888f21cc781c9c542d00c1f907dcd542fdcf0f2055536834089e6641a0f124a42924bb8ca29052fc64559e022ab1c790fb1caa2f155133144166304a0f3202d180f03a642d46511dca2151cc1e15593cc1602a89541fa661f9043593be39542e2348607c8b59c547c5faf803de43ebe25bf14ccbac12cc83f20ea3198080e02954061607c1907a18b454e64e0c415441e47acedb2fc523e2a02094552655bb6d95029775699e2abc90fac66050101f956f58cc340cec4047e3a158cca26d13c5a11288e82e4f1686b9d5803dade46a1139ac8641c93c99693183c2c0503cb22b349ab2420b5844c6324e1e904160f8f6a60c543d46aac2b05ab43a1e63518b80e088580e1d6351dd831175dd88050b87a880b0f518da0f5893c07061a89666eb31ab70ca21a158562fc555ada7a1e87c3a75278358c2b59074d2753377a102dae0d1b7a20f354698605a35dc0551af284822d12cabce99149c41f17ed233249e697ce7127092526907858c7bf0e8154231d24aa053307a78d6e75f9c5443bcb8fd7e32ccd7ed20f05217ebad5239bf0fecb9f59901157d)
(br 162
closed0_17
closed0_18))))
(br 150
closed0_19
(br 154
closed0_20
closed0_21))))
(br 150
(br 154
closed0_22
closed0_23)
(br 154
(br 148
closed0_24
(br 144
(br 86
closed0_25
(br 80
(k 9 18 0x1ba53a5218b765722a9743ff7f2347e06a94324316ec82f2104975ff7ca51d9f4dfa0b46fd270fc1bbe4f3ea28a5dd2282e5a3b0291397918644d0107710441771084350da84227d17811f124fac213a2409073e87cc201c7d27979e512124274684210fa248ad1330fc8df3e4a86d5e761790d229b308e28306d29923f0fe2164122e9102cab1e79c38e20713f4fa693515c9e8a0589f1e872280e4f049f4d4bc5ca96453e4502c8a792e8045c425a262e93c270c9749e0b168391e47adc3e86a9168d80d41bc8d4224f109f6852c015786248a3d9fe4fcd13f7407188bc4e4f1916846213cb762c192b81fb439084cdd8b22c426a2d1f13c76068a2f21f93789e3b309a82f53b08fa283207258a44a2f288428f54924320cb5d5c3c2f8b2bc4c110f9a8631f1f93c5a4b45717b)
closed0_26))
closed0_27))
(br 148
(br 178
closed0_28
(br 158
closed0_29
(br 162
(br 100
closed0_30
(br 94
closed0_31
(br 106
(k 9 16 0xc2a01abfc9e6b274d64e9ac3c66ca0ab38227a890ec4e1505c18922b05467f889053a7a89c903c470c8c4408f984624f3d1340a191899a5906630add26a18d986a824296c3eb32590444240493c2b2688444d62631114561e1ae14cc2b32914f407d9ac9edd1eceac83d4e95aac851edd8c6235484c09ab15a06171183ca67c1f088573faa2d8063d850b05c1fd5dabc7a7627c0c633d1565fb27ca6742b4f86c540511854cad6c23b1a02c9a7a230788911ddb44ac3302cf41e9602444d6071e99cb6b21b51e3e599ae34823d1391a44dcad896f712d128b9f02754821348c1e0fc4f68096511ad9061720a7cf5845415195120b33cf8ec210591803c960c9a2ed5b10f53a56876063d0addb57bc754c2b06b0acacd0ed022b252151281158892e2b03ecb38104b9712bbd22369f850305cce3b5022e0307dabcf427ca7d2201c6c0c53328694c9144c94624288a04651899d0a4e7a062ce7a6bb10c45615856453d1aa59223b09616d08e22b36e912d21d11c4ab33d08e226b1f85645329e899662691566124b9140fcb649a83090c6cf7584198f46142a98d48a9618ee88634229ea14624e2a012451b0b8c59ada812344e8915410d)
closed0_32)))
(br 102
(k 8 14 0xa355fee7810311202b14310e0f1d1781aeb81475122d0745e5948a1c5a2e7a55825d71799aa40c2f2591a06430940512376db70de0269074de5291a3e22a60adbddc00888684619044d212490ac5e0a1a494de11011700a5b1b4260f379bef146902806943f1a864946f0ac0a3a3498c047cf46b0089c0fbbf415b6a7b3dee7a358bf61f3dcf43d23088a24a660e84a1d090f033b3140fec0a5c5107b289405034948c0ec6e4a1dd5868a24b291783c2f1d8346e776f1566f531284a465b88ca43b069dc7ab76d1d0463d6f4583a1f1a06c202813558e9bd0c23250144601115d)
(br 108
(k 9 19 0x4a230c9f46f93fac436aa424962788c74fa860ea451201094322a0a81e808ea4512050aa39d6250a47f6ef1307f6ad0f6d0ddf404f8d5a3a899d1f10217c8f8028447cfe3a0980a185b3f802054317a381d02a197c24158150c54dabad3afa0e965523e158bd7c4c7d0e83a12890f13e1306874246b098088c324a339f415a28047c0fbe9bc1afe6eda0044504beeb81ead12916d574ec5f1d822151f07ec43f8fcefae9122855f40900855623d230fefa85012457d0fb15b675842908f2e0a23008b875172f93b22ef1b87d1f1475c6ec29f0acec3b04814c208a867d006747c5c4fda94be9f2daed581d23864125e09e3e2eb5ab244b50c8f8ed44cc453e805d7155aa74328443e0f8088df58a5b610767ca49f17c554a4fa94765fb502b3e3ba90b8134f9222fb15074967a9d1f0f0fd8991d48824a20023a0568a2408a745cdc7c173ab1586ac5107a4496079149e4b1f449984523ad53eef90a89f308491745221925b7)
closed0_33)))))
(br 144
(br 142
closed0_34
(br 100
closed0_35
(br 162
closed0_36
(br 158
closed0_37
closed0_38))))
closed0_39)))))))


theorem result : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro c hr hb h0 hc
  obtain ⟨F, hF, hq⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  subst hF
  refine use ([(0, true), (110, true), (237, true), (111, false), (126, false), (127, false)] ++ [(120, false), (122, false), (114, false), (124, false), (128, false), (132, false), (123, true), (130, false), (134, false), (118, false), (116, true), (172, false), (170, false), (166, false), (160, false), (168, false), (164, false)]) closed0 rfl rfl hr hb ?_
  intro q hm
  rcases List.mem_append.mp hm with h | h
  · exact h0 q h
  · exact hq q h

end OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R1_H1_R2_H3_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2.result
